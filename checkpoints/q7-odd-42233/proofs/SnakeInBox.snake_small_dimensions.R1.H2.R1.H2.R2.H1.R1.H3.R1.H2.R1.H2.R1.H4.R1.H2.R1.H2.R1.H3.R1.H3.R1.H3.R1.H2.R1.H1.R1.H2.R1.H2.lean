import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1866923 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 4094042157) (lf 15435874376) (lf 4094042157) (lf 4094042157)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 1450129) (lf 3342709) (lf 1450129) (lf 1450129)) (lf 93091568007182266614972436) (lf 51132995624981) (lf 1076488969238724782)) (node (node (lf 10537361557) (lf 12885426183) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 68725718605901) (lf 2072763)) (node (node (lf 6641602578041397330052) (lf 11274993704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744825) (lf 106993846205060452603936802) (lf 3244301))) (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (node (lf 4228259887) (lf 15301640278) (lf 4228259887) (lf 4228259887)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730988573316399126) (lf 103367511432038389123694614) (lf 132507057856721)) (node (node (lf 10805829787) (lf 16107233392) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 121510733455517) (lf 1153060608667254972)) (node (node (lf 127005875314855) (lf 123157382692916) (lf 127005875314855) (lf 127005875314855)) (lf 6644359235) (lf 129757741613220) (lf 3195163))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8781505959783715651750) (lf 131956428636256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893198023) (lf 130307900350637)) (node (node (lf 47832447049751) (lf 12483338298) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542169) (lf 8120868889) (lf 679987)) (node (node (lf 87045020344130017658339344) (lf 704529) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 6376087631) (lf 8658034753)) (node (node (lf 57728185999397) (lf 128655075131446) (lf 57728185999397) (lf 57728185999397)) (lf 1026932878448541828) (lf 130857387475110) (lf 3162411))) (node (node (node (lf 647175) (lf 3441003) (lf 647175) (lf 647175)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 132506252353741) (lf 7584211023)) (node (node (lf 87421711769747) (lf 16107044869) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 52232909840411) (lf 974951)) (node (node (lf 93469629776035) (lf 14227767320) (lf 93469629776035) (lf 93469629776035)) (lf 864796144299327662) (lf 141302345490593) (lf 1157563658807279808)) (node (node (lf 1400875) (lf 12885491776) (lf 1400875) (lf 1400875)) (lf 44535120453701) (lf 62129453998121) (lf 3424567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 90673421238059478307651620) (lf 16912449608) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6241755211) (lf 61030076801099)) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 121510330671253) (lf 62129856946225)) (node (node (lf 12684894365) (lf 14228185172) (lf 12684894365) (lf 12684894365)) (lf 33539064504349) (lf 53332555767837) (lf 138554170359994)) (node (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 107598678076773038304280612) (lf 3162383))) (node (node (node (lf 1220741) (lf 3293529) (lf 1220741) (lf 1220741)) (node (lf 7449468971) (lf 16643981398) (lf 7449468971) (lf 7449468971)) (lf 6376005711) (lf 68727060930661)) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 5839167513) (lf 9445818464107210014896)) (node (node (lf 10671579287) (lf 16912539772) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 139103322218701) (lf 1720445434319454270)) (node (node (lf 127005875364007) (lf 131953475846196) (lf 127005875364007) (lf 127005875364007)) (lf 13624729795) (lf 56631493189671) (lf 3277089))) (node (node (node (lf 630789) (lf 3375461) (lf 630789) (lf 630789)) (node (lf 62126769446959) (lf 128658162139236) (lf 62126769446959) (lf 62126769446959)) (lf 16040714439) (lf 139104127590605)) (node (node (lf 18143619768341) (lf 14227767301) (lf 18143619768341) (lf 18143619768341)) (lf 66524279119897) (lf 12691900407449786155080) (lf 8121131093)) (node (node (lf 1008894837821505680) (lf 15301640209) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4362592287) (lf 105784551419033653416149022) (lf 70926889525345)) (node (node (lf 89464347826477860678582280) (lf 105565599039546) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1630279) (lf 57731273498665) (lf 3309867))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 6107603027) (lf 7449960527)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 12765561280206010400794) (lf 7986798647)) (node (node (lf 29140078370853) (lf 15301640216) (lf 29140078370853) (lf 29140078370853)) (lf 860289795624386718) (lf 9445746397716005126304) (lf 3219847)) (node (node (lf 58827831861283) (lf 123158187999296) (lf 58827831861283) (lf 58827831861283)) (lf 1663051) (lf 128108608659625) (lf 3391803)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 11879686309) (lf 125358553464916) (lf 11879686309) (lf 11879686309)) (lf 6241755205) (lf 13355938164705535475754)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 14295793812) (lf 111225898279995991999184976)) (node (node (lf 2214846491) (lf 15033171975) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 68725718556701) (lf 14020102025498824900700)) (node (node (lf 56628003282983) (lf 138549740404776) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 107598678076773038304034852) (lf 3293455))) (node (node (node (lf 188423) (lf 3178845) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 7449731147) (lf 68726792429645)) (node (node (lf 810733704834072708) (lf 1089560) (lf 810733704834072708) (lf 810733704834072708)) (lf 31339772813353) (lf 8120885321) (lf 974965)) (node (node (lf 14966579351) (lf 12080021521) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 9298167940976408625308) (lf 1720439936224313406)) (node (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 108203214782563847118569510) (lf 3309861))) (node (node (node (lf 9887797121271134814212) (lf 3539301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 62126769446953) (lf 128658296356966) (lf 62126769446953) (lf 62126769446953)) (lf 62127843434569) (lf 9298240007368015970476)) (node (node (lf 1677893641) (lf 14630469637) (lf 1677893641) (lf 1677893641)) (lf 101717107974313) (lf 1794139) (lf 8389566517)) (node (node (lf 2886000675) (lf 16643981329) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 122610177917086) (lf 141304224751857)) (node (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 57731273269289) (lf 3375413))) (node (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 5839151171) (lf 132507192090855)) (node (node (lf 2214830107) (lf 11274616839) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 999920078253801626) (lf 141303956185273)) (node (node (lf 88255274378863047984037892) (lf 16643981336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96718788228421268288176160) (lf 7181475939) (lf 3416479)) (node (node (lf 1053937981860438178) (lf 131954281152576) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 50033081278531) (lf 132506789388457) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 15906349229) (lf 136353669906516) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 62129722712165)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (lf 93696104730989123407855654) (lf 6376054855) (lf 111225898279994892218925104)) (node (node (lf 4228112411) (lf 15436144742) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 139103322218715) (lf 14020088509751603462204)) (node (node (lf 88859811120685952352403462) (lf 12080185396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4765294659) (lf 130307497435301) (lf 3195157))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 14027448523) (lf 132507057873101)) (node (node (lf 47830433718291) (lf 12080685108) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 8120967253) (lf 974947)) (node (node (lf 53330676293663) (lf 12885426193) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401632412) (lf 6510338135) (lf 8658067553)) (node (node (lf 31339370061863) (lf 119858981978166) (lf 31339370061863) (lf 31339370061863)) (lf 125907840311491) (lf 131407143297191) (lf 3375401))) (node (node (node (lf 918828892453732484) (lf 3457383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132504104607919) (lf 131957099724906) (lf 132504104607919) (lf 132504104607919)) (lf 62128917192777) (lf 7584211051)) (node (node (lf 50031738740763) (lf 15435874309) (lf 50031738740763) (lf 50031738740763)) (lf 136901614297257) (lf 51133398278171) (lf 112434676557187076642734132)) (node (node (lf 87650737709102135901454371) (lf 12214255640) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 96111964126363120197550110) (lf 6510338129) (lf 141303956250817)) (node (node (lf 8560081976655523119240) (lf 128655343566906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98531217785703672605851654) (lf 66527500738601) (lf 3506485))) (node (node (node (lf 401425) (lf 3424627) (lf 401425) (lf 401425)) (lf 33538930286629) (lf 102157552558725185994768402) (lf 1080995317913796814)) (node (node (lf 6241394717) (lf 12214255623) (lf 6241394717) (lf 6241394717)) (lf 12819341499) (lf 53332555816989) (lf 16712007864)) (node (node (lf 99517413531813) (lf 102265856147496) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421857) (lf 6913024067) (lf 3383707)) (node (node (lf 1417261) (lf 704584) (lf 1417261) (lf 1417261)) (lf 12175328513094859710530) (lf 1080992019110461608) (lf 3408193))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 548871) (lf 548871)) (node (lf 7315267629) (lf 15704342600) (lf 7315267629) (lf 7315267629)) (lf 1053962173398221003) (lf 61030211084331)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (lf 93091568025196665124454420) (lf 6241820741) (lf 1974385)) (node (node (lf 12684861595) (lf 589831) (lf 12684861595) (lf 12684861595)) (lf 35738222026781) (lf 68725718605853) (lf 1925339)) (node (node (lf 8412490009117514285188) (lf 119858042454056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691323553) (lf 1876069) (lf 3260685))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 7449485359) (lf 15435874390) (lf 7449485359) (lf 7449485359)) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (lf 105015777091751) (lf 6510272597) (lf 141303419314385)) (node (node (lf 10805829783) (lf 16643981319) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 123709890928845) (lf 8657952831)) (node (node (lf 100617059360931) (lf 125356405981236) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 1892455) (lf 3244315))) (node (node (node (lf 756683911430455428) (lf 3195235) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 14966972619) (lf 139104396091621)) (node (node (lf 100615985488019) (lf 12885426181) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023605) (lf 8120967241) (lf 13651122103079349665842)) (node (node (lf 87046200935750735069642768) (lf 1187926) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362592315) (lf 6376087583) (lf 8657969249)) (node (node (lf 89464347826477860678582308) (lf 131953610063926) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1026937276495052932) (lf 1908841) (lf 3195179))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 138555109113976) (lf 3691421747) (lf 3691421747)) (lf 1008921229322190992) (lf 7584210991)) (node (node (lf 120407194837147) (lf 16107217008) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992488) (lf 50033349713947) (lf 974935)) (node (node (lf 1351717) (lf 704536) (lf 1351717) (lf 1351717)) (lf 864796144299327646) (lf 1153045214564942032) (lf 3162371)) (node (node (lf 32438613270563) (lf 116561118134336) (lf 32438613270563) (lf 32438613270563)) (lf 5436416071) (lf 66527500509225) (lf 3473719)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 14227783764) (lf 11611234469) (lf 11611234469)) (lf 7315497035) (lf 61030076801067)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 103366442524836) (lf 14765695172) (lf 62129856913489)) (node (node (lf 12684861589) (lf 704519) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 68725987057741) (lf 2072701)) (node (node (lf 30239321546787) (lf 128654135607336) (lf 30239321546787) (lf 30239321546787)) (lf 7121298999747529801888) (lf 107598382910851810972958756) (lf 3211535))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 16912449622) (lf 4228243495) (lf 4228243495)) (lf 7449747535) (lf 62129722662989)) (node (node (lf 117108525670547) (lf 3473791) (lf 117108525670547) (lf 117108525670547)) (lf 104465886920854) (lf 6510272585) (lf 8892402629997261095088)) (node (node (lf 12819095707) (lf 196625) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 139103322218653) (lf 1720445434319323198)) (node (node (lf 6715398561535624495238) (lf 136351522422836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 111063963566275) (lf 108203214782563847118798918) (lf 3457315))) (node (node (node (lf 368669) (lf 3391845) (lf 368669) (lf 368669)) (node (lf 35737416605737) (lf 131956697071716) (lf 35737416605737) (lf 35737416605737)) (lf 16040845519) (lf 139104127590573)) (node (node (lf 1677910037) (lf 14228168788) (lf 1677910037) (lf 1677910037)) (lf 35737953443865) (lf 12691900401952093700120) (lf 8121131061)) (node (node (lf 2617548835) (lf 15435874321) (lf 2617548835) (lf 2617548835)) (lf 34638576148527) (lf 123710025195727) (lf 70926889525313)) (node (node (lf 89464347826477860678565896) (lf 12482838586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 43435608825923) (lf 62129454243913) (lf 3522861))) (node (node (node (lf 1433735) (lf 3375473) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 5704933443) (lf 7449960495)) (node (node (lf 837756402579759250) (lf 16912523388) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 12765570287405265141786) (lf 7986667575)) (node (node (lf 55528894308389) (lf 15435874328) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 1153045214564843680) (lf 3227907)) (node (node (lf 10994520702001000833058) (lf 125357211287616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 50032947060803) (lf 136905372803303) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 15906250925) (lf 126458065109076) (lf 15906250925) (lf 15906250925)) (lf 7315628109) (lf 13355938164155175485482)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 120960574849172) (lf 111225898279995991999184944)) (node (node (lf 4228128799) (lf 15301640199) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 105180088500219139439820828) (lf 14020102025498824900668)) (node (node (lf 56628540153895) (lf 100067638165556) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933327044768) (lf 130307766132933) (lf 3326223))) (node (node (node (lf 319495) (lf 3277149) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 6375989319) (lf 68726792429613)) (node (node (lf 954848892909928580) (lf 11274616837) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339772813337) (lf 5839069209) (lf 958563)) (node (node (lf 14966841503) (lf 12080783412) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 1826911) (lf 2105473)) (node (node (lf 1384489) (lf 12214403126) (lf 1384489) (lf 1384489)) (lf 97926090784102505085681668) (lf 108203214782563297027211302) (lf 3326245))) (node (node (node (lf 1417373) (lf 3359079) (lf 1417373) (lf 1417373)) (node (lf 91880723694654925561987088) (lf 131956831289446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 62128917192783) (lf 9298226494919463764140)) (node (node (lf 3825410069) (lf 15033171973) (lf 3825410069) (lf 3825410069)) (lf 136901614297269) (lf 52233044189259) (lf 7852564565)) (node (node (lf 6644097059) (lf 16912449553) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 1843297) (lf 141304224751841)) (node (node (lf 128104984289445) (lf 123157785346106) (lf 128104984289445) (lf 128104984289445)) (lf 56630687899719) (lf 66528037642341) (lf 3391797))) (node (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 5839151123) (lf 132507192090799)) (node (node (lf 1946378261) (lf 11275395112) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 1810525) (lf 17181909224)) (node (node (lf 99517145063587) (lf 16912449560) (lf 99517145063587) (lf 99517145063587)) (lf 96718788228421268019740704) (lf 6778806339) (lf 3449251)) (node (node (lf 1053944579064430763) (lf 136352327729216) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979639883) (lf 136904835899561) (lf 3309887)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832771277) (lf 68727060930667)) (node (node (lf 29138736029715) (lf 3441021) (lf 29138736029715) (lf 29138736029715)) (lf 93696104730989123407855638) (lf 5839052823) (lf 141303419363565)) (node (node (lf 6375596059) (lf 15704342535) (lf 6375596059) (lf 6375596059)) (lf 95507501207548606221221916) (lf 123709890977949) (lf 17249050861)) (node (node (lf 100616656707747) (lf 116560312827956) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 129757943210180) (lf 3227925))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (lf 14027448519) (lf 132507057873069)) (node (node (lf 30238650343447) (lf 12214255621) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 6510256153) (lf 974899)) (node (node (lf 35736342732825) (lf 589841) (lf 35736342732825) (lf 35736342732825)) (lf 9298010295745849426076) (lf 6510338127) (lf 8658067521)) (node (node (lf 57727649128487) (lf 123157516910646) (lf 57727649128487) (lf 57727649128487)) (lf 125908377182403) (lf 130857454854342) (lf 3408169))) (node (node (node (lf 253969) (lf 3539303) (lf 253969) (lf 253969)) (node (lf 106114751766697) (lf 136355146301546) (lf 106114751766697) (lf 106114751766697)) (lf 101553310987325458780586000) (lf 7584211047)) (node (node (lf 50031738707987) (lf 15436128358) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703145) (lf 51133398212635) (lf 991351)) (node (node (lf 11208532131) (lf 12482723864) (lf 11208532131) (lf 11208532131)) (lf 106115691372719) (lf 6510321745) (lf 141303956119745)) (node (node (lf 8560118005452542083208) (lf 131953878499386) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 57731139051561) (lf 3522869))) (node (node (node (lf 663569) (lf 3473779) (lf 663569) (lf 663569)) (lf 93089501971846011145191444) (lf 1744981) (lf 1080995317913796782)) (node (node (lf 6241361941) (lf 12214919222) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 51133398294605) (lf 140754200363192)) (node (node (lf 125905692598437) (lf 105564391079976) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744829) (lf 6913024035) (lf 3227913)) (node (node (lf 3288703019) (lf 14630469704) (lf 3288703019) (lf 3288703019)) (lf 120410416455883) (lf 1117020816129425576) (lf 3440961))))) (node (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 4094009381) (lf 16107044936) (lf 4094009381) (lf 4094009381)) (lf 5436448843) (lf 59930565173291)) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 93091568025198314593222676) (lf 6241820693) (lf 62129856946281)) (node (node (lf 14832345243) (lf 1105992) (lf 14832345243) (lf 14832345243)) (lf 68723839311931) (lf 53332555767885) (lf 1925307)) (node (node (lf 8412526037914533249156) (lf 123156577386536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744817) (lf 59930162520101) (lf 3293453))) (node (node (node (lf 565253) (lf 3178841) (lf 565253) (lf 565253)) (node (lf 3154468903) (lf 15704342614) (lf 3154468903) (lf 3154468903)) (lf 5436465227) (lf 68726792478797)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168998) (lf 5839167561) (lf 132506789224625)) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 139103322218709) (lf 7449862207)) (node (node (lf 127005338427555) (lf 126455917625396) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 61029942616163) (lf 3277083))) (node (node (node (lf 79174032212100) (lf 3228003) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622121) (lf 138553498501216) (lf 35737416622121) (lf 35737416622121)) (lf 16040714443) (lf 132507057823949)) (node (node (lf 86871553228934) (lf 589829) (lf 86871553228934) (lf 86871553228934)) (lf 31339638497305) (lf 6510157849) (lf 8389599349)) (node (node (lf 123708011454621) (lf 14630469649) (lf 123708011454621) (lf 123708011454621)) (lf 4362592311) (lf 6376054863) (lf 8657969217)) (node (node (lf 89464347790445215167578120) (lf 136351656640566) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8412670172895966150788) (lf 62129454243941) (lf 3244331))) (node (node (node (lf 647199) (lf 3309933) (lf 647199) (lf 647199)) (lf 3959857203) (lf 1080978823360118928) (lf 7449960551)) (node (node (lf 102814874558611) (lf 16643981317) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120764072) (lf 12765570287955625001034) (lf 974903)) (node (node (lf 29139809902627) (lf 14630469656) (lf 29139809902627) (lf 29139809902627)) (lf 864796144299262110) (lf 1013431976714698912) (lf 3187075)) (node (node (lf 58827831877675) (lf 12885606464) (lf 58827831877675) (lf 58827831877675)) (lf 5436416069) (lf 132506789404901) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 5436448837) (lf 58830516477995)) (node (node (lf 5570256915) (lf 3473785) (lf 5570256915) (lf 5570256915)) (lf 103366442524820) (lf 120960574849172) (lf 62129722695761)) (node (node (lf 14832345237) (lf 1106006) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 68725987057693) (lf 70926889492541)) (node (node (lf 56627600613411) (lf 131952670539816) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 107598678058756990325784612) (lf 3244303))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (lf 5302214727) (lf 68727060930637)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 1515577) (lf 8120967255) (lf 9445818464107209818288)) (node (node (lf 14966579355) (lf 1187864) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 139103053717709) (lf 1720445433782452286)) (node (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 108203214782563847118798886) (lf 3178789))) (node (node (node (lf 630813) (lf 3424613) (lf 630813) (lf 630813)) (node (lf 62125695672361) (lf 136354743648356) (lf 62125695672361) (lf 62125695672361)) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 2214797335) (lf 704517) (lf 2214797335) (lf 2214797335)) (lf 66524816023593) (lf 12691900407449786056728) (lf 8389566565)) (node (node (lf 2885984291) (lf 15704342545) (lf 2885984291) (lf 2885984291)) (lf 34638576148511) (lf 123710025195679) (lf 70926889394241)) (node (node (lf 128104447402149) (lf 116560715481146) (lf 128104447402149) (lf 128104447402149)) (lf 56629748359235) (lf 62129454243881) (lf 3178801))) (node (node (node (lf 1433759) (lf 3408241) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 5704933395) (lf 7449927759)) (node (node (lf 981871590655615122) (lf 196615) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115739) (lf 14967087323) (lf 2039929)) (node (node (lf 55528894341157) (lf 15704342552) (lf 55528894341157) (lf 55528894341157)) (lf 96718788228421268288241712) (lf 1153045214430625952) (lf 3260675)) (node (node (lf 10994736874783114616866) (lf 126456722931776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829040083011) (lf 136904835915945) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 100344827939109294114947140) (lf 1071986469458493610)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 120960574849172) (lf 111225898279995991998988336)) (node (node (lf 6375612447) (lf 15301927012) (lf 6375612447) (lf 6375612447)) (lf 68723839311901) (lf 123709890978005) (lf 14020102025498824769596)) (node (node (lf 56628540137507) (lf 102266661453876) (lf 56628540137507) (lf 56628540137507)) (lf 9445602263833815416992) (lf 130307766132901) (lf 3490067))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 8120885273) (lf 958547)) (node (node (lf 1318945) (lf 12214255633) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 6510338139) (lf 8658067577)) (node (node (lf 26940786663461) (lf 116560447045686) (lf 26940786663461) (lf 26940786663461)) (lf 97926681079912863791333380) (lf 131407277777095) (lf 3211559))) (node (node (node (lf 1679517) (lf 3408231) (lf 1679517) (lf 1679517)) (node (lf 91882494649641645491191824) (lf 136354877866086) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 62127843418185) (lf 1957999)) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 52233044189211) (lf 7852564533)) (node (node (lf 3422904355) (lf 11274616856) (lf 3422904355) (lf 3422904355)) (lf 4228309039) (lf 6510338141) (lf 141304224751809)) (node (node (lf 128105521160357) (lf 125356808634426) (lf 128105521160357) (lf 128105521160357)) (lf 56630687883331) (lf 62129454227529) (lf 3424565))) (node (node (node (lf 139273) (lf 3359091) (lf 139273) (lf 139273)) (lf 33538661834789) (lf 6107586627) (lf 132507192058063)) (node (node (lf 6241361947) (lf 12080021511) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 53332555817045) (lf 140754200363192)) (node (node (lf 125905424130211) (lf 98967321215016) (lf 125905424130211) (lf 125905424130211)) (lf 96718788228420168508112928) (lf 6778806307) (lf 3482023)) (node (node (lf 1053944578930204834) (lf 138551351017536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829979607107) (lf 136905372803241) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3227987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719403) (lf 14630469718) (lf 3288719403) (lf 3288719403)) (lf 15906513101) (lf 62129722712141)) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (lf 93696104703966975552176150) (lf 52232641470535) (lf 141303419363505)) (node (node (lf 6375596055) (lf 15704580202) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 121510733455565) (lf 17249050845)) (node (node (lf 127004935774371) (lf 12080300084) (lf 127004935774371) (lf 127004935774371)) (lf 6644342851) (lf 129757943210148) (lf 3277077))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (lf 14966989007) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 12214902838) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 8120868937) (lf 811091)) (node (node (lf 53330676293661) (lf 1187912) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808193998979228) (lf 6510338079) (lf 8658034801)) (node (node (lf 31339370061861) (lf 125356540198966) (lf 31339370061861) (lf 31339370061861)) (lf 125908377247941) (lf 130857454854310) (lf 3424553))) (node (node (node (lf 385041) (lf 3359083) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 138554169589866) (lf 132504104607917) (lf 132504104607917)) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 10404224882845128286226) (lf 15704342533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184565) (lf 52232909905995) (lf 8121147495)) (node (node (lf 11476967587) (lf 12885426200) (lf 11476967587) (lf 11476967587)) (lf 106115691372703) (lf 106390194929471084095471648) (lf 141303419248833)) (node (node (lf 8560118009301034123400) (lf 136351925076026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 113263053914246) (lf 66528037642313) (lf 3359031))) (node (node (node (lf 1187977) (lf 3539315) (lf 1187977) (lf 1187977)) (lf 93091568025198314593337380) (lf 6241820755) (lf 1080995317913600174)) (node (node (lf 6241624093) (lf 12482723847) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 68725718605909) (lf 2072811)) (node (node (lf 125906229469349) (lf 11274879016) (lf 125906229469349) (lf 125906229469349)) (lf 106115691389105) (lf 7181459523) (lf 3178765)) (node (node (lf 3020251173) (lf 15033172040) (lf 3020251173) (lf 3020251173)) (lf 129207314784459) (lf 1117024664621465768) (lf 3473729))))) (node (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (node (lf 7315234853) (lf 16643981384) (lf 7315234853) (lf 7315234853)) (lf 5167996997) (lf 59930564976683)) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 102762974726246480931749908) (lf 62129856946257)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 68725987057749) (lf 1794235)) (node (node (lf 8412526040113556504708) (lf 125355600674856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744801) (lf 107598678076773038304280644) (lf 3326221))) (node (node (node (lf 1122437) (lf 3277145) (lf 1122437) (lf 1122437)) (node (lf 4228243499) (lf 16107044950) (lf 4228243499) (lf 4228243499)) (lf 5436465223) (lf 68726792478765)) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465954168982) (lf 8120885333) (lf 9445818464107210014928)) (node (node (lf 14966595743) (lf 16912449543) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 123709890928797) (lf 1720445434319454302)) (node (node (lf 127005875298467) (lf 128654940913716) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 61029808365607) (lf 3178785))) (node (node (node (lf 237573) (lf 3260771) (lf 237573) (lf 237573)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (lf 14966972615) (lf 132507057823917)) (node (node (lf 100066162565254) (lf 1089608) (lf 100066162565254) (lf 100066162565254)) (lf 66524279119913) (lf 8120770585) (lf 8121131109)) (node (node (lf 864779649745649808) (lf 15033171985) (lf 864779649745649808) (lf 864779649745649808)) (lf 4362592303) (lf 6376054815) (lf 8657838145)) (node (node (lf 89464347826474012186542088) (lf 138550679928886) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1026937276964839556) (lf 57731273498697) (lf 3260715))) (node (node (node (lf 647215) (lf 3342701) (lf 647215) (lf 647215)) (lf 3557187619) (lf 5839167571) (lf 61030076833839)) (node (node (lf 120407060603027) (lf 16644087928) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 12765570287955625000986) (lf 7986798679)) (node (node (lf 55528894275619) (lf 15033171992) (lf 55528894275619) (lf 55528894275619)) (lf 864796144030826654) (lf 1153045214564941984) (lf 3195139)) (node (node (lf 58827831894059) (lf 119859653066816) (lf 58827831894059) (lf 58827831894059)) (lf 44535120437257) (lf 136904835916005) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 123159530176596) (lf 15906218155) (lf 15906218155)) (lf 6241787981) (lf 13355938164705535475786)) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101167217803412) (lf 14765695124) (lf 62129722499121)) (node (node (lf 14832607389) (lf 14630469639) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 68725718556749) (lf 68726792364093)) (node (node (lf 30239724216359) (lf 136350717116456) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545760) (lf 107598678076771388835266596) (lf 3260687))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 6375989323) (lf 68727060930605)) (node (node (lf 117110136348821) (lf 196613) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558581) (lf 6510272537) (lf 9445818464106941382832)) (node (node (lf 12819095703) (lf 11274616849) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 139103053717661) (lf 14093888997944969642046)) (node (node (lf 8486322021408760414342) (lf 102266795671606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55530505183301) (lf 108203214755541699262988326) (lf 3227941))) (node (node (node (lf 630829) (lf 3457381) (lf 630829) (lf 630829)) (node (lf 62126769446957) (lf 138553766936676) (lf 62126769446957) (lf 62126769446957)) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 2214797333) (lf 1089622) (lf 2214797333) (lf 2214797333)) (lf 106115288719541) (lf 12691900407449651839000) (lf 8389566549)) (node (node (lf 6644080675) (lf 16107044881) (lf 6644080675) (lf 6644080675)) (lf 4228341815) (lf 123160269275294) (lf 70926084087873)) (node (node (lf 101716705222823) (lf 12482953274) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 66527500754985) (lf 3211569))) (node (node (node (lf 1695903) (lf 3441009) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 6107619411) (lf 7449927727)) (node (node (lf 1286173) (lf 1105944) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 14967070923) (lf 113643749955258445950943288)) (node (node (lf 88253503491431971867082756) (lf 16107044888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96718788228421268288241696) (lf 6913040483) (lf 3350935)) (node (node (lf 102815948431523) (lf 128655746220096) (lf 102815948431523) (lf 102815948431523)) (lf 58829979623499) (lf 136905372803301) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 13758980293) (lf 1941613)) (node (node (lf 84672462880915) (lf 3391869) (lf 84672462880915) (lf 84672462880915)) (lf 65425170161703) (lf 6376054867) (lf 111225898279995991730552880)) (node (node (lf 2080595991) (lf 15435874311) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 123709890977997) (lf 14020102025498287898684)) (node (node (lf 56628540203047) (lf 105565196386356) (lf 56628540203047) (lf 56628540203047)) (lf 1597507) (lf 128108474179749) (lf 3178773))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (lf 100949364644900102929465414) (lf 132507057873125)) (node (node (lf 30238247673875) (lf 12080021509) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558569) (lf 6510256201) (lf 958515)) (node (node (lf 35736342749209) (lf 12482723857) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697948) (lf 53332690034719) (lf 8658067569)) (node (node (lf 31338833174565) (lf 12214517814) (lf 31338833174565) (lf 31338833174565)) (lf 117111747289283) (lf 128108608413863) (lf 3227943))) (node (node (node (lf 1679533) (lf 3424615) (lf 1679533) (lf 1679533)) (node (lf 132503030849705) (lf 138553901154406) (lf 132503030849705) (lf 132503030849705)) (lf 62128917192781) (lf 62129856929895)) (node (node (lf 50031738724379) (lf 15301910628) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184567) (lf 51133398278219) (lf 7852433461)) (node (node (lf 6644129827) (lf 12080021528) (lf 6644129827) (lf 6644129827)) (lf 4228309023) (lf 53332690051153) (lf 141303956250849)) (node (node (lf 6789194545579406164104) (lf 126456320278586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98530627489893313900199942) (lf 62129454227497) (lf 3473717))) (node (node (node (lf 270353) (lf 3391859) (lf 270353) (lf 270353)) (lf 29140480991253) (lf 6107586579) (lf 132507192058031)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 68725987057755) (lf 17181909176)) (node (node (lf 125906229436579) (lf 100066832859176) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421881) (lf 7181492323) (lf 3547567)) (node (node (lf 1053944579064422562) (lf 14227767368) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12175256455500821782594) (lf 1117024664621465828) (lf 3375425)))) (node (node (node (node (lf 73733) (lf 3424597) (lf 73733) (lf 73733)) (node (lf 3288719399) (lf 15033172054) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 62129722712109)) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407757334) (lf 52232641470487) (lf 141303419347177)) (node (node (lf 6375858207) (lf 16107044871) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 139103053766869) (lf 17249050813)) (node (node (lf 127005338443943) (lf 119858847760436) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 127558718357668) (lf 3162395))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583343) (lf 128657893703776) (lf 16040583343) (lf 16040583343)) (lf 16040730831) (lf 130307900350669)) (node (node (lf 47832446984211) (lf 12482723845) (lf 47832446984211) (lf 47832446984211)) (lf 35737953542185) (lf 5704851481) (lf 811059)) (node (node (lf 53330676293657) (lf 14227767313) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 6376087639) (lf 8658034785)) (node (node (lf 57727649128485) (lf 126456051843126) (lf 57727649128485) (lf 57727649128485)) (lf 954875284410613892) (lf 127558852591782) (lf 3457321))) (node (node (node (lf 647185) (lf 3391851) (lf 647185) (lf 647185)) (node (lf 7084346957107568115856) (lf 136355548954736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 132506252353743) (lf 62129856897071)) (node (node (lf 10404368998033204142098) (lf 15704563818) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 52232909905947) (lf 8121147479)) (node (node (lf 11476983971) (lf 589848) (lf 11476983971) (lf 11476983971)) (lf 105015911309471) (lf 123710025113761) (lf 1157563659344281792)) (node (node (lf 8560118009301034107016) (lf 138550948364346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 126457193447558) (lf 66528037642281) (lf 3408183))) (node (node (node (lf 1319057) (lf 3309941) (lf 1319057) (lf 1319057)) (lf 93091568025198314593337364) (lf 5704933397) (lf 1080995317645164718)) (node (node (lf 10805813403) (lf 12483354682) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 51133398294557) (lf 2072795)) (node (node (lf 125906229502117) (lf 116559507521576) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389089) (lf 7181459491) (lf 3195149)) (node (node (lf 7315234859) (lf 15301640264) (lf 7315234859) (lf 7315234859)) (lf 981897982156300482) (lf 1117024664621449384) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p1866923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc25f5ca750e522fa61a189b097cf1b9437189b686c71b8c511436186c601b41b04be58a8e1caa5f1cb8914e92f8635f8bdf97621ca25eec5b110af215c44588a90e512f6e1ee843b08921aaa296c52f0a5a0162295c5290a5601625ecc13306c92f5e22c86570b96186c3484bd5851e0a2c08580b297a7276418289ee95432a84016859e97a31d345d24bcf856e09ac1a08298979b17d45b1487790ee1b0a5e0c6e903262f042d54b0780762c1a5e5c26504c626ba5e3c16b178e2c9a5e4c56f0ae229423c4c8910f112f1e569827c88030e9c2004bc58b562c842c34bc384ca09f25e0ca8d05312efe1318a88977b18843884bbb8b8a161a40fc88b103d2136445884c97632ec44554bb98eb22c0a5dbc75915f92ed63148b0f171a1c425d9c89b0fc20a6a3f2c8010fc92ec642c85aa975f05f40eb4bad82d60a025d5cad10e4d2e8e5d1872a97532db43934ba78bce16f25d2c3110da21c525d1cad10ddd2e864558b9f8d2e21c64398870973b0d0c3944b9b8c322e662b885888f1b1e340344b978bca166a41ec83f10792e5630d871097271fe41b745b58776166c2da83aa9723185c2ce4b8f86161c524a1c5f50de524f64a1892d096624f25c6cab311292e2e4508adb04f92e2634888a391462e1e452886a970b2cb438a4b83965a1c9a5c0c65716ff15dc2d54b7b81322dea5bec0ad05212dee1d68490964f1b540b58aae8fbb2c9c3ee4b79836a1a4a5bbc6170b0d2dd60c985ac8ee3064c36185ad0ee221da5b9c745068a2c945b8c29916df22a43f0c88b0fc12db64548b6b9116215a558c6d302d609f45698ab096d309440e44821904222125b3c2510d252d9632c872696531d1c5944b6385be1bd25b0c1a70b811ffe1a18adc8eef1ddc3ff4b5f87a62d7633285aa96b714e43934b5984d60a6a534ca6910992d5e169828a96ab11643484b538cca16b25a8c3af0b0d2d3e2388762969b0d0414d4b4b8c421c4a2e9c6c70ae218642e985868ecf224c3b34a83950601a25a4c0bd053929e61e984590d2221ac45286e714f12d1e131829a968b028413f477d8efa01423b2c3b10b0d1d8e3b287629687028c13f4b4183ca07a427384e501ae036c1fa83ef14fd203635c86b102d620345698588967f1d141a1872c901b1aec35880a302d60b1414043c59122203219bc3a7082e0f1219ac33700a60cd23bcc715112a1de44518a74865f0a0414182ad05fa0e520eec1a103b90cb6197832c967b19dc0d285bc9677107c1df4b39883e0f1259bcb37167225f42eb89fe967317842ea8986966f292c50285db13192cd642e8a010bb6262242ec5c70b9225f241cc77910ba21d430784dd0d851f6e3ed88390ddd2cce1a2872896632c244574b2f8e222cb656788949657196c57d4b298a722c92593c8a510912c9637283450e55208e445882295232a440e34821914a2082591c25103952c865598848963f170c2f585ef11b22b2446a4b1d87a616aa215c429085520e63bb888e863b0c74145479390721dbe034876f0f252c6e18582f096331b843368726962f0b4c37c4b099612233258ac64500b11ef644587bc96272b3c4244ac9804a008c5644b1194d21f52587c65b0b2315bc2d5458b8b161acc2c84b0d834216f2585c5390dc61caa584c4b3118920ee3938acf10752c1e11d8072960b17bc3794b038bd61bca580c2d30ded2bfe3e987f8885710ac3934afd85ba1bda3e9c8990fa52bee56787289097226442545b38cca16ca444c7dd114a1fda3b9c77311111e7e448879e95f304cc1b34af78e5610d43944af580d2037c3c587a191261e82579c32b059e0e3a578c3bd00b12bbe16982a68f7f0c1438a47758eea1efa576c6c30fa2229443a464b8c960162575c5ed15d30b8437a4ae7910e225e44c889695cb1d6c3794ae38e622b8656787d08f731ee44514adf94f61f423b8c77110a92b7629a872a958f2b1c3df4adb8eee1f6a196c32d00b12b663aa86f695af1d4c37b4ad585be1be2569c84f0fad2b464428acf914a228a566c4f70e292b2e1e885aa959315bc2c64ac790e622323dbc8830f6d2b163aa828585ae1bd213dc27b0d6e0a12561c2ef0fcf1de43f34ac185ae1bda55fc2dd0eb21bd2547ca8f0fa52af616982a895771d5c3794ab98f4a1f1e43487c6956f0994185827c956b1cd43774ab3914a214a558c6d307621632557c56f0b112ab6056848e95570c9c02c4aa984c6228c45487790ee61f443fb87e104fe0dbc064829a954f08740f54aa5901a22444014aa38b3e1674210864700b12a862cf859d08420efa54ac44915292a7e2b886190c212a7636d8728953715c4310860e9533225454bc8a510b92a5611f807295271b44188873b0e252a4642987b9914a1ee2547c899110d2a363f1885990e621620cbc195032e29b65368008909f1dd44274a8b82d62612544c0bd05352a1e0c98298950b16ac1e989fc95071e2c3b4c0510ed21dfa540c6570b591d8e3b1800894ff0024028876311221df253ec299110a29ee45287dc94f3214c2d54a778d9609f253ac6e5069e1ca2539c62914e30c443894a6f8dce16aa536c0690ece224c3c54a6b8f1601a2534c7731135299e36385d30ddd12b62568a1f098627e2256c4ad096227f2532c9b3096226da25cca650972282c2568a0e897312e42538a1e94cb286451484a31485) (q (ReplayFast.packedGroup 6 0x22b43bb8c2112a930d637e896c910709444414c3384ca20aa618ca1b148a30be2518a2a985b1b8c5054c2b8dc62882613cc271837306c5074c2989462602613cc27143e12ec4b14c278952128c4b34c2591ee308e41588a6982f15bc4154bf38ae62fca60ac34311222b843954bf38aea29b215ec80f07f10ad615a82bd058e264a15ac975056a25da448c2ff11212f865f08be9945a14fc50f4be18a6a14e450e4bdd84d60a6247fc91911fd2f6e1a0830506d92f5e4bd85d713e1114e22b845315052f16057832905192ed64e0862113792d4e4c284c3898625f255bc239047a058255ac1a50b812a564b7896b161e257a539c8f712b124a62bb86e116a5249647f891911ee248637089be923b0d0c1a789b092331cac47b8be8922b23dc4e18b651381243632b860e92132f24482c6210b0d23fe4e48b25135d23ee2b8858691cf239c52c8621149523de372834f0e5523ce036854e91df04c406248bd895a22f203ec07d004d23ae475897705722552475c2cb056e2562473c61b0c522922471c98f13ba26ac45c8a4c91bf28ec27b8a2e91b726f4458899291af259405e89b89183287427b8a1e91032204460871091971244086848a91831c4c18589a109ee267a44cc017113122f65218a29095e25c245cc30b0c5222c45888712916b0154075420b807a00ec2e0415d82ba082a458c16b07bd22962e28988913302b4449c28f051a08540c1488191021c42448c265057e05ac13e488b86820adc1b648838dd2220a105c20b0301220e1358341056e064c14c888906d922064e984f713a121fe39b8bb490fb17245e2487b8e9629ca43cc739156d21de2e28ab48b671b842d948758d8a2a5200ec8e3003921ce467887690d3232c43a4847917a21ca422c8eb10d1210e47388469083237c422483f918e210a41bc8b9108120be458883e905b236c41b47f591ae20ba039c8b5105900de46087f4804f009c01b4045804e011200fc075005e007a00ac01500e5004e009807280230044039401d9242007243bc90d003921d6484801c90e723ec00e486992520072423c9250039211648e801c9087241400e484191ee007241fc8ef003920de48c801c905f245400e482d91e600723fac8ff003901ae035801c807b00f400e403b8076007201cc039003901463fa80508f671fd43d94069906e01a2414c83710511e3e434878e8f0721a43c1476d90d21db2004c86900111e1e441878688f3220c23c476b91061daa3d7c8830f5d1e6e441879a8ef7220c3bd458191261602407c893101d1f0e44987c28f33224c3cc479191221e423e0c8910f811f2e44587ca9057226443b481d913220b23f4c8990fd11eae45287aa900322944154209900208223f7c8010fdd023e41f808e902b20fc417443790e610da20ac8730829056643981588db3220436c481390fe1b62361c87d0d851f2e43c86c28f5721d4361479590f61b0a2c0c8430b011e4642085808f1f211c2c04787908a160223cc81d08f110de40a8436882b204c20a42098f9608220acc7ab02b1023e3ca808e80d31e4403447838f1e01a2028c78700a11e063c080508edb1e0c02840098eda00223b5c76b00112f1e3748bdc976b17145da4aa985662aa25c4c6e317112ac62ed8ab096e71b945b94bc58daa2f1a5c7c56f1789065e0198196969700f45ed4b3b8d762f82539c6cd14e5028636880a096731b9460a4b278da2305a587c74917ad2ade3718b5a956b1b845874aa78d9a2d2a2d9c5770b652a5636d8ab488cb17145f944638be62ba222ec6d1171d116e2e48b2687bf1b4455b425580f209520a0c0770281050e03b8142814f0084053425380f2094a0b7c02302dd05c60118170833300cc0cc43d7806a0f5a1ecc03507b10ed601283b4876700941d9404180f6116a00fc01f00810f7603d845c863b0b7418e402d805a2cea1e1c02d1671098601e83dc84bf00f41ef4147805a0f0a041c08308c502c60418464805300a405840b3805202ca040c08104c101fe040825e808701fc0a34037806e010a022c037008907ee0fd8aa6829301fc0a443c7807a2a52062c0390189031e01c80c6835700ec0d543bf805a0efa0d7c03b035d06c601d81b0835b00ec0d643c1805a0f020c3c02d078d00ae0158186830700ac0c14185805606120c0c02b0301100620b8400866f00b419b4c21827e0b041b74c1f8a7e282a60ec8a30e510f861f08690983727dc2558a0a90c714e4505485f8be61be23eac87310c51e2e13e877f91161f52334c89910bd08be60b866900d21e2c449877f045e189c31280508c7718e431d80588f131e240344c19841e07c25bfc3d316fd305e28683190e2908be389871106320c5c2858050845b08bc1168298982b0d5c29e872a8143028418c827e982703ec13f478580a220dc3c24c118c361c4a357c4f714191076354841d0d5d2e2639b845917122d6a607c4b312c130365b28b2d17291d9e3b380089817088410f8298900b224c4024c0991461a4a603c4f70e21301637481950af616b2601c6650e4d300615a899a97ff17cc37a4b878d22214e5c3885297fb282c4b084b313ed2fee5058bf9896227da5fbc46f14192c5634987130c9f225c43646478c8e2c52326c64d00ae193a5fac5890b1615cc1d94bf38ade1b8432d85ac97e306841524bef8bae2d9a5f6c26b069e) (ReplayFast.packedGroup 6 0xc2c29d87250f1a29ac3b58769196e0fb4312857d0c1d169e30281ec88e311c44f245a586a20d4c3c18a6b0f4a1174285830b0e262c9c1a8835304ca1da4117816903fe18cc10182f501be023400280070f5616042d285a70385343e44d845d0a160c2c3898b2711521fac1a8835304ca31bc5e18ccf1a1e33740b2877d05ea1f040f6890b0c0621e2688c78314d61e7465b80a7011602243e5860b05e9343e45487eb08ba142c593835106a609941858bc3199e33740b287690f0a0bd453587c90a7607b411787269a172f0c6678d0382ca29fa67fc3bb091533761328ccf04fe1db404487a501bd30a60048c2919fe261466e8cfb04ca0c2c681872b1152229c3bf889704fe121422e4d038a8e287a66eccdd130a13446858cfb128e234c132830b1a1a340c3944d0d84ca0c2c331866f0452290451e82ef0bd61fac3f7877f11422f0c458871302c62e4451d4d0b930a251c469891109a233ec6824d0984ca226c44a877f0f961f9c17882ef02ae182c0f6804b02d2037c683c09f05053416132830b1a022bdc681c8a9114e1dfc44b87e9197a333c22e82f10a1e33d43cf877c9a03099418587830f121e94680845d0e26143c288877d1587333c0ff8ac30fa13406132889b112a1dfc3f38cf505e133fe132830b0a0e117444a87e7159e0bc417787290e562c2c29e8cdd0976260444d84d1061633fc15882bf19e133fe114877f04ca2f0c667827f19ea059423f87a50f961f1c30581ec99fb02941414cf584ca32f413f809f01bd30a6004834f068633746148cf5137533ee162896699f321643ca4cf5958227a2614ccf5185133de647827e99eb33cc16284b712bd33ce283845d11361dfc1a1834f04ca0c2c13f80a319e330fc4ac4cef83da0bd2676c571134d33ae4d4865b134933a64d386591351329e2ba85730ecd00260048ca70dfe2912673ca3d0cca28fa672c46b08da1d9a62ec65b032631743944aff85fe2bfa671c7ab10921622670c2c719bf0b144b84cdd88f612e266dc7a30f4a1dac3e38cd9999207b266bc65b13d92ae606f8ab903d933562b88a2499a70b5c4ac4cd1831224a2667c30702d22f0a666c691037e1a52665c4a313c933262358cc78afa1f2a662c53913012bfe0518c2115fe09fa61bc2ff186e1caa661c2ff02720dba660c0bd12a932fe15686f6997b099418480a504fd32ee00a8011007532e613f80f305e1184e308840b0c2532de3d087c303da0bd404480de996b1f0c5354cb38bca1672315c62b08ae1a42658c1410ab91f6e0b585d90fb62f0a657c16b0b1532b64548cab8efe09fc654c099091d329e0048ca58dfe30e262ac8ad0eee229c3f488a90efe09941a182ff18a9328e1148af498a702246294ca183262dca64fc6710b75327632c8a7499371fbc45645098bce17bc51e865b1481141628485050ed131f6163826518f90ed61ce83b499332b4c1404c9788d611b43b14c958de630fc4b489590bce319c4b54c939922319c4d84c9193d6179c4f64c8f81462552646cc811056322e23b876a99130d0c1668ba2990f1bf44f74c8588b219643484c839296245c5414b7b90961f4c2c68b7b050132062be81e988ea20aa0acc85904ca15dc415847708ea32042d686670f1a1dac0f4816502b132060c8818d14d906062cf859b042e060263fc25106d931f6183816914ed31ee0e581c90296066263cc193125131de23b847501b229b263ac9e105ae26ca639ca5908b2280a202c7cb09ca139c6278579080a109406b83f918e30f143be4c6f8042008c14040098012309a636c34313c910ee0d5801b02b62a82004c009117a10ec635ca45187330e45154c698eee22b2633c8f7069e0ac40c98c5c887710ec632c9a1186b30d44ce4c5d96de2f7221dcbe104ca10ec5168a1f08de3172631c5ef0b39317637e8a3f189e28f462cc5e70de510ee5f08c5d130210ec45488ad16d61ddc63189e506860bfc15f836d04a23162631c36b0dfa289437985c30bce288c4fc8929098a064c630cc3f136d317625589fb04ca11bc62e4c5f84a20afc1b64c5d9892313c3798c5b8bce280262ccb05144d315e1588a8698ab09fc1788c2106de03c4044811118a7037c053879b0f4531461a7829a989f15dc332882b189b229c3934c4b88920982624c6fd14051a9e2f385ba88771c9c32a86fd144a2d943328a271446190c2f2859b0d4e16ec1de843b010500260048c479476310e5108a73895e25a2004cc27001222f2065c35306a22a0a004c47b17c200245158981119a242c50e899d182a05ac13289e50dfa28942b88a7311521dfc3f087cb08ee11d462189b7069e0ac414c829b17860a040c583090ec61e5c06580a698872b044f24a7391ee1c9c5b289b70cca11c651382d71882288a004c47b14e623444878983133e28e460a816b04ca279c37e8a330ae2310c454877f0fc21f2c2388473188a26e41a782b105320a6c5e18281031602f418480a700121e72622cac113cd310e47b872716ca26e43328a3505ae28c4620c5eb0de929ce5398c3d948a30e62558a0894e729cc4d08c3589562662539c46f04ca30f42578c35187220ac453872b14e60d0c61f4c3584ca305461f8a7311521f2c2b88c34987f1bdc16b895c987b099437e8a3f0ae220ac453872716ca19945208b03147930ee06d8a7e987315c437e898a986f))) (q (q (ReplayFast.packedGroup 6 0x1fec3c1877f0f4a2d1413f809b01bd34963aa8d238686347a690c0bd1455346668c895c9a3f13144f04ae78eaa25723c3c265060e1e1a27ccae708b90f6627c83d89a3b1da43be8a6b0ec619841f88436975b02645d64d1b8686308617f8c209a330afc62a461d88aa187434844e79a1a123a1ecc0d709cd021e0538007010e0f642504d1787f213aa658c453196105060a08d138f061ea2686c101012600a2679c26505fe308465cc2f10fd21fe2609c2650612304a628c4130ed131165358bf38f8607b25a2c26506122d1257fc26515fd000e0018c6496a70c3438981ff05dd24ce1a9835114d520de257899c8d5f09ac62844318686130a176c89b112a200427384e501b60bb42188bf30f95130e182813f06dd11c64998011002a004c41b40cf87d61392001c003055a32e400182c512ce000c16282bf0562033c61f8d1918c1033e67080028013141c3574003800600240678985130630a41a7834312ee25ec5a98d16819f000c13280090616033c516847109861f4456d87e7159e2284178872b09aa1172261c47109860c2c5e18ccf1162058c0b28a3b188a28b44a388d31222099418582e71102117430b84130a061e045f08a1f0e5611bc45488a70f961fa4178859d01b6179c3b585791479130e5168265061612e4622845d10661f443f384c2988b22545678bab97c21caa419c30b04ca1f6e13f80990f471e8c22e4627910e22143f484c3959e0bc426a872a88e30d3c1a189bb13d22b0452186271486130c1858bc302ca058c132827f199e290c3ed8a3b145a0d441a9894711a62444173888108ba185c20985030ed21e1453587c910ca1504238808b1a16320431a85df0cc22eac43a4471910e32ac43a408b8fd2022a067c0030012033c6148945121e2344431883312ca19ac202c72b114e225c65640cf869e0d0c45e80cf15b6228422e84f71889033e45e834306a20d3c1a98265061631bc5e18ccf04fe059467984f70a6a117444d8895113e2004567883d19e22b0c04d84af098a033c481855d00f610ac2298a6b08e21d9c23a840499e70d0c1a78c45988a26e2655c5c30b3920ce132830b106630a4468890f128a2834283845d112a1f9c56782ef0e521cac57b82290a7a3402614c4f70a6a117457acb2d0e5520ce1a78343097233cc50689b513c613dc29a845d113622543bf8acf11621c9c50882850bce17bc509865b142d1e8e279848e823315bc2e4858c811b046466e408b8112022c17a882b044e169a001cc2909a2002400189850f4633ec4a388d312220994185808d148620c444d88950efe1f9c567827f05e21ca43958af701e60224686811b15e920c6132830b08ba1c4c20985a50f1e03d407d82f104fe1dfc3f5408d941e251c46982650616023441888950fce2b3c178811b0e5520c6132830b08ba1c4c27984130b4a32ac3c787eb01ea0bc23d1ccfb068627a41a789bb06a602345608a428f1f144c3b68832811b0234261c89b0ee6130a046ca0f06161f6c4a388d304ca117438984f319561fac04680fb04fe189e56d888f098721d42f189fc811b104c132830b0a2620c441a88330f3e014466781ff0c4e1f4456d82f5111e037c43a8005000e02342e7878f0f55000e61484d10012130c00187a3055a32e668786f7131d1e8e459892f04ca0c2c4318cc50e5622a4453877f112e1fa45e1827f08ba0bc417781fd029a022428587810f0a1db43d787c90f4a05c406f8aa708f3018c0f6400380060ac416382bf058a33c44b841178026210a001c11709a209941858863195a226c44a877f0fce2b3c6378bc3199e09fc17882ef16161ca43958165011208a429e80df0f461e943cd87c7014e07b430587cb08f2000c4a0866a995b0994185845d09e6328c656872a90c7099418588629947155422e41178972344c132830b194626d408b8863964e226c44a877f0fce32e208bc93f11921344132830b10c61cac45488a70efe1f8444b87e90536117417881170a163372651c907127e2324268826519461cac4b08ac30cd5328e62a8ac113c52b0e5938b11014119ae29d853d04ca0c2c335889b112a1dfc3f38acf04fe0bc417787290136328a335c53b0a7a0994185845d0e26142c2d287690f0a29ac432866b0e5222a4453877f0fd23374178466b84ca0c2c33582290cc60bbc31a87eb0efe22c22d2c2651585130e1a783430b4a25dc4bd84c31a2f2b044c74d0f859225522d2c343185200242d282c51a1e30fc68b4d19895626ca68bc34f1a2b0b144ac4d13858a2582688c5ef0509343e0048c2919c216925fac62917e92c263c18d110f3a0014053478782d20a0a2d2c343069e22f42d28939158224d22d2c8bd06860d441a7835309a2099418585a50efe31bc5e18ccf04fe059404c8787014212bc26280cf0136282c24784f308ba227444a889f0faa1f9c567883d12060fb42ae87270856114c53584710cca32da3c3c343069e33c2117c30b0efe2f0c0b288b104ca09fc6678c6f06a20d4c22e8b270e26142c66e876d0f021df43ce87c10f12029c003808b0f96169c17a87ef115a1c9c58c822f0f0d169626887eb113622a4687845d0fae1f442aa87751a2a12bc584890b0e4e0d0c1a784d10b4a2c64330847188e2344a68ac8af069e0d0c476872709a2169458c8661187e344e4e18b03137d0fb61a8835304ca) (ReplayFast.packedGroup 6 0x24cc3b7878d02821e8440d877b0f6e157406f801f07ba0bd432d824d0d16078c0cc81c4876b19844b7422f8a0e2582026c1b9113e20f44608895159e1c9c132830b11361dfc2ad822f12c2143402680a5050605940b584b7076a114c49943b5903e201467287cb076a121a286c72704ca0c2c3bf855b06860d441a984b70a0b114c2828a04845f143411748c1927e141c46044538cc22812117c50b0a0e032c3308a1683730d441a9830b08ba2c9c389850b0a0e13dc464893f120e285c317862908a6032c50886610e4e22a44558b6b045e21c42aa86f90d2e179c4fb81b914260f442d8408d869e0c2c13282c5011a226c44a877f159e22c413f8727014626d450b8a1105ae196c50988638bce1be2046c265058a2b0c1a8830b08ba1c4c285850709ee232449f8907142e186c31780cb0f0a19843e487271152229c3bf87e9010f0f7c0468ca4808f1e5c185826508f6011c04385350a7a14e46368ab91756218c656889b112a1dfc3f3827f18a60bc25d5c2bf12b92ae61628cad04ca0b1456185350616226c450877f0eee156c2618939120219aa043c47b010e2eac6148d190e551f6e2f789ea880b19b41e88bb11631021e1628d230809011e45e87970006011c04387da91030014044878703d9209e3818a248fb714e44b147c7849a18bc349455b8042008c14145558b861be2043c53d0a6a1d641858265058a2b0c04385551946226c44a877f0fce09fc1ef8ccf05e20bbc04d816501be1e943e38acf0e52198c32c81ec8aab0b141328ac30616155422e889b113a22543bf87d50fce31bc13f83df199e026c0b2855b098a240a2adc5390a6a25041f644cb9266032c573824d0c5e1f5c438869488af026c0b283ec810f14e451340478f2e22f40018047010e115c45388971102117222bc797008e115c01a8031121e13dc485845d08de226c41184a088af156c39386610e560d441a98b65117a1e5c0238003010e0dac23d830b0dda09943ed889b112a227c3bf87e7100220f44408965118203de3c18933104e1f0c407845701ee050222bc55d08b2115c265846f0f9613941d183f8918301ec03b855c910313dc4b247db85ce117459388810a1613dc31788d1128a032a2adc003117a1e5c02380870eb225ba043c759058a021c2ad87db114e225c22e84af11811f6e16288b90e4e196c55c455b86d60c2c13287db11ee131463a4087898a2812023c8bd00061d643cb8c2f010e22a445388ab109a1dfc41188970fd221c44b78bf511da0c2c389862f0c36117428584f3164e09940238cad05de123c04c8283038206f4279848f01320a0c0b2802314e6156c34b4a738cc607b43e487850e062532023c30b0e2618bc22e84f3164e09941a98351008e23342478453013209fc14181c1037a1a5c330865b14e5011e1a8835306160994247809904fe0a0c01181bd08a6070434b86610cb6011a229c07b08a52fd61568cd3069e32b2043c8ed11ee334c395835106a61c9c3ac836b0dda25bc5b286610cb6021c539889b112a227c3bf87e7107a24ac1a8835308f60c2c49987890f8620945fa850d186e03de025826501ee03c41418ca585ea05940f64bf58f12209423d814117ea30de2ae845909952fd6279850b091e233404c87870ed129ce37c830b08ba2c9c389850b0c5e18a44668c830bce25a2043c8f719a61d644b7872b0e4e198432d8a7310461dfc426804788f61be42e18c371266021c4028047009a12ac62d89ff02d62fd261bc4ab1275021e37c85c306a20d4c23d830b04ca24cc3b78799101612ac62d89ff02d618a414185890d7a021a539c7270cb61984395835106a60c2c44d845d164e1c4c285862f0c521be453988d50bce2362539cc830bce29ca617c797061609941628c2f0fb722a4453877f112e1f6a617c8bd0f2e000c3ac84af11ee26dc3938a270cb60b1445c82d71573131437c8c5b13fd1e5e3cb8cc50f2e000c45e89910eaa25ec1a18c368f2f22f40018797157230bc50d4b4188b2196c3484ab984ca1d543a88ab9168232941a182ff057e09441b687fb0ff21fdc3bf87e9159e09fc5e18ccf05e21cac3948af701e6059408d85350cc619644878945196e29aa652cccb13c52d061328a17146a247c470894f13e2349c29a846909ea0d0c17f88a70fd220741778b4115ff1bf452c4ab989a22bfc55c88a9114e22b43f48777194a34a44ae450594d61e0c28287a9196132963bf8265142e247c47089f106860bfc15f8cc306da09fc5e182f105de333c122808902ca336c67a4ab989a209944b78ca50a7a25741a182ff057e0944394836d0cc619643fd87f90efe1fa4667827f17860bc4177808901e6059455c4ca58e562eae1a1895c95ff2bfc456877719e52bfe1628ca516162eac57f8a0a99e7346c5d54ca586862eae25d89e28f2f32943cb8c3895cf0b145a28ccf0ed11e5e23d88bd00061d543a88cf3175622a445388ad0efe1ddc3cb8ae71a530d0c62fc2ff18bd1e5e3f48265146a247c47089f106860bfc15f836f06da09fc5e182f105de333c09e82450112059405387970f821d8c64081ec975734a41a18baa9a53000c45e875519e62572693ca350ffe27c2692c3430e5533ce00188bd0eaa33cc45687771a36347a679c2c50ea21d5469282650e561ca457b85350a7a243c4a289e7146a0bfc68d8cf30cc6)) (q (ReplayFast.packedGroup 6 0x1f842a385450a7e29fc5d58b45069e0a6c5ee8031093e02fc0c7818b0f1a114c3e54b9b8dfa1d6c5608b9b0a7e289432c8a75136d2e6e5d5865914ea2d1637f89b895ff1bfc202ca35037f14fc51341598c1a15640ac81bf14c21e5c4fa41bf837e1e5c20289eb0bae2bfc454884d079e321a57fcb65190d1e1e2b3856d087a02c2202c7970ea6160c20287868f2f0afc3cb478799261bca202c753052a1bdc1568797187e31d4104c4b313c906fe3a989f106860bfc15f8c150e56292c45488ad0efe2dac3bb8bc306da06fc0da86f30bce294c4948afe82b318342ac878702b20822184c467145508263ad82651582271c1a782b111ee22a43f0829b1a4225ca0acc159166e1bf410488a9109a1f8437e875b061228941e78a2086132b041b5826506120f3c4de834f05620a6c05e8c94879f05ac5cd4309958209944e0834f05620a6c05e896c84131d6c5a241598eb61bf462986ff11522dac45688ab114e1bf43ad8c55079e21c43f4826515822fd432c82091446319c2e68c4f0aee24a40c688f9136622ec49a89b9080a32340c8861d02b21e0463b835306120bc21e7c8a9114e22ac62a8b6b0fc21bf43ad8ac104ca2fd432c8c7d069e0ac4633829b17ba2cc4500894b122e28c405f80c1079d31f64d989bf0bc22dfa62ac75b18b10f3e0c7818b19020f3c5364c53922a1e842f3828497eb294463389c08f431c9c5b2865b14a11e1e5308a270eb61bf452c82650f421e1c52585711056229c5a2cac112291e1e3ad87a10dfa29646278c5914a518363068981131e12c44be45d38ba62c4c5b2408d811a1dea306cba10f0e18345a28bf5145131261748728986f213c3ca4bf58a7e1bfc51b4b4597ea0b1c3358885159e221c3e98c7d111a21c42ef8bf90cb22d143944c2f80f601e434b4b458cb2099463786ff1282242c4fc8a1d0c3a15040658b4512c530a650184bd14292fe637e8a248c970d4433187288c9319243254bf5896214fc37f89fa97571bf437f8a328c1b2eac3068a2897e7041c2b6460d9756281c2f089511246239413286fd0dfe296c51b8b650cb211bc45488a7115622b43e587e9103a320443882090afe18741e78bf301961df43b180db0c1a0bda5f9c2650612035c17a860d8c1a13aa1e7c451079e0fcc21b4bab97561bf4163866b110a2b3c5b28a2497570b1c3358885159e2d945d54bb1894e2fe25d5c4b118912e865138a050962297a5bcc525091d29fe37f894489f715dc415430789d6139406d80d709f629fa104c30702d209340f2861f04112c46132830919f92b0e2b88ab98c32161a460c6fd14911e8623786ff14691e5e1a1877b18d21caa3c3ca0914c6131c4b9408d8ff61fe43fb877f0fd22b3c6678bc305e20234177477b85fe31fa345c9e7112228ba335c5df0ddd169e2f586f88af70b2c21845058cc6091c28245598006319229dc4ab13391436186862f0e25142e232862916f22aba282cba10e51132e2f3859c88ff0b2c09f837288f3064c5ee418d8af606342d64457874e105c1e044538afa1daa1f6cd1302850f760ab85a687971dfc13f43b582d6341c65342bd8a1e144406584850f0d021e3c287c906160994043422f86161f4456d8acf11421c9c22e87130cc2143c288862f0195000e00181b992ce27f42598a1e814b0d441a9830b04ca0b1457380a107be09fc499878f0f02059404d84510ed60f2c68e408d95ee1ca40b2811b0452011e535865917e5007e44b87de8007000c4aa8003098a25f2001c797061622f41328003008e007c61480a50eb202340dc850708ba22543f38acf05e21cac57b872902360ed20dcc961011b0c2c13281b9058a30a44f1808d18aa1caa052cc2906160294117853d0a760af4283845d112a2b3c39483b591da24ac13288950fce0bbc11482f111361dfc2ad80690f0629ac3e487a51a1211b467280df02ca33f215ec0a512c108be185872b114e225c22e87130a0e002450b861b0e0628520f1c3bf0b410296614830b04ca0294395808d0373141c0268b1108b90236162808d04ca2b0c61488c9120e19aa052c2c5011a0994561830b1152229c3bf88970fd2156c02683df199e117438982f105de285c0b2850b0c361e1466e87c908f1007e18582650686007c4f1850708ba226c3bf895d009b0b145a1401f8eb2007c026822f12c224ac476896f04ca0c2c22e889b0efe22543f3889d0faa21c439281b903c60294317824d0ab21a52052c26508ba22543f3830b06a6029429d89330f4214d404f80df05ea226c3bf855b113a1f541f6815708fe1f2a0f1c283038206f42ac84b70d2e28120dcc2650616156c29a83df04fe333c65e8165013e0fb2026c30b04ca0b14046804d120e141c051845d01ef2c4413f408d897624fa026c265058a2b0c29a830b009a117444d889d112a1dfc3ea87e70ab60f7c13f8ccf08ad013613282c515861c9429d850b0a0e155c46484cb142d007e1a7830b011a334c0dc889f107a230400f84f711da2254567872704ca226c3bf855b113e20f440087e706860d441a986ed009a11a425b83d90f96139428284530746182402782bd12650136393877f06860d441a98265142e2d9433080f6803f23b40dc889f107a230444a8acf0e4e1f9c44d877f0f7a0d0c1a8834f06a60c2c132804d0096013c0b48787045e258404f84b7076a) (ReplayFast.packedGroup 6 0xc2c13284f90a82150c313889b112a1dfc3f38acf07be333c177864b0e52059402346278a861504185826508ba143426a85010a060bc43b487ef14d622b432544f9814a10144a8892311ca0c2c1328a3709f2226c44a877f0c0609fc50c80990f2513e6052840512a2248c472830b04ca154c41886030fa213e2301c30b04ca1f9c56782f10c962bdc08d8d008a0b02942028cdf0a09177e31486908a0b0294202895112462394185850515b6228422e87130a1a186c2ef8a370a8202822efc70314b51416202830b0a0a14fc514450584ca09fc04c8a370f26286427cc04d12e110161858265058e177c3358887111a221444b87d30fd221c4567845d0e2614342ad8a770c96304c316861b02ca101417782f10e52189c08d8cdd14e62512202cc1304ca0c2c2ad8725185e1df404387c109aa33ba0acc2ef0c061ca2052ca5f058e05641858265014a285c026896e814b0b1c132830b04fe02643c9840480eb023418582650ab2154c5d08075014a1cac45488a70f7a1dfc3b988970fd21174389850d05de0bc430b862d0c3613e407a82650616156c17383df04fe19ac0b1816512a2238c3b4877d0eda20643e0879d0b3a07b42e1806300ce091c282822519ba01040e484fd007e1dea052c0a509f30b1c51440a5814a22a43b9866b145102960528727128228a4330865b199e09946378351069e0c2c2ef866b110e223444b877508ba1c4c609862d0d121e04065802f8f6e00bc63d40758ab202345d08ce100e90e8e22e850d057b144428780ca8143140428180ca80eb0c2c13280a504fe028403a872b1152229c3b988970cd611742428a1880eb0e8c03a846f09f20af445488a70ee6225c335845d09fa286227cc951127e19ac27e84f8857b1c9c33083df02ca333c132830b04fe31bc45c8933057a19ac50c8cbd013e13f4065876708ba0fac2c0c8951002139215ec7270cc224cc3e1865b16ca0d441a98265061609fc6378887111a225c415845d0e2616041d08c130a021a1c0458d1c80eb0d44667826518de0c2c03a88a9114e1dcc44b87e90cd61174389895114321444287861b010d01d61a8834f06a60e8c3938b65057a196c03a43a39246129c483407587be0594667895100ea19ac0cc888707461ed215ec7270cc22d941a8835307be05946678265061609fc63789330746221c3358a19197a0af465b845d0c171fbc45043a384ca0c2c13f88970fd211746098cb6814b0c2c3e88adb159e2284447872b0e4e2d9422e87130a1a19ac3308a5b0c5a239449189510196140c3818a3681430c2c132855304fe02643c980a10e56229c44b87a281430994185827f07be05946678c6f08f6028445488a711561dcc44b866b08ba1c4c4918951146e304c280877d0eda1f043ce8a070116029405340a186a20d3c1ef8165199e0994185827f08f622e43938b650cb61984050860b08de0e8c3da819900ea24cc01a803112461284410866a80eb01d403c89510bbe19ac56381c887471e643e181ed0ef60bd43f587ed0f9620542c083a309d51dee06d80d7014d182e1ef8165199e0994185827f146e182c3358c1309f10286393866116ca0d441a983df02ca333c132830b04fe31bc050809b0c1611bc419889b112a1dcc400866b124625443c680cb0ed61404067460d80de0312305c35106a628dc48789450cd624cc44387e9196d056656d888f10ea178c502408d8ab21834046899102b21bfc4c1857d8a7e26022a3c2b312a9114e1608b4282b31d4c65f898d02b225ec17f834304ca1cac456877711521dfc13f836f013204d42298c8f12fd114e3a98525092a15b42b3843d083202c20acc75304ca2b044bb834f13021d4c56089770dfa262c5b288a90fc2056465f829a82b31d4c5608cc112ed023630682650ab205642298547124e254c53089f506860bfc15f808c8a8f2bfc3a986ff0a8e182c2be87d30ff22794345c3430ef5182e15f82c5056231822bec5470ea615f430589e511222882305c5430a82333c3a9853304ca316434587fd08d227941a182ff0ef62f0c3fd87f90fee05943e587e9159e0bbc32587290c16196c0f68917129632d23fec9e314260d0c3bd865b15f61fda345c75318b214942b1844f13ca288c1a182510ef6173432d8b9f0ff915f64f3868b06861dec62c87f7165628c22a3c2650a8e151429f89e7121e25141a182ff057e1dec3fd87f90fee1dfc3f48acf178609fc66782f10c961ca40b280f314d6196465b445388a629842be8a2a91d30e941e0483994d624cc282457d8a7e28e42a285470eb615f452788e912a6249c1328ac1138e0d3c15888390fa229ec567829b0c962e6a41cc16b04ca0a0404c87931436028c4b947938a2a123a2becac118b2271c52b834f05623172229caff0eb60994560845310720ac43ad8ac108a615f43c988a9109a2fe45108b458bae0f3a3c9c2650eb62b0422988390afa29d432c8bf88a931e4c2a44839937a2d1437e85d7138219642b88619079e20e4424457d84ca151c2a2853f168a0d3c5988bf511521f8414d8bdd0062127c05f818f03161f2c5d585710afa25245364bf58a7e29d432c8baa973729ac24f80bf194e1eaa229c75b15820dac22982c50562318429f8b4488a71d6c62c8ac104ca2e6c454877f0fc231bc2298a7f069e2f740c98a2294ff1d6c56089b688a7)))) (q (q (q (ReplayFast.packedGroup 6 0x22cc497830b04ca1174389850d0c2e18a44c380070e4e22a43bf877314ee21d40b18caa800f18b43308685019621d45478c12800302342ac8047000e00bc02e8001057e0ac402f40658616099444b87e908ba1c4c286862705e218b4030c0f50f1d0006043807516620c2c1328061011601d459880010fa20192000c45d0a22143428787850f920c2c389861b09fa09943f38acf0c060bbc325800103d9019603a845d06160994242827e80c3019403080670a82341203acb3100ea021e45c830b1292021c4a58c590bce1d6c49c868b0ff61fe43bf889707be1c4c0b18b90810f173432d8c1d185d01d618582650aa601d4043808b91362254450877f0fc21f9c567877707be333c17782f10c961ca43458165023619640f687c900d200c414d8504810f20c429f890b0c4d01d62a08af7165a20c202ec007005e017403a872506860d441a786ed061609942a9866b0a0a022c04e889b113a22543bf88710fce2b3c0268cbd07be09fc6678165013e0284666862d0c36032c2a0808681430d441a9842b12661e240658767104a115466484cd0a7e32da04ec343069e022c282866b0746151453f8c6c80bb017403ac343069e017e162807480bb001c1a18351069e0d4c01786ed061609942a9866b0a0a022c02f805d113622743bf887107be09fc0b280990f26027405085410a7e24cc3c4882500ea2b9c316809b0ece0fac23a87cb09920e7422a84148143279c05289b8813b333c1ef87251826016c316840f199901761a78343011614143358351061609942a9845d0e261434316861b00b6140c60980f50fa21f9c17a805d0a8a24cc3e181ed02ae125c3d5407592ba1d6c678405f93c602944da405d904e287202dc78f0a82032a017c007080a253c470891f005e01d4185826500b6226c44a877f0fce2b3c1ef827f199e0bbc178872915ee059404f811b04521e34034876b0f92336202dc30b04ca1174389850f0a2216943c2876910ca016c31a88b10fa21f9c56782ef05e21ca457b811b045229aa02dc265009e1dfc664827f013e342a027c7eb11520562017c075142e253c470891f061609942a9802f113622543bf87e7159e0f7c13f8ccf05de0bc43948af702ca0264044811b04521e34034876b0f261f2451a81ed09be331a017c94f11c206fc4184007861609942a984f90f2e00bc39588a9114e22ac3bf8b6b112e1fa4438855b08ba1c4c28682ef05e2185c31686290c3603d402d876d0f0a1da43be804f0f4a1f2440c82b10a0a017427e805f013a07b464b80630cc608943e580df000e1e442e685b110720f8c020409d8efe05940ab828309021f2a02fc06500ce220406f405d8f2e0ac428280f500b61df45b582650aa6033c3c785cd0cb6063407d405b80b6017402f8939011625243ad8c6718b2320a027c77f04ca0c2c13f83df02ca058c07a855b0f7a154c3b687850ed21e743e4881903da018c0338663048e089466e84fd0ef6013c2e18697039200fc020404f8b3a1bcc3ad89ea805f13e43cb834f011613e401782c511da02840278895159e1c9c33082650616226c3bf855b109a0d441a98a6b013a05ac2eb8629076a162204ec0a1112a2b3c393865b005e1e5c067404f912a2b3c39386610cb62d9444e8871005e0b141a8834f06a61e5c18580cf0bae18a4476804f00f601e434c404f913621342eb816b0b1215cc35e8caf0efe0994141855b112a20043f3889d10e229ac0278799101e0bb43bd84111a2d013e42685d702d616242b98575195e1dfc13282830ab61ef4535878d100a329c3db809d03322c24027824d07661a641f381c4814300bc1568351069e1e5c185826508ba1c4c286862d0c52186c282866b0116034428180a10f0a1df433087c90e4e155406788a9114e2dac3f4818d03da0bd407dc0db09b21d8c2bc87ca81a31e5c1a7830b0e2618a4045866b0a0a186c316850d08ba00bc1a8835301a2144415e822f0eda1e143d287c90cc21c9c4558871114e1fa44548b6b055a1e5c1328555019e06340f682f501be027c14181b7037a16c4213869681a31e5c045866b0a0a0ab413285530f1e03ec07a8555019e196c39388a9114e1dfc5b587e90506063417a80d11889033e16282ad019e3252068c1bd02ca070416286ed04ca154c3308727114e22ac3f4887105ea1a5c0f684510f9220a426740cf8df21d6c648402f86a20d3c1a9879706160994282866b011600bc44d88950efe1f9c4008acf07be09fc667872716ca05943308a6b0f8607b417a80f301121da465b87670a0231dc067408b9272029449a402f86161c4c30d862d08ba14343cb834f0cd614141a88265005e032c3b687810f0a19843ce87b70f921c9c45488a711561ef43bf87e907be09fc0438165011613f43b580a708ea0fc43e583a10af210dc0cc868d0d1e03440e4466b9176029446145059202029447c402f86a20d3c1a98265182603d43eb87d10eea1f9c56782f50e4e196c33086890d0a14140f687c90f8a00bc034450582ca05440e144f9861609942a9891f11c2253c202872b1152229c44b87e908ba1c4c5a982ef05e201d407a84130f0a21943c0877f0616099445883df04fe18d40b280890c0a1dac6468cc90f1d10161a78343138627c4052c75b158101d6162896e808f02342ac8075014a101466f8505014a10144a8892311ca) (ReplayFast.packedGroup 6 0xc9402c4809851e0a2c2ce859f02161084402c21900b11ff62f68ad4804f0b7c01347f1847e0da4037867c8fdf1b343a58b148ecb18643b2447588ea322a3f6c6cd0e9222e207fc4f10e0e048407f80ea8fd71b343188b5084471d6412e838c82271ca457b8113044629aa3a0c7350e8227d2012c0250046162a3e7c8af12561e123dbc05110ce18d2140c585050103b605680af01d91ebe4968013002a004441747a384c60abc14c4799821600a2140c6b3050114b649e852c8f2f1e4437582990536064c05e896a8f23288c4e786e908f1055e1278a828017002c0ab433380160cca08cc00b02311926005864887c3002c1f04159801605623c1c00b197501ae005806a8073002c01c403b801600ea01ec00b0079082e005820a8a5b002c29646478016191a295c00b0a5518ee005863a8ef7002c5ea432d80160cb23b7c00b1545016600580588d3310841e0468f8a7e1c9a346c10301d51a2e0fb821a8d130cac1bf810705190e4608383908d0f0b6c5d741c188520702342c0af091d19ae146829105be060a329c45917c5189e41f8873096620ba301c5f50df515162a28b188bc7052c00e45dd8cca1ca20dfc53f0e5504562f681be8227044c08a872a8bb308ec0d645a585ae2b622bec6d104a20c4458a455b86da1c4c2abc8970ff1142e05e829e8a0b1b3c27e871489f31d4458144df8eae2c0a267c25108b21a5a0dac1b5099b0c4439d836c899305a468144c18cb21ca225ec5ed0df1003e2fa82e2801b1bdc37985f305c5002e007800d001620bc46784b3118d0ebe0c983ae81ef1b4407b8712896306ac2e0411d8dca0d5c14d811d0e5512663728357017702ec14d449795be09fa242c28f06ee0a42241c39b07ed11963f2829c86371db43f8831a8593175c16444378cae15dc3b8442b868a0a6220ac5bb0b7e19dc0d544058cb62c521f8c25111150fae3ad8afc87c70f4c2bb83e287cf1bac54443e58f5622521f1c65714dd05b60b68b9887c3190431f805887af01540298652879f1b44538433386620ccc02c43b58fca1b0a1d9c6550d510ebe42a85ac87470c1444141eb844a05440f543a182fa16721cec6cd06220afc0b582bc87330d141318bb315250d462eb85710cb2161c176cbef109621b2164c6d50ae230dc1e742bd909a1dfc2c482818d7e09f2093c1270085094e20383b2845f30dc2c342218d9a0c5c3198712838b15d4133882a82971cdc31486cd0ade1714370865b02961c9c0e285ab171e21fc42a8b6b004a1044425889710de2abc3898c2f0d2203f410280510856155c40d83e50081071639b865b0dc2052c39385c50ade18a436681c508660884437886d109a225c2c38711073208bc404849907ad08be208880509060eca115c2d30549088639b865b0dc2052c3938433038a00d43948221023e17142b786290d9a30bc34887890ede205c405822b0b0e213c44e8711081e155c020422b88660e6420683d70a7201020a5c65b0b8a15bc39b86290d9a22a445388ab109a2dac44b8871155e161c56484650a161c443898c2f0d2608140a58411043e03f43b487850f9e1ec41298a9302dd071632d86e10b8a15bc39b86290d9a071439388a91156213443883e10b0d07161e989410cb6171439b8629038a0f8c34841c5806a196c37085c50ade1cdc31486cd10de21b4435884d112e2b3c557858715921c443898729040a0ebc07e82210ed20712110c65b0b8a1cdc314822b044211944298692838b10cc0e0c11f14d506fe0d082d903b506f604d826904fd06de3ac8d1082b3123c248810f15e1055e5e28aaa829f15dc540411b8bb21bba08cc013002a00e207dc5411631033e33885bc81430284067895e81a7178c43a40cf92e212c44b140a18142131c06740d1940e033e2598a288143281c25a89f8813f286c04ec973097e2822046c28115a60462045c3bd172d021e50384bf12e101d625e84a713f1019e260897280cb28bc29f8a2080b728e429f8a2a808f25cc2638a08805f097435640078ab20234000898d000e23c4497830b04ca00bc023872b0c961ca457b86591316016c44d88950efe1f9c17782f102361e0c03487a50f92017c1418b11013e15f406f40478616229c44b845d0e2613f430d89830e06262a017c8f1116624bc18582650aa600bc4c7804700ca229c325872915ee19644c5805b113622543bf87e705de0bc408d878300d21e743e4805f07be0a0c156808901e6029c37b82c10eb625ea02fc14d03fa07b202dc8f1116624bc31387031305011e459892f0616099439588a9114e1dfc44b87e908ba1c4c28682ef05e203d431686290f1e1db43c284d90f3a1ec43e5815702e20f7c14180d30ef500be47888b3125e0c2c1328553005e1cac325872915ee01944438047113622543bf87e705de0bc408d878d0f5e343c5338a77029a07f40b8404786161c4c3428d0f10e900be18582651152229c3bf88970fd21174389850d05de0bc4316862901ea1db43c2878f0f3a1ec426c87cb02ae05c453b828305921dea003c34f068625dc4bd80a5131e001c4c68d0f06160994017804711361dfc67b404791e222cc49783a30a8a2602017c04711e222cc497830b0aa61174389850d0c5a016c6098adb111e00ba003c98f131a343c003405d829e05c2003c007008f226c3b9802f90ea17744be400791e2)) (q (ReplayFast.packedGroup 6 0xefa100c2010f1d33be630856499cb065c14c45e38bc61fd260ac6e51829338652b84fd14610d3602a80570675071e0b582bf038d0d2e1a5834d14d5199e0c886670b59337e20c841f0ad92d462bb8b5099bb0bf4089871513e71cd439d89f299b717a42de4c3b81ae30ea66cc6b90d6205ac2c44cd38c3615f2176c8910c320bb2305c30b151e182c1784ccf8922232c0144ccd898a287a665c04503ad3326188836e85cb0b94154480d8c32203212dc25b03e521ce00a8011002621ca5fcc61b17f1331e02c83bd0915330e05885648dbf084404044c78dbe27e436f84c712c531460bb828e907705fc40285a0865320ec2ae420384620202089c329064e016207cc3110e761fec44d88a9099a0dbc5498ba50406044c07c8c50997b0b6437c41278ada049c2b14cbb94460b74510814b15b228aa65ac74f196932de3328ba9125132d6128847e996305cc1454cad87361b542b78aec9957287c652c963098a27e2651c75b0ded1bb637680a085d722a445386690f960bac3084c4b834e066c2fe46a38aca1a8c2b343218cca288a18fc321063e016253ec5bd189616fa49ec3d30a7e27ea404c6cd0da2268a013c93d004d201649e8804864b24f4192476f927a2022005c93d00150cce49e83328c9324f432443e1927a0f820acc93d02b1004e49e8012802324f40084015927a0052323c93d0c8d14ae49e852a865b24f419646dd927a1dba022c93d00890f1e49e83c680b324f402c45cf8dba173c0c98a7d0ddd325e0df8a38992b24f4290851d00b11b6e2b886da99270b040de4117927a005408b4c8d8da2026c13f4c8b888e112c5b04c87927a05f41d0859f08422012642c34513e1320e4dd8193147931fe35b86b1068a0a6a5efc6b30d62196c2e58bde98fb1b44003441b8ace15ac20d80b0864724f419145578862155c4464b29927a0aa42df8b290b7931ee0be828e8c9f193c3484c77847a06aa291c93d0a46149c02c4c758e8a0d143974037927a004c0088015006d1d063a08a628b5f064c2e885ae8c070b843ac860298db17b42de4c67803203125b4c12916d13186083804298bb186c4d34c538bca16f2627c4fd0e2112d64d584b512ad31162e989a6896b12d44ce44718cca269a0cac13308e105be0c9819502dd30de3e0877c9827304c4cd4c15869e09ac1504c13972e26725fcc8710d252fd638886e517052f8e0a589a88c7724f42af81450c761ab25eacb9d165a22325dfc82b114e1cc25decb8310cd2eee3ad89a082ab05540f64bb387a619945c744718a9611c25d7c88d17572cb46924ba18cca24e25cfc1a905ae0a925cdc5ab07a62662482c57112092e664cd8b97894a26625c8c99504d6264a5a6c2af16990f961f2871096f727540b5897891b7236c4bb4b69812a03aa5aec2b90682050208cc93d0022046225dc4bb14252d662b78bba8013002450784fd14592d4667c8b80892f125c1f34b45927a004c00a801110892cae515897309662822594c12f078d1e0e11e893d0f0512ee51e84bb12d510de2e68436800306cc0004afb8daa30521a8c61906a1000e139800295031b84627457b857215ea1ccc6e50731242630089088c8b1d0c57d4623856619120b6c62302d9224636a8b448cf71b8444846798cf201c433d430788d20c1a440c6d516f510de374843690671b5454047ef8c521fba3a6c6cd106515f63a5857c880b1cdc20243518e8a0d42003c273000d15ee3718880857b1b5415e4399855e0e62261c7470af510c63a6843082831d34261407780ee0502484c6cd121122e636a88b895f71b8c57d4aab8e962aaa2e9c73d0ba5238e3a588e2904315c4410442b8dca10aa322c6eb177d022e322808a82db1b540b641c58daa0712591c7471a35013636b804c912315dc5ae48678d9a2ef21f1c5cb07c520562b888668383199440a41bf8dc606fa03dc07b03810f7639d8ba487371b5444842538736094a0ffc1ff07b9128e2518a3c962b24f40098011002a20b2584c93d00220054009820a960f24f4583478380261e0a57fc01702ee1dea0e5c03f0596072a57dc53916c92bc63bd887f002e205a573c5ef157d2b7e2f08c8495a70c2c07b4ac781460acc13f4aab860a0fc2551c2610b7d2a3e368830b0e252a261a287a288cb119442d4a81856205ac6578ad3178529fe1a08b5894ef098c14e4a7395fa00a2538c01900511ed6062881683331ed40cc4a6f8ade16b2533c2d30b4d254e36686210ae22a9c2c4894585fa058c14542cd82b6060a08dc2cd023524e637283450ade17240c988570b59046e363811a925f196460e8bee925b1d1c27b8b2f124f1d1c29a8b24921f22a459448e5807e2da218ac6cf062a0926288871482af09240ab48e38c5e093c34948cf8bce1bd2463c2b90d9e028c1888263092e2202459c1770521223e2f0803f05962c8a446c3050e25222e0598290885310a421a869091030d14544437584a20dd243fc28f01221dea0e8c2ab03a20a9a36dc6210b11174e36d85d2906718a4419858690eb2164455887890cf1b4c2ea876490731b3c587850710da225c5ca4833909e2274388483184d633e2417c46f184606fa414c305135d20962fa82d90de9208630c860e903326bc63c89d8902f0aa42ec82a6902b1b84394480b821a00b400c80b2900b0a3c145810b10090c9614583238646) (ReplayFast.packedGroup 6 0x1cec39889ef0cca27b257dc3631b46277c52789f5135a2bec4c84da38e56350c4544da182661b1c1b2823f1b3a0cfc1b08533047636143a08071075a170c6cb8b131a6a0df4156848f055202440624d9f94061d963b28a3e9ae727544f58987147625a46b98d248aaf25ac16586210aad1b1e03786c69b3b04cc038806d1b3710046ccc4f10202123a6cbc5c11b2b0e941304d9394ba199452b4cb593fe290e51084b312d1020e20c808282671c1c0994185830a086a421ca030ecb12ac51244b18bda12c2340c7351085174e00a8011022e21043fa85d30039053e0c9814e86fb322c39588a90ee61bbc5214133826604ac45a433782321a041be82a882671d9419b84f10266051c00a8cb509e136463ac8ac09b0b131c6c24d8f898e1b8452a4d8d88ce0b221c0c7350e6e297a1bfc38106fd040604981009b0b1b8c5144d8184d635e6233843691cf02540624765847608fc0368d79067e1bfc2e08d811b0a1d941ad8d8b11cd0dfe1bf856c9b171ccc6c1c5f91ad70b8437b4d499a1e29843a18a4491cf24841fd83ad0b86360c2998d6b05c2328c68883fb0e5622a4453884d112e2ae44738d488ecb35e411d823f0b820d843b287330bf2362616c86f69573293c52e8ab914c1361e47387128ecb170c1d686ff07f635e411d823f0b8234440368337067e22d4278853306c6322c39588a916d634fc2c388e714ba286c5308765141136166c0823f046601b40388d7f066e1ab445a87570a9e13c26c0cd79047608fc2e085f71af208ec11f85c1046601b46bf833f1b021ab26c1c337116a13c26c0c5c3075a1bfc3998b13098e0cdc45a84f10a66322c39588a916d634fc614890900cf019c50d48b5828e061c00c88b49aff10640c34d7d846608fc089837b08321ab26bdc0ff0ac921fe43f82a88673015402b83389af30e940a341738e0e05ca6bbcd0b14c21d144fa4d71909a161a6a3c8e710121cac45488a7109a225c2c3871313d60c444d141d591521dcc6b0417382e61b1c0098237160e07542cb816096bf281c51484b312e11b2e36586c50da226aa365ca630d9626b2363c133025613c4381840083ab1c0c0ea41f384a227aa0eacd7102e61004119823f00da006c00b83ad0782015420c80eb09e207cc3638b5f0e661ab42fc81d50ded2d7e0b185330dfe344419f85c306c61cac4548b6b1a8e2d7a6bac61b151d35ce63484c28d8f058c29986ff046608fc19f85c30bee1ab43998b13098e344439588a9109a2dac69f86c70b1935c60b9823f0036098455a4d6991ce35a452746538cb2194a6b7c8e70b161c4c4ea830b13451b6e36686da9adb131c37289c49a171cdc6854d6b9a22359c39588a9109a161c4738d6994ba18645304d67930e291c52489bd03822db463c4d658e561ca468c865b1a35358e00089aa9ac30ad43774d5f8d8a1b3c50c4d458eba1ab2679c61b175d322e4248c4b959e1caa1fdccf3149e1b4c50d41f383e6096e099812b09e107ce0098b07046e0582080c10101d505ce037870700e20da41b283fb02e6165c1de8d510dfe07cc12d854b117a0b561b185ef0be6312a12dc70300de01c41b481f306ca005c1b182d504b617cc0528c4b98d6343c63286d116c315641c1c9cb139e12ac4e9425b808a096a16ac07100de0d942f788bd08be1d742b480ff07061114356425b8bfa312c16a816104b6075a0f9c07100de005c38181a702c2322c0f9805301d613c4220844516c105ce037870700e20da41b2801b002e0cfc1d685c30782015402b8417083203ac27887030dfe14cc2a5844b191607cc69c8d4518d617e4696819b02e605826a2c37d0eb21bda545c7391a8a2a2c69f4d5d9a821ce451d4d5b8e72268269cc5c30e7e34e258dc265163520ce52c89db149629844c689c30c420c2c4194d4b934a26744d383e313310fee00d8d4b07f60efa1c3c563070e15926acc5770b59355e50b8467144d355650a85771425354e64189849a971c1c65a8d4a9aa3044c6a7c2cf051535364e784671399352e037801b002e13c40758055077d35262c3871119ef33dc5084d459a8a351e688884d16d634fc366858c9a8b22a439587310e72339a6a1c84d16d6350469f4b5f941228ac52e8b5f14ad350668888091a7534fe5248a21148e27fc69ec3d30cf534ee2c68909134e05ac4c54d39895a2c4a69ac6c51a6934de2a588bc9a6b1b1c5274a4394b629344828a6286fb0e041be86ac93e7015c1e0473f8e7e290c531473f8e6a1cfc522474193e61d02589ca5b149a295453181c116262422699ca490cca291a698c9f30e51290e39c8a429a5f064c65b4cb185be32c2696cd1111ce349c39b83630f4222a44268b6b1012161c5248a21148e0f8c4ff4d2b85be0a2a693c8e714a629645258a271a260d8c3328d238d9a2e3a690ca2b0a72291268ecd1b029633f667e8a209a3728f429c8a229a33289c29c8a40996b152c613464593da28f4511898914a225ac3228c691969345e5298cb714b1344e52983d314090d8e37083629a232f245248577148d343e39b87391481342e39d89f09a13152c25c4d0794b2292c5138a5f0dc615c43638d058e56340e58985869a0319645c44cfd8a7228ea67bc507147533d65308a6314ba174c5274cf38d9a1b3c508492192421bac3748a22961f26cc4e189c1137e2c3c4dd4cf18832))) (q (q (ReplayFast.packedGroup 6 0x7543954067822e025401b83bf02060da4038823b047e365c0338233047617f4022868680cf040c01b8369012a045c2cb833f0b8635f414582ad00ce182e0238b5e80cf1b1c41c8066877f040c1b480710802165c19f85c309e20404242860b17f6100445e875d0ac610641df801901fe159a25cc9d7103225e219bc73f0a9600540088681168900de04a835b0206045c2cb8173066e17bc2f385f310fe12e41b1873d05aa152c0ca8015002200dc5a2801d19571cdc63e473d85ae2bc225cc5e705ae165c2788101051e129e05282d4866f02541ad810302e60cfc2e1873d066e0e0465586c70972152c00a801110e6129c4344cab9a122c2633e8b08989727746b1898e866f045c04a873d02e60d6c2f885e5035a040c1ad88bd0a96005467883368e7b02541ad8103022e165c19f85c31896182c39e8bfb87021b1c5d8c07517f51cf645e875d0ac6106422f8015077d182e6c286cb0bca17a443f84f101aa0e04645860b1762308a1c0c38114c61cf45304c8b93be001c4d6460b93ba296c52f89ab04ca186c3054c8993ae196c4ed4c4b9aa20b3c20b828f020213c2622c9df14c626444d684c7000121fe20b83a7077d1e464db879113010b0e5208a3d147e26ec0a78984846f044c14840958dfe040c1b28173046608dc08b8597012a0eec1de806b091e02b405583350436016204ac0950a66040c1b2823b06c2045c2cb833f0b860b0c2f785e70be60d8c43f8a0713be286c4fa8a61135a1b5c3a28006940f342c1b18a07188a1cac61188a9094a126c5b58a010cf6280a622c3630e5622a445688230eee308c23384a5145227844e5899918be25f2611c9cf18fa267243fc2d310fd11f61b18a070d9e1cac45488a71046225c38a871308fa28a430d8ba394062bee2528a249453289c68984a0940f0d8c50a89cd13c627dc50b8a0b14260f4c5ef8cf2896b186c51242c3812a14cc0818365047608fc038833f0b861d0450386cb1b2a36142e085d30e5622a43b986ef096a01d416189e2940f025450381168d8b1b243628a1a940f040c1b2823f047601c46ca85c11b0a0d843a085330b2e0cfc2e1887f055a0b44363883913be286c4fa89910d923222473c0a9012d20e66c285330d8e1b145d1475f9896221204ac10306ca01c420084f10dfe040424780948d8f296c5038a2914aa07041e985ff96da19ea2fbc9cf139612b6259895a826727944f089ed07c627c2081c06f0802096a04ac361022e165c0b9833f06ca01c411f823b080213c406a81010206006404a82a91b2a170409981e3157a0b5437884190ac504ce15685970b8604cc1488339077d04ce3a083630d96174c3778887110a1dcc3f48acf0e5204cc23882e5117e23f449b80f913bd0b9613282ff05e1040e1b28071080213c4080823b047e165c03580ff01d60e941dc81030b820a4417285ef19860b52172c36306ca01c419f87410d96174c172875f016215a425642e586ca08ec1b085f105c9174e50c89dd14b628a452a89ab04ca119c1bec57718460702172c8e705c909e613c8c7d139a27644e589d713b620e44e94279935226944cc89a1134e20e44cd41d78dc2295a099c9ef038227b208bc7070dfe04cc3638173067e17dc08b85d306d21fc4038823b046636746458d9503ae1d6c2e08d8283af170c1d685331ad233d41c08d0717ce17fc57d81d719ea0e0439588a7112e22a442686cb06fa35bc6c38279135631144d141d7891e011405680af03ae01ac0bc83b700b1322e36385d31b420da25d9c6b10d721b942c389bc95f70ab416d86cb06f9174e36383ad06b62bec2998bb3014a152c2e94bb395f61b1c29983ad117a0b5c560837b1766170c2fc8c6b1a5a36940e6828a976735246b4833f0b8617b42af872b115222ac42688710bf6058c145879916f71564589c8091a711e665bd89948bf7162c4ff8a49130e28ec56f8a4a8abf1b8c6554387898a258a197c6c71b32100421c8386822f17dc09986c7067e0eb42e18c8b0eba045c1b48071047e08ec1198d9d0d5a14cc2af8be71b2e17ec2fa848f01320fac37b82ad0fea350c40488a90e6234cc6a0885115b611c45e5832f04fe0c2c5bd447188e226922fdc1330d8e045c1b48071047e08ec6ce8c8b046617dc3ae86ad1b2e2f9c2af8533067e0eb42e185fb0f261e6458983951afa1b2c0238a4d14b6298c5038a2914aa1cd63108bb2808f1cd40234b1397ce0b6c3fa873516bd1fd652e89c7135a28ac52b89730cca188c5b787308f3308cc11f86ad08320f0400c8be7067e0eb45898d3506fa0ab41ca8d7d0f31045e64585f70d8e05cc19f83ad0b860d6c0528da30a66152c00a8011168a36143fa811710821b3439a85710c4234126d1c13319161b1c22b8da309e1369e1e98b8e9a8f0b3c4494c8b8d8e322c1b480710a9e3672645c5f7067e0eb46454a8b86c635746ad884915662a2a69cca4f0daa26b2645cc8b1b2234e2645c5eb11792bee363848f0202115c27845f782661b1c19f83ad0b860d941b08071047e08ec6ce853315f636542fb85c11a220d8c6d28ab99aee351c52789ad0daa322c55c4da5891e2af405680c48bef01c46ca85c10bed368e08087929b4301c42a74afb8d8e0d946ce853300e20d8419f83ad0b86153c6d085f50bd61d5c1b18b0115f62cac6d1873b13d5368e6a08849159e) (ReplayFast.packedGroup 6 0x271a2b5c487069e15aa2e7c9df14ae29744e3866514e915ae2b589d4890f121c4de456b920a2762243c9c1176a23ea242c9d513b21e642b8858c88f313c42b281211b31117e4ea834313d511366888587176a08ec484870f17da27621e1c9df068627d21dfc9d9068627ba1c2c16b13590e0628a83c2847708ec38a886717a500be383802e86ff0de439b809e86f328145138377896625ba1b0c3610cb61964528436194a6199452c435b8a961132191c981095625f2184c5ef07810ad666a8a2084bb270430d89c283ef195c2be402f8e0600ba081c9a9134a266415a899c806f21e44e7402f806e13b401740d381a629043a289e881a71d0c3a389f080eb0c2450d402f805e165c01b833f0b86040c00c83bb0dfe034c03a85e70be6097434081f70e6635dc560868683ef0d8c3408c8b06c607da190c9cd000e266a12ec10d04ba0d841698af0830b061416786cf141228ac52b82b514c10b3e4fb8a171416284c15ac3d317bd06161b181850e2a297450d8a091456295c530866507a6119c59d8b50830b0d8c44d8895103e2b3c0c2848708ce1ca41908a24830b0c8c50a40758dfe165c20f84f3067e170c03a81850d020e04363837706f6027c11fc45d13522e544d341858bd21a040c283811b0a07de1bd8c23000e2e620c2c381188901d6279810d00ea09741b04075867e3544445809f1abe337444a8acf0bfa361461480751a62196450b40d3820600dc00c86ff005e0eec2cb841f09e60cfc2e185f10bca17bc069851b03ee0d8412e860b0d02363c36382b506ee0dec0c2823f08ba22a44c9847114e90976059848483ef0cfc069851b00b2006427982cf00360dfc399874104ba0d6c1ae81f7002a086c22f83790ad50dfe340833f0d8e0ddc1bd809f0e2a0bf4149825d06b61a2a1bdc9cd139612944e742cf867e35443a086c70d8a02cc1674377912a2b3c61480750647070450942cf9aa21d041478291055a363c3778887110a225c5678cdd14ba177452b40d38a62034c086c10d021e0a42081c02f0b2e00dc20f82cf0a2a122428f83230106179c0818361090a0b52081c5e70b2e0b540058102858f0b4414740d39b1e1cfc365855913b2277c4eb89dd12f226544e58665058e2a7456880d286d3273c05e895a866f352c4d4432f94ba28245158a5707c62982191c037005e0b3c28a85ef11790b3e0168036805f1c0c017429386160c144cb423f93be271c52b8a63132209ac2e7423b93aa1efc4f541858fc21dcc37789dd131e295423c89c482e7044c149410386c21d845804073962601ca017c173005e00dc20f88e90206147c64a84890a2a13cc19f83ad0b860f0400d823b1a9208fc0c28d1106c631ac6b28d270e9a22a45b58d3e830b07dc2f681850fe212c20c2cac11a8e0e141bd8184847f0d941b0876100de1bdc33e82a305b217042fc423b83ee170c2fa85eb0bb20d8c11d825d0eb21bdc57e8377030908ee19f836506c204bc55e8b1300e607560ca8a450e8e27d20cac73b0e7227a2039c55913b227544ef862100e505ce01b81030107145445e402f806e107c47481030a3e3254244851509e60cfc1d685c300e201b411f823b0466020c0b98019003617041b188bd032a00bc6b48d490bf231ac039880902f21212017c759005d06561b081950bf21d846c441958bea1ab437887b482e700dc20f83c0822f34d452686cd14c5040e01b8095883e061a039cd110e22226c44a884d159e161c6998728806f1c0c01b406786460a4201bc707006d00764908847108a210400e8073105a1cdc0a7804796da070201bc6ff012a040c08b8597006e0ef402385ef00ce0da40388401016236642a7875b06fe1bda033c5e70016129a023c117006e0ef41dd80950206165c0b9833f0b86011c1c0806706d235b411d823300d60cdc365832f0a661d7c1df872b114e225c0ca86ef055a332a0cac9dd14b6298c52f8d751355019e1c083bb02060cfc2e1835b00ce14cc0ca8d8f117a1cac2a588a900222c544398b6b003a210441f83d3170106561ad8d371611011e08b8037077a0eec04a81030b2e05cc19f85c30be217940ca836900d60b3c29983370d962d7c0238d8f03a90cde0898b7c859f040c1b480711b35065608b85e51b1e17c401b83bd07760254081859702e60cfc2e1835b065e14cc19b800b0d961cac45487731b1e0cfc36386ef117a152c0ca8011058e01ca005c2cf00160a2a197c037012a019e19788bc806f025408b85970b8600dc03385ef0bce17cc490833f10721a0434385d284f31a046a4855904f2277a41cc2dd05160dec57e44b59aae119c25a475d9242352439588a9114e22ac5b5889710e20b0c40c8b0f0eba1b3c50a8a1318f225fa40cca5d138e295c63c89908ebb1c542838a151822285a343c75d0e6e277c52e89c7143628ac52b89910d0e26b23aeca5913b6289c4e18a53131a26a468982650aee19941588bc08d0f09946bc46818d02286c36b89ac8d031b44367899a8ba71a042e9899c8d032f2c00389d91a9a26bc4eb8979086e276a2e9c9a9132a264c4d3899b12ea36044d243bf9ada35846254067806e35b40818369047608fc0388095022e0cfc2e183bf0a66019c36585d30702365c363872b11521dcc3778a6500ea30022e9c6cb0a66170c2f885e50c16174a2fec0871431174e6b685d303ab)) (q (ReplayFast.packedGroup 6 0x1d7e3b086f68713052c4ea43818b9e22a4456884d16d61ddc25c84c3121205ca016c0a1028e007401783ad0b860e041c485eb0bda115c1e0805508321c0c23c8d690a66152c2a68d95161200b458985e30eb6029437b8be70d0e0ab4105873d0e6e293c4e385d9145629744b988fb0fba0f9a39ec8331351082e10585688bc72c4c2f587031ad217b42e18d7700d62f9c47f820b908e22a4426848511f6001c4d1406b886206a4152402d8f261c0c23c854b0a9a2c242998d69005a02b41f58be7041601ac6bb8655156e058c47f88a911562134438858b0ebe292a1c4c0a1003a0e041d685c30bc617d4184875700aa10642b1856d0a661c0c1b186f71a220ab409382dd014a0e245898d450caa17a46a188a90e6215ac424885115662b6c25c834f11b5178e05081470f2600741c083ad0b86115c1e085f9083211e4299854b0a9a178c39e87f50eb635aa3fac70306c6344455c845f078621040a58d268e7b02b41f5806b067232c20a3c01d028d0d6e2ec87f482e726f41a78d66805b015c169822b07d60b3419c828a803b1bfc05085f30bce17bc2cb802d077a0074244817306b5129e34389df14ae29844c889ad138e17640c9865b14ea0ac45b8444398fa26a44d2897512ae264c0c9865b05760d3c5b88a7486b71454101c5e705a905ce2e1820305ba05ca101c51509e61d8458086f7055a1c0c08cc9211a9231ac1b080371152229c45588ad0fc22dac44b88710eee1ed416184b9138a2c3c261891d0d6e080a00ec02d0142007408c8703094e123c04c85f30bce17bc2e182d50eb6343421c853306f21cf42fb83611242173c611844306160d6a21cc4f10ac610e420044a78bce129a39ec737165513be4ba8b751325110e343892118461c9c454877f06b61b4463e827f12f20ac44d7435b95a2266208cc01d014217cc2f385ef0b8635dc38181190b9e248412f8c7d052626a44d28975132e220c4c94119814200b400e8703005e046212fc97913ae276c4ca89c913b2196c66941198bde179c33c82d504be123c1de85ef1a1a110c30684f106b61534630856d0de20a9c048811888871004277806f087233ba1a6c6d10ab1007601683bd0142165c00e80b385ba044c145401d805a02842cb802f0166110c38185ef077a18342f389211aee17cc2e1801d06991836058806f087a366200ec3bd091e02bc02c80ad0bce24842f78d770be6165c2e18d7b024e14cc3788b2b0bee0a2c48e891905fa08341b0801d1156058443881891a2e183465b861b13122d9c4f6460d93de270452888831315110e01780a10b2e17bc2f3802d016617cc2e18703080201bc2218439124235dc24780af008615941a6c76118d61bdc1568361006e22a445588ad0fc22dac43887770f6a0b0c25c8b0f09862474135820387ce2a52059caef05a60a3c05680b303c704a406240b38e061834200402d8142165c01781e3005a21fc02a805708321c0c059834d0e7a080c5e5c5e70be617bc3408bca96d317bc5e04a079756285a3aec4a912dd080e2f985e70bde0b5c1528203071a1d6c16a473d8d0217cc2f385ef1aee174c2f78d770d02179c2f985c305aa0d8c21882a5054e06245b484f10a66322c1b18a07108e32dc42044318de2049a059c41900aa21fc01685f30bce17bc2cb85830b8610c416e828b051e1cf41f58d490b9e248417e80b3012613c429985690eba17dc455834f10e22c3a218c0550b8635dc19c888b05220a2c04982ad0de20b4c09384f1124214cc2e78925115222ac4568b6b10e21ddc16184b9161e130c54a8431192231e44bd4bcb86fe174a5e0cbfd17631cdc5d5ca05094a289a2e9c3630ba52e46523898913da0e6c4d24b81943e2df6259896696b7281452084ab144d2d462558a22870f12ac1c34b4593322bc64ce8ad18966255a256c4ad139d2ad64f089e50966257254ec2510fdd1e663cc8a2a950b29842838a4094cb2eac3df4a5f8f7e2cb45ce4a5b8cb62e7252ac715052626541ee89c8949b064c5e74a198e2a0a4c4e9899517a227224eec2930fe226524e2c7150e222f4c30d89db0f7e27c24d5cc691739263e69288390e4d173e40c8b6d0b9d130e4ec8a5d147e27bc4c584c312d924564e5834313c1241639583bf0cca2102474c61b0d2522f608982db051515a648a856913b1221e6308566910b276449489d6881f276c00389a88403186c6088b950cb21a4c34880fd081e0802423c9d9000e269a422cc5d135121064eb834313d904a609881288d5b21e44e94129825213c2090c54d024213c22b4cb6513b500de3568b9d13be00dc4e94121824215a241cccd713e120b601985b0903f2a1451e45fd86ee2812113cbb10bf907b617a82f1044e07b23f8c31113911ed64e789b713ca0d043c8439182160e423ccca1f0a0e282a3a6c74d13691d7e2c5869303e707cc4c34039812200e23a6c34113c5178e0088b45162a004c2f1474180da19fa39fc629151d1bbe5348a8e858f26f40a589c283a3052c4f841cd88ce08ba0cdc1d105a20a940e6819b0076024416346cb888a1002105c20b156a35ec2a6854b00251b1e52686d513551b164e48345135d1ab64f28b5b13d11a2e08082908d0f2f2c5c841a3944a28fc1df8b0a82330a9c152803903460462305c34f136917a65048a571456176458e85dd96da1cc22ecc9df069e) (ReplayFast.packedGroup 6 0x2c4c6b4820a80d70b3403883b701620eec23d806d0a6600641d685c309a2154c24782db0e661bc43ad806b0bda0d8c242844d0fea22a445388ab109a225c4388cb50d9a0802035c5531ad211ec29984d10bf2168c2b480af0bd201ac45488a7115622b45f3884d112e21c43bb858d14ba26441e189f5149e24bc530458d8b86080436689d5130e292c6488aab137908066c38bd312a623544a48201149515a62e1853316260e4447782a717ce15a216dc58d0ad90b3647d8c2711f6352429983a5074e006c00c83ad0b860eec1db82db059a17b463584851b3e22a44268b6b121234fa166c9051a9217e425888ef0abe2bbc16642db8b860b6c02c88190bda20cc0bc88bc903324142fc881909611ae65898d691a921ae42ac8c23108e103c4e58d0113a51ae635c8c2b0b0e213c44e86e3139e2a3c4ce42db920a170c40c84b1106617e416d8bc4920b112c33e481985ae2062166cb13059923ee2a5854d002904ce09989ee9033078c15346538ca628fa39ac73714ba286c4c88a2b149e36344d646a5909a2dac2c38d3e8bd312140358be7179d12161b18a94872335a445488a7109a225c1c08a4f0722292a1c0c38111f6269a1c8ca4913461fb44f5438191f632bc4c540438dfe1c1c02180a10bd617d42f780290e06006c00c802f075a0e041c8818700ae060c0ea848505ba1dea242c1d50e66170c560853301210e460ea801b076e17d42f782230e662b041c8422382260b74111818305150e462f585f50bde14cc1d685c3012324840484385920a1564454884d09090e06050802f0052006c1d3870300861c1c1c285eb0bea17bc29983ad0b860e041c8822b15de06b40948da08bbb277c0eb855887230d8c2268d43115224121c0c38112490e162f585f50bde1d6429985c30dee2b0416e89210e062c4c2ac89d913ae25e469789ae80871bfc014854d0a960054381802f014217ac2fa85ef0a66170c3838385072235fc0c380550eae0eb466f80431a220d8c3ab825907d62b046a286870caa1cd42f443918bd617bc1b1875700320eb42e1848f0b1a15b43528391089a1cec4f589ef13ca27b44f086210cca0f4c691444d94ba282452b8a2b078619942ee8b7e870b17ac3ab854d0bea17bc00c83ad0b860e142c6818700aa010c1b183eb158211322c6c019091e041c5398042870b1d5c2f78533070a3002226c5cf0d0e1cd21c2c5eb06c61d5c2a983ad09a211ec247856d0d4a0e442f585f50bde170c48288a9114e2dac44b87e91a7e0e143668b131602173a1c2c5c30bd617bc5b58d3f109a34442fa8b1f0b0e16341038385160220642268909047618c407a894d0f1d0e165b58d3f1a860e121c8c39114e530a66148c4b894a3116254895e8e6b0fec6888c091a7621243d5873508ce30a64fc84bf12c51cd639a8a14981327fc50884bf12d130066bf856c97f701bc661468b8d1a1a2a5efc1e305552d264da8b4912c12416482872697a3266c0b5897e843708c410d4bcf8e562e845b2890e976727ac59289bc8e6b286c50589f70e6a284a5d0c9ef164a2702587cb6b16392c265848b211ab92c2639c8a3f1aa624a451e4ab993fe12ac51d4a9586c21c9a545c9c1068a27ba542cb650cb23022534c447089617020f7c1ef02c1191652988f30c89251639b8a52870b0e144c8490f990a270a479c9ed068a26fa43fca85142d1fb61888c1086eb29644f78375131500a638380288ddf26f44f583451acd194e2838a148bf724245348aa6890f288c4c089e5144a2e844db4147942625fc4f18a15174226d206ac36106c60b3c39486cf11522dac197402d936a1b3c4e340298dfe0074050802f075a170c0a3802d005217ac2f684570782107c06a8d49091e1c0c1ad84870bf5082e10586e51766271c4c986ef135d17ee39e8d6916263434278853304161b944bb89c7137a264c4d789bb12b20b143f6448785ae0a9c15281a700710d6e3818b131a92157c166c559108e103c4ea8979132a272432c82ec81ab115c1e0841f00ae17ac2f683ad0b8603520cdcadf1491035624787031ad202b46a4855f01260b740f18aef01aa277c5048a61138e29743298a4481ab03543668a3b149627fc5108d011491035606a85691152229c455884d112e21c46c389450bf503562998d1909e2366407f80d500da02041c582fd0e26226c44a884d159e1f9c243856b0e522fb432c89d8812735a46a487611602024c5278a61132227d42ec892f14b9024e6a480930d9a28ec51085391ae5024e0cd8d19012628ec4c289e906a228fa0cdcd691a9215a46b988a9115a21343bb88fb0985024e68c8539144226044f28351144900a601680a1028e007401783ad0b86066c2fa830908ae015420f82cd1626123c38180290eb22b045398921012613c41c185330ab202461ad83830e722a2c1a789ba8053123c38181d500520d8c58985cf0ab2350c4e989c9135e243c4e740298052343400b809109e20aac0d6807111e50b3618485f5176e015c1d683390e06170c1668b0110a307541b18850859b0d8c38185c30e661bc414582cd045621461c08037034624943328d1a833700b4050801d005e0eb40cd85c30e0620ce6358d271a3a34b20cdc5f9075a0b7c3af85f90b861c0c0cd89211a2235a46a48c6b1a4e32ec4198569196a22a43668d709067346c29c814b1475))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c2f4c6210ad71cec5ea430f861e17a221cc56b14460284560856b014217bc21c85f50b8617a649089f9145628945058a210c260ec41118b21121115ae05084390ad617a221cc515091e0fac2458d0d087115ae05085f50bde170c560830f87f60d8c68882a1061e18ec2ec8b1d10aa2164425856b0c16119c1d886390f29182e30589cc85430d8c68883fb061e0a8431dc97d140627dc4e589b308ce20c463c42a1963a216c42c87e511561cc425282a08c7326f413589d4854327344da809104d60a842b6c49f0f290c3e1b185cf0ba60c3c332846707a6262c2b689c08c27199451245e99426178e2528a008bbb31144fb45d38cca280a2e7c665142916364ef8a09132227d428d89c6839b24841fd8d1113ae29440e68a568b0f278c4fb89b50a3625fa0e6ca471426288c50089bf0c420ec413581cc8adb09ac67c85ae8ad30aec14e456793b625e45b389c88abf294c4f889c3149a26322a7ca5113de2704526898a8a9328941f3896c88230d041f3438388220e0a298c5771219147e6ab84ed1385146e1e98519949a2a342d74517942602445a444ed84d620aa273c65314b912c61498712812b014c04a43918722282223eca1f1456273c0a089e488c327a43df89d2843f2164438865f14de087c349444d82962902213ca6113ea296c4ef4107820e0424146442392b625743df89728837285c0a58a1a87fb289c0a58a2a87870964339863a877f1f040f543b993f214e44fe43a7928e1522102c8c51276280c3328727040a17fa1bfc46106fd0c36319830d0e250e464e587bf13c10e1621385aa81972c64065872a86ff18e4014837e832306443378a6e8707104c2c3437f8c720ff428b842284930c64124401d8b860eb45bb801c840b1c9c4538669112e22a44268bbd0db624245538a9b0822081407e842d18e2120a1adc84b112e254a175c16b0db5024e45382eb01250ce65ce825117f222aa197c32f066b015c41d432f992a122a187c9d70cca2762184ca59147e31cc34842e993b629d44e142db8faa22aa166c7e116d603fc58e82228337225c334819b18210aae4a0890b0a9109e62ca863f1009097e2bc85aa84ab10a4219886f16d619ea04ac0af01290856185826505dd04ee09d8a8283370c3418782e90c26032a0c3c59300390616185877882431cac393890f0cb623ca080c4b30f5d038e50483d3145502ce5978728812b32542494093912e3042041c515091501ae3c487cd04a9010e4c28a3f18f226ea017c215067900a62e183ad0086107c00e80290bce17ac2f681870782122428f851500361c0c3838d49005e048416e8892805f35243838703005e2c4c35c8391148a28ac1e18b0a805f157c04940298086020c113401d8052007404a8042803b010c00e85190052309a00ec06b0be6010c20f802903361c1c00e801b0032165c080802f075a1c0c059853101c602940c28113111506162f986810ba62da404f40b38a36043405940e38b8613cc12f8d7706c6016429880e311160bf411582d303120a3c04c818504f20f0c36789e30686273213ccd7706c20f0c42083bf138a2e346ac425f9aee097a071cd77066a1a042e980e305560a9437880c500de048c20d40e381c606b212fc5cf04be271406a86cf123a273212fc36106c6226c44a8b6b159e04cc5ce84b8844726045118a25136e064c6ac4201944a05e62528a14812325fc0c989b480e7269c1ee89ee80d7089c014c06b0086145428f8c9509120eb42e1807300521c0c2fc883305be05e41474029877600a2039c06b0086145428f8489083e13cc1d685c30bde17d4184801b0e061c1c048807311260b4c428407383aa0d8c5898201070a1c94039409186c61d645608bb716260e0c2ac8b091a42024210dc98911e61e5a105c56f163908060ea83631626177450c8b2d006d061e2f38186833717bc0c3418394c21b345254129930e27fc0cd8a3a82432c4c35c899113be26b42af8000820313b402140ff939625f450089b3149a2782071c235043501ae0418043805e00a400c801b074e028438186ff008601ac0718c270e0e13c407f8565083202c46bf806f00e2165c2f385f30d1606b408086811aee2f7c2e941018eb6159a071c06b074e006c38384f1003203fc1d283ad0b860eec1db8121025217b441982df0202038c02c8179117a1d7a080c0eb02021a34029866a825317e46cc806f00da04a433e84b1054e2bbc16b835a824318342b2406b874e1c1c27885ef00d622d46bf8c270eae0482035c5eb0bea17bc1d3801b0e0e13c400c80ff075a170c1db86a300d636640368129035a0aac428406b8bea17bc11184e680871c1c02180290e06028401782cd00e201b4035854e8167179c2f982790dc2316c51e84b7142501ae03582cd0a66006c00c80b307f635fc6b483ad0b86061c0c185ed040222a42428d8b1aed080668886a48307015c2e185f9030608046bb8b9f07d62f9c39e86870e69080602a82010672222c2f142018b862e7c1f58200816701ac16680190b2e0ee41bf8071016217cc29985c30bce121445488ad16d61ddc19780b30266082c12f82d304562bbc1458189016a0bf4442834308f9097e2e184b9123a0c1412f86f10ef5097e2b6813511d60dba105c32f06c61a0419b800704bd02ce3ad80b315822f2a035c2cd00da01c4035854e8403) (ReplayFast.packedGroup 6 0x1a1c1b18681068222fc49b89d711fa35344e48995135e27641a282af0cbd0d0634385ff1aee0d8c340834113da278c4f289b1107227bc233868b14e90d062ff8d7706c61a043508341144e184c1e58a2486831a041a046a194a2294c1b083ca8d1b284c50b8a150b9e0f2e30d8bd486830d0434688d9122e252c4d283cb12d51a7e50589cf119a250448589e5133a0f2c4b145879aaa161a1a0c3410a8a26d445d893511f226bc4c9895907970d0c1e5454588f20ae44ab43418d0e0d044e68995135e231c4ad434185261a341a088bb126a23e44c9854512b10d061a084670d3e10443ef87d309f6114c4d3469f92ae22bc476892b12da197e32f80f88d1b232449f8907133626d43a68961017a1082345c4fb114d19be3f087cb0aee153a32fc5770f95178e444841084ab095404f442184d60abc21042558bfe178c5238255149518ee458898c8bc718ec32f85e28cd70b4c37a465f8bfe052c1bc43cb860a09941e5441184d60ae4208464f8296355a31dc5ff0c1b106c50943538ade312c4fc899d06a626022ffcc270eae002c37945fb8eae1bea21cc439130115161a183ca88f30abc159895c80c32d4c03082f0889b291451d844d1479106e20d8a10884303e43f08b4c87970b0405183af879603e21d1c26b10561f7c2bd4389939a2844505856f0b0d0d4e1858ab0865f17444c3400b8dfe002a16ac9f70dae26620c3cc69164500764f089e5095627a2005c32f0142007416a8187010628f462d800b14ae294c2e1870314a20d8430d8b8914450cbe005801d05aa078c28a808308ae00a4210860d08f10b5600e856c812724841118a8d0f2100de1588d14803b028400e8187012600dc04182d4806f2cac04980a1003a17cc005803706c6281c1978cab0bed0cbe34389950e6e110a01bc00b0126028400e8c27014a17cc34083631aee0c846118b97006e35dc1b185f318f90aae67c8b1c803b193c0498b1300160aac5308a4f141228ac2b783d310ee2154255884b148a007404142ab8c9e024c00585c307121c0c3268d690052020c6a48c471b3e3194547889b16d6052c1b18a27140a0d845bf425582963022100cc7d1345066e32d8a608257196c525411980de1d0204ac75b0719024e0498095030e122c2e1819b014202542f9800b0126061c041870309e6325419a82ad05ba046204ac0a10bfe0b7c0cd80930016170c49087030c9a00a40418d491a2213446238d9f18d60d8404a812b07f9066e04980a105a6066c0c3832e83370284049800b0e06193401480830b8631ac6a485fb188d03564c289bb074627a2049c09f0e06028432785f30016170c2688093184e0d8c1b080d50e6e0b3c0cd89f9140615dc31d419b86c612b41b080d50e6e154c0cd8201144a088c5b682548403197c0bc419b8c3628940bcc4b312d903564ed8a59142e15dc36783ae81270d8c1b08a070e6e03544628903127627dc4e589f914061b3c23385770c36024c3948545067e066c115885519a103561b18c27140e1cdc1b0820102f21b3c06a89cd06860fac4f141798e6e154c0bc89cf119a242c5058981144a15dc12a88a9114e22ac0498b6b0cd221c4236846b0cf60634298861d0ed60f4440883f684ab1c9c394864b04aa0d4c155417982f212944e6417982f2197e39b857707c6215442c88970cd222ac6088c490c21080630d8200859f1b3c30582ce8ca700e4449464f813e3024381800b0b86052c20d8a050762349a2abc557144118e63a5888c8a3f193c38843af931a270c28f83ae8bff002c2fc43898712276a2fdc2d3029618e452c400b8e06002a2f1c5e3144515b65008a13094a288a2b1c4b312a9155e25489688a3b15bc10289811416258c4ce8265061610e61628ab0840b129460741a3939a00de25289ca801702842fa85ef00161ccc3ac8757006e275c4c48a47147a294452b89ed0d9a155a01bc0a100161d6439985ef1a22170c01b89df03ae28246c989f5173a22a45b58b1d145500de005869f005202843ab87590e6617bc2e18c27091613cc37082050d9a08ec44a8acf0346199401b420593fe08141e98a20840b29242ff85fa801710e400581e3947a05ce5a88a00801710e40058c6a82572c74075c35b10a9002e2e180a10bde17d421c817309a202543b284d10b86028421c85ef0bea05cc68880950dc21b3431086650ca6002c0ea803717aa22a458789e4812b1b844fe83b90e720812005c6650b8602842f785f50872158c0b986211a221b8436686530cbe1ce44c28a1f103e369c42a885b10b20eb442586690fca22ac36d845b1536058c6ad83e905ba226404a800b190626ec1a7826b182a15b4398400b8016147427881e301d604ac577465f8cca1b845bd82dd06b618e442a820b0445194e37089cf163a216445586ac8c730d6c42a88a7125207040c4833f045505ce4ea8a3b0dc21ce40b98b0116f517ee524845f038112de25b8a448ac7309c21cc4390a2a158c24586a1005110e621c80a10bde170c31c89d7148e29445098a0114ae27b41d8873b060a17ea31cc0a10bde10e42e183630bd202741b183fb0ca6280c4f089cb0c7227fa329c3630bd20fec6888653144227ac6998d3f08be119c1e9873b10aa2cec415465386c617a41fd8afb06c6188425289e5139e184c2b545e987f6286c4f189cd142a28442e785e88c73)) (q (ReplayFast.packedGroup 6 0x1cec10d87030d41086e37f80cb14ae1d5c2f782310c02086a065c18506c614cc0658577046235dc4c788a7112e2ff412b84a5104d08c63ab85ef0e06086c52e40cb830a0d8c29982311aee263c45488a716d6225c0658257094a27945158a270d9e0c14608882684af35dc5028a0913c21b3c1828c110e06280a065ca0b142e032c4fb42318eae17bc335870304360f2c21c4015802a27b411886ff14ad08c65098a470da606141b185330d3e18843818a50802b304c37f818506c6152c2a6853307f600544f28a2b144221cc34f873b1a4a0ff430b862111521d5c51287e10ce6095c58089810a3626da00acc4b0029077e0e889ea802b1bfc0c2854d0a9600544f183630a660fec50d85e908361a7c3ab86730c2e095c580838883b709ac61241b182fa09540ef81db046206c2327c5ef0df5163616f885e8a3b06b400b88ee8a232d744b144398b1a28aa030c0610ada15dc21c8bfc8a1f1d74124446d931a01344b7446b8ade155a21cc703174501862b6806106f5032e32d80ca80c31bfc03040cb8b9619ba030c74d184e2ff404e853317fa032c0308bb086a7129439b8a0484931cdc513406184e601845fe868106c609242f785f50aae0c2c132827306a614744fc435388ce12943d5895f12fa1f440264249861609941b182491896258c51081b70e0626dc309834f15c61d7a124c75b04ca09cc30186fb055a0d4a065c2730a6601845fe8681087209241b180cb000e17cc2ab42498eb60d8c57480068197099432787ab10562254453845d04922a3c110850f0c52247c470894f019510e6185827300c22ff434083630872312c1328963144206dc4db88f715c21d7a21cc30b04ca11ac4b189f90c0610e2235c26508ce12943d5882b112a229c22e82490442143c49d88c51206032a030c2730d0209941b1855309a201843548941119a242c4f28a2b0d5a0d0c17f873b0a1e144469288a9114e1dfc3e588970fd211b4235848116a60bbc1418781029a1daa354c3630d52119c132876513ea25cc17f8aed08a51d96252873b13c11aa6233826506c620ac45384a51a4a278212bc2570d510186139868104ca278c49f88c914360bfc39d86ad06861a7c6928413114e225c3f48060802b004400a87648027004400a8013107d1dbe16089588ecb004c43446a98bea1aa23afc6d7158d1d360c2822688431b9421043398cb20ce23a0c619125d07ae13181ea8e7b1d2c3f647358e8a34a2105c5c7041506463708190829f17340a746f18dce0a6c06080bf19c910861a284208887248422143a38dd60e8a155c6e705551636373858c86731d2c19c44a79242129a35cc3631ac90df6370837c884f1b8421342239242088a218c2d708611466371882e83d71b5c0f543a78dd2146210fc5c5043d01e648883a680d701e403546af8e76297a356c73b14c91a962eb880c8d471d0c56f469f8e762eba2b0c6eb118d0006139800088a71b5c22943c38ac20f0a186c6cd06191a363738b7e84171b9c105468b8dd22dd20c8c5c9032109263688248829f1ba40a746678aee199a337c6e7163916be37485ae8cbf1b3c627426984d23232311c26515a517fe3728c748b0f1b5c58845458dc2300a28dc6e91499131e37286ae8237131c08d44fb86d61512241c407090512ee244880a896b02240f641858dfe0612251c9fd13c22664591895e85cb0d0c5ce8c9b05c9125e36b8c3288e727943a38a1e8767075c6454341951a31e218ac739141d068e0d185d10b9626320d1ca050b9a25f20c2c00b0346061416e8c27059f1d6c37d425d88e62d3a12ac1770edd06160d1800b030a08fe16b86f8830b068c0c2800b15c907ae05182b3092d061661881eb0e0635243438681030a275c4e989cf1a9a09544ec41859a922484340823f14461e644db899d0c26061211fc23f0946284a11fcd490d0208fc507899b142e28542e7887906162cb4608423f88ce3524340836104ba229c44b84fb09ce08fa12ec87914ea26ea049ca23144e26042e6809283d71c0c25d86870d0207ac4e989cf1a9a276439c82558a722a020f5c68103d61e6450f89b7133a184c39c818483d709540d186870eb2248434081eb08ce1a0412e85590e72356c4dd8a3f12ce0d3c27d87df0c4509763ac846283d7002c507899b0e722ba400141a39656002c0d18b1704aa309c0d183411aee0d8c167825d13ae27344e78d4d135e1c0c4e4834513b6196c39488a7112e0c5433488a916d623f449b88bf138a2764287861b182213ec2bb8611062609bc13687850efa1f243b181eb07aa16ca12ec255184e068c1a082cf1aee0d8c12e89ed13c627944d8883908ce09ac53a88a709f60e8638189ee84bb002c12a8c2703460d04167870304b90b3e6bb82ce84bb35dc1b1868d0d4209746ab84b50cb62f5212ecd770d420d845ce8bd51152185c12e826b074219ba1a0c00b0eae1c0c2fb821b8cd60f2c1b18ab504361b3c509858714150b3625989e0843719ac1e5836311d60ecc3f087b50682119c16689bf04d6086a1e5c17d05be1dba166c8eb07960ecc3f0866f0822153c07f86bf12ee19942e882cc87670d0c39d83050ff6226c454836d111a1ca4121861707650f2e4b6895912be25542bb851a8683284c5e6858683471a041b1869f03461a041b1800b06821a7c2ff8d77173232f463e43418e06) (ReplayFast.packedGroup 6 0x27d427e89e2815328ac39d89e4802317ac37985eb00761634008806f00da02a407080c303562a8a054c01100da01bc3a885eb00761634163864700b2166c20b8261193e16fc0d5830f01d21c22008c5eb007616341638abf018e004405486470b3636545a5807100fd00462de84490cee0042063c5e50cea044a054c5eb007602a402a87510b1a16e443182d30356031c0388239012e039407383ff0e1218dc30a40e181c2239a074c0c301d22bbc04b825b0152107c02c491b8de61d5c0dc47f19332188c4e543d183260f4432e85b081ef188c3f880f68f1f1e3c4dd480b97d61b14394478f932625644d88b23135d0ff64d089e913760d141fe46db8daa09fa2cbcc69184113d60ad8a7c857b05ac2eb862905790f361e683d114d900260048a39148a13d450d43af86220eba1c1c5ed0de90c662f6880a84eb2d9c4518bea82770db41b78245027505b623484671439059e42586db02ce05b444b857110ce2a9c1c18275063220ac3c084750f1d043e05782d3162e0a3c1468597021e1252486c2dd178906d618886d1068a0f7407c88a10efe1f843bb827d036a10aa484c6e305820d142bd88ef8fc203e240dc9af151e264a3d9c7b310350fb62b886191a062d92088c9b113d6257413588ee81e3044407883ec85270a4c4ca48bf917e289a47ec5ed16c523be4f289ef0dd60f9c2b883b48bcb17942dd415f82be06aa1c9c24f0c3e1a4a19dc61f049a1a4a0abc61d02ad0c0618087688227179c2224109871a0e4c18f81130432042419d48c78a0e2862462cbd713d522fe37589c2917b2644314898c8b23293c2c88a56916b2974530853114ad183e3078a991b0d120e1298aa50905226652e8571149d223650f820b1475097612e882a842f0eec10b42a194a2289450182a11315222e530899116ce27d2444c5930051221601486ff0c99178e53085e313e121e6191898490ef0afc4aa487389562802421c61b108521a62558a0290b712bc4af4853944e12ac502485190a6152a423c4ab12c520fe4ac883b898a26ca419c95f095e27e2418c96b144612cc500482f8956257a413c6cd144108c630d82308bc725bc4e18a41144e276c2f18b5c846327c411889ee903327b44ae89e513c225ec23289b090232e444eb423193da27a411889e488cb0f4c3738193057602f423285ae901b0984222480b83420b645948bf08feb1d4c37947ed83e60db23f2c75905091f36170885e8edf2e143934447888e112c2dd4239846a08e42de458f8ede285a13bc84d0b1e09dc3e547af940a196450143c78ae2196401e42db888a2c1c1e385bc807b183c16d8728807700ec01e85be8f33098411e47838eaa2baa3bdc6ef12cd1de64d18263137908f62df85bb047a19f23b7c659142911162df87830b75110622284410b7511262de84490b7d1d9627d876e8ba7174c500475d8d5225ca33dc14b127226320e8c67b03a119e62bb86108a9717345b3437b9aee293c53089f513221d0452e433d9aee295c4fa89c7135a26440cd841b04c6076e0c983c283a307444f640cb93621d144e1409580a60cf2030c65b0785005661380950e0e018400a8c1303b6032c1bd432f966a27fc1978a4684831cac596871283eb278439d8544835f02f44ae41858eae250a080c01b03010256613870700c2005460980a5012a032c37f89d513ae276c0a589de812b309c030801518260b740c2853306c61bfc0228aff0362068c5fe870306c2040459581af03ea090c2a5809483eb0d8c6258a27144a092430d8a84835f2ff41b08679034606bc1b182fd064e07d43ae82430482152e19f854b0e611d763678c4b1446289c512861b0809152e4548b6b0eb904062a6854b002721cc08080128ebf289c3a289e48ebb312c111474d936e1cbe4d984b312b1086e10d8a228ddf098c3af46a992d625bc0a5896883bf077c4f646a186c21ca21f1c9b707c626ca10bc59f042e166a33dc361166507360e689be8ce726944d68be31345193e5b5868a8b9f173c50945e991ba246c4a68a828acf064c4bd455f93be27d44c8851b138d15162a289fe808728f44c285d10085151650085d312fa24e44d944e787f61c5438984e70c4233da235c46b11e61caa235c545174103562b3869108b2035452244398abe276a0d8c5f305be06c20d1c1a314a626242f08a00883b0b645ff4047808e19ea20dc2af056e25d21fec2af168d0f564de89c10c32270a1e5c26312ad0d7e1af88f306be1514545433d84320cf21e1cb710e510e26137876a86ff291c52589870b9a1bba1afc3610e5d0d4e0ea8726861f0d7c0618aee80a701540298650846308c44f042c780a605fc36e42a187a616ba12fc5a1005216720abc45902ae1a5a12cc6e707aa097a12bc2d910bd08c632b845907c6172c5c341db85ba1d6c32740cb830a029429980cb0ada1bfc0ed821b87fa28820edc1cd069e09ac20d83fb06c6119c10d846b06a6076a10dca4f033615bc5df41cd858e271a065c6ff030a15342a580a505ba1d6c0658b15043607342e185fa819702945fe81850a961bfc16e875b0a9a032c510887313f2171c10d830f0bea17ea10dc2590ce60f0c1ca811306fe1072065c4a50dfe0b743ad81850a9615344d98013069e17ec12c85c30bea0a841e1837f02260e5200ac37b06c6304c00a86ff0196284c4f68a570d9e))) (q (q (ReplayFast.packedGroup 6 0x1bf42f58611124214a442a84b90fbe344456c82ad098e0aac1a780bd0f2114a6688882a89c318444d18779137a12ee308811b0bd6291c37485f5130e0ac40c984bb05320d3c38089d48977184408d85c30bd6291c2fa89870fc6216463c88c0896f28844e7899d13ca260420f8a22894b27fc4cc89cb12fa278420f8a0088ff046c2fa82e30ea21bda102c2050b7111ce12d89cf143e258c239899d13ca26dc2cb8b24885f0d3c1f342ab92b6258c4b6895f12d609ac33282aa880f262c4be8d3d1301025e04b862687ff33b44d143518dc6287a180ca230a7e28c2176c0e50f1d046e3a886f2804b18642eb874516ce21bc42685710e821ac42c4816310da19a44108351080e1b9435d886b159e1cb42178a9f0ee6046c01287e9112e0bb42a184d309c2219c1ff81e705e20bf423f84a516ae24c447a8300894b2544491830088ff24d447c8301860229aa1ffc7450e821b8c5158701139d0b561538af30246041a11dc5a712c108de5ec8bfb06c9032e1a187ff18d211fa043c2bb03b500b65fe86c9010e2ff4369802d13fe00b45fe84a507fd00b601682d4813b14e44ce402d97fa00b4367809c8127178447f402d984e1d4c62c802d0ea61bf40658a250cb21c044e7858d13021a0c3588a230b9a08ec4db8223069e216404988ab09820ab43af82370de908ee3a98b0081971d4c37b87f5097612dc29f85e70b1a1c0401686830d6e1acc15682d3019617dc11d881889771d4c16e823786560a2c2ca82370e4112de37f8bfd094a27ea1fdc745173900b65fe802d1755089e2f98b62805b00b45fe86d30aad00b61138bfd0d9e1b245318a09005a1d5c25b402d97fa1b3c50486810d92298c0088a570d6e1acc1fd802d12e601140d8899108ca28aa16acbfd0dae255c5fe84bf05a908de294852b02fe08dc25d85a0844f089c308c75116090796359861f03ca18420dec17f0379133e2f084ce8cd7307c50643fb8d020fec2f7866a923b1d54231430f874a0c3a48dc63718c502061c783950466020247fc4cf11462e72473c8a30e4d235e35986b10cde2db4347465d8d621acc01e4401891610042784449803629f2080c4490b7e29f46ca8100870b171432e83850d210e6646b89e7073226e23eec2b104c6116c3ee8a86910b09ac1da8bdc91031ca459684b090eb1ce4516483b940a28244ff814b140120de32d868e905320dc4d047d98e7214d45fa45218a42005236ec6c5091e33fc2c0c0ab0c4d06b6169881700da04bc0d6822a820f041c0a4457989ee160460341e98af207a2362c523198d1ab62ce859b02fe0ef402c46ab815e149c24746a78cb225b2342c447088919f601288d48c8716f4224867c8bbb110413041279326265434381270f5516e64b189f9097e282a102c2050bb9127e4b485d712a9114651d85d713090f8e2578a408697273c13589b6817709ac348869308a2302c1a580bb14d5049e5678a7b11ee127c26340198032333a019cbf3024d00c6018803314ee23e2163c4590e9213dc28f42878b7226d2046c16b0daa14945bc848b01320eb404640cb8ea6032c2f78643058e167437a852b050e1c82065c75315fa26fc4e1865b0e02248406588a916d61bf41f189c08197032c405467793160b644e0464f882227e22f2c9e713060e6c51745b9894a26da2d3c3b112bd13e6169828c88fb166424a44618dc62792219c9ff0c32280a211cb190cda10cc2d841bd8a561c8205cc1930e520f0c45486bf0c9d023e132846f01b602e404d81bd011e1f6220fc2651959105e3818884882b05ac44043c18da20d141578263075d0e4629f8b7286d31bdc37c85f50ec104c60988aad01890c3e3538c770b7d08ee135830f047612a44bf8a131942285a11dc96b04762552187c98114463284513423b994225ba116c889010501e643a866e8077169c169803b09be00442f58abf00f21c1c11689e9147626ec20b8895159e2f84592422d8bd62afc008803b0b4e0b4c03c87070e0a310c11d895d12ca2564116896c847720ec621823b098a27ea11dc23b124e347a11dc8a7112e219c2628a02845b188449640798b4e0b4c156803b09be00442f58abf061e134403c822d007600442f58abf0e0608ea116c25b112a228456787771616258c12d870b08f901e651d846113a6259c44d80790fc208b2187c5a705a617ac55f82ad0076137c12d870b17c22f9c47f88a7115a225c3bb8423072212cc23e430186060c02116c9e91376259c20889d2807717ac58b803a80ff287c51584f7143900ee2f58ad509f2105461c84f306d2105427b84150bd610d4247848b00fe02b4116803a80ff169c15684f909be00442f58abf00362cf453e8189196a2f9c0ea848b0d320f0402b841900fe1aac32a86710e0e096c40588a9114e22b43f088970eee039420f830f154d10d650e84af12c9107e2618707146510562f5891a845b0e9420a4079937609ac37289e90572105c35686af113610d43f08499045a01e220bc46110ce1c1451f43ff94421b4c505436989be309a187c9b11052271a0b6c467074504464f284670221031e063816d1415096e48e86c481d3272439d89de81cf2ed44e340e597ba0da414f40e193720d144f34011802205dc2f586dd003604343428aa080232c0c0088757184d031e0b68bf6802300442f582c701160eec46580588187) (ReplayFast.packedGroup 6 0x26d4509826b00c1075e4ab8c7d12b5070e11986de832313dc3ec411d84c615bc15885c9082901ae2e481930f761f7c42a88a7038604740c8842300d5073e47787a2839b098c0b58ce281f303e4188878a83431b8c513419f9006201c3e087890ec601440fd853708ee0f62093c0150df21bfc11681270e0e080a0b6c7070015049e00a86f91112122c64a86ff0dee04542f78761064e05fc145411b813e17e208ac015045a03a43ab85f881d3061404f402b813e17d4009802b0dfe364c33288d91296245c0748a3d0f261d5c3018099104a1bec1b189ed137e0b7c1e0847081d3004c3328a23002612ac2e940e79b261b3469940a9904e28aa04fc01300561bfc6b4864d01ce03a42e180290106113404f86b103060d8441d8b5510d62b3c054821a813f1bfc041844d013e086c088cd691a220d8441d80791712294a074c6ff005619340738d6900261be415682df05c20b645898673039a248413181110f26020c04c83ad043603a438380f68223004c088409f8dfe11346b48d11013e293a088c6ff04361134257875c81d335a46888a5d149e29846c98a570b8a0fb45c7849d045d039e3998d491aee020c17080290df502a629c8a94813f1bfc0eb8d4908f613446908a6114ae17146c98a5d0f420fb445488a711562dac3348871070a22d43488459090501d608d895913260b044d8404f868a265a00cc9bb0a7226da009c0130caa00ac2f686f30e6612f416c82e1055a1ff437f807518d61d8433a804f0b7e006453e404f97ce2c4c0c4804f0a66027c383825b0d0e0f0c073881a813f2f9c44a8acf06a5013e0c4809f09e61c1c0278a54813f123c686840080eb004c01585ed0ffa1e4c04185151a1a1b2c27884470a9a3654342404f84b62f9c44d88a10fc21ddc17640138026067c6364013805617b43798733097a0b6417086ff0ffa013c6358761055a16f42dd81cf002601bc13080199b2a0062009cbe71626004c223844107b62d2c38386170d321a1c6cc849109e6026452a80f7112a0ffc093899c809f1e4c04185151a1a115c27888fb088e1534406402b813e180c25680150bda1c1c37f8045009e0b640d0811503ba1124108802a809f1a1c02789e3119224fc4838a1b14162584074899a809f00b40278997132a255c1ff899d02da264a027c25b17ce1a1c01680750152013c4f188c9127e241c505896101d324244da404f8d0e03a43b281110146013c5da80f6822323b449588af12da257c4b4896301f20ebc2b886210762119c13b404f8622028c229856101ee1dfc512804f139d03a64d88479022102a607480a90e760c2c4f1895d03d626c203ac973005a22644ef8075145627d41d189c6813f13ec25c86ff1ad212b4383802d013e155c2c785750a5225ba2c7c02d13c62734616858f06862202294c6a712b6258c294895c8aeb028c25f89e105821fc22abc99719d226544ce85298dc615aa27dc4fb0eb6309a27dc2e10706005225cc0150bda1bfc3998ae91aed12de1e783110eca2e2a256c7fd0029044608889c8894b1d5437940b98dd2168c4cb897519d60d1405c447f84c60afc37281b4857b0afc43d8311057a226a21bc94514ad077e0ef89f4883f109c52b43a7934e265c4d4899f004a268a1a5c7f90e690a4e4d4829312ea2a744d142ab8c5e0c4c20242458396257443b89568397072c16282c112f5072e4cb82cb12e9071e0168a130dc20c82007c6f3001e1bda0ccc02d142e25fc50a8a13086e26d208dc4fb08f2265a047c9f513c600b44f481d5118d02363a882ab15821c041a584ad06961bfc04684b91439023608d85eb06c60d2c1d382ab052a023408d85eb0bea170c30884b7083e23645238917131225ac4f68b91134a00fc0b582c50fae2b6c36a82ff04ca1dd4361808f038e072c2ba8ca7048a066220fc611023617d42f5808d06960e9c25b8751055612cc4b48955187e107c4ab43b589562df21d3c75116020aaa1a5c2ab011a046c2f585f50c221d4450089f90dce2c0425243418a7e260a155c11b0bd620c41da8701023617ac2fa85c30c221bf4688834b055626cc4ac84b30b290aae1da834b023617ac49086fd0e0217d42e182ab01fe25f41a08a0285570ed4380834b023617ac30886fd1a2202342fa85c305561adc40c859507a612cc4aa83a712b50d2e3a88afc855724842ab81931a220aac15d834b07a6273c1a78884869734442d788550a5212cc1a543b58e02023408d85eb076a269423f89be876b1d3408d85f5076a165e4be85578ac626021dac11b0bd624842ab856f0d0e02340c9859713f226644af80bd0daa0ac41da829c8b2f155c2b786870b2e255c232899c8b2f023423f45578c2232d228ec2a70a3a0a92046c6ff011a031a295ca3108d2284a25dc9fb08d227da046c75109762c043a886ff023617ac2fa86110dee0ab429586c1144227e44c08a2312c626740468ccc897712ec38086bd0dfe046c2f585f50b86155c2cac9e5136e260451189cf0a361f8c42c868b0dfa184a25dc6ff023617ac2fa87510976155c57e899c8aaf1b0435e846f13f6260c4b289b908ca28c225dc6fd0dfe12ec4db846f137112ee36086ff023617ac2fa85c3097614ac4fc8981144628944b1816b056200fc0c98a9118f114ae23784e193f612e6259896488ff098c27086d508fe046c2fa87010b86)) (q (ReplayFast.packedGroup 6 0x103a213c99708c2001a211cb67114603ba20fc4f708de15e430483e4883736443a644158cca01e2200c7070bed0ffe014808287db1b84131816b023a01aa1f0c5c904c605ac13e87d70fa2216453d868b0e46047a1edc3110edd0f661ec83e109660f6a1f0ca250c4228821edca030c4227fa1ecc96d0c4225a21e8c66d15950f0e17084bc87830a240bf85990a4612521dac59d0d5a05fc0bb8160825f0b4c09743b385a6069c1d9412f854a2af40978c6687670a9455e8017825e005a1d8c58b02c62d5a1d7c5cd0747047c35f868a873317bc55d436985b20da21c7c6e90d7e16a414e410b8e42042c21880b1816201bc21e8886870b0d245f243618cc60d1c394435f87c21ab21acc59d0d5a05fc057848f0a5e3254384413b859604ea0b3c6d502cd055e3a7815681f31b4407c41b5856206d21abc273096d09d63a28274867b180430741cd8daa0732065c74701950c862b78384863f1b941e042958b9629e2126c92106bd091e490846a84671b941e141f7805a0c82012c6590049076e2e681f683af1d143a041cf8dc220da08dc11b0141071e135842e828b1ba43ee411f8dd22a1a084c7470ffd03ee3a784ce81df1b8c34740c58da21cf2056c0ad0c4d02160428626802f005c06240c38186279a034c96f12ba255462f895a80c328d439b8a38806b00d4030870307c218fc31e86370c2e02e412682571aee01a205cc1b901673294040c4af105d01de29d89a080d32cac4908069133a26dc51389e5068a08ca034c0690a7e0e644cf406992420484453889700d212cc4cc83cf13c101a64ab83cf12b900d603b86370c7a18fc1f0803500d2185c0d187050102295c0cd84271146222a040c6370c7e0f8438180350e0a01dc31e806900c2185c1b18c23010214fc4cf8c7d13a102064ee81a306c6308c03d88a9114e2dac44b87130d661b444d28ceb173501ee393898f191101de31b863d0c7e0f8403b803500d201843818617014a068c382807b14ae28e40cd83b31412235c515407b834601ec35886d103b501ee1b18b6080d335241268d76806b01dc31e8637006a1ccc5608d76806b00b431e80610c6e00d438283b2806b00b403b863d0e06018431f86370c2e00d44d4899f134a33ac4ba899b09fa197c37080b30b9a227444a833f10e22b3c2a586930e4e265c121853505ae2eec0844035805a01dc38180610c820f8431f86370c2e068c01a8a171426071c506897f13ee196c2be82c713c6283c16b875b028a0c7c04040358c6e068c01680770e06185c03d896509fa197c44d889d112a2dac4388acf12d61b844b7865b006a1a3c4c040358cb60a542be8c2f0d26091c4b586e101f631f40598727023e0d643f98069006a20b203dc6170c6e01dc61381a3097e02945028a0112fa0d844f0407780ee02e4490863d0e0601841f0863f0c6e185c0d180ef049a01ec21b8bc1135a271c4c8819b04c60ac40c98a870fc61f8442c88a90b621cc449e8a2a80f709342b681cf049a01ec32d8a0680f70934016875b124202cc279807a839f24840e740ef80ee248431e80610c6e352407781cf935a295c4e389910336073a077c63d0c6e35240d180771242018407786b30da22694675885709dd03be31e86371a92068c03b89210e06018430b80870e5622a445388ab0fc2225c43880ef134228f44dd898504c6315a077cc07146a28c45a089fa810f1c0c5f0407780ee018431e86370e0a182c0eb892101de021a0ebcbb10bb103be0eb84a9184501de31b863f07c202e4126836b00c21c0c077863d0c2e01da126c75b0a4e01ee0a2878680ef068c4908d4900ee298452b8a390336282403d8a4480ef35240d1892100ee076e4d4899f19d626644d0807b8a6a239c5aa407783461b4403d8985131a01dc4be407b834624845ad86d103b628b448888d3128e28f44dd89fd0cb60d541ab807b0a0209343b48a6b01f62db41e8424d8da2093418b840480f70d54388851f17ea227422a807b10e21f1c3b441db80ee28044fd89b30cb6064203bc07709ee12ac50e407788b21c4428f8895113e196c33186610e4a2b3c41e8917137e157459c84c500ed02e631e870300c218dc30b81a301721c1412d40b99aee248419e80b9107227b44cb897b1362073e13182b103b502e649080b911c2247c4a78a53135226344e182450326073a05cc9210172264c4bb89bf06c3196c2be40b9883608cc05c89a484671b445498311112a090456782330e510c9e027899285db279c23489e284f32d545b389e084c30ed4108c85b13f9058629386dc821f23ac4ae897b057626c207fc17702c1035629f89b7068a2792030c70507c2018448680610e060f8431e8637021e35dc30b892104b61aac3b082270346084435c85e3115222ac32d87e110e2035407f421194a6275c518898912d627b451e8251019502464c285351305018631e87030c6e185c2c6806104f21be2043c92113be295c4c889730bb2271c135819b010d018601682ad05ba0b4c6bb825b12420844130827700c213f451a89830b9a0bb2030c92101220182176ca35130627444f3865b04e909de6708a1284c31c44059889b114220e43f087770872196c4eb89bf15562622119c65b0601070e1ca81c3071d084652b855f16de107a055c6270156123a101c2ad10c507ae64586e3145501864e68a170c16) (ReplayFast.packedGroup 6 0x1363e9830b04ca01344b3407f86161c2c03f40638036008c44b830b0e160c54031858300ff1c0c2734063912e1b441858a8f0c2e00543e98a1100bb179c2ce816304062f0a00dc03100460054139875b003601745088aeb0bce0a14089405d803600c43e9889701ea285c301896102aa0b144bf401b80621d6c01180150fa6225c18582650036017407a86fb0bd617b4236405d80621d6c01180150fa6006c4678273059e17ac2f68a4b0e6e080200dc30b0da2099415682e105ae0f7c13f815502c6028c00d89688063008c01088970e1609cc173808f13c600543e9889706161b4413280311a1627c460883a080631d5c62082ad16862572011c021112e0c2c368870b00460bb406189e713c61c6422e8d0b00c60084461890108c20172011c021112e0c2c368870b00620024011871908ba1ce418a8d0f1222234c234806306a20172018c0310fa60c2c13280a701be0ab417082d707be058c0aa807f0037179c2cf8aa100360c3a0aac30b0da2099413f83df04e622c46478bd081bf225c01880a70eb60c2c13288cf00fe03d462080de81eb1cdc39f40df912e0c2c3688a17018e238448f81a109fa017438c407f912e2844282807f0709029e3ad87d3141a0c2c368826512ca0554026827f13060ab41c1403180421f4c44b830b04ca00c40538a0d145e279c011875b12ca115402689b9083a260a011c70b0012008a053c03117fa008444b830b0a0a1cdc28780638616225c282873309fa099403189eb00ff1f4c3018987009a25a2031c89706161b4438c86170fa617bc2ce816317860ab437d4031912e0c2c368870b006223645098917146209dc295871906c6017631086310c66129c3f487d30616099424b81c50ae6161461d81ed0b0e30da018c6d104ca1b842b780c71055008e43a845c8043225c54980230b060f64381889707ba2a4c30b87e9068608540f080210046160c1ec805d16360dac01885830fa61b44132827305ce179440884d90dc2305a018c0210bea2aec01085f5112e0f7454986170fd20d0c10a81e10046160c1ec805d06d61c2c1b18be100fe0da439d8d2511521f84011889707ba1fa41a18b1b01ea2a4c20982150da209945a984a70fa60c2c37c82ad18de0f7c14080310efa053412e405d8bd619c464f861507521772011c0210d06225c1ee87e906862c6c07a8a930826185c36882650e762d4c25387d306161c2c0118c6f07be09fc3c2816310ca18d430083d91966017423d8481002a0df413b405d912e2a4c01086830da209943f483430e762d4c1ee8413094e2c6c07a87d3004631bc3c288650c6a18041ec861707be058c65982150c0a1ec40a681710366014441a8363112e0f743f48343163603d454984130e761b4413280031056154c26c851280470dac139824505820abc4ac825712d1008644b83dd0fd20d0c58d80f51526104c10a86d104ca1cec5a984a70fa60c2c011802101121e143c0877d0f621f243cd879f00ba114c43d839b17860b0405381cb0902037c03181ff105611e63718962873705341cd817088a7285c229896e87370f7407a83430e761b4413982e7036610bc0628c5f00be1fdc0318663159e037c26a8b3e80bb225c54983dd08261fa41a18b1b01ea1b44132873b16a6129c18587d3042a008c01087810f361e143d8877d0112185c139847b014e0b041ef8163029a01740d9839b00020804265836280bb05c402e8629123e068412e8a2680471b4413f8283057e0b04011814d12de1e1443d8478894f24ec4a084b31255097e24780990506058c12f449d97ce001a02ec58500b9125616c8c86890712240ac44798f6205c223bc3fb0f72223a221c443094d035639380d50e510f6e10d8065060214fc0a58a3881c314fc1ed40d581aa0382235c1d5011a034a08ec11d10a910ce55b867e872b01c40368550871b1b9439b8345018a2cb4394435d8eb6118a0a4c75505ba0cac1c68395024a1a240a4418794421b544ce4181906627f20adc59f02b60602084c187021104de1a4813719910a3614686a712dd0a363d7828d0cb211aa146c28d0f5d070e50289fb140625f44ff89f9086626cc4cc846f03850b565168985147e28ec4dd89a108de18640e1c5710dd60732083c2d503860d74083446b89662892233c4c512a9115e262895c8337066c52b445586161bba224c5e70b350a3e30d86a28517196441041c38656070c145428d8966289a0acc28f02fe05641464005814e001425a443d85a62c5c2fc8703024d10ee0c0859f0b36056c34d8ba6866314b4198852d02fe0a44296817f0a5e192424485a088732a3408f41d982f607621c2c737149504866bb8921024222a43f0829d05360d142b388f286e319a426b853085e7158c4be41db8c36076a149c6cd0c5218e20f5c4b312d5072e27e874b0f7d069627689b2806f00dc4ab82bb1325044e08081cb00e201b40d2880d02260e940c041cb887604020aac96501462832078c4b313fd012e589842f0bee07ac1008629087226743718b7b00960294258404b8aa617dc21782010872267437189750bae24c447a889511422b3c3f387770c96029421389dd05260d0c12883850cc20db41b8878914d6072c07883390f4e1f0c17882f30286012c0aa44398c52001c54786e31136260442685d719b108066158200886317b4586442f8342)))) (q (q (q (ReplayFast.packedGroup 6 0x19e01686b700cd041601686b712be25f450289b313c209441a2810500cf019c05780ad06be016414682a903dd04164f085f717b61fec3f0864e8123024404b885303021784233409793fa26142f08a4081232cac3688c65002202444fe89850ba228f2048c02d16561b4406183bb18ca170c37987330eb22c5c37c8011005a0ab435880df015e123c0868521020a05dc04b80b5057622a404888f315ba28c2048c5c30df20ab458b82bb11521bcc39986b7107e0b040488b2512f50b062e8819313f60a244f042bb8fc20aec41f86b70d620a7463f856685771adc35888f3053626fa144c92716de10aa061c5c30df21bcc14480c312ea266421d85d11349030e01688cb01850a262e1802d0b3e0acc1448490856725d44cc85e11351084e15981b083b3084c0ec42b38be20b446434061805a0cc40304055805a015c02a86c48553062411940618c9200b40578060854b02b4247406188fa02bc030428587b21c4213dcae104f506d62578a3a82d306d40b4421d933a11bc4cf401b9656006c0d981a304390a0e2708a1c8503065c08f427f94960234527416582ca047a13bc2b7074509b63a2865b03260adc5e3893d0bfe22a43f08b6b075d09a62fa82df0bf5097e4668a2b0406267212ec83b09661d72114c9890296261a110c53f09c108760cd865b06f1066e0c9872711521f845b585ad180a16c435f819b119a27e44b182bb046612641c78355016e081a0cdc19307a6257c24d856881c7086c29f83db1469016e52b805b0336038c5d48590842b263439b899081371ce40dc408f8136023a105c09b07d9067e04d84a7033d01ae04d806a81f3129c04d80f8840f026c25383cc8177129c04d80ba8407026c253831e8277026c253813a82cf129c04d816682af026c253815683ff129c37841fd8136129c21041e9894e0c6a0f0c09b094e30ea0e5c09b08e9072604d84a7060d071604d84a7126506de04d8766836b026c3b5419781361d8a0b8c09b094e29aa0b4c09b094e1e320b2c4a701361e220b0c4a70ed90146253805082ab129c3c0411f894e1df2089c4a7032d03d64f4853913c903ce5b6820a81bf17bc061c6470d59029e2e8866e8147129c04d88cd133a26044f28a2b08fe26da04ec4a70136268c4de877911aa27ac4c381b5149d005e15480170549026e48588ed0966240a047c26d0711022604e89a080ff28d40468a3680c729d400c872680c30cc424983bd06660a4202fc32b1a9d01763ac8c40809b166c2ce83bd02ea05ec0b08058807f212444a85890e26058c17e8d2a806300140504021944e1d2450f401b8e6e17f412440058036001401080a50eb6018c62c89210fa60c2c368826500ba09fc04c879307be31bc02684a70fd2225c385827305ce1bcc23185c3088600c439b8061086e05a40b2896f123e270c50281e904d22fb41a78193007e30ec3b58215023e14043e287e30e321dd431281c9043a017a031c05d000a00843ad80a5009a1f4c13986f705c2236c3728c7d0e6e18ec525405d800a00843ad8cbe8043013401087d3112e1b441398d0b13e22a3c314861713d60174156886313da1b84003825700e9017668586d104e60f7c0b1859d0be6109a026c0050042013402e839913d50176002801b09be008402689ed0dc21d5c3e9830b0da209942b7882b00ba25ec45882c5056230fc4d8405d8eae09cc412807513ca09fc23780990f26279a026c0050036137c25387e90fa60c2c368826504e60294301892100460f7c13f816301321e4c01888b1073228bc02e891311b62fb41a7804d042901760f48c81148e246c528404d8fa61b440528603004609fc04480f302ca02640b18c6f09be248444b84c90ed614043e287190c2e189402f822504520a643f088a90e62318c3c9806480631f4c18586d104ca008c13f83df18de248425387e9112e25dc4aa88f11312260c5f6834f013607a410a81fd029a30ec3b185010f5a1c643188170804709cc01b854712ed00160dc8023112e1ce45478617000a17bc01881630b3900c644b86d106161ce438a84f300361f4c132804c800b225c368830b0e721c542798a8f0826185c5938acd00461a0c00d8021094e1fa43e9826507b2180400289eb145e23543ac87b7040e2d4c141834f013226f424980290509001644b8739151e0f6430086d106161c542098b27159a008c00d8021094e088401888d113ce1e143b687590f921e74002816b0c06260a002c47b0fd21f4c18586d104ca2f0c141800505660b144dc8825130500c644b8739151e1c0c1ec4023912e0c2c368870b1a92008c2c180f51b0e290456687031469008e44b86d106161c2c6a4871509e62a3c30b801b0fa609940118031147a28ec37080030be616740b1804d99520a0a018c0230062006c44b86d106161c2c6a4871509e62b3421a82650fa62a3c30b825e80631c2c41d84ab0435008e44b86d106161c2c6a48023159a00c451787031b0d00c618586d10fa6225c3858d49151e185c02e4023912e2a3c30b87d306161b4451d85e70b3a058c4b38bc3058a0acc4c283191375006e3e9889706161b4438580230062006c031804d011e01fc5208d4918221c0c51f408f8a0e1ce422e407f947606dc3bd89ba809b225c00d80f5009a1c2c43f8d4908b901360118063112e160c00d803100fe1ce402686031309) (ReplayFast.packedGroup 6 0x1c042fb808d0dfa0a3437f80bf00b21ac43fa8ac517c23194235898f115222ac4568b6b10e21ddc09e81330946214c09c8b2305ca136c4b24051844a1c042fb86ff0dfa02fc35880c1063201444af89fd13f6266416281090bce2b144f04051817e089437e86ff0e0203042fb86b100a225540558975130a260c2f38109158a25ea028c0bf044a1bf437f8701018217dc046828d0e16019c2c185e7158a01fc235805080cf019c25581868183168c2fb808d051a1c2c35880a50ea61fd418c8c590582045c05580d9074e0fec6348734817f016401686b1016602fc50f80c10dfe1c0c38380830152089407285f7111216341cc83eb076a260451389e50c2e09d2060c0b3017e287c4db896300b21ac450e80cd01ce023437e87010ea60304513828d0bee1bdc3f183fb10b227941f582e1030e316411140e7817e2874066802d0166287c35880a9044a0e6413f86ab07d6289c06a80e50cb60d7c2f38a22819b02cc05f8a1f136e258c45488ad0fc21ddc06080a9044a16341cc827f07d626040878a2713ca09441a28373019a31fa060c8cd0d6e1ac404686fd0e021d4c3fa8a27144a17dc37b83f307ea0d3c15682990536126405b8113144631642f6818707d6024205fc0b30d621cbc06080e701e2023437e8701017e0a342fb89fd13f60d3c3a9853f0dee1cc415688a902d31f840e340f181ce030439786b70d62089413f826107d6048445480d501ca1c1412d80f10d9a325a090c7e10af60b32078c0bd0e1203c401683eb0d561adc2c6839906be043c2f382210241039e060872f0dfe1c0c383822504fe09842fb86b107d6039440588a90fc2071c156810f0df217cc07440e5851a0e6426f80e681831cbc0598059005a1ac44af8967017e08944b981e50d560fac2c683990d8a25744aa810f12de0304381870712da0ce42fb40c1868a016401686b712ca09b41c8896b0312179c10b8a7c817f1adc358808d0dfa1bfc380828d0bee0d3c25988af12ce25b44b287530fea0fcc1fa853f0dee1cc415688a90fc2131c07281ff018202fc4b585ed12aa062c0c7816884ff2cac36687390e7609fc6a4846b15ce28ea13fc73307d61bcc3ed8d76829f0d3c0a7424b94121b344ff41e584fe25ca06bca450d9a28ea069ca5d0da2269a065c2d302fe0c92028c01d00b21bb4016847b0d620fec12888ab115a21c43bb8b670d2e1cd436c881300a231cc51f405188161ac41fd88a70cd21fa41a182510d6e079430382ef060601443e788d30196234203fc08d01a61c042fb86ff0dfa1c2c376802d08f61ac4470896f00fe26344f88a591482032c1f7813f05960d0c084824b01ae014436c40938bee024c501897d13fe27ec4f089150049024e049896713d211dc4c2409388ce024c22b42698eae2c02109c26907320114109887884d32c4c05482bb04d20a4215dc9910d9a261a13fc6cd12d1089613f8b4482a3291c3668a5681b7265c211899c81b317dc22f83430575012602c86b70d661ac445488a716d61fa42d685ab05de0bc4216839f044a054406d80d902e2203c0db804907f1055e08c8364829f10e40a741398d661ac422c84ab0652288c51288cd07a204e209ec6b30d62207c50f4139827a04e40ab40d78d6e0c0c06b8cb906dd0b3e2c9848a858b27fc36a89988583324415dc6d5132d07be366896903de261a154c0a9052330f43668ab884ff1b44595424580e201b4406421993221b444ba417b94c21b444d441758d623524393411793521b5413f40ab930e1b544ba4091944227944c081d71449019e51d86d5134101861de832c80b31bb45af811700ce170c016805900c21c0437e835880b3019c08b8091123a170c3fa808d0d62086423582910bee016431e828d0dfe2e745f082a880b3091401680670b86045c048871d0b3a166c0bd8175077a0eec0558058855322a445687e10eee128c12b8473095609ea148c70100cd09ee4b38a1f137602f41fe42458b861bca10cc91d0b861fd400e409180ce170c25280670b86023408b82b304320242034c5f706862c8c0344219811a1bf41468245005a1fd435886f308d61c0438d871d0bee1674247816301322e7417f827a812302444bd411780ce1bb408b86c70b861fd410c8ab9030d086604686d5135217544cc411780ce045c050420f841e175c452420f931a1724529417792be17544b74117822e170c3fa808d15aa083c0bb849f12dd083e4c085d7144d05de1f184af08a1045e2e187f50e1609fc5108ad5036a127a033c5c31656019c08b8b1315aa05dc59b41ef8152342c3668a4b13d626f435b857b0fc21fec4548aab176617dc383806482ef045c19780d18d9a25a426f81b51441019e03386ed12e21bb4068806780ce163459581770da206ee4ab8399105105de0338b2b0da2255c3e689971a16095c4c98327133a1adc358857b0fc222a40df8729133e0436381828c820b1b4463240ff93f2178451340c390a617840c0409193c217844f8406781220e6401685c315ca1be415686f30e662cac36886b701860acc1de83bb162e0ed41e0810500ce25ec4bb8345021a0a3432882330432083c0c4829101fe02b2086c1770059019e01685c30df20ed41e08b1707322b9415686f30e66178448789f11386019c2fb810d051a05de355835e821b270c35b82e9046622b40dd877717b5)) (q (ReplayFast.packedGroup 6 0x1bfc52c82830ae2289c237853f177d029e3808b2a80c32cac3808060810f12fc4cd4061965617dc55a809b07d6029c3438cb517ce1bfc141808d0dfa0a341ae8c55015214fc1bc872f069e1cc44548b6b00c2008c6a5406186ba1f8462585170a4a021c030848a815326745128a27136e26045118023029d029e59585a51569026e1f585830dfe0a0c37e85f70ea6023404d87f50a4a02942e1848b0dee1a1c5f3848f075a0ab4170809903862bc4046828d0daa029c237853f015215c40bc40a98b0608bc5df834f07a9029e36a8a25144e26040b58c991121026e37f85f70136266c13280c7185a1bf450a808d142e1d4c1648d6b12fd026e01686ff05061bf404684690136255c4b6896f047605dc13285710c3211e4117409b8dfe0a0c234808d0dfa1d4c25f8a051332280c1328d6b12fa1a9416440898c2e17dc0f080890c0e079c0e484e90a86150427f8164811317dc3a982f505ee0bf412d81bd16ad021e3a987f50a4a0b3c3904085952e1eac26e828a80f315bc08e868a80d7179c11f4063845a2b9201dc23502bd004e04380a9000600ec16e80130eb22f3402e8ae7017e0cbc68d841b013633f40758c78802700ec001853317c2004c16e86f90bce05b2009c087002500ee5f0800300760b84043860310be027a01dc03b0801004e0098cfc807702fc04486d1010e02a4001809b0062156443686e306c62f9c50f82d700ba0ee41478d1880272f842008d190296346c5f08013017e175c0548571051a18a4366800301361c2c173807916f60b7401d835b048621b4453842900c613040e2833f101e08ac57781a700d501e668c814b1a362f8400980bf0bae02a4314800301361c2c3718be7143e0b5c025835b10da1a8c1dc406b8ca60e5c04d8d190852000c16e8be109a2319c1dc81230c3a0e2c1fb82fd067900ee68c800305ba026c054828d0d260d6c436400380f2000c5f4402b8c36218444d853109a61c4200cc6e90b5a238c0b7400380d603d404d870b0ec21c1c2fb800300322f9c01d85f5010a004404480050fbe229c5448063031219540678cdb005602a2042c00317ce006438385f701ea021404480050fbe1fe413d85390a21021601d806b0e161d840d9800317ce1c1c2fb80f5042601140d8870301520f64015856a80771c1c2fb8003003209ac5f380f5068601ac3858761013602fc15b803b0022346c0c9851b04661f843fd87030cca130a01dc09b0075000e0018703015100ee1a68088800700ec05f80f50e0e17dc1a18305013614cc001800b06c6346c2bb8665038222a44538b6b112e00c4553808919fa0b4c12a83b9102e06b42e880a718ce011c0c68667119a287c042853d040d000e01d80bf01ea1c1c2fb834300d61c2c3b0809b14ce02243688005057e000c3fc86e3143e05044b1403b80d61c2c3b080f50e0e17dc1a183050e0617d4022809b0152030468d81c1114e225c0188aa70075030616c85f503ba1a74218403b8112125467e40118022034401d40bf998a261205ac0170cb902a651f8539144901ae379806b00f314e4652406b80f201aa049ca3d1482261442882c280f31c1c5f0406b943e03d404d870b0a6617dc1828be100160d0c37185eb0bda179c68c898514762dec02c82b716020062034c27916aa25f2033c9fd111a28f202fc6570a6219e43158693033e094a02dc6e10ade05ac3668263056209f443e83e10fa618cc03540598d9a18a4128855a80a30b8456c404989ea167201cc65b0b96235a00bc0a107d200b435880bf00a20b4c00b8a67063200e42f380490dfa1bfc380828d0766224c056812f0b6e0eac1db86f70b4a0ccc399875316ae058c0498b5a8093005c01c85e7017e0c640288a6705a60fa4016824b009202941d98893015a04bc2db83ab09120edc02d8059054e319c0988bfa80b302fc02882d3005a005c18c80390bce092c02480a50766224c02d80ad07d204bc2db83ab076e12240d48a671aee0aec0c180a900b21ac419f82370e0e1c14146837b1ad21b34517842313d5016e630812502460a9a024c5e7015212ac06b4039817e2c5c0284017817e014458b805f00ce005c2f782a8802f02fc02882d3002e1c0c093811a802f019c02f805900b6005c2848387140a196c500401780ce017c6a4805916562f840ba88a916d604f421a84f702e6229c44b88a916d6208c05f805105a6016435a86b30d6216b40c4822b157a04bc00b833f016a00e451484f905fa0be438b85f70c36012202dcd490d661ac405480d70306054441d805b0cb601e2033c05f017e014416980a504d21bdc6bb8069018201442c680668183016435880a91076016c03fc4b30d5101a6381811480cf00b402886ab017e09a4052805f05a60fa42fc843d02b21b1402b80cb02fe0cd43848b57100a0eec241820d015a185455b8119086610fc0ab851d19dd017e05f805105a62b5c37f8be10e0217dc04686fd051a02fc02882d300b21acc358805f08d6263c4548b6b03c616b40c48abd025e005c01c84f90e3e2c0202fc08d05a6017c3aa814903a6041a028c0bf044a0144033806900ab023401680a50ea614945bc86f709160b642fc80550b26042a034c06700a2089404686fd0e021bfc05f805917c231942d286d50bee0a34358846b131e22a44568b6b0eee04f40998d3f0be601a2033c051044a) (ReplayFast.packedGroup 6 0x4040d481a70546056c1dd802f091e13cc04a89f1034226a4513817b01c1025605f80b10566178407f86d10176280a017cd0d012a1604017859c812b306404a82fa805f057401782fa816302fc05889ef13ca11844cb853f0da23032058c70b0162186c4228a2501a60c4429f86e30edd02fe385898b1302086405dc53f0dc63032058c57d01b5015e052870b0506001c0588257073235dc0d1805719d626a44ba8705108a036a02bc20505a6015c29186dd18a202bc362405780ae032a058c0a5000e009c38589a304d220ec4b484b30435009e10280a50e160a0c2c186cd0e0a0f6401380071a2202ec16c81850df235dc33983630b8602c404440bb8e0a08141418027014a001c05d8269168902ee10280a50e0a009c2c1870b1aee083c05f821a804f0294385831909be35dc05d80bf004e279205fc28d0b060f64366853f0dc603bc00688a9114e13cc426889709161c4c1d682fd07620e02013c28d0e1635dc2c183d9144e26045128bef004e21b4169835a8177160c59b40b78e0a0f62058cacf007d02a65b584ab1119024605a86e50ae20f1c54f858909ae0fd40a68bbf03f6023c3e2404187ea0fbc14040198ade177c00c840d0f66010203dc07b05f501fe220840280f708e40f8405b8122267202ac98112ea1b8c63e40358e6e140c28081cf0cb622a445388ab16d6225c3f4881d10e209640c6850d023e07843e083c5032e13ac1388a8103da0fe438784250d21003e00e80078da21c2c00789ed0dc200d402a8d0b13e2077c12b80070bee1c1c141870513de04cc015c6e110b22dac455802b1529015601a800f0eae27841048c3e806b003c4f68205136200d44bd82b100aa1a0c1cc89eb065e016c18b820b0e1a0514391807880ab003c4d8803513da098c37086d11a16001c2fb870705061c1402a4035801e26c413182050da209cc38581851a1627c40ef803500ea27bc30d805505061e4c383809901ed01564f7883913e2342c4f680550a7e279202ac61b0dc22a545408bf506e2229a007c055001e1cec381828300f617dc4208005114e06fc511407b8e0a003a02ac00f00aa1b8403d807f0eae1bdc156870301521c142fb40a985061cec1a1800504ca229c69281bf00ca2604466816b01f101fe02a870b043601fc41d407b830a1b8400780550e761c2c38180e30e0a17dc03d807d800a229a007c0550e761c2c1ec8a93112a2b3c00786e100fa0614044c0e901c62a5203ec00f00aa0f64549889b16d621341978d3f08b6101a007c05507b22a4c44d8a47001e2624197839c801f0154139807d0eae2094007407d81d20a0c1ec8a93112a2b3c39d870b051a03bc10d405586221cec10286d1073201540d9825710be248401a828d011201f4529838d137d00d62f98035009901f602a825712420e64188873b0da202a44b789c3121e01f2054c6d10e760c441cc80550366095c42f8921011215dc146827300ea186c062838d0ad6226c44e8895114222ec4ac85f70efe1f545678777192604dc3838531049a0d8414183f507e61374269817107ca099c0db40898cee2a2c4b6807d95521a8202ac39906221cec2a986d104e6022437080070bee1c1c1418705051a02a405888dd13160afc12885cd00fa101431680b7114e22ac4568897103a21c43bb80550d2e0dd4266850306920d1c0b081550bd21e943d48541084a050c454877f16d606340e584eb1926037205bc0ef144902c639d80c503b6225456780ef130102a61cc837881130e645298989012217dc3828088812300141a54089851a294430d81a30af9021e654820280fb093c155407393ca28844db8981060a0adc02c406185b608e417d400f8eae003a02acb9500e500ce2fb804b0939009e4ce8a2113020af44f2402580fa009c63d400d851a2e0c1424001965602343a9806106d6029c000800d004a1494245848f0066106405840258e8a17dc1a18753005a01544cc86fd0dfe280c25d802514021b842bb81c1114e2c040d240258ea61bf437f8283140617dc1a188fd12fa009462c89fe80ab0154043895680ab1d4c58087530dee0a1c16f86fd011a0a343a285f706860dac372826b14ea22a4426805501120484048408992da258440a896880ab1b9415685f7011a1bf4146874514ea22a459888ab10e2229c40e87e9068609ac11982df0dfe0a0c016836b00aa1f2c0a980a912da25844aa8c810bc209d419d861d011102a62fb808d0dfa0a343a28a7511521f8437282df06d61fd42f3854f0dca0ab42fb808d0dfa0a343a28a7511521f8453f80b716621bfc14188a704d600b464082df00aa1f2c2bf81b7115621c440e87e906d6170c2f380bb07261874044819880ab1bfc063400d965602341bc4001814e0184595808d00020de42fb836b0e8a09cc3a9808d0fea17cc2f3800d00aa0d8c003400180c2029c2fb82ff04ca0d0c595875301521d1400087f50dfe14942e182830dfa122c37b848f075a0ab404c8cb50daa1b6c3eb87d1109e2b3c0df8ac31449000660485f7011a1bf414686ff0506000468880bf0dc215b205fc02d0e8a09941fd82e51152229c3e5866908d2138c1458a1480031bfc141802d0e8a09941a1836b0ea602342dc86e30a3206fc00380010ae222a41c1896d024219da054c061014e17dc132827306862cac04681170dfa02340d08a4b051a))) (q (q (ReplayFast.packedGroup 6 0x4435b8037057215ec2a48a230c2602d201bc0270e9a0d14001870512da02d4332896a8023229c44b8c29004e1d341a2800312421c14388871301fa0c4c00887070b9e28344648a151416355401e850107ea146404781548023229c44b871306261c4407e82fd09e60f3c33488a916d6009c3a6834506d600dc2e186f300221be201bc003004e248438282e708e226944d3899d116e15dc33c803d133210241e9811f077e16ca008c00305be004467f81a3054a22cc00bc0af01bd00460018705004e28841bf89690eae06d2006c705051a2cac1ec8003004e2484030844c8007009c10280030022003430b80170bce11241dd8049020209140d54017801a1c141ec80a6801b009c3a68705002e1c045958707001a343c14682830dca01b2006c00d0bce000c0088bb9050602345958017020206240098195020a022c017400d802e003401b8bb908d500de013874d0dca01a43828011001a02345898b2b006e1c4444d884d002e000c037836b0076014a037c7e100222c4c0018705004e1d345a2809d04c609ec06280a280a702345958a3f1342261451d82eb0bb627f201dc00d1772009c3a68011001a02345898b2b032214d401b80030e0a2d144f78263083e028a01bc4d1002e00340468b2b11be004427b89a1000626140b580270e9a098c5898357177227a2006c70100062cdc00b8b2b0e0a004414680270e9a1c1c1418037001a030201bc9a914b2289c45f8a4b00a62632011cb5b0e86030200bc0270022000c00b8c5505c6218a00bc70705061c1410284df051a1c0400085530022000c013874d002e170c0e1806f0076008c01b89748047008c01d406f8dca1cdc124821514b226a4525805388de15c40e6403b95e2202414186e504c600ec39380ef00ca0ad45128981144e0214448403b84c62024372847b1152229c426877f112e19f438884f314860e040b383ad13162eb42464017804e004400186f915ca0b8a008c2050e0a1c0459580110076005c034403b8c2e0f642f383b4802f1344013874d00221b94001820507d6043c38084df1aee1c141468b2b04e60b9c0298bcf1152229c45588ad0fc2225c40e88710eee005c27985010a0600ec037807b0bce218c67f83b514fa0f040c4859f017e0ef435b86510e2607e403888c303d101c63728345053e02f44b7895504a201c203dc7050e0200441f584df1aee009c3a686e500a62f3c455887100de17f4013874d00220b9c382800304e61c0459584df07d60a346bb86e500a62f3c4538897115621c440e80170a02140c03d83451152213459b867d09a213cc01d88ad0eee19a4087807116ce07cc048898a80f727bc4f5807b154d00ee382870100220fac26f8d77004e1d343728bcf115a1ddc453889700fe00ec55a407f840a004426f870519fe179c22387988077009c3a68011068a000c1f5810f0e02137c6bb8b2b00760bf4389836d0306094415d4017802e2fd201dc027002208141f584df072a2be43828905007604b4076848e80770814001802705f600ec24585c114d2365203dc97b118627c446287c703d101c634a8373089e04d42b2405389a214fc02988ab10e201be380801107d6137c6bb8705051a000c4f28981144e03fc5b34053804e1d3400886e50e020fac26f8d770e0a0a3406a40118e022cac01382050e0a1d34008890d05ba0174372828d1a1e1c1c141805300db06e4030c53500ae3132029c61707b2179c35640118e022cac01380030e0a1d340ea8011051a018402980698e0e0a0a030c6e5147e29044f48985012e186c1a28c1d16cd014e3808b2b03aa00440018705051a004c429884310a6015c4368323018601a2001c7fd0786000a027c1d90ca1000e2f686f30e02081401380750bda1c143a687330006137c5f3828d0e0e035445487e100c2013402280530d8a07640c480bf04c626744ab804f0a150186399802700061c1410284df051a2f9c38380d5114e225c3808b2b07b2202438982fd050a13cc45488230fc20a0c03a85ed0e9a123c24580991a1a02dc237853f00da318403083a50b7602ec222406d80de01b411e86430792062425080bf017a0f2a030c5ed00f601c4030407b89be17b438280270c860d9c0ce89f300f5000e383873300fe009c3a680750e022cac382810505060f6401788a10eee031c0658189112a2b3c00185ed0b7a19541a940cb8dd60a5c4ce8a1f13ca258c09f8cc8818f1c14595810505060f6401780030117226c3f0802700ea1d345f38af5017e098c193407f85060814013874d0bda1c14063808b00fe032c0c481b900ea20cc61a82630512115a065cc5314fa1a6c2da40c78e021d82062c46f095e1f2c2b8896c81830b5450f4085810a212205fc42b053a06bc4f240bb889610fc2b240b784be2792013c707004d02c64c089f901f6289a04aca3f147a287c2bb881e804f009c00080b880af225c40e84f7180e005e35a801709c9003659b8d0f101213dc29a8c07001a226c44e81a1109a21c4163830902522664448897c805f301c38989a1062227a2013c0b90e160a0c052802700ae0c6426f8d77005e27ac05b89871496025416985551442108c382828c812b0c644f580b70e1635dc4d183cf113a21c43828a4b130e27ac128870b1aee29241468b3711d100be10280a50e16137c6bb83190bce218c58b8705051a) (ReplayFast.packedGroup 6 0x33ac4d281030035005e0078ab5001a0bcc2fe86e3000617dc00083050686094400b8b170b86179c11682830a7e11bc0df88ad0eee0db4165895f115e25ac32d8039003700d43574017800617dc000830506861d341f887fb0fee1f845678411193a06fc00d896c801f003c00180010e16006400b8980803306840bd840e802f000c2fb800100b62ad2007c0030bee000455a8305068600340078b171302289c4b185e704a20b2c1b18a2306da196c4d5400f944e260400185f70e9a1b94355800d00022ad418283f111061fdc5118acf0bce0fec1af828c801b2ad41bc8019166e000c2fb80010e160d0c1828017001a0a0c007804b05a60ecc44980ad025e062400f81bf003a22a415d824b03ca1ef4472401f93020164510401d860a0d0c371853f037e1a7c45686290eee1fb2007c00d0506000c2fb800100320de418283430e161d34039826b037e22a409081e5001d003600185f7000200641bc830506861c2c3c980990e060f64326862307fe003458b874d03de003c0394019803a00644f8401d956a000438580030bee0d0c182801d13020aec4c386e3117a09042b5810d0681007600185f700020c141a18b370e160b2c128896903ca258c31487ef0dc60904146853f00371c0c141401992de0b2c4c64017860a0d0c114805904a2291c1b686e1025626aa007c017001e25544c381c7003e0a4a00bc95d13d6071c31487df112e1c4a007c059155625a40b487fa801b25d44cb89a306860162004c0010e16001c3394003801a329400482f3001a000c439800d0e022cac382800f12da257c2bb85d10829003e257800d8012005c013874d001a098c0018705143e28f451f89850aee27f423289668013005c004800f1656014400e400f802e003400480030e0a1c2c00782e10f9a180c37c844d0436170c0884017801a000c00080070eb635ac3838003000200340038ae50b86009c49087050e9a0a0c00b8a23131211bc00c8d1107b2073452340198006005c1808001001a001c572870b0e0a009c3a685ef051a10dc00c40178506000c000800d000e081457285c30da21c14013874d002e11bc51289810c2601e463c8a210bde289c124802a802f000c000800d000e2b942e186d1004e1d3413189210e0a005c688879510b20a8463c8406802f0a0c0018001001a001c57285c30da21c2c013874d04c6248438285ef051a165c00d87710a7e15dc512400d801a005c1f58b44802f002455a400d801a005c5db8b44802f002400e400d8012000c3828017001a27c44f7870104622caa006c701002e1c14632831d004a05f4006809f0505009659580130e0a0a3400180270e9a006649085971062068c0cd40178e023522004c00906d611ac008c73b00010026614801714160024385808d00020062004c017000600442c180090c19006601b8a0e80131c140088b2b002e000c50a80190e0e009c49085cf0cd62ef40c280088033005c008836b00061c140138c29028d005e00b89f9002e258c00c8ccc802f00643828011002e009c3a680250b8e0f4c1a2804710d228fa012c211003300640468b2b002e00442c1836b00061c14013874d030a21740fa8345090e0f4c02381788033005c00885830006009c4908705051a009400c87010112086c079883a80331c0400c80110b06000c10d40198022005c2c18705004a027c5ad85c5005a0a0c146847b00062f2401389210e9a1c0459586cd003200fc559808100cd0066366846f0b8a160c1b5802f1136227444a884d16d602a43e588710faa087c4008ac9155e2d6412c8c0504c6238c190801900be269a01bc0110e0a2d6c016828d002e000c5e4829510b500b600885830e0a00da012c705051a005c0088583004e1d340168025006f1c046b4402d8cf60002012c0030022083c382828d004e24840498853002e0044380814b1655005e00181e300221c140018a51002e294c30c8bc90b060dac01389210e9a000438080070d9a07443398345159e075c4c4803f0b862b5200bc003144600442c18705004e005c0c281eb0a89005e00181e28023029c013874d068a0dac01b88a9114e1dfc44b8011004a005c01682630da22e941578c6f09e6021a016c70507b206ec422401786d6009c3a68345006e22a4008870507b2000c02281b1002e0a340d18048802f009c382801107b2000c02281b1073206041b580270e9a0d1401b88a916d6000c00880250e0a0f641cc804302e62dac0018399004e1c14021802d0956184c00b402d96d617441918042804b1c141ec8c29142a186c50b8399183500461b580270e9a0d1401b88a7112e22a45b58c29000624843828011007600940168707141a232450a8a131416355438887130a32301401e8503062609bc02040258e0a0dac013874d068a00dc00888a916d6000c69f836b004e1d341a28037114e1c1444b83cf007600444548b6b000600941cc833700932dac3f080270e9a0d1400187050b1a20c413b8406804b0dac013874d068a00dc4538705112e0f3c01d8011115621c44548b6b0e16000c4908c65002e1d8418480951066089c058868d0c89005e001802712421c1400b80250362088c04a84af10b625b4346896a8077000c382828d1a660e640098ce700ae01a201bc003004e248438286a10e52091c699839900250046013874d068a000c38288a90fc2)) (q (ReplayFast.packedGroup 5 0x259c156874d000a1f7c0e3400d800e004437f8b2b001e00346878ae5082e020a008c00b000e2ee4007800900220004124873706ed0046003800f0e662b04006800b000e003c3998aeb166e004437e80228023003c0048b2b00422d6c3a48b7c801f002c00380110bda0c643c18ae50e9a003c595401180160044009cbb9000d00460068003002226a452586d5085d00460038011055a328c00880b3134233ec4c24011801a001c001801112ea261c0558013013600ca009c981130a12ac0044011801a2cdc00380030022004c37f86fd0136169405980c08027004400185f7165622e44ce8ad10011004600680030bee08040068001188d0036005800718aa003439987551656003c035874c801f004c00480030bee23dc453803100ed003662c800b800e00343ac8b05001a001c3ac86f3000e002c37f800d06c600543018b2b0012000c2fb800f0a2a2dec39c8b80801f002c00a86ff091e122c01486990e060f5c538400d80161c0c005800d002a001c031811b15c900360058363001a1bfc59580030bee26846878013000a229c54a400d80161bfc59580030bee154c39c800d090a01f4632400d80161bfc59585530025002e05982830012002c00380030bee1ccc3aa875b0eb22cac4d08a3d143e290401888a7039d002e0058af1000617dc00080310fbe099400380a50dee1d3415682e1069e1e5c2cb400b970200264fc8007000617dc04089fd000202943ad83eb0e9a1bdc4af868713320d3c15680310fbe0f9a003c0b9000617dc000870b00121ccc0088d7709be0e640c2800713da27ac37b89970ade0b4c3a6826b103100266148bfd000617dc000800909be0e643ab81850de61bdc2e182ad001a09a412d8921001e1f7c3f0884b112e1fec454891915ee14cc005828300ca0c0429f8543061a15bc4c089e5119a27e44b187eb060a04ea007c0030bee1d341358797098e33043da400d8002002426f800716890026001800d001e005c00482570e9a096c03a80188013003400780170006002418c84bd0e9a096c15680198002000c4ee870b0bee2794466899d12c602dc00281fd01922e4a00bc0010e161ff42c6821a801f0004385800d001e16343fe825c801f003400080030bee003c0048319097a1d3412d8687055a005c38180e8801f003400080030bee095c3a6825b0d0e01d40078017850606fc45488a70fc200141f38956801f095c3a685f300021c2c04183bd008a1c0c14682330312013c026400d80021c2c00185f7001a2ad400786e318fa005c00c805505660ce44d3870304a222dc37180030bee000418283430506087429f81bf115a1ddc1b682ad10c6) (ReplayFast.packedGroup 2 0xa10012001c00083eb000a33340014005801212cc001c009000e00041f5884712cd00060028c29185a000c0078001000a30a40068a170e6e001c3ad800b15d607da007c005184d0036009800a800b002c00380030bee003c00886ff16561ce400684df0bd601743f28d5b143e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866923 : (runProg 6 (evenMask 217) (s1866923,get4 s1866923 0) p1866923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h63 h76 h100 h107 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866923 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u6 Z1071 6),(R Z4107 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3849,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1293,Z2124,(R Z2858 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3953,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1483,Z2337,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z892,(R Z4038 u107 107),Z892,Z892⟩,Z1620,Z2511,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3716,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1118 7),(R Z4125 u107 107),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1950 70),Z2758⟩,⟨⟨Z433,Z3879,Z433,Z433⟩,Z1348,Z2196,Z2897⟩,⟨⟨(R u71 Z714 71),Z3972,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2362,(R Z3210 u122 122)⟩,⟨⟨Z933,Z4055,Z933,Z933⟩,(R u1 Z1656 1),(R (R Z2592 u113 113) u122 122),Z3443⟩⟩,⟨⟨⟨Z163,Z3765,Z163,Z163⟩,⟨Z1158,Z4143,Z1158,Z1158⟩,(R u71 Z1997 71),Z2786⟩,⟨⟨Z493,Z3912,Z493,Z493⟩,Z1387,(R u44 Z2239 44),(R u57 Z2928 57)⟩,⟨⟨Z760,(R Z3995 u107 107),Z760,Z760⟩,Z1535,(R u63 Z2396 63),(R u63 Z3271 63)⟩,⟨⟨Z966,Z4072,Z966,Z966⟩,(R Z1742 u100 100),(R (R Z2646 u113 113) u123 123),Z3517⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3805,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1212,Z4163,Z1212,Z1212⟩,Z2051,(R u63 Z2814 63)⟩,⟨⟨Z607,Z3931,Z607,Z607⟩,Z1419,Z2291,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4021 u76 76),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1582 u127 127),Z2471,(R Z3314 u127 127)⟩,⟨⟨Z1004,(R Z4090 u100 100),Z1004,Z1004⟩,Z1800,Z2666,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3644,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1079,(R Z4111 u100 100),Z1079,Z1079⟩,(R u6 Z1914 6),Z2712⟩,⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1309,Z2161,Z2863⟩,⟨⟨(R u70 Z673 70),Z3958,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1487,Z2342,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z898,Z4042,Z898,Z898⟩,Z1630,Z2563,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3730,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1126 7),(R Z4129 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1967 7),Z2764⟩,⟨⟨Z453,Z3883,Z453,Z453⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2227 44),Z2907⟩,⟨⟨(R u71 Z723 71),Z3976,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,Z2369,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨Z942,Z4059,Z942,Z942⟩,(R u65 Z1679 65),Z2610,Z3472⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3775,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1172,Z4148,Z1172,Z1172⟩,(R u71 Z2003 71),Z2796⟩,⟨⟨Z528,Z3917,Z528,Z528⟩,Z1391,(R u44 Z2244 44),(R u57 Z2949 57)⟩,⟨⟨(R Z787 u76 76),Z4001,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u63 Z1544 63),Z2404,Z3278⟩,⟨⟨Z976,Z4077,Z976,Z976⟩,Z1746,Z2651,Z3524⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3823,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),(R u57 Z2070 57),(R u63 Z2820 63)⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,Z1430,(R Z2301 u61 61),(R u57 Z3014 57)⟩,⟨⟨Z856,(R Z4025 u76 76),Z856,Z856⟩,(R Z1586 u127 127),Z2485,Z3320⟩,⟨⟨Z1022,Z4094,Z1022,Z1022⟩,Z1852,Z2677,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1095 70),Z4116,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1923 6),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2880⟩,⟨⟨(R u7 Z688 7),Z3963,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1494,Z2348,(R Z3179 u61 61)⟩,⟨⟨Z905,Z4046,Z905,Z905⟩,Z1637,Z2567,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3742,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1974 7),Z2770⟩,⟨⟨(R Z468 u76 76),(R Z3904 u76 76),(R Z468 u76 76),(R Z468 u76 76)⟩,Z1377,(R u44 Z2231 44),(R u57 Z2914 57)⟩,⟨⟨(R u71 Z730 71),Z3983,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2381,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z950,Z4064,Z950,Z950⟩,Z1707,Z2619,Z3495⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1181,Z4153,Z1181,Z1181⟩,Z2017,Z2803⟩,⟨⟨(R u44 Z542 44),Z3921,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1403,Z2276,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z804 1),Z4009,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1549 63),(R (R Z2434 u107 107) u127 127),Z3301⟩,⟨⟨Z986,Z4081,Z986,Z986⟩,Z1752,Z2657,Z3563⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3829,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1235 57),(R u57 Z2078 57),Z2833⟩,⟨⟨(R u6 Z635 6),Z3945,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),(R Z2324 u105 105),Z3096⟩,⟨⟨Z868,(R Z4029 u76 76),Z868,Z868⟩,Z1611,(R u57 Z2493 57),Z3331⟩,⟨⟨(R Z1053 u69 69),Z4098,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1863,Z2686,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1103 70),Z4120,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1944 70),Z2754⟩,⟨⟨Z421,Z3875,Z421,Z421⟩,Z1344,(R u44 Z2175 44),Z2885⟩,⟨⟨(R u7 Z700 7),Z3968,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,Z2358,(R Z3183 u61 61)⟩,⟨⟨Z924,(R Z4051 u100 100),Z924,Z924⟩,(R u1 Z1644 1),Z2586,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1988 71),Z2782⟩,⟨⟨Z478,Z3908,Z478,Z478⟩,Z1381,(R u44 Z2235 44),(R u57 Z2920 57)⟩,⟨⟨Z749,Z3989,Z749,Z749⟩,Z1531,(R u63 Z2388 63),(R u63 Z3267 63)⟩,⟨⟨Z956,Z4068,Z956,Z956⟩,Z1725,Z2639,Z3508⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3789,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1198,Z4158,Z1198,Z1198⟩,Z2028,(R u63 Z2808 63)⟩,⟨⟨Z596,Z3927,Z596,Z596⟩,Z1410,Z2283,Z2972⟩,⟨⟨Z814,(R Z4017 u76 76),Z814,Z814⟩,Z1555,(R u44 Z2440 44),Z3308⟩,⟨⟨Z1000,Z4085,Z1000,Z1000⟩,Z1769,Z2662,Z3569⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3837,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1280,Z2086,(R Z2853 u127 127)⟩,⟨⟨(R u6 Z648 6),Z3949,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u125 Z1458 125),Z2333,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z882,Z4034,Z882,Z882⟩,Z1616,(R u57 Z2502 57),Z3341⟩,⟨⟨Z1057,(R (R Z4103 u100 100) u107 107),Z1057,Z1057⟩,(R Z1875 u5 5),(R Z2696 u100 100),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u6 Z1073 6),(R Z4108 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1902 u69 69),Z2704⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3854,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1294,(R u44 Z2128 44),Z2859⟩,⟨⟨(R u70 Z667 70),(R Z3955 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1484,Z2339,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z894,Z4039,Z894,Z894⟩,Z1621,Z2541,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3719,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1120 7),(R Z4126 u107 107),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1952,Z2760⟩,⟨⟨Z437,Z3880,Z437,Z437⟩,Z1353,(R u44 Z2224 44),Z2902⟩,⟨⟨(R u71 Z717 71),Z3973,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2366,(R u63 Z3220 63)⟩,⟨⟨Z935,Z4056,Z935,Z935⟩,(R u1 Z1659 1),Z2594,Z3445⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3767,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1163,Z4144,Z1163,Z1163⟩,(R u71 Z1999 71),Z2790⟩,⟨⟨Z512,Z3913,Z512,Z512⟩,Z1388,(R u44 Z2240 44),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z761,(R Z3996 u107 107),Z761,Z761⟩,(R u63 Z1538 63),(R u63 Z2398 63),(R u63 Z3272 63)⟩,⟨⟨Z973,Z4073,Z973,Z973⟩,(R Z1743 u100 100),Z2647,Z3519⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3806,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u57 Z1220 57),Z4165,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z2059 u100 100),(R u63 Z2815 63)⟩,⟨⟨Z610,Z3932,Z610,Z610⟩,(R Z1422 u76 76),Z2294,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z845,(R (R Z4022 u76 76) u107 107),Z845,Z845⟩,(R Z1583 u127 127),(R Z2482 u108 108),Z3317⟩,⟨⟨Z1009,Z4091,Z1009,Z1009⟩,(R u44 Z1804 44),Z2667,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1089 70),(R Z4113 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1915 6),Z2713⟩,⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2865⟩,⟨⟨(R u70 Z676 70),(R Z3959 u107 107),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,Z2343,Z3158⟩,⟨⟨Z900,Z4043,Z900,Z900⟩,Z1634,Z2564,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1127 7),(R Z4130 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1968 7),Z2765⟩,⟨⟨Z454,Z3884,Z454,Z454⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2228 44),Z2908⟩,⟨⟨(R u71 Z726 71),(R Z3979 u76 76),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,Z2371,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z945,Z4060,Z945,Z945⟩,(R (R Z1687 u105 105) u113 113),Z2615,Z3483⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3776,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1174,Z4149,Z1174,Z1174⟩,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u44 Z531 44),Z3918,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1392,(R u44 Z2247 44),(R u57 Z2950 57)⟩,⟨⟨(R u1 Z795 1),Z4003,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1545,Z2410,Z3279⟩,⟨⟨Z977,(R Z4078 u100 100),Z977,Z977⟩,Z1747,Z2653,Z3534⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3826,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1229 57),(R u57 Z2072 57),(R u63 Z2821 63)⟩,⟨⟨(R Z627 u69 69),Z3936,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R Z2302 u61 61),(R u57 Z3015 57)⟩,⟨⟨Z860,(R Z4026 u76 76),Z860,Z860⟩,Z1587,(R Z2486 u108 108),Z3321⟩,⟨⟨(R Z1025 u5 5),Z4095,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1857,Z2678,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1099 70),Z4117,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1925 6),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),(R (R Z2168 u105 105) u122 122),Z2881⟩,⟨⟨(R u7 Z694 7),Z3965,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1496,Z2351,(R Z3180 u61 61)⟩,⟨⟨Z907,Z4048,Z907,Z907⟩,Z1638,Z2579,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3746,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1976 7),Z2771⟩,⟨⟨(R Z469 u76 76),Z3905,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1378,(R u44 Z2232 44),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z732 71),Z3984,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2382,Z3264⟩,⟨⟨Z951,(R Z4065 u100 100),Z951,Z951⟩,Z1715,Z2620,Z3496⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3784,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1184,Z4154,Z1184,Z1184⟩,Z2019,Z2804⟩,⟨⟨(R u44 Z543 44),Z3923,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1405,Z2278,(R u57 Z2954 57)⟩,⟨⟨(R u1 Z808 1),Z4011,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1550 63),Z2435,Z3302⟩,⟨⟨Z990,Z4082,Z990,Z990⟩,Z1754,Z2658,Z3564⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3830,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u57 Z2080 57),Z2836⟩,⟨⟨(R u6 Z638 6),Z3946,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2329,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z873,(R Z4030 u76 76),Z873,Z873⟩,Z1612,(R u57 Z2496 57),Z3333⟩,⟨⟨(R Z1054 u69 69),Z4099,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1866,Z2688,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z4121,Z1105,Z1105⟩,(R u70 Z1946 70),Z2755⟩,⟨⟨Z424,Z3876,Z424,Z424⟩,Z1345,(R u44 Z2179 44),Z2887⟩,⟨⟨(R u7 Z701 7),Z3969,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1502,Z2359,(R u125 Z3186 125)⟩,⟨⟨Z926,Z4052,Z926,Z926⟩,(R u1 Z1647 1),(R (R Z2588 u113 113) u122 122),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1153 71),Z4140,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1991 71),Z2783⟩,⟨⟨Z480,Z3909,Z480,Z480⟩,Z1383,(R u44 Z2236 44),(R u57 Z2922 57)⟩,⟨⟨Z751,(R Z3991 u100 100),Z751,Z751⟩,Z1532,(R u63 Z2390 63),(R u63 Z3268 63)⟩,⟨⟨Z958,Z4069,Z958,Z958⟩,Z1727,(R (R Z2641 u113 113) u123 123),Z3509⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3792,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1200,Z4159,Z1200,Z1200⟩,Z2033,(R u63 Z2811 63)⟩,⟨⟨Z599,Z3928,Z599,Z599⟩,Z1412,Z2285,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u65 Z821 65),(R Z4018 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1565,(R u44 Z2446 44),Z3309⟩,⟨⟨Z1001,Z4086,Z1001,Z1001⟩,Z1784,Z2663,Z3570⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3839,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1290,Z2117,(R Z2854 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3950,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1475 u89 89),Z2334,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z884,Z4035,Z884,Z884⟩,Z1617,(R u57 Z2503 57),Z3353⟩,⟨⟨(R u6 Z1060 6),(R Z4104 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1880,(R Z2697 u100 100),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1074 6),(R Z4109 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1909 6),Z2707⟩,⟨⟨Z368,Z3858,Z368,Z368⟩,Z1295,(R u44 Z2130 44),Z2860⟩,⟨⟨(R u70 Z668 70),(R Z3956 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1485,Z2340,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z895,Z4040,Z895,Z895⟩,Z1622,Z2548,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3725,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1122 7),(R Z4127 u107 107),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1962 7),Z2761⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2225 44),Z2904⟩,⟨⟨(R u71 Z720 71),Z3974,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2367,(R u63 Z3231 63)⟩,⟨⟨Z937,Z4057,Z937,Z937⟩,(R u65 Z1670 65),Z2595,Z3446⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3769,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1168,Z4145,Z1168,Z1168⟩,(R u71 Z2000 71),Z2791⟩,⟨⟨(R (R Z522 u76 76) u107 107),(R Z3915 u100 100),(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1389,(R u44 Z2241 44),(R u57 Z2947 57)⟩,⟨⟨Z781,Z3997,Z781,Z781⟩,(R u63 Z1541 63),(R u63 Z2399 63),(R u63 Z3273 63)⟩,⟨⟨Z974,Z4074,Z974,Z974⟩,Z1744,Z2648,Z3521⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3816,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1223 57),(R Z2060 u100 100),(R u63 Z2817 63)⟩,⟨⟨Z612,Z3933,Z612,Z612⟩,(R Z1427 u76 76),(R Z2297 u61 61),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z847,(R Z4023 u76 76),Z847,Z847⟩,(R Z1584 u127 127),(R Z2483 u108 108),Z3318⟩,⟨⟨Z1013,(R Z4092 u107 107),Z1013,Z1013⟩,(R u44 Z1810 44),Z2674,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1918 6),Z2719⟩,⟨⟨(R u1 Z386 1),Z3862,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2165 u105 105) u108 108),Z2871⟩,⟨⟨(R u70 Z677 70),(R Z3960 u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,Z2345,Z3173⟩,⟨⟨Z902,Z4044,Z902,Z902⟩,Z1635,Z2565,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1129 7),Z4132,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1971 7),Z2767⟩,⟨⟨Z457,Z3886,Z457,Z457⟩,Z1375,(R u44 Z2229 44),Z2909⟩,⟨⟨(R u71 Z727 71),(R Z3980 u76 76),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,Z2372,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z947,Z4061,Z947,Z947⟩,Z1693,Z2616,Z3488⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3778,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1176,Z4150,Z1176,Z1176⟩,Z2005,Z2800⟩,⟨⟨(R u44 Z534 44),(R Z3919 u107 107),(R u44 Z534 44),(R u44 Z534 44)⟩,Z1393,(R u44 Z2248 44),(R u57 Z2951 57)⟩,⟨⟨(R u1 Z798 1),Z4005,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1546,Z2412,Z3280⟩,⟨⟨Z981,Z4079,Z981,Z981⟩,Z1749,Z2654,Z3545⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3827,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1231 57),(R u57 Z2074 57),(R u63 Z2823 63)⟩,⟨⟨(R Z628 u69 69),(R Z3943 u76 76),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1440,(R u125 Z2305 125),Z3052⟩,⟨⟨Z863,(R Z4027 u76 76),Z863,Z863⟩,Z1609,(R Z2487 u108 108),Z3323⟩,⟨⟨(R Z1027 u5 5),Z4096,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1858,Z2682,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1926,(R Z2749 u113 113)⟩,⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1322,(R (R Z2169 u108 108) u122 122),Z2883⟩,⟨⟨(R u7 Z695 7),Z3966,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1497,Z2356,(R Z3181 u61 61)⟩,⟨⟨Z913,Z4049,Z913,Z913⟩,Z1639,Z2580,Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3749,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1148 71),Z4136,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1978 7),Z2776⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,Z1379,(R u44 Z2233 44),(R u57 Z2917 57)⟩,⟨⟨Z739,Z3985,Z739,Z739⟩,Z1529,(R u63 Z2385 63),(R u63 Z3265 63)⟩,⟨⟨Z952,Z4066,Z952,Z952⟩,Z1716,Z2626,Z3500⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3786,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1187,Z4155,Z1187,Z1187⟩,Z2023,Z2806⟩,⟨⟨Z580,Z3925,Z580,Z580⟩,Z1406,Z2280,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z809 1),(R Z4015 u76 76),(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1552 63),(R u44 Z2436 44),Z3303⟩,⟨⟨Z992,Z4083,Z992,Z992⟩,Z1760,Z2659,Z3566⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3833,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1274,(R u57 Z2081 57),Z2838⟩,⟨⟨(R u6 Z642 6),Z3947,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),Z2330,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z875,Z4032,Z875,Z875⟩,Z1613,(R u57 Z2497 57),Z3335⟩,⟨⟨(R Z1055 u69 69),Z4100,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1869,Z2691,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3701,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1113 7),(R Z4123 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1947 70),Z2756⟩,⟨⟨Z427,Z3877,Z427,Z427⟩,Z1346,Z2181,Z2894⟩,⟨⟨(R u7 Z704 7),Z3970,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,Z2360,(R u125 Z3187 125)⟩,⟨⟨Z928,(R Z4053 u107 107),Z928,Z928⟩,(R u1 Z1650 1),(R (R Z2589 u113 113) u122 122),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1155 71),Z4141,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1993 71),Z2784⟩,⟨⟨Z484,Z3910,Z484,Z484⟩,Z1384,(R u44 Z2237 44),(R u57 Z2926 57)⟩,⟨⟨Z755,(R Z3992 u100 100),Z755,Z755⟩,Z1533,(R u63 Z2392 63),(R u63 Z3269 63)⟩,⟨⟨Z962,Z4070,Z962,Z962⟩,Z1736,(R (R Z2642 u113 113) u123 123),Z3510⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3801,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1204,Z4160,Z1204,Z1204⟩,Z2034,Z2812⟩,⟨⟨(R Z601 u5 5),Z3929,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1414,Z2287,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z824 65),(R Z4019 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1566,Z2459,Z3310⟩,⟨⟨Z1002,Z4087,Z1002,Z1002⟩,(R (R Z1794 u100 100) u107 107),Z2664,Z3572⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3841,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1291,(R u44 Z2118 44),(R Z2856 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3951,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,Z2335,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z886,(R Z4036 u100 100),Z886,Z886⟩,Z1618,(R u57 Z2505 57),Z3372⟩,⟨⟨(R u6 Z1063 6),(R Z4105 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1886,(R Z2698 u100 100),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1076 6),(R Z4110 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1912 6),Z2710⟩,⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1306,Z2142,Z2862⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,Z2341,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z896,Z4041,Z896,Z896⟩,Z1623,Z2562,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3729,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1124 7),(R Z4128 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1965 7),Z2762⟩,⟨⟨Z443,Z3882,Z443,Z443⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2226 44),Z2906⟩,⟨⟨(R u71 Z721 71),Z3975,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2368,(R u63 (R Z3232 u61 61) 63)⟩,⟨⟨Z939,Z4058,Z939,Z939⟩,(R u65 Z1673 65),Z2607,Z3469⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3771,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1170,Z4147,Z1170,Z1170⟩,(R u71 Z2002 71),Z2792⟩,⟨⟨(R (R Z525 u76 76) u107 107),(R Z3916 u100 100),(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,Z1390,(R u44 Z2243 44),(R u57 Z2948 57)⟩,⟨⟨(R Z786 u76 76),Z3999,(R Z786 u76 76),(R Z786 u76 76)⟩,(R u63 Z1543 63),(R u63 Z2401 63),(R u63 Z3274 63)⟩,⟨⟨Z975,Z4075,Z975,Z975⟩,(R Z1745 u100 100),Z2650,Z3522⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3817,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1225 57),(R u57 Z2067 57),Z2819⟩,⟨⟨Z613,Z3934,Z613,Z613⟩,Z1428,(R Z2299 u61 61),(R u57 Z3013 57)⟩,⟨⟨Z854,(R Z4024 u76 76),Z854,Z854⟩,(R Z1585 u127 127),(R Z2484 u108 108),Z3319⟩,⟨⟨Z1019,Z4093,Z1019,Z1019⟩,Z1812,Z2675,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1093 70),Z4115,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1920 6),(R Z2721 u61 61)⟩,⟨⟨Z391,Z3864,Z391,Z391⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2875⟩,⟨⟨(R u70 Z679 70),Z3961,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,Z2346,Z3178⟩,⟨⟨Z903,Z4045,Z903,Z903⟩,Z1636,Z2566,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1973 7),Z2768⟩,⟨⟨Z466,(R Z3903 u76 76),Z466,Z466⟩,Z1376,(R u44 Z2230 44),Z2910⟩,⟨⟨(R u71 Z729 71),Z3981,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,Z2374,(R u63 Z3236 63)⟩,⟨⟨Z948,Z4063,Z948,Z948⟩,Z1705,Z2618,Z3491⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3780,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1178,Z4151,Z1178,Z1178⟩,Z2011,Z2801⟩,⟨⟨(R u44 Z540 44),(R Z3920 u107 107),(R u44 Z540 44),(R u44 Z540 44)⟩,Z1402,(R u44 Z2249 44),(R u57 Z2952 57)⟩,⟨⟨(R u1 Z802 1),Z4007,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1547 63),(R (R Z2433 u107 107) u127 127),Z3284⟩,⟨⟨Z982,(R Z4080 u107 107),Z982,Z982⟩,Z1751,Z2656,Z3546⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3828,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1232 57),(R u57 Z2076 57),(R u63 Z2824 63)⟩,⟨⟨Z633,(R Z3944 u76 76),Z633,Z633⟩,(R Z1450 u61 61),(R u125 Z2316 125),Z3074⟩,⟨⟨Z866,(R Z4028 u76 76),Z866,Z866⟩,Z1610,(R u57 Z2490 57),Z3328⟩,⟨⟨Z1035,Z4097,Z1035,Z1035⟩,Z1860,Z2684,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1938 70),Z2753⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3874,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1340,(R u44 Z2171 44),Z2884⟩,⟨⟨(R u7 Z697 7),Z3967,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,Z2357,(R Z3182 u61 61)⟩,⟨⟨Z916,Z4050,Z916,Z916⟩,Z1640,Z2583,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1150 71),Z4137,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1979,Z2780⟩,⟨⟨Z477,Z3907,Z477,Z477⟩,Z1380,(R u44 Z2234 44),(R u57 Z2918 57)⟩,⟨⟨Z745,Z3987,Z745,Z745⟩,Z1530,Z2386,(R u63 Z3266 63)⟩,⟨⟨Z953,(R Z4067 u107 107),Z953,Z953⟩,Z1724,Z2630,Z3501⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3787,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,Z2025,Z2807⟩,⟨⟨Z590,Z3926,Z590,Z590⟩,Z1408,Z2281,(R u57 Z2956 57)⟩,⟨⟨(R u1 Z811 1),(R Z4016 u76 76),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1553 63),Z2437,Z3307⟩,⟨⟨Z998,Z4084,Z998,Z998⟩,Z1768,Z2660,Z3568⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3835,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1277,(R u57 Z2083 57),Z2839⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),Z2332,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z880,Z4033,Z880,Z880⟩,Z1614,(R u57 Z2499 57),Z3339⟩,⟨⟨(R Z1056 u69 69),(R Z4102 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1874 u5 5),(R Z2694 u100 100),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3710,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1116 7),(R Z4124 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1949 70),Z2757⟩,⟨⟨Z431,Z3878,Z431,Z431⟩,Z1347,Z2183,Z2896⟩,⟨⟨(R u7 Z706 7),Z3971,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,Z2361,(R u125 Z3188 125)⟩,⟨⟨Z931,Z4054,Z931,Z931⟩,(R u1 Z1653 1),(R (R Z2591 u113 113) u122 122),Z3441⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R u71 Z1156 71),Z4142,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1994 71),Z2785⟩,⟨⟨Z490,Z3911,Z490,Z490⟩,Z1386,(R u44 Z2238 44),(R u57 Z2927 57)⟩,⟨⟨Z758,Z3993,Z758,Z758⟩,Z1534,(R u63 Z2394 63),(R u63 Z3270 63)⟩,⟨⟨Z964,Z4071,Z964,Z964⟩,(R Z1741 u100 100),(R (R Z2644 u113 113) u123 123),Z3512⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3803,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1210,Z4162,Z1210,Z1210⟩,Z2045,Z2813⟩,⟨⟨(R Z602 u5 5),Z3930,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,Z2289,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z830 65),(R (R Z4020 u76 76) u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1572,Z2470,(R Z3312 u127 127)⟩,⟨⟨Z1003,Z4088,Z1003,Z1003⟩,(R (R Z1796 u100 100) u107 107),Z2665,Z3574⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3848,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1292,(R u44 Z2121 44),(R Z2857 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3952,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,Z2336,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z889,Z4037,Z889,Z889⟩,Z1619,(R u57 Z2506 57),Z3373⟩,⟨⟨(R u6 Z1067 6),(R Z4106 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1900 u69 69),(R Z2699 u100 100),Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866923 ok1866923)
