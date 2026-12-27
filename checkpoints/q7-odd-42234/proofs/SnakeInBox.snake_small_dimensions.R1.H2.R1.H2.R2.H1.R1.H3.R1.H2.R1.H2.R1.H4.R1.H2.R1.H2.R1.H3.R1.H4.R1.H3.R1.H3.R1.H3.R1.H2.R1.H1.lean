import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 14966989007) (lf 140203907735727)) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (lf 35737953558553) (lf 1794139) (lf 1153058409375531192)) (node (node (lf 6241394717) (lf 128654135607336) (lf 6241394717) (lf 6241394717)) (lf 139101174472885) (lf 123710025179345) (lf 9482770506747171700960)) (node (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 55531042054213) (lf 136904835899561) (lf 3375425))) (node (node (node (lf 1122437) (lf 11275378728) (lf 1122437) (lf 1122437)) (lf 12819226791) (lf 132506252353741) (lf 111225898279995991998988336)) (node (node (lf 1237015) (lf 12886089792) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 53332555767885) (lf 14093889002892771967038)) (node (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (lf 35738356211759) (lf 128108474179749) (lf 3383707)) (node (node (lf 8486322024707362447494) (lf 126458199326806) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 56630687883331) (lf 130857723322538) (lf 3375445))) (node (node (node (lf 110512261243017) (lf 15033171973) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 999917878962077846) (lf 1024121)) (node (node (lf 84628054252200188107210760) (lf 16644186232) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1531963) (lf 1826911) (lf 70927023808609)) (node (node (lf 123705863938201) (lf 138550679928886) (lf 123705863938201) (lf 123705863938201)) (lf 140200551866527) (lf 1071984270166769830) (lf 3391763)) (node (node (lf 8560081976655523119240) (lf 131956428636256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595147973) (lf 132507057873069) (lf 3440993))) (node (node (node (lf 1302663) (lf 1105937) (lf 1302663) (lf 1302663)) (lf 103366241058964) (lf 66526426865689) (lf 2089143)) (node (node (lf 50031738707987) (lf 128653061865496) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026781) (lf 140202699612375) (lf 141304359002353)) (node (node (lf 125905424130211) (lf 117660629778496) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744829) (lf 66528037642281) (lf 3309867)) (node (node (lf 129205167055019) (lf 136355146301546) (lf 129205167055019) (lf 129205167055019)) (lf 893005) (lf 9298240007367613317292) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 16040845519) (lf 140203773485231)) (node (node (lf 10134659219) (lf 16107233392) (lf 10134659219) (lf 10134659219)) (lf 35737953542185) (lf 14899970267) (lf 141304224653501)) (node (node (lf 14832345243) (lf 139649252048936) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 141302345474265) (lf 9482770504547611443392)) (node (node (lf 56628540203047) (lf 14630469716) (lf 56628540203047) (lf 56628540203047)) (lf 125907840344261) (lf 132506789159081) (lf 3506497))) (node (node (node (lf 73735) (lf 12214902838) (lf 73735) (lf 73735)) (lf 1450033) (lf 8855446076609906966672) (lf 132507192074417)) (node (node (lf 47830836387863) (lf 14362001425) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184565) (lf 123709890977997) (lf 17249067231)) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 127558718357668) (lf 3178765)) (node (node (lf 89464347826477860678582308) (lf 138552827412566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 113812943986883) (lf 62129722712165) (lf 3408215))) (node (node (node (lf 9887797121271134814212) (lf 15435874309) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132504104607917) (lf 66526426882133) (lf 1024101)) (node (node (lf 101715631349897) (lf 92369177608216) (lf 101715631349897) (lf 101715631349897)) (lf 105016045559979) (lf 53332690034719) (lf 70927023611969)) (node (node (lf 8264866511433774596240) (lf 12482936890) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588751483038) (lf 57731273498697) (lf 3490073)) (node (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (lf 8560262142083443769540) (lf 139104127639757) (lf 3539297))) (node (node (node (lf 1695903) (lf 12080701492) (lf 1695903) (lf 1695903)) (lf 1396149973103861782) (lf 66526426767385) (lf 1144050660230742198)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 95509714830349899516968988) (lf 9371954918370892693662) (lf 141304358969569)) (node (node (lf 125905692598437) (lf 128655746220096) (lf 125905692598437) (lf 125905692598437)) (lf 141300197695665) (lf 136904835916005) (lf 3359031)) (node (node (lf 1053944579064430763) (lf 138554572243056) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14027432133) (lf 69826572574823) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 91277957943850287122169894) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 35737953443865) (lf 14765744282) (lf 140754468831420)) (node (node (lf 12684861589) (lf 109963242962996) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 8302034753247350751392) (lf 3219847)) (node (node (lf 127004935774371) (lf 15704342612) (lf 127004935774371) (lf 127004935774371)) (lf 1026932878448541828) (lf 8855486620552901755048) (lf 3227975))) (node (node (node (lf 1122439) (lf 12885991488) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 12544200349672429617172) (lf 141303419314353)) (node (node (lf 47832446984211) (lf 15033573472) (lf 47832446984211) (lf 47832446984211)) (lf 106115288604825) (lf 139103053766813) (lf 17114587327)) (node (node (lf 14966841503) (lf 117659958689846) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 57731273252903) (lf 3293453)) (node (node (lf 97318121824421) (lf 126458467762266) (lf 97318121824421) (lf 97318121824421)) (lf 8486466157489772093574) (lf 68727060930661) (lf 3539287))) (node (node (node (lf 1679517) (lf 16107217008) (lf 1679517) (lf 1679517)) (lf 8855301943827497320592) (lf 53332287348761) (lf 827445)) (node (node (lf 7969822186296669536392) (lf 105563317338136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637226) (lf 69825364451415) (lf 70926889525345)) (node (node (lf 1306066984232058915) (lf 126456320278586) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356162593) (lf 62129454243881) (lf 3211553)) (node (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443769480) (lf 132507057823917) (lf 3457383))) (node (node (node (lf 139273) (lf 13422878792) (lf 139273) (lf 139273)) (lf 105015642742935) (lf 136904298930377) (lf 17249018089)) (node (node (lf 120409073901723) (lf 105564391079976) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 53332287299617) (lf 141304224751809)) (node (node (lf 8412490009117514285188) (lf 139650862661696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933595480224) (lf 132506789404873) (lf 3506487)) (node (node (lf 3288703019) (lf 139654889193596) (lf 3288703019) (lf 3288703019)) (lf 15906480325) (lf 69826438324327) (lf 3375481)))) (node (node (node (node (lf 73733) (lf 1187973) (lf 73733) (lf 73733)) (lf 16040468655) (lf 62128917192777) (lf 62129856716849)) (node (node (lf 99516339626131) (lf 12080783412) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719541) (lf 53332555817037) (lf 2089087)) (node (node (lf 2214846487) (lf 123157382692916) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 9445746396616225063072) (lf 3449251)) (node (node (lf 127005875298467) (lf 17046683732) (lf 127005875298467) (lf 127005875298467)) (lf 47834058006599) (lf 7315742763) (lf 3457353))) (node (node (node (lf 1122313) (lf 1089620) (lf 1122313) (lf 1122313)) (lf 97318524526761) (lf 1540279456911376406) (lf 8892402629997261095088)) (node (node (lf 7896026205551422750854) (lf 15436226662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7084382990303170461848) (lf 1008927827197264028) (lf 70927023841393)) (node (node (lf 53330676293661) (lf 126456051843126) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 13208364209916567142438) (lf 3244303)) (node (node (lf 101716705222793) (lf 139652607492186) (lf 101716705222793) (lf 101716705222793)) (lf 99135754527527676485877828) (lf 110016824881924623227781164) (lf 3342685))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996881045) (lf 53332287332425) (lf 2040023)) (node (node (lf 32437673631771) (lf 119856968712216) (lf 32437673631771) (lf 32437673631771)) (lf 104466155389082) (lf 123710025195727) (lf 70926621089857)) (node (node (lf 93469629776035) (lf 138550948364346) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228421268019740704) (lf 66528037642341) (lf 3375401)) (node (node (lf 129204227498147) (lf 136354877866086) (lf 129204227498147) (lf 129204227498147)) (lf 7181393987) (lf 139104127590573) (lf 3457387))) (node (node (node (lf 1187977) (lf 14362402902) (lf 1187977) (lf 1187977)) (lf 31339772813353) (lf 1117015867454570696) (lf 16712016057)) (node (node (lf 1286173) (lf 119858042454056) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 106390194929469984315408416) (lf 141303956250849)) (node (node (lf 25841275035683) (lf 125357748158536) (lf 25841275035683) (lf 25841275035683)) (lf 581699) (lf 136905372803301) (lf 3522875)) (node (lf 11611234469) (lf 663631) (lf 132507192090831) (lf 3473785))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 16040730831) (lf 140203773485287)) (node (node (lf 1543675923) (lf 15435874311) (lf 1543675923) (lf 1543675923)) (lf 66524816023607) (lf 6241869851) (lf 2072701)) (node (node (lf 10805813403) (lf 131952670539816) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 123710025179297) (lf 9482770506747171700928)) (node (node (lf 56628540153895) (lf 138551887888456) (lf 56628540153895) (lf 56628540153895)) (lf 112713432342723) (lf 128108474212521) (lf 3408193))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (lf 16040452263) (lf 132506252353737) (lf 111225898279995991730552880)) (node (node (lf 17044108140563) (lf 13422960712) (lf 17044108140563) (lf 17044108140563)) (lf 136902151184567) (lf 68725987057749) (lf 14093889002892771967038)) (node (node (lf 12819112095) (lf 136351522422836) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 130307497435301) (lf 3178761)) (node (node (lf 8486322024707295297670) (lf 128657222615126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56630687948871) (lf 15839617194) (lf 3391829))) (node (node (node (lf 6198790635083801870468) (lf 15033475168) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132504104607919) (lf 1777753) (lf 991333)) (node (node (lf 88520954912905) (lf 16912449553) (lf 88520954912905) (lf 88520954912905)) (lf 1414164371881812010) (lf 53332690034775) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 139650191573046) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 1908841) (lf 3424531)) (node (node (lf 8560118005452542083208) (lf 136354475212896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311039013061) (lf 139104127639781) (lf 3473761))) (node (node (node (lf 1433735) (lf 1187975) (lf 1433735) (lf 1433735)) (lf 846777897163456660) (lf 66526963769417) (lf 1892567)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311931) (lf 122610245099679) (lf 141304359002337)) (node (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (lf 106115691389089) (lf 62129453998121) (lf 3522863)) (node (node (lf 129205167022243) (lf 138554169589866) (lf 129205167022243) (lf 129205167022243)) (lf 6241787981) (lf 1957999) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (lf 8707709976289488486564) (lf 1071978771065200838) (lf 9372026984762366017742)) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (lf 35737953542169) (lf 122060556427418) (lf 141304224522429)) (node (node (lf 10805813397) (lf 100067638165556) (lf 10805813397) (lf 10805813397)) (lf 7084401006900703232156) (lf 123709890896033) (lf 3162371)) (node (node (lf 88858040197222780681601030) (lf 15033172052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 918844288368394372) (lf 136904835670185) (lf 3522881))) (node (node (node (lf 188423) (lf 12482723845) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 8855446076609906933904) (lf 141303419347177)) (node (node (lf 47832447000599) (lf 14362484822) (lf 47832447000599) (lf 47832447000599)) (lf 101716973658265) (lf 139103322218715) (lf 17249067199)) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 129757741613220) (lf 3195149)) (node (node (lf 89464347826474012186542088) (lf 139652339056726) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007083520195) (lf 68727060930667) (lf 3424599))) (node (node (node (lf 1286289) (lf 15436128358) (lf 1286289) (lf 1286289)) (lf 132504104607913) (lf 48934106603545) (lf 1024085)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559963) (lf 53332690001999) (lf 70926889590897)) (node (node (lf 8265006124671624773776) (lf 117660227125306) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588483047582) (lf 57731273498665) (lf 3522841)) (node (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 7969930299079227113608) (lf 139104127639725) (lf 3359079))) (node (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 1396146674501730326) (lf 136904298930391) (lf 2039929)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 9371950412022486253726) (lf 141304358969537)) (node (node (lf 125906229469349) (lf 131954281152576) (lf 125906229469349) (lf 125906229469349)) (lf 7121298999747529801888) (lf 128108608659657) (lf 3408183)) (node (node (lf 1053944578930204834) (lf 139654083887216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14832771277) (lf 62129856897103) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 1105925) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 53331750395977) (lf 9372026984762097385646)) (node (node (lf 46731190542357) (lf 17046757502) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023593) (lf 14899962010) (lf 140754468700348)) (node (node (lf 14832345237) (lf 12080283700) (lf 14832345237) (lf 14832345237)) (lf 9298010295745849426076) (lf 9445746397716005191840) (lf 3227907)) (node (node (lf 127005338443943) (lf 16107044948) (lf 127005338443943) (lf 127005338443943)) (lf 1026932878649892996) (lf 9150634525732254580904) (lf 3375433))) (node (node (node (lf 1237127) (lf 13422362629) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 1761367) (lf 132506789224625)) (node (node (lf 47832447049751) (lf 15301640209) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184553) (lf 139103322218701) (lf 1153061708313116862)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 1612349146718330950) (lf 3326221)) (node (node (lf 101716705222823) (lf 131956025983066) (lf 101716705222823) (lf 101716705222823)) (lf 8486466157489704943750) (lf 62129722662989) (lf 3391835))) (node (node (node (lf 1679533) (lf 16643981317) (lf 1679533) (lf 1679533)) (lf 8855301943827497287824) (lf 66526426882121) (lf 696373)) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637210) (lf 69825364451359) (lf 70926889525313)) (node (node (lf 11208532131) (lf 128655343566906) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268288241712) (lf 66527500755017) (lf 3277089)) (node (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443753096) (lf 139104396091597) (lf 3506535))) (node (node (node (lf 270353) (lf 688135) (lf 270353) (lf 270353)) (lf 855785096552431766) (lf 123709622395033) (lf 17249018073)) (node (node (lf 120409073868947) (lf 109962437656616) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 106390194929471084095537232) (lf 141304224686305)) (node (node (lf 8412526040113556504708) (lf 13422461000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933327044768) (lf 132506789404841) (lf 3522871)) (node (lf 4094009387) (lf 15906611405) (lf 61030076833839) (lf 3408249)))) (node (node (node (node (lf 172037) (lf 10200743941) (lf 172037) (lf 172037)) (lf 11745452199) (lf 101553310987325458780586000) (lf 62129722695729)) (node (node (lf 99516339658901) (lf 12215001142) (lf 99516339658901) (lf 99516339658901)) (lf 101717107974313) (lf 68725987057755) (lf 1720445434923434078)) (node (node (lf 4228128799) (lf 125356405981236) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 1876069) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 119861129461846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630151028807) (lf 1630363545496281130) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 14362001413) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 12617996333166656798742) (lf 9445818464107209818288)) (node (node (lf 1253401) (lf 15704662122) (lf 1253401) (lf 1253401)) (lf 9150449853405433594024) (lf 1135030266232520860) (lf 70927023841377)) (node (node (lf 53330676293657) (lf 128655075131446) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 1612349146650951718) (lf 3260687)) (node (node (lf 128104984289417) (lf 125359358771296) (lf 128104984289417) (lf 128104984289417)) (lf 99135754527523827993837576) (lf 132507057873125) (lf 3318163))) (node (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 103366442524836) (lf 66526963769429) (lf 2039991)) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 140202833862875) (lf 70926620958785)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 96718788228420168508112928) (lf 62129454227497) (lf 3408169)) (node (node (lf 129205167038635) (lf 138553901154406) (lf 129205167038635) (lf 129205167038635)) (lf 1486237360290627650) (lf 8855504637150434525356) (lf 3506539))) (node (node (node (lf 1319057) (lf 14630838362) (lf 1319057) (lf 1319057)) (lf 31339772813337) (lf 1008925627905540248) (lf 16711884985)) (node (node (lf 2214830107) (lf 123156577386536) (lf 2214830107) (lf 2214830107)) (lf 139100906021021) (lf 123710025212113) (lf 141303956250817)) (node (node (lf 30239321546787) (lf 126457259802696) (lf 30239321546787) (lf 30239321546787)) (lf 13356277955) (lf 132506789388489) (lf 3277117)) (node (lf 12684992683) (lf 5436465223) (lf 132507192090799) (lf 3506553))))) (node (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 14966972615) (lf 131407411994831)) (node (node (lf 1812127763) (lf 15436144742) (lf 1812127763) (lf 1812127763)) (lf 31339772715033) (lf 1558297154291458074) (lf 8389501021)) (node (node (lf 10537361557) (lf 136350717116456) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 141302345490641) (lf 9482770506747171569856)) (node (node (lf 56628003266595) (lf 139651399532616) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 136905372803273) (lf 3440961))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (lf 16040583343) (lf 8265082710607389065360) (lf 111225898279994892218925104)) (node (node (lf 30238247673875) (lf 688145) (lf 30238247673875) (lf 30238247673875)) (lf 106115288703145) (lf 53332555767837) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 129757943210180) (lf 3211529)) (node (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 98530627489893313900199942) (lf 15973834922) (lf 3424597))) (node (node (node (lf 7379382255801213173892) (lf 15301640197) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751766697) (lf 53332287348821) (lf 991317)) (node (node (lf 101715631349909) (lf 16912621692) (lf 101715631349909) (lf 101715631349909)) (lf 1414164371881811994) (lf 53332690034767) (lf 70927023743073)) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751548590) (lf 62129454243941) (lf 3375385)) (node (node (lf 8560118009301034123400) (lf 138553498501216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107132035269) (lf 130307900350669) (lf 3490145))) (node (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 1499191) (lf 53332287234073) (lf 1892535)) (node (node (lf 87421711769747) (lf 136349643374616) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 140202699612367) (lf 141304359002305)) (node (node (lf 125906229436579) (lf 125357211287616) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744825) (lf 66527500509225) (lf 3178801)) (node (node (lf 837765199746654370) (lf 139653681234026) (lf 837765199746654370) (lf 837765199746654370)) (lf 7315529805) (lf 62129856929895) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (lf 1433647) (lf 1712209) (lf 9372026984762366017710)) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 122060556427418) (lf 139104127525053)) (node (node (lf 12684894365) (lf 102266661453876) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401697964) (lf 123709622460577) (lf 3187075)) (node (node (lf 96218610196643) (lf 15301640276) (lf 96218610196643) (lf 96218610196643)) (lf 8412634141899923931268) (lf 9150666052579048063176) (lf 3547567))) (node (node (node (lf 319495) (lf 12483338298) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 8855446076609772716176) (lf 141303419347121)) (node (node (lf 30238650327059) (lf 14630920282) (lf 30238650327059) (lf 30238650327059)) (lf 136901614280873) (lf 123709890977949) (lf 141304358887615)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 1062977070777794724) (lf 3244301)) (node (node (lf 89464347826477860678582280) (lf 123159932829786) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127007486189767) (lf 62129722712141) (lf 3473751))) (node (node (node (lf 1679505) (lf 15704563818) (lf 1679505) (lf 1679505)) (lf 7084346957107568115856) (lf 53332287348809) (lf 1024053)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 69825498701911) (lf 70926889590881)) (node (node (lf 8265006124671624741008) (lf 123157785346106) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371806279240076607646) (lf 66528037642343) (lf 3244315)) (node (node (lf 58827831894059) (lf 131956697071716) (lf 58827831894059) (lf 58827831894059)) (lf 8560226109437932765320) (lf 139104396091621) (lf 3408231))) (node (node (node (lf 927837191354318982) (lf 12483354682) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437260579666835849238) (lf 136903762043081) (lf 8121032793)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 1843297) (lf 141304224751857)) (node (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545776) (lf 128108608659625) (lf 3424567)) (node (node (lf 1053944579064422562) (lf 138555109113976) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15906513101) (lf 62129856897071) (lf 3506545)))) (node (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 10201735192) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023577) (lf 1810525) (lf 139104060407996)) (node (node (lf 14832607389) (lf 117659824472116) (lf 14832607389) (lf 14832607389)) (lf 9298023808193998979228) (lf 9445746397716005126304) (lf 3350935)) (node (node (lf 100617059360931) (lf 16643981396) (lf 100617059360931) (lf 100617059360931)) (lf 1630279) (lf 9150666052579047833768) (lf 3408201))) (node (node (node (lf 1368199) (lf 13422862408) (lf 1368199) (lf 1368199)) (lf 62126769446953) (lf 1540282755513507910) (lf 9445818464107210014928)) (node (node (lf 87421443301523) (lf 15302008932) (lf 87421443301523) (lf 87421443301523)) (lf 136902151184537) (lf 139103322218653) (lf 2105473)) (node (node (lf 53328528793625) (lf 123157516910646) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117051) (lf 1612349146718330918) (lf 3162383)) (node (node (lf 128104447402121) (lf 136354072559706) (lf 128104447402121) (lf 128104447402121)) (lf 1646665) (lf 62129722662957) (lf 3440987))) (node (node (node (lf 918828892453732484) (lf 16644087928) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827363070096) (lf 48934106505241) (lf 2089209)) (node (node (lf 7969822190145161560200) (lf 10201235480) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 69825364418639) (lf 70926889394241)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288241696) (lf 66527500754985) (lf 3391779)) (node (node (lf 129204361732267) (lf 128658296356966) (lf 129204361732267) (lf 129204361732267)) (lf 7181393997) (lf 139104396091565) (lf 3539303))) (node (node (node (lf 401425) (lf 1106004) (lf 401425) (lf 401425)) (lf 1515577) (lf 136904298930329) (lf 17249018041)) (node (node (lf 837756402579759250) (lf 11274977320) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 106390194929471084095537184) (lf 141304224686273)) (node (node (lf 8412526040113757855876) (lf 117661166649416) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9445602263833815416992) (lf 136904835915977) (lf 3391803)) (node (lf 7315267629) (lf 1062970472298815684) (lf 69826438291535) (lf 3424633)))) (node (node (node (node (lf 303109) (lf 10201636888) (lf 303109) (lf 303109)) (lf 12819226795) (lf 132506252353743) (lf 111225898279995991999184976)) (node (node (lf 702645114753925252) (lf 12482723857) (lf 702645114753925252) (lf 702645114753925252)) (lf 101717107974297) (lf 53332555816989) (lf 1720445434923434046)) (node (node (lf 2080595991) (lf 126455917625396) (lf 2080595991) (lf 2080595991)) (lf 35738356244511) (lf 130307766132933) (lf 3514795)) (node (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687899719) (lf 15973843179) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 14362386518) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849709) (lf 1540282755446259734) (lf 9445818464106941382832)) (node (node (lf 18143619768341) (lf 16107315312) (lf 18143619768341) (lf 18143619768341)) (lf 9150449853405433495704) (lf 1135028616763637916) (lf 70927023841345)) (node (node (lf 87045020344130017658339344) (lf 131953610063926) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866551) (lf 15638257831) (lf 3293455)) (node (node (lf 6789194545579406164104) (lf 126458870415456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485877768) (lf 139104396091627) (lf 3375457))) (node (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 103366442524820) (lf 53332287332377) (lf 2089191)) (node (node (lf 32437673615379) (lf 125354526933016) (lf 32437673615379) (lf 32437673615379)) (lf 35738222026805) (lf 123710025195679) (lf 70926084087873)) (node (node (lf 95119098552483) (lf 109964048269376) (lf 95119098552483) (lf 95119098552483)) (lf 106115691421881) (lf 66527500738633) (lf 3424553)) (node (node (lf 102816082649251) (lf 139653412798566) (lf 102816082649251) (lf 102816082649251)) (lf 1679437) (lf 9298240007368015970476) (lf 3309933))) (node (node (node (lf 1450129) (lf 15033491552) (lf 1450129) (lf 1450129)) (lf 66524279136309) (lf 1117015867454570648) (lf 141303956185273)) (node (node (lf 4093878299) (lf 125355600674856) (lf 4093878299) (lf 4093878299)) (lf 106115557138605) (lf 141302345490653) (lf 141303956119745)) (node (node (lf 56627600613411) (lf 128656283091016) (lf 56627600613411) (lf 56627600613411)) (lf 13289160899) (lf 132506789388457) (lf 3309885)) (node (lf 15906218155) (lf 647239) (lf 132507192058063) (lf 3539321))))) (node (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 16040714439) (lf 140203773485263)) (node (node (lf 1234000593027235859) (lf 15704580202) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524279136297) (lf 122610379350171) (lf 141304224653533)) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 123709890961617) (lf 9482770506746634698944)) (node (node (lf 56628540137507) (lf 14362001492) (lf 56628540137507) (lf 56628540137507)) (lf 125907840311491) (lf 136905372803241) (lf 3473729))) (node (node (node (lf 1613957) (lf 12214255621) (lf 1613957) (lf 1613957)) (lf 8781505959783715651750) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 30238650343447) (lf 1187924) (lf 30238650343447) (lf 30238650343447)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 17249067247)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 129757943210148) (lf 3227913)) (node (node (lf 26940786663433) (lf 136353804124246) (lf 26940786663433) (lf 26940786663433)) (lf 98531217785703672605851654) (lf 1941613) (lf 3359063))) (node (node (node (lf 7379454313395251101828) (lf 15301910628) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030833321) (lf 48934106603593) (lf 991285)) (node (node (lf 119309428007061) (lf 17046839422) (lf 119309428007061) (lf 119309428007061)) (lf 1414164371814563866) (lf 69825498701915) (lf 70927023743041)) (node (node (lf 7084274890716363292816) (lf 109963645616186) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751548574) (lf 66527500755045) (lf 3408153)) (node (node (lf 8560118009301034107016) (lf 139653010145376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668906181) (lf 130307900350637) (lf 3514795))) (node (node (node (lf 1433759) (lf 11275395112) (lf 1433759) (lf 1433759)) (lf 1396149973103861798) (lf 66526963769369) (lf 1761463)) (node (node (lf 102815008792731) (lf 138548666662936) (lf 102815008792731) (lf 102815008792731)) (lf 95509714816837451367415836) (lf 140202699612319) (lf 141304358969585)) (node (node (lf 99517413531813) (lf 126456722931776) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744817) (lf 132506789404901) (lf 3211569)) (node (node (lf 1053937981860438178) (lf 136355548954736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7315497029) (lf 69826572574827) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 53331750412361) (lf 8855513644349823500462)) (node (node (lf 84672462880915) (lf 16912449543) (lf 84672462880915) (lf 84672462880915)) (lf 66524279119913) (lf 122060556427418) (lf 140754468831452)) (node (node (lf 14832378013) (lf 105565196386356) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401697948) (lf 9445746397716005191888) (lf 3195139)) (node (node (lf 100616656707747) (lf 15435874388) (lf 100616656707747) (lf 100616656707747)) (lf 1026930679425286276) (lf 9150666052579048063144) (lf 3211591))) (node (node (node (lf 581639) (lf 12885426181) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 6241820693) (lf 141303419314385)) (node (node (lf 47830836371475) (lf 15033171985) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280857) (lf 139103053766861) (lf 141304358756543)) (node (node (lf 14966579351) (lf 12214501430) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 1892455) (lf 3260685)) (node (node (lf 89464347826477860678565896) (lf 125358956118106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127008023060679) (lf 62129722712109) (lf 3490135))) (node (node (node (lf 1417373) (lf 16107044869) (lf 1417373) (lf 1417373)) (lf 8855234388183685070992) (lf 66526963769431) (lf 827477)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911211163) (lf 53332690001951) (lf 70926889590849)) (node (node (lf 2886000675) (lf 125356808634426) (lf 2886000675) (lf 2886000675)) (lf 1581121) (lf 62129454243913) (lf 3522847)) (node (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (lf 8560262138234951729288) (lf 132507057823949) (lf 3424615))) (node (node (node (lf 1187857) (lf 12886007872) (lf 1187857) (lf 1187857)) (lf 12819308727) (lf 119311441666201) (lf 13872528070709319761976)) (node (node (lf 102815008776339) (lf 102265856147496) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187741) (lf 53332555800657) (lf 141304224751841)) (node (node (lf 6641602578041397330052) (lf 138551351017536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595545760) (lf 136905372803303) (lf 3473719)) (node (node (lf 1417261) (lf 139654620758136) (lf 1417261) (lf 1417261)) (lf 14832738501) (lf 69826572574799) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 1089553) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 62128917192781) (lf 1974385)) (node (node (lf 99516071190675) (lf 11275477032) (lf 99516071190675) (lf 99516071190675)) (lf 66524279021593) (lf 53332555817045) (lf 1153060608667254972)) (node (node (lf 2214846491) (lf 119858847760436) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 9445746397715736690848) (lf 3416479)) (node (node (lf 127005338427555) (lf 16912449620) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 1925227) (lf 3424585))) (node (node (node (lf 1630343) (lf 688133) (lf 1630343) (lf 1630343)) (lf 91880723694654925561987088) (lf 1540282755513507862) (lf 9445818464107210014896)) (node (node (lf 7896026205551489900678) (lf 15435874321) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614182553) (lf 1135030266232520908) (lf 70927023841401)) (node (node (lf 53330676293663) (lf 125356540198966) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 1612345848116068390) (lf 3211535)) (node (node (lf 101716705222821) (lf 138553095848026) (lf 101716705222821) (lf 101716705222821)) (lf 48933703852103) (lf 110016824868412175078228012) (lf 3490139))) (node (node (node (lf 647215) (lf 16912449541) (lf 647215) (lf 647215)) (lf 1482805) (lf 66526426882073) (lf 2040039)) (node (node (lf 1269787) (lf 117657945423896) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 123710025195735) (lf 70926621089889)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268288176160) (lf 57731273269289) (lf 3227943)) (node (node (lf 102815948431523) (lf 131956831289446) (lf 102815948431523) (lf 102815948431523)) (lf 7181393999) (lf 139104127590605) (lf 3391851))) (node (node (node (lf 663569) (lf 14362001415) (lf 663569) (lf 663569)) (lf 35737953558581) (lf 136903761928345) (lf 16712016089)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 106390194929471083827036192) (lf 141304224555201)) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 128108608430249) (lf 3440955)) (node (lf 11879686315) (lf 1695823) (lf 132507192090855) (lf 3449251)))) (node (node (node (node (lf 565253) (lf 11274616837) (lf 565253) (lf 565253)) (lf 16040452267) (lf 123709085556937) (lf 111225898279995991999184944)) (node (node (lf 810733704834072708) (lf 12483436602) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614297269) (lf 68725718605909) (lf 1720445434923302974)) (node (node (lf 86441664369572614550798358) (lf 128654940913716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956091) (lf 130307766132901) (lf 3547567)) (node (node (lf 8486322021408760414342) (lf 125358687682646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 47834057990211) (lf 130857723322538) (lf 3342673))) (node (node (node (lf 79791760533807327459983364) (lf 14630821978) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783081) (lf 14967054551) (lf 9445818463007429755056)) (node (node (lf 84628054252200188107210772) (lf 16643981329) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405299277976) (lf 1135030266232406172) (lf 70927023808625)) (node (node (lf 87046200935750735069642768) (lf 136351656640566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 16040911015) (lf 3326223)) (node (node (lf 8560118009301034123428) (lf 128657893703776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 99135754527527676485861384) (lf 132507057873101) (lf 3408225))) (node (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 101167217803412) (lf 66526426865737) (lf 2089175)) (node (node (lf 50031738740763) (lf 126454038577176) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026797) (lf 122610245099727) (lf 141304359002361)) (node (node (lf 99517145063587) (lf 12885590080) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421857) (lf 66528037642313) (lf 3457321)) (node (node (lf 129204361715875) (lf 131957099724906) (lf 129204361715875) (lf 129204361715875)) (lf 663629) (lf 9298226494919463764140) (lf 3342701))) (node (node (node (lf 1712273) (lf 15301640199) (lf 1712273) (lf 1712273)) (lf 35737953558569) (lf 1117015867454455960) (lf 136904835801273)) (node (node (lf 4093911069) (lf 126455112319016) (lf 4093911069) (lf 4093911069)) (lf 106115557138589) (lf 123710025212065) (lf 141303419248833)) (node (node (lf 30239724216359) (lf 131954818023496) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 136904835899593) (lf 3350935)) (node (lf 11879686309) (lf 7449862223) (lf 132507192058031) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2632d889a958f0e74562c5f10a652b0e266869a958317c429a4abf852e19ba55ec0ab15770c641344ab98c9e229a55bc65711711da63b488070e892ad636f868e8e6f1cdc02c4a81815609aa50dca8107710f864038a1a87b7166c1f083da956317c400f4aa3826e0c8c1ac4a9f855a071a394c2dd06a91c3639480488e171c34385430f8396073c24280db01c20f641ea8a1e861b0c3c027830c953b108454e4a65860a299254cc3ed07d21492530ca6114ff12cc2eb868e94c329ac3478691096a299251cc3ef0715288e1f78390941701ec03f88ab116211ac28b485b933e15144d04833904e175c2ec8832909f22f436288c69083209c2ea85d31067208c02a882f860a1a4a413c68f0d220c0c411c4b11445207e239851690370c0412e47a7821e0fcc53f479b8c7e1e6610c86348eb71fac3cc43bf864e2a3a1ddc20500a9007e192869c803b1a4c348825d0226286200dc8530f36206c00e8275077e196c413801b0d02007c411865104f221142c0881e803f1a042a1865510b6195c42486591076007c00c875b106e193c42285790afe213c41985e9073a0eec299401b8caa216c32b88490cb220ec00f801b088611dc23a88371066210432987a7073a1334411882f086a29843d48a6308610efe00e88530cb6209c1df88230c9a09dc42b86f1105d0efe1df865b104e09d441b864b0c9e215c42286f1105e09fc40f8a5502d61a2429343bf8d6a20dc325864f10ae211437686df0dde1bc42bf8569109e216c420882f1066212455a8459077d0076429801d1046194c41b4721899a15be192869e803b1e6c40d8a9f0e421d6c00e847708ea15bc4198841105e1e9e32d86570caa209c424885b064a0e7436487a3899a2a3c3d0ca4b086906ae3fb87aa803b0abc00e80190d02196c32b8543104e212441b864f108a16042bf881f1066060c1ce8537147206aa3adc2af08861a0441b844715611c8639088410dde215c32588368e432a7c3ad86b50f36206c39088370c96193c42b88450dda1b7c378857f0ad2213c42d8ab7105d1c8635a82af0cb6195c32a88271092216c41b84cd0c96193c42b88450dda1bc4427882f0bd20c9434d83bf100a202c41987210e321d643b68ab904ce207c0bb8a0a8eb720dc2228aa28adf1e6c40d82af0f4211dc23a8837106621042b7875a8f431a0432b865508ee11d4424885b106e20cc420839d0eb613343d084348e2f201c3d3456f8f461c5c2b78a989573007400c855115652ade4198849077e2ad61928a98956708d40d74ab18c9e20cc2bf8844955f05ac2be8526955b17541838690954f0c241838aa695571534554c39d0a652a9e2e980548e7f0bac12d471580b21c5439f46198d460d6430c84f6950f106427b4a818f96201c3c94a7181e6124a530c495094629bc42b4795950e10c21dfc01f003210642a785e914c20efa3adc01f003610c424a84a310ae1a4c1808a808adf1e543ad801f003a00642a1856f03560efc40f841914e12a962fa869a95472104377864b10ad2a862e78054953f196441d475d8fee1d7254ec5cf0c7d2a6e2e98a7e9533196c41343bb87761f4a54bc5e90a652986530869c952b17a42a2853495270e7421a4a91867a0b4a547c4cd0d3d2a3634d8a8b94ae1ef2544c22100d92a1e3d284f9150b1c643e0456f803e00642a1856f077e10644274a8386021a5a540c653104529fe2ea80548e931f1c3a44a7d90161c643b6826694f71da4403878094f31c643fa4a778fea1fdc3c2456f8ade161c4248183103d29d6192826694e70bc41694a718b0e213a52cca590d3d29be180869294db0c0414c836e8ebf0bdc169471b8e361d7a535c5d900a929a63608a67898e1a7a527c301054a096a3cdc79b149d2996181805494a31b1434f4a4f9076293c5284a6390061e8a530ca570f25297e1528a5d82d606fa52dc6bf0bd219bc34e8a598fe2295e403880494ab05ac12d47578fde1d5a528c65910a51e6e0558a5087770eec38ec71d0f35294e2e1869094a3209c32d8853149f191441b43ff874610d41ff8532949b1a94525c7ab0fee202a3c8c7ef0f2129262f8869c948f1bcc3474a4586020dd2521c8070f9529061f78054947f14a429383f10ba2015251ec5a90b3528ee0d48a398f96201c3ac42d583a60b5251bc0b3016228ba51ac2670a6a28ce3b78a318fd61f42517c18703121c3e3878000945b04c42464a2b81e61232514c0ab04d1289e0c182668f431e843d34a258d4e1a423d0c7210f41288e257805490030bec50c472b809204fc39588010ea11cde39b871180921c443954a218bca14d2385c70b0001287e00080490e161ffc3944a1d900e1da250dc7cb0a6528662e585c900a9285e2728488942b0bac1694a13864e1a721d4c3a906f91c3e02c870f10021cda508c73700b1283e40387f0941b19144c54a0b82d601040e14a098c8a257a503c645140128162a689fb8c8a263a4fcc9fb13f127fe146892a93f727ec4ff816b1256280e14988ec9403263c2a6899293ff27ec143828302d623c24fec9fd133a118c4ba49fd889e114c4bb49fb84ea096c4fcc9f712560a3448549f784fa0a0c48745478a8e273c4ec854513cd151e2a389c90a9a27322a3c5470ab2275a4fac9f513ee261c227898a93ef116c224899c93eb26544d38445138527ce32186451319) (q (ReplayFast.packedGroup 6 0x2dc2077c1570a86229c41c854f0aa615244c98995131a092c31b82b315420bbc1b640e7974e1f5c0ab854310ea229c41c82a1049608fc122899316ea0b4c1688657132a15644c680ef03ce06440b085410a520eb41c4806d01ce01525bac1570a86229c500899505662e7c340847116e90a8615087d78b6226545bc8b84836716c44ca8157172228020d8c8030fad03be2d281e3048a08fc07782d3036215042e281b300aa2eae081836e85430a841b64ba988ce23520d8c2d103c603bc2a081b10a4d03be1d683ab01dd2e9e17582f11716244a5d2c5c50b392e8e09582d28f4f1a443d386928b7f16fc2e08054972f076c16847358e6a01625cac1fd03cd2e4637a8b718c82265a0abc157132a2dc45bcc2a516e52dc60ab8b0281df01b407782d28e6301243dd87308fd3134421a40ef81de005224dc49b1311055e45388390566055c5bc86eb932e1a16324864d16e1055e32c898702ae25cc35a86eb0df61bc437e89991326265c4c5844d083213345c88ac3101a20143f588070fd21ef430e868509e52e4637589990df6264c5c4c5e90cae263a5c0c0ab04f609ac542843a96f30bc4348869306da0dbc10183f3021e01522d8c6f1132e2e5c1598b6f1711055e0ab82a185660a945b9899482af2e140ab858316de244c5d18b03114e1a042388b9116e9055e5818ba3131a2e141508b7910ea229c41c86570caa162c340898f133211c44c581570452092c4c985b10d8a17a45ca4b7597020dba0abc36d06e60bac17782ed16ea052416c806702e6055c0df4ba3970a2e7c58145b18b4e16c44cb8ba185e21a425cfc58b173b11dc34045a98b5226425ccc08b020a027a0b9c15502e52e165c2898d17322c0a5cdc40d072a0f425cccb6f12261bc45c54b978c9a244a5cacac3160b2c1430f4b93808211dc0694b9185e22e2a5c7c0ab11a92e365258ad8971719344cb4b89970a26325c3c1f905a12e163218649132a1bc44cb4b83830e14d25c0cb7505a52dfe2f8869a96fb078c1684b7b870a14925bccb771605055e0ab81a296ef19644c34b758242040c0a44b738c8e244a150c2a10cb62c0e5b989948f571fdc3d584368f972c0c3e54b738c86191c5b8c98d12262dbe0b5873e96db0e242924b6b80b21cd43914aa18ba22a822adc55b15a52da619382c496cf284c34e8b65863e24aa58fc051009e176a1a3c0ab163e2d821a2c34700ce0d125b1cb0714252d86055845508712d7e3e8869c96bb202c34e4b5b896612d402a4b5980a2014c1854b57883217942a785ab0c392d5612f825b022202725a9c0270a512d4613f8b4f8632099a5a6c64f12252a2601a8a88969704a42494b498af214b25a3c653168b19444c64b19911a01b256ac6550cbe269a3ffc10709211cd63ff8734954f211c553891a913f229c56e889f168a2d0c0258b3f114e12ac45884450cae22e4219807f00f2218c02f84951692228c1ce8655118e2d1c2668b18913f195424a8b430cae2cfc02584ab1162229c5a28ad500ba017c309889f0d0e167244fc65711722d1445e88c70bd2012c59f84ab11622d0c266805f00ba184c4278495114e2b5432786530d3622d444c88090b86291440186910b3e22843ba82db05ee072444f831f05852b5645e8445117222ec2f28655118e213c266869b100a201c3de8b4709ea228c23b889502762b544504b45967e2d144534b498afe0f4c1e8838507651e963fb87a4968f22f4463884f099a2bda5a2ca0b15b91f463e8880c95ab1bc45228ad496872bcc4554b418c96229a59fcadf114d1e5e3fb87968ee71e343b94b3d82d614aa57ac16b03792b8651887ac8f0f2ccc3c34a978cb222aa284c545152e2bac34f44bd889a2bd2026c5e315c1012e025804d097a14245964b3b960e2b4259cc80d166f188c599c7eb0fd1142628484eb00fe01ec025804d1666145c25c4b358a9e2aa2599c04b009a1bbc25c4b31873a10641dc4b2f8cae184a58ccb0b08692b260aa85a29417173403f807d0dda15e431f450989d62c6427685091592282c596cae711812cae0b5856d0a512ca618f869c95932b9c460804d00962c6425e8475112a229c2848443115a194c44c8a4511422b24593c655118d2b262688b2115912c962f4839d16471e8434d4b2181560a0456c8325163f2a141344a4580fa01ec1548a44963b09a451b82668e731ce402c4b1b8ace149258cc04b009a12e2507c805141e19ba58bc39d162b10d43d687d18fd61f442994b138aca19ba588ca8b09e91fd609d86db09ea1fd433747c58f8e1f12587c13b15b22c2c27a4b0d8caa2302585c7170f792c262f4869a960f1874582c8051607201c3f14b018c26167257fc5e50a652bf636b841908c613ca3e7c2db0b4e1a4238cc7cf0e32202c34d4afb827613d257cc1830a692bde22c8af5883213ca275c4eb15e72b9c32c88c095e31b1c1928a7d0add2bbe4058aed8fee1db2575c80b15d31fdc3e74ae78c8a229a572c5c30b392b8e19386a495c3179c2ce88ba89d7229c02f805b09d62b5e453865515ad2a163d787c70ee11fd654287f489d713a427584ab15bf192c4624add8c9e22d256dc653114d2b66055843695af19144604ad58ca62262569c2350c3d2b462f3869a8e431b243904acf85b61a52566c4ab0d25299e18f8a6695971b84348478b8dc21a3a38fc71f0f15) (ReplayFast.packedGroup 6 0x2e860fd85a28f6b15a42bc8b750832275a3bbc7770f6a2e7e18782c297332e644c5844712ed2e66222844d12e52e4e525869a97231c7c4084b858af2149a5bcc23505120d4a5bac5690afe25ea5b7c2b50d012d96193826896af2b6449e4b5386560ca439b4a1f81c2287a581c07700e613da561c9bb133e130c4d748ad915a0034004800b05152ac611a882c860b1a3c349830514312aae1be83f107de1a3a553c7130ea529ce48b84c312290a365398293051a23aa539c8f1051e243a13ec27d050e0a3c485427d91d609f44764a6194c229cc4d684d1133929ce26384cd133529864e389ab098626e2202c401080a0f4252dc41708221cda0a4c1250291291610f822302b116fe2df859c912701ac2d2884303c92246202837c816f04bc05b442b880210aa446c405076521ee443887a91130c7c193892a910f1a7c43a8b64910b21d449e8ad11275220609580f490fb017c02d84e890f725142b7892890f300945a94875864e1a7a438c4090c2621be03384e890db0094011825e90d7019403084e890d3189c315859c90cf2a141354865825e02e2022c0790089218e43188ed05022322431c29104fe2332430c8d9015624ca42cc24f040607dc2cf483582aa20d2426c31904fe0d4a421c59d03fa169241fc13b05220d6a41ac1f902dd20b618c827f0306099c53d8352904309fc0c181ad0032114456c481d8dee29822a6c54d14b5205e35d8ac2802b214400a4813907a219a401c83910c91fde41888628fdf20a443047e190b2204a3e3c84310051eee42a87f68f6f21743f747b3909a1f823d7c8350f8d1e3641287ba8eff20743db477990961eca3bac8470f5d1d8e410878c8eab20b43bf428b907e1de20b9c32f14e501c640c87748063205c3b14021804200c200bc0170ea901b60128172808f084c14540458042011a021c021008500f60108044803301c400c402980e200f200cc029003100f6014803c801b0034036400b801601b2004c00900d90056444801490cf21e400a486590ea0052431c86f0029218643580149027224400a480390fa00523fbc88d00291fbe44980148fc3221c00a47c790e200523ddc86900291ede43280148f67221400a47af910200523c6c86700291dfe43680148ef321ec00a477590c600523b1c8610029018e031801480c3018400a4037806e005201ac035002900c601880148eab204c00a406580ca0052019c033002901263bf804880b31eec02c472f8fc21cba389c7e10e2500063f780008e4f1fbc39347338fee1cca0a8c80302a1021e40180868e9f200c3d9474b90061dd2108c78d0421047e3c6811e8e871e343bc47418f1a1d2a39ec7c70f6d1cee3e387ae84231d8c10841518eaa054208fc74f023d021e3a080868e671d0c04340598e7a0162397c73b00b1012639980488e5b1cb402447138e5e0122000c713000128e61f98054946f00ac51b4a2f805a28ba506ca0d13851e9e03d87a690831bd44204a238da22d5a403c5cd154d20163618ab08fd7179455547d9856e2e7a20dc2b7172504f6039813c827f01cc09f423780ea08da0c5c02d03150e9601783a4874f00bc1d3403f80ee106a00cc019007d00f600c803c82e707e40b947d78de22e823b6c2a90e7d0a2e03e828a8dd70a945b746858de22912302c027147116c60138a22885701fc21543b3806e0eca1d8c03707610e3e013838e808f00c4023442d80fe10b2212c07f084910a603f8428884f01fc213409d8046027204fc023013d093e03e824e849b01f4126425380fa094a12ac07d04a9051e03d8146829b01ec0a640438062010a022c0310089052603d8148816f00cc05b41a1806a06820cdc035033502e601980b88717009c1c5425180fa09420bac02502e9052e03d814a833f00d40cf41a3806a068a0cec03503390e460138390871b009c1c64393804e0e4a0b8c02502e105be012816e8abb008c5cc440382be059c0f3428b83ee09420abc47711a9039e09d828b06a90076453883901ce0cbc19883351332055c35a801d049615744cb82f10d261a442018a9b056612d44ca86c11315157612586b510ea229c41c86b70d7626544c582b30cae161c2ae8680803b055c35a80e7066a2664453883913261afc35c86c5132a265c4c582b30039055e0ab899516f22c0c0abc8a710720acc0ab824b0df6100c375455d88ea11c402281c5038e054c0d141578566229c41c815713161bf43428997003b0bc45d0801d0d26244c5ad85d9168d15661788acc82af0acc37589930b62039c197892f066a266418b8657131e17a432c8987099a1a8c40288070f7a202c3fb876d0566229c41c82f1003a1a4c4898495097a25cc5cf81568a7f26343218994803b0bc45b7801d0d221a4c39f8b1f07e6059c02a440385e21e9c1ba43ad8c6e100c31f42a18c0a16720abc8d501df09ec51440e782ae03bc4b982a1131e039c12589930abe195c4ca40e781de25cc150898f01ce055c2a186570a7e26542ae898d14be2dca150c1570a86229c41c854f0aa615244c98995131a092c15986fb06da0bbc176805515422a6431f41b38fd61f62077c0ef0cae26545bc80ef0cae2c0a0c8c04101a903be5d381b302ae03bc4ca8a0104962de41b640ef85660db41258b7481cf055c2a187d701ce25cc077898f0cae26542af855d1326263412586370b9a))) (q (q (ReplayFast.packedGroup 6 0xc2ef4bbf80062efa1ddc00307752f460018bd0978b000c5e248278006209a01ac00300690c16001830480c7000c031486b800621aa2dfc0030b7d0186001806080cb000c0324037800600da550c00315412d6e0018b5a96ab000c5aa4a9b80062a6a419c00310652076001881c94cb000c532484180062102411c003104528fe0018a3e80ab000c02a4a1980062862400c003100131762f28b1698b7134434d4c578402094261ac10701e92e7e3a5874f173d28e60f6820a80e301c43788c548f4f07e40f2407180061e9c1808063186a01c4152824f04061a42038c30114de000c038825d022628e404e4b4996921eea61ac3010d26000c1808c3500e2315c5df87a70d2220f41f985db040e096a61ac003060201c462b82a90f7630d43484c578602316c62b837498b70c04087869298b3193c3ba47a78f4e315e1548c5598a61eea623c10901ed1e9e37a83010f4e092c12486910b9a05c412d47a780061bd418087a706e92bd61528af4986b20f45a44c2f84ba09841568170984b13342228b209837044c12e4b498c861dd2436c3650ebd0c0e001830290bb133427948558dc61a3a428c41f07e90c0e37b8302909702ac05f48478b0e1a02418c4d115a1047e06f831d023d20a60bb81c2904b134421b4819826e1cda403c4d10d3d1e3626184368eab1224013c4090b39000e61a88550cb6000a012c29b04bd008e2e6852a800f202c0558aed04d9001617b826080073094412878d106220a40118007000a000c012802706321d5413082f7185e1f82013c819100e001c0018005186a21543c68831004e0054363885c804f30d442a8c47004e306a41cc44b15b12066612882504ea21b2403cc25104a1e344188023000e0014001802510962bb43c28c3510aa097c13082ad05b61d8c1a98235100e2142013c027004a15e42944807800e000c0028825004600941308819004e20e4325864f0fc2211c4038b489097001c0028003109630d43dd4c538c8a200a425c82904ce30944128023000e0014001802504be0ab43b181830cae212a393c2350832188a014c72700513146112834a8e5309dc18c8728989f179c34e485d8caa21725c0c183073a2e02626c6fb0b0a1a02625c5430a510cb619680a7814e09a2624c4c70d3e121418b80d705a53106389877a986f30dc3dd4c3f8ca6200a3c6c003000a001c61f87e1188230943c64c47800e0014001880286bb097c1ae826084d71dcc1354c2d985a1e32622c0b3086d310e27384889883008c012830104c130fe01180250c82215432688250552097a61ec6490fc103fe1ac80ff06a530ee2d38ace82930ac40a444d58dca1a421ccc4d5073130e626184bc986f191c3c64c358c8a20e2619c1e10b3d30c611a884c985f192c41c4c2d8c9a1f82615c39d15fd30a62258b20984f2a4c5858af6984b194c41c4c2396960d0a610c64b0fc1307e329878c983b04940a54c1b8c9e211a60cc6c9099a21ea51cc25d04b61a44349809b040e28e225ec6dd0979177e2e385c500a90d46028804f0bbd03060c180ab073a155c01d8b610f5a1ec438d87410ee606b4060835104d9305e2c283d2982b0e841d1870e98270c1c184805494831a443478307061229021ddc6910d1e149c08a83ba982303b42484c0f88460f42606c37b0765302e21185189813194c4cc4c0785a60b640fd8314980b0b4c0fd82d898070b8c55841d1841e053c0e84b9585a60b5c10e8b94980305ac2934bff846a15843114bfd9162002c00487c697f71f2c30f473f854e1cfa591c58300820f3a2f7c51f0a420fd2019c00b001a00ca1ccc5ef07322c8a535c4b50d2521e65748aa8905f1bf423884eb0afe21e440e84b5105d0c0e18284b5060501de03b80750c4520f62eb8a6a89d720f403d807f09d61462181c305177e0c0c5ad483d80f601fc28b479f907a22ac419899a807f00fc024879e97f32e4434f428f851e0a244b64bdb85222f6a5fbc29102760d625fac3270a9916d62da861e97e70e741dc47278e4e1cb2397cbf3077104fe397813e954b149c295857f07151f462fa839b0fa22a9252dc07714b52fce38b879297e3195c32d893897df1674343848897db0c7c5bcc2dd16f12fae18f869e8ea71d4c2444be98b7614925f2c52b154f20d42d1413d893a2f9208cc4f509e6046409e8417154d039e18f82dd01cd2f9e20c84bd020213da20ac4150b5a18725f2c0db09091d4e09584908e5f1cbc3a943e389ee0f8c27a4be38e961e0a5f0c5c30d292f7e5dc8a108657170c295432986560ca45084bdd824a13a25edc31f17b30b8c09d835491332264004800d00161e3224dc4a309352f5e00587628ea3002c3dd4083810610da207c751142204f420784f68f4313543d08aa497ab24842f4891c97a7247c2f3892097a31a4c34885d910452f3e2668436979b27042f389be978b2f1450c8826979725c418c8942979317a44b34bc7939a179c4e54bc5896220ba5e1c13706a900d6006800900692f062e3852a8f73159c29345b38b66105c30e44a780921ee42534bbf94321a425dec18315e12eee2b585288e871d0c4084bb9894a128438844138942104a5dbc41908ca13ca5dac4190bce18725d9c8b711061cda0bcc1790e6905f60c0817d0e1d104e20984f297632a642124baf846a0d4a5d6c18315812e9e4ef841912f9) (ReplayFast.packedGroup 6 0xa0c58e4a89807612bc2588c13177d286e01d8c690d1d282e63289ec918f00ec3788bc4918b00ec2e68b6d0775205e1598657123a196448a88171222162c34086f1124a23063258912902f1954493884712420e742f4854f0a660acc32a8927108e24842f48a31101a205c3408581117b2d3448d48bb8fa61cec22684cd1525205e37e86f11232205c49245378306155c29b484785661bec423443b873a11541f38ae10875224e09388929173042c0a348b581da0b5a11ec23d0c7522c6650803b0372010a0c8c2b7032122ae0e4859a914f17c42a548a3807616142118471189a143c15a82b30086228660b83d106f616c244fc445098613ca44dc2771575225e13b828911d9225602784be9127023407a45498a9215144bf4033807600240194769931e127e329891c8937126c4c5849f13591cbe0ee82d08703124c244810907de12fa0a6c1330835052e0a5814d0216010406840bf888a15141ce838108321cbc549409584ee11140558095027628a43b480be90fb00ec005800d00121f8242fc3cf07a20fa41c8484f8082071240ac223006b00ec01a40c188aa03023fac34f183113ae14084ea8c33119c30c460d8d8a32ca305c03b020a015225dc60b00d6183225bc4b700a212ea08ccb030231030613f80c082fb00bc60a402d805a05f23f5c4530fd5154e2a98c988f4f1b245ed47938daa2f62342c8491765186614a87f48a731b645ff40e78d92039a209c4590825103e204889287cf153c615407f8caa302203ec1550f4d01e601d800b001200343bc405f8076002c004800d0fed017601d8a88806b002c01a405b932e27c45e789a88077017c02e805b00762b6c44c404b85e21a4a01dcb2d009601f444b803b0cb609fc44d403b965a00ec025c8a10d0a2cfa01dcae71182196457388c107ce196c44d8ab9116a00ec45188a7113e14e44058a790c3206ac02588b100fe01e44558c8f16820f4446284771416225445e840f164d186601d88a3157222d402588b10a8615fc46086db0cdd14e654f8b2c881f02ac09d84cd0c322f3a1f3c04b1162324446088a7088a2a5a0d3c00f02ca2d5201dcb3f157222d401d8a0b165901361ce83b907c21e4a01dc04b1162229c22c8815118e069c29c88a1117a1b7420c805d00b6017c026884f115a103c45d83e7117200ec44f865910fa122201dc8bd009622c420c803b06fe23043f58b42881f017402f8815034e103a427c4c7092e2a342794815834e2d04462881516591fae2af87ea902b227c55a47eb8fd60e7450d41a7965a195465888bb0b4e012c45881a7117914e602588b1165a2b5c29c85a7195a32c445e88bb034f106432c88ab034e195c2a788b88a732cb444f8b4104622312207cb0107cf195c59642318de21a3a116ca8b10b901be597859c80772cb454b806f1172195c01d41a7917a012c45888c7109e069a01dc04b11622ae445a803b0a4a32b445e8419196222ec2d3806f1172230436b855f0cba231c0d3c5e7160e32ca08dc83505a101be01d8ab9116a012c45885250b4e32b465888bd117610642a785e518562ba43f3861d0dae2c34427403b957222d42a18af311562b9c46085790b0215a445e889711722c9c1ce804b11621064226885f00de205436284cd0bd20f843de87e30f262f9c27b86230c3a0ef41dc822d046a08c41f3803b034e1c4429c840f1462046c40686a2996713345684cb1957222d42e18b3e995f11345494cad957222d42e68b3e976b158c5da4a9f809622c432a865b0cb2231c44d8721115501f655c88b50b0201f403c816b153d32ae37d8b6e995305540b84c4185ee1a52173cc4105cd329e149866e994b1b945374c8f872a012c458805d00b6017c4558c8f0869328e57586a29943305c60683d08e4b1c9400c4c9f82ea05625e7c445179d152e13f854b030614d4639c7d50ee629d23d5c7ab10152b7e36484c70add186619286c90f6206ac38f87c1101618620dec1a30379012e02588a690f321e44054add89a22a4a39bc22f0e6d2ace01d82911565012e0258ade956f0274130404b80961bbc59644eb864a28a2025cb2d0caa012a03dc6531131012e27588a708d611d444a8471193e01fc03d804b0a2a130456e88c7114622ac50585c3117a22ec2f38c73156d327e347804b8956012a64ec6e30d25326e07982d6992332445a14c9988a62c5a647c4c10986323a64bc13b16213256079849098e7153c6394c938ca2226206ac0d501a6022405c4c918892229a647c489115932361e88c0d07a5322e2e283870b3a101c1be4c8985ee0b42643c6bf0d353216494895b175a254a5f1c1130c0a004404e484d863221345f182c29907078c2d14c7b84be096c0888c7a9903096c63fc2f305ea015263ec25f04b6149c294811107e231ee104805498f30b4c16c811503f6015263bc2ad055e010a63ac653121531ce22a8b1698e30fcc08a805498df31ac25a8b5b153631b617c869098d71a4c34782fb153531a650c83090d25319e44d800b001200343f74c658d9e25bc36189f08d9f1adc36789708eff2254005800d00121dfa631c41709422172252c139094a13d2630c911124224542a7839d162a179448f4c5f91d624744858921121e243448c82350dba20b2520c3c70c091cde11987368007000c5204c138006304a019c003006520f6001883c8bbf)) (q (ReplayFast.packedGroup 6 0x16040228579001e150c6808cf119ee0c4c12d809f0e02034422185be8e03334c2df43139a0233c4189844319ee16fe2df864b13221c644c745bf99f226aa0c7c1a1158e01a40358a17069a0d2429083170b7e1c04204859d031e0e246748d1d94ca1a52689cc7f1a230a6412d418f80260e2c0c78d128e03066403580690026003c333848f01ea0144027810702060e2c1e383c50b061444127869513ea1c0468d83751a2209d468e89ed0a9a27a268ec9f519c6153467241998a4201ac00982a10ad606641c58d1382b2014c0f445bf80d206840358a1706922b1c2908013001e0c5c2a1857b0ace21041c5805100a603d424784c109be136420489f50b7e346c0f486cf0d3e056440581770356344438c897d1526268a366c6cd138d0d7e322899086270c4c1af80d3034d2b1e0d0806b00d2004c007839100a203d4563834d0cb606840358069001e004c1c8805101ea2b1c1a48ce918571a541b0868e958f139424749d198562742505c9cb133e272456389788d9f1b3c68989ec8d9f1adc36089c48b131b3c50542c9939617c44e441a18342004c16485850af20e3a164c1a1062e150c2c4857b0a4215f42b38c83142e122426084df09b227d468e8c4110821a5434782c90d6a05640bb8d1b14b23444146871913c10a36146866e9a3b346c6888ce713da260c4d4855313c5346e4f78d198c8a2662382c9ef0c8227c22c4c1a100260e441c7805307d215c42c487049a2f278438c89d89a2b27b432389248e0b124424482cb09be1364272840900d61a54382832f0cd1344e35d89c28e0b0934382863a9a2327ec4ec4d0f8c8e249a686c06b00d2096c130809d0e7e0a741a5415f855a057a680c9831a0227a2685c2ad04b527464e88651124934264f889a9099a271266dccdb133d341e4de84cd134133b64f589a5099a27020d0cced00d633cc29085690b020682682c39d1345340e4ee8967137a268447f89d511be18345c88c769a0327c44d489e3138a276c45d83e699ff269467ec9eb13ae277c67a8cfb8be22c5267cc9c7130a26644ee84a3184d33de4f589d70e32277a67ac9d7073a25fa0d0c491059e196c0d0815899e71244165869515b533c667889eb0d762702678c6b90da2271a677c9eb0d7a25aa676ca170912136466e8ce899d71934329899699d33324673c64119cb192c4ca4ce3932619144f34ce1934e13344e14cdf89b232fc66ec6950d1e0bc43844cdb899a26ea66ac25b04c20aac04e4cbf99aa32fa66cc53d02b1332e6658adb99aa2b6c4e84cd78da61b444b14cd58c92192c4c64cd399a6335446a845113153356222844b11b5334e4ce898708ba235a668c9cd199f193c4c94ccd8c96261a665c48f05961a52664c9ed198f19144cb4cc58c8a244a661c92d127a24ec49c8a2312693306320892292372d1c48d4cbf997e27b248dc91b124532fe32189d09237190c48d4cbd8c821d4265dca2f04cd32e63248774916b0fcc2ce4127965e22d2046c127011a02e2189c05100a60c4a65bc45b0892271c26b89aa94d705ac1528262903b1bdc535881c830306042f985349963002c65847ff8ffe20f2367c6cf12da1af44f7438387060df240fc05518fe323a227c423103d04e6261844f086900a609c813b0051287e06d8a1e975f1b641498bae91a7118422f88d28d971b2c4f54cb5842e18ea659c64f133132c6004800d0f6d32b64b886d913d5080e31e863504060932455c8ab05a1328e00680090016204a53bc4670ac229dc63b4251838a070c0ff8250994307fc1274c9982da304c2954a7794ee19ba648c1fd05a13206159836d06de091408780548aa717c42a9468d8d1a3202647c09b04b9320612e809b153518c6318862b041531fe17f82fd00a931f6263845116412e5e17c8b9698f70a6c60945db8602096c3488a6f040e0fcc2ed4c778dba31da38cc5f10e322b0263cc5e30b4931de11a8bf682bf057c12d4c718d261a3c2e9c5d317b1077e0ef800a831f06640c7859498df0b5c09480f685df0bbc176805498d70bec634c2f900a93196349868f05f620f2623c6e117cd2ffe3798bfe82f709fc0bd8a7496d320243a58b6898571924326891a9833270c24b89b4807700ec6384c17807631da60ac03b18f1304e01d8c7a981300ec6404bff807631ba5f3c03b18d52f6e01d8c7c860700ec18140038076000a5ecc03b182520f601d883c8bbf00ec2ef4bbf80762efa1ddc03b07752f4601d8bd0978b00ec5e248278076209a182c03b060916fe01d85be801700ec005400980760022006c03b00192a8601d8aa096b700ec5ad4a9b80762a6a419c03b1065207601d881c94cb00ec532484180762102411c03b104528fe01d8a3e808700ec021403d807600f202ac03b00a9286601d8a18900300ec4004bd785ae0b440948c468e73130c54940d98e5a036439c4bb38076304c348820704c11d4601d800d0ea12c6601d84e509ce2c625d1c03b02d6300429483f118f52d7e4f5832512d52d0e49a818313792d061928268967f17a42a78b5e8a27144c28b83eb084d2cbe01d8c7e965b00ec50c859e964f00ec0068bd6961b00ec60985cd16d92bce322893e95cf04c45d14ae1864a0c9c4b7876d12b12b6e327899695af1a8c55ccaeb0a692ad62f48ca315292a7e3638a97864a1a8a0f2c5a30b3a087c0f24a8d8632) (ReplayFast.packedGroup 6 0xa325c0ccef170135664c88d591331358e130825b053a02722c4cd130b12331a6acca49131d355e089811504c130f60348c3c9a9709bc12f434393c6260c4d489db07ce27a2146ca590a4201741f783170a8618145208aa5078215ac2c1857b068633a425584b118560a344198a6506ca34b612d8d0d917233160d089949173191c66247038c8a2522146c9f50e12349c0018d1b1a46202c4088a790e3e0a344ab890513ce25b45bc892286c70d8c1b28516861b1c0c28b812311720d24110821d042e082c186809702b2018a224c4610892235a1a1c3ef154a343441184ab0cc2317c1a14d218c8a1fe44c88993131e23d44978a3113fd317e372883286872d2c1a1821d042e082c16d8bd91a42317a693ca770c8a270c4f386dd12d929de4c9898b0dba257a14ac29514ed34361f78aa519d1339614e825e997310240064cb5844a32d235dc6bb138a1b244b746bb8d7a1aec4b14c3d80d60d32615c4411126124a5fdc00d001221f40058cb882530044094849294b301742d8801102522b6c255849302621ac469886590aa713a4035865b069904a6084812901e909f6597826080bb01742a9827c90eb30f43ba455389220b3c2d1435d86ba0e2a02ec55304fa288c244805d004e002202ec05d04fa288c24880f5009e07922a9ccf904f90d8652b887486bb014c0f2427d86ba349c02e83610a420d746968a230a8609f42bc85690b02154c32d834b0e0b1db446046d393fe1ade5758a488aa7325419e8335142e017c633800d10fa01e459387b3002a27fc11a86d30bca16ac5fd427d80ba0d84290835d1a5a288c18b85431856154c1978d4b0912130435b8c9518aa00341c3849109b20b3c16580ed13ea343402a820b048a33943828a5904f9352e24484df001a002462a45539856288c2a9834a9a5b087410b8c950922018c16580ed070e35622a9c6cf0a4230ac24484c11a7a154c1c48d2c8aa7199c64a87bb0cca154a69ec3871a5b09bc60445538f6e204c3d987af0aa61de2615ca23067e30ac2728b19197b00340048c5298570cfc5118a2b142e32f21aecd57185634f46ab83610a4201742a18d2d1ac615e42b485810afe122446084c114460d3418b82a904b631fc1c3806306ba025c66184d71a95330e6788d3f0d3e202c4068ae916663594661864b1322263c5d688f49acb278c4a089db175a241a69fcd3f13e1358e5118d5706c2148424889fd06ba1b3a642c951190a23ba696ca231a591ade36684d91962003400486b710f9307e60f88029ac3114c22489729aab35544cc46cb8d9627c44f686bf13d12f4e5e989269abf27044de89bf126a27fc47d4d5d98fe09826abc3171a7a12242608d570d1e1a5424886b505b6035c3388d1b0d3e20243a58d5b0c8a0b144a44d5b858a255a6acc20b00a9355e5118d3d068a34b61b085210cb609bc24889fd04be1b3a677ccef1a5a1b4c4b84d55930a111c4d54d51933225cc4c98987131e0e7459f4c5d93ca26144f589ab18ba27725b8c64516e1331e6a78d51198d354e04c808e9aa319046a7c9ef13c226044d389d914920e745758ac49a9b27942d589ea9a971e9c3258d469a9325144a58929128e254447780c1119d351e4c88987125e25cc4c788d50876264a6a2c64b1005350e4b0895d12ce0f9c4b54d4185ba0b12460c8c1132e194c49248c18c9a230269fc64b13310afe06682be997b32f443e418f831e2faa69ec6b10911335e66b896b0daa270269dc979126e272c4e4899f0876237269cc2ab04b910961e283e9084933ce22c899c8d6f1adc3dd49ff830628821b0ccf306c127de4fb893f04ee25b24fbc9f713fd34de4af8283125d34d636089c08d5f27ac4e386d713dd0d8656d86af104e0d8434a46af89122b6c35783450cb634c2699cc350d2934c629f8d2f8c9e19144e746af8d5e1a3a365c6cb13de1ae44f349fd811627f2695c9e912de1b744e24ce599ca27b2678ccf113e227a436289c4862301440298310970327c44f486c712dd1e9e4c189e313b626a44f488e708762502380c9d7120625fc49e88e317022692365c6b70d9510ee055843a831f2e443d3405d831e1c0402e85211a56002c0788a2c9a570884665c1dd02b1327e19f834100150176380818f00260e441c78053199604c4005805d03ba34ac2c58adb1882327a696c6b919dd34ae56d8d299882246a693c69505961242692c8fd1392272c49b8a4915d62eb2563c991125e257c4c68993131e23d42f3854a8e03063c56385210e0109f613e866e9a471a7c34e8ced0bd2341a690c6471a3f194c4ca4d158ca6252267cc225043a167a380c7011a2a04c467c4d15891603a467cc00b00ba08740ac4ac780262b1c1c84cc18dde2b6a37fc6ff0c7532de65b8998968723b463b88cc958f0144380c701144704c4094848a8e03003c38049fd820a03d2138c91d122a24644938921122222ec13846cf8d9e34523f5c9fd1302269c22689c28d9f193466046cd8d9e27bc36689f08e0303d424845bf93e2278c38c89da862710643f542a387ce1f2c5114271923a245448f83e7122108c647f895112ce2de448e41e981a2034c085809e8343194c4914199968623ea0c7cac70a42068403580690026003c50b834d069206640c78aa50546014402980f5091e130426f84d9081216740f4815902ee09c411880510afe)))) (q (q (ReplayFast.packedGroup 6 0x2e9c0ef8d3119d21a3c34a8d850d6a150c0128511138627bc4f089d90be226044ab837f0a86265422c804d0afa2104482896d1b262ca44058ae9175a199c49f404d93b217c44c0895705b6150c4f38419009a269c248848901ae13043338ad116d224fa288c9ef0d6a1bdc1508d92804b2e9c0ef8d3119d21a3c34a80251b0a1ad42a185110afa210468c8645129225cc47a898b12be0c7c1498463141e3562012cba71a6233a434786951b0a1ad437986f70b2a14841c58b590542009432289491aee3542150c4d70911077e6988ce90d2a077c2b3856d054224144f387fd060233123fec69505b61a3c35a896d046a255c33285a3127e072442642a183be34c42b68567174e33a434786951b0a150c15085118e120c0445c42a18d2a0b6c34786b50dee0a821aec31f175d0a86150838b06ba19946bd859d00a20fa400784dd0bc614442218d190ffa191469b866e8ffb1fc43fe8a570e3e2d9c4778955128a24a41928bae83bf34c45d38ce90d2a36146b2857d03bd36465f58bc90d35359634786951b0a21a42ca46339aca2bac3194129937a253409489629b1b364c4f748858d3e03142f88d908e0b22146c689528da7255c38286d297972f2c4ad4d9392ae353c18f896c9b23254418f89669b1f33844f74d8d95a225526c5c23b04152fd61438bf49a0b13344a54bc9979225aa14dc29b04b5077e1c5835d0b3a168c6b88051001e077c0348612887f10fc2444025825600925d3cce90d1e1aa424443b993aa25f45d38d05077136264de8aa912ed2cc64888919166224726c3c9a115b2237a470c9a315b223826c2c38917b234326c1c647123107d631181f50c39115e22489a7132a112c47244498892261c22b88d497e724b449a893108322fca5d5c10717550aee518853681970aec0654d81925a2a4c49c4bf3925a2fcc49c4d7f931e261c4c58caf12e535f604c8d5c915f2c0c4574d7b86ba35c40054d799a2a24326bbc92f0632257a6bac4a31379077e07a81df0812123a6b8c59d043e168a288c48f0a22048407a4d6f82ce096a6b5c945064a24a23a1c743058504ae244812b092127f64fe82609acf26a44ed8a931305352e193892e825704ac4fe4d3d9386239422e89948e0b0c9c49f46b192b20c9c4a0463392b2276c4f189410be2284a314c94f063e2592167c959063e25ba094c5f1165103164a9831f12d1017602e83ef0252031435882cf0a42196c32a86290c660d2c3eb870498ab296434e8aeb18a9296652c85e90bce275262ac69d101a2ccc31189d712fe2aa44d24a5993ae17c44ef46338c662cbc17c88c08c53208c6a58054859f04a4062805d059e2b6c1b3c2f90ce21a42167c82315b50316094805d07de125418b80c506f61ac46988521070a33a441184ab05f22f4431986b5001a18a42168c5514b21c241b3820b059e124c2608d7098ab3154356840a8c5303140948cb90d6234c4290805d19d2208c17c8633001a2f4435a838506f60c5c2a1856710822b2c314834b09be34f445c8d4e8c67087410b820a8c53124c16782cb041618cc3144d4b822609f44604cb98b4633e42ce82cf092604c465c4c55867e139400646298c62082c65a862918a7102c0064b4b86961ac60988b4a818b017409485430b621814290856b0b0615ec06286b1095633a2358c5b114b21ac467c8cef0b460b3c24946b18aa60c5c35888b90da727bc4f0890513b2279c369893e94b30fbc6ab8c09097e000c1b287088d630cbc3848ce9081f208c17c8bd0818b01742d886050b060f142908a41018a04a2146c1db0b4503161f7828d09b612ac062433783ae3152062c8c1066a0cf45978c0904c20af435580c50a2d0a3614685b0861b075c3dd428d851a230441182f90d562f42146c3ef1aae12fc3558002825301741f78a590a420a3467c8129154a0c32094c0130252103c098800c861b017452086b1051a296467c852107de18141e083c50ad615ec6778337095a12ac02a8c531182344c1868d4a99df16742048612866f14841f7860514820f042b5857b066e314e1a6812d088219a219bc3371a19154e35a86cd10661bfa19bcd131aae1c2419b43458016314c3a84337951212fa146ca590a4201741f7828d0262359c35883370cb2154c26c84ad0956003402a821d042e082c460865b18fe0d122a9c1310aa5331e37888328dff1bfc61e89c10d8e258a61ec6c50d9225aa37fc9c713d61b744b8458993320d263298926866f1ac452c8d67070a004c146813100ba14841f78d6b066e162441184ab09d201ac1a481ed106629941b3820a8b130c5c2a185890d96331a2c4c3170a861bfc2c486ce8dff04c41a28c3d069a13a4112821709f61bfa19bc6b114b2359c1c2828d02620174260852107de125418b84df09ae0034212821d042e35bc4118cef04160cdc3458bd9196a35c43578d7313ce1b144e14d738d861afc4b54d71917226544f7898113ce270c34f8a8b15ed35be367805d14b20fbc14684d7097e14846ab4d6b8d62296402e828d0a420fbc3318d6b1a1935b64198d269ad704c43328345187a0d3463f84e9043a085c1058d69895a0152358c6b10519359e146813100ba296429083ef0c0a2a942bd86b119d2208c2558d671a1933be1a2834d106629941b38cee9acf2f6400187091a260d9c1a68cef843a082a146c05d0252) (q (ReplayFast.packedGroup 6 0x22457b4b3985d60aa459c4b87817205d402e87010daa2e1c2c08ada970f1d4c26c800d0caa12440768adb16fb004c2b483870cb612ec0cf805503a6089c5a4c20105a12ce6168821306d92c1629083870cef0bbc33b80548dab1c0436a8701156f15e456d49fd9756220236ac6ed0d1d1aee35d89f1138e1b544b843378d3617c419b40e998fe27f4130825b01d20a9c04e49fd986a27f2380c0b900221c0467484910ea634ca540c97308c6262a522ca570e2e22144c289ab13ba35545494a0b925e2a0446a4885910a1a6a4dfc9e70d8e25b248dcd7319591d563aa89ef12da1b244e147558eaa1b0c36089628eab271c36d89708e5f0e742238b148e0302e424880ed19d234a41c38c690d291b3e34f833715a22d7a33bc1d31b1516fe49f832512d9117e22f8976871b1004204863a866f25a42b7893a82eb1d4c3aa8d71001902e624481750caa02e20cbc9210ca6264a05cc01902ea02e435a868f032e12440768c9509820cdc32b838d19e2135c4e885430b0215fc32d80450cee19e404f808d01a21c043d386b90aef355462e438d82ea0cdc05c86b50d1e0e3205cc48902ea1e5c05c457396721a6a29ec99f12f2274c50588bb1375093e4ea89e512fa268c4df8a5902b322ec55440b982ea195400c81750172065c24883370a7a0b344e884c10a8614842b4815902ee093c32685be849f249c48e8719123d02e60cb817500320cdc02e8695091232543a980b909ca30b4397800a817312440768753192a13041c6853d05a2075c0ee800b09be136432b89d10ce20dfc2a185810afe196c12780451a7e027c22080b90cee19e452c80d106da1a6c6bd8d02871b15e44e84197871a065a29ecc9518590e361c68018832f1a540ba865500ba00645be8197192a21d20cbc19702ea15a418841978d2a05d42bc8d7482eb00640ba8c83032d0e3624882cd0b4506360c68226832b296434d417582ea0cdc48d417582ea006419b85430a420e340ca853d170e1a3c34a86b509121244166815902ee13042c488b91a2d14f600c8c430912139426d86a9084a29120cac019071a14840ba83370a7a1b3c66e848909b2135c26e81950cd115c649d832512d114f619b84890d521a3c367438d8032065e19b8c95186d05d600c83370a7a065c2b88573071a124464a805302ea30dc2bb8695059a33622bbc53d197d0e3e56885e71609065e29e8019066e0e441c780530aee32543a9848902ea19745a48cdf156e065c005453d8032148419b8c95092214f43678695059a056460f4d039a0627726bdc3b91015340e4eb8d3b1a0535d619b89d096bf2d7c49e4d3b92ce0c9449c4d25999a26a2665cd8112612e1e19b86ce96ab078c16c4ae1965e2e1c13e45b1926e25941928d24878f34ec4e64337803201741e383ef0b62181459785210afe0b44169826101e60cdc30543c795c20f1c21f8b550cee11e25aacae1078e0e3c2908019192a332c33f847516a9031e13080c704b52b8600c8c4115c22b6a522c00b156e291410a863a832b002c0ca8ab6914f263c47a895f1322229c4974d6581e213742454ae1803232542908ccb0af215a42c0857f154a1db4022805115c2196c24487530cb219e460e80d516a934de325898e95c31db464a8c410caa0a846798b810cb634fc6958d21064a2b84325895e9a5734fc52c8d510d3a192c4058ae906853486497864b1281332e00c8c4119d12ade665800a8e7f0bac39f8ab699e7320c0328ab98b3a35c430940199572097c2d887970031335e3148d24996f32cc4e9486f80d621ba5f9c5e90a952ae656d825f84be00642bf86050f2f19c434743b98f2e2ba46af83b9158a2b0455c8cf513492ae6574879717e62ae40c1839d11ed2fd64ad89dd13d624244b88ab112851c064bf89a51242238c22a8700975323ac57c890a973323ac48781df12152c061548c7f04b50c466b887551601097e00c8521154a15fc30285210622230429082a90256097a188c311118204ac1304ab992fa27fc4794a63929e193c4a44a4199ae34aa220cb9912ea33cc4c340899aea276a012c26104b60abc04e40198a8634c42908025148233a42558605078215ac2c1857b0032154c04489950342279c4f789d90bd224144ab84ab07de000c3848d13127e060c55c8a128113343425584b110460fbc00183070e12344c5318d5d04b609d4153809d0112110426f84e3001235c45fa84c1196e1c144058ae90c8a2ea46af4bf59a4219ba531cd1313ea1c0c3228999131e264c47a8bf5125d0066698802519d218142bd85830ad60ed4255852106fe150c62f865f13ea349c531888b117e255c4ec89e7120a270c4b689a700321c8e330893e803308d40c1827f0632077c3b7877115da1c6c518873b0f0a06b45518bf700320ffc29a87230bda1cd2531cc5f104612545048703174e22e4183866104c202445314ba7994e0132531c7f30fe2298c50e8431131e2d4647a81df125d292e38f8b788ffb270c4c089ef0fd6269c6c78a8f14962a4a288c1df05761dba0efc18316a1013632288f4804b34c45d38ce90d1e1a540128567009a1c241808d0c809b34c40128ba703be33a434786950d6a1bdc2b6856705b601344ab89e113de279c482896d0bce2ca4408871f1862199449f404d8e063464322899112be264c47a831f0bce2ebc5c88b28804b) (ReplayFast.packedGroup 6 0x67605c8ce9095605d412f8385019611e41f785210026208c00884b10186124c07a806900ce0914090889300ba15f4022819d0cd209cc1bd809f057d0dee5ec8d62819702e41f7852102ea097c009838519d2208c00884b10186124c07a806900ce0914090889301ae12ac1bd8c2b0cce11fc063809f019509164208a650b2a2ae41228a3881971d54065857d0e121a4416d88b913b227bc4f3895712da24fc2f48b6916510f064448bca868b254c4ad8951128a201449440cb808a032a063cbd9018d07ae47b89a115f224c20bac3450caa0d140f58ce9078a0f0405c882305f2030c02e8a2505a2102c0e9817483d733a405c8823068a12ac28c80c307de01741c5842d06f6124c07882f9144a07ac1684575931610644b943458a42030c05c83ef068a2a940088493021201542a988c105f219c45e84553965e00921a2c5190a42030c05c83ef00ba33a441184b109560be45e887090cee0d141e083c5051a12ec2058175870a29c40ba4345871610b4146837b0976124c20580f1001905d61a280f102ea018228cc5790a42030c05c83ef0af60e2c1bd8493021203c402a8ce905f22f44317862703d618c2272c8f5030624ba0f5c1d318a5030e05c83ef018607ac2b485750725109e329890e83d707ac32a80c28473194c48c41eb81720fbc06181d703d60174212842707260e442c58238884f030c0f580b907de075c212805d0a42160411c8aa4884b33c411e86fe8473004c35a84ab095a136427f8a411702015455c84bb0471075e2bc81d683d7030c32c81ea8827277448489e512e2250c4ad89ff1466077a1dcc90313ae24f40c18cf683d7030c32a81ea86d7193c4e6421b8a8616042bf844106d6086c6bf8653071b318448e421b8882086c3d681ab0eb628c43e08b311756362432984bd12e50dae4d28987133a25d447b896115ee106411a8b370f85086e4eb8cf5162907ae061821b03d60d0c338800286872d1c45e423d8de2209a0f5c0b9043612ac411823d002621bc0f580c309820fbc2a185210ad216042bf8cef0aee29641a181ed0d36202c0d58cc704a6082c5ec82710ca635fa1a1c0b90436208c243805d180908f605c848700ba08f210dcadb03d6030c05c84c107de15a42bf821b10e216741dc838a847b301400c421b818615fc2c0856903d602e426083ef00ba150c25684d909ba13f427f838b00aa2ae400680130aee12ec0ca880b15d20d0c10d82390cb634ac3258d77190908e611d865b06e2067c0fd8226843716045be41eb8172030c2bc83ef03af16141c94149928e23cc4bd892d03be2572061c0b919d212ac0a484e101861ad41c640c383d60524270805d017233a441181d7160a08f425584b109820fbc24a8d3100220e1433185210b2a030c45c89c3132a279c4c089ef15ee2a2c0ca40c381861c2400140c384722994105821b14d60a9457a809d01860daa16ac6451325052611e80b919d212ac258882303ae0fbc02e82d50d6a104c00181490cba0e36413875482931ad42c7838d1386279c36e896d048a05221c6c6b5084a1abc27284e7001a08e41c6814994ca0dc40a4836c884b1afc69a44138d6a02e42558d6c871b360c36d86d712d50b56698823d017233a425581eb03ae130424a837f070a0b5432e831393ea0c4c4e18995134e27644f38c2713010c4e3228993132225cc4c589870626263a16ac0b919d212ac11e82d50e120da60018d0c85ab07ac05c8ce9095621bc02e83ef03ae004c12481ed0a42208c532883304160da46964249890e305211ec0b919d212ac11e824910821d52124cd3103d608f402e80b9090e33a441181d704922c1416a820d03de12ac26084950a860e142b38841071a214c44588bf138626544f789d9130225b444284590fa2203c3e28413094a206427a438d8ace33a4420857d03ae0e140f5805d0172121c4118249160a0b5425584c10a860e34442880b0c8a29e447a89731316257c2318ca6871b08f468c42d585f20b52124c23d017233a4255882303d6075c24383ef00ba109c35a875514ca09241b8838d17b908f605c8ce90956208c0eb84e509ce1b84212800d0c0208f2213cd3113ea13042a183850afa159c4208c05148a1fc46c68ba7141107ae0eb8013017213041f7849500ba16742d180271ae2178c5208b05001a139c09281eb03ca013c0fd81f7097e109c69889f50a860e1452985530e120dac13a8d1b0d36202c4078a790f8a19bc50684f313ce10644c0442790d21a420f5c1db104633a20ebc0b9090e0fbc02e8c15003105d60eb82d881731c043cb84890e0219544e886d5098202e40ba870100ba2dd4035806703d613a456d85430a420e142b48581070e230458086671a7e33c4382880b15d232144448cc283d72b6c5ba801300220e141c3806b084e16042b4851909761244440804f03d60954113865b033d146624886fd110227f4081867f0a312dd62608a41160a0ee61dc8ada960b137c271800c8773160467883b88c2310243084a4189b2137400649d18daa02e4380805d09221d4c0768b8716ea1ad46788a4109ca00345828b3913a12dd6380865516e92eae6a1896896eb2e1c05c87530daa05d43808b7500d619642744b758ea6130400684df15b616041dcc65b0cae34fc0ca880b101e1f1456d854315d2357c1bf838508820ee44eb8b75131e))) (q (q (ReplayFast.packedGroup 6 0x119c230898a8bdf076c64d45cb8b96011c2d145bf854a0c046b78822825334140944519862e3222289ca891435122e085810d04b911fe254841f0a1d11e632489a888d32b240b8445f8d2618ac34a442d843a0b4a207c77304d90dc60e982d086bb00345fe420b85de0cc41b841d9992a200a0aec15d03b2082a093c12700a90cee2fa83a30a650ce619d8339040101d6597835c80e701cc03a8358876f002459343a987f614ca1b4cbd90d290d7616982d101da076c02a42e59046122216ec71105ce2f0c508412183f232a205cc0b91a61040e0908103028d062e46988d508d225ca0b1c053193105860b081e481bb0a9452a40b98172346a06cc0d905b902e667480b90d6a20cc3aa83a9123626fa05ccce900260f140b180b90b8614ac06e89d913ce17a40c585c3120a0d741728aa686bb255c4f385c312da10b4594831f01b22044525892281bb004c67480b90b8614ac0b180dd031705840b481e481bb004c67480b90b8614ac1e2816301ba062c172c30105bb05b44118be08317170c55340dd8b8610b445c80d9840a170c1b440b985ca33a406e80b906ba331205cc2e513c2058c4ab83c513ce276406e826514b2150c4b6831f1652202c404880d10222ba43a58b330e3e02e456080d91246062c2c186671a9d062e4b689e719d2004c2a18905046a187c31185a7081a10b45ec84af07e9036645f888b10a6150c6a082dd16f20b0c482820f029e072c2c1818b13021d5c20a839b01b10b9606e8ce9002622e41ae82e502d60a6c184883d0a550d7614c830104b6147c1a2c16d10461a52172c0dd117233a42a182e51016204453c871f068a175c28f8667182609d414e84570cdd0d161e2816319d210b416d864511ea264c4a4835d12bd0b9645c816319d2221426082e5107a147c258830904c2041424542e5878a165445c8ce9002610b45ec84af0d1e214438440dd878a29640b18ce90026150c1a289d913ce255c36989e1127e0c9c0d28583142626046a7880b101220345768ae90e962ccc05c8535170610541cb839b01ba2cf42d3883d16c612c420c82378542270a06ec18912ae22fc445885312460edc4b688330dee270c20c862303ea08dc3b287670e6a1c2c38880dd05ca356a1dbcd41113604740428a2e868b0f140b18ce90026150c45c840f0b0605ac59e85a70bae0d141528c12868b29641a2880b15d219144c78993129225cc497895f1aee14cc5b18283076e1532216c69517a212ac384440f878a29640b185430c8a252449788f5131e103c212caeb15f1103e52c8a1315e624ba1a2cb670689058e6748163107a12c4608440b836620321e2cd0d19d21734009852b02da208c34786950c5e17bc5ec43a98b9a12ac523439187220df21c9c667134d0e4628f85c51825098e04d826286fb14ac1bdc16d06d305940f24367934e111c4ca40138a3a004a176c69f0d362d7c2f48d3a857f296434e428f85da324212fc5bf13dd058e00c8ce902c614ac139825f051e09141468823192a33ca147c57d0c4e20d42cf425f881e1a3a11ec2f91045058e1478ce9003214ac12f82bf19d200642958273051e165441a836719ba208c102816317a2326c384823d0f750d9e255869505f60be4428805484bf05a4411868f19ba1a5417d8055091214142f7423d906a05bc1028c9b047a097c199833100190a3e1478ce913de006429582731a1d0a3e67480190a5609cc5ff88410eaa15ec2be8543057e27644f08905130225b449185f1051e0d9c49f866719c2269c43c869a86cf060c6398bac86270b6411380f100150afe67480190a5622e4139cc4102da208a12fc16f040a046a013c0271571094e5388cf2848b0df42ce8407157108f61d4806484370a9c40f420180121d420fdc5fb186507b62548d6883af17e42ce419d82da14aa0bac053112903d6540845b08bd03a66ab8d6281970b4c16b821d03cd030e10283148173276456289e08033004c32b80130cba006204ac00d00bb03c424940199a6202e467484ab0026017400c80c3092600441f785210ace343400180e90e11017669880b919d2208c17c84ab0962004c1f785210ace15ac5e8838b0e12004439f8d0c8027025432a805d012a08f406180b907de004c1c983910b16075c24984ab096200442a18425019603d40348ab90cb605d432788a7133105d666b89d2819702e404a805d06ce208a04ac0131a61017656d8013812a195405c805d095605d412f83850186025425884930cb20fbc0eb823d0b02004407a806704a6004c03488230a4212541bf8425157207b41058bd904e2162452c821b0ca6262c266898680bb025432a80b907de030c290817504be0e1404a81d70cb21604009801100ba150c249810901ea015425f806900ce048455c81ed01961bf4289867f06de08041b940cb9702094c10582db0cb62fd43198d2b0c9622244a44095819602e46748823012a16742d181fb14490256065866102ea097c1c2805d0172030c67484b10956124c449801101ea048432f8c5f033a165423c806700d2208c009852103da183c359868b19aa082c04f81bb019a22e44ca8ad512ae25b449f88e51246270c18c8094833b1b841b440cb82ea097c00880b919d212c4061849301ea019c03484ab10460e14009852107de12541bf82450eaa032c0ce8ab90e120c4c00188b91b1d) (ReplayFast.packedGroup 6 0x108c34085170a1e08840a081ed147e2a840ff863e831f2b6c0b0818f12b2276c4cb89c5135225bc22288c10caa1aec4f88d09059e2fac369880b13062bb40d5843507420e8c32d89411852077c31688e7120e1c1c3ec462d9186223c42b8c2903be2c74473890704ea05ac3ec8041038e18b455749538ede1c6c0d4418f831e34da45dc6bb0882262c4c3895f133225cc458c31f0da50dee2dd837b0a4d01f66b8807c831f058456d86551182192c35d89491316261c4af8999063e2a3c4058aed031e0abc32d88a197462d420c7c6bb131625242e0818f053e2e8a073c98b130e257c4cc891311aa0c7c0738b91151d220652d84f88f27113c46d45c19aee24bc4af88d50502262c4c3895f125e23543c98a7b089d088e37c84710d02088c110450d8dfa11d45b7444f85022af2111c6f90846113c28780c91141088637c84230a2e143c08781ed028e01a403388b10c7e18f42e0861482a7092c0e281c702a6068c11182210c7a14341b948798116041404e418f932e266447a898711aa063c4af47b58c9e24da3b4c2ff18351c066848d668b1b194c4c743e1937a1b744b34163921e1b7448c416182c219540b1437d895e208c5ec82070d21058e0b081630b1a0df437784ab159a1a3c083883c86fb058c0b0858d0cb204a666385790dfe16042bf85430252065c3b485890bd20df44a588ef128e25344a2839d083208d41f087e30c450df6220824f06fa105648a8653130d0df6592839d099a2cfc18f8962849f1c044b941298afe331c2bc86ff0b02004c2a1865b06fa21e420981291a7623fc4de89670f6a08d462a412994b21bfc127841510161b3c5b3812886fb170c1be419d833a1f465e883c517b1041e083848e8e03194c488465192e6261c4c588bb0c5d16362c683428b7f26644c586c912bd16463288b4c8b1b058c0b085430e02163444085910b161f44496853d90e222f42df853c8b231644496c98f11a7193c4e447018dde12ac566868f0e022f6229ec53d0dfe234a2dfc6f10b7e29ba45ec8bd0a26231c35a86ef0882234c4bc89d319b62c944cf48d3996617a4449894b128e05644a648938bd2224c5b348bd90e2334205fc4cd017d224e4058ae90c9e18ba1fac3f506d122060b0816310e227340b0816310e2333a2c8c16102c621c42c888930b1a334445388bd0dfe196444048bd8dde11c4566847f17b1229e43886f10552176a44ac9650c9e257a449c16102c621c43e88513118e1ad43778cd10cb62206440895b129e23bc4948bf31289220644985431102225447a864f11f92256444864f13322fcc49748939376271c47d893517e6258a444c9d319b624dc0c1888584fe2bc2440c97112c224ac4788bc9111213340c18ad690e31bb4556882318e1174e2e986928eb734dc4ed41d5806600240f4416382c623020dec9e90bd227c2036c9cd0bd2274a023c06d03aa011c0de472387e6178220acae9082a07aa38ec5df06f919e652c85e513c9163632d816082c7058432a816285472644151897289171c744a442a393160a8c4c3416382c219640b1439198fe122c1b741638722058456d857f0026163433c81631a0119e60b08adb0afe163432d8d3f0e461ae443841638cf2058c3ad4879888226946768cfc87230e4456d48718c961abc6a8439182c2004c33c83908fd72ba455489868fa319640b047a380a61d6a391c64b13251b464c586d113251c764c988f5125e300c4af46d58faa0a14135c0ab04d5063e266818e881f2d840558285081e1ec222ac44708aa2352096c14508ea034c06a812d06dd1b4e1ce87a28d5f352c4a442c98592274a2c9c9910be2266220acaed15d210522c7c9591306241c4b786d51281163655b8160882b2aa40a443bd92be25cc49786d511e905860b086b519d20ef420a86691ada163a20ac4150af634c220ac0b902c21ad467483bd0b26004c5e885cd0d5e1e2a1dec3bd0b0634c21decce902c21ad41de86691ada16321e2c5d7095e1a3a1dec57d1a6105860b08ce88053116420c89d90bca22fc4458853134e2aa41ce87d315d22c5438e87c50fce133c26583bd0c4610540fa8029045e2f7c27c41618fa202e41e281610cd2270c4f38d3110e2160c4c08419034a317c4b689d913c217944ab88bf10a6150c39186d3134e1fac554839d0f9a1f4c574874b0e3a1f143f383bd0c3a10540fa80290b4e13e424a848d0d2a035c16d8d5a90e31f4448283c51a6202e462f896d02c2255c4f089e70a8619843a8c9d9127e19dc51989fe82c334c40098ce90b8614ac06c8aa70b8614ac3a881608e4725b418c8722833b208c343819c8fa31f4424448018d2a20f428f8800904f275c40fc96b127a077c481481993aa25a449d81df1201200608282608fa333a46988013104617640ce88b88f772f842468205020e01523cbcc75125d1d9e3728bc480fb01f42d1476583da12323adc1ed09111d5e0fc85a28ea305a45e0473f874228da380c3f3091119de33b89d88dab0e7428846d38cbe02e235fca7100c10f161e28d308d5f208c102852a8cff1394133892e8bab1b8462388230baa31b233bc1df127d19a625584888c672724549899e8c6325444a58a93128d18be4c78987155225ca315ca1d04d9189e04d8d388c1f304c130809b057917d61a08c9f001a00244014467943212c4400869288c3)) (q (ReplayFast.packedGroup 6 0x6460c8865b032d2c062388c0a95e711c42118847008632323cdc6f90b0a108c3cd4aa784822a9a073c58d15e6039a57ac64b12b12bce6758ae1998e2d1a564c2b508ee3132563c8e915b2250a326c009001a2b1a073cd150c9a29fc32980e6825f11dc020858b080a13a4097812508351ca6004800d00161eba073c4c104ae257c4c98a770caa266418f8d9101ce202c408871f0cb61ca2563c00b10052b062f289908c9b194c3264abd941a2d1a326c64d132e2d14506c6ed0af2283255bc3ed08512a9e2c3863694ff011c68f4a478d32348a14ac6d7052923162bd88c4948b15ec58648938d8a224a4ffc6c717d927de2a889fe8cf3185c33c49478de62ab45ad8c70903b1bdc40e8a7f14c924b610e85a485bb09a405980b1197501ce03982dc904332bc41046d398220152367c6990d9d113622686d2917b116461347a187461e82458c6c51769228e37d88a2913f014c5d94893888a318a198c331167120a60298ae08feb01446be47bb892e227a39cc2c10fe91a162238a928cf314bc33c45f3889a1ce21e0c2c1078117b626d866883af095c4fb418f8532206a01dc2090075041e388870d1422041c38541898b86149a0aec4cf026e13d2083c5ed030a14d2063c5f3031214d205fc5bb03ad011e0c780c7017e196402340bf8dde12ac566868f020e2862023c18f018e05843ab892d148e063c063865502ba011c0b087570686196c46386ff0d0a02fc2a4854f117915264bc8549112502fe4a4894d1296251c05f894e8d0b110434289d68eaf170c03e8526808f031c0c780470a261eec157848910461a2c343875704b51eee0b0818f018e011c2e5815d0caa231c523866b19a6334432d879312a225344a58945119e24a42f484cd171a2a7a3c9ccd30dfe0f0439f8d231a0e24e440581ab1b0d1cfe2f48cd316ce202c5768197151217a45b3880f0f8a202c0d58aed0e7e2344522892a8e7f2bb43c981ab15d22bb42f484cd179e2c0c21a801b07461cfc22787b4808f057432a818f018e291c0b083430b86149c3dd8047154d1eee46386ff1af21eec073865317a91eee463865b01ce2d9c40588290829057632a80c7031e05844cc815d14d6172e2e180d90a4d057632a8588808f011c2e185250a4e0e240b488230f75011e15b865b00821f64463848910461a2c34385cb02ba011c2d14685938225544d2896b116225fa1cfc72d0d0a0e7c00048a18b4e2db41b4489b95da0abc450895e8827277420985511211225e32989148e532bb44af8913125e225c3f5889b0e5225cc050814c9517194c4654a8182d6342a522c44f01562f3c4b148298356194c328c9191196242c0558bce86ab334c4d288e319da2d5a049c13b089e0a043b88aed0e921cec3e2878510962b641aa8359085e024c26782df045e2202063c0c70911065e4c3895f11aa113c49740c7831e031c37786f10d6a291c32a816110461a2c3438197148a196c32c8a6f14c60abc65b8cd114b22d9c4058ae90ca2234c1578cb719a229645b3880b15d2194412d8167111119464c7898d0ca22b1c54a8167008220a2522c197018e063c343882302c22914537c16d0a4d2916063818f148e195432c8a4494ab193c46e4a45892a1bbc37886b50cd632dc32d8a4514b2334c52a8a6f15022a26327899e95032d9c40787c510162ba40d58aed1502258c3c9c79312692a062668bcf10ba2c0c27a84350036104439f813b15b224aa39fc8df119a23742a2873f0a6929be669898b130e257c46a8991099a325c3064a55938225ac4718ced192e2ca20cbc65b031e208c06386870de21ad4523865502c20d0c52a8589032e2964118cd7907822d9c405881115da1c7c11888970ca62e6244bc95f1226225c33f4a5582d2149a063c18f0cd2196c244818f02c212bc25880c7107a0eea063c18f095e058452a8343055e0df4063868094d7193c4e94651931e26642c9898d0a92194252ac18f095e291c32a834306fa2f6468588a70cb2292c68188898c9e259447e88891399292e5638998948f063c3768161141a21c41a14a45929225344a5894512b6233c61289289473194c0b1c163124128361e285cd0775240e5c78986831f19640c747a38f46155c2a789028f4725fc2a888f28ecb27440b581c7038608fc0d144bf9282077c483418f95b605840c788c1055212fc28687650f4631fa3b2c25b04ba05b443c8764881f263c4c3899911aa24bc357897311ea13941ce840e897f058456d88c1031e0aa432a84bf19e228e44ed89f11a1206f434d880b15d228244f48ba3141a241a51cc16115b6063c46084bf0c962896154865519e2263c4c589871332264c26685e90d36202c5748a251467196c6904a25974623d4506c55115f127460b28bda8fd717a42a787ea897f058456d818f11820aa42448769154212fc4dfc3ef0a49064623b8190831f2b6c0b0818f137e25644ed89a912de230432a89f113a206f45c08b2910162bb44fe8a098cb625024fec44f03be239c48382af174527464b789a913b61be40a0865b111e260c4a088e712ea030448342cf88ea0b3a4dfc65b15b6063c4608655137e05845c0864b131e25d424549bf8caa058437c81410cb6223c4ba8d49077b196c4ba864b131e0ef44c3497582d60ab45ed488f88ea0abc340462d8b762a9c29342cf856e1a020a0c6f908e2) (ReplayFast.packedGroup 6 0x19ac014840912be26645748aed131e244c45288370cb624bc19d853307420efa204c3ff1181100630f878706b50ffe36f83f597a20f161e28c6a87c3264c50688c0877f0c9413b82dc877b2a7c1cfc65b125d08f6347823d0d210dee1a080f116aa019c27380950d7d0dce30481e10b49090e19f85f4844b11c42bf86808263011c26e84d90cb60aa437e84db0af21a041bd85030a0204c41218373044a18f2098c615069a04c21c8c36b15b50d16223897e846311d406a42158686016c0caccc71181016e02d890d1292298c0e38af4825f09fc53a405b80b604bc0e381950eb5071e37787d0832b196c0e380470982065426d8b811b22202c576821504620c2a17fc581180108c65c08d91101606ac57686850c9634844b789830afe27f210ac997032e122c15785811745071e02384d90af2196c0df83bd12ea16320dfc6f908e2108c3408c171919065602384db1a7d04be02d804709b6130456d887109561bbc3498a1b05b632dc52c865b07821a94404874b02570b1406b849080b70d0c46084ab0dde1a3c3ff8acc8053016c09789ef134e27644ca895713ea07fc4918029037e1e846c780b9138634c467488410602172c4f389e1032a2c94405898115da06ac5748bcf038e0a640c7825b02da208c09541c793b210d41d088bf10a624fc1938ad913ee28dc13388e5120a09d40208764837f27bc4e186cd0d8a21044f3412f8052016c09741a38b062e8a097cd3101b3317c674402980b607fc4ab8029124625b44f780b913b226543aa831f0ffa192c4f68d310fa21c242e68527148a0d12067c31f132a276445f8853127e19dc61482dd120a239413a80411a62024e0b589d10345004e2e180d90b96004c295402980b625b44fa81ff1246265406789ed024a04bc33089c313ce1b744d3895713b2222c45f893f0126150c0b0801309822c6410683ff120a160c4c0842b033a00a44f085c307e9024e4ab893f06321b744d3888b10a6172c4f081c7120a06fc04988e4838f27642a88750837f1b744ec81a502d60aac4e881a3008226042a780288347071c0e18215034504be02d8d30824b1b8455688230ba61e2a067cce700b707fc067805b131e24741b5823080b706fc1b582ff0cb60dac32a812519e2011c26083911352265c4e28857118627c44f481bd12821ac4222869b089a1e84405898303562ba402d8ad9086a02cc05888e7074228bc09785350aa2241a1c8cccd0caa04941b58adb0c960dac678898b1332264c4978a25077e15fc40587eb12e50bfe57a8948824b196c1b580470caa04942748401081221bc1a68adb026315e437d82a90c6a173c1c88aa0824b1bec1b582a9008e04c4092836f05fe31fc56d8579154214941f7875286d7331c46388a68617192c4d441bf9182331c1a140cf808e13040ff80cf110626f44c78849116e26844a88967123a111418589d707c20dac4ee864b063e2fac4ed880b101e204457681ab0f8a1c7c5e784351126129432d8939016602c432789c9037e23fc13f817b1862099c16f817f073d0dae4c7891d0c96276c36f87d111a50c2e48e898f10e208c632589da819f07fc067890d0cb6252c4a4894d088a251444e882b008e1304494823112aa1b7432a895b0bd20c94351880b03562ba45e78ad90c6210d446783a3074204bc51b88ef0aa214d2118c94910e22bd2067c65b019d04a640581ab179d033e0ff830b0b1e195437f804709821e6c0678915135625844d2893105da202c57681df11ee06fc42d8793025e14f2067c30b0caa163c02384c106d6033c4e38963126a270447d81991109033e1b581ff008e0c2c2c7865504621e6c1e086ff098211142a481290b961cfc20982ed089a1e84405880f10222bb40d58ae90f8a1c7c0a48819179e10d445780a100360e84443881f055e11dc4e880cf012e026c444886a819f097406783091839222641e8b7a910f23c44fb892a903f218c16e8b428e7f27ac40f8aef05d915261b5830b0b1e1954444436b83fe011c185858f0caa08c43cd836b037f0ab4023886f025205ac4e881a3037e315c12d436b83fe011c185858f0caa08c43cd86ff06d61cfc29e854f0a92261239fc12f0e7e29aa118c3c10dfe13044938919121e2f54490890b089a11145908911119604bc118479b8b1e195402384c10e0e23043cd889b055e11dc340857f15b5208646e89370ee32b64542844e87ff154411a81df04fe1dbc3b88aed0e3628c439d878507fe20845518b6a8b1f011c32a858f0cb61aec260879b113604bc32589f112de2504483888715de077a44dc3c10d76192c4d489c513e211344c1479b99a6192c4d489f112de250459088e68b1f21c450683428b1b163c4d4430b808e13040ff895f122619542df899917d6202c18588710b1a2634094865b15da226c0cb458d8cb6257c4cc831f132613042df8ab50a362fac40587eb12e61e4c09784e48617011c32d899712be266426085bf17d6202c57685c1125e077c47a812f117507fe0738d1e836f0acc0c8c58b0d0105be4e985c313c9044623886f90b0a1a04211879b0c7e149c00581ff036e05ba073c58d1a2a29fc07384db098233ac57086ef09561a3c349820904ae0c2c0868111157a194c0c842b98d02196c15c419192be261c4cc8993063e17a4352880b10222bb4574871f13fe23d40c88b3512e5))))) (q (q (q (ReplayFast.packedGroup 6 0x256425f896e885b10b416b446987d6119e31f863504320932214cc970d3d0fc611e8be7077b12c454d438787a20f3c1f484288703209c4aa437d92ca24dc0ef88fc86d7024c460431592be2354140892e812716041568092862300d412840078cb2001a185c7a313ae23fc2b1897a85eb0c9412242598b4e1a2445542458d6e2b12104caed16b9074e13b8268816f02dc69d80b716fe15c20afc209062902d6233823c804f0c4405a8490800f009c0af899f130e001c23c836b112d057e0138007198e3492047ca7d0d39009e0478007004e0e42047c343004f001c3358029198e057c3b682eb02ca05b40e985790cb61bec32a8331004e032c0fd80f30b9e2a642928635070e019430a402782ca02fc28185bb004e09143258803011e1932122c7e1011e21f20e9c655000e057c154866b00520bac12e876d02da1bac6638cf1048a074c4c7898b1326264447a89990aa2196c26684e50e31074e0038cc70cd600a40af86eb0eda05940b682a905d6097412280cb01e6192c67889db132e271442b89f11a12230c4f489e3120e1f8422287a103a615441bb8a09146e1c62122c25300aa182c26d41e390fa192c32641d38f562dfa0cac6530c99057e0ca8006816b03b42ef4007800e261c1858007130e19ac01483bd03a62a22013c387197201d2003c007077a009c4388ada804f009c003866b00520ef405a8adb05ee1b7c3488693163e208c1be81fd1936009205ac00715b6001c05a83bd0cd600a417b815f0cb61bfc01381e2816b001c05a8ada811302244ee40b58cd600a41de82f7004e02d40798c9b01962e540fc82f50d2102d61de86ff004e001c05a865b03c7292c0eec64f02e327244e689d311fa15442d840b794b21a8a05ac66b00520bdc6858167104607ec0658c4107e203c4244838110d5009e1de802710e2001c56d408f81e602d4047825915ce29c2047c0f3011e02dc53840b5812e02d40474027800e0ef4013817115b5076e156858b04a105c636f8512804f19ac01483bd000e009c56d81e3001e0bdc0af82d701da2864012828d08d1009e3358029077a196c0ee8171004e096c13082af10f20b5c16981db03c20d2c122806900c2288c309809905e722d402a402785e6009a0b8c66b005205c4335802902ce009e122887501e613a40138a7089d31c8c2484245848a178439183f109121d4c1c0c89109d109161228d7119de0e020eec2f70a26077417ac67504b507760ee817182e2081c14641dd82ce208c62085c90da5001e32a800683b3173c5b6419980a2013c2ee40078cd600a41de81d30332001c2bc865b085607640b28a3f00a2355c17a80ed024e0b4c0ee8a230695076621581d903f510ae027816d147d07ee597805501da032a0ecc5cf0a4a07642e781fa83b30e1c1f781d885470e7429b426d8be2155c58b41fb8a4a0e1c1f78c951841001e0cc858d0cd600a41de81d30cb607ec2518d030112001c4c5895f1326264447a8997099a16ac2a88235071d02264b889f113d627944a189091a9a19e42a889f70f962b4a003c1fb094602244b18935064a218c0034089899a1b3c40581ab03f613346698d2101122b6421588d083f71c1c15783ff1a02192c4c782a3132506662c6866b00520ef432d81990af2140c2dd81fb0a4e05941368075165e32e41a58ae70d7d09b61c4838707de32543fb87c70fde1edc3d78779064a11320ccc3bd0cd600a425181d30cb61634690825300ea0c5c20a851b04ea001c136895f1326266447a88d5099a2fe463b4007938e066446d8007148d09b6222808904da259c4ee88df099a2c3a136c26d0c9625ba136c42b13d623a448480ab030631dc53d826c8a372cbc604825d02da21e402a84db8226124220ac2af0829094e2e28d71157233bc6458252894716044ba442b888a1334587864b11cd10565978c0904ba05b404d805487ff15fc5ce4089888a1c1c04484a312de06f468484db101606ac41c870111ce15fc139c2af1739074e3e882f707fe0f8432d84090d0e12c44118273004a03cc64d875f03a62d2a204c2f7188220f42eb85d901da049c3af8b9503ba28b41a543e18b8609cc29580190a4d0ef620a83bd093e0d0c335802907c223042f18a0d07fe10244f58ae514b110261ff85e30a3617942f4867902de16721f0c3bd084e0ef411c866b00520d0c20483e110160d0c2c6842b124e15242c7c65b1215163635d8a0d0dfd15262668a9689b727c46848a9687c306ac1de834309b6185c1f0842b1232249c22284cd179e32bc21a80a112220e542bf858d0aa21524475458d8c2e2ba42c6865b175116360d58919099a32bc488857f088a10d41ca8bcf014215262a4865b0ca1152615b804108ee106c59183d102960e2403484288a7b0e8429945038af22fa226dc3bd068610ac4908a0d0c962492215c65307790f861a1866b081200a21dec3430cd600a44c7891307c210ac40583bd0bd226641ff8b8a877b257c1f0898b077a136a215c66b00520d0c4c783e1085617a426dc409133110ae576866b00520d0c4c783e10c2e244c4af898b081226643f589730afe10ac2a888f509b6110c66982b70cb60104497827714ea2d040bb80a104a2106c273c0670295136e26681ab15da1b744528837086a1e841d0865b077e24ba1dec4cd0779122e47a8289125e139453a442b8686) (q (ReplayFast.packedGroup 6 0x1541478aa4803f001c0138471003e1be42c284230d02196c0448075037e223c26c8220811302fc26e81230a2d01d603a8007004e11c400f85850df21a045ff84230112088c26c84dd191a02342c281b903c618f431f821f06a2057c16840898b0a1be40a084d909ba04442e88aa103da03b4580810d05a501d60038027003e161437c865b0846022403a822309ba02fe62880cd069501d62c2814109ba01d2044c007004e11c400f85850df21a045ff842301aa01d411184d9191a0224046c2b901922c042548248811316140dc81e30bf618f203ac0bf0b76044200fc007023604b432d8075011a02240608b81003e19240b840c18dde12ac17b86928113046c32d8075011a009c00380c302a606640448b2f0bba140c0fe8c9a8113001c013811b025a196c03a808d0186022400f8b810afe0c5c238841f07120f241ca80c082a715fc0b4408997020222060ca59057e202c574864b131e139429d408d800e0bb40a980c1031a2cbc2f0804f0bde02320c6c4a91aca3144496834a82a7094c06085c703da049c0f08d650695030667c828d07da0d2a03ac12d023601d406082f715b501d632d812d0236001c01384710afe030c5c080750976007c0b4818d083e0e241e9804302a602220c6cb2f192217720b4c5270a4a05940b6838903f5054e52c857f000e11c420a82af00a612a420f838913a2095429283c9033e12242d3888d0982290434d8227101220340e481b1166605a40a98d3682d3166c4ef41538b3625a448081318aa22b4a00fcb8113b627c44f4896f120e25044f1801f15d627da03ac25300e904b608d8007004e11c4251858b055a3304340411b8686001c06188c082072584495883911a1035626e84da818712ac1e2409f823614a2023c1830bd2023a013c0070cd6009c02380e700b608540988390808f001c01386f9008e040c3b682eb05520974096832f01aa027c01e887905ae04842c380c2813f143404f85870089035637c82a9025a0cbc199876d01aa05b443c81ed092104b61758a1506de051443c4103804e001c5ff88c081a3267c4bc89c9126e0a8c47e40c38df20acc0a98846808f009c0038bff008e2b6a060c2d305a203b4079812100490236103855280bb30542464047800e009c37c85790cb6017426c84dd011a011c06080c301a2314410b821d153a18dc2e8812681a303440768879154220a402a84210f322a72068c2d305b22cbc1098a9c818713742bc86f9057214040618c51019b085c31e4047811a001c02e84dd09b2130432d80270af21be4447862d008e030c62882170c7a18dc27d8c111541030e5ff80cd01da28fc061811a819b301c2568490808f328c394864d088e011a046c027000e2ffc32d86f90af20b3c1b5405d8cb6009c2bc80070df20174066806b083a0d2c081808d01a212b40f68aa1075a07dc5a44103883a15e437c82cf01a212b40f68aa1048e0eb2068c51502061232066c007004e017432d8bff01a2033424484a9095a07b453885028183017c651872900f2319c3bf80c1076d0336046857917fe1be40f182b9092603b45508a3f018620d416884890a0e32d2046c0450af22ffc37c8475111e124c076808d0aba28fc06680c3106a0b442448c510696085c285863c81a3001c2bc86f9059e00f40f18241153a034425680ed091d03461208579154201545538169102a0702023ccb1001a00240058ca30e5201e41db826d0f65009e003866b004e039c02d82150cb60e44003866b01ce016c10a82a90dfa011c26e84d90982331c06a803d034e024c06887a70c96103a068c0d1025a063410b8cf906ea050c2ef418d86de0db40a182190426177c2cf412d869a184c42c836c81a331fc17e85c503c9009e003823d09b2137401386fd01a213fc25484ab03da078c11d820a81a3001c01386fd00962b6c00380270dfa012c11e84dd0cb6034406a812d06622302096c4dd09b2130452080090016328c394807918ce1dfc00a843b0f65035628682b5028a11d406a85810089042e15a81450461034600380270dfa094c17780d10eda0aa4375833102da328412e805502160dd2068c007004e1bf402588c0813f1bf415a812c804f001c01384ab15b6001c01384ab047a12a424384dd09b2230428d8b2f085a0022013c02715b608f426085770ae212ec32d8027000e13641d884dd0dde1a4c17d82f718d63254432809f078e11d4555849105960b34068830b149629640c682f50772111c67f8b170d8e259a068c2b70d0203440dd81b5062600820c6c4bb09d2002c0ee82b7031a1a040dd80d0878f351c32783c68aef009c00382ed15b50ee64d286c712c10bd64bf86c712b90bb637780b4804f08f42608007078a2e0432d802705ea15c452c82ed1182202c40684a303562ba4599830b07722eac0f585770b562b4c47f88f50d0a23ca2bbc99113aa1a144be457193ba26142a4c9eb0a9e15da1e2c6ef078a1a4a11ec007047a2b6c5388007047a122428dc007095212b40f688c10a0705b42a942f5970226a44ed89f113d2260c4b789e305ea2502274c7b30f5e00543bc88130fee1edc3f782f5873a153c17a401f94b2007a26dc09501e229c45aa8060812b019c034809487db07b46b2423d8dde12ac566823d00960bec63583ed0a2a143c6b28475028d12fe0208395070d0dae01e836a88f3) (ReplayFast.packedGroup 6 0x2cc3298923027e241411a80ff03c60fe405a404d809a150c02b84c10ac2157c0a984d709b21374322866d1332257c49789871642235432688f512e6064c0208647122605ac15581c282a7015c38487d11171013602b84c1009a26544f089ef127e097c4b689570bce1c14405880d10222bb40d58b330e3e049438484fd09da135c4d384eb11ca04d453a82690166194c4918153086a0d9c4c08161120a2b4c61d8c3082c30aac0d1415391ca22fc445813f120a08d407f862307f602d209fc56d024104d64b6893f04ea075c13f8923120a15b45d141258fa20682026c4c100ae22e43e8870909fa135c26c84dd024a1c14405880d15da29e4599835f0c8a257c49789870c9a252414181970cde114c4b9856b114215ac2f3838f15a608a4026816b02a5049602b8d18824734c402b83f50e1213f42048d0c80af195402b40f38ada3002078c11701f604fa06cc00d0012002c3d940b5846a05fc09f835880af33a42f6805680bb07fc49140578cbe195402b8ce880b301c464940578caa017402b8d27024a016432e818c80b3016406180570d6a0fc469340259aae009202bc65500ad02c64b3897b0e4e23fa04ac37f0861022623088d508b6236a039c533131d015e32f8ce90cc2015c0da80730112180c0b087571a6102260da805701121d9c06c80731845022602b81b503c101ce02b80d9036a01cc04481230c0e285c249817501da0bca039cce900ae19140394089816a0b943558b9680e703640da80730c0e090c326809501e22d540308089145501ce0da8bef0169015e674805700bb317c69840598dca0cd41788691051e208c02540578cc2197402b802900b217544f340598cba015c014893f12da03640da805d00b209d40eb827f1246241417b825b02ce208c50b4059836a036432e80570052185c02e83f7134e276449f896d13c2270c45f888b10a627d402c87470ed61ea43e687e5033e27dc4828d1f12460bdc03982f70bca2bfc0638b830a7a02bc0be80f90102335416e84030a3102be2f281dd018e296c508861d0b5a1c4202cc3f70c2e00a44ec896d134e270c4fa81b11a3e248c17b80af0f5a1ec40d58a310e821c7c3e089f7120a0164039c54702d6001412d8091055604d44724059858225b44ca89c31116214c3418059018e133c09b8323094a01ca057c92305ee185c4ec896d1386067c02c85510a8e24140b5800504b6024415588e510f202ac09a875f08721d1418b85310c5501662f282c112da22fc4458481015e1dbc5998a3103ba2884063853d0e2a01643ce876103a20f6a057c92305ee17944b689951a5e0fd40578a2904ce23940c1890502d60aac12d40af917e222c2408317064232243af82590e2a07240798c410f3a0f6c41183770619017602e820080af015c32281d31325015e1af865d13ea02bc0dd86450c2e20dc45288731316263c4a4895f125e28042f281e500ae132c05840af815e06ea0eec2330b5e187a057c6170cba281c45c82f70cba27d469889f90cde1fe43fd8a310e921914057407387c60d641198072815f0bdc4c5898f12be24bc51084e502d6077202ec0f106820174257848c805f02bc399402b805e00ac21c887683c7188c31085430ac6169c29289810a4e0e240b681ec83bb001412d8091055604d446a40d983ba03640f18ad483db208c1b441e38cbe06ec06cc0d919d1067e2678c4482830a0c50140d981b210cc32e81410c8a00a20a0c0d9036a067c0a081a0833f191406cc99501b2257c62f89f281b319740da819f02c2036430086e103c6085c31b83bd091103660cf865d036a05844c580d90996265429f81ed0b962dca0f6c993132a28044a4898f10e6229441b843313ea26442f2819903cb0a0c33787f90fe228c450e853d151907865f786b2833f26540da88b902830bdc2448141104503664ca80d9033e19744c78995086627d4106834f03a619840f0419f932a067c06cc0d912bd067e32e898f086627d44ca81b5067e078c500899306e626442f28b1507420e8c1a78d311172067c17b866f0cc227e20f1c6010dc21aca0f0c987140202c44a441878b86062408d852a8163257c4528837125e35dc141866f0fe2287438b826704d2061c05880b302fa10d20eec65d00e9036606c89f283a7049445c41c191921dc447641b58caa197427081b5005234c435483f519d106ee3228986836b27cc6868ce90d521f420cfc8a5106e27d43fc87f114621c5c5108437146e0666330892e831b22e401441698aea264a0afc9bd131625dc342899c82a7064c02081c082830cfc1b8413582760a04425412d826a296a091c37b040104861558ba28237147400c4111981a0e1a086c39d0a6e060c36a4103929625244948839119d039e081895e81ab2bb40e9409f813e264a066ca0b130d03265e389d28187195c03a40c1930e262c4af8721125d02fe325887c813f179c4c8408d979a271a044c8230962286414640758caa007a02dc58b056e213a013c2b703d1007e32c80070cd6009c00f80e700b6085437e82a9044a0e4200fc007004e11c400f8089189a2b242c2842305522bcc26c88a306c601d2044c007003e1bf40138471036e02243b682eb05520cc4650822506ea0974090814510f20b5a044c007003e1bf42ac88c080eb11c437e857f036e11fc177805d013e0b440768385106a))) (q (q (ReplayFast.packedGroup 6 0x9c1db82890caa32c402c805f064a0edc0058009001a02fc00a80378cae011c03c40338306023a013c2570caa32c40058009001a02fc00a80210066196c633865700f200dc2f480ef004e1dfa077c6551962016402f83250cb2328c10480ee80b31954099801706ba1bf40058009001a016434082a9187e22620cac82509a22e4a02cc00b0012003432b81950e5215fc02c8774832b32c4018c0790cb2328c0058009001a02fc00a807b006104ce32a8cb10cae00de32c8ca300160034004801706ba11c439480bf002a01ec03c803180ea074445640178caa002c004800d017e0054658865700f217a432c84ed19620024005800d017e04cc394865700f2328c266807b006e008400b869b0a86202c1c381ab08ee196c3bf8ad918cd005e32c8ca31962133434d880b15d21964651853d099a002c004800d00f600c400b869b0f42202c0d584370a6a28dc0acc65b0fdd04ce32c8ca30016002400680bf002a195c03c854f0caa32c42f48158817f196432d8c671946002c0068009006e008405f872903aa07dc02f835d1006065423b81330efd0656005800d0012200c01b8021017e1ca40ea835d0b0a07dc02f865b18ce01ec1e88657081a01d432a88ad1962125c364822d15bd04ce6128132817f0034005800910063164005800d0012200c1da81f7032a22642bc8975017e15e437685cd0a4a0e2c1f4805308cd07de006800b0012065444c80711a8a21f20eac47103fd04ce32a8cb080b301645fd407b83e2110c005800d001200dc0108033006a200c0fb8ca3088a111c225835d0e521dfc0ff801500f6034c0ea8133028a196c0ed865700be319c03a8655076e08d44568cb104fe134436383250ade2e441ac407b8016002400681f1100607dc651844b00f508062688af083ff161460741f78cb207c203dc77f055e01ea0f8c201001632f20ddc6bb138a059c0dd41ed8c8a28042e68b7083cb05ac291804307a5078618085cd0dea1a420eec3ef1aae12e20e0c1e10382077422588f5131e2ef44c941dd91be077446441e191ee26845de89a483832c840e088df03bb2ef447141bf928626ac4cc88e912e2256c2258770828f323403484050a1e145c087814680d7196432b84710afe108c37c81bf044a01ac1548c170406101c1e841b78dfa11c40db41d78076045429583ef174201520e9c14108c619ba0e8c4d1164907164b1893511b6113c4a641c38e422bbc22741bb91ce25bc4a0899713e226dc09d845d098e2c4456f41b5933e193c4c341a3892e2c3a0d0c771125e04ec3b8894312661b2439c819f892e2c420cdcbcb078235aa0cbc8d7133a2bec4b040e581ca354a06ac56f064a035440540c58e32031456b4193815611443c6408382da0152017c39707361c3a000c41907f613bc0d5849d093228f40a781f106f2120c388872d14b61e3c00083a5010600ba0c6cc19132905f64e089bd1612271a0bac98d135e125c4dd4167893626dc4e28497132d0586348868f05f22d6a0a9c055107a2db209fc057017104d6115831b17ed04962b58524824714941d6863f07862ec2080c6ed0005037613f818314762be2067c4ed1356298445e40078cae001a05bc3010de21a4205ac6ef0d221a3c2598bd88167162c4ba405d80ba202c68c8a5914261c0a02ec9fb15d219144fb88f4809b015c02686cb00ba27bc4f386c50d8e270c4b6881d1a61017602b804d0d961ad448d88331a6101362608057009a34c402e89e113de24fc4f689e70bce2b4440e880b13862ba44ca80b30a8602d44fa845d08b2138c26f88e51302080433189d913ee241411f80ce816b02cc4ca805713de279c26089e115a2202c57481ab103a24fc05a80b6819f11bc02082b1070e07141ca81770a7502de2a1899513ce26042b189050ca601dc49140b3932a015c4f789e709822784568880b15d220744e1893f0166110c4fa845d08b2137c47289810cc602e44ec89f7158a12fc48240b380ae27bc4f384c113c22b4440787c5101a2ccc4058ae9035620742f3893f0166260405ac65312460c0405a89d913ee037448240b5927e130402b856b0cc621bc4d38611086a20e41ca88e50a820a9c0b089d1033502ce4e189e708322bdc30e84950b4e1a5418081a080bb0b54698804d00ba2074674405d9a62013432288b900ba150c2b088f500ef0a945d1405d80ae01346988645133213044c88ad1101e1f144068b33101629e404f88a5106e262c45c848100ba25cc03b866f13ea138c26f86630c9a02e44c7871902ee139411f8a5e80ef24bc13a8287034623d202ec46308322bf430e84f7020216b42d784a6809b130402b804d017234c403b89e113de24fc4f689e713b202dc40581ab15d227dc48280b50a9e260405984d709b2269c4ca883911ca11cc0208c8d0a0a0fd43e8805c816b015c26089ef016e202c5748aed13c227644b6825f127e22fc42980b9048a02cc26b84ab1a9e269c19d83a1077e248c20480cf12ad02ce02b87090fa2331203bc2d51a6201346748a050982054c26b86450166296405b880b101a2bb45748b3300ee20dc4af892f131e261c19282830a7a0cec16e40b380ae2662026cce3199234c426080570246013444588bf132a27844f7893f04be25b42f38705101620344088aed03562ccc38f81250e1213b426b89a71072239409a808f04d2) (ReplayFast.packedGroup 6 0x12dc08786df0dda1ad400e84950ca60adc530895f1312264c49789871332263c13b8161040203542c5804108ee05dc05080d309ce0942087c0c3096e003c0b1823902c6030c25b800f003a196432d810f18ea030c25b800f084e225c06184b7001e194c4658c2502331954493410f82c6030c25b800f003a043c0ac86590b0e196c3ec865708821954213811917e2250c3da89311b021b2402f81ab10160cda08cc34902662b7c40581ab0ca6046448e4163818612dc007801d021e196432d891312be262c4c4892f02c61f6432b86551afe26640d5880b15bd058e4c38cd311aa2c8403f415982c6056406184b7001e196c63a416382b2043c00e80c3096e003c24a865702de1f6432c82390ca624744908163122222f448a416f8cb20564087801d018612dc007849519a608e40b780c3096e003c545416f912e28e43298b0f121d056632b815882c325cc4c4898b130e110461c8b0b152505661cf80c3096e003c087801d12be29dc4c78159064a057632a899882b3262c48986550cb2196c4cc8987125e035422689030fb225ca0aaccd3161d043e061866b021e262c4c484c709862b544cc410f8caa043a013c6dd004d043e06184b7001e043c1a440278832009a087c0c3096e003c09984c70471007606184b7001e007408781338ca6245a087c0c3096e003c00e8239018612dc007801d0de21f5c1f982f119020cd408784c70691043e00e81330186125425b800f0de2195c3eb83f305e2320418b8335065e0acc25c810f06ea092c24f815510160d242c8806c82ab11740d586530f2e2b64493892117aa205c48a86c50d4211b440789110f8a2eda099c01d018612dc0078a8b003a030c25b800f0de2195c3eb83f305e2320418b8335056612e408783750496127c3ec865908822984099880b02aa05643d68a3102ba193c036816f07ce27aa036c6a500da294c52c415d930a29444bf4159886a17cc67a8a51130905564d58a51134904ce00781ab0ca6046648886851229044608480548113198c22b4077811234f2032c9d31376131c4d740639302111c22c8237134d018632b80610ada34c2030c65700ee34c2004c06100ca018c004410b8bfe17f40044037806e2374225899e81ef20c440787c509a220243a7813d03621d2c2f38327058e120c08c85af0b3503be49789891292261c55d80e395de201a06cc5cd155d02fe268872e813b058441e84b505f61a4a037c4d119f5019e15486fd0d01017e2e1868f0a4a0fbc1dd40598d2612d45df40479582264a01bc99f12ca20844a74025882627aa007c00f00b200dc037852f01861bb436f86ef0d6a011c32d805e801f01bc29780c3004a004400780590dda1b7c37886ef008e0bdc54080430cb2019c21682d301022f842e1865b0ce219cc1a5852500d20444302406780b20bdc012808b00cd020617b82d70196013c040406f8cb201ba040c05303fa12e4620406f80de195c4d0406f80b21bc403780718cae259a037c2f7008e016437786df004a030c530809d01021bb435a82c100de097443c82d3062e01c204ec65713b901c632d8cd300e226b446d8935171a201a038c07111b22624612893280e3201c4058809101e06ac3a787c5086a10dc0388903131e01ee332892e80e3129424b87bb02ba121427a83fb01c60de409d874d11c61e4461c83a6804b016437686df0dde011c01280370cb6030c35a865700bf19640da805f14c2334c03d8071128626644dc81a311d101c6038807880f7236c49a8b8d02f901e64c48993125e240c2f4819480e31ed46128a5480bf237c02f89dc80df19d402c405f9342263c49c8c251379009602f8025188217642e182f700b2011c43c80cb0cea069a02fc2f700ce0162012c059008e0bdc34380c317ae00940aa81f900be044c033c67504b9017e04e805504ba30bc1f7867d0a49016602f80c300b1017e17b86910d260fcc018800f00be2efc02a8b950116227a02fc04f022630ba02cc2f70d221a4c1f9803117ae07f402a802502260554617404785ee0abc12d825d0186026c04b804703f2015402c869107e61a4a02cc2f7055e097404d80c3012e011c12d815503f21bc436f865b00b2019c0f38a1900d21bb4037405981ee10b41a582d2808f0bdc6378c88806f1bc444a40358f7e1ef43a78a57189100c617b86910d26294c41e85d90212355c0b280ca804f04ec23284f8804316a44c640178bca04c200ac5c317c9002600481f0801b1b5c543400b96b61a5a004c07b001a002c00480bf002a196465180170cae01e432a8cb10d8a1b1c2f4835d00be00840db87290a9e2aa43e9873b15ba01d414540218016003400483b702b2002c004800d017e005432b80790aa2005c32a8cb10d721f84362835d0d8e017c18180d900e2226432c8ca3004209945d6818304f2042c3ea826b0efd005e32b800d0016002400b8775004e226432d8c670caa32c402c805f017e0054010803500f217a42a5876303b600c200bc01706ba002c0068009006e1f8437786551962016402f80271132196c63383250cb2328c0e388ad100e202c57684eb0efe0abc1ff8657006300c439440378caa32c402c805f0cb6319c192800b0012003405f80150d06011c1db827f006d011e013889900b202fc006800b0012008415683110b0221d2013c00b001200340ac805900be)) (q (ReplayFast.packedGroup 6 0x1d3c0d88a3d00020c3a028c65b0b02128c460805100ce1734376806b04960acc626882f024501ae02884a31182019c37687d90cb21734497858100ea26244af806b08e2108c112863f0372051a035c8d5130e1bb44c58cd3098631f43b889991292043c3c5406780a2128c48988c1125e01d44c4899300ce257c0418a7700d60adc32c80730fb101ae25188c1122601444c9806712be020c035865919a5020e49782770b021bbc03f809d059e0c9436380ee80d7128c460805100ce257c489892f00ea262453b806b056e0ffc32c807380d21b7c0ac80a101aa2662035c4a3118201440338a77131624bc4af8075131223545bb84c318fa2c3c3b88999092a04cc4a440679326263c03a82b30de220bc32a865907fe262c6698999130e1b1403c40518946244c460892f12e6014446a827b11aa25cc49780751312263c00e86550cb226644c384d1073a11546a383471642173435787d712bd014625188c10b0201d44c4898f003a0adc32c89870caa26642c980510d021ad4376816f0a9e264a028c5810cb2261c03a8989131e128c460839d0caa2664268801d1322110c3398475086a01bc0d5854f1016264c06085cd0496048a00ec051118200740338c7f12be2cbc4a48adb132e128c47a86550cb2195c32d89990336261c03a898f125e1af44c480e303bd019e0288adb11822a04039805115b6020c069857f08e219544cc88c10cb624bc033831512be030c4c486590cae01ac4c3898f1326139410040ef925e196432b890300ea03ba041c05115b6230400e82af023e020c12d40d380a22b6c4608a8101a504de272892f050a04da039c05115b62304039816b003a05b402a811f11aa23d44c580c31312195c4c7865b09ca24bc1428659026f24bc46a8987019a2a140c9411f855e323a039c05115b601cc2dd8b8480e7264c039811f129101ce4c5805115b6230400e876d082a302413e895f11aa21e413a829f055a0b4c49788f5062e31dc3c28aed04d2289c0398902823f0144460825b053e0aa44cb895f05c624bc3688993055a0abc47a85c1156201ce331898e80a3014400e805b06862f6434885bd0a26286c5df805902260d0c0548a7700e502a6154876880e7257c32c898b092a26241a189870986097414f82af125e055446a405b8b86294c347811500aa08140eb40518dbe1bb44cc899317120144377898b0de2257c37689930dbe266435a8837114a21cc03985a71432170c07c898d0686003c4a48b29101620344088ae91666195c2ad8075131e23d44c48a950a8a052c0ac81770c3e16cc32c82290e6e261c02d8137023e02a446a41638cae007a039c0730a861bbc00e8163035a0d0a0b1c6ed1326058c32b898d0a8a263a039c6ef13161bc44af86ed13261b7c4cc86b5003a20dc4528873034e104420b81b7001e0da44a484951652202c404880d15d21d3c5998163131a195c03a898f00e626240ac813d090a038406f83790e6e16d40834163801e01442bf8162836f1bbc028801d036d069e02886f112be1bb44c986df13321bbc35a801d034e06de1a1857f035b06242d1807d106a31ac01a8be0834f262c0078bd906d2252424a8b29101a203c59987c50c4608d447a8659130e217466986570c4e01d425c40518cae01420a2cb0716510146376897313261b7c4cc86b500ea263c4c485e90a9e05bc5bb401d8cae01d44c78989028a01444b986550cb226644c3801d0d6a1bb437789930882074200ec1a70caa266432b8075131219644c384d10cb601440a285c900a61a3c3488b5b003a168c16d8d7f12921abc0e487a90e960b0a0d3c655133201440a2865700ea26244c788f5008a069c1a180158b921a3c1f78014834f25cc2ab86b50dda1bc43778159132605a44af82350bd215ca028c1450b92195c4c7807500a601440be898d0686003c05b80b51292257c4c581a70caa196432d89990b7e06d4530892f1aee21ec0e1880b11aa2bb423b82af03be1a0447a86ed0082264c28483950706217a0d3c5c9016a262c0078949016e0ed44c783dd0a86162c2c2899314ee196c0d1c95f11ea08d441b88a5125e13946bb81df04fe2ac43b78aed05be0b8438d87850e2206b463b872482fb15fc0a9414595b617140a283890afe14920a2cadb1182171417f80d38cae0116022897311ea01d44c4898f0caa196432d8999130e24bc272839d09a2043429b88d50fa61f54157873b0ee62b7421e8d7f088602840698145025e257a0b7caa915d6316a0b1c07d031105860b0881d138d05860b083010691058666389b9098610cc3788a5313ca05844c28a530cae1a444ee85cd0a91058666389b90986111437880b30cb6242432b8943118a27744f589f70fa61cec56382b507fd052e2a285eb07521872003c00f09da001c0df40cf819e125c4dc40b38b1226640598a6a800f001c530406988ee01042c581e9083600440a5806907660e1a0acc6ef0dbe262c263899882671b7c63240358cb2007606184b7021e1a2c36f86b5003a003c24a8a610266334c2c4814d0ca6257c4c58989006a23520a6ccd31196246448b890f006b04ec01a84f48267030c25b810f0dbe298437686b5003a003c24a81331226248448c8917121e24544938445029a2b7c62d890b0cca2f520a6c80b101e06ac3e28437097a13d4050814d122104ce32b865b0186) (ReplayFast.packedGroup 6 0xfbc4c4821b098e235403b8c87052e283a025c00116e219ac698881d000222e45b8866b1a6217642eb821b11aa170c00e898f0b9a011c4c9899103da20f42d3898b00ee1b5c022816b0a4623d414b866f0ff21fc4521804315fe0e54599861d081a0f340b4404593261b5c4c883011a26357412d8d57125e04141528ca500ba21b4025401d800219ac6988b711172190400e899300ce262c36b807312be0c0403d85a70b8601842eb883d0bb2264447a856101121fe43f88b3314ae086c02180c1013e0334022800902ca27446898d5d1aae04143498ca506ca26643af86af189d01164c9898b0dae169c2e1899100c223d42b085d7107a176404487f9166619ac04f80430fe21c5c3fa80990a46063c06280451312067407580d3809a123a066c385075603161e7866308f9027e4c589731162027a060c06111ea170c4c8883d0b4e15ac28f89731aae22c46528998811323d410d808880f701ec000866b1a620304092897316e222e4039895f060200744c9806713161fec3e286910d2a1b9424a819d13322bf4263898880f7000445c801d1326019c4c586d70cd634c407988f50ac2030409280f50cde0a1c03d40c1803a264c000866b1a6222e45b8807312be019c06040898cd6022455f88d4818303cc47a85610602262c36b866b0d221a5437283ef133203042b5806f00aa208c08981091312063c263892f0436206c143808906ca19bc3af87f106c22522060c4950ac2262c36b857501ea199449782870cde1fec3e2885d0cc6261a039c073013f19744cc407f81320982039c34f003a264c000806713161b5c3358d3116e222e434c870900621f444a48989063e299c405880d102229e4599871f00fe027c47a856d00e5027e36b8561052608d429c866f09e20d62041c0310b86286c5298003022a1c7203fc5e315ca027a033c01d132600043358d3116e222e4033856d11ea01fc16d82f706020c1c184894912be2d6c41e86d910aa266418f8baf0f061e043a58a5705862ca40e485e3165a027a03fc0010cd634c4033856d11ea15ac2a1801d13262dc445c881d12be0a4c36c80790dc62664035869509562d6c25a898902da14ac30280111ac6198c4978987064a3584507880680f31a4434985d916b5019e000866b1a622dc445c806f16b6019c47a80f30bae2f6464e8073800222e45b8866b1a6203cc030895f0bae05ac63d892f050600744c986d90b8626444cc8325189e202c5768b410242198c481406780022dc445c866b1a6201bc5ad8067103a257a037c5d914dd019e00e80010cd634c45b888b900ce175c5ec806b193a2662035c00116e219ac69885c31322169c4c986d90ac222e404f8ad30fca1f8c0d88a570b362ca434e81c90a322522033c01d00022dc445c885518822664010c9490d2a0c7c4c980010db20b6c5d787830f021d2c52b82c3165207242f185a1013d0076000866b1a622dc445c85670b9a0364215801d0de62d6c34b830117b22a64233401d800219ac69888b90ace2dc42e6852702ca036447a85250856262c00e895f0526197433186651332261c4fa80c1125e13344058aed035629e45a08a75086a00840508177072a25cc2a0838502a6042c0728008808b0e541d78139130d008636d856503a50076000866b1a6222e40f08b708003265432b8995003a264403a898f000200844c98067008a262c47a85510caa196432d899914c213943628718808b263c00088f50042264c2a8801d008e01d44c48655133201ac022881d068501164c78075131200844c9801d008e000447a85510caa266403586fd0552011411285da808b0004022406b8dfa23044cb8adb0552196435c8225130e05bc4b94067932a00844c9800111ea263c00e899112be019c49789f70faa1dcc028815c80cf196c4ca4021800201d44c4898f003a264401086b50dce1bec37c899912be262c2638b7f10162bb432d805191ea24bc272812e804300044c7801d0042196c49784e500a223044cb8adb0af21a0432a8275055226642c9895f064a1af404740518042196c000806700a20aa4626804480a3008432d80670002263c272892f0cb2261c47a8075131200741a189130af2173413c807f0caa32ac3eb80cd0d5e0142033c95f0cb2261c00080751312263c00e892f00ce244c03f865509160c94028caef00a1019e4af800111ea24bc13f898f09ca19644c380751312007400789491aee2d3c576880b0caa01464cc859309a21a92010c659003a264403a89890886261c00088f5131e00844b98557073a01bc0ae4021800201d44c4898f08e211dc236898b0cb6235409b88f4800301d44c4898f003a014456d8343055a003c32d892f0002161c37686550d0226642c986590d5e251c4c38a6113161a9440581ab1afe064c0ab40018cb601441a182ad131a2b6c4c78075003a264c00080210a8a19544cc806b00e6110c033865908ee01e44c34073803a263c023865b125e014456d8343001e2524000865513320ab40358a1310162ba44c689930a8a1a0432c858b0c5d01ae4c986c70bb6257a033c973003a263c023899300ea26244c8816f130e11ac4c58169098e2cea000c98f131a264c2a2801d0042011c56d8343001e252403a8989132220dc45288730d6a1b7c37886ef02b226644af8d91131603141c7831f028a202c404822f048a)))) (q (q (q (ReplayFast.packedGroup 6 0x12638883290e621df417482c501be0122028c5af0396166a024c70d0e622d4c39a877d039a0ba4161404787aa14cc242830f01be03841fe83d900b901160008021000a19ac698857b01ea25cc2be88f5131600344cc86c1003a04fc4c48b711172078422f895f092a0a4c58987f30fe21d3c52b8a6718922522006c005000219ac6988b711172012402586e1009200844c5801d000219ac002813f1312150c4c78d3116e222e441b88a510e6264c36b804512be011c0b5829b0b06096c49789f912e603d4155866f11aa1fe43fd813b166628c43e2800d004e13142648495093a02bc5f08990808f000445c8b710cd634c400e80050042262c024804512be264c09f898f11ea1654330892f09ca08d4028869500ce12e41c4852b132608d42a1815b01ba178c023406780020a1c0028543003a263c5b888b91aae04240ad81a90eb228740ef8a2712920c5c3af40518bae20f428f860e80971a44349883d0a3e355a022c6e501061a442eb883d0a3e0112024c00116e200844c58005003a263c3358d3111720b6c17b830106122f644a4895f107a1b6c02485e30096011e2ce80468097257c2be878b0dc223d41f5863b045220b40cc4049800200844c58b7111720c044af86db000a150c00e898f0cd634c4024897301ea012c2be88f505262c4c3fc8a310a6a1984272404b8002008402480f512e6262c5b888b90602257c36d8bd907ba0bdc4a482db003a19ac002813f1312150c4c78837114a21cc4c981690cc224bc6bb82830cde1fcc3fc874b166628c416281f50a662e0c1cb8a1e80930004010898b16e222e4180895f0db62f641ee866b1a620bdc4a480050a8600744c783b50b0615ec4c9866103450086000866b1a622dc445c8021007301241838309107a025a010c01d000219ac002813f1312150c4c78d3116e222e441b88a510e62664025802105b60bdc180894912be0c7c361869d101620244088ae90e961c7c29a8533058a0b0c07080df041e053c01789730b0615ec47a8baf132500864cc8005000219ac6988b7111720084005895f00720a6c47a80510b9a01aa028c00116e21a4400088b9000a2dc43358d310042002c4af803904c2096c14e8879003a263c4cc86f313260a7413a826f0cce0b4c2248949063e153201cc99900021b0c45c8b71003a263c02585430cd634c40ad816b0a3e05b429088f516b60a4c620869717c225243798991063e2ca44c98595048a202c406854d046a0e543ae8b330886188c0d7840d00720f2a005c6f70532096c28f816d0015008600088b916e200744c7804b133219ac698881d0041012e4cc85e9128e264a010c92f12be0c9400086c30cd634c44fc80050a8600744c788b9011e1a74272880b02d6160c53c825b0cde0aac0c54005803a263c000866b1a622dc445c8837114a012c4af80210b8617342eb81ed1322011c4c98bd90db20014024899900d623d40b58c7b182624bc4fc82ab11aa2014192808f10160914576837907fa09a419680a5145d01263718078800b00043358d3116e200842e6801d131e170c02381ed0096257c024807b1292001418b833d00a224bc0a084e5146900160008b71117219ac698807b129200c4025895f004217344c986d90bae2f6400e898f0b86011c4c885d90b4e096416981b10c161f94002813100cd01ee024804b00f619846bb407b9316012c4af80010cd634c45b880210b9a264c36c88b90bae2f642e18991107a169c00e898f00a223d41498017052a1f9c46a8aed013601ec33f40518092015c4c4898b0096257c000866b1a622dc401085cd13261b6441e80f91172175c5ec85c3132200740f6898f106e2294439816b18f6304c49789f90556235403b866f0ff21fc45998a31143a0f5c05380ae809300045b888b90cd634c401085d717b217344c9804b12be00744c789990e1201ac01888f5129205ac63d831f182627e42a682ab00ed0086025895f003a263c000866b1a622dc445c806f1802149447a8555004202644cc809f131601244a482f71882125441183ef1312015426381130212186412e875f11aa0c5c14e8a6915de0142024c00116e200744c7895f117219ac6988c0111ea01bc04c809f13320a4c2aa852702ca1494160831f0eae257c00089990d8600743358d3116e222e40248d5906d2202c1c48a7901ea19ba04fc6f316b6119c34b842117b1008600088b90cd634c460088f50a4a2dc4037804b013e26644af800116e222e433580030e122d6c6208020813f012c4af8001117219ac6988c0111ea264c11a8293003a263c2aa852702b6027c330892f09ca254c513409f80022dc445c866b1a6201bc60088f50a4e056c0258661062e257c4c98235000200744c785550cd634c45b888b9125e35dc06e89490bc6011c17b8c4105a62e94088409995961e2c3708bd907de0fac296816b08cd025e5ad88548113025c03dc29d04b901ce0ee869480cf05ac47a406187b2287a024c98b003a263c4c885f112be0004361869916e222e432086430cd620dc4528873092a208c4c484c70d3620243a5874f036212141ea80d70102252418f813d061e0b0c2cd82db05be1a4402487090fbe185c2dc405d8b3616bc083404b800219ac69888b916e200744c7804b03c2264c18086910dca26642f486b514021a5440e898b00de3004292882311ea) (ReplayFast.packedGroup 6 0x20243a5874f036204f4033402f87aa0172016c00f1296001c1938005003a267436288d719a61a6430b800112c200b403a8a4714c2266c40784970f8a065a016c00f12960c9c2b4802d0eae268a016c28102761b142f38c4f011e20440bb871f18ee0d6447b8229055a2972003c0070caa26aa003c657000d00a60b580f3107a1a2413140258dba2c3a003c01d000a185c000865b000e020c32a800f02c2128c012400780ea003c30b86b50de21b7c4e389dd019e001c4c2857f01662fd403782db023e05f2010c8630381007e3638b28803b1bbc05a8079061220f2002c0010c9e192c3228653000a279c49089cd13d2003c4aa801d1382071c37780391366020c4f58659134a134400f888f0cb6238c49e844b0ee220744b5401f934a150c2b4857f068a33fa00ec0010c9600144f4864f139a194c490864513ce007401084c100ae007c2b4806f05c900864d984c70caa27aa00ec001000a19144f38657000a000432289e70ca6248432589e9003a238c22e865513d6003c4aa864f13ae01d44d98497005200840d583010de2202c32d806d064e24f2014c4ed0cb2196c1aa4021987a25ac64b8bea803b0014000864b13d2194c490864513ce003c4aa864f139a007435a86f10dbe25ac4f58beb10162bb432d865709460e0200ec0010ca60014490864513ce0abc276864b13d2193c4e680830cb20ffc22086550cae128c67f87a313ad0016000864f0c8a00144e78adb068621c4376801d137600842c28659036a2b0c014827311b900a63278645139e196c49b800f129e21c44d780bb032600dc0d586550052195c40589d305922b8a014c5bd016d008e4b286290d9210a2010c0210002193c4bc801d13762b6c1a18645139e003c4a786ed0caa196432b865b0cf631c44e981b508f6272449b868d064e113405b86c912c90086000864f003a26ec4bc845915b60d0c32289cf001e253c438865b0cae24dc4e486550cb2274c03281b5064e18cc22687ad0d9228c44b2884701a1007656d894706850016000864b0c8a00144f688c10cae15e400e80210df21964112842308e2223c1548c17028d008600e80010c96230432289ed0cae01d44db89db138a008469080230cb22b2425189a911ce241c0558193050a060c43340238002192c32289ed0caa0004325896f004234844e2801d118219144f6865700ea26dc4ed85791a7e06ec56f880b09462bb40ec841508f10086000864b0c8a196c4f6401d8002192c32289ed0cae276c4c1801d0d6a1be437d86e7138a196c69f80010c9625bc32289ed1a420c9432c844d13510076000864b1306230432289ed0cae276c03a85790cb6348400988e7007a024c483810d0cb226a2009c659111e26a432a84a314c21a141ce890705761eb2002c0050002194c32289230af21bb42e6868f0d22004c4df8a648027173437686910d1e15e40098bff05f231ac01a846880271734376857916b20eea006ca1f0e1a05e40a840058b9a00142bc81010a4900162e680010c8a004c0028b1b13b1001629780010c8a00340b2816b120a004c00e89e103c225b44a389c31116214c45f815b0b9a14942a1813f0af626d40c6898100421b84565803105b6255c3308677127e1dac18c80050e9603841624021800219144b689ef0eaa00b200ec08310d22fa2009c00d0002191400989d9003a17dc010401d800219142e681e102da148404c89ef02d624144b6894713c2199449f825f0046208c1b483e90cc61d4c244810b10de0072011c27f000219144e1888b10a622fc4da818d098e2b7c405880915da1d3c0bd8a7504d212140bf811d010a0f641eb870e8027000432285cd03c200340b68521013227bc00186b502d624144b68947138605940ad852f0026008c01688230cce3104014402d800219144f089c31116214c45f89b5031a131c5bf88090e961d3c24283d507b20f5c06b808112ae0c7c18780e101be0b0c01682df02a20182011c16d0b9a00842fc807d05ee310419c82d307de0442010c5cd0b3900761268638802714bc4f7896d127e097c0c1827f14ea023c57685f11016278456f89b507c2004a006c5cd0a4e000432285cd0046040400186e113de1ad43dc89d903c225b44a389c31116214c45f813f10d226d40c6807313c2131c16d82f716fe255c404831f173d001618c81df0a221dac3b78aed0e9628c43bb82c3018e13240e7802e80030074000866b1a622dc445c80050a8604fc4c48021131600344cc84c70d82011417b83011292257c5f5880b14f2012c4c9857d0af623d407a8ca680970074000866b000a04fc4c488b916e2011417b8949001a2664180895f063e0b6c010898b098e1b045f588090e960b1407080df0586204438f880b15d2150c4c78d31106e229443985e9175e14cc29a88f5041e053c2c1802f12e50116010898b000200344cc86c1003a19ac002813f1312131c2a1898f1a622dc445c8045132617a434d880b10122ba43a7853500961c2403589490dd613940b980d710021254242406b800219ac022800d004222e45b88d31000a012c384834f003a263c2a18999132617a44c586c1027e2624263869b10162ba429a8533101e1f1440481b10e9e1d2c3208647106e2294439813d00d626445f08495090a2bf406f80e107fa0de44b9802d0b0623d2035c5e900cf0f54028805d87ae)) (q (ReplayFast.packedGroup 6 0x241411a829106a61e0c3c0874b14ae0b0c59481c918f1004e0008645000e194c4918ce905ee255c18f82db1a62170c00280f30029003e00380010c8a33a4181896d0ca6248c698803913de0bdc4ab831f01060b6c35a85c3000a003c49f8013120a0aac014801593b217a42d1801f03921d0a009c2db046a30c442687810392295c2d285e31651003e00380010c8a003c33289d8801f00043228653000e248c6988ce905ee001401c89ef01061ad4181896d0d16003c4c08957063e2cfc1ce8392801f2f642e1838910a1001e0038adb0686008400786ef0025003e00380010c9e00744b2801512f20d0c56d800f129e00144dd86dd0cae272403a89af02ea19544e9806514ce202c4078aed03561f1401188dd08ee196c1be858b0cb201040da84450fd22e6c3dd40238c9e11740114021800e2b6c01586ef004100ae00280070002193c00e89650caa274c363801512f20d0c30b80210cb611c432b8171055a0642010c657000e000432789bb000a185c32a80c906862b6c007894f139600744b289d3003e20240d880510e9e202c57488110c5222cc43f8845139201d44d7806502ea0f5409e830f090a1c341ec83d7008e166c06f8a1f0e6a186c0c28210803b001c1a18adb003a1bc4180830501522efa00ec00706862b6c37882a9000a185c2ed4015800e0004327834315b6001430b80150d6a00744b282a90caa274c36289bb0606176a00ec0070002193c00280150d8e007200ac001000e193c00a801d8caa274a00ac001000e19640da84470c9e001400a89af03a2195c4e440158d32058a009ca1b00b200ec05a40078cb2001c46080050002194c48a80131196112c00e88eb0056246401b8021002a1ad437886df121e249c11a813b005a1c7c0618c77107e245c18f82db092e0534486402d8f9213d424b80c3122d008632a80010ca6001c0158919006e00b448f8013003a010c48a88cb0896001449386c50c1a0084405880f0f4a06ac3e28435072a030c48b84970f762edc27a840d049e02f404a83cc806f245453984cd00ae249a015c655005500b60008653000e245400988cb0896001430b802c8057001c46080010ca6245449380370002194c00389150026232c225801d11d62304377809d121a249c015858e805b15a42bf838c805702ac1428ad9150a2d9200ec0010ca6001c48a80131196112c46080050c2e160400e865b00be242c016809d121a19544938bd3064e00ac01bc4c109a219a448b402d8002194c00389150026232c00e865b121602ac460858100be247c002891902320086094860c803b00043298007122a004c465844b1182001430b86b50de21bbc36f890f1232249c09d8c25099a242c332807517aa245c0cf869a8027001c46080050c2e0004329801311d616040108919005a1b7c4938657003900b62c080210fb2195c02f865504e1008637782ce803b0004329891500ea245c26880050c2e2f5448e82b7118213b422286c5032a2c94050824f00d21bc43ec40138002194c00380130b1d005600a805a8027000432980070232001400380010ca62454009824f0ac6185c32b891d00ea2f5405f89168027001c00086530afe19544938657034a00140008653123a1544000865300ea245c48e8265000a185c5ea84d1175228c4406869b153e1b14487850d1231001e00286170002192c00380130946241c00e82af07fe196432b8a090caa1ad44d489db00ea34fc0de8551136e109462d401d8cb2001c000864b11ce26a400e80010c96001c4b7844b0cb619546908d3f164213440b189b6803b001c000864b11ce004c154801d0dfa089200ec0070caa34fc000864b1352112c002861719e2195c32d89db00ea34840de89b701560652009c6570002192c0038659135200744c189db00ea008432d8d210026239c01e810d0126241a010c0010c9601d44db89db088e001435a81d11a7e1ba44e28167098622f200ec0010c96001c2b48581120e276c4c186591352111c1ce801d0f5a28c429b8a32803b00043258075136e1fa432a8d3e803713d43e087bf15d21d3c0d8813d008d001e32c865b003600740168006803b0abc180825d013620f405b4007803600840038699003a001430b86ff12c2258c01b895c804315fc0104037800211142668005164a01c2016c0070d32003c0cd801d000a185c37f80010cae01d45238a611016203c57681ab0f8a00b42bf85810882332c0af863102922bdc24b88f903be26c2016c01d000e1a6400286170dfe003c0cd8a47101a2ccc4058ae903562bb403a8a61003600b4010875702be296425180050c2e0c2c0a480b1162e07aa016c441004301bc0be8309023d006e32b8007005a0014007801d19a6006c01b84cd0d32185c37f819b151e202c0d5810301ce01d40d088cd0946008201bc6990336185c37f81c515da202c32b8a46803700b400e8cd3000e1a6400780050c2e1bc4663808314c2006c04688db126a2534193802b949a2b6200dc69914c20d3c66980050c2e000432586450ca61b14382880b1012203c0d5874b0e9e06c43e2802b179e040c44988af0036218424b813d0f76104432b8a59006e24ec0288048806f1b1456c88e1061e03da016c0070d32007400780050002192c3298877115220ec4ce894b12621b14016834f0de2331c041879f14c2268c56885e7006b) (ReplayFast.packedGroup 6 0x278432e866113b224fc2f280dc80231a9c2ce400f800e001430b8ce90002191432989231a6200c4005800d0e1205b417b81650ebe032c356859c801b00043228005000e34c467486531246002c018816d1882208c4da84950d6a0bdc0b5890502ca270c37289ef098e00343af80cb062e0d9434f825d1016203c0898ae90f8a015457b83ef130214942ce856b0a86178c4ec8af902e624fa006c0070002191400589c319d2194c4918c41104626d426384951a6200c435a800501ae12143a788090d362b442f1859d13c1002e00380010c8a33a432989231a62002c4ab80310dee25b435a82f7000a00e400789e110a622fc325800d188212ac5ad89b503de05b4037852b04c2096c13a8013120a08d400888110e3e0f5400a835301fe0b9a00ac2f704c20c5c12f875f011603a2008c0010c8a194c003892319d2002c4ab8d31001a310425589b500621bdc35a800f13c200e44f78005189e20c41c9825e801b001c67480010c8a194c4918d310016255c01886b505ee001401c89ef001e27842f385a70bae1764006852304c2182c3af82d7062e0724627840b0b3500360038ce90002191432989231a62002c4ab8031107a1bdc35a800f13c200e44f78005001a06cc4068c4f062e097c3af80ed136a20c41c9400d800e33a4698883d01f2000432286531246002c4ab80310d0e17642eb85a70dee25b435a82f7000a00e44f7800f13c2179c42988bf0c9609642cd83170392313c09382d7102226d4400860b0e3e0f54294825d02d609d4482823506a607cc173400b801a00140008645000e194c4918ce91a6200e44f7800f13c2179c27680110a4a14ac2a1800b02d605b44828b5b005a202440688110e9606c4599871f00a200544b686c715a616b45678005046a0004322800710a622fc162835306ae0a4407d81170e55005618086f70d2d004600380010c8a194c4918ce91a6200e44f7883d0022005418b831f064e25b449f86f7028629b200ac0010c8a001c32989231a6205ac4828ce9107a03e42eb8bd90b4e005400280010c8a001c329892319d234c401c89ef001e27842f384ed10a622fc6278809101a1d2c0d88b3300a2007456982350ac60084310401d800e0004322800f13c2194c4918ce91a6200e44f7888b10a622fc325896d0dee20cc01789b48023001c6748d310b4e003400280010c8a194c491803913de003c4f085e70a52150c00580111656241400e8c4f101a2ccc5698022803b001c00086451a62194c4918ce90bae2f6400a4011800219140038d3119d2194c491800b0bae2f6401c89d9017226d400880158d6a01e2008c00719d234c441e85a7000219143298923007227bc00789e114920074404400d800e00043228015136a0014329892319d234c401c89ef001e27842f3888b10a622fc1ec83d707aa00440ad816b120a20744b6831f003e20243a581b100a200a416182c701fa037c0064029800a000432280070ca6248c6748d31007227bc00789e10bce007c40481b100a22034599874b046a0c7c36383d507ae0f64276888b10a622fc0e78599143e187c31082c50ac60b8401f4011800e00043228015136a00a400789e107aa0f64674801116b6001432989231a6200e44f785e71116214c45f8527001600b4404874b0362014401581cf143e2b3c162402d8bce007c627896d0d6a2a0a005c03913de0c7c193896d127e0c04005402b800e33a456782c28053001c0008645001e27840028653124633a4698803913de179c2d3883d0a460074404801f004720744b6401d81f2001c0008645001e27841ea83d707b20014329892319d234c401c89ef0bce222c42988bf0e9e06c4028859b0e1a073c0e6870b143e1cd42698485085e021c05180ad11ca24fc04d8ce4802b001c674801116b6001400086450ca6248c698803913de003c4f085e709da214c45f87d1103a1ad44b6801f101220340d88b3300a200542d3883d0d12148c07c801d120a08d456981e30ac600861ef83f9007d00760008645000e003c3298923000a185c325829b009a122200ac005000219140038653124633a4698803913de003c4f085e7103a25b400f88110e3e20243a5880b0eba0c7c3e886b5023600445ad84ed111622fc1b486951802149c1c482db120a056c4c0806305420b1416182350ac62acc4d381cd06ae0e640784011800219143298007124633a469885d900de004400c89b4802300043228653000e248c67483071a62176400886948027160c1558be28023125400086450ca6001c4918ce91a6201bc183816d009e014c1bf8005007227bc00789e10bce20744b6801f101620243d28aed0e9e0f5400e8905002215ac33b80e904c20224333809108ae10c2008c0010c8a001c48284950ca6248c67483071a6205b402981ef1116214c45f80050c2e0e2c2ca801106ee03a4331893f134e05ec2688a1f0909003e0008645000e194c4918ce91a6200e44f785970b86020c18186b512da003c5f084ab096a2d6c25989b503de05b40378bc10a86004c1468957002a241400ec5830716004466a4015800a08d40008645000e214c45f864f0c960c7c00f8809101a1d2c5998ad30c460f942db87dd0e620b8406d82c48027178c421400f800e00043228ce9060625b432989231a62020c35a803913de001416d82f712ae0c7c00788e50026))) (q (q (ReplayFast.packedGroup 5 0x185c009818d136a349c44588530bca005c00d84010fce1fb426482df15d21f140c08880803700142f28007000219144b6800b1386239409d80770c2e34c467486531246004c0c689b51a4e222c42988bf0035000e41e80028023001c6748d31002220f400ac0071a62000432286531246001430b8ce90016004c006818d0007185c00989b51a4e270c295807300062f64384838915aa19744c084c3117a2762008c0070002191449f800b000a185c6988ce90ca6248c009818d136a25b400689c30612004400a88e500ee00744d3865f1aae1c24349401d8986009200ac2ab04c500460088007000219143298923001a33a418482bd04b500460038ce9000219143298923001a0042009c0570e121f42008c30901360982006c0110cba004433080010c8a001c32989231a6205ac482800513b21544009800b0022015c0c689b519d200344ab89c31116214c45f893f15f21f343ea874f03621dcc33b896d06021b94041869113c2169c41e805107aa0f5c2cd80f90e22073418784c91421004e003801100021914002801313c2179432e89d88027001c674800d002634c2008c00d000e34c4000864519d200144f780110bce0052008c007000219140068ce91a62004400ac9e10027170c03e4011800e000432289ef001a255c00880010c8a001c4f7800b1386222c42988bf0ca6248c6748d31000a185c4b68709063e007c3e88809136a06343a5874f0362131c187859b0f9e0b0a008c005000e0004322800b13861b1400689570ca6248c698816b120a05b4674834f0602003c4da88230d2a175c10d88e5002233843338663127e2764193828500650046003800b0002191432989231a6205b46748301001a0d3c00789b510461a542eb821b00ee239441e80f90b4e00144e186c512ae05ac482888b10a622fc3258ad110162024406880f03561d2c0d88b330f8a01442cd88b1039a260400884a117721c4c3bd82e900260ca40954013800e002c03b8d310a3e00043228653124605b46748823000a185c1fb83fd156e10d40f2843f134d004627a812d09e5003e00280070002191400589c30d8a255c4458853117e192c32984c7006a1a6a006c0071a6200043228653124605940b6800b138633a4002861700620bdc00685c30bae2e544f081fb0c16035c4da818d04ba003c38489ef06ca131c2f38259090a1cf43ed400f800e00043228ce91a6200342e189e10ca6248c018816b120a056c00286e512da08d432e866113b224fc2f2855101b9003600380010c8a056c32989231a6205ac0b68ce900620014005800d12da185c3848905046a003c620810900aa0fbc29285430022) (ReplayFast.packedGroup 4 0x355c0094005800e33a400086450ca6248c001830109aa0024001834f000219143298007124633a4698800513de179c00789b51a3a00640ce4009800e003469885270002191400280071a6233a432989230016270c00680030022062418085d7107a1764689807f0a520e1400489d11aba355c10d88790026005643680308027001400380010c8a2784329892319d2000c65289ef0bce0d3c30b864b001e034c4da40118312278418089810832149c2d385d7107a1764689893f149e24142b1825b1aba355c10d869306ca21e465286b50ebe27bc4ab85e716c5000e0068007000219140058653124633a469880050c2e004c0c680110612000a008c0010c8a194c00389230022002c00286171a6233a4009818d12da349c00689c31116214c14d826104b624140488275053a08d4472807710f204ec00d8957002e31dc1ad8135063a0b7c1708a5b0f2a13e41bf87c3002a2ccc2d38c4b0c49005e0008645000e001430b8d3119d2194c491800b00220034130825b053a21e400d895700ee23940488013031a25b44e187850f121e943e28431004e0dfc4c080171776276200dc03115221c2200bc0071a62003400086450ca6248c6748015107a14a42a180f90b4e0cac4f0896d0016270c008825b053a239409d8077000a0a6c482823504ea)) (q (ReplayFast.packedGroup 2 0x33a40068d31000a175c29580071a6233a400285d70012000432286531246000c180800d0016046c0394005800e33a400086450ca6248c0018301001a002c6988d5d04b60a9c43c800f002a0012007c5c30656061c0394005800600043228653000e248c0068d5d19d20c0412d82a710f234c44f08005107a) (ReplayFast.packedGroup 0 0x86530c8a001c6748923001a000c1808d11000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h37 h58 h106 h123
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u101 := (R u37 Z1852 37)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1097 70),(R u71 Z1993 71),Z2841⟩,⟨⟨Z368,Z3966,Z368,Z368⟩,Z1381,Z2276,(R Z3104 u122 122)⟩,⟨⟨(R u6 Z648 6),Z4043,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1520,Z2466,Z3311⟩,⟨⟨Z905,Z4110,Z905,Z905⟩,Z1707,Z2688,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3906,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1153 71),Z2051,Z2883⟩,⟨⟨Z474,Z3990,Z474,Z474⟩,Z1406,Z2340,(R Z3235 u61 61)⟩,⟨⟨(R u71 Z714 71),Z4059,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1539,Z2583,Z3341⟩,⟨⟨Z949,Z4126,Z949,Z949⟩,Z1760,(R (R Z2750 u101 101) u125 125),Z3707⟩⟩,⟨⟨⟨Z187,Z3923,Z187,Z187⟩,Z1196,(R Z2218 u105 105),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z552,Z4010,Z552,Z552⟩,Z1428,Z2382,Z3270⟩,⟨⟨Z778,Z4075,Z778,Z778⟩,Z1576,(R Z2643 u113 113),Z3403⟩,⟨⟨Z1000,Z4143,Z1000,Z1000⟩,Z1828,Z2783,Z3760⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3941,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1320 u89 89) u122 122),Z2239,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,Z1484,Z2420,Z3292⟩,⟨⟨Z875,Z4092,Z875,Z875⟩,Z1617,Z2665,Z3524⟩,⟨⟨Z1045,Z4159,Z1045,Z1045⟩,(R u37 (R u6 Z1915 6) 37),Z2805,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1103 70),(R u71 Z2004 71),Z2847⟩,⟨⟨(R u65 Z396 65),Z3972,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1386,(R (R (R Z2323 u101 101) u105 105) u125 125),Z3199⟩,⟨⟨(R u70 Z668 70),Z4047,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,Z2473,Z3315⟩,⟨⟨Z916,(R Z4114 u106 106),Z916,Z916⟩,Z1731,Z2692,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1163,Z2061,Z2892⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,Z1414,Z2357,(R u123 Z3243 123)⟩,⟨⟨(R u71 Z726 71),Z4063,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1549,(R (R Z2591 u113 113) u122 122),Z3372⟩,⟨⟨Z973,Z4130,Z973,Z973⟩,Z1773,Z2754,Z3718⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3927,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1204,Z2226,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z570,Z4015,Z570,Z570⟩,Z1456,Z2386,Z3274⟩,⟨⟨Z787,(R Z4079 u106 106),Z787,Z787⟩,Z1584,Z2650,Z3437⟩,⟨⟨Z1004,Z4147,Z1004,Z1004⟩,Z1846,Z2787,Z3764⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3948,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1345 u25 25) u59 59),Z2243,(R u123 Z3050 123)⟩,⟨⟨Z610,Z4031,Z610,Z610⟩,Z1507,Z2433,Z3296⟩,⟨⟨Z884,Z4097,Z884,Z884⟩,Z1631,Z2675,Z3572⟩,⟨⟨(R Z1054 u69 69),Z4163,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u70 Z1944 70),Z2811,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1132,Z2019,Z2856⟩,⟨⟨Z421,Z3976,Z421,Z421⟩,Z1392,(R (R (R Z2327 u101 101) u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4051,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,Z2483,Z3320⟩,⟨⟨Z928,(R Z4118 u106 106),Z928,Z928⟩,(R Z1744 u106 106),Z2696,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1176,(R Z2139 u41 41),Z2903⟩,⟨⟨Z490,Z4000,Z490,Z490⟩,Z1418,Z2365,(R u123 Z3256 123)⟩,⟨⟨(R u71 Z732 71),Z4067,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2604,Z3378⟩,⟨⟨Z978,Z4134,Z978,Z978⟩,Z1797,Z2764,Z3724⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3932,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1213,Z2230,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z577,Z4019,Z577,Z577⟩,(R (R Z1476 u89 89) u125 125),Z2394,Z3278⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4084,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1595,Z2654,Z3470⟩,⟨⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1850,Z2792,Z3789⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3956,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1365,Z2266,(R u123 Z3083 123)⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,Z1511,Z2453,Z3303⟩,⟨⟨Z894,Z4101,Z894,Z894⟩,Z1637,Z2679,Z3578⟩,⟨⟨(R u6 Z1060 6),Z4167,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u70 Z1950 70),Z2817,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3902,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1146 71),Z2028,Z2869⟩,⟨⟨Z453,Z3984,Z453,Z453⟩,Z1402,Z2331,Z3211⟩,⟨⟨(R u7 Z691 7),Z4055,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1535,Z2487,Z3333⟩,⟨⟨Z939,(R Z4122 u106 106),Z939,Z939⟩,Z1751,(R u37 Z2710 37),Z3656⟩⟩,⟨⟨⟨Z141,(R Z3918 u106 106),Z141,Z141⟩,Z1190,(R (R Z2194 u41 41) u59 59),Z2908⟩,⟨⟨Z526,Z4004,Z526,Z526⟩,Z1422,(R Z2377 u106 106),Z3266⟩,⟨⟨Z755,Z4071,Z755,Z755⟩,Z1571,(R Z2619 u59 59),Z3385⟩,⟨⟨Z994,Z4139,Z994,Z994⟩,Z1820,Z2779,Z3749⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1312,Z2234,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z583,Z4023,Z583,Z583⟩,(R (R Z1480 u89 89) u125 125),Z2410,Z3282⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4088,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1612,Z2658,Z3508⟩,⟨⟨Z1037,Z4155,Z1037,Z1037⟩,(R u37 Z1869 37),Z2797,Z3806⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3960,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1377,(R Z2270 u106 106),(R u123 Z3087 123)⟩,⟨⟨Z633,Z4039,Z633,Z633⟩,Z1516,Z2461,Z3307⟩,⟨⟨Z899,Z4106,Z899,Z899⟩,(R u37 (R u1 Z1653 1) 37),Z2684,Z3596⟩,⟨(R u70 Z1089 70),(R u37 (R u7 Z1962 7) 37),Z2835,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1099 70),(R u71 Z1994 71),Z2843⟩,⟨⟨(R u1 Z370 1),Z3967,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1382,(R u37 Z2285 37),Z3158⟩,⟨⟨(R u70 Z661 70),Z4044,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2468,Z3312⟩,⟨⟨Z907,Z4111,Z907,Z907⟩,Z1720,Z2689,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3907,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1155 71),Z2054,Z2884⟩,⟨⟨Z475,Z3992,Z475,Z475⟩,Z1408,Z2341,(R Z3236 u59 59)⟩,⟨⟨(R u71 Z720 71),Z4060,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1540,Z2586,Z3351⟩,⟨⟨Z950,Z4127,Z950,Z950⟩,Z1763,(R (R (R Z2751 u101 101) u113 113) u125 125),Z3708⟩⟩,⟨⟨⟨Z188,Z3924,Z188,Z188⟩,Z1198,Z2223,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z564,Z4011,Z564,Z564⟩,(R (R Z1450 u25 25) u61 61),Z2383,Z3271⟩,⟨⟨Z781,Z4076,Z781,Z781⟩,Z1581,Z2647,Z3405⟩,⟨⟨Z1001,Z4144,Z1001,Z1001⟩,Z1836,Z2784,Z3761⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3942,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1321 u122 122),Z2240,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1485,Z2421,Z3293⟩,⟨⟨Z878,Z4094,Z878,Z878⟩,Z1619,Z2666,Z3543⟩,⟨⟨Z1048,Z4160,Z1048,Z1048⟩,(R u6 Z1920 6),Z2806,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1105,(R Z2005 u101 101),Z2853⟩,⟨⟨(R u65 Z399 65),Z3973,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1387,(R (R Z2324 u101 101) u105 105),Z3200⟩,⟨⟨(R u70 Z670 70),Z4048,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1528,Z2476,Z3317⟩,⟨⟨Z919,(R Z4115 u106 106),Z919,Z919⟩,(R Z1741 u106 106),Z2693,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1168,Z2062,Z2896⟩,⟨⟨Z484,Z3996,Z484,Z484⟩,Z1415,Z2358,(R u123 Z3244 123)⟩,⟨⟨(R u71 Z727 71),Z4064,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1550,(R (R Z2592 u113 113) u122 122),Z3373⟩,⟨⟨Z975,Z4131,Z975,Z975⟩,Z1775,Z2755,Z3719⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3928,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1207,Z2227,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,Z1457,Z2387,Z3275⟩,⟨⟨Z789,Z4080,Z789,Z789⟩,Z1585,Z2651,Z3439⟩,⟨⟨Z1013,Z4148,Z1013,Z1013⟩,Z1847,Z2788,Z3784⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3950,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1346 u25 25) u59 59),Z2255,Z3052⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,Z1508,Z2434,Z3297⟩,⟨⟨Z886,Z4098,Z886,Z886⟩,Z1634,Z2676,Z3574⟩,⟨⟨(R Z1055 u69 69),Z4164,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u70 Z1946 70),Z2812,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),Z2022,Z2857⟩,⟨⟨Z434,Z3978,Z434,Z434⟩,Z1393,(R (R (R Z2328 u101 101) u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z677 70),(R Z4052 u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1532,Z2484,Z3321⟩,⟨⟨Z931,(R Z4119 u106 106),Z931,Z931⟩,(R Z1745 u106 106),Z2697,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1178,Z2170,Z2904⟩,⟨⟨Z493,Z4001,Z493,Z493⟩,Z1419,Z2369,(R Z3261 u125 125)⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,Z1563,(R (R Z2615 u49 49) u59 59),Z3380⟩,⟨⟨Z982,Z4136,Z982,Z982⟩,Z1798,Z2765,Z3735⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3933,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1214,Z2231,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z578,Z4020,Z578,Z578⟩,(R (R Z1477 u89 89) u125 125),Z2398,Z3279⟩,⟨⟨(R u65 Z821 65),Z4085,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1609,Z2655,Z3472⟩,⟨⟨Z1032,Z4152,Z1032,Z1032⟩,Z1851,Z2793,Z3791⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3957 u106 106),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1369 u89 89),Z2267,(R u123 Z3084 123)⟩,⟨⟨Z625,Z4036,Z625,Z625⟩,Z1512,Z2456,Z3304⟩,⟨⟨Z896,(R Z4102 u106 106),Z896,Z896⟩,Z1638,Z2680,Z3579⟩,⟨(R u6 Z1065 6),(R u70 Z1951 70),Z2819,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3903,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1148 71),Z2033,Z2872⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,Z1403,Z2332,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u7 Z694 7),Z4056,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1536,Z2541,Z3335⟩,⟨⟨Z945,Z4123,Z945,Z945⟩,Z1752,(R (R Z2722 u49 49) u61 61),Z3658⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,Z1191,(R Z2195 u59 59),Z2909⟩,⟨⟨Z527,Z4006,Z527,Z527⟩,Z1423,(R Z2378 u106 106),Z3267⟩,⟨⟨Z758,Z4072,Z758,Z758⟩,Z1572,(R (R Z2620 u49 49) u59 59),Z3386⟩,⟨⟨Z996,Z4140,Z996,Z996⟩,Z1823,Z2780,Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1317 u89 89) u122 122),Z2235,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,Z1481,Z2411,Z3283⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,Z1613,Z2660,Z3509⟩,⟨⟨Z1039,Z4156,Z1039,Z1039⟩,(R u37 (R Z1874 u5 5) 37),Z2802,Z3808⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3962,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1378,(R Z2271 u106 106),(R u123 Z3088 123)⟩,⟨⟨(R u6 Z635 6),Z4040,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1517,Z2463,Z3308⟩,⟨⟨Z900,Z4107,Z900,Z900⟩,(R u65 Z1670 65),Z2685,Z3602⟩,⟨(R u70 Z1091 70),(R u7 Z1965 7),Z2836,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1100 70),(R u71 Z2002 71),Z2844⟩,⟨⟨(R u1 Z379 1),Z3968,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1383,(R (R Z2299 u41 41) u61 61),(R u58 Z3175 58)⟩,⟨⟨(R u70 Z664 70),Z4045,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2469,Z3313⟩,⟨⟨Z911,Z4112,Z911,Z911⟩,Z1722,Z2690,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3908,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1156 71),Z2059,Z2885⟩,⟨⟨Z477,(R Z3993 u106 106),Z477,Z477⟩,Z1412,Z2342,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1541,(R (R Z2588 u113 113) u122 122),Z3352⟩,⟨⟨Z951,Z4128,Z951,Z951⟩,Z1768,(R (R (R Z2752 u101 101) u113 113) u125 125),Z3710⟩⟩,⟨⟨⟨Z189,Z3925,Z189,Z189⟩,Z1200,Z2224,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z565,Z4012,Z565,Z565⟩,(R (R Z1451 u25 25) u61 61),Z2384,Z3272⟩,⟨⟨Z784,Z4077,Z784,Z784⟩,Z1582,Z2648,Z3432⟩,⟨⟨Z1002,Z4145,Z1002,Z1002⟩,Z1837,Z2785,Z3762⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1322,Z2241,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z607,Z4029,Z607,Z607⟩,Z1487,Z2422,Z3294⟩,⟨⟨Z880,Z4095,Z880,Z880⟩,Z1620,Z2667,Z3545⟩,⟨⟨(R Z1051 u69 69),Z4161,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1921 6),Z2807,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1110,Z2011,Z2854⟩,⟨⟨(R u65 Z405 65),Z3974,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1388,(R (R Z2325 u105 105) u125 125),Z3204⟩,⟨⟨(R u70 Z673 70),Z4049,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1529,Z2479,Z3318⟩,⟨⟨Z925,(R Z4116 u106 106),Z925,Z925⟩,Z1742,Z2694,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3912,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1170,Z2063,Z2900⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,Z1416,Z2359,Z3246⟩,⟨⟨(R u71 Z729 71),Z4065,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,(R Z2593 u122 122),Z3375⟩,⟨⟨Z976,Z4132,Z976,Z976⟩,Z1778,Z2756,Z3721⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3930,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1210,Z2228,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,Z1462,Z2388,Z3276⟩,⟨⟨Z790,Z4082,Z790,Z790⟩,Z1586,Z2652,Z3445⟩,⟨⟨Z1019,Z4149,Z1019,Z1019⟩,Z1848,Z2790,Z3786⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3952,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1347 u59 59),Z2257,(R u58 Z3066 58)⟩,⟨⟨Z616,Z4033,Z616,Z616⟩,Z1509,Z2435,Z3301⟩,⟨⟨Z889,Z4099,Z889,Z889⟩,Z1635,Z2677,Z3575⟩,⟨⟨(R Z1056 u69 69),Z4165,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u70 Z1947 70),Z2813,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1142 71),Z2023,Z2858⟩,⟨⟨Z437,Z3980,Z437,Z437⟩,Z1394,Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4053,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1533,Z2485,Z3328⟩,⟨⟨Z935,(R Z4120 u106 106),Z935,Z935⟩,Z1746,Z2698,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3916,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1181,(R (R Z2191 u41 41) u59 59),Z2906⟩,⟨⟨Z501,Z4002,Z501,Z501⟩,Z1420,Z2371,Z3264⟩,⟨⟨Z746,Z4069,Z746,Z746⟩,Z1564,(R (R Z2616 u49 49) u59 59),Z3382⟩,⟨⟨Z987,Z4137,Z987,Z987⟩,Z1799,Z2766,Z3737⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3934,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1215,Z2232,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z579,(R Z4021 u106 106),Z579,Z579⟩,(R Z1478 u125 125),Z2399,Z3280⟩,⟨⟨(R u65 Z824 65),Z4086,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1610,Z2656,Z3479⟩,⟨⟨Z1034,Z4153,Z1034,Z1034⟩,(R u37 Z1860 37),Z2794,Z3792⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3958 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1375,Z2268,(R u123 Z3085 123)⟩,⟨⟨(R Z627 u69 69),(R Z4037 u106 106),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2458,Z3305⟩,⟨⟨Z897,Z4103,Z897,Z897⟩,Z1639,Z2681,Z3591⟩,⟨(R u6 Z1073 6),(R Z1952 u101 101),Z2823,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3904,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1150 71),Z2045,Z2880⟩,⟨⟨(R Z469 u106 106),Z3987,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1404,Z2333,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u7 Z697 7),Z4057,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1537,Z2579,Z3337⟩,⟨⟨Z947,Z4124,Z947,Z947⟩,Z1754,(R (R (R Z2747 u101 101) u113 113) u125 125),Z3670⟩⟩,⟨⟨⟨Z162,Z3920,Z162,Z162⟩,Z1193,(R (R Z2196 u41 41) u59 59),Z2910⟩,⟨⟨Z528,Z4008,Z528,Z528⟩,Z1426,(R Z2380 u106 106),Z3268⟩,⟨⟨Z760,Z4073,Z760,Z760⟩,Z1573,(R u123 Z2629 123),Z3388⟩,⟨⟨Z998,Z4141,Z998,Z998⟩,Z1824,Z2781,Z3758⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1318 u89 89) u122 122),Z2236,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z592,Z4025,Z592,Z592⟩,Z1482,Z2412,Z3284⟩,⟨⟨Z872,Z4090,Z872,Z872⟩,Z1614,Z2661,Z3510⟩,⟨⟨Z1041,Z4157,Z1041,Z1041⟩,Z1905,Z2803,Z3816⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3964,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1379,(R Z2272 u106 106),Z3096⟩,⟨⟨(R u6 Z641 6),Z4041,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1518,Z2464,Z3309⟩,⟨⟨Z902,Z4108,Z902,Z902⟩,(R (R (R Z1687 u101 101) u105 105) u113 113),Z2686,Z3603⟩,⟨(R u70 Z1093 70),(R u37 (R u7 Z1971 7) 37),Z2838,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1102 70),(R u71 Z2003 71),Z2846⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3970,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1384,Z2306,Z3198⟩,⟨⟨(R u70 Z667 70),Z4046,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,Z2472,Z3314⟩,⟨⟨Z913,(R Z4113 u106 106),Z913,Z913⟩,Z1725,Z2691,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3909,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1158,Z2060,Z2890⟩,⟨⟨Z480,(R Z3994 u106 106),Z480,Z480⟩,Z1413,Z2354,(R u123 Z3242 123)⟩,⟨⟨(R u71 Z723 71),Z4062,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,(R (R Z2589 u113 113) u122 122),Z3353⟩,⟨⟨Z957,Z4129,Z957,Z957⟩,Z1769,Z2753,Z3716⟩⟩,⟨⟨⟨Z190,Z3926,Z190,Z190⟩,Z1202,Z2225,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z569,Z4014,Z569,Z569⟩,(R (R Z1454 u25 25) u61 61),Z2385,Z3273⟩,⟨⟨Z786,Z4078,Z786,Z786⟩,Z1583,Z2649,Z3433⟩,⟨⟨Z1003,Z4146,Z1003,Z1003⟩,Z1839,Z2786,Z3763⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3946,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1344 u25 25) u59 59),Z2242,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z609,Z4030,Z609,Z609⟩,Z1506,Z2424,Z3295⟩,⟨⟨Z882,Z4096,Z882,Z882⟩,Z1622,Z2674,Z3546⟩,⟨⟨(R Z1053 u69 69),Z4162,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1924 6),Z2808,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),Z2016,Z2855⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3975,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1390,(R (R Z2326 u101 101) u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4050,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1530,Z2482,Z3319⟩,⟨⟨Z926,(R Z4117 u106 106),Z926,Z926⟩,(R Z1743 u106 106),Z2695,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3913,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1172,(R u58 Z2136 58),Z2902⟩,⟨⟨Z487,Z3999,Z487,Z487⟩,Z1417,Z2363,Z3247⟩,⟨⟨(R u71 Z730 71),(R Z4066 u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1561,Z2594,Z3376⟩,⟨⟨Z977,Z4133,Z977,Z977⟩,Z1780,Z2757,Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3931,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1212,Z2229,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,Z1468,Z2389,Z3277⟩,⟨⟨(R u1 Z804 1),Z4083,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1587,Z2653,Z3467⟩,⟨⟨Z1022,Z4150,Z1022,Z1022⟩,Z1849,Z2791,Z3787⟩⟩,⟨⟨⟨Z315,Z3954,Z315,Z315⟩,(R u123 Z1355 123),Z2258,(R Z3077 u59 59)⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,Z1510,Z2446,Z3302⟩,⟨⟨Z892,Z4100,Z892,Z892⟩,Z1636,Z2678,Z3577⟩,⟨⟨Z1057,Z4166,Z1057,Z1057⟩,(R u70 Z1949 70),Z2814,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,(R u71 Z1144 71),Z2025,Z2859⟩,⟨⟨Z450,Z3982,Z450,Z450⟩,Z1395,Z2330,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z688 7),Z4054,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2486,Z3331⟩,⟨⟨Z937,(R Z4121 u106 106),Z937,Z937⟩,Z1749,Z2700,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3917 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1184,(R (R Z2193 u41 41) u59 59),Z2907⟩,⟨⟨Z525,Z4003,Z525,Z525⟩,Z1421,(R Z2376 u106 106),Z3265⟩,⟨⟨Z749,Z4070,Z749,Z749⟩,Z1565,(R (R Z2618 u49 49) u59 59),Z3384⟩,⟨⟨Z988,Z4138,Z988,Z988⟩,Z1804,Z2778,Z3739⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3935,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1269,Z2233,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z580,Z4022,Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),Z2409,Z3281⟩,⟨⟨(R u65 Z830 65),Z4087,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1611,Z2657,Z3501⟩,⟨⟨Z1035,Z4154,Z1035,Z1035⟩,(R u37 Z1866 37),Z2796,Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3959,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1376,Z2269,(R u123 Z3086 123)⟩,⟨⟨(R Z628 u69 69),Z4038,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1514,Z2460,Z3306⟩,⟨⟨Z898,Z4105,Z898,Z898⟩,Z1640,Z2683,Z3593⟩,⟨(R u70 Z1086 70),Z1958,Z2833,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3905,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1152 71),Z2048,Z2881⟩,⟨⟨(R Z472 u106 106),Z3988,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1405,Z2335,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z709,Z4058,Z709,Z709⟩,Z1538,Z2580,Z3339⟩,⟨⟨Z948,Z4125,Z948,Z948⟩,Z1757,(R (R Z2748 u113 113) u125 125),Z3696⟩⟩,⟨⟨⟨Z163,Z3922,Z163,Z163⟩,Z1194,(R u123 Z2202 123),Z2911⟩,⟨⟨Z550,Z4009,Z550,Z550⟩,Z1427,(R Z2381 u106 106),Z3269⟩,⟨⟨Z761,Z4074,Z761,Z761⟩,Z1575,(R u123 Z2638 123),Z3390⟩,⟨⟨Z999,Z4142,Z999,Z999⟩,Z1825,Z2782,Z3759⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1319 u89 89) u122 122),Z2237,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z596,Z4026,Z596,Z596⟩,Z1483,Z2419,Z3291⟩,⟨⟨Z873,(R Z4091 u106 106),Z873,Z873⟩,Z1616,Z2664,Z3512⟩,⟨⟨Z1043,Z4158,Z1043,Z1043⟩,(R u37 (R u6 Z1909 6) 37),Z2804,Z3817⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3965,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1380,(R Z2275 u106 106),Z3098⟩,⟨⟨(R u6 Z647 6),Z4042,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1519,Z2465,Z3310⟩,⟨⟨Z903,Z4109,Z903,Z903⟩,Z1693,Z2687,Z3613⟩,⟨(R u70 Z1095 70),(R u7 Z1978 7),Z2839,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
