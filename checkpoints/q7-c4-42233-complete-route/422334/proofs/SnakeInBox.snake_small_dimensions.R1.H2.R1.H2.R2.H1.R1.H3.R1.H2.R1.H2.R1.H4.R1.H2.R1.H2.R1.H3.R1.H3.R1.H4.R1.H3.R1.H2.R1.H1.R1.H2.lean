import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s1472752 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (lf 1053944579064430763) (lf 954875284611965122) (lf 811043)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 14832378013) (lf 3424627) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550665770) (lf 121510330671253) (lf 111225898279995991998988336)) (node (node (lf 10773132750418941878306) (lf 125356808634426) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 516143) (lf 121510733455565) (lf 68726792364093))) (node (node (node (lf 147339658756124) (lf 3277079) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 99135754527523827993837576) (lf 129757943210180)) (node (node (lf 84628054252200188107194376) (lf 3244363) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 417811) (lf 14966989007) (lf 68726792429645)) (node (node (lf 12819112095) (lf 3383707) (lf 12819112095) (lf 12819112095)) (lf 68723839311931) (lf 14564368537) (lf 132506789224625)) (node (node (lf 1026919682631073957) (lf 123158724870216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 96718788228421268019740704) (lf 9298154428528259072156) (lf 8657952831))) (node (node (node (lf 3422724115) (lf 3227941) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 58829040083011) (lf 7047258185)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 103366241058964) (lf 12396644407632502292552) (lf 139104396091597)) (node (node (lf 123705863954589) (lf 128653061865496) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187765) (lf 122610379350219) (lf 811059)) (node (node (lf 57728185999397) (lf 1966192) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933595545760) (lf 53332689952801) (lf 70926889525345))) (node (node (node (lf 10182836931263069331474) (lf 3375413) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 26941189365801) (lf 1053955576194228418) (lf 132506789159081)) (node (node (lf 1286173) (lf 3506535) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 5704933395) (lf 7584210991)) (node (node (lf 6644097059) (lf 105565196386356) (lf 6644097059) (lf 6644097059)) (lf 7084401006900703232156) (lf 68725718605909) (lf 17248886969)) (node (node (lf 58827831894059) (lf 138554572243056) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 141302345474257) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 1026937276964864197) (lf 59930162520133)) (node (node (lf 87421443301523) (lf 3408193) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607913) (lf 15906611405) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 120960574849172) (lf 132507192107217)) (node (node (lf 125905424130211) (lf 109964048269376) (lf 125905424130211) (lf 125905424130211)) (lf 105565935583406) (lf 139103053766813) (lf 114852675792889672121417788))) (node (node (node (lf 13691617436) (lf 3490073) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 119307817394325) (lf 3375445) (lf 119307817394325) (lf 119307817394325)) (lf 93089501971846011145191444) (lf 16040714443) (lf 132507057873125)) (node (node (lf 14966579355) (lf 3506559) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 14564270233) (lf 8892402629997261095088)) (node (node (lf 3154452519) (lf 138551887888456) (lf 3154452519) (lf 3154452519)) (lf 141300197744829) (lf 6510338127) (lf 1720445434587889726))) (node (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 12175256455500821782594) (lf 7047028777)) (node (node (lf 102815008792731) (lf 3440993) (lf 102815008792731) (lf 102815008792731)) (lf 1396146674166186006) (lf 132505178595529) (lf 9298240007368016167116)) (node (node (lf 106113677893785) (lf 102265856147496) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 122060556427466) (lf 8389566549)) (node (node (lf 89464347826477860678565896) (lf 128657491050586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4765294659) (lf 106390194929471084095471648) (lf 17249050865))) (node (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 6241755211) (lf 59930565173323)) (node (node (lf 2214830101) (lf 3441003) (lf 2214830101) (lf 2214830101)) (lf 12953526453) (lf 48933972369429) (lf 909359)) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 53332555767885) (lf 1024123)) (node (lf 10994736881380318609451) (lf 11953868503918762827842) (lf 9445746397716005191888) (lf 3260675)))) (node (node (node (node (lf 145138219417609) (lf 3260687) (lf 145138219417609) (lf 145138219417609)) (lf 4094042157) (lf 1468216364308684866) (lf 107598382910851810972958756)) (node (node (lf 10604437650) (lf 3547567) (lf 10604437650) (lf 10604437650)) (lf 1080969475564880040) (lf 6376005711) (lf 68726792478821)) (node (node (lf 6375612447) (lf 3375485) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 53332287332377) (lf 141303419363537)) (node (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 139103322218701) (lf 141304224522429))) (node (node (node (lf 148439304618014) (lf 3244315) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 119311039013001) (lf 6644359207)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93091568025196665124454420) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 8191210140627843104918) (lf 102264782405656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 52233044189211) (lf 1007733)) (node (node (lf 96218610196643) (lf 125358553464916) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744817) (lf 12913153249393756454942) (lf 1720442135247568958))) (node (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 132506252353741) (lf 9298226494919463764140)) (node (node (lf 864779649745649816) (lf 1376296) (lf 864779649745649816) (lf 864779649745649816)) (lf 139100906021021) (lf 120960977551514) (lf 7852433461)) (node (node (lf 6789194545579406164104) (lf 128657893703776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 141302345490653) (lf 141304224686273))) (node (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (lf 11215908654132681343016) (lf 6241755205) (lf 109412288176133265261609002)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 102762974726248130400632900) (lf 131957436268718)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 68725987057693) (lf 1007723)) (node (lf 129204227498147) (lf 125907571876035) (lf 9445746397715736690848) (lf 3449251)))) (node (node (node (node (lf 11275534473) (lf 3227925) (lf 11275534473) (lf 11275534473)) (lf 7315365933) (lf 13826056386) (lf 130307766132933)) (node (node (lf 48929945346069) (lf 3342663) (lf 48929945346069) (lf 48929945346069)) (lf 3557187619) (lf 6375989319) (lf 62129722662989)) (node (node (lf 6375596055) (lf 3473789) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 15101272277) (lf 141303419347153)) (node (node (lf 810742502202319010) (lf 138551351017536) (lf 810742502202319010) (lf 810742502202319010)) (lf 35737953509409) (lf 9298167940976811344076) (lf 140754468700348))) (node (node (node (lf 13825851550) (lf 3277089) (lf 13825851550) (lf 13825851550)) (lf 4228259887) (lf 8560262138234951729288) (lf 1612349146718060582)) (node (node (lf 7969822190145161560200) (lf 3391835) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 53330676293661) (lf 1245208) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 104576584825608357357961290) (lf 1007715)) (node (node (lf 1384489) (lf 1785946) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 122610177917086) (lf 8658067521))) (node (node (node (lf 29139004497941) (lf 3522861) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 120410416439491) (lf 15638241481)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 4362543129) (lf 1080987069898670284) (lf 7584211051)) (node (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 53332555817037) (lf 1908953)) (node (node (lf 8560118009301034123400) (lf 131956697071716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 141302345490641) (lf 17248821441))) (node (node (node (lf 954848893111279762) (lf 3391803) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751783085) (lf 13758980293) (lf 130307900137643)) (node (node (lf 12684861595) (lf 3457393) (lf 12684861595) (lf 12684861595)) (lf 864792845361676440) (lf 102762974726246480931749908) (lf 62129856913489)) (node (node (lf 29140078370853) (lf 116560715481146) (lf 29140078370853) (lf 29140078370853)) (lf 4362592287) (lf 123709890978005) (lf 8255266875)) (node (lf 129205167055019) (lf 117111747322053) (lf 6778806339) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (lf 1053944578930204834) (lf 1026932878649893058) (lf 7181459523)) (node (node (lf 1677910035) (lf 3309885) (lf 1677910035) (lf 1677910035)) (lf 106114751766697) (lf 15906513101) (lf 129758144315562)) (node (node (lf 12684861589) (lf 3473779) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665754) (lf 120960776315076) (lf 111225898279995991730552880)) (node (node (lf 10773348923201055662114) (lf 128655343566906) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 516127) (lf 139103053766869) (lf 114852675792889672658419804))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 99135754527527676485861384) (lf 129757943210148)) (node (node (lf 84122774184073) (lf 3342667) (lf 84122774184073) (lf 84122774184073)) (lf 3959840787) (lf 16040730831) (lf 68726792429613)) (node (node (lf 14966595743) (lf 3408255) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 15101272265) (lf 141303419117745)) (node (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 96718788228420168508112928) (lf 9298167940976408625308) (lf 8657821759))) (node (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 58829979623499) (lf 7047258153)) (node (node (lf 10404224882845128286226) (lf 3342687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 12396716465226540220488) (lf 139104396091565)) (node (node (lf 106113677910169) (lf 131951596797976) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 122610379350171) (lf 679987)) (node (node (lf 89464347826477860678582308) (lf 2064508) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595480224) (lf 53332555735073) (lf 70926889525313))) (node (node (node (lf 10182981046451145187346) (lf 3391797) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 35737416622121) (lf 1679437) (lf 15638012073)) (node (node (lf 2214830107) (lf 3539303) (lf 2214830107) (lf 2214830107)) (lf 35737953443865) (lf 6107586627) (lf 909419)) (node (node (lf 3422904355) (lf 109963242962996) (lf 3422904355) (lf 3422904355)) (lf 9298023808194401697964) (lf 51133398294557) (lf 17248755897)) (node (lf 58827831861283) (lf 55530505183301) (lf 123709890896033) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (lf 4094009387) (lf 1630279) (lf 59930162520101)) (node (node (lf 86871620378770) (lf 3440961) (lf 86871620378770) (lf 86871620378770)) (lf 864788446912544936) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 2214846491) (lf 3449251) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 99517413499043) (lf 116561118134336) (lf 99517413499043) (lf 99517413499043)) (lf 105565935583390) (lf 123709890928845) (lf 114852565098911132447113276))) (node (node (node (lf 385055) (lf 3522841) (lf 385055) (lf 385055)) (lf 12684992677) (lf 114912455598217) (lf 7047241767)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (lf 93091568025198314593337380) (lf 14966972615) (lf 139104396091627)) (node (node (lf 12819095703) (lf 3539327) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 1008925627771322520) (lf 9445818464107209818288)) (node (node (lf 335911) (lf 1736788) (lf 335911) (lf 335911)) (lf 106115691389089) (lf 6510338079) (lf 1720445434587758654))) (node (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 12175328513094859710530) (lf 62129454227529)) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103722518) (lf 132506252353743) (lf 9298240007368016167084)) (node (node (lf 123705863938201) (lf 105564391079976) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 999920078253801626) (lf 8389566517)) (node (node (lf 128104447402149) (lf 131956025983066) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 106390194929471083827036192) (lf 17249050849))) (node (node (node (lf 117108525670547) (lf 3522869) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 7315497035) (lf 59930565173291)) (node (node (lf 4093911069) (lf 3457387) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 51132995624981) (lf 132507192090831)) (node (node (lf 11476967587) (lf 123157382692916) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 68725987057749) (lf 8389615723)) (node (lf 102816082665643) (lf 11953940561512800755778) (lf 8302034753247350751392) (lf 3326211)))) (node (node (node (node (lf 145140366901257) (lf 3293455) (lf 145140366901257) (lf 145140366901257)) (lf 7315267629) (lf 113812943986883) (lf 107598678058756990325784612)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (lf 1080969475564863656) (lf 7449747535) (lf 68726792478797)) (node (node (lf 2080595991) (lf 3391869) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 48933972287513) (lf 141303419347177)) (node (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260913) (lf 139103322218653) (lf 139104127525053))) (node (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 8560262142083443769540) (lf 1612349146718289990)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93091568025198314593222676) (lf 1712209) (lf 130307900350669)) (node (node (lf 1318945) (lf 105563317338136) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 51133398278171) (lf 958563)) (node (node (lf 11275657378) (lf 128657088397396) (lf 11275657378) (lf 11275657378)) (lf 106115557171377) (lf 123710025195727) (lf 2105473))) (node (node (node (lf 29138736029715) (lf 3244331) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 120410282221763) (lf 16175145189)) (node (node (lf 102815008776339) (lf 3424613) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 132506252353737) (lf 9298240007367613317292)) (node (node (lf 1008894837821505688) (lf 119858042454056) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557138605) (lf 122060489179290) (lf 2105577)) (node (node (lf 8560118009301034123428) (lf 131956428636256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 123710025212065) (lf 141304224555201))) (node (node (node (lf 117110136316053) (lf 3473719) (lf 117110136316053) (lf 117110136316053)) (lf 11216124826914795126824) (lf 7315497029) (lf 109412288176132714901618730)) (node (node (lf 6241624093) (lf 3375473) (lf 6241624093) (lf 6241624093)) (lf 12953526441) (lf 102762089264516544363790356) (lf 131957436039342)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 68725718556749) (lf 1007707)) (node (lf 129205167038635) (lf 117111747289283) (lf 9445746396616225063072) (lf 3482023)))) (node (node (node (node (lf 13423018121) (lf 3277077) (lf 13423018121) (lf 13423018121)) (lf 90673421238059478307651620) (lf 44535120453701) (lf 130307766132901)) (node (node (lf 84628054252200188107210772) (lf 3424585) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3557187603) (lf 7449731143) (lf 62129722662957)) (node (node (lf 6375858207) (lf 3506557) (lf 6375858207) (lf 6375858207)) (lf 35738222026805) (lf 123709622493337) (lf 132507057660081)) (node (node (lf 1026915284316102818) (lf 116561655005256) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 96718788228421268288241712) (lf 8265136760400524181660) (lf 139104060407996))) (node (node (node (lf 1204243) (lf 3391779) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 8560262142083443769480) (lf 1612349146315407398)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (lf 103366442524836) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 53330676293657) (lf 119856968712216) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 104576584825608357357961242) (lf 1007699)) (node (node (lf 26940786663461) (lf 1835104) (lf 26940786663461) (lf 26940786663461)) (lf 106115288670369) (lf 1843297) (lf 8657969249))) (node (node (node (lf 46731190542357) (lf 3178801) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 129207314800843) (lf 15638241449)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 1080987069898653896) (lf 925807)) (node (node (lf 2617548835) (lf 131952670539816) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 68725987057755) (lf 1908921)) (node (node (lf 8560118009301034107016) (lf 138553766936676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 123710025113761) (lf 141303419248833))) (node (node (node (lf 954862087250813074) (lf 3440955) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030849709) (lf 14832738507) (lf 131407411765419)) (node (node (lf 14832345243) (lf 3482023) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 102762974726248130400518164) (lf 62129722499121)) (node (node (lf 55528357437477) (lf 1523770) (lf 55528357437477) (lf 55528357437477)) (lf 516155) (lf 123709890977997) (lf 8255135803)) (node (lf 129205167022243) (lf 125907840344261) (lf 6778806307) (lf 3178761))))) (node (node (node (node (node (lf 141841429446674) (lf 3260685) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064422562) (lf 1026937276696404162) (lf 7181459491)) (node (node (lf 2080579607) (lf 3350935) (lf 2080579607) (lf 2080579607)) (lf 132503030833321) (lf 14832738501) (lf 130857655943338)) (node (node (lf 14832345237) (lf 3506547) (lf 14832345237) (lf 14832345237)) (lf 94905178115550791936065562) (lf 120960776315028) (lf 132507192107241)) (node (node (lf 95119098552483) (lf 131953878499386) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 121510733455517) (lf 114852675792889672658419772))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 128106595147973) (lf 127558718357668)) (node (node (lf 101715094462613) (lf 3178833) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 13893198023) (lf 110016382146554406048989228)) (node (node (lf 10671579287) (lf 3441023) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 123709622395033) (lf 9445818464107210014928)) (node (node (lf 2751782947) (lf 128656283091016) (lf 2751782947) (lf 2751782947)) (lf 106115691421881) (lf 1826911) (lf 7449862207))) (node (node (node (lf 5570224147) (lf 3375401) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 58829979639883) (lf 7584161865)) (node (node (lf 10404368998033204142098) (lf 3375457) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973103820838) (lf 132505178595533) (lf 139104127590605)) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 121510733373595) (lf 13651140117477859147826)) (node (node (lf 89464347826474012186542088) (lf 123159932829786) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933327044768) (lf 106390194929471084095537232) (lf 70926889394241))) (node (node (node (lf 99516071190675) (lf 3424565) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 5436448843) (lf 1080992018976014504)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 6107586579) (lf 7449960495)) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401697948) (lf 68725718605901) (lf 15638143161)) (node (lf 10994520702001000833058) (lf 55531042054213) (lf 123709622460577) (lf 3219847)))) (node (node (node (node (lf 13020446866) (lf 3211535) (lf 13020446866) (lf 13020446866)) (lf 7315234859) (lf 4899528771) (lf 107598678076773038304280644)) (node (node (lf 10201784466) (lf 3473729) (lf 10201784466) (lf 10201784466)) (lf 1080961229026328744) (lf 5436465227) (lf 62129722712141)) (node (node (lf 2214846487) (lf 3187075) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 1777753) (lf 132507192074449)) (node (node (lf 125905692565667) (lf 1572928) (lf 125905692565667) (lf 125905692565667)) (lf 105565935485086) (lf 139103322218709) (lf 114852675792886373586534460))) (node (node (node (lf 647199) (lf 3162395) (lf 647199) (lf 647199)) (lf 15906218149) (lf 128107668906181) (lf 7449944103)) (node (node (lf 119309428007061) (lf 3424597) (lf 119309428007061) (lf 119309428007061)) (lf 93091568025198314593337364) (lf 16040714439) (lf 132507057873101)) (node (node (lf 14966579351) (lf 92369177608216) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 319523) (lf 119860995244116) (lf 319523) (lf 319523)) (lf 141300197744825) (lf 6376087631) (lf 14093889000143992897598))) (node (node (node (lf 10403111059) (lf 3522857) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (lf 1396149972701069334) (lf 123709085556937) (lf 8855504637150434525356)) (node (node (lf 123708011454621) (lf 109962437656616) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 122060556427418) (lf 7852564565)) (node (node (lf 97318121808009) (lf 138553095848026) (lf 97318121808009) (lf 97318121808009)) (lf 6644342851) (lf 106390194929469984315408416) (lf 17249050817))) (node (node (node (lf 117110136283283) (lf 3359031) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446957) (lf 6241787981) (lf 61030076801067)) (node (node (lf 6241394717) (lf 3309933) (lf 6241394717) (lf 6241394717)) (lf 12416622761) (lf 46734814781461) (lf 132507192090799)) (node (node (lf 11476983971) (lf 125356405981236) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 53332555767837) (lf 8389615707)) (node (lf 129204361732267) (lf 112713432342723) (lf 9445746397716005191840) (lf 3350935)))) (node (node (node (node (lf 145140367032329) (lf 3326223) (lf 145140367032329) (lf 145140367032329)) (lf 4094009381) (lf 13423403202) (lf 107598678076771388835266596)) (node (node (lf 18143619768341) (lf 3342661) (lf 18143619768341) (lf 18143619768341)) (lf 434227) (lf 5302214727) (lf 68726792478765)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (lf 103366643761306) (lf 53332287234073) (lf 132507057856721)) (node (node (lf 125906229469349) (lf 128655746220096) (lf 125906229469349) (lf 125906229469349)) (lf 35738356162593) (lf 139103053717709) (lf 140754468831452))) (node (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 7969930299079227113608) (lf 1612349146718289958)) (node (node (lf 7969822186296669536392) (lf 3178841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 53331750412361) (lf 130307900350637)) (node (node (lf 53330676293663) (lf 109961363914776) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 51133398212635) (lf 958547)) (node (node (lf 11678318759) (lf 131955623329876) (lf 11678318759) (lf 11678318759)) (lf 106115557171361) (lf 123710025195679) (lf 8658067569))) (node (node (node (lf 46730922074131) (lf 3260715) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3457381) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 1008921229322191048) (lf 1957999)) (node (node (lf 1008911880453079196) (lf 123156577386536) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557138589) (lf 1810525) (lf 2105561)) (node (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 123710025179345) (lf 17248952545))) (node (node (node (lf 117110136348821) (lf 3522871) (lf 117110136348821) (lf 117110136348821)) (lf 11216124835161333678124) (lf 7315628109) (lf 131407546245323)) (node (node (lf 10805813403) (lf 3408241) (lf 10805813403) (lf 10805813403)) (lf 12953526425) (lf 102762974726248130400632852) (lf 131407344681134)) (node (node (lf 55528088969251) (lf 105565599039546) (lf 55528088969251) (lf 55528088969251)) (lf 532543) (lf 68725718556701) (lf 1007675)) (node (lf 102816082649251) (lf 125907840311491) (lf 827491) (lf 3514795)))) (node (node (node (node (lf 13423149193) (lf 3211543) (lf 13423149193) (lf 13423149193)) (lf 11879686315) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 84628054252196339615170568) (lf 3457353) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 483379) (lf 7449862223) (lf 68727060930637)) (node (node (lf 10805829787) (lf 3539325) (lf 10805829787) (lf 10805829787)) (lf 35738222026797) (lf 14564368585) (lf 141303419314385)) (node (node (lf 1026919682362613922) (lf 1638472) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 96718788228421268288241696) (lf 9298167940976811344028) (lf 1153060608667254972))) (node (node (node (lf 1543675923) (lf 3424547) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 50031738724379) (lf 3277149) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524820) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 10625612834976808796184) (lf 123155503644696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 95509714830349899919622172) (lf 104576584816600607743361050) (lf 1007667)) (node (node (lf 57727112241189) (lf 1867876) (lf 57727112241189) (lf 57727112241189)) (lf 7121298999747529801888) (lf 53332690051153) (lf 8657969217))) (node (node (node (lf 46732801155093) (lf 3211569) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 129207314768067) (lf 16175145161)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 6107603027) (lf 7584211023)) (node (node (lf 2885984291) (lf 138549740404776) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 53332555816989) (lf 1777849)) (node (node (lf 1400875) (lf 131957099724906) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 141302345490593) (lf 1157563658807279808))) (node (node (node (lf 954862087519248530) (lf 3522875) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783081) (lf 15906480331) (lf 130857723322570)) (node (node (lf 10805813397) (lf 3359091) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 121510599237829) (lf 111225898279995991999184976)) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 139103322218715) (lf 2072701)) (node (lf 837765199746654370) (lf 125908377215173) (lf 876643) (lf 3211529))))) (node (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1026937276964839618) (lf 1876069)) (node (node (lf 1252017190694215698) (lf 3375425) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 132504104607917) (lf 15906480325) (lf 1941613)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 118761551593620) (lf 141303419363565)) (node (node (lf 99517145063587) (lf 138550948364346) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 139103053766861) (lf 114852675792889672658288700))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 119311039013061) (lf 129757741613220)) (node (node (lf 101715094462601) (lf 3211601) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834773) (lf 14966972619) (lf 110016824868412175078228012)) (node (node (lf 12819095707) (lf 3473791) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 15101272217) (lf 9445818464107210014896)) (node (node (lf 2751782947) (lf 131954818023496) (lf 2751782947) (lf 2751782947)) (lf 106115691421857) (lf 6510338139) (lf 1720445434587889758))) (node (node (node (lf 5570256915) (lf 3408169) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 58829979607107) (lf 7584161833)) (node (node (lf 87421711769747) (lf 3408225) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973103820822) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 123708011454623) (lf 98967321215016) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 122610245001371) (lf 8389566565)) (node (node (lf 89464347826477860678582280) (lf 125358956118106) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602263833815416992) (lf 106390194929471084095537184) (lf 70926084087873))) (node (node (node (lf 117108257235091) (lf 3473717) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 5167996997) (lf 1925227)) (node (node (lf 6241361947) (lf 3391851) (lf 6241361947) (lf 6241361947)) (lf 106115288703129) (lf 1744981) (lf 909391)) (node (node (lf 87650737709102135901454371) (lf 1474612) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401632412) (lf 68725718605853) (lf 140753059381432)) (node (lf 10994736874783114616866) (lf 55531042086981) (lf 141302345375905) (lf 3227907)))) (node (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 5302198343) (lf 107598678076773038304280612)) (node (node (lf 10604445847) (lf 3522881) (lf 10604445847) (lf 10604445847)) (lf 1080969475564880044) (lf 5436465223) (lf 62129722712109)) (node (node (lf 4228128799) (lf 3219847) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 53332287332425) (lf 132507192074417)) (node (node (lf 125906229436579) (lf 119859653066816) (lf 125906229436579) (lf 125906229436579)) (lf 105015844126878) (lf 123709890928797) (lf 141304224653533))) (node (node (node (lf 647215) (lf 3195163) (lf 647215) (lf 647215)) (lf 15906349229) (lf 128107668971721) (lf 7449894951)) (node (node (lf 101715631349897) (lf 3473749) (lf 101715631349897) (lf 101715631349897)) (lf 93091568007182266614972436) (lf 16040845519) (lf 132507057873069)) (node (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 52233044189259) (lf 9445818463007429755056)) (node (node (lf 385063) (lf 123159530176596) (lf 385063) (lf 385063)) (lf 106115691323553) (lf 6376087583) (lf 1720445433782452286))) (node (node (node (lf 84672462880915) (lf 3162411) (lf 84672462880915) (lf 84672462880915)) (lf 16040468655) (lf 120410416455883) (lf 57731139051561)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 132505178579145) (lf 9298240007368015970476)) (node (node (lf 123708011454617) (lf 116559507521576) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 999920078253801626) (lf 7852564533)) (node (node (lf 101716705222793) (lf 125359358771296) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 123710025212113) (lf 141304224686305))) (node (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 7315529805) (lf 109412288176133265261609034)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (lf 12416622745) (lf 48933972254741) (lf 131957436268750)) (node (node (lf 93469629776035) (lf 128654940913716) (lf 93469629776035) (lf 93469629776035)) (lf 4362592315) (lf 68725987057741) (lf 8389615675)) (node (lf 102815948431523) (lf 117111478853827) (lf 9445746397716005126304) (lf 3416479)))) (node (node (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 13826064583) (lf 107598678076773038304034852)) (node (node (lf 13745439023113) (lf 3227975) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 6375989323) (lf 68727060930661)) (node (node (lf 4228112407) (lf 3441021) (lf 4228112407) (lf 4228112407)) (lf 104466155389082) (lf 1549287205720621080) (lf 132507057856689)) (node (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 35738222010417) (lf 139103053717661) (lf 140754468831420))) (node (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 8560226109437932765320) (lf 1612345847780524070)) (node (node (lf 7969822190145161576584) (lf 3359067) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 35736342732825) (lf 116558433779736) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 52232909905947) (lf 958515)) (node (node (lf 11678310562) (lf 138552693194836) (lf 11678310562) (lf 11678310562)) (lf 106115557105825) (lf 123160269275294) (lf 8658067553))) (node (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 129207314784459) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (lf 4362543145) (lf 1080978823360118984) (lf 7584211051)) (node (node (lf 1008911880453079192) (lf 125355600674856) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472885) (lf 53332555817045) (lf 2105529)) (node (node (lf 8560118005452542083208) (lf 128658162139236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 123710025179297) (lf 17248952513))) (node (node (node (lf 810733705035423890) (lf 3359035) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 14027432139) (lf 131407546245291)) (node (node (lf 10537361557) (lf 3441009) (lf 10537361557) (lf 10537361557)) (lf 12416524441) (lf 102762974708232082422267924) (lf 1974385)) (node (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 4362592303) (lf 105180088500219139439820828) (lf 8255266907)) (node (lf 129204361715875) (lf 125908377182403) (lf 7181475939) (lf 3547567)))) (node (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (lf 11611234469) (lf 99135754527527676485877828) (lf 130307497435301)) (node (node (lf 84628054252200188107210760) (lf 3195211) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 417827) (lf 14027448523) (lf 68727060930605)) (node (node (lf 10805829783) (lf 3359103) (lf 10805829783) (lf 10805829783)) (lf 35738222026781) (lf 119311307448473) (lf 141303419314353)) (node (node (lf 1026919682631049378) (lf 119860189937736) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 96718788228421268288176160) (lf 9298167940976811278492) (lf 8657952863))) (node (node (node (lf 1812111379) (lf 3178789) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 1663051) (lf 7584161893)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (lf 101167217803412) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 106113677910173) (lf 125354526933016) (lf 106113677910173) (lf 106113677910173)) (lf 95509714830349899516968988) (lf 104576584825607806998102042) (lf 811091)) (node (node (lf 31339370061861) (lf 1917034) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595545776) (lf 53332690018385) (lf 8657838145))) (node (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 981897982156300482) (lf 16175145129)) (node (node (lf 981886983952629915) (lf 3457383) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542169) (lf 5704933443) (lf 7584211023)) (node (node (lf 3422871587) (lf 102266661453876) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 51133398294605) (lf 17248887001)) (node (node (lf 58827831877675) (lf 138554169589866) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 123709890961617) (lf 3162371))) (node (node (node (lf 954862087519273109) (lf 3178813) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849705) (lf 14027432133) (lf 130857723322538)) (node (node (lf 12684894365) (lf 3391859) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 119311307415701) (lf 111225898279995991999184944)) (node (node (lf 55528894341157) (lf 123157785346106) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 123709890977949) (lf 70926889492541)) (node (lf 1053937981860438178) (lf 125908377247941) (lf 811075) (lf 3178765))))))
set_option maxRecDepth 524288 in
private def p1472752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e1e0be8b8715692e2607c855095232a440e2480b921a202a5c3ca5f05552e161ea8460970718cc557860c9703040c54c4b7f852e0aaa46ac4f111aa184a5bec76b0d221e0a5bdc7690f052de631f860c915b242c45648d39216234a413c90b104d2dc65b8892696eb0dd414a8b6905a22dd259cc5f50c862ce25bbc7690d2e2a4c5a887829137242c44d4b75922e2dce43882c690eb224443a4b71945e18ca5b7c7710f512db636a867e96d72c943d34b6986621d2c3c34b678e0623e647d88f8883f12fc20f4b6588be1a0a5b1c3730f512d7e3448b5e96c30c643cb4b5f8bee183a407c80f00612d7636a872a919b23242e648cb919a232a5adc76b0d161e0a588c00901b22c425acc3190f0d2d5e3b783270f0d29ee3b78a7a96ab1cf41624b538db61e9a5a8ca4f12212d3e3a08634969b1bf448fc91f169724844794b498de619f25a3c07301712d1655d878696872aec3d34b419226231a59fc29505552cee0288b3a967b01b41604b3b87b6141a55ac74f02fa2922436cab510d92ce60be861296331dc458c4b378daa1e9a59ac1bb0dfd2cce09d85c6966301741574b2f835618d2596c50f097e17123f7c1ab0e8a18d43f788fe96571ef41ba8ab316530b14593c92510e3242c4384b25924a2c8e48588dc96431d340be82ab14be292a58fc26f0dfd2c761f284f096371f043c14b198db21e9a58bcaa10c1d2c5618c879a962715f43cc4b1188c2154a536c37314d9223e1ce87f78fee223a587c6e30c65279e4f388d2961b12fc37e4b0b8dc618d2584c3e30c192c1e1b782c6960b1a443c24b038ada2c0626f84e11401208e436892110452bfe02882be8fc7243c3f14a09941200c257ec295058d2bee02c82ac8fff1ffc0104af982fa292a57bc05d09e92bd61f2860c8fc30db418747df8fc21f7a579c05d05592bc61f2860d11aa13c2223c1df03c614ec29c80bd0182111c2218a008f5b1ef41b987ac86cb0f5423c840686c70d94011836294eb1f4457788b10d8229d2577c7990f2e165c54c47f98ed21e1c48887f9123e27da54dc4d1153522c61ad88b095db120c23f862095d72bac2c886c50f292bae53b87950f2e164c4584ae9891200a42c986d095cf12142004ae5933a148c4dd4ad5890a101a328cad50ca2253432689a28ca31944325895695c718fc4de4ae18f6626e43dd87b713822b7c4e14ad595aa276256ecad90d8a1b1c56e4adf95b21b0c3608add943200a456dc35b0f312b663ca879706b2286256bc2e1001e028256ac9a70c9e256a569c6410c86253250cc58914312b46254849f0e59149629285f0950f04042448a86959f09640ec4acd8ee62aca565c72f1593093c392489d91f62272563c6870c412b16115802895870dd43d44ac1919e1b6c55fc7f9123e1ec255ec783157729744884ab98db62a2255bc6870e012ad649088ce95670dd43d54ab184560afa557ca4f119d124e2488492955b1404160481586820aea3f6c0310fda2052555c327060522ae4558915118d2aa637387a6954f036418b4aa58d7a00a2551c3570f3121363fb884c9093242c4244aa194ba233a54fca970f0d2a765338a4a95371af43974a998d822a1a54bc9e710c92a564f388ac95271b6c2fa86328c2f17d431b46118c221ccc30b4a9191a2211a547c7a7151b29744624a8b84ae00e243fc8631111124e24987a6867b21fc19e4863922a218a544ca5d0f51234648a88d0950f1b0c0144a8593fa2112414c8cd105118ee371863a95070fe42814a8190da2484443482d921a20b227dc7ab093a1ea2279c4f30e6a13ea406c031018a2034417c90f105d29fe1a6831094fb0ffc0144a7b86421e1a425c867038a1fce3f9884a94f31d14430892111f929de3638028903b20bc487881c94eb16543ca4913922a244a539c7b114e329744304a6f93fa21823f7c7ef11b529b62d387aa94d715e42a6486b8fee21aa534c2f305120762458c35900511fd63fa88b094cf13dc46ac8d511f622ba532c2af14c722c4466886894c324544554a5f9442219a52ec921123d296e2ad87868567103c31942a985521cdc1594a59860221de3fc887694af0ba41e34a558d621e5a44bc909112d294e419885591e22152528c297064e0aaa527c92111b12936242802894971d341f28612949317d43074a4786a600a251ac47b14691fc614a891f124a1fe43f88861110e21c4156839d012a0b1a522c6250c46121c35f8028948718943118487080129060fd8684947f17dc3448670947b17dc348866e91cb24844724a3b84b600e251cc74b06621ee43c24a3788fa088c0144a3588fa1e52519c0d7007128c64398a2f91f6237a516c1ad035e27ae4f580049457014427a4a298622289e097854c944b03642a64a23870e0c42510c7f311a9287e0d582c4943b1fbc45584f49437189c310865b033127fe002817f13fd28662c38028942f0d444fd4a1586a20d3c0144a138cfe1a14508c22f141f11f40144a0d84ae05ba505c45700512826406880180421f963f28800940f1b5c31a47df8fbe0012502c45d0d05280e02f8a01800a27fe01087df121a1ffa4fec92110d927ee35c86b7005127e61a0831093ef0dec3d449f58d2e27ce198878493e30f944d049ef882627b622c83d893d700c43f1890f101927a6406803093cf1fc448b49e587aa19f24f1c0f70051) (ReplayFast.packedGroup 6 0x13843ef4cbb897e14542e24af78a222bda65cc4e50fcd32de3cb87990b2e27ea59dc8d110c6184c59d82ae996b180c659c4e3116d12e625c85c499631894310822d03312bb657684d4995f09bc1cd4cad93ba12fc4d24cab86e62632654c6db151e2cb2653c7e9104132963fb892a9937326c4b34ca38ca6188a650c1ab1615327e13782dd0735327617a8766993731ac3ba8951193330f44928871052e0dec64bc2d3143d32561568303183e0e74071803f0216324e0628063103220c2648c37b058d323e2fe86e3116e323649187a699170dfc1be8a08991303045004c879902165c2ca89fb11621e5a642c77b1371242e137890a99070a5c45b40c3821a010c07180c299031e543cc835b13f531fe40f880e98fb30f463dc8b7124531e609e87eb107131de002889898eb0a5c5308863116e0abc5bf85f90bf6017c02b83230fbe1ffc639c56907ce13c2638c37313ea29c43d54c6f905e27a24fac31b13e931b63ba877312f931ae4dd8c698b4e26e2633c29d0589319625084ab0875318e1b78321073531860fd8aa4896f12f425b8a0898bf26fc4e0876b0dae19c262ec07506aa0af262dc12302a5316612a825902dd315e600867c98ab00dc2538685121e07f2629c76f0ed6260a628c4ab094e0f62627c943173224d2626c12d011d312e09d85c8989312ac20c4b0b8bfa2c2a620cc3d1881311e36b866e988b04a406d4c438bea1a443064c41956625d261fc5f70c1930ce61989dd0d22276261ec37b0f5530ee25786f3006616da61cc3ef086930de0968090986b0b5c16c892c98671a2c34b89d6985f26e42ad89ba921330b44848c2f0f0530c628381050a052c162c08b04985f1e14193896b0ab625a2616c76d0ede25f2615c28d0452087433f4af1800e2bc2611c76f16ae1e0c34b896c982f009406d4b878cfa243c369490d82d624325bbc17d14a12c162a08585121e00a2578c06d15d70afc15e822b03352a4e22e84570a82100c2814909921225f43b6878293eb0a5c16e817d055524861b782d70735245622e83d8921f19f41118684921b087c0cc490b853a0dbc16b81ab058a2a041cd490992fe156c4be490782f62922482c7d1182d240e3da8b769203190c5c348ff8e9a2bc247ec7d315d523c63e189f4918318fc54948b98ed62c12442c249184500864428020800b22140024031918200c2402c8f110091fae47887ea8fd323c43f447e792121f9a420c9091081207e484881e9033242440c489f921e227a428c90f10a1213e486884e9077242c41d48099216202245bc91511fd059e48a81669123245445c4879922a21e2409c921102521f649088b68437224410d4859912221f2415c89110551d164838744907b24143a2483b92021d12409c8fd0e89204648187448437216410d41679076059a404c83d02cd00c64098030900b2044018402190120082401c80300411fae4028020800b1fac00247e98fd200123f3c7e7000930a62448028888f1de42234b778c7e2dda3f8c2d50fe12c863278b20970f1d3c5c348d58e9a23525c1c5f517052bc63208af095bf1f4456f49f58e8e27d202cc74b00b12fee3a58bfa97331f045cc47ad8eea1eb2582c747160918ee2fe863a97b30bdc5ec4ba98c7e2ea25e5c2f717952d5e3a58b56956b190c55a4a518e9629424fbc77513ed28e63b48a38947b1dac51e4bd3843e2f4a5edc7cd17b5309e174881497770b945dd4b8588f22e12612c187032207fa611c21d051d30863598622983f04ec16f839c983b116c2a44c1b8036076460cc1db02d206da60bc347150f2a1c1e34c15868e2c4a609c6ab0f2d304625784a10e59303e39384a30e5d23ee20d86fc91d723ec4754c0d802e02e2605ca5d1631302633c855090cb242c43248e7922a239a603c0f5078130160f5825c980704a41884a878f2e2a1c3cc4c018d5a1abc0144bff83e60c3a405c80b00612ff611181fe97f715c419c878697f3091c12282c497ef0e0c5fac5ab0f55016602c83390559201e01088c1100d2fce39f860c97e31dac5f7c68b0f092fb62ad89ac97d717943974be98e4e120c3964be782460f125f2c10100512f8e0a683c297c31da43c24bdf8bea26c23f1c7e300091f9613880210fca21725eec1f9061d2f6e1a3879697b3198c5ebc5290ecd2f5602580f700f92f4e0b5819e97a312cc205843a979f05b41874bcd923e1bfa5e5c0170a5202da5e4c76d0ab61e0a5e3c1a303a52f1655d87849787087c1874bc1835a180431a4bbf8dc61e9a5dec1fb061d2eee0ca881497730d041e04bb782da06da5a5c40b16952ed608e80f502a52ece0a380d702612d2e259843491b32d2c46c4bb18fb6134c3964baf8dfe1e145d6c91311e92eae1fd8620954b0c5c18780f914251b2e35f8aa48d931b2401386ca947f1dac51f4ba98bea2e9e36d863491bb242c46e8634974b193458f4ba3853a0dec1814ba1804a008c3664b718b061e641c5c54d0a9208bc07c8a3500510e261c5803307112d565b887a891bf18e446e88df121623ec492887316aa1ea25cfc5970b2a00a25cec5910b2600a25cdc025004e0d825ccc4bf0dae191434586fc972f0afc15d810300f12e564c1832113292e4e24184d497231f145b44af18bea2bc25c7c2d7053a0dbc16248ff91fe1d125c6c1890c452c7628784dd16392e2e3a8874f1361)) (q (ReplayFast.packedGroup 6 0x172c04f800f098533265fd89171222219443b8cc880b32fec54b8058901b16a42d58297064e1b9448b891110ca21dc52e82ad06060c043d4805310191b962d485ab052e0c9c5ab87850ade2964400880713d223b437287a9124a248c432887919f20c0a372c297064e1b9412086e106021a9443d886516ed296614b8a58897315bc25c4d05900234144f44d0982f20ac2220c37d06fe0a5c19385a90f4a203c4f487e7100220bc22086930c0619ba683c521127134162d48269092615bc63c85ca9a0719ac0f34d0187fa140a67fcb7f0ca233f60b98a0099f70fdc2814cf9852e194415687eb007e20cc06244e9837a1da41bd84e9137533de14b89171222219441d887706060c040b2866d03ce007c0bc80c500ae0ac267ac297064e33c427d8925124621944898879199619445ab83030ae633b4679c82d0ffd33c614b8327100a202c4198cf116ae1e142b985750ffe2966328820d14b22182678c297122e2444432887719da0c0a274c297064e15ac5ab891110ee297418183010f521eac2d58cf112a2245c296832705a60904432829716fe19441568ced02e613a4419883b10aa19b40f34cf18ad62d5c4888a5d0f5616a42d587a9064e0a5c43b830104820c0c48b8865115a14b4675880513d220cc062805f056213d40ae8b8899df017c1584ced852e332c1568057018933ae270805709e909a62d48268837b06f44b34ce98bee25ba671c6db12e1336e02d80a099b31e643cb86c7143106f60de89ba91871b8c4e845b18fda230c2d841bd837a270a64dc56915ee2e2626f84e10fc52b5e2538038905321a441487f510ce2274510805d0a22003c1f28c7f15ae170c211416d82da07f20decb8919361dd40de44ef89de27ec56c4cd38636334a63fc3e50c9e13c439f8a4a848b08ec12281c28c230b1c5fc8c7f010d09a624985c4837b254416981bd04d22b642778adf13f63382134c951037a09a414b86110b4a1e9466d8cd910f6222c67187990632339e1818ce581761532671c589046a0c6c54c8ce299b70bec36a82970f2e1e5418c8b9b0b122dfc1b0886110c6089c43b8889060602ec66d8c7519c70e6c13789c099b71c9c395865d09aa127c2a9461192a209a4308895119b2249466e4235953227ec11a4cd991a621945bf8319063633643cc46118f2e0c645bf886114ba3372134c17d0c2209a40be8cdd0b56336c4de86b10d7633864e08cdf8db226fa66dc17d02e20bec3cb87950b120d8466f899319b6188a66fc797044e0c643d2817d0daa33844318889073626f41378cdf138133863cb8227063205e40b9817d0daa0a5c2968ccb055a015c4de8cdf138209bc36c86e10736222443c83030602294e0628a5303cd337e329872699bb0bec6204cdb9326194c63ac6db132d09a60be861104d20dfc66e461195b213bc56e8adf13f6276436c89d684d314b41344235932a1b644cb41bd92a206f42d5823513ee2494469886516fe0c6418d87990f2e336466f892510ca2dfc18c87970d0e0c6c3cc88d319b216243288ccb124e23e4321860f0bee1a1c56f89fb19b6277211ac95102fa08d466f8cab0f5108d64a8817d037a16a42d58cdf046913be2c48ada846b24944328ccb0a5a08d44c641bd92a20a5c3d38925124624ac46988650fee19440de837f199a33845bf82af06321e643cb868719b2337c321860f0c221cfc2778c7499c30dfc3d38cdd02fa337e56e89bc99bb24ac3fb8ccd13191946191817916fd06f61bd81bc84d32494491887912561fdc134898c837b14b44a887a7124a248c43c892b0fee09a44328297037a0c645bf82ad00ba26341ac835b02fa24944328ccb124e23e450c8cdd0ca21e5266eccdd14321e520dec52d12a21e9c492892310f224ac3fb826910ca332c14b88d30f321e5c2aa858919b206f4157805d19be190c328c63d15322b74328893f05ea2f5a66fc05d0d0e24a4465892511a6337c30884ef07ce31e42e341bd924a2194665887102fa337c0de8c6699bf249c47c8cdd8d0e2a6456e89d919b71bfc37e8265096d33663438589143227ec54c86c7132a265c4c985f702fa1934307426990ca332c14b837306360e6c5bf82ad06060c04131826902e6015c0628cd7906220cc42a81e70fce335626f86031075334e02e8c1f10fe0ab2668c9fb199f07c433f4ccd863604d41ce4ccb852e0c94637c05f055908d649587f7124621e44928865052e0dcc18d830306020ab41cd803f018a08d46374cc9855a039418146738ce211ac339482f905e21440f38305007e0312663c699097a1bf2662c17d0c212e2664d8b891385325649587f7124621e44928865052e0dcc18d8c9497132e244d5480d848220321c5c79907161e52649c03f1925330e4fd879697130bec5b8c5830f321e541178b7117121ac4362802901f2040c2a885091983129c5c24837906e0c0a5c4c5830f321e541178b711712040c0148a350aa2012c6224b89845e160c28285090a3a121c201802907aa2e2265fc1ab165529961f28962914717fc30089ea906f216449545698ada15a440044ed855e1cfc2768612891b1b6c4fb444b82e605e4580426180ba299457b421b87a2248c448892b088e181422184450cd21f8c3ef87ff13d20c8c0bc8261043500161e88c710bee17ec3f18005106e228c09e85c908ca12342254cbd89be) (ReplayFast.packedGroup 6 0xb8c09d83a08dcb06ac63341a78c02069c31a46df87aa15be23c84028a2f349c284444186e63442192c5830a0905960b28d02864721941564005800a26ea120c4fb0f5205cc08a8241038327a436c8afa803f244c437400592a200141938775052e007c1bd8d0d135615ac5ab891110ee297418187ab09f61ea408a8297122221dc18082410606245c4328031100a27a442b883319ee13845c480c502e633ba0dfc6230c4e1964200410b85c22bca04fca97055901662b589aa803f00141938775052e139c00f810b0b4e16ac6558059037e332404f89171222219443b82ad19260c0a0dfc2dd131901663ba829705c201642d3880c8217139c3ba837b1a1a1eac4918913037d007e002810b003e16ac2d383270eea0a5c0e0837b05a61b946648917122221944388877055a0b1c181803f010e207452c426384d61a7c37f41c18b56169c3eb83270eea0a5c17080591382070437289171222219443b82ad14a21944181830100a605cc062883310aa29743d486e10db2079a0e0c2e10eea0a5c02c832703822d5c48b8919122221944758877055a2944328805302e6169c3ba844083831e943ba829705c201642d4856f0b7a345c645832504d61a7c43388f90e01007e002801f088e248c4898c2f16ad03a65ab8b410b89038e02885550a09007e08587d7000a0c9c40b801f124a248c4938865122623e45ab855501c61dd429684e701d206fe169809e81d31dd419387850d3e2d5c2aa8bfb052e0dfc1be8d070a0a12dc02882ad056207040df87030dbe098a071c29712861484282805105a60ab200fc7750f560df41bf87a70fae0e444e08b190dbe341c13189171222246c432887711960df41bf84e7064e1dd468b880b10a222d419185710a2e007c14b80e901c60ac4182817303cd0c8e40588b509ce20d419185178b92171c25f8516864715542b7850500a20c8c4004263864e2d5c5fd8262902f14b408587d709ce00141938775052e0b8402c8447124a248c432891310f229443288b57013e1e140b9856f06fe0df467c87ff060a213c0f3868b1381111e3ba8c3c84c71e14405856f0d3e1ffa0dec2df19a500164a8810b037a00144e1421b897e1b6c37e40058eea0a5c3e687c904c6111c002837306360b74137839b11162224443886510f229741568b7f0ca20c0c3d587a909f603940b981150b4e1b8436c882f13d100163ba82971316263c2d384dd0aae205c4928923125222b441d889111962bdc2ae85390a762cb421f80c1017e262410d8005132a264c35886591a561a0a40bc5a70469111e3ba8297136a272c4cb8a6d0b4e13742ab83730636248c63888791122276418084470a7207744ee843f0d621a0a131c52d102e2494491892b10f21fdc1318d091319098e4328775052e26d44cb837306360b74666839b055a2dfc18183010ca2098c01f817319ae33b240bc52d0eea0a5c4e082350b5626341b9831b05ba09bc3d4839b0dc21b64445888910ca21e432882ad16fe0c0c180803f01ca05cc52942358eea33720dec235037a270a192c2e1064a194440041bd89ce042c3e687c9162a06f44928923125621943fb881719a234261b98c9f8636327a65ac5f51075205e43c8775052e272c4cb837306360b741ce839b055a2dfc18183010ca204e4131803f02e6018c40b884f0fbe32d40f341bd8eea34241b981bc9a13042c668c7cd131929b63ba89cb14da265a64ac3730f552c5608587cd162a24ac3fb8d2f13192c5617087c90f9a0dec3ba82970f561ea427d85a70b56263c4e5831b1a5e3494370888b100a21944198325055a014c0624235938634dc29684e70eea042c3e682350f5232544c642358b06042c3e6852d09ce1dd414b82fb0daa34246688925192a2194499852105a614140288071055a08d458a4cd18b061eac2d28d070a921534282850308f20f54693807100ce278c06d8035001a33445c24d0982161f344c685830a5a139c3ba8c951a4a1eac05d85a50a990c8e14b83231a1134de69b810a9a7314746804d3786e626343e689c29a5334a42a44d358d521882699c6271a6324343414d2b921a188a2aec55d1a5534be1b98c1f8636307a64ac77505ba3252696c4bb0d1a1bf2695c0bd0a7534a609485509a4f03dc02580769a4b0a5c18d8c1f0606348e43c88889a431ac43cd4d1f88ea200268ec9e915f721440f34325852e0c9457d4cd3852e334a68dc1dd0cfd34661948785041a0c0268bc37f06fa27a2085c10b12cd241e351890699230a74648446f86e6344a134c7ab06fa0dfc3c387830b8a09a4194846f1411345623b84d49a270c84688c13b07392fb62b58bec8217042c4dd41bd98d61eaa085c10b037a1da41bd8d0d1371343e2ad89b89a1b156c2d38b571a172aec3d54835827a202c41a4a598226010c06248bd8bea190c309410b821626ea418c297064e2d5c3c2847514b213a407380f106060ab4432887a89d315dc3f588bc821713a40de837b12a21da416989ab0a5a0a5c1938cc9013e245c488886510ee297415683030f5600fc2d580c5106220644068062813f332414b832716ae1e142aa856f14b21b943d58925124624a4413886510f2232c5bf82ad06060c040b98051007e141428688011006201c67c88a71032215c015802d0226042c03181e70d16027a372c6e519930a5c1938cc8813f))) (q (q (ReplayFast.packedGroup 6 0xb140dd8cfd86621ee41cd417982f233f2637c751065e31ba6a1c6d916dd350608f80909a7f0f7c3f3482986621d2c02e856b0a220ab443488650fea245c27a873b1721208e02e87511051027604e8823059134f63eb865d0ecd2bee0be864f15f534ee3a5809f0f0934de1c182c702321eaa34fc3370d3d34be1c18085058d2a262b98782902f149c40b43a5857e0e94160488189ba2a2219dc7eb11020cea544c05d15111fbe36b85fd0fdd3336127828c86e30dc46664bf58eea0dfc5fa4d2b8fa61e62692c37505892d8e3ba8b628c13244c3c18a61116e18242784d1d8ed22da2688ccbd107e06025aec5f50356319c437887311a21fcc44e8a2f0c1a071c21186350d0e097c2598b5c8bf317e42fd87de905305f441482ae95f70f943a88a4b055e1cfc57d4baf8ed21b6c5d74d098bde1d7c2f54d0384de2482455c8ab0b8d33e61f383df140133de409891099eb04cc2e34cf1894e1542614c22d185133be35a86b3005133b61778cdd80e60af266bc02500461b424f9c74b13e5334e32e843c99930d741af8028949b1e5c3ca835d06be2932657c7970f2a188c0838ac499330d3c1a88c98995721d43a24c99973e00a42438794974f2dc42c187990f2a0d3c1a8848700512dce269843a96cf0f4c20c4af389a617ca54bc6d50e4d2a4e188831704420daa503c31104420c5a4ffc63f0bea2ad40d588cf149e2e9a481c321121523ee188831504a62ff2452c1950c45226632685f70db2183442ecba5101b234447a47ed94a615e4693854d15261542260c7bd0f5a247c5d24467824605421f4c46707d1124e3a683e509ba11c654b860c88db1ad435982bb057e09c60818028848711ec014423982ee27fa11bc747066e1a8c3c242158bf60a6445b411b8f6a1da434b87470bea18fc36d82370f521e9c08d8239048618cc5c1890311b62c8c23888d1122623dc52487850dfa03cc10a87ff0926202a121c7b50db61da411b87a904721e9c31f85f50d2e1d1c12188f711ea234c4898a490c1a1e0c3c2847101e6085420d42438ed21ed436d82370f4e126412187a90472046c31f85f50d2e1d1c37e880b0fda229444c82710c1a288448c878308da16f4260427189320f2420842378db618fc2fa87b50ed21a5c3a389251246249c4698b23122623e4524860d175220343c187850dfe08540ad8471046e03cc400880710ba210c1388a390301090e36d863f0bea1ed43b486970e8e090c3d38925124e234c47c88fb0c19090e12186db0c7e17d43da87690d2e1d1c47b88f511e6234c4898a5d149218343c187850f5208541f180f30472106e4008a0684871b6c31f85f50f6a1da434b87470dfa1bfc25d841b0c1a233c5108a5d12321ea43c187850472281c0798211100108e636d863f0f6a1a5c12182391752236437f4adb93fa204c16382c50bfe020c0428a2c95131d441938561055a298c27a4a078932223608d89e890ff014c14d82ac90b31414283810714f9214662e8a46906f17f450348318c3618742454817829e02e2328c5ad155113a626885f2847b137429d41c1850e1caa016c02d12a1042e0ae820903cd00b60858805047a27041bd802c82e72a24488402d85a600b208ac0e709d100b60e083270eea0a5c01681730382194443081148ca32d5c2b08850822b07045ab85750ae60c9c2b08297106e1dd408a811906062dcc43d402d8eea00b401785ad19e907061938775052e16ec40b883102e7245c488886510ee2974528865106020c0c1be87a902e604540e048318eea216441848178eea16b427d8abb106108f61938775052e27041bd87ab124a248c489887916ae1e1440b830106061a7434582d310ca29440b980e710e2201c42b81e7047a319a42cc5af0b5a0c9c3ba829716ae205c29885650ace0c0c400885913d224ac1be4837864e1dd414b8cf519f220dc1be4851864e1dd414b887714ba0c0c1be84fb022a33c2417c8591239042e08589508cdb1fd441e424185be2bca085c775052e201456d8851021627844cc837306360b74120410b852e270433685270a3226344d5893906360b74417887f021519b64e087cb0b4a0bec64c82d30cda218c444898d105f0dcc417466d995e16bc2d686510b4a1dd414b888d16ce13744c68373063620bc5bf888b1112221c0b9883b10f22974180837d0f5219b468e4b678eea32ac4c5488d8f9616342f484b3131a0dcc137882f0c8e1b6c5b3888c995f1dd44c78cab86e620bc55c8886993315f42f687950f3203fc649c22f06c1214642889c298e310941e9840294a715e4282485193822144638892511a6294c4de8b358c9a2cd2638c9f70db2294e3ec8a53137d21461698851124a21c41bd86e490a3214461ec9bf0db227da617ccc30b261e625afc5ed0be6128426b4b3582fa2d7a58ac7d914a52bee53184f690a31f644284adb8eea326247ec7d911fa164c56d4a539902164c5294241848220ba54bca21102129de0be81c486fb1dd41be86e10f5129b63628a7694a732046618359173922d656e89b88a7f17f445b40c18a7e14e406080bd0abe280242ac3e70d323312428ca5506b623f241ac6890c1909064458889110e219443c8a5d0ca22dfc1818241060120be18d8cae85c70b8c237481d8ae20cac3c3481786521a7e34f8784901b2ea434b8b351491201600289668f4b) (ReplayFast.packedGroup 6 0x248c3d84e398ed62d0c5be4e3784560c3a71ac45d08ae034406c8029141a0032719c5b3007138c624e8e2f95762152716c6e31bc938ae29187b90f6a25844b8865d1a7a2ec417a82f30502006463280389c53197426985231a7a17a417a82f30032334c21d8e2787a62b525c1c6411705389632e85230865388e14e895e9c4311ec2304b0785a22c1a67bccf70f051a5e4c289810d2e252270fc98102fa252270ec0230b45386e02680da9c330b64237441f8c960f94287841e9c2f190431f89a69c2b25e402e89309c2717d47094b798bea2de2709c6330c86384631f895a97db2fb44d785611389280e26f817714050f5e25283d7083136fe24f847709b136f61b285530a9203ec24285a29157144409d88ab15ed026e02e82df0135055e0aa815701fa005c05a4db583f22a926d8c10306d535b600b81d89a0b096401c4829905224e258dcbed163527fe3db8d0481831dec06046978d2e27fa39dc6410e7520363a6880c8fdf191c3f74c8f8c8236fa411c2e1104522663448898966b1edc6474005854a0012378c7511ad91bbe3a78b348b3b1bbc01b86f08b331664012859c9a0b1da468240c189ba030259dc74f1675365e3a08d968c131d34304473b8bea1cea406c64b101933163a78cc49a331d1c6de4afb8c9e2bea411c64f10452ebe3da8bae91331ef444c402d854a00b2686c76f1a3109863a88260991f1dbc6864c7f8e9a31fa5f9c771191d11362268db491031d345f947c5852e2202171c7bf05c511063df844088df1f142374d138f8a344a0dec7510379310e3a38c429a071f0c6814c958bee36c2598c751166121563ba8c9490530b7c414469f8e961a7a40ec76f103919363268854842b1d3c10a4af78ea22bda2aec77b0ab931562578c54961f17f45874dfd8ede37f225ac64309692df63a38b7c95eb17dc57a4d758dc62dba6a9c7491aa534763a78d748ca31dcc3284ceb8f723472665c75119d52e8e3a88cca93eb1d3c4fa43e98eea2e8a106c3cb07d10596106816482db09440b64d7f82d635fa459c00b033120ae41588b29c1f0d1c3cc4e0d86f6319a705c007031e2e5a59fc2d1167d38261ba81ab1b21351e3a58d469c0f194c3eb872e9c0b2434187484b8ea2003c4258b309c071edc5bd4e018ede0c9c69d4dff80ba0b541564d038642340a6fec74b064e1e126fdc3751b2137e63eb8c9c9b7f17d46df4cc585a605f46628a5f16fd37de0b5819a9beb0d343cd4bf394c223445f984f09be70a5416445fb8bf6056c3074a8585922a140e24df1968a1ea26f7c56b16f52d065a08b7a9bdb334c5b3843a9bd717d431a4de9834205ba6b6c2df1ad9379e3a788049bcb0b5c1ba85f50c8606ac31a88e3145e21d44938d250e7a1ea26f1c7590a052b363df85a71599378635587949bbf06dc0e84ddd800e036a6edc749066a37662ba878687c31d242b983e109e1326e1338c9a958f1d245634dd7924a1e9a563c925124622b448984f10f060f6c563449d8ede0c843c244918922127437e4dd582e229226e9c45d0a913746109839a9b9f036418a4dcd8d22183a6e5c0ad00fd36f634b8dbd0c1937266b2839c9b8f15ac5ad4af58e9a192c57a4dc58c8a2c326e1c0d90aa12e663a48b990ad623d44898b5a901b12fc1f286fd101a18326e0cb250f5136fe2b5850f0e770f943a388ff0c1a1cec6deca2112321e0a6ddc0b9016e01240484db980e614126dbc43b16ce10f26dac6b307ea19f425683d89b670d341874db18d1219ba2b7c9e50add36be65089829b5b04145738d23801201e2490c36f053a248469183009b5707ec3414da3857e0aec0818da29b530aec6d3c349069600a26d2c2bf0576188c3128103090e368e1178028941b19d41168a0d154936861888317020e08840144d9f85da0bbc00c4af58d122bd26cec489020e00a265cc4e31971366e5848593173a2a641a7879696131e643ca835115311a364fd835f0f31110e39987310d1a110c33749078a12187c16044b98e8e1a8458444b58e8e241a09fc7d7096a0f0409f8028896b1f5c14383be847712e42e285c7096a03ac50441118f5213ec088823b13d1366626987db0be5365e6ae829f0fcd365601088ef0d49364e036807501b933c6678854c9b230a5416882c49b1f04e42b685c69b1b040c03b46e58dca25ea64dc26d14110cb602e813b1aea0cb40508c9b0ffa00526c5c10701f60c4a6c4c4870805361e28f80b29b0b11e422f4d83844e0a3a6c0c35d173d35fe10f81fc9afb03f41e14d7b8202054a6bcc0fb01b92236248888c9aef0af416082ed033508e61f383df047109160a885ee82f706a4122863482eb05ec0ba8a009aeb05dc14c82ae94cf01745334d738a4634f26b8c65f0ecd35be38485ee94cf1d3c32783e514ce2bea196c32d02fe0aa2210c00f08412bee0be8afb0e82292a04dc13b0135108620684209adb15ac414874315ed35ae1bc8a089ad315246b3c4af0cf9044608781110f55359648988889ac71dbc3c24d61828e17aa6afc15f02b60aaa6aec2a109c222da6adc03d14011bee1ee8a0087471bec1d14d59869a0b026abc76b0a7d35563a485610eda1e1a6a9c4dd0ac213d26a8c4bf0e05353e19682ab041e0e6a6a6c7c50ad62d5a6a5c88912262da26a4c25b0719351e1988375052a0b44492892b1a8b219443887f70556)) (q (ReplayFast.packedGroup 6 0x152a7a5c00701b615427a4c67d147615226f3cf47130e276c6f389729e8f3a5c4028f459302046c4c24f4381ee036a7a0c6530cb6270c77e89670e963c8a79fca5d1ae93cf678f87b7139d3cee3db896a9e732dac4ef4f37885a141279ac297155533164ee898513b227844ad8691064e3312799c0b5016e03f403e4f318bfa18d2797c985132e25c44e981bd12853cb62fe89b29e5706ac4aa4f23900a25ea32bc6571e1700dc01a838e9deb18343c188c39dea26c232bc0371e1633c418688c30c3a195c77d48c399e20c243cd8f0b00160db41ed863d0cba100c013847908fe36ac2a485a50b663c8c0b88f1b1386230c794cf0111a626f43a386129e47152425785b30b4a36ac32f8cf106121e6c17d836d0c7a3c8c6138f090ed23c9e79288c3924a1eac3d887b711853c964698f1f13793c8e32f803706da18f4145872b0f661d8415d8f1b0f563c8649288d3137a270c78fcf011d2e3c763098c4312de05f44ac4f1b8ed21dc44ef4f1985ce337278bc6e313ad3c2e01b8cf1061a3c2c78ac61d1e27196c77d4ea985da3aa2788cf0118661da44e087b516a624944698e971e1f18344de4f0d85da0aea785ccf106121e6c7834f0993b625744b98117852a045a783c9c113863c1608d89bc9e072dac4ee4f018bea17f44eb4eff806e3bea77ec7b50f6e274a77dc1b502dd3be63dc89969def2a843064ef58ad6273a779c7c30f822642778c7470e9226c2777c9bb1356144449c4adb81a2040c18a48a395b6204c1c088a29ddb122433e4eeb8052115c62b4ee98cfe1ab46008e619b4e3982092c12b024a0c5a773c25707190136092804d01213b96012802706d13b8e0be82dd03893b8633888e711b513a63ed84e89dbf11fc24285f29407292c66584f3140613c276ec35d0d861e5a76dccf1170a154276cc58319b21e543588a6d01f2040c76bccf10aa22e14284456f98ae30042b74ed589e23b4e26e89b89da300a4505871e8a4b134c29242a38546204a767c1891485322605e8c888ddf1bbc344885c9d9b0c9c6fe882f06053b2e3cc835b14d93b262ab8af69d8f141c61880769d8b017469d40c187ba0302761c4d70be5336e126872a947712bc0978a3a826f04dc66d4ec18e5a1c94114828a9d7f210440147fb88ba39c200ac80b0ff6005275eca7b060615546724ebb803210ea147c1d903ae08941474eb980520ffc2814eb7844a0a3275ac51b1b2e1412418c2bf057a2bac4188a0a9d67007405b4eb1832e368c3134e678b6a399a68fca8f0b912f9624487cd17ca0f0c080802919fb088c1874be5891208a401480fb0621291e17983bf07820a0c5f2471f80de0af229ec5610a791c4e38f87130461282e1aa8a468c5f15342a480d1141503c63dc876906ea18bc2ff80f082230cc43dc87691116245c4928cfd073a28e45b48213022203b468f4bff869e2ffa233c5f308ce17a2752c7790eee25f26c0caef1d4a356e3cb8d810f2903c6198874b05a20a543d48925124624ac432887112261fdc16282c716d227cc6a782ad1abe03c423a8d5a9d5f0d5c15d8797154608b424486cc8f4b1f1c3d24b6b8dc62dac5854c878f9a321a756c6db13813aae34489be8f4b09bc3d24ea9830e0aea753c7990f2a3a963608cc894f327d43a785f514f13a8e65d899c85ff249449188e710760bfc3384435803210d20fbc1f700711c7638e85ec9d430c5409380dc9d3f0d141a180289d3b28543cd4e9b869e2e7a6cdc7cf1b35374610c8dd0834b0b5c14f81a51a493a660f7830e9d2f1d1c3a5896c9d2b12bc01c4e938dd61bb401c4a5b8a5a30b452d4d79862a0c3c0938d789d23137c2708a2c9d1f0c3c18881f31d1b03440144e8b8b0a16040144e8981fe3372428c07310a137362fb8dcc9d0f08ac0cf487f85be21fa742ccc90f2e08b41604e83973e1b3a740c195114a18942438da29cff0dd44cb4b558e661cc436d864516a939f63a5802c9cf717b42f8848109ad214666e82bf10a208ac6b7c10706cd300e2b58b7c975b27ec33f4a918e0e35ba31bc7490f6e37ba24dcbad0df9022e07d8e1a809301240454393825e300a19ec37506f62664613898682f72a4445e411785a606ac32185f50e9e05f430988cf11ae293c4fe884d10d637ac31b82c5059205ec0e182ab055e126c08b8211072603bc405833c9b2f162c2c780288e7b1cf46cb4e798b02154273bc7bd06ea1eba73ac7690ee62732739c76913c132163468e730d621e4c4fd86b901f60414642831503f635da642cc8512f539ce6428797069a25ea738c6830cfa09540fe4c858d1a39b46424e6f84a607f2736c5870b123324661468d8d1a1e52680c105057930a63e684ee87fb0ff468086210c4a30c46144e6b845a00a2734c1ab0c9218da6b8c2f30fae35c2733c457005215fc065854c9c37049470d47198bda1c642f54e658d1625ba731c56116f5398606883149cbf1b8c4b746618cc235b272ec0171b75396e0978e329cb30ccc136839a9caf0a1c1e34e558256013a5a0c72d0e4e12cc3438b410b8937b66f68e53839e0062606c2f71819345624f8d149ca30dec14e82cc9c9f02240064e4d89ae17a2725c76916862dea724c76916f62aec5594e478dda391608d89709c871c9c10e828a9c83176c0a68c010e5538fe34388fe9c7b2d8c55d849c97070f945c14e3b916e) (q (ReplayFast.packedGroup 6 0x3d2c51d4ac1806a049c5c285528caf0ea41b28ad50012195c560857d0aa63dd60978f7495830ea4242840907b63f042d287791de215541b6863d0cba3c047e289e1158220d27e2cf4b0ef23bc41b68ef518393f061d48fa586ca2b547cec0091d47195c2a94c1d9e021e0c48b891111a629743068f170f5128ee46889130f0620d232bc0fb024e036a1d4c657075230747518f5114760fdc7b28f631f3a003251dcea30cb23e941d48fb314753d266d382c09d473d247b28c1d1f4a3f047ce83a90cae3a8c36f8a3a9f833d441d44fa5983a0ea432b8dd31ec728940064f4987520d947a44a3b947619f279bc65d0de530767b283a91ea2195c79b8f5118393cde62a8038983b307401c4ea387de0032627c5490a9a1b7c77c8f36874f1f641d3479d84b619f21d4c6570f3a0ea4627879b069e0d44014847907ea3e32627c6570f3a0ea462783f71f163b6a627c6570f3a18741d48fa51ec60db431e86530cb6196400e8fb31b863c6c1c68c2700723eb42a885b30b4a30dc5ea8efd1ea63e244e18925118a23cc3ad8759164602d47d789ab137e15ac4e08ea3189d3eb65128fa30a913e9601b8253049a2e146e18551001a0c2406883f51f593e7601c84a71b850ea61c48f9d0f2a0ea43cd4f9d87123d8c3ce861d0cae3f041fb83ff071e00dc0068b851f8a3e747d285b69f3b3e7428c8f409f8b282c59e4fc187123d8c3ce861d071e00dc5c286530cb63f042a84fc393be32844ae4fc19df20e947dfcf7f1f753ef63da89c29f773edc7dccfb9136e1d444b94fb98e961d244b24fb792ce00b44bd4ecd852e3b326d7cdaf12913ed64c3802d12e53ece23c83d508013ec637289509f5f274c4e88f8712a93eb611880289f5725ec73e89669f5327047d3c68b137d3e5e0de89449f2701a40274f63806a2e147a64f29852e0c6c181479d8cae1e747b28f931db6036418480d10f363e8c2a48f29070a38cc788c5a507b618f42db800d095e12841f783f300521d4c0e089c30cca3c440c88f0c9e531e747c986571db603647d185490b4a0c243cd80d1061a3d941b683db071a093400683f3005208c40b88f1b0c7a3d8c4e18f290f7224947cb4fa387aa00327c9c79d1eca0e3c7c98fa31f4b14642828ef91db53e8e7b28f759eea0e3a7d0c8051f373a5c7cd4f9d9f3a152a7cfcb270f613e7677c850495570a5c43b8aaa9f37276c3a789729f3301b40064f978f623e5637189949f2700dc5c285489f231b8c4ef42eb85d60af2793c42908fe13523cec3650f3a3c9c3cd83090aa13e2652e87ab1f0b1dc44df4f279f0a0d947a6836d07b618f478d8f271f12169401c85b31dfa30ca7c7c50f13753e362a88f8b81b200327c4c3650a913c9e32b879d1f0a3c6c17d83651e9a3dcc1b683db0c7a197432f84090072009c2a485b3095e066c2d287530e560a2c6138f271e113e1e0d588369f0b1e7417d836506da096c1c2824d0aa21524184879b1ee60f6c31e8f850cba198c44c4f859de216947c28f6f0c7a19947808f1b1ed61eac786892502e2234c79488349f0b1d4c395479d8f3a0d947a6838e9e87270c3e9c7b713751e767b98365006e00cc2a88549182e10b47a183890b6e1f4c3ce83a7874e17ca7c0c7750ee2260a7a1c03306ca195c2a88ef9182e10b42a485a504b63dcc1b683db0c7a3bc47c083890cc63d743d98efd0be60e9c0a680db0012101c0138d771c57270c3da8cc51c553be60258f4298a73be44f089990f8e27523bccc53130e1de44ef4f838c1a28844bd891909393e06019865d182d3dfe4e18ef58f6a2702619cf011de21eac492892311a6244c41a8c331de93df64e18f7b8236270241ac9db13be20d44f04f7998661e127bbc0331eeb00dc2db4c17880a10240048c169ee710a423f84089eaf11fc3954de9804a009c1b34425884a0f4c20246578cae3d9401c8f571ed23d446f44f698c3a3d826f4cf570cae37a47b280391db60c243cd8b850a92169406882fb070a0934129825b00160db41ed8f691ed61ecc7b38f6f9df227843de89989ed73c0478d863d1ed6197c7b789db13be27844b987ab0d121d3c77b4f7191a618327b7cc331d2e1eac492892311a6244c30687851edb264c198896c9ed73c6c78487ab1eb624944698f1e9ed3002c3a98f671d5219941fc8029031608c27b3c65d0e5611fc2014f578cae3d9401c825315163d5c30e816e9de73bcc4e04f65825e049c2a64f579ea200cc6f48f65085a001c7ab4f658066002c0038403004a036c76d4f638f56249479489c29eaf14147a18eda9e9730cc7ab89da9b9b1d1c6e64de98cae002c7a58de90c3a3d8401c80d7025e152c5c2845703f6100433f86550de53d8612b8f5f83ea05ba6f4cf4b0cae002c1b683db0c7a101c1b28405004e36ac2a4812f00722a2c0fa83850cc6197444c8df51bd122662d28ef11eba3be44ed89df12ba278444c89989df31ed477c4f5d9e363c047ad87ab124a234c3068c331eaf277c34489e09dfb3bf44e14f3f9e023d6c3098f57119e3cfc4ef4f5b92ae275c6ba8f59964a32827abc613119e297408d8d7513b93d3e4d9898b136226d44a786d91bc93d2e7a786591e953d563b48775130d3d4e75687a89ea3096c129867e9e97002c2038365004a3d2a778cef113b61d344db4f4f8016100401284791e973d2c7a6c12f024e) (ReplayFast.packedGroup 6 0x7e68c89d912b6265c3a38b8f003e29ea68cc76f1a32255c4818992a06f23d437f4f8f933a3e3c4d5405980b2270a81ac2c105760bbc03c4e2f9c5e29ea819c7690f0d40c653d8abb16c540be36d8b62a05b1da43c38fc712be33ac4ba4b8f83562e3a815c7871f8e25fc4af8b9112e940a67e3900712bd409e3bc89c3172b1e1c3c18b950d16261453d8996a04b1dd442a8c750f4d3dae7e18b251ed5408e4c189df13a226544ac82e31281408639083c4a03f146c6dc4ac18f561b8c560501d8d161bfa80dc985005a25c280cc983005a25ba732ce6512e1405e4c3897f0ad625e280acffb0f4d404e4c68b6312f540460388eb49ad3116c6b44d6184f208c20fbc1f71ac1359e22d8d669fcb3f9477c500f98761522806c45b0b6615226b0c67f1a0a1e72182c5b51ac1084e38182130df9079e1828303047e079a805c0cb005140264bd805916ad401e1988974980f03e4603500592f626341b78fb09afb040c6be405980b226ea801cffd00714006438887a83033afc0c04fff8b6a3fda7fec67d04aa1a0a7fdc6db088e2612723c9731c8e25b27f3c18502dd3f9601986f31fc9313e2a4845b0a0a313c7f380330de53fe606a800c9fef153c2f5811d01b53fd60c882ba9fe7046c4cb4ff184fa0efa7f0cdfd12d50e961d28edb1fc21412719c5b51c653fbe1ba89749fdb07c43414fe5819603547f280289fd701ac0064fe98a923f842a84fe78a9a278c0258fe5999e0032711c2951c453f860948ef89f970dec4c34d4181722bc46a080b49f1310b421485e89ed7261c4ef86e313ed3bce4c083731325342e36f8403090a152260ec98706e62662560c98306e62652389c58315a90ea62bc8ad4874b1524627803517090c36779878716fa2e52099c63d06da0ea424283a502660f541e98e9515821c4c30e83f107ee194c32d859d183a008c6858039071a2f6c1a185a31e3616cc2a984b1061a12cc118825f1efe3d7667087a9124e23e438189c09a1715541b683851fc20c641848da7069e154c7dc8f1b1ede16944e18d0b0f0d3c4652e87aa983b0db450c80291e3603442bf85531dfa16943d5892516463f0c7e589aa8e270e940998e9515820f4c1ea800b00120ea4242855507b63d742bc85850a02160c74583ef0e26136c60e8039071a0d0c2ce8f110961307678d8efd1e960db431e86651ed606447cd8c1d13853dae1c282fb06da3d247f08f6b061216942a94713874a04cc1d48f5d1d1614042bc8e951582002c32f8f89071a0d0c389819d1fab0ba415e471387523d7474583a502663a5456083d507a615e47c4838d0686160c2c2800b00123c443894f898ea63f527aec3a502663a5456083d307aa0ea424283db08123dcc32e86630c7a3d74011859d0aaa0db47b48ef10b463e247b7838500723ebe2d984b09f133c6c7a58f01183a28ec46d8fc29ed30d3c3a987969ebb0db450c80291de203442bf85531dfa16947ae4133874a0ea42428fe302663e2430e8f69037d3e2609983a9090a3f8c1d284071ed33f4c7454133875212147f183a506da3f9430e865b037e15e428085831d162b047a48f1b1dfa3da41c68343026615144b3831503de3d4c0068925009e21c40408295058e0b4c4a841338c7a0db432d85830eb61d4c745838d068615e477e8f1b0cb2136c2aa84151386259c3a58fe70b4a150c18a81ef043a00341e3804f026602047a98f89124a2444462887116463ebc14a85c9059a32b40d58b5b12b53f9e2ce8fd89ed30e941d484851fca18740df85791ed13f961d484851fc60e942aa83db0c7a101c2bc85010b063f946d3875b05793f9677e8f1b1e020db47cd8a3b12463d4a7f1c6530cba100a7f0c253049a08c27efc68b132d1c4e2a9830d061208c439087129d2b0f543418f5113ca0c342a9812f1d293f763068a2111a2246447a86ff13c22df44ee4fdb83e61a0a389c7130462336c3878fd9896200e27ebc38d158304bc5604f69806e00cc7b485b7162200327eac0371e4e336a7e9cf5103e619fc341845b0de53f46341830d0aa53dd650c834f19b13a8e4bd880512ce1d2c4e146578a8219f425786f2874b195c30e83a9090a3a8c09783a507ee194c32d8f750b6615fc2be80390052094c12682311f7e282c1c44add8f9a2b724e9cfd113a61ef44c84fd18f761efc4cb4fcf92fe2cb44bb4fcd8afe00a27e5c99d137626fc5cc89c09d470ea41d2800907aa3a8a7e4c979005a25927d2c9ab0e92270a7cec6e3137d3cde4b88b5b12dd0eb6082810705810e9632b861d07520eb42bc85010b060e241d28f40875b195c30e83a9090a06fa1d5c3ab075a17c23cec16f0019195e32b83a91e6e15043ce812f071d3cde32b83a91f3a3e942808e8b07de3f2401a80330256049c79b8ccf1f893d1e4028f47130d3f267a8838e9f8f0c9c19089609f8b013c0064d198bea3462779c98114f6264a32bc3a90cae15e47ba8ef299b7096c66d4ef38752195c74585830a0215e4242855506da0f6c31e8fc507de19743318efd1de60e241748a0b15e20b0e161818b00193bce7cd8ef29f8b0ea47cec4850dbe3e742014fc19f8227543df89989f831ee43db89909de71de440289831302261c3488c1c83831f5c0e04de79dfa379a681c747137922267a587791de61e0c51d89171112234c30689811326276468189569477))))) (q (q (q (ReplayFast.packedGroup 6 0x3c1c78d863d0cb6338457887a69fef33047c64fbd8b4a0bec1ed863d0ca6197c7848f1b1ec73c944928f9d0f4d07de00f8f631f7a28942a4854d0c5e035c115845b03ed3ef67b1801f02663fdc42c8351069e00a423c8f8c90b33d8c099801f1fee3e3442c8133003e0b0c23c854706ca1b7c74f842d0a0a040c54948598266007c16186591f7a3ecc23c8547062e3a7c0f987591526040c42c4f63803e04cc5de8f630266007c5de8f8d0a8e0c427fbcdab0a8e0cf27dec55106161a0a7b3cce10f4d3a362a4854d08f23a327adc37513292f3658c86d91799316e0f7816e978733845a14bb9852a259a578d04f1249072e0e5825c91870cc45f7433d83f60c5a161c01f02660cf416184850a023a2c3c6cda717863d22161c759067a1414036800d07b6007c19e8df50f1a2bc46dc81330a0a230c68585a50dbe36ac161807518b6100c0138d290b6e00dc2578bb89e7f38b478cc99306ea3d6a5dcc65f0ea61d6c7b38bb905150b0e78d8f010c7a3d2c77e8ce10f4e270c16189bc918701b403a88c295e30cf428c8a5300da01d4099901f003e1e3446186df0806342c694847f0b66003401c81f5061e0d0479f48c387f2369c0148e9900191e3630e83ff0eb636a2212c3411e310cf619e8ad50cb22b9a056c2c1015a0aea19ec01f02662bc46e18df507b618f419e8407080a3dcc2128ef1004a009c32e86631f7a00346d58ff706320d047808f4b1de2314c461860d1442234448c88f50f1a25744f089df13321b5c5d24ff7861e05ac81a478d91721e344dd856b1365230e6298f011e963bc44ed89d912ae264c4eb88c30ed61b5c1378a3b206d3ef66e18df50f3a00346d58f011e3616747d7803903ea0c3c18c834105263dbc670825d034618d472388db12263de2621cc4313ce22e27ddc0391e8e3164125872a9c5b25444c68e2d137d1e7606b85b50a950cf600f813315e2370c30e8653037e009481a8319184e370c6fa8f450aa20c2c7d2833d03461e7219ec63d19c23c6c7b789bf1ebe2dbc73f833d17de245c7b8cb23106d3d7e4928b2316153d1e7af80389e8b36ac0064f058cfa3ff43794af188f20d946d3861d061e0c447a480d913c607bc7d1401f9db2007c389905491133bcc7ad46ef900a406480d89811292257c4ba86d90ddd007e4448ed915e2007a6f3cf9b1e452bc632e86df15e23f8a34bcfc10d2e313e7ce9012803f222476c801f0dbe100c578c4850eb201da214cf0513810b0e49287471ee101de7f48504803f01dc76c86631bce007c44483f90cc63b641748a0b15e210a428082c31d1510a6444842d0a0a10a4821401f8cc601dc76c8de700ee3b6462785551dfa198c72383db0c7a007a723c9db13c225744cc8e2b8db6379200fcefd003d33163ad904d04560af200fc9c1003e046c4c04c4f80ee3bf4331842d11123b641ed863d1b7210a467090130d2f3dac492892b11a62c8c3fb8daf2046310c7fb442991120fe4216850500ea00a403680771db2313c0068c3b199d0c167de8cc512e101de444851914a63b641d480770cba0c1203bc8890a32294c76c83a900ee0c1636f8fe880ef222428c8a531db20ea409983db0c7a10a433183f91e8e1a5c3ec83051f1217cc2d285b3029a053c01c802900ee09e400381b31eaa3d14723859d1c55391e7a28e2303da097436a8e471dea276c4ae8fcb0bea05f416987b11676248a34bced91112146452983a920863b643318f471eaa3dbc44483f90a320ea462785a51882414c492887120821a5a7a3c88907f21464529813300ea00a47a382e914161f641df822505753d1e444851914a601d476c83a91b7210a479fc75308cd222676c8ef1080a197433188891e7e3bf47a34f3f91123b6420286630cba10b47b98ad51e7e1f642f9814f1efe3d16711905320a21a5a79fc8891db21014331865d1ede411a444ced9080a198c32e840715aa18f47dd83db004e0d9444482e91dfa3cfc15d819b02d61a0c4e18f451dfa3df47fbc37b1eb53cfe7aa8ef1063240fc7a58f6b19c21e1468cc91712222c8c52e89f71b5d22260138de91dfa3bc468c8171033605ac3418f011ed63cfc444837b202d3eee76c84050cc619742168407004a0d947b98ad502663eec418c66305d21f647c48fe90aa220c40038c449f772b541b28407004e00946f482931a32066c0b58169000e1a0c7ff8ff70b3a16cc12e80389db33eec82b87531db1415e7dd865915ce41563a98794a09f2c8c7dfc9bf161606ac4a84fbb8c3a3eec7df8501209a413a5a8cb5116b5414e711898713c225744b98fcb03561b6c4fb82d31651414673e8971128e24bc0d586db05b60dec59489f6a09f15e47a0503d9dfa40f2826c75b057d3efe32d86531f7e412e7bf9046a0932cbc4a350479f56270a822c94712162582821cfe91db62e1401a8ef8a08339f47f2c947171e25820fbc1f700193efe7dd83ff0c3a3efc1748a0b05753efe7dd86531f7e40fc6948fe4a07f3ff46b48b489f7f187432986591f760ffc7df8b85006a3f9281ecce1202640ee492903990e240127f2cedb1df21d642824fbf88b6135c3ac87530eb614146dc82bb00ea3f941b384670a9a088461d867e9f7718740df86591f662b9c32d86530c3a3eec7df86591f6618741748fe9057d3eee32d86531ede37a47dd8d199fd20b0234bc69712bd) (ReplayFast.packedGroup 6 0x195c67088991f0208143d3892911962b7414882311992259c4e08af1182f1d444d54af19f9220147e7489983961c8450c85430266281a390c19d03961694242872111323ddc60b84090cc6195c5784c3387861d841de4c179132072c7458721033a16942aa8c3b182e270c4df8ce11c7226f241ac1cb0a8604cc41a4c17839615044f2868103e6007a44cc721033a072c2a085a50aaa0f6c31e85791c663bc47fe8f011e363d9c51d89228e4306740e585410b4a196c3908c3b0cfa2bc241aca07003d1c8632c865b033a072c2a085a5090a155409985790afe16cc2da85d10ba610040148f050072002c78d859d1ece248c489872110623e94813483184f20f0c0d9822104b91c8632d8dd6833b072c32984850cba10242bc85831d1614047f1800b0cbe150c2d2813307b618f47bb87211b4208146629003033a3e6c40282870462405c18c8c428e43072c32984850cba10242bc85831d16140432f8fe3140a07cc10f904d1bcd07de4bb894d171e26220e5c1f707aa41540e58548860b14846dc42fd8a321c720e5c1cb0e4207dc1ea885902660bf401b8033060a16da1d2c07915d50c161d282fd07aa00241ed863d18663dcc60b842d0cc620d43d98f6f0be605344188304906b18f42a888351131305e0198c16988b3c047874c3385fa0f54005800907e20fd401b84d70cb630cc2ce8551188a008c101829303660972619c8350aa128fe17482ba906b1f646228f2b01ea1d942f943a585fa00cc01b85b707ee14641d242fd8ef216941ed863d1c663bf47b18f1d13863bc46708f67138220d44bd89bf1866248c17e88e7147e26f278ec65b15e33bf47ff41cb8e42072c77e8af087db3c74005819d0cca0fb46b04af183ee0f5439088590b4a2bc2811c65b1e0d3ffe78d8f67124a18f48274f6387ee3c1a0e5c7211efe072a605c34105d23d8a0e5c1f707aa34a42d9803910b204cc78d855101a21c842d283db0c7a302c0e58fff0cb63d2c7788f011ece2494787c8d31e1d3ffe1ea8d290b6600e42a880d107b618f46eb889991323c64723811b1cfd375e00583f50b3a06cc01481eb04ba0fce113830e83970f6c31e83f707de0fcc014866504ee16740e583191b4e3ffa605cdd718153d8e1878249077d302e78e8ef11e96169431e83db137a26fc61f88cf1816270278ec61d07ea358674f8d610051375e1f98c0503d600a2390cf1d0e423d0c0fb83d510b2375c32e865f0ca61694005800902660f6c31e8f632046102401280271bd2066c81a9002a0471d640fb83d510b2375c32983a4a02f20144c350038ef2270c792892515813d8e32e86530fae3d8c2048025188a1542621c983188626027b1c0770eca1544795cc071889375e6eb8f1d8f921e5277fcbb50781375e3908eff1f82197c32981f7001619746eb8409004e066c6138eff0e420f6c17d87d31e113bfe329865d1bae102401381f707aa34a43908eff0cbe16dc01b87531e553bfe32e865303ee0f5442c8dd70cbe002c204802703360f6c31e8c271e360bec2d28f631e11375e0fb83d50aa203441f980291a522164390813307b6375c7e082fb0cbe194c2d2863d0b6e3bfc6d38753061e087478a4eff9e363c2479289251d1b1e9c3718efe9baf00a43eb8e9f050e1d6c1df47218faa1e540fb872107aa16d432e86531bae305e60b85509baf146403b472183ee0f542da85b300723ff4099865f0cba194c00583db0c7a15440688dd70e423a34204802703363c747fbcf2113853c7617d8c271e3a3c227dfc99d1f13144c49c4f1d9de23c044de8f1d119e293c7df4e8d8faa3a3417d800b07b60fcc0148c0504f6054480f819d1e1208c43dc8319132626544a589610d220b4c14a89009e431ee44c64dd783ee16d42d9803907aa154406881331ffa194c32f865d0b4a002c1ed863d0e42176c6eb8409004e066c79f8f1b0faa0a04613872b0daa3c843d34dd785f63c6c3ea83db07e600a413d81eb0e561b546028151203e3c247928dd6980b3a7c187472187aa154406885b50b6600e43ea86530e423dcc3ac85f28e431f5432f800b0a320fcc2f9802903661c843868c048e3b1c742f54f5f94ba2b0656087a69eaf25940be894e9e7b1eac77f8b191cfd35860f58d60839707ac0e582309e5700e41458f149d1b09247464f15894212bc3954eff95662652746c1eb04aa3d5c01448599a5235a480141f7803e07dc3d9879510b228942a48e8d08f23f8c77e8eff1f123eb45c286df03de00dc78a4eff803e11e47f181331ede00341a18bbc90b307dc3d987951efe007c1ed82c303ee1ecc3ca88591982370c006855101a234a4099863d0ca6197c7f1802708fe0684795830f1dfe0daa795c2fb03ea00e42d98f091e7a233c5278f138f6e3a664e88f2b161507de00f81f71d323d7c2a4854d1f5a3a345c2830b045600dc7898d0b0cc63bea7afd0551ebd3eee168839a9ebf007c74c81f71982154416183191fee0c2c2d283db0c7a3eec7af8fff9f3620d678d8f0119c21e9c492892311a6244c7bc88349ebf169431e861d02de068c7af4f399e363ce27afcf1b1e062d4c7af89be9f7707dc00f82c31d323fdc66085510616034469486530cbe3f8c013847f06d6068477fceff1f753ef634889be9f771f5c7dd4e9983ee007c16181330f363ef47d68e991d193ef62d28fbd15e3)) (q (ReplayFast.packedGroup 6 0x25aa836ce9f1d1d41ae14482e50fb6282c1df502789a2409a44fc89f0891280e1f288d114c2280a82bc4f309e2017c580502b8d5e415a1f6c7690b5216ac40e902b0ffe0fb43d45069890e1b42833c3491fe91fee351832917c108c600587fa830b06140f8823085e30bc40a783c6a0cb216c317506381fe17ba830c4571b55417e08280289cab28ec72a8038a0bb398422b8682a0b7117430e88cd0265416606885529cc33984014501b89a2406a82bc349050a07cc0c88230a0ab33243cc504f914e413a6b5c769122e04441bb8d6a9bdf12d43518deea09f27a426181350b91413635083e71bdf279c6f74333896a279c19950479d1618ba820cda71d1d40de664879aa057207464550278d5a007c80d43338d460ccc5f045718ed216a42d589e9100215c419a8786835306a43748deaa0371ab422b8dd98af6122a19cc3391bb1405e10f8df69ad7376c6b543e787ce1a8430650138ad204e42e64b7d89320f3c20842a980be0cbc1544aeb823a28f607a815091eb239c4898b7d15d628f217fc92305fe23d2758c0271d61400e03685089fff3ffc0cb8a191a413ffe11586b1031e332422b8e70995b28643cd4b0793ba274465686fc945b0a747948b070226010c5164fe393ee26127efc5b50a993f76475892698e311746388dd31fb3154c07d8cee88db186c23644918922126447b8b23161d3f3e79f8e8b0a2d2e5603a8b949f9b3f2c50f4faf864e0a5c1804f7586f63ec244fc89f1a2d3dc630c801e9ed70c9c3fc4e739ed239cc3b489991cef1b6c73b4f698f561e9c36d8e7e86870d0c67e4f639246244c4e1898d13e6259a79fce8b0a993cde2308dc29e630f64006483184563f4c4188d209e073dd43ca4ed9869e286270ec1ab19420a545188d249bcf29746ba89be9a3337d40cb8a1898e311741ec867d095a3c125f7cdab03f605bc22d867f04b21bca5eecabd0f512e56745850888a715342a480d108a600a2575c555087e152251dc0d9144a281c18885531d16216c083847b0b4527be4f7800c91eb244c5f7442f8bde10bc2f642e785ce3b42466c6ed03f219fa444cf5117b9216e2bd8fcc8c3b116c375867c885b0cdc3c343ed8dd2202a13ac80b10b609d2186c22b1d150a460138e1c840b0c4418a825303fd072e115836a833b0ba457541338072035c2a9401f826622640ce801f039612141028409080e198c6f383650aa615f42c480090c7a3c0c14880db006a3c144444291839604cc7b48a18826704cc00f81cb090a081420486631bce3bc42038009085a3dcc1b2819d0aaa18f46de85530afe036c01a811d1e0a17c47c087b30fb23dac6708d19061904ce00f81cb090a081420486631bce3bc42038f7306ca31c40ce855502660f6c31e8dbd0aa615fc06b80291fb61674258803903d60a443ec8c0b07d90a462ce8f4b1e363c047b78a3b19c2236c47a86350346097412f8fdd0dfe2762102c1cb172a15f400f88cd1db206742c483d50aa612146f388990cb6002406d80330522002c01a8a190c3a3c0c7828205046233246d7c967182e3c8a5cac1cb090a067400f88cd1db20f541f88de70cb600242aa81330c7a154c07d80db0052168c01a811d1e0a2e543ec8e7b0eca0f0411383c4972b3e047b78f6b1b5e3e945ca4daf99c2245c4888b2314ba26345b18dae9e1f1d643a98e7a815b33240564d6192a226fc0d58f30919b194c30e801f033a072c2428555026618f432d8659037e00747d9800907a6154c07d80d700523f6c78e8d610afa22641a78f0302aa33643af87611b763e3c4e089bb133a263449c904f097e04ec4664d6181f616742aa863d0b463ee47878e9f1ac200e425884b30bc630cc4e0825f13861ed479b8ce10e053cde47a89131e4f2d6c4df4f1d9b4e40d2787cfb90aaa270c7b78f1b0e1e386e4888a5d131a375e6708ac28e1f1e1c3c18f3709b60cc47ef46978356253a26dc96f19d62652161c4cb1f5d007e0e5801f0d2e160c783401f839615e434b8f030b063a2c0ce84850aaa04cc31e861d0cb20fdc26d801f058620c42ce8f1b140e03642a280d7082a270c4b3870f09621d2c00681eb1e8e0c3c0d183190f0e270448b8f71137d1c3e2ce84151fb11a5e0ce81cb090a194c7f180090cba197c00e86df0af2160c74585010b0a13f409983db0c7a154c3878dd71c36036c01a8033023a3c9c37a80b303821a5a6ebcdd71f823cfa6ebc7d7050e3a7c1e183bf05ea2ed2387c6530cba1b7c0ce85530396121432f8fe30af2160c74585010aaa04cc4f28a051ffa3f6c36a86eb0e1e088410f8039023a30cc1608fc11f36405c3b4902b1576404a418cfdb0a8a281a0cec1cb090a375c6f3819d02663c0c7878409080e198c4184f0f833a072c2428dd71bce3c0c099861d0cb620c40df4f039dfa22644e9483180161ecc2a0857d0afe16cc2e98e331ede00a4782859d1061379e329865d0811375e0e585790b063a2c0ce87b30a8204cc7e08efd1eee0a1c78a8f270b6e070409186f50786310e110868295e326d44b88751203520d64ad81ab1e051c8674f8312833b06740e58543090a04cc3908a190afa160c7bb88350812198c32b8a0711321bbc3a98a4c911338b444446ef8dde2b665c589650e9a25b244cc7cd15b120d60e587210afa286441a800b1eee160c0ce85a5090a155430e865b0cb2) (ReplayFast.packedGroup 6 0x25ec10bc6db0bea1dd44fb8925164626ac31a899d0e9a234c1f28a4b0c1a085c0ad829d1a2220ea7accaf5133938ae1348d410cca3d644e09081212a274c71550958f96148c589907d199142066a087cd207b0ba47574fe3924a234c5244fab84d23dd66a089c09eb309a46a08e6d18521ecc4e08e2b931a254471589bc9a831f2476e8a191d4d28c66b08a311f610bfe402895e84d309a44e142fd8fb2149c0a782f51cf600d46dd426984d20bfc6a082fc9bbf27043da8faa9a8327043da865b1f5528b61b78a2c98e3046c73e896c97a7095c0db4b0f8db62782540c6db13b122865e981ed110a377a3bcc7d9077d18ce24486d285ff0bfc17e8f710b62196c13486330ef20b3c174903c8ef30bf47b882ff0eb23ac484045b18af2127e28c8502892327744ad8f591fc51126505907f07810bfe4e18a8105fa196c32c82690c7a14b417f437f8cb21d6c3a987591d62216c2a4837d8bd2127c23b84d685ff26743bc8c71138233847d38fa50f6a16ec4bd89ab12a226fc2fe837d124a248c49382ff1646239c47c84e109be2c3c0d38c471a5a1f9c20788a108910df63d387a906fa12441bf85b098e33bf44e089bf133a1de44ff868b19c2016424d84bf13752a0617e82690c6527fe3a489aa8c67196c32c801d1ee21d6c3ac8c711d6211b4313818f1ce2116c22b8633005200cc006907f00d2033c6dd881d811e013a319c6f32121126e24d878287c72c8c6b042fd9e0e09a64e1826905fa0f8c32f86530cba25ec7e0801d1f4212d4171c9bb12a2263449c82e315022e3a25ac07305de14846a043e38ca626f413482fd0fa619744ce897b0e8e1f5c13482fd0cbe194c31e8fa113fe26ec4a889390a2a0dec5ae82db07c63ec4437887310e223444898a2f124a12d440e863293ff01cc2908db9198a3a2a134c6531de209a47ba87b9131a194c4ff89bca043267454ec5f515393dd63298f7513793e262fa8f8392a226344b382dd052e2c827bac97b0ca6197c134865d1de227fc31e899d0bea3bc47aa8951135626341f29097171e3e0c206886f0d42234478fc9131aba292c6ed817493ff25ec32e899d0faa197c31e89ff17eb1f5432e865f003a0bd40a78527016e17c46dd812b20412a764a889ab1272259c14b832705c22c824ffc9ff1f1226aa4ffc951135624e4470c3e516b920e60a78527016e36ec09583c08ff70f9415e82bb00a205c454e42698fa6197478f897b0ca63bc431e8269133a26ec1f6c98d06420dcc15189aa84d33c7c4bd8f55072204f632e899d0cbe26ec09e826907da245c438895105b63dd21f6c65f0ca63bc44dd863d1072197c3298ef10bea26ec40e87fb0cba3e3c31e88d10972254402c83ec84d3194c77885f5137619747c7863d11b6238451788d11226232c49384b900b209a209ec65d1f1e17d43298ef10cbe18f409e89171222246c4698b2314ba232c25c8bf512a226ac0d484b506f627fc19582a2827b194c778865f0c7a04f446d88399246016440e87fb16f61a84319413d8cba3e3c2fa86531de2197c31e88d10972254402c881d0ff604f41f6c6331252232c492887107da16ac2e3810d03563942319cbf512a20fb62fa81a90c66103c504413d903a238451788cb124e2fd43f58839027a0fb42e346338c661b9c5044269903a1fec1f682689e3f194c4de4b5d801e0dec16d8b5c94d70f9478f42fd8af229ac28c82fd212a141285ac37b12f142ce7788f01133a270c4df89ab137a3e7434883e50c1a42c64678a4f1ac142be37189a4a15b1b142c38794811715240458552a157265c5c7895aa15326545c78958a14f26f44e08c950daf1b5c4e050a59a421534851c22b01f200a2555caab12213cc625684a91e61428642d854c9ccf216c73385489fb3374c1488fd8a13f40244b34fd988ba374c7ec8230a123424433f4c478bfa311a84ec45b121d284e22d8b8686cf284c1108366a137048409580b69ddb115c7764ecd8ede3b3284cc4890a91425e5c78a311cd1425608e8ef8a12725e434b8c669f5f1dbc7d750919afe189a279cc010c390a8e2fa876f0ad61e1c48b88d307ce244443b88ad0a1e0f945258c8f09e213cc351874309be0c0c18080e502ba0a8a68dc3210ede244c43c849d06021a1c68d4d639f8e358a42cc45d10b12e560118b94a11f270c02c898d14f625ea846c5830f321e541a68cc9090e11f463bcfe90a11104663b8410a117144416f88d114c2218c4408a4915ee332c11c874318dd42264fd8589210f285c3cc50859b7e1364251867ca10707cc6e74dd594321e3c14183be83a31a243b88f6716d62f3449281a304be234c6ea81d0976f09445db4c8d8eea3234641c77519052eb60388a5284ef1ae44428277175a1a0c25486f2981303446048e6085cb0b941ab8ff5143139b6736868ca1033a2c281502f93c226648178986a0ff03f407f82bca0fb15ec26685e88a3f147c6dc42a38ffe32f415187dea0f71ab48305079833605ac82e50778f9e2c4a501ca030c25418e38a9063153141d614a87710bea05f41698ca109da236a839c253062112c622784b10915390614086ed1c8112c638284b0a0e307ac1874ed78b062bbc6f0879515322e0407c8ed6886b175c0a7843496073a7c1c283c289db234443184ed116d280e14b817714062c0c45b4bbf8ee22efa837c97f052e))) (q (q (ReplayFast.packedGroup 6 0x3ee44bd880502da1f745ec82e282db3ee47e0808b04d2201460e852905ee005c5ec8d130d523f6430e86230832064c21d87110e4619fc0b686609a273ee47e084cf211d30767dc82e3935624e4171906f1f8e264460e896a96bb21bc802408b8116270a292c7d50a461d9c2928d0094b31f642938c9c91c30eac26380388117022c4de43d790e20a741f4883b060229640b281af1ca1022e0458f7c839b0d941eb84328117022c3ea81cd059e26ac4708e2905d20bcc4de8e2312f62c862fa899d12ce2c844a848e192f626f4778808b039a26ac13485f511c226341908b5d05de0bdc2928f8313392d7614e898d06de0c843ea8269127234044ce851307ca19044148b5d12ce0bb44a845258faa134c29285e9015e334c21d83d3075134063ea84d30be217a4080885b02a200d40198ded15cb1cbc39686af0de92386778808b039a26ac3ea85bb0a4e24e44c68ae50642190414e836f11c220a41768966839b07344bd4a6785c2299a54eca9d15c9318e3ea87670a4e148c00d85bb0bca318c4de41cd9a0207325f5c28903b2076c0b48e87033e0f1c1168bea9a0326f4134808b0faa1d9c2938523003617942dd8ef118c72b4c4d5893911c3143457288e112a1179614481d903b605a40db825904ae1cb42f283c4839b3c840e64c1d86e620a20e6c08b04d226ac3ea87670a4e3bc460e81cd0a9a15542ef893918c60b644c64c63931a29ec818891d0daa1fdc396825f18c530763ea87670a4e388c4b38c1d189f0b4416a8932983b3f1c49c805d055a21944c6837b02210456686811506050a462a9829108f635bc68085a2955717d44de4a2b8c8a268a045c08b1e0d20be41d811090530b7c02e83238646044223bcc831245073608e82bd057e37a4851408b93860164045402f805e09ca045c1cd011611da267c91114ba3f0462744779de23f042a680bb12f62634151c32114f620bc1f441cd9376022c054854d00b202ec4e187690f6e259c4bd837b15562d5a054c7d704d20ba43b3854d0a920a8c0548a0b08ae11f423b81cc854714ac08e82bd1416115c23e84cf039b113c392872f049e1bd208ec04b01ee01e2054c2bd01523be409383c08117022c4dd40db8e8628ac15e408b81b61f5c2aa808b12f63bc4689408b81b61f5c414897b01b61ecc04582ef05ee3e82045c0db0fae1ecc14882691b7a022c7d082a3002e334c21c84c90e4610640ed800b033d022e1488d6f04d20af415d81050b46122423d84810116154c77c8035006604746bf80b70d061bd439481cd051520a64bd855521810b8e4b3829705c50fb64ce89bd0c820fb2217c999183a3e5a171c9c31052263206dc55504d2036c217897b20c63f047d082ef05c5430677882a30a52344a217c767085e25ec831c9bb1de20a8c5ec8d139f82270c1bd898d14f6247449c87f705b2344a768c5f507ca2d82151cef11f8226ac1bd89c3133a26f44c68641054510be4dd842f0a5225ec171c2e3138510be4bd8fc11de2270c21789bc85470c84151442f95a60fb44ce40db9de210bc06d82e905e63b44776c9cf135e25ac4aa89d10c8641d206dc26901b60a2421bc19d2182168a0cec4891dd9036e296843704d210bc6fb85a3091211ec24085530e4a1cbc12786f5006a3be406d8007033910be134842f05120bcc83190c1820e04041e350639802168c776c4810e5d2c861938b20885f10bc29684369da3270c4bd87b71f4110de4dd897b15c23e82217c26905220ba43b38dbd085e14a400c8df71802168c2798231099e106421b4df786aa3402217c2e905221554296852b1da20094356847b1dda39c434186d5000e37dc81a83191de210bc4dd9063217f2b4c4d190bd8c92255a831d06321770dec4bd506392f6270c4de899d15c20a8a217c9b712f226bc3db87f884d309a42178b710b061d7c282854d0a0603dc00f89fb208506f64b3897b135626ec4c681bd12712e964b68947174a2582797cf2f136906f63e381bc99b3161c50c8cc9045a1e5a217c269085e33643e5857d16261e545368daf81f2153266cc269085e199656e865313a6196c3328dae982f305c4b346658ea6153a306cce113a60f8c49289f712f5153e66c90ad199110be134860d0cca1f2c2be8b130f2a418c11790b917360d8436680f901fe153c2f7845b085e135a85ccb130afa22c451a8548a16f274c84bc9b51cfe3cba83bc3c71e16048454546658c1a09a431e86650cc6197c4e08e2b1379199630690770cc913be3dd86f711321f3427786871e0233844064e2ba16e274c501c5f51c563e3c36d898d135626ec4b39097133a1a6c34c83e512f61dd45b189251246234c50150b78dee22643e684ef0d0e338484bc9ab212e42663dd89baa12f17d44ce880d137541de7c486f7130225b44e78b8b0f7600b27c4ce2b13761eec7914b618cda13c2332c6650cba2702332c2690cca1f245b090770afa418c3ca4b6184d2199456f87c90c1a3eac5b090970f312d8656f8fab0b123e2454c8b60a12f0c647c44fab930225b44c989cf17161efc0024f899f56425c4bd8f8913421efc4c45097935e1efc4c54fab9e4638ae3a7874d12c91836134863d212a3eac715866305cb06e46a082a505ca183284ac7cb0afa2c4c3ca8cc908fa4262306c9bd13a61832172c7cd05ca2a8a7bacf75054a39b43d989bd0c1b) (ReplayFast.packedGroup 6 0xc6464ac98d137624e416c844094571c4c04580850f3615240e8c47d0d99021604580ad0f9a1ecc1348a190f221e3c0e8808507960bbc15d8191110338b44de4495892a18fc515449585ca1832042c1d1015a022c3c78a1904d202141e5c1970c450216056808b0e2615543e587cd0f6625ec6708eef138226ac7c0837b13ee249449188711646239c57189bf131a24e44de8deb11821a2464a829d05b206b41638085010606bc4408495079627aa6d7c9c10ddf2b8c50189bc86e336944cb83731e5d07460458a19015a1e3c3e587cd0f661c4c1348a3103a20dc45788ce1092e4064402897512be252416886471c39125e24b89790ea2257a24bc37b13ee249443884970ea23f9224bc98b12ca0b4484943718326188a0e8c97b19c21bbc17b8ad91e02388c7c089f7124a20ec4e081d1002e38aa0e8cce113ee24ac3fb8ad9124627044738925164626ac57189bf12ce26344dd89bd214e37ac0e882d106e2125c7484a31811602b43e587cd1ed502b604580ad0afa42545898795045e42e46d78360815b022c1c5808b04d2161c2c480ad14da32ba056c08b0b0e1c4c1348a311baa0bbc66c80ad0ecd375656c90011baa3bb47cb8fb6a003274c3778bd9138238ae4de8e171c5528c604585870e26400466c8cc91e1a4204518449199c21242518c97b1462418e61a898c94630dec6708a30a0031c4c04582691ed637547768ad920023edc3dd89849bab286444c8229045a161c45882f31baa41dc0e9500195b23bb44028f978f7627027b5c713216e25ec6d2c37b03791c4e04582690f923dac6b280a78d561f243cb8de114320884502857d20de089c60784190e4e1bb411587131b4a2f6429481b50ece10e405380ab0d0605bc2a28fc49b4b1f246f086ab0f2e28646a08ad91c4615f4837822704560c6456f897b06f6369439386d50e5e40041678d6f1356259c3ba8f96a0031d9c21881da9ed7022c3e48f6b0afa2c4c3ca8daf15313dae0458adf1a821f241348f6b200241bc6b2906312f541be2c3858914322a643cb82272071418e56c8bd9100a3bb43df898c9ddb2b6477650398e5e303c26a4f6b811635047118f810f9209a44bd837b1aca2b7c6a087c920023dac6b78fd99fb226aa800c7c907153f6656c858914322a6414287970e4e303c18c822b0daa1bd412c81d3059e259c7cbc7a9124a2194156805d12713dae56c8da5900a35be4c687bf1375359685686bb195d11be3db89ae82db29ec6b2846e815302a4324864512b502a64d386471299022e045826902da35bc17480a90fb229643b385231b4a282c2bd85491f6611f43104da585760af40cb811d214102a64e18269011605b46b782e901523bf42d189ab0e9201644e089bb04631b6c4bd87f913ee0ca4195892512462c8c4898b5b1c0626fc343869d114a188c4018951032e191c59781a7046217fc006803b0fcd168e0c78da4815309a4045816d1ade0ba40548df70d96168c24286209adf3ee40b6808b1ade270c1348a591c463dac4d5897b1382259c49c832700ba0b54156886114ba1b6c3da89f69ed709a452c8e230ed226ac4bd896712720dec193805d05aa0ab443089fd10ee3ec479a8d710176148c4854ebb94b21aa4673861d0c42148c2698b671bda3aea70cc6e31aae248c5b74d6f938625ec6b78efd1f7201644e089670db63daa1ebc6db06f61ea449188791226249419387f90aea15cc1eb4c0d8a523032518c9c112a2191c5184d6f82da022c1348d6f0d5218846738ded12f63ee43e988049bdb1f5c6b88289084e1cba6dec5291bf135be4bd8fb900b226ec4b38f9d0f6e3daa568c4370a9215347d98ad10c422bb4365872d180e096c37a4d1b8fae0a2417984370a9215345688bb5170a0f1c31080f90d9505b60b689c299cf35bc69849ff8a4e36f20b6c97b131a09a4045816d1bda3e5c4ff8f6f0ed23864743829d06f6339c36a86db1a3621bc8554ce78642339a70ccf6f1c313e5e13487d51c7a25ec7c1c98d13fe3a1c3b48c3520722a5a743c19505da369254bc3730f720c844458917124a0e6c24e87a904be1a1c54b4e3d8a4e0bbc3b34ded9bda3dbc7dc808b12f638f44c643d78d3e37f43ff882d109e0f5a71ecfc704d227044b386db06de0b4471e81110d0e2194728c62302e22cfa673cb632062248c2aa887919cd38664e08f9d137e1a2c71e4a3d8bde28f42a54ded9f7237b40b64d318d5218843118fb31a6137b613487d51bd3388c4d5897b131a259c7e3836f10520b44088893910e2149c7d88dbd85ee1d9a485c54d0aa6216c7d986bf0c4115ae62782d9125d12363ea852309a61d9c2f885e91a02052c42d82e3948a1b2c112872e82db270c4bd89bb011612340b689ab1f820b8c49c82ef121505b64bd8269011605b42468d13135626ec3a48fc10ad626347ce90309a271aa431086231f66065c0c78e70891b344c7dc8fc112f626ac4dd856b205a244452e848d1381344e0b6808b04d225ec7dc8fc1100a344c6b7c6a90c42188c7d98193031239c24c8cfb30c41242e13489c1131a0c844858e8112a10a8e7d982919ffa35fc341416d92f609a4045816d135635bc1778e81052202ec151899112aa0c841f49001171d0a8e4c6856b0e923f041514291852215326b7cfc1135624e44dd82e38e9215ac4c68a7b123a1fdc70c416d9f82)) (q (ReplayFast.packedGroup 6 0x24e42238a7116c5230629184d31ae21f6e00c8db68ddf29640a782f50a4e11dc32f801d1b7515d617987db1ae1133e1528fb9052e16ec29680e9131a270c3ba8be506e60c6c3dc85730aea2154492892310ca20ec489887909c2137c2758d0d06020ac4401815d0fcd123e3ea865d09a62b2a217c993048224fa08ac27f1bfd03a61528fb9052e262c4db831b0f721dd45f28373188e215423a8923122621e408a40a7810a03a4053839912f61ccc2fa85fd014e10bc39c85a51dfa27044e186db16864022217c2a515be10bc32e84111e862012217cadf054a26f4329841119ce20144ef87b713a110463eb82f3051230442db812f17cd029e4bd8f770bfa17d439985a5054a029c4e98c3b100a38744de89bf1386196c358826907db35fc33f40a78bfa17d439982a507da35947808fab0cbe029a1f6c2a513563f04402865f082236741f68ce7099e26544ef8d4d13a10fb67e089db07da273a208cfc1054a3074217439995ba30a478042138e5a2e4c39340e9810a1694152821301d225ec4d589bb13821dd436d87bb0ea21e9c64689251246249c27084df11a62c8c48988f9213e270c56e8899137a2b8c34384ef1752230437e85fb091e1042074c97b054a2b7c7dc87d70b4a0e6423b8f8f01d111de17a85291a790e661528adf1f721f5c2d28eef01d326ec4e180590eea1edc80480e9100a244425982890cbe297459b872c86e32aec2234213842625ea18ec9f514de2e3a109cc9513a6021464a89ab0ea20a5c71285a5054a270c40283711b3a3e3c4ce89c11376263432284bf0db61bbc3ba902508ee0c7418d83730cca2494493892909be0a8c4328b2311f2232c4df8f5d0c6a34b41098d8f0b960e646af80569b3b14a400b866318ca16dc0968123179511de23b902486e30a941b84c9592f635bc04289ab0ea238942d282a51eee201432f8c9513861f246b28bd906f6029c6f78d9d131a221c3ca879906362a6407c8551094e1bd45c9872d04be3eea64ac751052e0a942178d65100a1f241bd865f014e3e047ec879918820c6449587f7192910be21789d49acb1f243298d649c4b25ec3a585a51c3b1df402c8be5131937fe32f872696c71d446ff484192462d8a02bc7510ffe200c3ef884100ae0ab415882dd0305380621d8e270879017e3a8805f0ada13d20bfc69b02fe2922196c751065920a619888289bdf3e047af4c718f6a31c26eac75120e936b63a38dac9b4b1edc6d243338e8e0cca3b5c7c30ed52dae3b88b6a8f271e4c5ed4dbf8c8e3e1a29ec4dd0a791f3e3e78edd173a3a9a196c2df065935ae3dc8d6a90531d2441445718f7e15c25f5c75120ad2d063db8b40952f1da454b44ed8e9e13b23edc7db17d531c637b8c70981330240144daf81b2395206dc73701b536b63db904c9b4b1d246f7484b80464192170c2e1109505ee321817a9b3b15f483744358bb610d25facbf514b1230e16e8e1c86671ee4199476b8ed6230a6c2c7b920612f963dc8e2e8f271e4c5f24ce58cf238d25c1c74d170531ce3eb8e28988f1ee47184c23804e3a12605c7b91c9128360fd8a0c8e7b1cdc39e44218c9210825e3ce97184509063a88240975b17747204b99870a302a0d4c64303510f9e3a383e686731d2c19c4b018e9a31ca3c6c0270f19299e28090429457144c533453d8eda14f2501c7c31cb1026e288809a91431d2473147a5852e3802389c7c11731187628d8bac8c1b1dbc79a456b89ba3b2224bc4891d0512562698e24873f0e442b5438b8b06140a1b2c5011b590c7e1ea8d8484e708bc6ce42698d62188a10bc273073d06f6354861c811700fc0f34085811602143e5857d07150216389808b010a30a40de826905460c7c61489d3138225ec36d82a513ee249459182170c8a3dd44de85f5165d085e36d89891346379470b8216863f274c6d7431d9c2e280a151c6b10c420a8c31141bd810a1c4c0458269037a39b40c2831d05de073450c87910f1e0af415d8065043e062c502800c863b09a40458085037a06146148713138225ec13bc9d30db61dd44fb8925124e24ac59188f90fee26ac4c689bb15c626f464a829d1782331c3a685f5063a0c7c580883a837b022c0428c290e26274c13481bd0d62188c13b80ad121a19fc36a84971e4509de61489d3212e25ec6148da4837b022c0428c290e26274c13481bd015a3eac7c48af0837b022c0428c291ed506163588fff0c4502b605686b10c42188c1fd819314324292056c2f70a52005c5ec8c29039a161c2c48a190f221e3c13b8185210a228421e83650d0502163898269011602b43d987cd037a1e9467080851f02270424a860d12f627dc492892310e2239c515460d892a09a40458713015a1f343e587a5010a2f1c0ca80a90c192f1e2a48fb30c4928ae17785491d0210fc8548c470d0e2eac81b449584d2022c38980ad0f9a1f2c0de87a51382021424a81cd8a5215246df81cc8f4b25ec05687b30e26022c3e68ce113ee248c43c837b010a3e044c6896719ca3ca20dec97b1456022c05687cb0f9a1ecc7c0871306f63d4c49587f7138226344dd8939037a32543d2831912a228c60ca8f0c9457022c0568a31010a1f343d9871304d233844bd8a2b004e40dc1168229138226f44fb8925164638b45d482ed178d28ae389808b015a1f3467087cb0f6627dc49587f71456) (q (ReplayFast.packedGroup 6 0x39dc4e0401393821b6c31f88d310922194591817f03ae254416e817d04de19340d388bd03920f7c15488010ffe1ff43ef801305362cc20ebc9c116462ea40d1899d0372198c196801705ee36740eb81d9039a089450c432d937624e4777832c82331ebc1ca8702802b0b7c31f86fd0dfe16f41338014815b198c6ce80ac8137217455a40158276017484585c7104a026c050811900290cb6456882710ca0cb2267c7951db21e5a260c0451e0d04ce22e813288930cf40064045814e01143e48b090b0e162450a8a990f2d01164b389c31f822b643b489ab00b226ec4c689bd172217d448b8911115a21c452e86f10ed20a541ba82d107322fdc16387a909f6011430844358f561e9c1b683a78daa31821ccc769052a0dd4168882e86e3116c82c84f28657148c32c876684fb02142da85b305d21f6432982770ece344c2eb85d504fa0a041e2825b0e5909f637a838f04f90ca619480e91e0d0ca604285b304ee03a477882e90fb216d44de8039133a190419490b30cbe318a194c2810dda2eb41e38a0b204e2fa2172c5271b7508c6118897a84ef1974136423192ce08c413b87cb0a9d09de13b80850b4a3dbc812892510e226ac4c689c30e92311c5c7868712a2196c45242778faa194c71e8f83138509b63ea852309a61d9c6cf8db68463259c04285a5135608c46a0857d0f961e5434686871f0233841bd87b1131a26f44e089bf124a1ef43a6863f09820a744698b2317e62f345248bc104da3442118c0850b6616d42d28ef1131a270c4de8039188e1ee442a8f7d0d0e1a4449287d5137e21c43768115171e25420cacff3132505663ba829d18f904fe0ca85a3027b076c0eb824b036d029e0538057027a0e644e18057014e04f409f808518760e6477e8f770bfa1ccc2d28aab138201644df86db1c961a1c6b38f052122279433f84571afe06fa09fc97b00ae029c09e8967027e1f5c2fa82e907321cfc39c80850b4a14b44de86530ece14344dd805915c22b1c223413f8bea0ba40428f2d13621aa40de86530c4216dc68983fb025e282c09f413d92ce25ec07489c3010a04f461d80e91dfa3ddc2d2876f135626ec4e080591efa1d2436d87f91c960a7422389bd06520cac343869d0d1624943ff89bf107632f48488159003e08c209ec97b010a09dc2db84af094226ac3eb8f7701d20e442d2838f04fa26ec4e189bd0eea1edc223813d12461c9448986870c6d09f632987d705d21c9435e84490d9509de3eb80e905d202142d2812f02460f0418c8355141609dc77889bb138601643db8371206509de32986cb0c420fec7d984851a5103a656e8c292101029e4bd80571356029c4e980850b4a03a44b3898d13821dd47b4892510e22e3c4a8827d15c609dc6ce82e486c736fc4a5427d85da02147bb8665032a168c0db81d31b060aea074c0e90109036e5308913116e2d6406d40a7810a029c074c5a513861d2470e40a79a82259a02bc085014e09f44bd85b30b6a169402b83990e821ccc39c85f50bfa0d8c0748aab13863bd4193802d0cb627044df86db0f4e248c48987850d0e264478240e9854a03a21b1c7d9054a148c2678339005a0d8c32c8767059e3bd47e58b0f12ba1ec45938fcc86c7276c63889d886730bcc331876680af16cc2d282a500ae15f43e58b130f2a0c641178b9b06c203fc1d387cb0e821ccc2fa85fd06720d8c53843a79aca378478043638f961bbc1b186b1137d0d8e540899313b21eb43de8925005a21945ec842e86733cb435889b080af169439985b3054a17d42fe805701d23dbc01689bd0cb6270c812892312260a946b186870c423ecc78289be81d326f43298ce7137d015e29685a50b7603a415283630e821ccc2d985b50a460e9c7b79025005a2494491866310ca244c43c84350bba174402b833913320c6c120894505ee397219cc2a5064e358c34386210c460fec1f88171032606241588029001a0144067810880af18042ff85f50e821ccc39c82a513b63bcc4c989d9178e0c9c19c8d0d0ae6015a21ac663054a37a44e143a78a4617f439987d50cba1d9c1d383cf0d0e1aa44ef8c4713290f3e2478038874f0b3c2fa87410e66276c4c98a9710e203c60788d2484fb25ec04280a70b661694296829704fa15f43e587950f321a1c1178a6f15ba30a456f88b117163e040e88463090e120c4d583a7133a27044de8ae31f3a26fc57a83e51706233c23883cf081e297447287b1113e429a1d3c5b30a4617cc1d383b50ece198c21a8551083200247954a6f8f9615f43ca8799045e0c641528b9b06c203fc0818a6f13562a2c538c4d70be6149c14b898d138224e436d824114e21eb2545c9ab0ea20a5c4e0898d0db61ef43d6802d124a30344328241127129ce17c876694df1f2c2be8799054a1e54117836101fe1a1c6b286ab17163e044d586ef131a26744de8f9d06e60f9432087b1188a2492377c52315e509f604280a704fa270a267c6ef0cba230213ec5b50b66169413e8ef5099e26ac3778a6f0ca6197c32e89bd054a4082537c76f064e0a5c15288c114de24e44de8ebb1f3a0dec5398b6294df006c3ec82970b760a943038575153a1d9c1678b2084fb0a942da85b30b4a133c7dc8a6f04fa3dec016865b137909f63ec8a59005a0bcc3b385d70a46006c01c827d078a2a2c0ec4a6f864e133c4d586ef052e) (ReplayFast.packedGroup 6 0x245a0d2cbbb12a226ec56e89c30f6e1da41d1904106ee0db449c82db0a9d02264dd801115ba270c3db876913561d2402c8391014e259c1b886f70ca60a540448f9d034a254416981ab058a19244ce84771272017404f8319086e0db420844df9962112e1f8800c886f2ca43d44411861e0c4448680d11489027e04f8786879319b457b42c592a206ac16989bf0bfa3e7414a87b70ed21d246b08b6b11b6238c2d585a9122622dc42688750c6e2fec16286930d2a112c1c082750385022632981bd034e1aa404488cd0c4634c401c890d09820e1c06b872086e326ec56e89c30f6e1da43a489c106e226fc2fe868b0e262d6c48b891912222c8c4758a5d18be2c647a9823f0b5616a44078897052a204c7488b7d0c750dc656e89c3074626ec3db876920da0db41c383851ea600e4491845b122618dc3438d671fa10b3680b830e842f309480b41e98bea19043fd41d795be1f5c144865f05e6104421b83710c5e153435780d7119a00e20e4c45b0aa1069600887d70ca62b7414482f30822346c6de8ad081131f5c32982891bda2bb4397403181a233ba008c98d137626ac6b78031137e3e743b88089138600444de8c03122229745614011935602244e1874900b200c44df87710bfa35bc4c689bb00220a941ba8d75124a248c45688711646244c6ae86370f0e376c34986950632200c3ff8819146225440d581a50c761f9c65e83c909f213c42888060811300c44df85fd1ade26344d580a7002235041a681d7138226f457186890e9a38b41ba8f0d1aea05c458b40319ade26344dd89ab0022029c0e4805913861d243b48089137a3df42fa811b0b8200c44a886430666379416b81ab1b5a1b9c3748217124a248c49488711226232c6928ddb0ae21d0c401880103d2143c827421786ea1da45fb8ab313d215c4400891d02720cd4447403186ea26f42fa876913561d2433389bb05f606e4176902b0cbe00c464786371816267448b89110b5616a4469887114ba1ea4374880f103e085c41d81e905420a7c77787e7002e0f7c09e81710c29085e1ba874309c23a441668d2505b2021a0f4c8ad107613c4150829f1a7d00c608d85f50ed21d2435086a30062249449188ad122635743c38ddb0632200c3ff8d770576213c028817103d213e441d83df0e7907a640f887106ea1d0c26f87e7035a0b34692880905b207a4015808680630dd43b487a909f62fdc55986e90ae227a4018891d1002217c3fb8139066a085a044c0a7002207244e187691ade26341ca895105ae0dd42a78653037a069c35485c10b7a1134311803901ae15b4006830701120adc2df456d87ea3a54820454f835627047a986db0c8e24944388b23169e0b120e4cd410392153c0e48d410ad9174615087e68b9727644ab86471e31170e67087ae8b8307ec2de8ee90dd600e406b831520f6369a183c0d9006a02242df82b91b9e0e4c18345bf81b2013c6268dae81130194044804e8b7b1bb40fc8ee88b13405c0cd822b1b9d14b61a6852d0ae7420c006456d83f6001c1a68db31d520c5406889fb206a3f4c83c430781b218bc51d8553060e115c82f82bc8a9f0d34736854f0ad31d5c15d454f8a9e066c1168fd317fd153e0c8852d943237d435b8c0889831af45d544b7804a008c367444d8046065c52244239b4e00a40688204883f369c6d482bd032e047410240db8e92036a1bbc2ef06ed0e8e35984571ffa3c1481f8657089a154c06c8f44872b196c74343779b4e36a415e819700de00a2196c65917ad0aa63598e6083af153c1a681c903ae1e3c2c385891432346481a8da901b2373c3b08a7f03d63f5c31441d7869a37d453686c50d8e03447308a7f11f607d4513838c83931ac468c80158c4e007c31140119356259c3a8898d0022072400a8059138633ac198891710ca075c7ce86db1382194c3548e5083af270c02c8ceb122229743b48ac2802b00440e489ab12ce1d444c680a705f635940eb8375052a0b4400a89bf0bfa1dc46ba8925124624ac432887119aa239c6ae87f718de36446a781af035a1f9c429880303ca19ca00ac6b1002a3c0c3c88a1903e63f6c7e98545062500563588d2110b2005450a429b8c8a3542133c55507360e8418c85c3156e1e6a0ebc6d51aca338435881d70cfa19fc7d981f303f6286a0ebc6b10cb209a431083fb1062285465641cd940e07fa0e4cfc11aca274a0d3c6531a690466068831681e30a5416880f1073102b64a782dd0d2e0a546924045a15a2852008c967002226f2009c8070ffe23b43ef86a705362fca008c98d135601144e984c115b226ec4e085f50c7e1b6c00984bf0a1e203434386990d3602b44698af9002102b646488f70e06099c05685ab0b5227a48098c9a815b249447b88c90232172a008c50f07ca12fc31f85f511a622b4432889b1496107c2118177081a2fac2aa856d0ad21e6c3ff87fd06321f7c43f8010802701144e086db1356274c26080131bca254200ac45720c23e32009cad90026249447b899d13821b6c31f89bb034e005477785bf015a3aac37e401593762b644ce8013124a069c2d485a5037223dc464888b13821b6c0e481390ada0cbc2e684b3039a24e416f83a30029073633180170a5238040e641c9937616a42d589c10c7e1b6c6638c9b0e061bfc2e086890d3626fc25b80ad06ee24e416f83a0834f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ec32d801c8f030c644e08fa90f6a2f145a942e585ea053c172454b81fa0f1a22cc05902e60e8c00885b50b66152c83640ed8fb20bd441c4059802201642be8f07002201642be885b02e615fc2bd85410a8616d42d985a50c0e0b140768da70cae00e2162c1f319de1a0a02cc1730b4a116402c89bd0f0224941bf82c48f0326ac46989bf1eb2270222cc0590022107e0ad8f0686ff27043de898c85fb2dac4df415b8f96022202cc1730b4a004430380451ede01646708e7301da24941ca8b2306f903b67dc89c31e363dbc739881f05fa249449584751cca1e0443288710fee1fec1ba8d471b220b4459f815b073a37440c180ed1d7d0166008804502e616d42d283a300b23ecc2a387f9071a3d4432b86870632369c7dc8f6f1ce6248c4898be113850df60548d6085fb3d9c49189130ff901163e580450f3105ce008848302e63c1a141c7d9029e149c2f6417388b200441bf87d909060df42bd885b0506007417e841f0aaa213c1b6817285070bcc32d828303262964429c01b03b5213e74f87d9148e0d0c187821d121a1de43ad862286fb15342a480d11f6620c43ac837c90631d0c5078620883f0ba4705841e82e73c6c7dc89c319c227043da81731f521e0a417c7ef137d20363da87f18ed22f7222cc0110906116478347e7852a2d8a22cc01106fe1f641d184591ba61004018845b09ae17bc2f4814d0eb21d0c014454b870a00e2018cdd3144a3d14018854a88b30e8c2bf885b19de07cc7e98fdb0a8a1c821bfc01109063dbc3f8837f1de2270c22c8f1b1e963c046708829104e386c491878311ce15542a4843f0cde277408d89d688b311642bd885b03e620346a4838d1fa61f9c6728b86901b3a3c6d082730a8a1a0a22cca250a924034317882f00722834444822b17dd0dfe3f88011090620c41bf800901b228ec5128553071a15ec01b846086ff004424187f11062213c2a48fb308b22034005818f06fe290a406cfb3087e270c78d8f6f1f72207c429880d104e1a1c3c089250c4e1fec4328171167e259a429cce11cfe3d6c2fe868b0cde23ac48c87fd8ffa263222cc01109061fc4418884f01221164006484f802215542bd857f10b6207c41ac1971e39207e4e18f1b1ede3ee440f88271cfe3d6c70d8b5a88b315342a48fad08a6034422c87430cb63c3c1bf875b0eb200740a88bd5016920c60088831071a3d4435a906490630e8c0088a3b1d1e4104418800d067a034467781cb037d20c622e8dd310b609cc7ed48299cfe0dd4414482f801a11746e9857b08122e1c48a8f31082d20a608d8992904f33843d4481f9246244c4c689c316d2259a406cce10f5220264918913131a270c3feca3912cd1fee4c58997132a1d2470d8bf08ff30cf48208a07062e19e450d47f18022120c7b7803501ae15342a985550af6216c6d08fb302423c3c3a18ef113861f9c78d8f4b1c361e0a3f3cfd303e609cc18a47438c4a08b431044cf81ae3f7a224c13301ae28ec2244133806600d409944838f9615f458984cf1c1e0d4450a8483146a17bc2f4879d0a4e054239fc9731c8a25b239ecb23165d1c4e5e18e028e0725740d58f388de3190c6ea46a781b200e402786570206372a34cc4890d9d1a5616a8b308d271f34339c7931c1d19b64c38999171e2572332d03501a2195e83983148c9b25cc4cc8e0912b918de3978725049e0a2a308c611134518a64aa86491d3118468578de51299175e3248ca08b871d0c51545bf936e276c4d483e51e11067e0cf813c8b572abc58545119f7224dc4db896506621fc2287c50f1336144449a450f8a1e145449b45a9852a20a226dcf1b0f5235d426d8f908b1310ec21c847f09b115c685589848adb264c5c789568a9f25d44a48de5130113be1638c911fdd08d67fd823489db11044974235846a3fbc3d7413f8cb60bb409f44e18aa638842a6441199c20b144928b231c2508e610b83710b96338411c8de51c2108e62e58ce10e9a3c04162892308221dc46ae892711f2249443288d3106a1a245d2860f187e0a546378238882337944ac43f592c2252c6ea899486e30b4416b8946860f0b4457e407f820601fa162c5c3177e3d6a11fc97112b6230c4ee4217929626540d58b6a83af1df43b48b451ce50696117836a814f121c2044089a112133a02cd03f00621542008c9bb135600440538089137a06943eb8adf13861edc02c8967184e0d041748b99057a075c4df82170d220c54647811d08ee26720ebcc270b82075c2c4800d202e066c3578a0480b326ec00881a515be270c3db876900b202244de85f513560b144df8f9d0d22300c71c8c8f122e246448885ab0b522674456886511d6297423b86710f5224e411f805d05aa2bdc4f48d1d17110b164dd8011034a2b7c4e187b70ed21bdc04489bd0bea26ac1c880a7052a075c4a8817d0c86369416981ab09da211c46d8923038637ac0d48bf70dce09d20d2c089137a26ec4d58011014e27047be8ae30f9a30a444c80e9068e383c27789bf12ce161c50c899d045237544a882f3148e2f641e383871af5022600880a715ba0224613834105d2063c0cb81a50ca61f5c5cc82c5040a108c06c86bd001a0fd431042c5832e063c0de81a70d5200e42b683070019069600880a701122eec4a889bb15ba270c3db89ab0e9201644e086db0c8e06944df8b5b07c6) (ReplayFast.packedGroup 6 0x16fc1c680d70242136c684854510b6089c10e831489b70bec08a813f00b200446cd8e33026616fc098838d06da18f438a84cf0aaa216c38e817313560c4c1f28f25131a245c49287b909b51c760f9867e8a8b18f400887d51a1217c439585550a1a1a1c13f898d02e626ac18987b90e7504c600880591b3604fc08a8e33026618f417d81310daa061c2df80390dd605cc4d58313058742c45354131802201646cd813f022a38cc099863d02620fcc161431393261ee478c42c380220b0c265803885870bec2df80111c663bc43ea872b04fe05cc4d58cd7034a184418982c307c70f8c29385e885873c042aa854512ce00e4161840b0e3a1de478b8a6b119e293c73489508ef31de4198898c8e3b3d6c4a888c3131918465fe8a37001600e4202c415058509fe4258c00826301640088d9b1c6628ec09980d70262004406b8527028a1c74122c57b1b4105ce4c487b90c2104ce08a813f00b200446cd87d502e609141c6803501ae09fc37a81330b8210147b2800d2036216c6d3908284ff3b042688da7062a390c11187fa848b004402c87d502e638f408a813f1b3628ec1f98245030e00e42658c0f0dd60f8c66b885b00f21e32122cbe90e4e369c82086d119ae08b481a4173822a01640088d9b0faa09fc5398173071a00d406b854d0aa6216c2ef8ec115ca1bd433d8227062905ce1f98173030e00e42658c0f048a0f8a13fc115003a01640088d9b027e3bc417d87d50a4e16fc13f836d071a00d406b81450256153405985550af615fc42d807d1622420c6008319044e1c9c36a87799e4219963b48df084ff09fc1f9c3f3051509fe0b981870072132c60785e9048b216c1398cfc830f00d422486f482e73b045f484cb1466174a08ac05900221f5432f89ff003605cc2d985b5007209fc08a82ed0ece07642ea82590e59045602c80111b361f5432f89ff02e616cc2da8039003604fc08a836d048904566cd87d504fe197c0c3811517d21de4549831703f2335a0b9c01100b21f5432f89ff0036366c0b9803304fe1e0417681d903b63b9c0d88191147619923c0c05902e609fc01980110faa197c4ff801b027e366c3c08d491dce04545f481d5045a1fee42d862f0da11e0602c817300221f5432f89ff0036366c13f865f030e04545f485d30ef3034401481a520e1174e6d0854c830f00cc01b82551a0a0c5c18781d501a2072a0b9c01100b21f5432f89ff1b3605cc17687670ba60e3451d8b970322061c332c85b0ff5174e01a80d70a9a216c2ef828515c905ce00880590faa197c4ff8d9b02e60e3401c84cb07c615fc42d8285181e088c2d4c1a5061d05ce008805902e60db43ea865f13fe366c122c9c3048a26aa22cc7b916e909164c689670b5224e20b9c0d70faa197c4ff8d9b028328ec098c08d02620504549413f802201643ea865302e616cc2da813f08b200e412285d31a9209341298a9b0e4e1afc73045d38ba6034408e86cb0f1a00a42688ac91535174e18883171b4e092454d42458b6a194c3ea8a730baa09146a48511849a1cb222cc13f002205cc2da85b300b2194c3ea8e3d1a6200e41228d49049a1cb454d87270b9e1b2c06885511f6611840058cb0848b366c12280d1148a072c702424595260c5c2bf81f50aa23ecc658413f802205cc2da85b300b2194c3ea89ff003600e413f8a9b08b2034409f83190cad04fe02c80111b3605cc2da85b30faa194c4ff801b027e00e4122827f0b4a174c6a48ee7022a076434385108ba701640088d9b02e616943ea865313fe006c09f85b50b6600e4122827f1536116406885d30d0e0c5c12881d90a230b3c5dc8f1b138619944c587b906ea14445594665931a259c49c87b91d89174e3ea811504aa0c5a122c6a9119905ce02c865300221f540b98245006e132c1c685d30ef20f8c2bf885b0d96303c1f9c21d07e5174e26586530faa27fc1f1857f10b61b2c1428c0e87c717bc575854c848b004402c817307c6174c3bc8781007209142bd857f10b62c4441a42458faa28941228665031e065c3fd47fd944a07d40f587fb88a60032122cda70696134412247818ef2194c6cd87d5007229cc48580d10d96291431081cb121a3ecc18785490bbe336a3bcc01d0ca6366c3ea85271c7a242c068804d17aa1b2c52280b30c42072c4868fb3061e15246a4838d049a178c39645d38022194c3ea89ff003600e413f8a9b08b215fc068854c88b309fc32986cb005204540c98d0503a90f8e3ea81a70d523ecc82d8ae7080213442f48527147905ce329801101ae242a02cc01100b2015c118896702e60ca407482039302261408d898682e7004402b823112ce0ba43ec80850b6a16cc2d28add0ff2006c705813f015205cc7c08ce11c66270c101845904be0f8c3bc4459938226fc77a868b1799080e4d58ce10b3a3e0405481b306320d4c101845904be09741f1c36d07c61ec222cc749138226fc3458bae82e705cc22c85d3049a3d441e3814d19dd174e1e083bf029a093c1248cef0cfd11661c786f318560efa0b9ca0b06a6115c3598e7080b300440b985b30b6a01643ec84590ba615ec42d803904f309e45814459802201643ec8e0f1e0e004402c87d91c1e05cc2d284591c662e641c28ce11e361f647dc89c30f021fec05489c10f6a2d4c1f1c3e312491fee1798ff08ff3296417a814f0a4e)) (q (ReplayFast.packedGroup 6 0xc5c07680d1034a188a099c03703f236d412c8133154e137a099cbbd01da3d1a098c659008a01f40da8130808b15f40224131807216cc51d81190063116c018857f058a216a08cc131026605cc1f883fb0c3e046400641739c0a1892099ce050c4504c609886250c4212dc0e5413187e20fec00680ed0c46046662d86ce81db243408c81ca815b06ac046c6db086d01f606b8245099d016632c80110a46005c4ff82f70f9601640198dbb0bba28ec0488f3280b30a3c0db8189179e360c0ed40498022016402480570462259c13e832912f50126008805900fa0124613834105d20af404680ed0036047418a90170cbe02b2076ca5901da197c00e408d8faa0ba404683870682309c3fc818f032e047442d82050aa23ecc0d3408d868227e41e0814f0239012603e80590022366c17d87d500920e1c1c28131022a16fc01c8e33135604cc375827f03820232099d0bf1f3a05ca098c0110faa194c01c85b3011a12a40988c0f0d7e1b2c42d814d1521023626585b30e5a0a1c1d7885b0bdd012602c80111b3601f40468049022a270c4d581330daa1bb485f817382e60b0c4de413380b201f40468049002204546cd89ab13860a04099863d09b63c6c4df86e3030e07ac0d181dd04b9061e0b989bf137a16ac535413f86161542099c2810faa2fa43968e9f1606176c2f187fd061d012614080110faa194c0248a9b04aa3012046c0590022366c03e82fb011a1b5409981150b7e38cc0c38039099612a43758f1b027e1c1400f8dd91d3e26fc18781dd135607ae78081eb11d219c434889bc827f01640088d9b011a01f409987d5022a38cc0c380390dd63c6c78084a905f616fc36a8131181e1a1c09f89bf04f623a433881dd061d09ee4d581eb937a2b4c13d817383d6258a09fc2730a9104ce00887d50ca6296400d80ad1a621bd42d984a902622a6c6078e9f17c61b2a098c28710b61522046c0590022366c03e8049022a0074098813f02e638cc51d808d176600e40e08cd70c2204cc60241eb934a268c6ea894c8267009c2bd81328383132c3ea81c1003e216c22985ef082a0534258802882e72fd42da82e4827f409c8364131802201246cd87d514b238cc51d8131011a2ecc01c84cb0e5a1c94143885b0da204ce229844f080904c671984490072132c13f8724822b1f5432f857513fe006a024c0110faa194c52c801b015a01242688e9f022a3814651411589a23a7c35f86cb0e36216c0a680d11afa0422024c72d0e4a0a1c35e86cb10b63a7c0a680d1021217bc2f983c11fbe01ec02485b30d4d02b63ea82f30bca35c203ec0590022366c09f8115026201f4376813280fb01640088d9b026201f409f81150faa05cc129824d03d616f431e80ac83d72fa43938da71cc2373c011854482e705cc31e84db015b02b44e14173802206846d384d102e50686188830f01a2036480b903482e700443ea872d0e4a09240f58133938605cc0568ad3217902b61898f211c5901f6098811500b200446cd813f05f601f437685bf135642fc1f1407d8262045402c80111b3604fc77882fb026616941d2836d049a095c12985bf0ed201f431e8f210f56249449188d310e2244c0d080ad0cfe09ec0b940ad931602b44b241a18c7a00dc20b868717c20c647b68dcf034205cc53589aa8343409c20481a080fb0bec0088d9b0b7e169400e8ef10faa1cb439385db0baa1a1c539807d1b9e0c6479084fb8ed21eac55d8be0874b04cc2d28131022a007402c80111b3604fc17d87d5074a176c26885cf0baa13ec01b8a731b6a01f40048f3680fb30dc0598bd500fa040c32b43a582661694098811500b200446cd813f05f61f541d284fb8c7a136c78d85bf1e4205cc4d58e8d04f6249226dc1f903d619fa1d2c72d0e4a09240f582cd99ae16a20f5c119180104ce098811500b200446cd813f05f61f54099863d03d60db412985bf0ed20b3438a867f02e626ac189827b09b60fd449286a30d221a843dc837109f635ac4b742cd86da336c343827f02e626ac1d2831283d704cc31e8131006e105c08a80590022366c09f82fb147607ac7b982cd0b7e26ac1f1c31307ea1ee4716427b91a629ac4de41eb8faa0f8c42d81eb04f61cac139830e826704c408a801d00b200446cd813f05f61f542df813306da0934393868704fe05cc4d584db937a2b4c1d2c3e51e4a0fd449289170ed21ee44f98e5f0f5106860198037122a1abc00681a11e8d04ce008813309a200cc6cd87d5147602441d2857f0bc6177c03e80b314e50e963fe854d01a200a413d872704ba06945e781b2859b318448a800c82671f54396827b10b60f8a098c115027e01640088d9b0faa38cc0998131074a1c3426d838d14760f8c2bd857f1b4e0b3478e44db8e0a007c3868035030e105c37a81210b82409c48a8d091b4e0034841885a874b004402c813f022a04c47198133074a134426580391b4e035c26783150afe216c80b81f3162240d21d2cd9b0faa136c1d2838d14760fcc1f1872b0af615fc42d8545845a3c721d2c7d5006a15140908d090be215ec2bf885b0a4e1d945888f1d03160e922a2c0d707e60c4450383170e560d2c42d8a370f39136e2e0902704fe369c395905b0ae60a2a098c01100b238cc09987d50262136c386838d02421d642f844db8262004402c8d9b027e0454719813305f6) (ReplayFast.packedGroup 6 0x8fe00d81d48473063431142319742324a10bcc990f31035606a84e0840727844ae8b1f133107d67f0897e83d701b40f5413982720e720f5cf490692087c18a41cf839e36ea0e8cb670b11073e0aa80fd020214120e6c0670a0d072e139822d1559070636f8684837b0bb483341b3974e0e2a0d8c583211a1e645d38d8d0a11027e3a5809e834b2e5401441a18d0e18847a54131826225b20c3c871060d05ce51a8dc282b71214204414186ea266209fc1cd062d04ce0578018826326c4042842e822b07cc357867e81d31dc43378fdd16dd026e1f2899c81131f347074085852a25b203ec375086d015e33182f71ad9013e1c380388093045478340458faa197c4ff4031802201240188057010a08c44b385b30fb20ba4074827706560ca41014031802201242918031009e34f423b865d09a60ba446085b318e60eac022404f802200c43ec80490a460ce40278c2706820ba45cc8eb706560f1c15e9017029e047418a404f802200c43ec8c150092013c78383850fb2148c1958e5b070a0e1c47040598fb2148c19c8a590fb5013e01886931e0e004401887d90092148c19c865914b2006402285b30b6a36dc26685db1d3e0f0c18782490071011629187d90cb20ce483e8e9f0ba605cc18780d107e224340148343037d00c600880490a4600c43ea865d09a61d9c027804504da38f42d98d00809f01f42da81210be1011602280110092148c018865d0faa1d9c6cd84d3009e14942d985b51b6e016432e81cf00721cb439782550599013e32e87d5091a16cc2da83cf0d7e1b2c42d80d10dde03fc188404580220124018865d0faa134c02780450a4a16d403ecd490a220e32022c65d091a16d4022404f8022012429180310cba1f543b38d9b09a601f402285250b6636dc027805994e602bc377857b0a863682027c65d039e00e4376872c808b06f435483ce806300440188089009e0164022809b1ede03642e58ce11fe6046c6f2895a81371f2c2be834d0f310116018804f00b201240088045026212dc04d8da70d9e20d41118dce8137004402480310112013c02c81310d0e011478d8f6f0cb20db4291857b099a0fec23e8433081615242d2809a82631964099409b904e24944938b2311f233844a881ab013618ec4ee409b8c8e03b410b40598022056c04d80590262369c369802321061512098c57b08ae1e746a4838d04a61a1204dc3a300b21ad442d8e6103f219e43ce838c809f022401880110136068418c834d1b4e0d247b78e471de2013c2e58f1b1ef2244452e8dd71fe5013e2bd8f6f1c8e115c6e181310d0e3dbc3b48829009e1e142d2891108a6297400683a70f5104c622b8dc320c22164006409b811200c400880490a4619640228f6f0136167478d8133027e13341fd843d0262006209fcda719fa1b3a099c6230c42063c0cb83fb084504c6670865900220ddc1778025004e15ec1fd85a3052620c431081b30a921a1c2d28e330f4e097449181dd11ce04c408c89dc826333843d38923124e23e44738119132a03b44ac41198bfa19c2076c647163d036678d8f6f13c226644ae89df1bae2c946df409b87464102044c03100220124291866305da1d9c1ca87cb1e0d01667a88fd3071a216c2da862e809f20a427d403180920044018836d009e2b6404d808901b203b47b7805881db1f2c2be87990f2a2854184847d0aa10366008804f083d026e027804901da0042027c03106da004402485230cb201147b78fb9009e01fc3b4809b0266209c2aa8923099e244c1c6803704a63ea43c283191b9e137c0058f610832195c0c680d1005213341fd843281370db4098809a80ff3dbc4f0899912e619344ae8b0f06e20a544398647035628bc31a8739086d013e00880451f723dbc024865900620db404489c302323c6c0998555099e0e340478253028203646e7807f009d04ce413892312261c3a08cc01100620db402289c31f723dbc08c81319ea21a1c35a8cef10b603442a685a50cae0c6427d4119802200c404dc38d0b6a026c35a8e6681373f4c42d84ce8113148c00b82f721360e3401b808880b33d2c67080590ed21ea44918927122623e45f08f6d1fe60cc45d2897080b3276c4f0899912e6026c4ae403180620044024805901db03b478340598062016478340898a46198c00b89ff05ee36dc2f38dba80b3016401b80310022012429187cb0afa120c3cc879501122f642d2834f142a16740e88293099a121c09f825d0366002c20c84330c7a0464098898b07ea264a098c7bd047d046611c8f4e80b300c400880591e0d03b629187cb0afa1e641a88a15099a119a02cce33090500c600880490a4619640228059026600645398031006e36dc2f085d9144a03b2018c13300b2004402280490cb200c40da8131007216cc51d8118806300440228030826701640088045009219640998033011e050406c804f00fe195a0a0c033006e050400681b103123d1a0a0c3f10c421d0c343885b08a616947b788091ce504ce024801100b2011432c8031026200e42d98a3b0266061c0c484b7028218945e783fb18b600a20c3cb8d0265050625b81a48267112c4f74131808a16d406b8140806301f401c85b3006101f62da844880b3004402280490cb2016403e8131006e04cc076800901b2195c503831706d6009442d8461027d03b626f81f5061e))) (q (q (ReplayFast.packedGroup 6 0x31ac06f87570f2d037e34386b90b9610445a580de83a3274c3cc879b19e21d8434386b918d6172c2088bd101bf08d46708925124e153c43888f9215618fc37e40dd973e00a437f879a81a701e403a8ced07de104c2818b9f01a60aec7fa822d00321e5c3a9843881a70fbc03282e905da367c4e98439187218f43b084b30f2e330c3438f810922337c5a684da80f333b403282bd05820c9428285071b3e2e7c2cb83ef1846062c3b0800d03a200d406f881c80cb0d3406e87cb0f9a1f2403c8007001214b40ec806500da0af46bb8d9f0ec21d8c013850703d6100c06981d10d8b00dc1c640658a5a07641b680dd06d21f343e587b300ca1b120f4c74d03d11a061f289348a171ebc28587aa8a5b0da403c8009000e03743e487cd0f9601941a68a310a5a0064340865706221b4c69086b10ea61d541c68621006a0744573468181ba0d3403c804b0d011b4e1a68315040a008c01382230b3637d2362c9b90ee626ec6358eef1356155c28b8f11118914b603c80dd069a01b459e82bd032e1d8c5cf850486d301e4004800700621a445128dc3200614b466041d980f2001c1a68a7f00961e346bb407981ba1f243e5834d00f237d434381d906d2334436282bb006205c44dd89c1137226f42e7863f1fc62b32362c75701b9142e3b986db13950da61b480791bea1b1c358834d03b20374032811d040a1d5c7054369869a1a0406e41d980f237d406e834d03b229b4362807506d235643b182cd8c3e142a0ecc2cd00f237d436981d901ba37d43e486dd0d9a1bfe24385028dbb27ec03a850484a301d44fd41d981ba1f243e6888500ca0d343b1875f0a3a0aec1b4801b02d6405c35b81ff04a20762369c0dd00f237d41a68db3062a049c3ab82bd06d2364c24386a78eaa0e2a2b4c5030a0a121c4f142cd80f237d406e834d004e1d5c1b4407981ba01941a6878f0d2235e403c8b9f043e15a203cc2cd02d6087c03c81050d031d5c15e407980f200a415e8d77090a1d8431040dd869a1e6434080dd0d23160c0184681869a1e5c3cc84890cc2001c22a8cc3005223ec0258c2288ab008c0828d7681bb0d343cb8799091219846bc8223173e00a4166810502d635da032c34d05de337415d82bd006201bc0328681043e00a406e879709121e6206ec34d05de0af40378cdd0062019434082bb02d6087c3e680dd006607fc4fd800d005200d43e484551691037606e8657071a0c42340c34d1d4236ca334d017057519861a687970f32295453686c701f60eb40c782048b9b04ec28a85cc8c9b169c42a449995521b9c24c86388a7f1ddc29f463b8d6234ca241c483069d18464fd879a8907285c241460983561ea421b8605924a1d0439e441f8cb61ac420f82a28c070a5c53c45fb82fa2cea2fcc65f14d114f6291853c86471d2c1ba82d1052a0c8a29ec65d16e511ce2c6850487d729643ec8d2705d21d9a1eec7d118250f56290801717b20bdc0e78035006636dc3918c190cc10ce608385a0854f01d4483429994b2053c5fa82e5006a3c3a10cc9250f61085614e8951197e27020a8cdb7006a31942f485f102020542077c4ad087501863ec85230671010613981070c4e12141ea8c430051000e4898a610eda13746aa878309e2086407784730ffe1fac010881b112a23bc1ee800300c20a9c10a8299116d000e00180410c120faa1eeca6109ba13c4239876d11220f941ee86a5042a0184020803f116e19a429e421594c213c42398ccb042a1f7a2f3c5030f2a1e6424388b08bcb3dc42d845e1825a02da2cfc4850b3d177628c8a528bb700c463545d9931a270c28b8769151a2aca2eac9bb1a1e270a2e9c9af0586108c27845cf937a1d344d545bf862a0c3c0938d488b7b0db418785ab86f63fba2d4cc6712f515fe7fb87a88aeb15844dc45739da626aa2a2c56117b9150e1ba898e8a4b232c28bc93913762ccc4c64511933215844c540c7818e3e4a050c82b0141103e0d5840f0dba18e2287c7a5200e34ea270ca071b620c4226fc5b3098e17a20c3cab306ea061c49244db93ee3fbc3d444cf8ee21dcc4e444b18e9e0ab2246cca5183d073629081cc89071e6435c8b9c88a7103420789ea812f0a5446788d713fa21344358df3038a025c15741bb94921bfc2fd820f03760602217cbed139a27542ab89b68847143c4d085131279107e3e5834f8f2e1e541a78b9c853317e430186a4842b085414c86a50c0a22da191c3310645105666e8db904e6356a205cb1f123e27da204c12d0b6d10160148a6d17550ff676984f517da155c4e643f5801202421f1c4a3095e17c21e7c2e918b90ebe32c83a78a3a0ff205cc07505de148474480b8849f0eac3108037049e0e9c39243ab8c42303c39783a7884e2bb21d2c7c914990e8e1ab87cd0f2d0e6e3e587970f2a0dae2c88cc886d30af46d480751cd50ca6198826f0f86352c1cd411186621d2c1ba8ceb0222351448e424399de189c0cb818f048639c2087c10314d90436087810d058d0c4e2fb86891dee2c62185c9310fce257a184c69d15110b361d69034858b28bc59742c3935e27c44e7429386423af2147c3bf078a3a7c505822f01fe0da2118c79904621e52140c56d130109fe8058f3e84fb1064219427b822a411a13bc5170a9909b62c186b9069e1e6a12ec6df08061a0423f82490e510916142819103b5) (ReplayFast.packedGroup 6 0x177c269806f0ae61d9c1678c6d049608fc4de85f50e8a21d480240799c4601e211fc045047d092e12581b70dea002c5b244b18f921c9c36a8e230b56037481c86610b3631ac28e87670a0e0b3c0288c6d0f62249443289bd0962259a330c7c91dae004206ec6bb0ca61f2406e424b84b2092c393433f87560cfc31146559cf600940808e4c89831954260463b891208b460086cb0da1173e39483b90e49157e24482730ec514962928b9c8abb053c6cc8eb28a4b0d6472b44458d0224da221c2db06fb06ac21b436b89520c7a151c7cd06ae32040df8cc280df01bc2e742438d1a0dac617406f80de305a0f0c7cb13fd01062af804080df26ac3a4806f138502fe2d38ca880df02fc03781e1131901be1778357057a01bc53683a283ef196412141e180ca16ac2a581e10dee274c4d5873100623d4c6358925125221c446582a30cb2196c4dd897b03ee2cb42ab8b8f12a50a8e2a581e10dee274c39880650b563d4c4928b23017e090c1518ce1072a078437b837c84870f2c202835f0b9902fe2a5806503c226ac3a487510e6a1cc44dd897b0f7614941c887cd15ba090c45a8c6b137e155c58c86d9124621e444888e70aba14e431d8443088a02fa292c06512f60dec0f0854b13761eec77786f713561cc40188f5318d626e449485570a4918fe09785b6842b30d410a454b8f960e6c309835f14d907864e081e10b9d0e961ab8a990e2e152c15e41e19f4a078460b433f849e089414541e18d76194c1d28620817f200468b880711061cdc398833f060602fc0f0463b8e661cc434781df0ce1078639b87310ffe201c645880b1106078419f830084871984358868d14aa293408382428c271e5c3cc86c7173901a6034800c87971b1c1e545db895e16da2e6c2ef0e3d171e3548ca28b130f041e3824d051906fe1748df680831ac452a8795020e00a41158041037d157e35b8795146a121431d4537923e1e9a202c6590809119618f84a90cfd0f4607c833c87131f2c3ca4355806a1b120ddc2d308c9049e3548c010d561a1c37686770dd61c1c38586750072049c09081bb06aa0e241e8897313b604841b683c7059e1194179895c88cb0a5455a886d143d0e2618a8a5707110d563548d030d56300435486750dda1bac01c81bb024e19dc1aa83d1862a0e221aac769024204bc093870b0e0e1b54343836d070e0f1c16783551c460f442328917122221c452e88770f62157c2fa883b0aa60bcc50f894712a614dc306455f859e287c179895688cb1da4343846512da0c9c6fe878b0f6e155454889ce88cb0b3c17986d50d0e157c32184648abf1da43438947064e37f43c587b70aaa2a444aa44658bea11948248327120111964718875143d0f46167898112be0bcc17a8e1f129224c43218ab50356025a1aac70b0e0e048452b434b853a32ac63341bb824204bc36a868704e63d345488e7506320db44e181bb1f3631ac1a585d50f150d2e55f8910868f1edc4e241bb86960d541c44187890a141a0bfc071020e14120afca150f92165458440b58a420bbc03980b482af14a400b86631e662f2c0048157006a10642c4411382be18fc2fa874d0abe158c0bf8cf90226184a0bfc63f02fe1a6c0dd411382be0a540c040c38062166406187b3068e01942aa85730226259c4d58c6b137626344558938822700c42cc80650226259a0b0c9b902c2061c4ce423d862a0c3c093838c830f2a342e64113935600c44dc83471376024c089892302c32b344c64113852a1d440188599018615cc63587c90f660d1c2aa8891138226341688773030e22dc11e85391656010c089808707a2058465340c3937626ac1a385db01861554018859900ca26342b98967127235bc45540c3935600c42aa859900ca0d1c2ed857305f62f647c7898d13721efc3b98acd124a248c494892b10ca224446587f7047a14e46c785c50b8e11944b3877306ea1d4414a82d1030e353c67980c28b9b27044c687c71659142e3e384bf0b990d1e01889b9137626ac01885990f9a2f6c2448347148e0db4179859b02020f1c1448c6b0ef224944e087bb0a151de6032877912ce137414a87510ee620ea3bcc7cd0bea17f44de8a55137d1dde3db85a71c951dc62c280308ec70c441a180fb00511d8628c87150a0a33ec7f54695852a1a523afcf1b1ecd1cf65ea84e087fb22b47c789bb07fa26aa37dc8a1152a354a02ac74909ba144c6a984f107c2016c02a86fa8e4707ec18a471d8bfe32ca38acd971d711c3e3118621032e29f2382c0750dbb163c282445188a200e20cdc22d0335094e4e785a7138d013e7378253009d1b4e03a85088b2f0174289817d05a60a545988a5f15f5153e32f8521183514b63a68ed08a3f35bc2b98c6b137a2e2c6368295188232d449244d9927225444ce89ab145626f2248c29d12f51046745851e869b3a2c63b42818b1a1e62123c7a7048e1eaa11ac4bf0f82156c24d41eb869e29b42c983510f31076617487d90ecd074671e901f00e633146cb40df8d6203763ca8621090a32ba069c98f12a627d44e3407990e220ec2fa828080db019403c80d3006a3be403640d380f201d406e802719da136406982bb1fea08b400c87970ea636da069c07900ea037401384d91b3e1d6c6db406d80f201d406e806d19da0194069800d1d5200640c582bb05d2274c0e885830a02)) (q (ReplayFast.packedGroup 6 0x92c0cf877302b601bc3e488b70516236c2aa8557190218a44d0428b81ba010c32e811705f2197c273824b033e1dcc777806f107a2d843fa82c30516098217cc04302b61f241748357074a1e5a145c4e707ca11144cf856b12c5096e360871711622a1a0cec11700be259a0afc36f0695056e021865d133a092c4dc815b04c201944c687cf1376139c0378557163a1efc4548a5d0c9a25ea0adc24b1372010c08b865d0cbe03743e4815b1b362c242aa89bd09ce3e3c03783e509e222bc51089511672259a0adc7730086045c32f80dd04a5045e125857314ea057c021865d0cbe18f406e87c9131a26f44ce895112f62e3c12d8d8112cd017e08b8a7500860a5408b815b2176017c32f895105a63ec20adc24b0086197432f80dd1b3602245ed87930aaa1a1c355871706da241416782f50339017e13081170086197c43788d100be2f6c3438ab512a1017e130874f008621bc4318a61052a045c125865d0cbe03743e4815b162a32041ee8f8f135626ec2aa831912f62544665805f160213c464182d3079a33fa0adcf0102b622da130c0dd1379096e3a78873145e1fcc43788d10bea06ac734817d1dc6107445e411781ba26f408b815f0086197c4bd8967131a0c744a841179356010c32e899d01ba26f412d804305f6197c3be83e512ce045c4a8425b849615cc021865f01ba31b4129c9bd12f6259c4c6860312a1092e3e48ed70061057e3e4815f15dd08fe2d5897b137624e46b78967131a1234559419f938e267c4a989691276165c4d6410789b2259a053c03500661bd2027c96b12be13b44b040438086041c54c87c9009e1e645c0835b1d4e2c24355868701ba3e042d5825b1dae141428e85190a1242fc1ed824b124a030c6224043820e2a643e4804f0f3203fc5c0835b1d4e2c2436186ab01ba388c7c085ab1e02029c03780310ae620ec49280430dde092a021c1070d561f240278b091f023a9c71180dd0d861e645c080a700de3c0401885731076249454c835b0b56010c0f0824a8087041c35587c9009e2c247c08ea71c46037436187991702029c0378f01006215cc3a2886b1076249454c835b0b5603fc18c80e11356092c2b9804312ce0e7c3f38932814f141428e85090eba148400d8d890016067a021cf810b5601bc71186870262029c129883b102221ec5108301135609840b8815d041220ec43d83030e8a21d4343834b058e068c021823f0e3617bc2d28cf91c7618b4238425384a604c42fb8995128209044d942618c2a2dfc53240c3937a1d3c4b340a7861625e2027c04f020e2a6408286c3173e286406e86ab15d209cc1308289018616ac0ad857300de03740538f010765098606e81070d561b0c5748a19173e15cc027871b1532041413985550d0e096c15e8d9f05d21d7414580371b6e0e8a12dc967135625444de86f1137d094e674896c833b133c85f8f0100de22dc41e89230fea174c0ce8f1704a61ec20cec06f10222884307819d1ead07fe6b78516833b07fc4b7894712d206744b141ff83fe256449685f7079107fe0be82611276250449a819d8bee193c249415b9d4a260c3bd89c8809f041c54c81050d862e7c50c80dd0d562ba413985550d821a1c2b9804f02b611542e682bd014e0e8c00580190eba101c669415b8f92013c39686d5020e1b0c5cf8a190ae603743558ae918d62a6408080fb04e61b04343819d04b60be40ad8037095a0c4418a835503fe0f1c005875d080e10ca12dc5731e0201bc1ef86f504b6095432b83c30b7a3e041d9ce23076506762b98c6b01ba3c0403780c31f02388c41d892521761ec2027c1070d862e7c50c857301ba1aac5748a990aaa1b0434387c9009e06741d143df8ae63c040378427078e0f7a213c9670ae63c0403784d905ea0f7e1aa8da11f02388c2d583b398f6092a1d1cf8f135626f447f899c833b041c3618b9f143215cc06e86ab15d231ac7808a99020a03ec13986870992067417c84550b9a0af400580190eba106421c42f98ae631ac037815b06220c5432b836d03ba00e41c384cf1e02092c49289231076239c14a896f1cbe19c2125cc6b0f621b8c4ca89d1159a27220adcf0100de3e040ad419d80de030c7c080a702b7388c41d892512f60dec0ad40a785da0af2027c57315d231ac7808105020203ec139855507b6029c56a8427099210ac004800b0ece1154027819d0186147c4b3404f80de0f0c23b804f1dde0c547118f8116c226aa0cec06f05f202cc048812b1b4216ac7c08079124a056e7ce87b0820f03743e487950f2e041c0ce8a4d090a00a44588a15044208ac1138e230b561cbc3938c0f0daa056c76b84fd0b1a1404635831f04961d9c81c8683059e10ac7c086f50f620754019892505f205544388d87010213ba0adc48502b600c4269859a833b1f243ca87970962009c231819d0b22161c2ca84810e4a0ecc03287c90f2a161c636859118d60e8c2d586d50f6224942ca806f0ae603742488cb513790ece3e487250daa15cc63583190aaa03742ef8bdb07660a243b38c6d07be25b44ab898105a606ac1bd8f9f18cd0f7e2868e2300de17d441e8813116e1fd443089230f6242d45b083df12ce25444bd82d31746332c67f45df820e18dc061836089631f243ca8797020e0c6406e8029199222c450a82210456089c711872f0e4e303c258858d0afa) (q (ReplayFast.packedGroup 6 0x6ac1698e4b19ee126c48b86010bfe223445688710fc613e401e8df281db1aa435883af13823dbc0088e750d0e03b201ac6a913821aa4358806b19de1a1c00883af006a1964658862502d60d2c1b683d10b790d2e34386a90d6200447b78e7501d900d67b78af11ede0b948148e7500de1e1448886db00690b364c784dd13150a9e3238950839b01c429080b28213163c3b040b18212013405840fb938625ec4a889031319031e616878280d7073403583950d66004467786b10d521a1c06380fb03f6080e1ba898c83f73dbc73a89c101db1b6c3d48923124e244c47c81f90c8e03b4101898f1142262a0fcc95d129e22844a940fb80ea163c28c82cd1e91031e0e686b300d60ddc3588da7002231ac3548f6f19de031c18880fb054e0d2a063c06b039a1acc1bb86b11b4e07ec4e186a91ede004473a8cef0d0e0db41aa835b03f219e41c6812b018e00341b48f4900ea0c721b4c6b1002231ac3548f6f0c3e186c1ec8417074e0d2e217834a86b707341b686b300d61ac46d389c30d523dbc0088e7519de1a1c18a80fb054e0c720fdc1fb031e2ef47b0823c86973bbc2ec41cd80d60e543598da70d62004435a8cef0d521a1c1e782e9184e41fc15e81cd13c61ecc3ec831106da39d418e89c285cf261c4ae89451f960a745878442811b01bc73a82cf05d23dbc2d582e505ce02342b089cb12a6191c1a5408d8d2e02321a5c9cb12a625f44c786db08150b9e3c18bdd122e21c436d857080d71ac40088e7519de1aa4343839500d615541398105075a0af430f82e90eba3dbc2d58c3113820b9403782a98db62f72035c0110d6a33bc35986b10d521a1c035846d1b46187c369907f072a0aa450582e7039a1f6477787b3138610bc63585731cea0c7480a8ac7216907361e381cd07810c760378f53085e2af2154c06f1cea3dbc2d582e5063a1694635834b0966270415486db09b6248c493891311f21e1437e87010c8e0e5c4a5434b8bde1d542f5431d80de4054491891312f612744c6406b872a0b3c174806a85cb19b4593902e85531b6c26d89251246249c438891311f2424c37e88a103eb191c4a9406b8d621aa47b785ab002239d47a9892510e23ec2008ccef00f601ac0088771172a01d430f85050eba0afa0dfc36d078101ae35489c100621ac4354807b00d61ad43438e8b1dfa270c0df897a83930dec76641bf8db634e44fb8923124e244c47c8dfd03ea37144b1408d92f226d485a8775053a023203dc6b510b601ec0038761006101ee677807b006201d42ee407b99de00c430e85dd19de03f402886b510b6403403586b30d621aa4343807b1a72146426b85f30f661f644b38f55052a037428789c280d71ad467780d1037e00c474581c90c3a17743b0806b1b1a1c8a0e4c1c919de034435a8e8b0aa233c433c863f062d072667780d10d6a3cfc01841bf99de034435a82a90cf2154c67780d10d66369c32b839300720b940df81c885530aa482e42e59ace1acc1aa904085330d5c5518797020a3364536822d13f6122457484970b3507361268eb680833e146428040823f01c42c2850481730bd40a782e50bc20a6205ac07305de007405c80b5096a0ffc66e8ac5057d02d605a82ef0a422d1c08f81cd01210c362ad877683870a542fa82d30c8617ea0d4c6430356211c43788db1246070c69b81a9093209d2185c1ab05a6190c53b42a385463aba17fc5210146160c19280710c210be654f82aa85d73a2c28185051db60fe44f1428b8516197c01885190faa1d9c01882f705da17742d885791a4e3b6a109c65f05e635c43eb82890a3a153c01b821285870bb429080731b720bac18682be8573340c4e1428b81463c1a0d8c0a3138503561ba8960801300242a98fa31d8d00d652e84da8013002401a80d482e7201484c89c08147028c01840cf9a8626fa051c0a316e2033c3534155820608ac15c8360819f028c5b88a670eaa0c92052c0cf0019028e2c18089131a26fc05180431381028e0b9875502e61f2c3d9858301120da40218f850a060c941ed8edb01a2035c69381550362259c05180a517961b7c2a485a51ece249446989bd0e9e1a245bc40a58b961d3c344837516f22a8441340a3864a0da42c185031db6349c05180a502e61f2c06b808901a205546dd41b187fe29b474e41738d2200c40d987990a4228540b981b083d71f2c0f5425792c20a54145415b84ae06d205fc06f0b762014578815b12ee02fc4be428b92961fbc4ca407d8db601f2130c961128e338c1ba860884b70a54088c2dd0221092e32d8ece846b0dec59a409f80de388c11a824b100a385404f424b8f6e11bc49e897f08461f1211acf3b05fd067e3da89cb134e250c4b889850a261f120cecee5076a0ce47614195832a266209bc1370ac62874412415b80de3f2208bc93b126a124c49f41078eda08d2064c0c9062d03761cf8c4f12c1017e4a38949129625543a787bf1009010e3e4819d1b0226ac08b80430cba197c06e82f900be139c083405f80be056c021865d0cbe00743e4814f05ea0b942938bf50a4a04b42ae405f85f2010c0ad84e700de045c125865d0f9209840cf82f51f1e096c5ed87951c461554636805f1da2258a0cfc26105f2056c273811700861974777819f1c460a540448bdb12c6155471f419f81ba010c32f865d022e0be413085f509ce) (ReplayFast.packedGroup 6 0x904430886910ee21f43fa8f29060213d427b85310a6a077c0f180c0873315843e18a7a872f0b4c16d892e80ab158402a415f8356057a1c1c7d50a321d9a106c89304190de632e84d30a461cbc3b383699ca605421b0cdc90f0d05d60ba81c48543144c5b084f1053e0a8445787df113a10821adc01f0b6102d617c865f01690d2e14a817d038606a2119c643052a05f4155886710c228bc4fe8b2f0f42287a105c0310516084a0f2c727181e1bd20b1cfbd137903ce7c280310ae601bc48988e70f0a2dec1a5831901e61b8c2fe81191aae0a7414a866f03ba082c0b1897b08d2201c19d885707220794119823c869726cc45089c885671b9c15943298b5e0de43d5431d8c461c3c0cb818f02110c2632382ff943e1d0459742c58db6191c3de82c485f314846fc42e78a3235c423b801d01710b360b88afe82ab1f2c2c685190bcd01de290811f05ee028c17f858307160c9403b89fb02aa0d8400f822704d2076c00b86de85931d0431882c8858b0b7414a83750356287c21b88730e720b12154c10313f5000e53080031aa5028605084f485471ed41eb42938ede0a4a133c7c704cd0a3e3db8712851b11dc1ea425d8e960e62125c043054504de02d8136843701bc1fe41f98f7632a204bc2db012d067e3a582f880fb1ef403e419d8dda09720b6c7b702d905362738eee82930b7419440ff80de2c6a076c00b049503563a48308819b1d246e340c78b6a399a05fc74b0ed5024661480a2801b0334006406780ce0032025c04b001900ee01d800c800f001c04840b1926e24ec6aa8944815b254c2b0894e813f14444c7403d80221ac4354868700d600d404f80b1017e270c32d80ad138229644b38e75007902b673a80c700c202b2063c9ab1f7e26e449c86fb00ba259a05fc6a90d623dfa04fc0350cb601ac00886b519de1ac4354809f0a4201c417b85051d6a1d9c73a8efd18d61f744b389c30aaa1a1c3a58b7b1222297480a8f5306da157a04fc035013e01ac0088cef0d661ac43548687018e0d6c73a8f6f017d031e4dd86a90d62004477e89c318d639d4063850d00d61a1c4dc855b01aa244448d8a5d1196171401a809f00d6004435486870f4e338c3a589c10df20b3206acbc90e96259a063c035013e006c32d806b002233bc35886a90d0e30c430f80c705e6259c3b3813d03b639d477e8c6b07720ec44e18bbd0e96405449189131211031e35486b1002201ac62986871cea02fe4e180ad92ce270401ec98d06ea00f204fc65b074d00d605f83af0d0e1aa4008806b0d6239d401a809f017e3dfc063831d0fb20cac16783af138203b40378295015a26ac2b082a8815b02b44a940bf813e00d4358801100d633bc35986a90d0e02fc7bf8e75018e0d6c06a80ed80de25a4671854512c90356756835b1cea1ea4492892310e2244c06a81f8817f027c35880111cea01ac3548efd017e031e4b9895d161e03b205fc6b10d523bf4054809f002239d403580bf0e661d2c6718dc1209102fe35886a91dfa02a404f80111cea01ac34380bf0f562494491892710e2244c47c80c712d6255406ac295192d031e5e489cb0436267a05fc01118d5027e35880110d521a1c06a809f01633bf407f409f8d521ac403580d5006a027c1b683690fb233bc0a6904b0d6a1acc3548e9f177a0f0c658828d199a09247d98684813f02c41b480d506da00d403580110d6a33bc35986b10d521a1c04f8e9f017e0534619828d04921f642c48d8b0eca0d2a05fc0bf00de1a1c21780c681ff10bc03780c7938231ac4e186db1c9502fe74f87b31dfa05342c48c330eca0a3412480371b163b0a04fc36d216a0e5c04f80bf029a162461982cf0eca0a3401b84d70caa17cc2d28555018e067c7e540c780de39d417390151576031a05fc06f1cea3bf405f409f872e01bc73a8319067203fc0a483c5059e1d940ce8efd085e2014173809f12f906760ce85f3094217b20a4c0a91cea097c14680370066135c0a485b91a1105260378efd15e22ebc17340b18d520da4054801d01aa01bc1b6803500d6004435a8cef0d661ac434389c102920bd40588383072e0a3c1e0825f0632040c40b8efd175e3ed21cbc06f1cea1ecc3ec80bf885e201405f897e87070bd474f87530b1102c601a82f519de05241b4801d01aa0db435880111cea01ac35a86b30d5229642cc842f18d615cc7c783831d3e02c41de8bd5051a092439043839dfa01bc85a8fb5158e40521b4c65906da00d403586b10d520da46ef8fca86d333bc3598e9f177a0c4465880cd089503561d786a90d6633bc01a835b00d6004407086b10d0e03521adc7d90b1e14641a5c14d16bd03560548e751dfa03544f089cd161e26a41a589d481ab3bf40548e7501aa25c44b48ce312c625ac1a5c5a70a6e2c3206ac0a90e960d2c4aa895b01aa25321a5c0a913821d2c16689c513421b6c1c08383069615941ad880113d21944592840e86b71d2c1358337175d0d2e1c087830936392c48c84bb111a23e41318800859b03544cf86db0619035668784bf0db6126a01ac6b10d0e1aa4008806b006a02a41018f6f1cea01fc06a8c7512c2252c076c29505a60df206ac9c106e2098401eca391572244201ac6a90d623dbc03580110d0e0ebc01a83db138203b40a080d51cea1b6c2a1806f06ea262c4a582cd0a2222843238381052a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee13486b10522188418f83fb07e200dc6bf806a81e70bbc018841100e62ac466e406980d23f52057c5c3104501fe1528e7d20a501ae33f86830952117a016c52300fe1334016806b069e0e6c08d8caf0f2a25ec2c687750ae6094a035c523005a01fc26384cd0ece02ac7b7806b00620ebc2d885dd07de01440ca8e470ed202bc19180e8815f1c1415a82b71f3200a40578ccf14ce316c0ad8bce815f3164379406b815627044e18e7501563dbc016807f098e133403580e9015e3c1c07d82a70c42369c04f831f11122d22057c0ab011901ae055806b011b0ebc783406b931a0a54079402d815601ac2918e3d00fe13340168f071382046c057836f142a3e1478086cd042e03a4111806f0ae616f4046882702ea249208dc1b3006102be4bd877501d227040578c2f13f609cc0a5817f0bda01bc2b985a5043102be10b857303ad00b605589c1075e00d403780311f0a03342b980e903d625ec016808d8f7a095a035c68700fe13342918767015601ac53990551e0e0ebc01a80310d9e02340fd8223045e1f82035c273003201fc2638523015629cc0358439083202bc3a180350c261a62057c00b04e611540cd82c11a461634783406b84e6133408d80af0b3a01ac6178407039618ca08dc27300160fc41f784550336348c16040af815e0a042a58ad4815f131c26680af075e00d401884b70b4102be36486330752117c487407f8a460c3405589c11c7a05440998555015e01fc180803d0e7e1da40ca811b06ea05244ab4301819a1b22099c52302661d9a057c5230ece02bc099c5e90be604cc19c40af8a461d9c71e815104e62e742be858d0b26330c30982230ae6075c11e803700660a3c2dc80af0be1075e7c2825282a3148c3b380ab03ae0c042f485f10aaa04040148133087a10ec1e9828f094a12b40a8890f1c7a27047c283a70b1a32bc56a43a79ede0ecc03f430183ae148c3b383010032367c05785f3015627042d283a7069e15f42c68c6d12f601bc2b98caf01d2086601682190f7a31d21d3c0ab1ede15544e0852300fe0e9c2d984a707c639d41d9c67d01d21d2c13043a780fe3dbc2aa85a51ce61da449180e912261d2c816878704c20c64444839300710c06291833883af148c3b380ab074e10f400c8d9f015e27042f985f10aaa16442c5857b08f616947b7806f1cea0c0403f802703ae098407483311b5606540cc8c20874f00942918767090a3b7c2f48467015e0ce6632828f8a4636da055c65d0faa134c14780ab004e121c31b40ab851e02ac1d385230cba1f543b384d306721bbc2f480af028a052c632853d00720f4c24786cb080d0ce614780ab0a4619743ea83a71c7a134c021803106721684011814b0c6e17c41d986a9076a3b041f186f48767008c31b8e75080e335c1d9800b18aa00dc608835507e50ece2d2806f0ae616e401983931d821b5410c43b1804e122431b428f892a1f5426985230cba1d9c1d38cd3015e17c425585a50be602ac0378e3d008600c46248e750ae616e40058033025e04a46588ec10daa1bd410c828f0d5a368210cc5ab00f20862055c3a70a4619743ea876709a60ec428380ab19a50ec63ea865d074e148c3b384d307de0fe41d8853d015602bc2ee8eb50be20ecc1dac037006616e21d9cec107c6117c57286f50e16087434143b196ce00dc2568ec0874f134c3ea865d0a460c3600c8150851f134c3ea848f07e61cba079c9ab137225442b08110819b03cc27380cd061a03cc06683a709ce196452c803117da2714634828e874f270407984e7019a33841d381f59ede3e1401881f5013d0e9e1ca803112d227241d8898e861b00c44e640f381e60ebc4db40f38cb20c341d38a59075e03ca1d8c7b506ea02fc55d8b6e81e727043da8ce11366262c345837516de03cc49143a7875e26ba186c9c119c20ebc018806f136e26b44d9868b061903364e084e709ba01bc1d387bb0b4e155c066828f13be0a545f9428f9382139c0378f851f4e0a3a1d3c4e700de13744e08f85074e0ec44e187b50ac22d6c48889670bfa0a5440943b1874e270432c82ef072a0cb41d889d514b203621d8c7b309ce01bc7c2856116b6098448b87d9164636fc4aa43a789ce01bc4e08ce10cb23e144e889df0f6a29642b089951eb61994198896f072a0982066c4e700de33842d383a7019a26fa1d3c9731cca0c32066c9c10f760e543af892512462c8c48980cd12ba191c7e143a5924a2c8c118c2a71ac1085e2c687cb02aa127c10b8230850316343e5849f05020e6c2438cc88747244c6aa439f82fa252a1bec32914110dc64f38b7a86df1f2c2414363864e1f9a045c08b0cae153456b85508117035c514400180c60004045431b853a0df2181c55b085905063b980e992c2251c4b887bd0c8e050204fc06f19c20984056809f04de0c0c2b08f2d0d2e26cc1ba8b6b0d1614bc07443039392407446c8ca084c309841ba8f5b16a20d8a130cce1104e2034492868b10e22c8c4ca895905ae0c220a0c96106e2098203fc14100fd0c064bd8fb5005a3f1c82241e3937e25442fe86d70d163b846df41df8052365c2f4847f0a0505d614a883a82bf0c64193830f12f502f61908c2d0e8e0dbc2fa829d03561b940af886f10e6234443c87f31372267449c84b90606138c272800f017a05d2060c9bf0eea259c711805d0636) (ReplayFast.packedGroup 6 0x5c448981790aca1e2c3438ca31379011e43183270e960a5c01282ad14a221e4489876f125a254c1f4837b00a61c747d7820902ba32243ef8565107e1e2c3508182804b0a941cb82d5125900160b8817d03da2552000c9bb017e244c3db8dfd0d0e0004329800502e2188a002c0bf0002244c3a5876f064e1edc3c385551bfa1a1c031802110c60a5c1588051075e14241ff898d0ca61f5c81c828900090006489874b0ede0c9c3db87871bfa11d45fd80bf0dee21e414b81630cce00046ca837b1a19000648987b71bfa058c333874b0ede0c9c3c3847517f60bec52d80bf00c6008411b8025131e201c3f58857103600040b8817d03da254a000c4e710f2218c3b783270e960a5c5bf82b105aa0002012c9130f6e37f40b1874b0ede0c9c3c385550d0e02fc0318863052e0bec42c8047056201442848505003e147420186df033a342c0128027030a39e469484af1bba07f40e0404792261edc6fe874b0ede0c9c3c38555046e199c23a8bfb05f6296c43c829702ee182c40387eb10ae20cc0f380bb0a9a16943a5837b02b23ebc023810b0056031205fc9bb12261d2c3b783270efa3bf43c385551bfa1a1c0318863052e0bec52d8429000a196c4dc81cb0a120ffc1fb80bf019e188c61d8f7707d902fe03189130e961dbc193877d1dfa1e1c2aa82fb14b626e414b88631bfa1a1c0e5850910f20fa405d8eda80c700c403140b180422632031c02110c6244c05880bf135a271c4c7806301a60d8c49d40d3935a1dbc3a58a590ca615cc15189ca80c71df42178062817f02c44d58913064e35543da89c1064e244c6aa87b309ba15844de8913064e1dbc3a5878b0d0e218c53086530c42188c1ed817109e22dfc28682cf0ecd02c63b7874b052e17d42b988b680c70d1c5ab402190f2244c3b7874b052e1ee41b98ceb0c1a018c0108607016202fc01885f503ae26b205fc7b906e621e43a5891314720084303816301a60a5c1498ceb0aaa1a1c7d781dd00c6218c2d283910ede0c9c3a58297054a19fc74985b501ce02fc28240e785f6148411f40d3852e1d2c4898ceb14721a1c43c83731f5e077403180210c0e058c2aa8863064e19fc34186eb063e142405fc05105a20ab2058c39110c6244c193829709ce35341208d550062218c48983270efa034c4e280450161008603186f7122633ac43c83730c1a039c51c84750e960a5c3dc8d0d10c60c9c16882ad100e23b4352802109d63862010c9131472018c37b874b052e21e41b987b91a1a33ac23a860d01ce218c168880711da1a945288faf0cd6210c0ae81830372008445f891319d621e41b9860d01ce28e423a87b90ede1d2c14b8005116e16ec299857680c7244c675887906e618340738a3908ea3ebc3a582970f723434431876f064e05d401f880710061ffc4218857103220b44e088f1017e2dfc16f8063073213ac062802b02ca22da05fc15d030633ac07383730f72270405f8c9f0216221c01586e114ba031429887ac82eb1d2c15682b105ba05744e0880711e205d20f6cd710cbe0bcc14485210a3a214a0ebc533116d072e02882b102e200520d9c027004616820d0c65f0586006c122419b9f160c520cac0d71445033e0678014830b34a42db854882eb210c0c1417382e63a6c65b4173a10e1e520a8c5830f3504ce828905281b308ac13840cf8312064c01480a51e7d0336376867f03da3baa056c2030f510266350837107cd01a60068f06805b003478382e90f9a092a006c659005a00340208f8500d20ba40188099013e31ac21789c300de3d9c49189130159027e29181d881331ecc1958efc80d300c40208967138215cc7c2806f052a20bc4a8404180620034020865905d2168c01a86230c42065c1fd83f1141601a401440418cb20102006c00d0cb200c404c8041807a010204cc02d1cea033432c806f19c2027c04c80ce801b00c400640cf81b207d44e5409f81b23dbc4da894f0c8e027a04cc0d920c63dbc26e856104c2256c4a18e7f0f521fc40d58925158e0684456887107b60b2c04c84f8801b00b44e1802d1ede27040068ce11f0a01bc4d582030f52248c48989b90ac23c9a056cf271381003601a86590c4618840cb818f02660fec01483f106aa02b46d3800d062102b60669063005a00d432c8621026600c473a80191ede25ec05682e50b56033c33f806f0daa12b42518d850876148c5f6413380620c7c78240ad92f600c473a8f6f03ba418c17285ab019e0c840568571136a272c1d1886e819f252c63a831a815b39d40378321019e02b436d8d84819f09bc49040cd805a196406680cf006a00c4311862107f60fc41bb806b052235fc01b831e819f00b40668659006a00c4020c6230c4224341fd83f100d500b632c80cf00620104670802c808309a4358890d0c421194341402d938200c40168c6b008235bc7c283a51e790106099802d006219643e6869301be01041b68ce118d61ec44928b23029308c44e04133805a033c037817312f500b632c87cb11fa00b207dc8050f6632746b740cf8cb2019406781850145033e32c83cb080a0d7c06782bb075a1d5c3cc40cf8cb20f2c202835f0266152c32c806501f607dc067413385d21f3414c82bc819f33846b790630b56270477780cf1376249c494892b11f2232c3fb89ab131a04cc2ab826704de254a099cc6b03fd)) (q (ReplayFast.packedGroup 6 0x540268f711db60ffc1fb802913c6029406880cb0a0a06244bd8e230eaa1d742908133049e0cfc1c78c06809f01c400880b100623a2c0518687009e3b6c1ff83f70c3e15a401487550eba148405280d1019e03d65c28184819f25ec1bd8e2301763e1401b8f0b0402301c0b789c301ba068c7668e5f086d013e3438071002202c40188e8b01463e14284850300a21d543ac875d0a42189413b8d270b4a3ddc2a88cf1007211f4230812f02460364005813f078225ec4e18ac101ba40a449587a50fee013a058c0311d1602c406785511db611f40d240cf80623a2c2b487590eba168c0678b950a1220c4025818518a21522067c3ff0c3e368a058c031002a063c0268f711db60fdc052870e809b378c310401180e200c4008801501623a2c42c8d69030a115c014804d00ea063c0ba80a508123cfa026c03100e200440588e8b1ad2061422b8859002a033c00e8029121a066433f815112f6388c0b28f3f04fe429402680f51d26073409941658daa30ec021816482a3411c068863f067902c60388031002200540c98197044a087c0c6822b0cfe1a0c50281510daa34540cd897b13ee248c0588e0700ff01fc4b340b192f6270c0d98001028a0b5c4b040718062084c11880b100e21bac20b81e5004e1abc26a81a1030a3f6c3418fed12f60a445db8221043a074c00e8fa1096a0b041b289151f31074e32f872f0eae074a0d0c1e5046202c40388e930daa084c33d81a101ae0c5c18a836d025e0c641a4854d1f3615540ffc6651385068605880710cf61b7c22e82310dd6079401384d50d5e1bb436a8213006225ec4fb8923122607fc28185070aaa06847cd8fa1041240b44e141a180623e640c5816f036a0bb40d041ff8eaa1d643ae872f050a089411382bb1f41079611880b100e23a4c36a821300623a2c69484570dbe19ec0ff8029172a2b6c0b2c16512cd01c605882310062046411e8e8b00e206142a4867d069a079462a4071816208c411e8eeb00623a2c08c897b06f6084c68a86df03fe30c45ca80710eaa1d647d08f9b1f9e1c9410485a50d0e270c7e384fa847b1abc487867f1a2a087439587530e510466018827b022a2c1477580d10aa2022c08181fe816308c41098031137e26f44e1899d1f3a190405885a511ea236c4918d6116de082c10140b1937a267432082131386058c7ce82b9137e3c047c2823100620bf45df81ab124629744a8891311ce23d410580b1117204647bb83192052077411e420b8cbe35c410582f305120be42a7801b159d08de693808a8463084c78342198062086401384571cf218bc81f8185187612ac2438a410a1227b40254219a0da0e141c380391426116c80742138062010c0518583007e1d541c586df207e154435c856880db01b428e835d19922e7c541406d8a3a01b2062c3510d220312093c26d0051032634186851802049c0648e928413084c6b882f305121bb428e854e83ff1424282851d0dbd07960058d88819f033c0c981890812151c0148feb1f8904b631083ff07ee031c31187d50a32029c0728d970e2a141456d80fd0259039611582250b7e0c3c1c281e4818f01ac33f81ed1d26039411c80c6816f02dc74941fd8ade04546cb849e83f7194c365870e83eb3e6453381bf847a3d84187414d808a11dc055409f88ee1f5c32e809f029a0ba43b484c1089a2b1c50580290f563f5407e81be828b388c2d5897b028a06ce4a3894b00021ee442041458ed206ac7fb8436825b0f8c2dc85ec82031f543298a73016e04041f185b9025904062f1810107620b8c014412d8faa194c53980b70ece010c1f185f100721c2412a86210c4604b40d988b315cd04b600e8d970a0208ac05985bf0b7a0204711897b0253270c1678967000221bc16340b78a4e007405c80430daa05140fa80b7059e04a409641ed8af200c2096c0430faa17b42aa811192ce25444c6825b138502164b680851326255c08889da8253149c00e80b9028a16942da812f025a04a473a80b309c216ac81d87b0816f05143ea8527016e07b43b341f5828a1f5429382ef1c7a02dc0f6c70d025a17c20f3caaf0c1d075e3c380d50675072e1c2830f04920ef20e0c3c7045216220cec12f0b71060e3b383690e5905fe3ea803d034e1c94265831f0cf9046e01885190f96046a0bcc7d5006215e42ee851909a61bbc26f80fd00b2119a0bbc29f0ba105d60528fc482e70d5c3cb416592f627dc49180011385038e071836082bb162c27441598a363ad4038871482170d5c51f41098f9630ba073c5ad137103967fc8fde81a7034c2b38565100d034e3c38783066a1a8440340c581a2022a05fc6210c460ffc0c48193021200a2058c8cf1222183c3c2817106323c32031c18903261d82023c50702fe167a01fc17316e1009636586bf202100864d88561138d00064318913064e1d2c14b8063000214640108025055a014428285551dea2d5a012c00101621f6403180210a3221e4489876f064e1d2c15282cf0ece00941bd8faf138207743da8bc71bfa3de42aa86870d0619fc24f835b06d5009628c87d9059e1d9c1d7865b003a02e401240218042263400080630a3221e4431876f064e1d2c14b8d7105ce009452882ad02e20144529804716ee014c4e3871d007e0fa2029c5190ca61b74522403f90c61d2c28c8d7105ce0094156803f01ca) (ReplayFast.packedGroup 6 0x5428c87590a3a3bf401185090a421d745da804b1a4e009c02680d70682072c01c83c7050e00a422784c50915013601880090f66028c00a85190eb2147477e80230a123fa477c8d15014e1c92013c0310a4200243d980a3002a14643ac851d1dfa008c2848d270eba0134013822d1b45013634380310a4200243d980a3002a14643ac851d1dfa008c2848d270eba2ed4025820b005211f41a6881502e2270c4de8747006f42fc78089bd03ce3c4a011c6df030a34a42a484a10bb63044392822920d1005605180090f6600c41d780151dfa35bc32982f900461d7401b85091db60ffc5da804b0d96291401482252071012e07c80d10196301c1e3824d071d00de011875d0146002400a8efd0ca600c46b782f90f6613fc31087430c4a1af436580b101b2278c07e827719e218fc1e040238146002400a8efd0ca600c46b782f90f66140c28287671db60ba469340158146002401885dd0b6214642f28edb07d600dc07b86cb1edd0026018800903da17742d88519002a3b6c53380d700461a1c2b4822f045a088c187804d0bca33ec1f5804b1dce05ba026cf850b620f6c08d828b02b6316c7c58fad07de38cc2d290bf070a3a343818f19009a2492011c031001216c40f680151db63e141ed85190bba046c1ad83eb006e0a2c01180ab0dbe42fc2a48f190b4a3a34381892502c601363a38c44806f03dc67d87150472012a011c0230011005600a80090022008e08d8f06802b002400881ed201a00c428c85b10bba046c1d7807b0bca0ffc05f8015063a007448680d90cfe1bcc444897b1c463d548298e7d026602e40744011806214642d881ed002201ec2f28cfb07fe171c05f831d121a031a008c0310a320044022865f070605e417687ec802300c428c85b10022047c0a680b70add004601885b103da40345b38519003214f43f686df0e0a34a47498c56801300c400483af0a3a004401b804d009e017c78380230aaa140c28283ef00ea3e640148c0103e2062c0668efa80470024011804d131a00c41d780f30a3a004401b804f1e0e017c83189c3137626f415c893912a205b46f286d5023225ea02fc031001214740088037009a013c011866305da1d9c3ee805f0ee23a2c2798c01037a3fd40c8836704420afc3888a050a0209f202fc03100121474331804d05da1d9c0118011006e013c3ee80f313861da4281850507de01d47cc8029180207c42e08ccf1fce25ec2d586d503460a7421b898d05b224e2027c583206e0944192404d804600c4004851d006e0044026805f0b060c94027897b00ee1dd4693854d0b4a08fa02fc03100120ebc783803100120ebc011804d12ce3e6c331828d138603744c689bb06620dd43b4851d12720c8c09d80e2809b008c0188009075e01342aa8583010a017c7bd8e4680bf00c40268e8b002200241d785831f4225ec0f98f9b0aaa008c08a80c90daa3a4c2df8541063211241b681fe809b008c01880090a3a00dc00883af009a3c1c027897b0b561dd47a980e912f6249449188710ada070c02f404f80620314093404d8062002428e8505004600441d780431f4225ec08c8e9301ae3d9427040238062002428e803700220ebc0488023009a3e844bd8e9f009e141410c808b1a4e197417c404f802200c4004851d006e008c04883af009a3e844bd8e9f032a3a3c1c2803908b60db47cd85550ee23a2c279909d1fb61cfc36a86870fe2276c0dd895c809b0244018800900220ebc1048f06806f16045414023812200c400483af0a3a0ba469e8f06802300c4004851d0022008c0268009004600c41d781b102c614741758f85006e155444082ed037a3fd418c8789122229747ce84da806f00c428e82eb004e140c2828edb07de299c0258da703de062c0df4023806200241d780110cba147417580a31f36008c146847701f625ec01b81110aaa03d428140378cba00c428e803709920d540da83f3140e013c21983ef1f1607bc71b8c5a809f132420984ad1f161ca41168c5a80470024008865d006214741758023004e028c1d7804f050e1f5c6b880191f4225ec74f819502a609e401c84c901de1cb2027c0a3006200241d78f9b0362058c7c2851d009e244452e898d06ea3e743d4404f8f061e142aa8319205208dc282404d85d234f2008c0a300620234004c03100e20044051804f00121a1c35f822f044608b411489c3009a0aec160875b05d21d0c1fb81f4809b33844b3804d062a25ec4fb8001124501364b380bb009a07244bd404d92ce1d2c6708f85061e0db46f387f1122215544f9898d009a349c5da85050eaa1d741e3404d8e963e146f38827124a2c8c67087f10aaa23cc29089c10a0a33ec0258c5b0346013441b8645133901365838645134900260278011014601c4018801502e2064c0cb821f045601342aa80090c42194c3ac8ce11e82259c4e18507061e0a543a5805106da27046f387f110c21a2c15782d312b10026026804f00e200540c9801d0456063410f8225032e009c00880a300623dc41fb84fd0a02029418a8fc512f601fc81c8757019e3134004808e819f393c17c81ce814b00c403883f7009e00540c9818d032e00440518f8b1d4501360278071002a06341128197032600440518031009a3dc476d83f700963e2c282897b1c461d5429083ab0265013e00880a300e200c474580b1009e))) (q (q (ReplayFast.packedGroup 6 0x158412e873b09e2026429688d50d4622b414f89171bb60602005c5f5131a0dd44dc8773135615cc03789c106fe1b6c3d489251246249c46988ad164620ec6ae88f91daa044c5d44001800a00242b9806f000201144e086db13720dfc4d5898d133a1dcc1ba87a9124a234c0058f07137a1f2c57a85f5137e20ec2418490801726341ba8001008a270436d837f000a26e43b987a9124a21c4004857300de196c1ca81e112ce03c44e140018a4e0024002800105de002c3ea876700863fdc4e1898d000a25440d586530c7a010c73a857300de005437486e7137226ac4ce89bd0ac217d419980990042185c20680250652249449188d31e3d009640789e902ee200441d89171bb5008646d8a2f1226249c6ed837c802b25446f289bc80172704054898d06ea001e36d87bd137225443b981ab05ae01f430287a88003001400089c1000e05044b44007931a0b144a84001800a00242b980431cea000485f89c3001617d4003898904ba258a003c00712cd002e0108084800f0a542b9806f0bea204c46789ab04ba0e7c52540018faa010c00e85270012194c3b382cf000e290c52285c70c46002c00089c28017052c02185270012001400580b3020a1cf438c83550339002e00583f500662ff4092400192ce25ec0008b5c800f149c3ea86530ece0b3c00280431cea002448680250d0e00f435e800701b201445ea83151c46270c814814512ce005469d40258ca61f540048621004a089431b819909a2002c2004007921a149c3ea86530ece010c00e86cb0d7e052c0cc80b30102001c092897b1c4616ac09440258faa194c54d890d0a4e1d9c16780430012188439384010daa02dc005819901ca05144e14009800a146400487d5004e0ebc3298031006a00fc022802502b21884311823907ee089403387270202141201fc03500620024013865307060b3c1d787d500861464002801b14e602fc365858f0a0a018c08180fd0be61c64265871b0b7207541c981a312f616ac2d489c310de00044b340358062259c01383af001214646b88043138600fc4a8865307060b3c14a8a1f10de21cc0008a2f12f600d4026403f804e0ebc00485191ae20dec4bd8035007e238c026c99d009725442eb89be807f213401383af133a14640048d7106da1f5417380270ca60e0c167893912a2003c0d58649038a071c0b8825f00a635f45224035806200240138653000a05fc01a85c7121a04b2018c0270012146438281fa804f0024018804b0a3200fc0ec865d133a0024018804b007e0ba401382bb202e05c402681ab0a32076431e87d503a21c1402189bd13860ae449c85f5001e0b6c0e2817b108e21141ed88d1149e127c6e686350c762db44df40278a321c1400487d5000a282c1a9815d03be009c0a383b71e2a16e2026c00900622544025c65f05da0e0a01fc951137a002405590bf0faa00c40e890630a321c140218005138626347fb8de51c5a1b540fe80bd12f500c600480430062155401f804505ce044201fc0311b2e081c2aa80090a3200da01cc65d09a614f45d884ad051d00de0218f9b000a39d44de89c312ce24e416a8037131a3fdc1ba802308b20cc404a8360806f0b542fa80431386001473a86f7072235c44a881ab02fa190c1a5809704661dfc55a40318012010c7cd85190a0614141ed8051006226f44c6896705ce35c449c8951035605f43218097117900c6021802393860c8c4b340098012008c78340279b2e1bfc01440238012146423987cb050216343ca87990552085a004c519001211cc3e5858d0c26043c3ca40098012001473a8f6f0046196c1ca80bf0d0e00f46708f630159008e0048f6f000a39d41d780a9138226344a886db06ea0b5c0d580ad086e24943a088dc8013055400482cf0eb60ba417982f5004e270c77a8ead000a0ebc4a881ab015239d44e1899d1272377c4b3800f052a1d2c21b836d004605c448681c502be211c43182aa8047189431183ff007a0d0c367400982aa3c1c28c87d90ece196c4a8800502aa14643ec8767075e196c004801d0172270c77a8e75004612dc30c89c103c61c5428381dd1d6208bc69383151bbd00260aa8f7f0012009e0aa8f06801300240dc800502aa39d43ec8519075e00f400e80b900470ebc3b3863d000a06ac01189b91382267449c85af0db60b6c0078031004e18d45e08741086e0db41c0837b08a625ec04182c9150a21cc0b887f30c4e071c1ff825f1d3e0efa013c8e3145e213443a8927038a071c70687a902e2097c4bd836d004d00c60d5863911be238c1b6837b109a25ec0e281c702e2097c013c627077e0ffc74f4023875e007e756801183561e9c4928871164618d45e086390e82267449c82db086e34bc16483810106114a004c9510a321f640aa90230ecd0016002801f002200243d98031007e3dfa00fc0090fa600243d98031000a00fc4e140058146270c004800503da1f4a002c0a3001200147fb40159f221ee47ca400580121ecc01880230a06141476d8005003e1d9c17482f51a4d001601880230a06141453382fb1db60f6c00a80a300121a1c36485691ae208b46138f9b1a4e3c2417384770f6e3cec01b8005139d008e00a80a300121ecc01885190eb21d7428e8efd004614240138cf10a9a15447bb85b7024604bc68a86f507821c940818a10804f00c400487b30146) (ReplayFast.packedGroup 6 0xebc1ba8dfb058a26744a8864516aa196c1598b0d081a28b4343897b0c42188c1ff8193142a2e7c3cd40098086001c002800118d635bc7b4892b0fee249c47c89231122249443888650efa002c41d89bb137226344e08aab12ce1c7430085f50db60dd46fd82d1075e18ac6a78009133a2c34009846b0ab214e2005cf6912561fdc49488cb124a21c4432892312ce26ec4dc898d13821c7427283751bf60c1c16886db035a353c3ef87e9104200243ff84bd0ab2347c6258135010d00261978138800f010c002800118d61f340058015000e3b4c2b98c87001233843d889251246249c59188e711f227044dd89b9137a2b8c4df87bb0e3a13945e083130d12429c3ef8b0d041900563e6806f0012030c3e68009190e010c81e40078016010c756800680171f341b6837b0ce625ea003c005000231ac71d87b1124a22b400a800b137626e4555856b000e259a00ac0151e02321c5ef40158f9a26ac004c0090b2a2e7c45886c70f2d002e02189c11252232c3e68005000231ac55580090aaa26ec49c87bb165a0bd4196899c80133b2c3ca40078f9a0ba40b98aa31bee29b2000c005001201bc2b98001000e010c58a88fd1f0a3384780800b00c200544088a2f029100560038043001200040058061005a2ee2005c001000e23f458a8f011f0a010c3ec8005001215cc037800b0aaa2e741ac87970d0e08b411489c10216259c14a883d0fea26ac00c89bd002a026c02e84f880331f6417a814f05e2070200ac117137a192c49a400b8002001c47e8b151e02010c6708f850fb20014004857300de34ac1c4808915460c64343897b1c460dec3a28e3b10d616944d589bd12ce0a0c70b87e7022d001e00280070036005400c89c312ce0a544ce86490aea0014003801b003206e400e800b001239d400a89c3072e008400f8939035606e4002857300de01744ce84d90a260b8427a81711152171c527804a803f270c73a8ef5003d00860d5857300de039c4dc899d12ce24e42b085af052a144c02e800f013a13d404188a31151007e0dc80a9003d006600087d900320bd423b832d1e0d006600d81b90002002400c80690a461f6432e84d31ae614f401c805909560eec2f8401b801226ac00289b90002006c03089508037001c4b3800700021f6400489c312a20bcc02480ed0cb61d9c52c850d003624e409e805d02e2354c5318694800f009c01180090002001c010801d001600540028e750ae601bc4dc899d1272270c4a885610a260b6c0078649035600947ce803302e2071442388d114c213c463f83db006100963248561000200140048573004a22ec492853b0f6202ec1b6837b13f225ea013c023001200040038021003a002c00a80051cea270c4ce893912a2144c324800501ce0074005800105d226e44ce893912a216bc16d800f0356009c3d1879f006a22a44228d53059a071201aca4f13fa0bfa019c001000a00242b985c7184e26f4248852c804f06ac4ce8939001e0b6c00289b90dee000417483910012009c36a86e91f3a00cc48b8849038a071c1078274806700144dc8561133a15cc03787830f0e1a1c18c867d03d23ecc018c1a71379009e2b08001001201bc0128917124a1e1c3d489f706320db44bd8fd5023a27e2012c1ab001e0b6c4568849164607140e38bc1041e0152011c0090002001c010801d0016005415280051cea0e442b9806f0152254401189c303563bd44dc899d138224e42b086db0a260b6c0078025115a21244388b231aa60f840e383090c72016c13582650835009616d88f7122e2494131878713ee075c075805b0141008e002802100120004003801d001625440548e751382270c36d87b50021002e005800080430e5400080211ae23c1a010c3950012000400387590a4e006c78382e90fb20a242fc81db02d22f4c0db906b04b22fa200ac0091355002e29380b8800f0ba40308d7300d1000600489ab000a26e4101898d00020024003800b002a01a41ca8f06802b148c3ea865d01560bb43b3400b800e270c00580070002148c004806f0ac2005436a86db13821f5432e84d3029a060a00ac7b90fe2199434383310e7e1f540a683788017001c000800900de002c3ea814d06f2270c343803d0f7215844df86e30fe1002e5dc89c10db61dcc7b787a912561fdc4918913124a003432c80050ae601bc41d853f0e3a18044df803d0c42188c1fd83f10326062401d806b00522edc44280e100ae03744e18a0301aa2802003c77300020014004857300de010c3e5800713821b6c3de800b0f5219640f5892301be388c29f89be8017001c3e5877300020014004857300de1b6c3de87a9124a219400584830212388c03c831910762f642fa813080171b6c3b987bd0f5224942b9806f1e022ee441d40078f96010c3b98005001215cc037854b00ca090c4bd8f01053a20ec49289c106fe30f2000c00b12a2267400480050ae6000400589ab20c601bc32489b9127226343b98513001e0dd409b80071382010c4e18ff70ac200544de85f507ca0ccc15080990ffd005600289b90086270c2b08ff7131a0dd43b980090ae6194c563857f0daa05fc7ce400b8372000400280090ae601bc4dc89ab127226344ce851306ea002c4de839512ce017401181eb083e03044bd400b93721dcc4c689ab0ae601bc1f285f50c82002c02189c31fee)) (q (ReplayFast.packedGroup 5 0x1d64281857280232a940f98db506220f04603814318ae1144014400f800e270c00089bb0f6e001473a8c6b001e259c174800d0fae004449184470f5625ec1b683411dfe0c42006c939000e270c00089bb0f6e00142ea8e7518d627047838013072a26741d7800c8023244c007896705d2001c4e1800113761edc00285d51cea31ac00a850d002214742b989ab013e2aac06d4011802a003c4b382e9000e270c00089bb0f6e00142ea8e7518d6267429583cf03f60ae44de8e030f0e190434381630632082415d8951202e2db400840158fae003c4b382e9000e270c00089bb0f6e00142ea8e7518d635c469e876712a218f432981ab00220ae417e86d51c061e1c34383190cd219fa007c939000e270c00089bb0f6e00142ea89b91cea0a943a582d5001e005453089130ad60c0c4d583af0a3a00dc7834015800a26e400089bb000e270c11a897b0f6e39d463589230f562efc3d3836d137e1b5436d84351b6a27040db87d70cba00546b885f9051210c43964015800a001c73a89c3000226ec3db8c6b12461e9c36d89c1137208d44bd86d50f560db45df89bf154a0a5415285d50722254448685c7137a05f40cf83370351003e00289b9000226ec00389c3046a25ec49c82d5052a0a943db85d51cea31ac4ce8013138200545df87a7137e1b5421a8115003235c40cc89510b8e003c3248aab137a02bc0be830b13562cec4234019800a26e400089bb000e270c11a897b1cea1edc63585d51272267400a87a70daa1eac1b68bbf137e2a940ee80131382045421a8bf7048e2aa4407851505aa1d2c14a82a50eaa1d642958209168206644a8825f0b8e06ac0078649038e2aac4de8847116e05f40b38cb8802b145416a874b052a1edc4928923125221c448988cb1a5e0c0c3c3823b07022fe40d7843680271b6c5478cba801736e42128073030e2142004c42506820f047c78cf4800f001c14a829d12f601944b34007800a001c3b989b8800f010c002800118d6001c6b78f69124a22b4438800900de15cc41d800b18d626ec4dc89ab131a27044b3856b0aae0dd418382c512720584040895105ee055a005c043000a00046358065001626ec4dc89ab1556155c0fb8160801725ec002800118d6263410a85f5072a26f2004c043000e00140008c6b1ade3da400489bb131a010c032897b0026270449587f7124e23e40008d6f00161b6c4ce8645161a005434389390f360b6418c8440802b24a446585550a1624e2009c52105de0c1467687910829002e0218001075e01b2004c00700121ccc0218005000231ac6b78f69124e23e44918879124a2c8c43889bb018626344e089670db6) (q (ReplayFast.packedGroup 4 0x1ca445386d5098637940174009800e270c0028e750006263400085d5137631ac7e08ab31246244c5c88967012600246838ced00e6011c1824009800e270c0028e750006263400085d5137631ac7e08ab31246244c5c8896705de224449288ad137201bc2b989ab14f6380c3c3853b0a7225ec3438319017610fc1888657062a0af415d8355071a014410f816b0256048410d84f9040a2f2c1ed8f05034e405a001c005000e39d40008c6b137626e42ea89c30f6e003c00489131122000c4e08f07001601bc2b989ab01fe2d6c29c81f90d0e26fc21f899d008219f478285290cb2005c25180ee801700140038e75138600044dd87b718d6003c049800313821b6c3d389291196249c47c892510e23c1c004891305ea17544dc83911a0e0ebc005899d12ce191425f829b052a1d2c5fd869f020e172434e8c790056043416987e4800700240078093000e270c00089bb0f6e00142ea89b90dee11dc0088003016a004c4b3400393563e3c00140138012003c0498d0705f235c43298951038626f2008c47700de1d2c05a89668013003c17a8007138600044dd87b7000a17544dc8e7518d6231c49184470f562efc3d3897b06da26fc36a86db13821f5c23b800912ce1d2c00883191d3e0d143c386ad18ae244421f8d1508f211ec43e85cf0a72) (ReplayFast.packedGroup 2 0x2001c0018fc1000a39d463589bb137217544c689c306ea2acc49189291256244c46587f71722259c00489390a2e003416c813b18963bbc28a86f707420e74259899d04be084419a83af0cba0ae44de8e0301a61a84343885f1002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1472752 : (runProg 6 (evenMask 217) (s1472752,get4 s1472752 0) p1472752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h43 h60 h107 h122 h123
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4067 u43 43) u91 91) u107 107)
  have u51 := (R (R (R Z4126 u43 43) u107 107) u115 115)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have good : Claims4 f s1472752 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1054 u69 69),(R Z1741 u66 66),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,Z1198,(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3837,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1450,Z2161,Z2883⟩,⟨⟨(R Z866 u2 2),Z4083,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u63 (R u27 Z1552 27) 63),Z2360,Z3178⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3427,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),Z1823,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z553,Z3665,Z553,Z553⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1993 71),Z2770⟩,⟨⟨(R u71 Z720 71),Z3881,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1485,(R u124 Z2265 124),Z2904⟩,⟨⟨(R Z897 u66 66),Z4105,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1612,Z2380,(R u63 Z3220 63)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3491,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),Z1858,(R u51 Z2650 51)⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,(R (R Z1320 u89 89) u122 122),(R Z2033 u8 8),Z2793⟩,⟨⟨Z769,Z4027,Z769,Z769⟩,Z1508,Z2304,(R u57 Z2927 57)⟩,⟨⟨Z966,(R (R Z4128 u43 43) u107 107),Z966,Z966⟩,Z1636,Z2444,Z3278⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3563,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1164,(R Z1901 u69 69),Z2692⟩,⟨⟨Z633,Z3791,Z633,Z633⟩,Z1389,(R u57 Z2074 57),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z808 1),Z4050,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1528,Z2335,(R u124 Z3096 124)⟩,⟨⟨Z1019,Z4163,Z1019,Z1019⟩,Z1704,Z2475,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),(R Z1745 u66 66),Z2547⟩,⟨⟨Z501,Z3615,Z501,Z501⟩,Z1207,(R u70 Z1951 70),Z2754⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,Z1457,(R (R Z2168 u105 105) u122 122),Z2888⟩,⟨⟨Z875,Z4090,Z875,Z875⟩,(R (R Z1582 u91 91) u127 127),Z2365,Z3182⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3437,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),Z1837,(R Z2593 u122 122)⟩,⟨⟨Z566,Z3707,Z566,Z566⟩,Z1290,(R u71 Z2000 71),Z2780⟩,⟨⟨(R u71 Z727 71),Z3885,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,(R u124 Z2269 124),Z2908⟩,⟨⟨(R u51 Z905 51),Z4111,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1617,(R u63 Z2390 63),(R u63 (R Z3233 u59 59) 63)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R u51 Z2657 51)⟩,⟨⟨Z609,Z3760,Z609,Z609⟩,(R (R u27 Z1346 27) u59 59),Z2043,Z2800⟩,⟨⟨Z777,Z4034,Z777,Z777⟩,Z1512,(R (R Z2323 u105 105) u125 125),(R u57 Z2952 57)⟩,⟨⟨Z977,Z4135,Z977,Z977⟩,(R u1 Z1644 1),Z2459,(R u124 Z3301 124)⟩⟩,⟨⟨⟨Z453,Z3569,Z453,Z453⟩,Z1174,(R u6 Z1914 6),Z2706⟩,⟨⟨(R u6 Z644 6),Z3805,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1414 124),Z2121,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u65 Z821 65),Z4054,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,Z2340,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z1028 u5 5),(R Z1715 u2 2),Z2482,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3386,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1071 6),(R (R Z1768 u3 3) u43 43),Z2564⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3620,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R Z1214 u72 72),(R u7 Z1967 7),Z2758⟩,⟨⟨(R u7 Z695 7),Z3873,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),Z2236,Z2893⟩,⟨⟨Z882,Z4094,Z882,Z882⟩,Z1587,Z2369,Z3200⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3445,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,Z1843,(R u51 Z2610 51)⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,Z1294,Z2005,Z2784⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,Z1494,Z2280,(R u57 Z2915 57)⟩,⟨⟨Z925,Z4116,Z925,Z925⟩,Z1622,(R Z2404 u43 43),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨Z421,Z3519,Z421,Z421⟩,(R u71 Z1148 71),Z1881,Z2666⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,(R u27 Z1376 27),Z2051,Z2804⟩,⟨⟨(R Z786 u72 72),(R (R Z4038 u43 43) u107 107),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1517,(R (R Z2327 u105 105) u125 125),(R u57 Z2956 57)⟩,⟨⟨Z998,Z4142,Z998,Z998⟩,(R u1 Z1659 1),Z2464,Z3305⟩⟩,⟨⟨⟨Z460,Z3575,Z460,Z460⟩,(R Z1184 u8 8),(R u6 Z1923 6),Z2722⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,Z2138,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z845,Z4059,Z845,Z845⟩,Z1537,Z2345,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z1037,Z1722,Z2486,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3415,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2579⟩,⟨⟨Z531,Z3651,Z531,Z531⟩,(R u57 Z1225 57),(R u7 Z1976 7),Z2765⟩,⟨⟨(R u7 Z704 7),Z3877,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R u124 Z2261 124),Z2899⟩,⟨⟨(R Z892 u66 66),Z4100,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1604,Z2376,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3472,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1118 7),Z1849,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z579,Z3735,Z579,Z579⟩,Z1312,Z2022,Z2788⟩,⟨⟨Z755,(R (R Z4022 u43 43) u107 107),Z755,Z755⟩,Z1500,Z2297,(R u57 Z2923 57)⟩,⟨⟨Z951,(R (R Z4123 u43 43) u107 107),Z951,Z951⟩,Z1628,(R (R Z2434 u107 107) u127 127),(R u63 Z3268 63)⟩⟩,⟨⟨⟨Z433,Z3534,Z433,Z433⟩,(R u71 Z1155 71),Z1889,(R u124 Z2687 124)⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,(R u27 Z1381 27),(R Z2061 u72 72),(R u63 Z2808 63)⟩,⟨⟨Z792,Z4043,Z792,Z792⟩,Z1522,Z2331,(R u124 (R u123 Z3086 123) 124)⟩,⟨⟨Z1002,Z4149,Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),Z2469,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3591,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1191,(R u70 Z1938 70),Z2736⟩,⟨⟨(R u70 Z667 70),Z3829,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1422 u91 91),Z2142,Z2865⟩,⟨⟨Z856,Z4079,Z856,Z856⟩,(R u63 Z1544 63),Z2356,(R u57 Z3123 57)⟩,⟨Z1045,Z1730,(R u57 Z2496 57),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1055 u69 69),(R Z1742 u66 66),(R u57 Z2505 57)⟩,⟨⟨(R u27 Z477 27),Z3603,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1200,(R u70 Z1947 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3839,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1451,(R (R Z2164 u105 105) u122 122),Z2884⟩,⟨⟨(R Z868 u2 2),Z4085,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u63 (R u27 Z1553 27) 63),Z2361,Z3179⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),Z1825,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z555,Z3670,Z555,Z555⟩,(R u57 Z1235 57),(R u71 Z1994 71),Z2771⟩,⟨⟨(R u71 Z721 71),Z3882,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,(R u124 Z2266 124),Z2905⟩,⟨⟨Z898,Z4106,Z898,Z898⟩,Z1613,Z2381,(R u63 Z3221 63)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1860,(R u51 Z2651 51)⟩,⟨⟨(R Z601 u5 5),Z3757,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R Z2034 u8 8),Z2794⟩,⟨⟨Z771,Z4028,Z771,Z771⟩,Z1509,Z2306,(R u57 Z2928 57)⟩,⟨⟨Z973,(R (R Z4130 u43 43) u107 107),Z973,Z973⟩,Z1637,Z2450,Z3279⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3564,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1168,Z1905,(R u124 Z2693 124)⟩,⟨⟨(R u6 Z635 6),Z3792,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1392,(R u57 Z2081 57),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u1 Z809 1),Z4051,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1529,Z2336,(R u124 Z3097 124)⟩,⟨Z1022,Z1705,Z2476,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1065 6),Z1746,Z2548⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3616,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1210 u72 72),Z1952,Z2755⟩,⟨⟨(R u7 Z688 7),Z3861,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R Z2169 u122 122),Z2889⟩,⟨⟨Z876,Z4091,Z876,Z876⟩,(R (R Z1583 u91 91) u127 127),Z2366,Z3183⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3439,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),Z1838,(R u51 Z2598 51)⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,Z1291,(R u71 Z2002 71),Z2781⟩,⟨⟨(R u71 Z729 71),Z3886,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R Z2271 u107 107),Z2909⟩,⟨⟨(R u51 (R u27 Z907 27) 51),(R (R Z4113 u43 43) u107 107),(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1619,(R u63 Z2392 63),(R u63 (R Z3234 u59 59) 63)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R Z1875 u5 5),Z2659⟩,⟨⟨Z610,Z3762,Z610,Z610⟩,(R (R u27 Z1347 27) u59 59),Z2045,Z2801⟩,⟨⟨Z778,Z4035,Z778,Z778⟩,Z1513,(R Z2324 u105 105),(R u57 Z2953 57)⟩,⟨⟨Z981,Z4136,Z981,Z981⟩,(R u1 Z1647 1),Z2460,(R u124 Z3302 124)⟩⟩,⟨⟨⟨Z454,Z3570,Z454,Z454⟩,Z1176,(R u6 Z1915 6),Z2707⟩,⟨⟨(R u6 Z647 6),Z3806,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,Z2124,Z2835⟩,⟨⟨(R u65 Z824 65),Z4055,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2341,(R u57 Z3110 57)⟩,⟨Z1032,(R Z1716 u2 2),Z2483,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3388,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),Z1773,Z2565⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,(R Z1215 u72 72),(R u7 Z1968 7),Z2761⟩,⟨⟨(R u7 Z697 7),Z3874,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2238,Z2896⟩,⟨⟨Z884,Z4095,Z884,Z884⟩,Z1589,Z2371,Z3204⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,Z1846,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,Z1295,Z2011,Z2785⟩,⟨⟨Z739,Z4019,Z739,Z739⟩,Z1496,Z2283,(R u57 Z2916 57)⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z4118,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,Z1624,Z2410,Z3264⟩⟩,⟨⟨⟨Z424,Z3521,Z424,Z424⟩,(R u71 Z1150 71),Z1883,(R u124 Z2684 124)⟩,⟨⟨Z618,Z3778,Z618,Z618⟩,(R u27 Z1377 27),Z2054,Z2805⟩,⟨⟨(R Z787 u72 72),Z4039,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1518,(R (R Z2328 u105 105) u125 125),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨Z999,Z4143,Z999,Z999⟩,(R u65 Z1670 65),Z2465,Z3306⟩⟩,⟨⟨⟨Z463,Z3577,Z463,Z463⟩,(R Z1186 u8 8),(R u6 Z1924 6),Z2726⟩,⟨⟨(R u6 Z653 6),Z3826,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1419 124),Z2139,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,(R u63 Z1538 63),Z2346,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z1039,Z1724,Z2487,Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3417,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1079,Z1800,Z2580⟩,⟨⟨Z550,Z3654,Z550,Z550⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2766⟩,⟨⟨(R u7 Z706 7),Z3878,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1482,Z2262,Z2901⟩,⟨⟨(R Z894 u66 66),Z4102,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1609,Z2377,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z368,Z3479,Z368,Z368⟩,(R u7 Z1120 7),Z1850,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,(R (R Z1317 u89 89) u122 122),Z2023,Z2790⟩,⟨⟨Z758,Z4023,Z758,Z758⟩,Z1502,Z2299,(R u57 Z2924 57)⟩,⟨⟨Z952,(R (R Z4124 u43 43) u107 107),Z952,Z952⟩,Z1630,Z2435,(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z434,Z3545,Z434,Z434⟩,(R u71 Z1156 71),Z1892,(R u124 Z2688 124)⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1383 27),(R Z2063 u72 72),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u1 Z795 1),Z4044,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2332,(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨Z1003,Z4151,Z1003,Z1003⟩,Z1693,Z2470,Z3310⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3593,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1193,(R u70 Z1940 70),Z2742⟩,⟨⟨(R u70 Z668 70),Z3830,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2143,Z2875⟩,⟨⟨Z858,(R (R Z4080 u43 43) u107 107),Z858,Z858⟩,(R u63 (R u27 Z1547 27) 63),Z2357,(R u57 Z3124 57)⟩,⟨Z1048,Z1731,(R u57 Z2497 57),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3376,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1056 u69 69),(R Z1743 u66 66),(R u57 Z2506 57)⟩,⟨⟨(R u27 Z480 27),Z3613,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1202,(R u70 Z1949 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3840,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1453,(R (R Z2166 u105 105) u122 122),Z2886⟩,⟨⟨Z872,Z4086,Z872,Z872⟩,Z1562,Z2362,Z3180⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),Z1828,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z556,Z3689,Z556,Z556⟩,Z1269,(R u71 Z1997 71),Z2776⟩,⟨⟨(R u71 Z723 71),Z3883,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2267,Z2906⟩,⟨⟨(R u27 Z900 27),Z4108,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1614,Z2382,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3508,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1129 7),Z1866,(R u51 Z2653 51)⟩,⟨⟨(R Z602 u5 5),Z3758,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1344 27) u59 59),Z2040,Z2796⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,Z1510,Z2311,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z975,Z4132,Z975,Z975⟩,Z1638,Z2456,Z3280⟩⟩,⟨⟨⟨Z450,Z3566,Z450,Z450⟩,Z1170,(R u6 Z1909 6),(R Z2696 u115 115)⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R u57 Z2083 57),(R u63 Z2821 63)⟩,⟨⟨(R u1 Z811 1),Z4052,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1530,Z2337,(R u124 Z3098 124)⟩,⟨(R Z1025 u5 5),Z1707,Z2479,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3384,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1067 6),(R u51 Z1749 51),Z2562⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3617,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R Z1212 u72 72),(R u7 Z1962 7),Z2756⟩,⟨⟨(R u7 Z691 7),Z3866,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2223,Z2891⟩,⟨⟨Z878,(R (R Z4092 u43 43) u107 107),Z878,Z878⟩,(R (R Z1585 u91 91) u127 127),Z2367,Z3184⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3441,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),Z1839,(R u51 Z2601 51)⟩,⟨⟨Z569,Z3710,Z569,Z569⟩,Z1292,(R u71 Z2003 71),Z2782⟩,⟨⟨(R u71 Z730 71),Z4015,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,Z2276,Z2910⟩,⟨⟨(R u51 (R u27 Z913 27) 51),Z4114,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1620,(R u63 Z2396 63),(R u63 Z3235 63)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3515,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1879,Z2660⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,(R (R u27 Z1348 27) u59 59),Z2048,Z2802⟩,⟨⟨Z781,Z4036,Z781,Z781⟩,Z1514,(R (R Z2325 u105 105) u125 125),(R u57 Z2954 57)⟩,⟨⟨Z989,Z4138,Z989,Z989⟩,(R u1 Z1650 1),Z2461,(R u124 Z3303 124)⟩⟩,⟨⟨⟨Z457,Z3572,Z457,Z457⟩,Z1178,(R u6 Z1920 6),Z2713⟩,⟨⟨(R u6 Z648 6),Z3816,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1416 124),Z2126,Z2836⟩,⟨⟨(R u65 Z830 65),Z4056,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2342,(R u57 Z3111 57)⟩,⟨Z1034,Z1720,Z2484,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3390,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),(R (R (R Z1796 u67 67) u107 107) u115 115),Z2566⟩,⟨⟨Z528,Z3641,Z528,Z528⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1971 7),Z2762⟩,⟨⟨(R u7 Z701 7),Z3875,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1479 u89 89) u125 125),Z2241,Z2897⟩,⟨⟨Z886,Z4097,Z886,Z886⟩,Z1595,Z2372,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),Z1847,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z577,Z3725,Z577,Z577⟩,Z1307,Z2016,Z2786⟩,⟨⟨Z749,Z4020,Z749,Z749⟩,Z1497,Z2285,(R u57 Z2917 57)⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z4119,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,Z1625,Z2412,(R u63 Z3266 63)⟩⟩,⟨⟨⟨Z425,Z3522,Z425,Z425⟩,(R u71 Z1152 71),Z1884,Z2685⟩,⟨⟨Z619,Z3780,Z619,Z619⟩,(R u27 Z1378 27),(R Z2059 u72 72),Z2806⟩,⟨⟨(R Z789 u72 72),Z4040,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1519,Z2329,(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨Z1000,Z4145,Z1000,Z1000⟩,(R u65 Z1673 65),Z2466,(R u124 Z3307 124)⟩⟩,⟨⟨⟨Z466,Z3579,Z466,Z466⟩,(R Z1187 u8 8),(R u6 Z1925 6),Z2729⟩,⟨⟨(R u70 Z661 70),Z3827,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u124 Z1420 124),Z2140,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z849,Z4077,Z849,Z849⟩,(R u63 (R u27 Z1541 27) 63),Z2348,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z1041,Z1725,(R u57 (R u51 Z2490 51) 57),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3424,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),Z1803,Z2583⟩,⟨⟨Z551,Z3656,Z551,Z551⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1978 7),Z2767⟩,⟨⟨(R u71 Z714 71),Z3879,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1483,(R u124 Z2263 124),Z2902⟩,⟨⟨(R Z895 u66 66),(R (R Z4103 u43 43) u107 107),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1610,Z2378,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3481,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),Z1851,Z2647⟩,⟨⟨Z590,Z3746,Z590,Z590⟩,(R (R Z1318 u89 89) u122 122),Z2025,Z2791⟩,⟨⟨(R Z760 u8 8),Z4024,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1505,Z2301,(R u57 Z2925 57)⟩,⟨⟨Z955,(R (R Z4125 u43 43) u107 107),Z955,Z955⟩,Z1634,Z2437,(R u63 Z3273 63)⟩⟩,⟨⟨⟨Z437,Z3546,Z437,Z437⟩,Z1158,Z1895,(R u124 Z2690 124)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,(R u57 Z2070 57),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z798 1),Z4046,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2333,(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨Z1004,Z4158,Z1004,Z1004⟩,Z1695,Z2471,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3596,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1194,(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3833,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2154,Z2880⟩,⟨⟨Z860,Z4081,Z860,Z860⟩,(R u63 Z1549 63),Z2358,Z3158⟩,⟨(R Z1051 u69 69),Z1733,(R u57 (R u51 Z2499 51) 57),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R Z1744 u66 66),Z2541⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3614,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1204,(R u70 Z1950 70),Z2753⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,(R (R Z2167 u105 105) u122 122),Z2887⟩,⟨⟨Z873,Z4088,Z873,Z873⟩,Z1563,Z2363,Z3181⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),Z1836,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z561,Z3690,Z561,Z561⟩,Z1275,(R u71 Z1999 71),Z2778⟩,⟨⟨(R u71 Z726 71),Z3884,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R u124 Z2268 124),Z2907⟩,⟨⟨(R u51 Z902 51),Z4109,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1616,(R u63 Z2385 63),(R u63 (R Z3232 u59 59) 63)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3509,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),Z1869,(R u51 Z2654 51)⟩,⟨⟨Z607,Z3759,Z607,Z607⟩,(R (R u27 Z1345 27) u59 59),Z2042,Z2797⟩,⟨⟨Z775,Z4032,Z775,Z775⟩,Z1511,Z2317,(R u57 Z2951 57)⟩,⟨⟨Z976,Z4133,Z976,Z976⟩,Z1639,Z2458,Z3284⟩⟩,⟨⟨⟨Z451,Z3568,Z451,Z451⟩,Z1172,(R u6 Z1912 6),Z2700⟩,⟨⟨(R u6 Z642 6),Z3803,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1413,Z2117,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z814,(R (R Z4053 u43 43) u107 107),Z814,Z814⟩,Z1531,Z2339,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R Z1027 u5 5),Z1710,Z2481,Z3321⟩⟩⟩,⟨⟨⟨⟨Z161,Z3385,Z161,Z161⟩,(R u6 Z1069 6),(R u51 Z1752 51),Z2563⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3619,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R Z1213 u72 72),(R u7 Z1965 7),Z2757⟩,⟨⟨(R u7 Z694 7),Z3868,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),Z2234,Z2892⟩,⟨⟨Z880,Z4093,Z880,Z880⟩,(R (R Z1586 u91 91) u127 127),Z2368,Z3198⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3443,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),Z1842,(R u51 Z2607 51)⟩,⟨⟨Z570,Z3712,Z570,Z570⟩,Z1293,(R u71 Z2004 71),Z2783⟩,⟨⟨(R u71 Z732 71),Z4016,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,Z2278,Z2911⟩,⟨⟨(R u51 (R u27 Z916 27) 51),Z4115,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1621,(R u63 Z2398 63),(R u63 (R Z3236 u59 59) 63)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3517,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1146 71),Z1880,Z2663⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,Z1375,Z2049,Z2803⟩,⟨⟨Z784,Z4037,Z784,Z784⟩,Z1516,(R Z2326 u125 125),(R u57 Z2955 57)⟩,⟨⟨Z994,Z4140,Z994,Z994⟩,(R u1 Z1655 1),Z2463,Z3304⟩⟩,⟨⟨⟨Z459,Z3574,Z459,Z459⟩,Z1181,(R u6 Z1921 6),Z2721⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u124 Z1417 124),Z2132,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4058,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1535 27),Z2343,(R u57 Z3112 57)⟩,⟨Z1035,Z1721,Z2485,Z3331⟩⟩⟩,⟨⟨⟨⟨Z187,Z3412,Z187,Z187⟩,(R u6 Z1076 6),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2567⟩,⟨⟨Z529,Z3645,Z529,Z529⟩,(R u57 Z1223 57),(R u7 Z1973 7),Z2764⟩,⟨⟨(R u7 Z703 7),Z3876,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2247 u43 43) u60 60),Z2898⟩,⟨⟨Z889,Z4098,Z889,Z889⟩,Z1598,Z2374,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),Z1848,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z578,Z3733,Z578,Z578⟩,Z1309,Z2019,Z2787⟩,⟨⟨Z751,Z4021,Z751,Z751⟩,Z1499,Z2289,(R u57 Z2918 57)⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4121,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,Z1627,(R (R Z2433 u107 107) u127 127),(R u63 Z3267 63)⟩⟩,⟨⟨⟨Z431,Z3524,Z431,Z431⟩,(R u71 Z1153 71),Z1886,Z2686⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,(R u27 Z1380 27),(R Z2060 u72 72),(R u51 Z2807 51)⟩,⟨⟨(R Z790 u72 72),Z4041,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1520,Z2330,(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨Z1001,Z4148,Z1001,Z1001⟩,(R u65 Z1679 65),Z2468,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3589,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1190,(R u70 Z1935 70),Z2730⟩,⟨⟨(R u70 Z664 70),Z3828,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1421 124),Z2141,Z2859⟩,⟨⟨Z854,Z4078,Z854,Z854⟩,(R u63 Z1543 63),Z2351,(R u57 Z3122 57)⟩,⟨Z1043,Z1727,(R u57 Z2493 57),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1089 70),Z1820,Z2586⟩,⟨⟨Z552,Z3663,Z552,Z552⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1988 71),Z2768⟩,⟨⟨(R u71 Z717 71),Z3880,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1484,Z2264,Z2903⟩,⟨⟨(R Z896 u66 66),Z4104,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1611,Z2379,(R u63 Z3219 63)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3488,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),Z1852,(R u51 Z2648 51)⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,(R (R Z1319 u89 89) u122 122),Z2028,Z2792⟩,⟨⟨Z768,Z4025,Z768,Z768⟩,Z1507,Z2302,(R u57 Z2926 57)⟩,⟨⟨Z962,(R (R Z4127 u43 43) u107 107),Z962,Z962⟩,Z1635,Z2440,(R u63 Z3274 63)⟩⟩,⟨⟨⟨Z440,Z3550,Z440,Z440⟩,Z1163,(R Z1900 u69 69),(R u124 Z2691 124)⟩,⟨⟨(R Z630 u69 69),Z3789,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1387,(R u57 Z2072 57),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z806 1),Z4049,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,Z2334,(R u124 Z3095 124)⟩,⟨⟨Z1013,Z4160,Z1013,Z1013⟩,Z1701,Z2472,Z3317⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3598,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1196,(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3835,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,Z2158,Z2881⟩,⟨⟨Z863,Z4082,Z863,Z863⟩,(R u63 Z1550 63),Z2359,Z3173⟩,⟨(R Z1053 u69 69),Z1736,(R u57 (R u51 Z2502 51) 57),Z3372⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1472752 ok1472752)
