import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private abbrev n4 := ReplayFast.Store4.node
private abbrev l := ReplayFast.lf
set_option maxRecDepth 524288 in
private def sShared : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x7c8364192099) (l 0x190098048022410c084) (l 0xdf06d035819c09e) (l 1122313)) (n4 (l 68726792478765) (l 3424627) (l 3424565) (l 1122313)) (n4 (l 56630687883331) (l 0x7c82e416a099) (l 8255266907) (l 1122313)) (n4 (l 15906513101) (l 0x7e03900f8064) (l 13624713411) (l 1122313))) (n4 (n4 (l 4093911069) (l 0xfc06e83681a80cc) (l 0x7203580c8056) (l 1122313)) (n4 (l 0x6f83741b60d3) (l 0x7282a414a0a3) (l 11275477032) (l 1122313)) (n4 (l 1122439) (l 3424553) (l 0x77039c18c0a6) (l 1122313)) (n4 (l 3260685) (l 0x1c80d40660314184084) (l 0x6c835c1aa099) (l 1122313))) (n4 (n4 (l 1302673) (l 5973401625) (l 1122313) (l 1122313)) (n4 (l 6778593321) (l 17181909208) (l 8121016393) (l 1122313)) (n4 (l 14362484822) (l 1540250) (l 12349390998) (l 1122313)) (n4 (l 6241755205) (l 0x4600b0038010006402c008) (l 11879686315) (l 1122313))) (n4 (n4 (l 14966579351) (l 16980091061) (l 0x6b03200ac048) (l 1122313)) (n4 (l 1335443) (l 1007699) (l 7852433461) (l 1122313)) (n4 (l 46732801187861) (l 3162391) (l 3391835) (l 1122313)) (l 0x5f010007d03d01d00b803c))) (n4 (n4 (n4 (l 35737416622121) (l 0x6b832418e0c3) (l 0x11a00f0070036012) (l 1122313)) (n4 (l 0x7c03980f0066) (l 0x6002d0080034) (l 0x4a00700300148098048008) (l 1122313)) (n4 (l 66526426767385) (l 10201735192) (l 0x72835419a0c5) (l 1122313)) (n4 (l 8389599349) (l 1613957) (l 11342766243) (l 1122313))) (n4 (n4 (l 0x5c80f407603a01880a4032) (l 15436226662) (l 16980123837) (l 1122313)) (n4 (l 3416479) (l 0x73835c19e0c7) (l 1597573) (l 1122313)) (n4 (l 0x1b40d606a034c184092) (l 6107603027) (l 868357) (l 1122313)) (n4 (l 1433745) (l 14295916691) (l 12885426183) (l 1122313))) (n4 (n4 (l 958547) (l 2105473) (l 0x7283541920c5) (l 1122313)) (n4 (l 0xd806b834818c096) (l 14295916739) (l 0x7202d00c8034) (l 1122313)) (n4 (l 0x1f80c005e82d015809c) (l 1679493) (l 1712273) (l 1122313)) (n4 (l 0x68833c19a0c9) (l 0x7e83741aa09d) (l 14967038111) (l 1122313))) (n4 (n4 (l 0x7c83641aa0c9) (l 647185) (l 14630600794) (l 1122313)) (n4 (l 1450129) (l 14362386518) (l 3178765) (l 1122313)) (n4 (l 1433735) (l 1335429) (l 0x6b02600ac018) (l 1122313)) (l 14967070879))) (n4 (n4 (n4 (l 14966972615) (l 0x5500e805c02c01540a4044) (l 3293453) (l 1122313)) (n4 (l 0x50010004101f00f0070020) (l 1187946) (l 7181492323) (l 1122313)) (n4 (l 14228185172) (l 0x1b00b804c8258128088) (l 0x1a80b404e0254124084) (l 1122313)) (n4 (l 10403111059) (l 0xb805802a414c088) (l 14430134419) (l 1122313))) (n4 (n4 (l 0x1c80b40560294144084) (l 0x64831c18a089) (l 0xfc06e835019809c) (l 1122313)) (n4 (l 0x5f00fa07a03a01b00b803c) (l 8389615707) (l 0x7202600c8018) (l 1122313)) (n4 (l 0x1a80cc0640314184084) (l 0x7e03500f8054) (l 3506485) (l 1122313)) (n4 (l 3187075) (l 12080783412) (l 0x5e02e016a0a4) (l 1122313))) (n4 (n4 (l 3449251) (l 0x5580bc05802b814808c016) (l 0x7c03200f0048) (l 1122313)) (n4 (l 15504007331) (l 0x6c826412e095) (l 11275395112) (l 1122313)) (n4 (l 0xde06c035c1a40c6) (l 1630343) (l 3383707) (l 1122313)) (n4 (l 0xc105e02e01600a0) (l 59930162520133) (l 3162443) (l 1122313))) (n4 (n4 (l 0x10006082f01600a0) (l 0xee073838818c0a6) (l 3482023) (l 1122313)) (n4 (l 14227767303) (l 0xd80648318188088) (l 3285391) (l 1122313)) (n4 (l 1941613) (l 0x1b00b80500264128088) (l 16912621692) (l 1122313)) (l 3522881))) (n4 (n4 (n4 (l 14832738507) (l 3326221) (l 0x1cc0d6067031c184086) (l 1122313)) (n4 (l 1187845) (l 0x6b833c1920c7) (l 0x21c04e0170078020006) (l 1122313)) (n4 (l 3375481) (l 0x7303580cc056) (l 6107619411) (l 1122313)) (n4 (l 0xf806c83581a8098) (l 1220629) (l 0xd8068032418c088) (l 1122313))) (n4 (n4 (l 1597587) (l 14161633475) (l 14832607389) (l 1122313)) (n4 (l 3539285) (l 0x45006801c00c0054024004) (l 3375385) (l 1122313)) (n4 (l 1187847) (l 0x7e82f416a0ad) (l 0x6c832418e0c5) (l 1122313)) (n4 (l 3293455) (l 14362001425) (l 0x5500b805802a8148088014) (l 1122313))) (n4 (n4 (l 0x5a80f406e03601ac0c402a) (l 548883) (l 13422960712) (l 1122313)) (n4 (l 12886007872) (l 0x7c02d00f0034) (l 66526426882073) (l 1122313)) (n4 (l 0x80830417a0b9) (l 0x5100c804c0240114084004) (l 0x7282d41520a5) (l 1122313)) (n4 (l 3288703013) (l 12685058205) (l 0x7c83641ae0c9) (l 1122313))) (n4 (n4 (l 8389566517) (l 99516339658901) (l 8121131093) (l 1122313)) (n4 (l 1417361) (l 0x7283881880a4) (l 10200743943) (l 1122313)) (n4 (l 14832378013) (l 15435874309) (l 14362402902) (l 1122313)) (l 1007667)))) (n4 (n4 (n4 (n4 (l 0x1ac09e04c025c124086) (l 1433759) (l 0x1cc0ae054029c144086) (l 1122313)) (n4 (l 1319057) (l 1360022) (l 3326217) (l 1122313)) (n4 (l 3318163) (l 5436465223) (l 10200743953) (l 1122313)) (n4 (l 11611234469) (l 581639) (l 3424537) (l 1122313))) (n4 (n4 (l 84122774184073) (l 1630279) (l 0x7603941c40a4) (l 1122313)) (n4 (l 5839167571) (l 3195149) (l 3375485) (l 1122313)) (n4 (l 0x6c8354192099) (l 0x1b00d00648318188088) (l 12349390998) (l 1122313)) (n4 (l 68726792478821) (l 55528894341157) (l 0x21804c0160070020004) (l 1122313))) (n4 (n4 (l 17249050817) (l 11208532131) (l 0x7282b414a0a3) (l 1122313)) (n4 (l 15301927012) (l 2097390) (l 15906218149) (l 1122313)) (n4 (l 0x6002a0080028) (l 15503581351) (l 8658067577) (l 1122313)) (n4 (l 16040452267) (l 7986798679) (l 0x7e83b41ca0ad) (l 1122313))) (n4 (n4 (l 12080685108) (l 0x7c83041720a9) (l 1237015) (l 1122313)) (n4 (l 0x5680f405c02d814809401a) (l 0xde06c035c1a4096) (l 16644104312) (l 1122313)) (n4 (l 6913040457) (l 48933166964805) (l 3219847) (l 1122313)) (l 8120999977))) (n4 (n4 (n4 (l 0x77039c1c40c6) (l 0x7c03580f0056) (l 46732801122323) (l 1122313)) (n4 (l 14362001415) (l 0x6a02600a8018) (l 11476967587) (l 1122313)) (n4 (l 15235342531) (l 0x7e83b41ca0cd) (l 0x73833c1920c7) (l 1122313)) (n4 (l 3162383) (l 14630821978) (l 10805813397) (l 1122313))) (n4 (n4 (l 0x8003f41b80bc) (l 1204357) (l 55531042054213) (l 1122313)) (n4 (l 66524279119913) (l 0xce0570278120086) (l 15436128358) (l 1122313)) (n4 (l 11745452199) (l 0x6082e416a099) (l 3408153) (l 1122313)) (n4 (l 0x5500e805c02c0154088014) (l 14429708439) (l 35737953443865) (l 1122313))) (n4 (n4 (l 16711622809) (l 8658034753) (l 0x72838c18a0a5) (l 1122313)) (n4 (l 11274616849) (l 0x7303900cc064) (l 3408193) (l 1122313)) (n4 (l 1507494) (l 0x10007e83b01b80bc) (l 59930565173323) (l 1122313)) (n4 (l 385041) (l 0xec07283881880a4) (l 8121016361) (l 1122313))) (n4 (n4 (l 12684992683) (l 98967321215016) (l 1106026) (l 1122313)) (n4 (l 46732801155093) (l 0x7c83641ae099) (l 3490145) (l 1122313)) (n4 (l 0xdc06d834819409a) (l 15435874311) (l 6241820701) (l 1122313)) (l 0x6f835c1a6097))) (n4 (n4 (n4 (l 0x7302600cc018) (l 3408249) (l 35738221977645) (l 1122313)) (n4 (l 16643981329) (l 15235063971) (l 3490133) (l 1122313)) (n4 (l 0x2c008002f01700b0020) (l 66524816023605) (l 0x6d03580b4056) (l 1122313)) (n4 (l 14228168788) (l 5973385241) (l 8389566549) (l 1122313))) (n4 (n4 (l 6376054863) (l 15436144742) (l 14967038159) (l 1122313)) (n4 (l 0xde06d834819409a) (l 0x5580ec05802b814808c016) (l 10671562903) (l 1122313)) (n4 (l 0x7e83741b60cd) (l 0x6d03500b4054) (l 73735) (l 1122313)) (n4 (l 0x4d00e803c01c00d4064014) (l 0x7e82f416a09d) (l 1204359) (l 1122313))) (n4 (n4 (l 1812111379) (l 1744981) (l 0x7c03000f0040) (l 1122313)) (n4 (l 3391851) (l 12416622761) (l 0x2c008002e01600a0020) (l 1122313)) (n4 (l 10805813403) (l 0x5e02e016a094) (l 3424597) (l 1122313)) (n4 (l 35737953542169) (l 10201653272) (l 13422878792) (l 1122313))) (n4 (n4 (l 0x5a80f406e03601ac09402a) (l 46734412128323) (l 10805829783) (l 1122313)) (n4 (l 958515) (l 11745435815) (l 15235113123) (l 1122313)) (n4 (l 1187977) (l 1507478) (l 1679533) (l 1122313)) (l 3490139))) (n4 (n4 (n4 (l 0xfc06e83681a809c) (l 0x2c008002f01700a0020) (l 15235326147) (l 1122313)) (n4 (l 14161600707) (l 0x5c02d4148094) (l 0x6f835c18e097) (l 1122313)) (n4 (l 14429659287) (l 0xb00548298148088) (l 8121147479) (l 1122313)) (n4 (l 3506553) (l 0x4d00e803801a80c8048014) (l 12080701492) (l 1122313))) (n4 (n4 (l 15369789635) (l 11275378728) (l 2072701) (l 1122313)) (n4 (l 0x7c03500f0054) (l 0xfc06e836819809c) (l 0x9f00fc05c01e) (l 1122313)) (n4 (l 0x8003f41d80bc) (l 1089642) (l 0x6c835c1aa0c9) (l 1122313)) (n4 (l 16644087928) (l 0xd204d0258128093) (l 0x77039c1c40a6) (l 1122313))) (n4 (n4 (l 8389615723) (l 0x5c826412a089) (l 0x6082c415e0a9) (l 1122313)) (n4 (l 3514795) (l 6375858207) (l 14430150867) (l 1122313)) (n4 (l 13422862408) (l 8121016421) (l 6241787981) (l 1122313)) (n4 (l 1810525) (l 0x640260090018) (l 0x1a809c04c0254124084) (l 1122313))) (n4 (n4 (l 10537361557) (l 7181459491) (l 8120770601) (l 1122313)) (n4 (l 0x6a826412a093) (l 0x5e02d4148094) (l 0x1b00b8050026412c088) (l 1122313)) (n4 (l 3359067) (l 401425) (l 1286277) (l 1122313)) (l 68725718605909)))) (n4 (n4 (n4 (n4 (l 0x8003e41b00b8) (l 1949918) (l 14630469639) (l 1122313)) (n4 (l 0x1680ac0540294144084) (l 0x7e83741b60d5) (l 0x7282d414a0a3) (l 1122313)) (n4 (l 14698602707) (l 15301640209) (l 868369) (l 1122313)) (n4 (l 12684992677) (l 0x73838818c0a6) (l 16643981319) (l 1122313))) (n4 (n4 (l 0x6a82d412a093) (l 0x77839c18e0a7) (l 12953526425) (l 1122313)) (n4 (l 3391829) (l 14228267092) (l 0x4d007803801a80c8048014) (l 1122313)) (n4 (l 2097374) (l 1187975) (l 3244315) (l 1122313)) (n4 (l 1007735) (l 14161191059) (l 1728595) (l 1122313))) (n4 (n4 (l 11274616839) (l 12886089792) (l 0xde06e036c1a40ca) (l 1122313)) (n4 (l 3440961) (l 1351813) (l 974965) (l 1122313)) (n4 (l 0x5e82e416a0a5) (l 12080021521) (l 12953526453) (l 1122313)) (n4 (l 16040911055) (l 0x1b00a004c8258128088) (l 3424633) (l 1122313))) (n4 (n4 (l 1613893) (l 6912811049) (l 0x7e03000f8040) (l 1122313)) (n4 (l 8121000009) (l 7852564533) (l 172037) (l 1122313)) (n4 (l 974899) (l 0x8083f41f20c1) (l 6778806339) (l 1122313)) (l 2039929))) (n4 (n4 (n4 (l 0xf806c8358190098) (l 0x7e03980f8066) (l 8389369947) (l 1122313)) (n4 (l 15504023779) (l 0xdc06c03541a4094) (l 0x5580ec05e02c015c0a4046) (l 1122313)) (n4 (l 0x2c008002f01700b0050) (l 0x7e830417a09d) (l 4362346521) (l 1122313)) (n4 (l 0x7e03680f805a) (l 8658067521) (l 0x7e03e00f8078) (l 1122313))) (n4 (n4 (l 7852564565) (l 0xd80680324188088) (l 10671579287) (l 1122313)) (n4 (l 1859795) (l 0x6c83541a60c5) (l 1417373) (l 1122313)) (n4 (l 0xda04f0270136092) (l 12953526441) (l 95669055742114) (l 1122313)) (n4 (l 29140078370853) (l 974931) (l 15906349229) (l 1122313))) (n4 (n4 (l 0x10006082e01600a0) (l 14967070935) (l 12416524441) (l 1122313)) (n4 (l 8121131109) (l 3408215) (l 10671546515) (l 1122313)) (n4 (l 11476983971) (l 3162371) (l 3195139) (l 1122313)) (n4 (l 13422362641) (l 0x7382bc1520a7) (l 1597603) (l 1122313))) (n4 (n4 (l 12885426193) (l 35737416605737) (l 1515577) (l 1122313)) (n4 (l 12684861589) (l 3440993) (l 16040452263) (l 1122313)) (n4 (l 3375457) (l 16040845519) (l 0x73833c18e0c3) (l 1122313)) (l 0x204042011004800c004))) (n4 (n4 (n4 (l 4362346525) (l 3391797) (l 0xde06e036c1a409a) (l 1122313)) (n4 (l 16711622825) (l 3375445) (l 1392794) (l 1122313)) (n4 (l 1695889) (l 1679517) (l 3227941) (l 1122313)) (n4 (l 14630920282) (l 44535120453701) (l 1826911) (l 1122313))) (n4 (n4 (l 6376087639) (l 14161207443) (l 1335431) (l 1122313)) (n4 (l 0x7c83641aa099) (l 15906611405) (l 0x6c82e4132095) (l 1122313)) (n4 (l 0x5f010007d03d01d00d803c) (l 0x4600b0038010006402c014) (l 14027432133) (l 1122313)) (n4 (l 66524816023593) (l 16644186232) (l 8121147495) (l 1122313))) (n4 (n4 (l 8121131061) (l 3350935) (l 17181909176) (l 1122313)) (n4 (l 0x6482a4132089) (l 0x1700a004c8258128088) (l 1269787) (l 1122313)) (n4 (l 14698111123) (l 0x150098048022410c084) (l 0xe6072038c1840a2) (l 1122313)) (n4 (l 0x7e830417a0ad) (l 3408225) (l 0x7c03900f0064) (l 1122313))) (n4 (n4 (l 139273) (l 0x1ac0ce064031c184086) (l 12684861595) (l 1122313)) (n4 (l 48934106505241) (l 1187857) (l 14832738501) (l 1122313)) (n4 (l 10403094675) (l 15906218155) (l 0x7282b41520a5) (l 1122313)) (l 188423))) (n4 (n4 (n4 (l 0x6a82d413a095) (l 0xdc06a8348188094) (l 3557187619) (l 1122313)) (n4 (l 1368199) (l 3359063) (l 6376054815) (l 1122313)) (n4 (l 0x1cc0ce064031c184086) (l 11745419427) (l 0x7c03680f005a) (l 1122313)) (n4 (l 13758980293) (l 0x4d00e803c01c00d4064024) (l 6778806307) (l 1122313))) (n4 (n4 (l 0x6a83341920c5) (l 8389566565) (l 14966579355) (l 1122313)) (n4 (l 15301640199) (l 3490073) (l 0xd8068032418c0c4) (l 1122313)) (n4 (l 14429642899) (l 3547567) (l 0x6b02a00ac028) (l 1122313)) (n4 (l 0x5f010007d03a01b00b803c) (l 14698127515) (l 73733) (l 1122313))) (n4 (n4 (l 66524816023577) (l 0x1c80cc0640314184084) (l 14967070927) (l 1122313)) (n4 (l 17249018049) (l 4362346527) (l 0xdd06d035019809c) (l 1122313)) (n4 (l 16711876792) (l 0x73832418e0c3) (l 15503532199) (l 1122313)) (n4 (l 0x6c82e4132097) (l 16040911023) (l 1851602) (l 1122313))) (n4 (n4 (l 0xc2051024810c084) (l 10134659219) (l 14832345237) (l 1122313)) (n4 (l 1540266) (l 0xe205502981480a3) (l 3522869) (l 1122313)) (n4 (l 14698569875) (l 5704933443) (l 1007715) (l 1122313)) (l 0xa104f0270130090)))) (n4 (n4 (n4 (n4 (l 13356277955) (l 0x7e830417a0b5) (l 0x7e02d00f8034) (l 1122313)) (n4 (l 0x7e02a00f8028) (l 14027448519) (l 1187973) (l 1122313)) (n4 (l 0x1c80ac0540294144084) (l 3457383) (l 17249050873) (l 1122313)) (n4 (l 16711688377) (l 0xd00648318188088) (l 0x50010004101e00e0060020) (l 1122313))) (n4 (n4 (l 10268893331) (l 1122437) (l 0x5680f405e02e016c0a401a) (l 1122313)) (n4 (l 0x5e82d414a095) (l 5973385289) (l 0x6a832418a0c3) (l 1122313)) (n4 (l 0x16809c04c0254124084) (l 3441021) (l 0x5e010007903b01d00b0038) (l 1122313)) (n4 (l 14698569923) (l 66524279021593) (l 0x5c82d4152099) (l 1122313))) (n4 (n4 (l 0xdc06c03541a40c4) (l 16040468655) (l 66524279119897) (l 1122313)) (n4 (l 11745452195) (l 0x7683941c60c5) (l 3391859) (l 1122313)) (n4 (l 0x7382bc14e0a3) (l 253969) (l 6241869909) (l 1122313)) (n4 (l 679987) (l 0xf806c83581a80c8) (l 0x73835c18e0c3) (l 1122313))) (n4 (n4 (l 16912539772) (l 0x7202a00c8028) (l 14832771277) (l 1122313)) (n4 (l 15435874321) (l 0x7c82e4152099) (l 3211535) (l 1122313)) (n4 (l 15906480325) (l 15504007363) (l 0x7c82e416a0a9) (l 1122313)) (l 5973401685))) (n4 (n4 (n4 (l 16711622837) (l 3457387) (l 56630687899719) (l 1122313)) (n4 (l 0x7e03200f8048) (l 14966972619) (l 3309887) (l 1122313)) (n4 (l 0x420090028008002400c004) (l 16643981418) (l 15301640197) (l 1122313)) (n4 (l 1220741) (l 0xf806c8350190098) (l 12685058221) (l 1122313))) (n4 (n4 (l 3424599) (l 0x2c008002f01600a0020) (l 8389369941) (l 1122313)) (n4 (l 0x7e03580f8056) (l 1548349) (l 3422724115) (l 1122313)) (n4 (l 1679505) (l 630801) (l 15369789603) (l 1122313)) (n4 (l 1286289) (l 0xde06e036c19409a) (l 0x7382a414e0a3) (l 1122313))) (n4 (n4 (l 1237127) (l 0x6a02d00a8034) (l 16040714439) (l 1122313)) (n4 (l 0x5a80dc06c035818809402a) (l 0x7e83b01b80bc) (l 1351717) (l 1122313)) (n4 (l 0x5580ec05e02c015c0a4016) (l 35738221977629) (l 1597575) (l 1122313)) (n4 (l 12953559221) (l 0xde06b834818c096) (l 46731190542357) (l 1122313))) (n4 (n4 (l 13422362631) (l 16912449553) (l 16912449642) (l 1122313)) (n4 (l 4094009381) (l 14698586323) (l 8120901705) (l 1122313)) (n4 (l 0x7c8304172099) (l 0x5f010007d03d01d00d805c) (l 0xc00508278130090) (l 1122313)) (l 0x7e83741aa0cd))) (n4 (n4 (n4 (l 56630687948871) (l 15302008932) (l 8120901717) (l 1122313)) (n4 (l 14630838362) (l 270353) (l 0x60828413e099) (l 1122313)) (n4 (l 0xcc0560270120084) (l 0xdc06c0354188094) (l 5704933395) (l 1122313)) (n4 (l 0x5e82e416a095) (l 10805829787) (l 0x22c01e00c005c024006) (l 1122313))) (n4 (n4 (l 1106053) (l 68723839311925) (l 11879686309) (l 1122313)) (n4 (l 12416622745) (l 3227925) (l 0x5500e805802a8148088014) (l 1122313)) (n4 (l 0x6a82d4132095) (l 8120901657) (l 0x7302a00cc028) (l 1122313)) (n4 (l 0x73835c1920c7) (l 0xb80548298148088) (l 0x7e02600f8018) (l 1122313))) (n4 (n4 (l 3522841) (l 0x10006082f01700a0) (l 66526426882121) (l 1122313)) (n4 (l 35737953542185) (l 8120901719) (l 0x7c02600f0018) (l 1122313)) (n4 (l 0x7603941c40c4) (l 3252619) (l 0x6b03500ac054) (l 1122313)) (n4 (l 12080021511) (l 565253) (l 0x7303680cc05a) (l 1122313))) (n4 (n4 (l 0x1d80dc06803341940c4) (l 5436448837) (l 1695879) (l 1122313)) (n4 (l 0x7c83641ae0d5) (l 10201636888) (l 14966989007) (l 1122313)) (n4 (l 15301910628) (l 52233044189259) (l 868359) (l 1122313)) (l 0xc00508278138090))) (n4 (n4 (n4 (l 663569) (l 0x6082e4152099) (l 0x7303000cc040) (l 1122313)) (n4 (l 0x4600b003800c8058028008) (l 0x8003f41d80dc) (l 0xb805802a4148088) (l 1122313)) (n4 (l 0x8003e41b00b8) (l 0x5500e805c02c01540a4014) (l 14832345243) (l 1122313)) (n4 (l 0xd906b0350190098) (l 14966595743) (l 1122313) (l 1122313))) (n4 (n4 (l 0x1f00c005c82d0150098) (l 237585) (l 0xd806a8348188094) (l 1122313)) (n4 (l 3359083) (l 0x5c826412e095) (l 3490135) (l 1122313)) (n4 (l 3244301) (l 8389369885) (l 12885991488) (l 1122313)) (n4 (l 0x6703301960c2) (l 66526426882133) (l 1122313) (l 1122313))) (n4 (n4 (l 16912523388) (l 5973401673) (l 0x1c40d206503181880c3) (l 1122313)) (n4 (l 1777753) (l 3359091) (l 0x7203680c805a) (l 1122313)) (n4 (l 0x1700b00548298148088) (l 0x7e83741b609d) (l 6376005711) (l 1122313)) (n4 (l 0x4600b00380100064028008) (l 14227767313) (l 1122313) (l 1122313))) (n4 (n4 (l 0x4d00e803c01c00d4048014) (l 15503515811) (l 0x7603941880a4) (l 1122313)) (n4 (l 14698143899) (l 14430134467) (l 0x6c835c192099) (l 1122313)) (n4 (l 0x7203500c8054) (l 70926889590849) (l 3391869) (l 1122313)) (l 0x72835418a0c3))))) (l 1122313) (l 1122313) (l 1122313))
set_option maxRecDepth 524288 in
private def pShared : Prog := (q (q (ReplayFast.packedGroup 6 0x1b8e3cc847a8db729a4b6083b12ed11b4e9648dc88d9738c430946c3a632028235dc25122a11ace31c8e2121f11aaebb08b008d474e045c885f88d374da41ec8a308d274e24554468ba0a23ae447086f88d071b04314467bac021be2339c6391c4221c2335c88923122b22331c1690d1236e232dc1a10c05194e0a095488c970504b04464386e2004231dc0e92ee118ce20897708c5719046804623aa42172464884512cc222c494c90608c374c0430191608c2723640f087808c1755847604603aa42172407d45fba6d25dc22f9c2310bd755845f045e387025cc425045dba3122d42121c2432131078e88c81e28ba7042424845cb86d24ea22e1c0d302c110ce0708551086516eea5883f08b67164c22445ab88b63b421a1c3431141168e98091608b3754842e4912111620de424481d302e230822c9c2bb0b61162e0b48a408b075424768457b9c620d8a229c4532b810eee22881010775114e71884528ae754842e487891162448442c456b88921e042b1c18b1ea1156e10485c908d2154e09493e884e709cc5d8423b99b208ea2a5c3d91601150e49893708a775d842b845339c9214aea1884488a470ea4734451b88d24fa2289d1e127023b44760850ba832092a045c08b01d252e40f8850b0cc204c496887711dd1142e30c8503821213ee1d082090261022e4508a910a021e64b288769011513ce1c080e12aa113ae8b08679207248c4538954114a2112c73080991dd1138e4508a910a021e64045c8590116138c8b0408b9e120a2481c90a92462022c42044e3aa42172426d842920d2386226dd5210b92114464884b9243241847408e1889a7244454885010f320e842e4879112523c64269830b03a63b048d886d1250249e472095612ae2130a269d4690f320a24a9085c908c22124aa082a114e20a44918884111120dea061cc912432366406144cb84625dc2261c8a11ad22162259cef928d2478410485c9125212ca255ca910a0208cc7688ef928d2478404996510ed208242e484b90d7224848608109122212ce11d8c2127d23c448d88e6129320bac225423b82e250c4a4c844904765c42119c4b90d72430424dd4191601024e2808a912ca21da425c86b9231243043cc80931da2506424d80111d8208cc8d8938118420ea430c844b12220a44a1882a129523342049c5010f3246241449521041217248f09469012614e47308a71096655047608a5108c20ea4420830b184206444888dc110f212aa119c2090b921ae490c8099025251046e0449b893612cc1198ed089674624280828923c251a477c853914e255045288841032212cc25d916121522164534956123d24a0225dd5210b9222c2259d5210b922d24255d28123d2128e4589160893746242808e6104663b4477c809385124784a34809289270aec230448ba9624942241c28109721ae49b8447b85122102239c8a108d70e842e482510675118e488845b8c32100a229c6191221112e1448c78888727e44e0443b93f23842219c6f9059110aeaa89770884733c43e0441ba8623342209c2512501102e1d085c924f1100e1d0820906e204c21fdc0392d810fce16c8a6887d71a2426843e393022fa21edd5892a610f4e36c8e1880f701ec93043cb87721d84b0c43c3a14213a21ddca1120010ece49888108757566493c43a3a7425a221cdc3a1041246c43a04393aae20caa1c5c28907070ea463c437b83223862035c6c100d50dce81c923086d7056c63c4363826224421adc8d91bf21e021a9c6c12e810d2e5dc9050868732c419dd5711c8105ae618816a86671804a688558865732c42944323a552176418dc23117c1020e6bc8082862750a4014430b82a231241314303ac42522217dc5c10ab10bce4fc948885d704ec42442e38c22116216dc12900210b4e6009150859746246e442c3828202e215dd54114e10ace494949885571ce4b6042a385220a847a8429ba14202a2149d4310ef10a2e01c857085071544928427b903202a2139c141190109ae890855884c724a40e9403b8076480212dc03b2a91094eab896e8849700e48a84243a6a207aa11dc141176108ce01c801084570a8442842238cd2086e1b48af0842744845f0420b82825c42101d71102820c420fdd6e102421aa20f9c621293107ae55c8d0083c70544a4c41db930234020e9d4692931072e14c8f2883873d649c8828925b106ee01c8dc883675c2422c41ab931245420d1ccb12a01066eab88a08832732c46e4418b854257e20c1c3d90ae105eea888dc882e733c49f8416b8ea211620b1cb492911056e1b4924882a739a40a5d24902870da4a60413b85420a42099d5990ae104aeab096c0824724c479c411b8c324542089d291079207e2085c6190021040e36c80e281f7448445840f383422c02075c6d91c21038e9b494e9064102ae055885081b73dc489c8aa881a74a24065d54105f1030e1a081f081770c6492840b3a9725dc2055c2a11091028e8e08c188097012c3d8409b8aa24142049c53918f2022e538954114a1020e264845880f74e64039d6892b122a22035cd310f61018e39c8d0080b70544738405391b21342025d2612a6256249cc4043a732498201dc141193100ceb5c8e10805711a41904023aae2384200dc4d921f1004e5ac93b92301002e5ac90808007000c82c8b592ab1000e17487991051) (q (ReplayFast.packedGroup 6 0xde49508da1115227ec6e186e89c370de44808bd90252372a709d0491d12044a705c70b07e1380e7548a089bf70e442ec4deba17237aa6f9c0112ec228cc2484deb8ce61c641c14de39326376ea0c91509b3717646b487891b364aa26e9d46101a214e26e5d5e90c72226466d4dc3821636446914b9b97522e6a67dcda119f635ea6ddd0b908f536ce2ec8d69255246c49508da111521c8c6d5c78912a5368e1448ac89b371c8c4744d93938249a44084d8ba0b2262a6c1cef903a535ee9d887ea9ae7062c9944d6b82d21e022edc5db1591358e5a48a689ab73884588831a9307220c4c14d5382d2306a6a5d6491a871fa456087809a7732843f48c789a6741243588e7099f71c4467d4b3ba70234e459d467391b207841d490b91c921b24a60879302b6326463c8b810d9527ce9508da1115219cc4f94d2b8e124942691d5e91c4218e469090f918a62ee45744d1b9422344e5dc88708d674da43594673a542368445490b90ce62ee44d14b7baa122dea685d1e10895340e08484e899f73dc44e54cf397925402339d2a11b4222a43b490b90ce6268a675c18b1b7204ec3618f411081338eac8967100d52e6e31c88991735336e6e08c4123921fca669c2a30891332e51c85a8998718e444c925925922d421b9cf0906e532ee3108e9903a5014e0f08052996709a450c88529957100402c804a99473384764845885c713a453c908921c20b8a64dcd0103524942649d5612111322eb3890710d85320e01c852898f74324639c711102131ae5b4804298c755c41288ed898b726ec4e1891298a718e47108c58989710841e888289887328484c4c3b9df22d2a619c1911cc24b620d9cc29036530ae9b48a30984738243e88ac8983749043614c13ac0219c43ed4c0ba6d253a408c403b80761b22601cba90ae12fee144923097e700042b84beb83422e4a5f1c5f12ee12f6e45c956908912f4e0f485d110752f2e76089b3138626ec4b9476ba1721daa5e1c23104d52eee8488ae2976726ec4c54bab99b2078a5d1d12123f12e6e2348c409727448408c4b8b8ff204625c1d459205231e25bdd05903e52dce05484e92e12020a5b5c19117c12d8e9fc86d906412d6e6f889c91081156e610855b0a012d4e0008b0096970a2429c4b438512230a59dc5810d912cce4e189b312552cae1189088964728e433d41538752054c1c1ce4907052c6e1cc8da900f52c4ea188f0096173624728843096074da4b408afb88d22e22579c2a929312bae5f0855926121f0a571c4691b912b6e47d949095a744e44254acb846200a2561cb210ff245e216dc2d105b52aee03c8a5911712ace84080d126f12aae32889c3136626ec4a54aa38252454254dd4610a712a4e54986d1189226a2549c50905522882545d03128e12a0e8649721138529ee9ec80412cc129ce87884b094d750847944a638e124ec45f84a5b8a322702529d43110d1292e020885294872b040b491a094772c4431c8a689467060440149eba77233647b44a03940627aa515cd990051288e66c92c0943743e48f8811894273a84bb84a0b89e23722501cb5919b256824fdcb59135527ce818894a93d720a4480935893c724cc49589c093a748a44e949dba8625aa4b0c49d38c121f0a441c169110526ae5d089aa934719244d1499ba9f2266a4c9c1791325262e374898a930733a44c1497b8ad225ea4b9c18912e525ae5ec896a92c74aa44b1495b8bb2256a4a9c8e912a5252e714894a939748644e54943a432250a491c8991245206e44c881a90272264409486383a2532443149cb81b22aa24e1d539155126ee8688aa893675b2455449ababc207c24d1c44103e1266e1b081f0932706640f8498ba71207c24c1d1a903e125eeba481f092e759a40f8496b9e9207c24b1c8c903e1256e18481f092a74d040f8494b84b207c24a1cc9103e124ee2d081f0926735040f8492b84e207c2491c48103e1246e8ec81f0922704e40f848ab92a222aa485c951241122ce20488b291374f0444d49039ab2514247dcd5915b123ce3608d809187050446146c385421b0a475c2a12b0122eeaa088ba91c755042f448db99e20562469c3690f91232e1b492f89187280405048bb96f20282459c6e124c122ae4309688914713e4b44489b8d025a22449c5f10865222e494823a86b707841ad488391e20faa369d0910da521ee5ac830a81b7350406d48738fa25962435cf591ac1218eb78843890b74e44570455b9752156a429cd4120c1212e6a089d090873504238483b8c721262419c6392ed120ae31c944090470824adc481b89023542409c4811001202e10487f0900704e400447fb9c4213023f9c2090fb11fae13890088fc7388474047db9c4225c23e9cb1101811f2e58884188f872c44108473b84121cea33dc6710cf51eee87090c10f67572429047ab954227023d1d1c110711e6e1a88dc08f270504900478b85420d223c1d0f11a011a0e34192608ef73744a584773ad121024820476ba06233221edc3db0f611d8e00084788eb714c41f8475395821d2e8188db88e8718241f8473b9cb215243f8422384463c02399d46119911cae39c87408e4755c4294471b93f22822389cc99176233e43c08081089110ee1a0843a8e171c24a5847038d221f84a4c80ab00b51bee79087b908b11bce06488b9181248c2375c5610a51) (ReplayFast.packedGroup 6 0x13c4b208f38a5572d2439147ab8e221eaa951c7111c454a6ebac84a928623364b6883f125274c443488ab9130220c471dd0310ad51ceea8880630e7214a439d83f10eb61d042549701296109eea848929106241e4a88881904f6042471d8958a51744e44085283a42229a293dcd090a51122e5fc8f38a4e71c44408917124e658e47b084b1091549ce1f88d0109624ac4a58526ba8f23402931c7e90711496e0d0925384a215c2569d6e915a63842925c07117d1490e8849088a4774da47508b2113560ac498097291ad24604a78908124672a04109522b8562488e38888110082270290dc8f103c24c82909d21313325ca459452139ad21e24a6c520ba852520228dd1310a35480ea3080d106e547ee9b4968121f147ce92891eba3a212c28f1d13115c52ece4e18bb28d2745c43d08692a3b70ac42cc8ad110e1474e85c913aa3970fc43848810a38713c45044a639502298a8ddc0e1100546ce7b88810a35729842a051a38c220fc28cdc79901a210c28c9c0610df1462e18c83f0a3073924a188cd3228545ee5e48528a2e70ea43a4841a90471fcc411962906a231028b5c3b10a41458e12892510a621faa8adc9bb138626cc4c947e397825984a6887e29ea74e047a95153910231440344ceb816233aa655ce091955054e9c081529637378458d4523a702148a339c7490ce5452e0f08e329a670d646994c8b9722322a8a1d381070544ee4788662a267592469d512ba3c2360a891d4691875446e9c08b8294b70d0452d5113996233ca561c0e91585392e58c8e4aa2172f0450c88b0a20726ec4d989c312c543ee4dd89b31386266a879c8db05c13a6e82c928121263a6c64c88a104165b440f950eba2c2438e0948bf2a1b72f2c46c81e10e920ea4089814b1bd5140e28195c0a1a7212409d90cb9ff62102861d2810e561b444884edb90b20e842e48edaa1774a045f9915118425aa41b88910a1670a2c7684a13aee2284c5908943215748445f04f5bada2228436c977108763d6a619d231187622248c48e1918662d42851cbe1186629a2781d6492172170478186e2a1371124a8c8f431555424e62488d90e060d6a845c72b1221420e9088c6a87a73b4482c8b7b1b063ac4b688501108222840c885f3250247a41e9916095b71404144879918f25dc479d8aab158203447318449188650c45b8814910b62b6c8104c6b9eb65dc283dc4e117a209841fd8ab92ee25a4483d8a6918023084724943113b631e442093490892090401089b12e7227640398c6aa0f75a4454886b91cc219647488c7910662a645f991609e273b446008f132ee1418e730906317d141ce3a986f115562ae4835d6c120c748447a1505b9da21b4477145db92220d64799874925023264610855b08d6194c1618f2b00020a243cc844b1142458473090390bb5414e8b093f90a020a2468586e31cc206445a8866b1c31412e548964921721bc455c839aa0873b441548c492da24a041a18910a07740ec610874908c540ee8d884510d4204045e590231e5624445d483590a024a047848472a06704a4795502b86f22dac42050238b72100a7b5ca912c9242e47998db9058224444908f6aa0372a44b2490b90ca63264799846289f73264799891106e25dc427d96910b720e0c6105013aee243a41f086b91e7604a422d85210eb614a2805c2090b921a8408084511556374c8c48b5117322bac2f19770a0070e0c7fdd6912ee13fce2ad8ed09fd7162c6dc8c990ca6082c0f98d831d625b4428083831082228461081911d3611a438d8aea9e6738c47194f4b97963d2c5908ea11ca6250c5988f330316262436589109fc71ae4509883a875721641d085c907553f6e540894307d208242e48eea9fa713647e5d69914d13f0e5a496c09f772ac4bb84fb3823221c4b4085eb10753eae45086b9107612242d14fa39932082c5d54f9b8b4622821d5d56107553e4e1688f828ae73b44a8491e922c215cc77986d906f212244448501184251a465d84610576394cbb84f8b90b25ca44c88ed10cb645827c1cb990ae13dee91487ca98572a4428084d91855048e20881229ee758842944f4b8d42040422890b920623d2c5484f6b95723aaa13dc10904f50a6e084829a9ec7260459c4f5bac822fe44a1472baa221caa7a9c7491bd53d2e5dc8aaa9e875dc479dc5f10d32250a799c3a10b9249e44848e409e5708242e486b91b824fa44f8882a9e4704a42b84f1b8a62494204dc5f101353c4e2f886991066250c785d21117d13c0e0c8855885f736e40c882fa9df710a44294ef3aa4217248908e188c37186c4504eeb81322d42771d2811db7558493c4ed3a0d21f8a765d11115553b0e2a885a89d775064ae04eb3a0d21f6a755c3a104120702725d0691c953a8e2d589109d370e842e4957122623902749c4d914611cae1d082090e553a2ea888d489d070fc492891d114e539ee1b881aa9ce713646a44ccb9772332c1a54e6b91a228ca731c0512b521122659c8b119662f0272dc49114662822729c6a102021144b488bb92462034455545039962140a725c5990fb5390e244883a9c7717844054c6baaf231aa719c8d90de138ae49589131411388e4908b089c37248435d4dc3a54236844548e490f322f644d58129173527ee9508da11152268c1bc92a11b4222a435989fb1742370c70d86e89b87))) (q (q (ReplayFast.packedGroup 6 0x62c4dc91331a962b043658e6115725ccc68858438a760922c1dc589163560ce73d8328b057574c19456d385625b4a725c37919b24ee482c8b5928121cc47bc8ee122624da428d580b8436172c2118ee129c6554cc058769157226e468091e317a65024780877923120ea47bc936910e228c459c97711e72538472558239ad22c6ac0dd2ab06515c2e77080d12e1622e2c09c1b1189234440b8956b2811602e46c955284e709cc910580393421ca468c8cb911f2170459597c2afe72084bf941cb839634a2bfdc78309215fce8cc8c88afd73984b6d57e3a8625aa478057db92120c6abe9cbe112122baabe5cbd322d55c4eb899770a8e72084a394e7385b239cabe1c2010d1256aabddd0b12ef55ece8589782ae870ea4ba157ab92121f0abd1d2d921e609e2bcdd0310b6703442d99202af2744c49fc851aaf172524b494b8b96422e2abc1c0e109615dee1c084b0aee70e0440151f39d5214a429891f30eb55dae31880d105715d8e8c894312db15d6e85c914287e713641f95753a4d21c6aba5d71914555cee521973b23715d0e3b596fbadf6184ab9dd4010c615cceacc8d48ae5752e43e1572393c20b646a4571ba796142c35155a3ab4627c40dd5713a25221c2ae1d2231c222b4ca0d95c2a2a755ec8a9570b97625c0e16182cb1ba55bee12d9132ade70ac49195473a5324bc2b45d68b28e55bae17487e928e1146e1a88afb08d2146c73c8822adc72d6422456db80723522b69cad304d23842b51d6a3225533ae4b092b919d621aab65c85b25720524361952924c55a6e15c903128911cce399969b2ab11cceb4d8732a2d7326c8b58d00ad8750641ec825100215aee89081a117d631641588e6117c24ce408956b38ed618c4a8c8cc0ad5727a436156a38926448ab49d69b2d2631e2b4dcca105125122b49c76b2a3218c2b45ccd920b228a2b41c3f92be65cc48c9567b87f23402b39c609296159aeab8939a9b4738243e88da30451542e294950b1411598e6b49080acb708c4add5623ac460722b29c70113b210c2b21cd132c86592e5dc81191c86344a921d4b92485590e77883b11a0158ee4988bb91a260464018932b25a23722b19c4a90a5158ae70087890431588eaf88338ac3736643dd561398725d443449630ac173cc49cd56039b325dc2afdc2d11e45396e3848283092224c472d55f387f2578aaf5cd7114551eee38895b10051532e3d987bb2995578e4049592abb701046d88028ab27564c92855038aa2540c04d48938f761a2c3d9cc510f65540ea818892aba7094439155cba4820582ae1d73115d556ee5f093090ab156cea5095d9282201eaad5d43905e2304403d55a381d252e44d151938592464c828559bad621482181c4690605564e64d94b0ab171e84248558389e62f8aabdd4190d75458e6e4916314110bee85c813b03160bec6ddc7991b75498e65092628f0720243c14dbbac9236ea931cac124c555ce7249172a33754648cd556b85b22b8aab1cca126c5110e1a08442aab74da48d54a63a972298a901c9792405546ea5c951aa8f71e44a3d4e6b8f5239aaaa9ca591bd25862aa5d2712a872dc4224553b98022fcaa99cb9917e554ae2e881e91065548e61484c914f12d0e5a18828aa375c248848f28aa2755846b1550b85b2200aa81c061059153ee5ac8c60a9e7122474954eb9de23402a71c07914b24d227bdc6091ef5536e0488d12a9a7122400dcbb90035532e37c943aa347468c3e154c3823221c426c8030a9770fe41645493a29223645b046a38d4624e40589320a827504ca4982e8a9670fe492854ab8e724f4aa51c52915f22822a3dd47b18964d848c0549b98e228229f9d3f3285658c2a49c3310bf1522eba88b9116c1520e15c883106e608e2a3dd5a122b23da2a39d3591c920ba2a35cc130fb64f448885463a3e243845f4545b82a2478449c545396b20ae2a25d3db2ea223c4b18544382a20cc4990543b8be23b0aa19d43319824e0480c543383c2592449c542ba3c218846605423a43638045c89018a8370064425541381624784ba85403a806502e31081e116c1500eb18815120314fee18c8bf0a7e71884b2482e8a7974f2c70080b119814fae009914112f220a29f1cf0904414f6e31083311c014f4e6548e72a79723c4b2485f8a78742c492853bba0b20aca9d9cbb9199619ec2d453aba8c203445ac9230a74748e497451fb89b247ea9cdc2312dd14e4e3c49080a717026407c4783a1e249443c19383835252c29bdd26914b54dce95988111122470a9b5c0f91b914d8ea8c9142a6b712a45044e83a226258cbb893c91d054d4e4b1977110224ccc52489192697230463451aba9d246aa9a1cbc906554cee0f58bd309625dc4790906910e1038e780918901c538eeb2889312eb23364a188e3aa66743e450d883aa65721c45a08118a5b744c496d532386825dc298dd11918925b44a348c6120f22eec0245313aeb22f24a8c8c7902a60b8499c88db22e609e483c9101196245a42bc528b90864324945530bae424c0c4b18bf91712478c71c5303ac42380a97dcbc914114bce4b196211411444e5e491c28247048c9fc965122265d6402490792a3224a48c14b6b96d64b62975d33114114b8e0208810a5b74b24a8052d39ee20d044e08a0924d246ca965c23100454b0e33485cb11714aeeb8c89c0a567) (ReplayFast.packedGroup 4 0x5a8c3b88b8b1981662e23487711716662acc9d26915865acacc5c2b92d463302695cd2b2b25382e95891d11c15658e1f8996324a1660e408878321e23c6acbdd2292ce565ce95891d10b7565ae3b481192d65658e8e8977ab2b7484418d5943af9628c4ca190f8b2a757445d15943a7a2650c574594b81d22fe4bb85943a1c249aac9dc96901123722c99d39329e164ae5e48e4122d2528c66d59239db24364720591b81e21c844585913a2621e6a8d1c9d323455fee38d97fab21749442549592b2070de49ac87492862044ca6085cb117237649a456d3a6d227e4b6958fb8516508ac79d561174563ae8908c0ab1c7508461481d8b1b74f8474c92ab022152aea5596a0b1a736a43ac82a907260442c65c3931b51630e9f08171162562ee6d4833109960bc2c59d6110f120bc2c55d6a10da2312408892ab0eb1628e808946101a2250448095fb27c11d8e1b890110eb203cc1e0956327c216e43b1589b8eb254ec9f097e32ba60442c49c1b90fa255cc87193e0b11708a4a6487d124b657ec08893e112025f8ac41d1b130f719e42b85873a9524b840c8822b05760c6c61193390b22148ac35c3a90eb20c0408886790265618e35581b913221aec088585ba2620c0ac29cf790f02558cbc58ab92fd63442c25d5330e6225e4bcd57338ca6)) (q (ReplayFast.packedGroup 1 0x14448d159ab8f5218eacd1d3c332c5666e4148a8b22922d843658c9905862a6c53d93ea971758c497d821914123424b948830ad4751e4ca582b92376) (ReplayFast.packedGroup 0 0x670e8e89782b3774644195962aa70714c42549382b367))))
private def commonOut : List (Nat × Nat) := [(2413,92919873921177),(1509,0xce05a02b813c034),(3237,15369691331),(133,0x8003e41b00c1),(1257,98967523492005),(101,3383659),(1173,0xc20538288124084),(2329,0x1ca0e206a83241520a3),(1309,12349513861),(73,0x37c1ba0d806b035012e091),(3073,0x1ce0a403e81b40d6011),(2869,0x77039c1ca0a9),(1473,0x5500e805c02c015406a013),(421,0xde06e036c1aa09a),(2665,0x1b60d5064831016a099),(305,0x5e00f207402c015c082038),(1657,0x5c02bc152096),(785,0x1cc0d806b0354192091),(2113,0x1ca0e206b82d414a091),(953,0x32a04c0160070020004),(2821,0xee073839415e0a9),(3249,0x6d02a814609e),(1089,0x2f808003e81ac0ca03c),(1393,14429913241),(377,0x7382e0146096),(945,0x5501f20da0648304168007),(3205,11208507546),(1865,0x1b80d806a834816a099),(353,3449175),(3253,0x1f80da06c034818805d),(1221,0xf80610288124078),(1429,0x76039c1ca0a4),(2573,0xd6067032018e0c5),(2469,0x32418e0c505802a414c0a4),(1629,0xbc02000fa07902c015c052019),(2905,0x7e03681a805d),(1533,0x5580ec05e02c015c0aa046),(2957,0x7c83901a8075),(1073,0x840120050009),(2985,0xe706f835c18e0a3),(1125,3514711),(3257,95668384538779),(1525,0x1f20e506e03541a40c9),(669,0x7c835c1920b8),(145,0x1cc0df06c835c1920c605782a412c07903301540a4035),(1365,0xda06702b813c05a),(2941,0x10007d03d01700b605802a810406a014),(1297,0xe404c01e40c8059),(693,0x8003e81e80e805e02e0160078020),(1977,12349415587),(2581,0x7e03500f2075),(1273,8926503005),(277,3416373),(2353,0x2b407d02d815409401a),(1641,0x2aa08002f01700b0020),(373,3088725),(621,0x3981c80d606a0324184091),(1001,0xe405a02b014a0a2),(1881,0xe407183301900c5),(2653,0xde06d834819409f),(829,13826089157),(37,0x4e02100b804401e009004000c004),(2421,11141374099),(3061,0x7c82f016a015),(1101,0x32204c0160070020004),(989,0x73838819e0c3),(825,0xfa05502080d4064019),(65,0x1fa0dd06d82b0120084),(1085,0x17803c815c082035),(5,0xe406b01e40c8059),(601,0xd804b02440f205e02e015c0aa041),(2305,0x156033816c0ae049),(697,0x7c039c1ca0e206a82440fa029),(1885,0x8083e412207c),(2681,0x1b80d5069032416a099),(2853,0x6e036c1aa0c906202d0138092),(2521,0xdc06d835418a09a),(3153,0xab03e41b40d502b811802c007),(2161,16711753881),(269,3514649),(2205,0x2f808003e81ac0ca05c),(941,12617834659),(1357,0x5580ec05e02d81600ae016),(1953,0x71036c144091),(1949,0x6d834c144091),(393,0xee073838819e0c9),(1813,0x610288124084),(597,0x4041be0dd06c03581a8091),(2857,0x2c008002f016009a045),(1037,92369178460297),(89,15369650339),(2725,0x58010005c02c015c08201f),(1433,0x33815c0a70510278120084),(309,0xec07283881aa0c9),(2973,16913219707),(833,0x30a04e0170078020006),(3185,0x3f41ca0dc06a834019a0ca),(1501,14429986969),(1981,0x7202ac1500a5),(2365,15503655087),(741,3514721),(609,0x730390122079),(973,0x3601920b80548280132094),(2001,0x2fa08003c81d806a019),(41,0x5f010007d03d01b0082035),(2841,12349464747),(2945,0x34a0b803b016c0b0057),(3093,0x7c839c050011),(505,0x6a82d4148099),(481,0x8003f41d80c1),(3297,0xda06182f413c09b),(2441,0x3981b40af05481d00cc05802a8148070035019006402c014),(1561,0xab05501a00c905c028013208803c81d80e805e02c015c0aa052),(2813,16711852185),(2481,0x2a805b02a814806a019),(2061,0x5541f20d404881f40d8035),(249,0x5e010007d03c81d80b0038),(1253,0x6702b813c085),(1933,11208515738),(1633,0xc105c027c132085),(437,0x6b40e805c02c01540a4014),(1945,0x5f00fa0740360170082035),(2917,0xd0856822807d03d01d80e806d035816c0aa05201a0070030015),(1389,0x1600ad05501c40d606702b814409e04882000fa07402e0154082034),(2661,0xfc06d835019c0c206002f4168093),(869,0x2f807d03d0170082035),(745,16980361409),(2909,0x13407c83941b80d506480f0070035),(865,0x6840f407603a01880a4032),(1573,0xf806b0164092019),(3013,0xaa03f01b40d603a01600aa014),(1405,0xde06c035c1a4099),(397,0x7383941880a4),(821,0x55818e09703b01600ae052),(1709,15504023685),(1505,0xec07383941aa0c9),(1033,0x640260120089),(3057,0x4600b0041014806402c008),(2721,0x58010005e02e016008201f),(3033,0xda0618270136097),(1605,0x6840f4076032814806a023),(1553,0x2ac07602c015c0a4007),(189,12953493654),(565,0x7c839c152091),(3221,0x3601700af0548270132088),(1209,0xc205a0288124034),(1129,3514715),(1569,0x5680f405e02e016c0aa01a),(1185,0x610288124091),(2265,15503966383),(3133,0x1f20d606a0320170098),(197,3416445),(817,0x5f010007d03a01ac0ca05c),(2593,0x7202d00f2075),(2965,0x1ca0e305a02b01500a5),(1341,0xdf06c033c192088),(2241,0x4001780b8055029010406a019),(1453,0x5500e805c02c015409a043),(2005,0x7303641aa0b404a8248122079),(549,0x5500e805c02c015c0aa014),(845,0xf906e035c1aa094),(2145,0xb505402440f2039),(1457,0x1ce0d70690324132096),(97,0x73838c124091),(1321,0x58010005e02e0140082019),(1225,0xfc061028812407c),(3017,0x1ae0d20648300152099),(1425,14966939845),(2165,0x7c8264122048),(1169,0x610288124089),(2349,0x7c83541920a9),(1785,0x4001f20c905c026012e092),(1845,0x6f834c130097),(2557,0xe205782981480a3),(1685,16040345754),(293,17181909173),(1021,0xd4066032018a0c2),(2337,0x76039415a0a3),(1301,0x77039c18c0c3),(2781,0x7283881880ad),(3049,0x1ca0e206202d01500a7),(1961,0x2a807d02a810406a019),(769,0xe506c0354192091),(841,0x1f00df06d82b8120078),(2065,0x7c8304132091),(2053,0x5581f20e507103681ac0d406202d013209404881d80b0057),(1889,0xdc06d8348194093),(1717,0x5f010007d03a01ac0b803c),(445,0xd00648318110045),(1161,0xc2051025c124084),(589,16980582616),(3277,0x7c037c1b40d806b033c1800b404401f40f407803b01780b6016),(129,0xe706b8354192096),(2333,0xd506981e40ce056),(2933,0x1f00da06a01f40f005d),(1133,3547417),(141,17181909185),(1557,0x3701b00b504c82440ac054),(3101,0xe6032813809804901700b003c01c),(525,0x4600b004101c006402c014),(2553,0x7e03e01a8075),(217,0x1fa0ed0728270120084),(617,0xd906b035018009103c81d00bc05c),(641,0x6082a412207c),(177,99517145071766),(1725,0xef07302a014e0a2),(241,0x5e010007903b016006a019),(1613,1417370),(2121,0x2f808003e81e40e805c02c010406a024),(1193,0xc20540288124028),(1893,0x6f03701a40ce06502b813c05a),(21,0xd806b834818c099),(1065,0xe606b033818e0c2),(1461,0x154072838814807402c01540a4014),(3241,0x1d80e506a832415a0a9),(3225,0xe406b02a00f2056),(2789,0x5a80f406e03601ac0ce02a),(453,0xaa01d00b805802b815406a019),(2685,0xe606b01e40cc059),(673,0x1be0dd06b835019809c),(2249,0x1bc0db069033818409a),(3209,0x1b00c90548280132094),(2273,14429765779),(2489,0x7383781ae093),(2377,0x1cc0bd05a82000ee06602f016c0b0020),(2425,0x1cc0c20548258124066),(1005,0xe4066032018a0c2),(2689,0xde06d834819c093),(1733,0x1f00c205102480b2055),(705,0x7c024410207d),(1745,0x2ac0d603b01600aa007),(3141,0x4601f20d606a8324082007),(1,0x7c03581a8059),(653,0x6c035c1a40c906002e0152099),(2089,0xab05501b20d005c028013209104401e40ec07402e01600aa048),(725,12953198712),(997,0xe405602a014a0a2),(729,0x40019c0b805b02c015c092020),(2565,0x7c02d00fa075),(965,3416427),(161,3498293),(2761,11678269594),(1313,14630756475),(1481,0x1ca0dc06c03541a40c9),(2057,0x3e41c40db05a026412207d),(2625,0x15607e03981ac0c803e01780b0052),(1325,0xee073831815e0a3),(2525,0x5e00f207603a0154082038),(1697,0x5f010007d03a016c0aa03c),(2277,14899708079),(2093,0xf807282e016a0b00488220082039),(2125,0xb0038819c0ae051027812208002f01600aa020),(469,0xf905a82a4122064),(501,0xbe02000fa07a03a01ac0ca03c),(401,0xc405202140cc064),(3021,0x4001f40ce05b02c015c092020),(1289,0x1ca0e206a831016a091),(853,0x8003e41ae0c9),(1493,0x2f008003c81d806a019),(2117,12147892288),(1589,0x71035c144091),(645,16980582581),(3285,0xe506f835c186097),(2577,0x7e0390168075),(2493,0x3b81ce0df06b82bc146097),(2325,0x73834c19e0a6),(1825,0x3641aa0c905a027012a092),(413,0xe705c02c0152088),(905,0xd202000fa07a03a01780b001d),(1929,0x1ca0e206d83501780b905a8270122078),(2861,0x7383941880ad),(2077,0x3e41a80b404881dc072035),(2569,0x7c03901a8075),(1597,15503909071),(201,12953395350),(2833,0x2d406e03601ac09402a),(513,0x7c8304170091),(1369,0xe406d03580c805f),(2141,0x1f20c905c02a0122039),(2817,15503868099),(2649,14698234015),(2401,0x2f208002f01600a0020),(993,0xb405602a014a0a2),(849,0x720350168075),(2797,0x7383881be0cf),(2405,0x73839418c0a9),(2385,15503843457),(1237,0xd60610288124056),(3085,0x7382d4050011),(1585,0xf907382a4148088),(553,0xfc07c82e4122081),(2601,0xfc06b01f00f2059),(477,0x1fa0df06e83581aa091),(417,0x1820b00548244110066),(949,0x6d03500fa05d),(1625,0x3981b00d60698324188088),(1581,0x33815c09e04b8248120084),(2081,0x3e016009104401dc072035),(2097,0x3941c40db05e02d4122015),(593,0x1b00d00620244110048),(1901,0xb805a82a4122064),(1529,0x7c8324170099),(3177,0x1820b403c8198072007),(2549,0x7c0358190059),(1757,0x15403e815c0aa044),(569,0x7c82a4122066),(2037,0x1ca0e205a024410007d03c81d00d805c02c0154070035),(3173,0x6082a40cc007),(105,3121515),(3245,0xe7072831016a0a3),(1965,0x1c40d706482440f2077),(2417,15973605575),(1721,3121473),(1285,14429913235),(681,0x1f20d8050026412c088),(753,0xda06b03501a60a3),(1761,0x7c82140b2055),(2169,2793753),(2777,0x1a809c04c01700b003c01c),(69,0x2000fd073038c1be0dd06c83581a80d206082c014009a0488218108074),(425,3187019),(1609,0xec072838816a0a9),(2085,0xbe035018209104001f40d8039),(2445,0xe603c81dc072035),(1593,15503966415),(2221,0x1f80ce057027812007c),(1841,0x58010005e02c015408201d),(221,16711590038),(1177,0xc70610288124084),(329,0x4600b004101c0064028008),(2605,0x6a02d00f2075),(1681,0x7e03601aa085),(885,0x80830417a0a6),(661,0x58010005e02e0160082019),(1897,0xe407183501980c5),(2977,0x3681a808003e81e80b605802a810406a019),(1013,0xe605702a014e0a2),(893,0x1fa0dd06a82b0120084),(633,0x7303901c6093),(2937,0x1ca0d506983241520a3),(2541,0x7e03900f2075),(2669,0x1b80db06a831016a093),(901,0x7782b01560a2),(1649,0x30a065031804800c004),(33,0x31004e0170078020006),(1409,0x6f035c1aa099),(465,0x30804c0160070020004),(937,0x2f808003e81d00d805b),(1829,0xc005481e40b2011),(1989,0xd5048819c0c8029),(153,0x7c836016a0a9),(757,0xe5071031016a0a9),(2805,0x77039c1920c3),(1997,0x730320122079),(405,12953395366),(1545,0x72032c1900c5),(717,0x2f00e506a832412208003c81d00ae041),(1229,0xc20600288124040),(3261,11678343333),(1081,0x11600f006002e012),(1853,16711688361),(969,3449141),(2701,0xfd072831015a0a3),(3169,0x8c02600f20580208058010007),(1701,0x2f808003e816c0aa03c),(2597,0x7e03e01c8075),(2745,0x23005502080d4032016),(2637,11745386646),(1669,0x5500f205c02c015c0aa014),(361,0x8003e416a099),(449,0x5500e805c02a814806a019),(2773,0x72019009c04c01700b003c01c),(2049,0x5501c407402e015406a019),(2949,0xd605c02000ec05b02c0140040011),(2197,0x2f008003c815c0aa038),(1261,0x50010004101e00c0052019),(981,0xe7071035c19e0a6),(2189,0x2a805c02c015406a013),(389,0x2f007902c015c082035),(797,15369650371),(1817,0xbe02000fa0740360170082035),(533,0xe607203481840a2),(193,0x7c835c1aa0b8),(2633,0x1f00c005a01f40f003d),(245,1261629),(1873,9731768384),(685,0x7c82440ac018),(737,0x5f40f406e03601ac0c402a),(2645,0xd505a8264080007),(2033,0x1c40d505a026012a091),(1653,0x68428808003e81e80ec05c02c01540a404c024011402a013),(1993,0x7c8354152099),(1205,0xc20510260124018),(493,0x312042011004800c004),(3201,0xf806c826010007802d814009604101e00d4048014),(861,17181909161),(897,0x8003d81e40e805801e00e006a024),(1957,0x3e41aa0d306702d015c0a904f02440fa07a03b01600ae046),(3197,0xfc07c83901b0075),(85,3088693),(1141,3416411),(1417,0x4600b004101c006402c008),(2801,10872938650),(2293,0xda05e8278136092),(2881,0xde06d834819c09f),(2485,0x1f00c005a02a0130096),(1281,0x7c0358130059),(1353,0xc005a02a00f2039),(889,0x1600ab02000ec05802b814809e020),(45,0x4d00f203c01c00d4064024),(2217,0xf906e83681a80a9),(2317,0x7202d00fa075),(1857,0xe606f83681ae0d206102bc152066),(1673,0xdc06d8354188094),(2201,0x2a807d02d81600aa014),(637,0x6902a80f907102440fa07403601700aa035),(2473,0x3981bc0d806a83481920c706102d015e0a90530260124066),(773,0xe50548294122034),(2173,0x19c0c00570278120040),(2341,0xd505e02d414809d),(1117,0x6740f407603a01880a4032),(677,0x8003e41ae0d5),(213,0x8003e41820a9),(1305,0xdf06b026012e092),(3229,10268876937),(2237,12349464745),(561,16711295040),(1577,0x6e03601aa085),(1113,0x32a04e0170078020006),(1689,0x4d00e804101a80c805a029),(473,15973703895),(689,3121505),(257,3088705),(2357,14832599197),(1201,0xe60610288124066),(625,0xe6072038c1ac0d404881d00bc05c),(2465,12953444521),(1413,0x58010005e02e012408e045),(233,0x5e010007903a01600ae038),(2865,0xe406b01e40ce056),(185,3547445),(2533,0x7e03901a8075),(357,1507351),(2765,0x1f80ed06002f416809c),(3113,0xbe05501f80f906d03581a808003e81e80e805c02d8160032011),(1793,14429765791),(2921,0xe706a834c1900a3),(1789,0x7202140f2049),(2449,15503868067),(2657,0x7c03701ac0d506903201880b5),(933,0x5f010007d03d01d00d805b),(2253,0x2c008002d815c0aa050),(709,9731809403),(957,0x7682b81560a2),(877,0x3501700b50520260124084),(1905,0x3941700b50580244110028),(265,0xe507103541920a4),(721,0x6402440f2067),(1077,0x288064026012008a042),(333,16980345025),(2393,0x6f035c18c093),(2589,0x6e036c194093),(873,12953313433),(1705,0xd081f40ec074035819c0a4032),(2889,0x15407e03681ac0d403a01600aa014),(149,0xe505e02e016a0a9),(2517,0x2ac07903b016c0ae046),(457,15503728809),(25,0xe707103181520a3),(2193,0x2ac07902f015c0aa016),(2929,0x58010007902f01700ae020),(1245,0xce057028c13c090),(1869,0x9904882000fa07903a01700aa04101c00d4050024),(341,0x6082e016a0a4),(2513,0xca00fc05c01e),(121,0x8003e41aa0c9),(253,0x2a805c02c0154088014),(1149,3252501),(3265,15973277855),(1969,0x7e83b01b80b5),(1337,0xdf06d0270136092),(1153,3252517),(1189,0xda061028812405a),(2809,14698168479),(1197,0xe40610288124064),(2497,12684976295),(2233,0x4600b005502080d4032016),(209,0x6082a414c096),(497,0x7e82d4148094),(3117,0x6b82a4146099),(2269,0xd60618278130097),(1041,0x6c03241800b8054828413c096),(1537,0x7c835c170099),(1421,0x73019809c04c01700b003c01c),(2705,0x10007e83941b60cd),(2693,0xd605a829813c092),(2025,0xd505a82a4148099),(2969,0xd286841f80f905482000b805b02c0154082011),(1029,88521290514584),(581,0xde06b8318186096),(909,15503483030),(1069,0x22803400e006002a012),(1477,0xfc07c02bc12c07c),(53,0x30a042011004800c004),(169,0x2e01540a403801a80c8048019),(289,0x5680f405e02e016c0a403d),(1293,0xd806a834818809d),(2213,0x5f010007d0360170082035),(3109,0x1f20a904c82000fa06702d815c040011),(317,0x39816a09e04c02040f2066),(109,0xef073831c13c090),(3025,0xe805802a814808803800c8058028008),(125,0x1ca0d806a8340192088),(1485,0xf906b82e0132085),(1925,0xe505e02d4146094),(1489,0xec07283541920a4),(2229,0xfc06002d0134095),(2849,0x3701b60d50648310168092),(809,3449173),(2617,0x1b00d706a83401920c3),(793,15168397527),(925,12953493656),(1045,0xd405a027012a092),(3281,0x6d02a8146097),(1801,0x4d00ca04101c00d405a014),(2369,0xe505c02d4146094),(1361,17181909145),(665,0x58010005e02e0154082019),(77,0x6f03701b6093),(301,3121493),(1521,15168397459),(2697,0x7282d4152094),(337,2892117),(3233,0x7e03681b00d50690300168098),(2641,11141324949),(1241,0xce0570278126090),(585,3088727),(2457,0x3601aa0d206202d0130092),(1665,0x7e83b01820bc),(1233,0xd40610288124054),(1437,0x4d00aa04101c00d406401d),(1693,0x5500fa07402d81600aa014),(2285,0xed071835419a094),(1985,0x7c8360152099),(3125,0x3e41ac0d406402600ca055024806402a007),(2885,0x7c0350130059),(2297,0x1b40d705c028c12e092),(2153,0x5e41c407402e01600aa044),(2877,14698381471),(2137,0x6c02d4122078),(3105,0xd706482e00f0011),(2129,0x2a80e507102e016a0a403a01600aa052),(805,3449113),(1317,0xe606f835818e0c2),(2749,16980582569),(2537,0xd506082f016a099),(281,0xf906e83601a8091),(2209,0x2a805c02a814806a019),(2017,0x5e02d41520a4),(225,0x2a807402c015c0aa005),(3157,0xe706001e4072007),(3193,0x1d80e506a832416a0a9),(1145,3186967),(649,0x7e82440ea055),(1397,0x1ca0e206202d01500a2),(2829,15503843523),(1773,16980582584),(2837,0xfc07202a00f8079),(1401,0xbc02000f207603a016006a029),(529,3547457),(1749,0x1840a805102480f2065),(629,0xd906b03501a40c804d024c12207603a019c0bc05c02c015c0aa052),(1097,0xfc06f036c1a80ce06002f416809a),(1621,0x6702b811c05c02200f0048020004),(2453,0x1b80d50690310132097),(1909,0x1700a004c8250126088),(1053,0xb404e026012a092),(3065,0x6e83601ae0cd0648310186088),(1497,0x3e019c0ae04f0248120078),(3097,0x7c8304050011),(2561,0x7e03e0168075),(429,0x5f00fa07a03c8170082035),(1137,3383643),(2897,0x1f80e506182e413c09d04d825c10007c03c8178070016),(1377,0xe506a832818c0c3),(381,0x1a1072838810007d03d01d00ae055),(2157,0xce05a02b813c07d02a8104048019),(137,0x26803c01c00d4048014),(1541,0xdc06b83541920c4),(1373,0x16004001780b0011),(273,0x5e40b0038010006402c008),(3077,0x3621ad06f02d015208002c015808203801a8080022008),(2753,0x7303901b6093),(921,0x6d03581a8053),(441,0x5580ce05e02c015c0a4049),(537,0x1bc0db0690338198093),(2397,0x1dc0e7071035c1860a6),(2825,0xfc07c03900f006d),(2181,0xd80678324188088),(1797,0x77828813a09b),(801,0x7c83601820b8),(3041,0xe403e81b40d604e02600b803c01c),(1105,0x31804c0160070020004),(3293,0x1f80e405301f00f2040),(409,0x7283881a20cd),(365,0x8003e41aa099),(1565,0x5580f207602f015c0aa016),(2069,0x15407283881b20a403a01700aa052),(2109,0xb005502800f9071035016a0a404882000e805c02a8104070029),(165,2793781),(3269,0xfc07283701860b904c825c10007c03c8178070016),(2989,0x2a807d02a814806a019),(349,3383639),(433,0x2000b80580280122040),(2013,0x7103641aa0c5),(1713,99517145055380),(1277,8926208084),(2733,0xde06b835419e0c9),(1777,0x1f20c205c028812407c),(1753,0x7202140f2039),(1729,0x5e010007903a015c0aa038),(2729,0x28008002080f0070011),(1269,0x6402600f2059),(1877,0x800304178091),(1109,0x33204c0160070020004),(2913,0xfd07c835c1aa0a9),(1333,0x1d80e5071035419a0a4),(2621,0xd606402600f2059),(1617,0x1fa0cc05e82d4120084),(2709,0x6a026c130095),(2261,0x1bc0d706a834819e0c9),(1157,3350793),(765,15168364757),(325,16711876789),(489,0x2f015407c03941a00b5048822010007d03a01700aa038),(2361,0x39c19e0b5057028813c092),(2845,0x3e01be0dc06d83541900c4),(1345,0xdf06b830c15c090),(761,0xe7072831016a0a9),(13,0x1b60d806a831016a099),(3213,0x1b00d50678334192088),(2717,0x7c832416a099),(985,0xfc066830017a0b4),(837,0x1bc0dc06d833819809a),(2769,0x3e41ca0e306a02d412a054),(961,14966603935),(977,3481963),(1741,0x7202e010a079),(1917,0xe6071835819c0c7),(577,0xdf06e83501a6091),(2609,0x6e82d414809d),(3161,0x7c0390052007),(2585,0x7e0350168075),(2893,0xfc06d03580ba056),(2257,98967322140834),(1093,0x1e40ec07402f0170082019),(613,15504023762),(1381,0x77039c1ca0c6),(1445,0x5580ec05e02c015c0aa016),(881,0x2a807402e015c0aa044),(3137,0x1f20d606a0320130039),(1913,0xe506a832418c091),(61,0x4e02600b805801e00e004000c004),(2225,0xf907302b8134096),(1973,0x5f01a809103e81e80d8035),(557,16711688337),(9,0x6b03200f2059),(573,0x5500e805c02c015c0aa044),(2997,0xfc06d03580f805f),(237,16980025498),(1465,0x4001fa0e506d82f0120084),(857,0x6c035c1aa085),(2477,11745452182),(1809,1949825),(3129,0x8c839c1ca05802b81540a404501c00d4032007),(3273,0xfc072837c1b40d7065030c12e05d),(2505,0xe406b01e40ac029),(749,0x7c83501800b805a028012208803e81d80e806c02e0154072035),(285,0x4001e40ec07402f0170082019),(1385,0x1ce0e206b03201840a6),(1549,0xd081e80ec074035819c0a4032),(1449,0x8003e4192099),(1329,0xef07282bc1520a3),(2185,0x6b82bc152093),(2101,0x3941c40db05e02e016a091),(2713,0x7c8324152099),(2345,16711876777),(1769,0x2ac07602d81600ae016),(1213,0xc80610288124048),(2045,1851475),(509,0x7c82f016a0a4),(1049,0xd404e026012a092),(17,0x73838818c0a9),(813,0xf90728354192091),(2793,16711999657),(3005,0xda051827813809b),(3069,0x80039c13e096),(369,0x8003f41d80e50710330120084),(1765,0xd806002e0132085),(29,0x5f40e803c01c00d4064014),(3045,0xfc06002d0130095),(2313,0x730390150079),(2629,0xf807202d00f0075),(2873,95668988584098),(461,0x6082f0122039),(2613,0x3901bc0db069032018a0c2),(2245,12617900195),(2925,0x7c82f016a094),(1921,0x5501ca0e203e81b40ae055),(49,12953493658),(2381,0x73036816a0af05382000f20770330178082019),(3165,0xd203c81d40cc007),(2677,14698381469),(2321,0x73838819e0a6),(3081,0xd706001e4072011),(1349,0xf806d01f40f005d),(2757,17181663391),(917,12953493649),(2429,11745435798),(1601,16711590054),(2741,14429888665),(777,0x5f010007d03d0170082035),(3217,0xb805682a414c088),(321,14698234003),(1165,0xcf0610288124084),(521,0x7c82e4122028),(1821,0x73037c1ae08003e81e80f20740330104078019),(2149,0x5501c407402e01600aa044),(1061,0xd6067032018e0c2),(3029,0xb405602a014e0a5),(1249,0xce06182b813c090),(1805,16711491713),(1469,0x2f007d03c81d80aa038),(2433,0x6b82a414609f),(605,0x6c0324188091),(385,0xd705c02a4146099),(113,0x2300d706a832418c05801c0080032008),(1833,0xab03541a609103b01600ae046),(2409,0xe706b82bc14c0a3),(1025,0xd604f026012e092),(2029,0x7283541840b80548294132091),(313,0x5840700300148098048008),(929,12617883813),(2785,0x7383941c40d606402d01500a6),(2073,0x1f20d806a02d0132091),(1645,0x3601800b804e0264128088),(1837,0x2000ef06d82bc14c098),(2501,0x3e01800b905a02a012e093),(1513,98966449619093),(1637,0xdc06d835419e09a),(2133,0xe5071031016a0a3),(1441,0x34a0f806b01e80f007603a01880aa032),(541,15503769763),(3181,0x1ce0b504c01e4072007),(2373,0xe606b832018e0c2),(1517,0x2c008002f016009a020),(2461,0x1fa0da06a83481860b404f026012403d),(3037,0xda0518270136097),(1181,0xc20578288124084),(2437,0x1f00e606b83501900a904f8258124066),(2981,0x77039c1ae0c3),(2993,0xfc06002600f8021),(117,0xe7071035c1920a6),(2529,11409809559),(1057,0xe6067032018e0c2),(3009,0xda061827813809b),(205,15503532182),(3189,0xe506e035c1aa0c9),(3289,0xbd05c82a014a0a2),(2105,0x2f80e507103381700b5057027812208003e81d00d805c),(701,0x4001700b0050024410207d),(781,0x1cc0e506c0354122079),(2301,0xd706a831016a099),(2545,0xf807301e00ee057),(1017,0x60028413c09c),(93,11745386650),(545,0x77039c18c0a3),(789,12617703571),(157,3416405),(1121,0x6940f407603a01880a4032),(3001,0xd60518278130097),(297,0x77039c1c40a9),(1677,0xfd06d8354188094),(173,3514709),(2961,0x5e02d413a099),(913,15503655081),(485,0x50010004101c00b404a020),(2009,0x1ca0e206e035c1aa0d206202a4138092),(2177,0x1cc0ce0570278120066),(3121,0x10007c835c0ce007),(261,3449209),(2509,0x77039c1ca0a6),(2041,79722646781976),(1265,0x3b81ce0e20610288124084),(713,2892119),(1937,16711876761),(2021,0xb50548290132094),(1849,0x6a82f016a099),(1941,0x1b00d405c02d0132091),(3053,0xe7072831014e0a3),(3149,0x2300f907383240b004101a0058010007),(2953,0x1ca0dc06a834814a094),(229,0x10007e83b01ca0e206e031016a095),(517,0x5c02a4148091),(733,0x5e02b81580a2),(2281,0x2f808003e81ac0ca055),(657,0x4d00aa03801a80c8048019),(3089,0xe603c819409c04c01700b003c01c),(1661,0xef054029c13c085),(2389,15503630505),(2673,0x16004001700b0011),(181,0x1fa0cc06082f4120084),(3145,0x4601f2055024010406a007),(1009,0x3901b00d40648318184088),(81,3481959),(57,0x31204c0160070020004),(2901,0xd081e80ec0740358148064023),(1217,0xbe030814409204001f40ca03c),(1781,0xaa01f40e805502080e006a019),(2309,0xee073833c1920a6),(2289,14429790361),(1861,0x6082f016a094),(345,0x5e00f207603a0160082038),(1737,0x1dc0e7071035c14c097),(2737,0x15402d815406a019)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem commonOk : (fits4 (runProg 6 (evenMask 217) (sShared,get4 sShared 0) pShared).1 commonOut) = true := by rfl
set_option maxRecDepth 524288 in
private def sNeg : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (n4 (l 92919873921177) (l 0xce05a02b813c034) (l 57349) (l 57349)) (n4 (l 15369691331) (l 0x8003e41b00c1) (l 57349) (l 57349)) (n4 (l 98967523492005) (l 3383659) (l 57349) (l 57349)) (n4 (l 0xc20538288124084) (l 0x1ca0e206a83241520a3) (l 57349) (l 57349))) (n4 (n4 (l 12349513861) (l 0x37c1ba0d806b035012e091) (l 57349) (l 57349)) (n4 (l 0x1ce0a403e81b40d6011) (l 0x77039c1ca0a9) (l 57349) (l 57349)) (n4 (l 0xde06e036c1aa09a) (l 0x1b60d5064831016a099) (l 57349) (l 57349)) (n4 (l 0x5e00f207402c015c082038) (l 0x5c02bc152096) (l 57349) (l 57349))) (n4 (n4 (l 0x1cc0d806b0354192091) (l 0x1ca0e206b82d414a091) (l 57349) (l 57349)) (n4 (l 0x32a04c0160070020004) (l 0xee073839415e0a9) (l 57349) (l 57349)) (n4 (l 0x6d02a814609e) (l 0x2f808003e81ac0ca03c) (l 57349) (l 57349)) (n4 (l 14429913241) (l 0x7382e0146096) (l 57349) (l 57349))) (n4 (n4 (l 0x5501f20da0648304168007) (l 11208507546) (l 57349) (l 57349)) (n4 (l 0x1b80d806a834816a099) (l 3449175) (l 57349) (l 57349)) (l 0x1f80da06c034818805d) (l 57349))) (n4 (n4 (n4 (l 0xf80610288124078) (l 0x76039c1ca0a4) (l 57349) (l 57349)) (n4 (l 0xd6067032018e0c5) (l 0x32418e0c505802a414c0a4) (l 57349) (l 57349)) (n4 (l 0x7e03681a805d) (l 0x5580ec05e02c015c0aa046) (l 57349) (l 57349)) (n4 (l 0x7c83901a8075) (l 0x840120050009) (l 57349) (l 57349))) (n4 (n4 (l 0xe706f835c18e0a3) (l 3514711) (l 57349) (l 57349)) (n4 (l 95668384538779) (l 0x1f20e506e03541a40c9) (l 57349) (l 57349)) (n4 (l 0x7c835c1920b8) (l 0x1cc0df06c835c1920c605782a412c07903301540a4035) (l 57349) (l 57349)) (n4 (l 0xda06702b813c05a) (l 0xe404c01e40c8059) (l 57349) (l 57349))) (n4 (n4 (l 0x8003e81e80e805e02e0160078020) (l 12349415587) (l 57349) (l 57349)) (n4 (l 0x7e03500f2075) (l 8926503005) (l 57349) (l 57349)) (n4 (l 3416373) (l 0x2b407d02d815409401a) (l 57349) (l 57349)) (n4 (l 0x2aa08002f01700b0020) (l 0xe405a02b014a0a2) (l 57349) (l 57349))) (n4 (n4 (l 0xe407183301900c5) (l 0xde06d834819409f) (l 57349) (l 57349)) (n4 (l 13826089157) (l 0x4e02100b804401e009004000c004) (l 57349) (l 57349)) (l 11141374099) (l 57349))) (n4 (n4 (n4 (l 0x7c82f016a015) (l 0x32204c0160070020004) (l 57349) (l 57349)) (n4 (l 0x73838819e0c3) (l 0xfa05502080d4064019) (l 57349) (l 57349)) (n4 (l 0x1fa0dd06d82b0120084) (l 0x17803c815c082035) (l 57349) (l 57349)) (n4 (l 0xe406b01e40c8059) (l 0xd804b02440f205e02e015c0aa041) (l 57349) (l 57349))) (n4 (n4 (l 0x156033816c0ae049) (l 0x7c039c1ca0e206a82440fa029) (l 57349) (l 57349)) (n4 (l 0x8083e412207c) (l 0x1b80d5069032416a099) (l 57349) (l 57349)) (n4 (l 0x6e036c1aa0c906202d0138092) (l 0xdc06d835418a09a) (l 57349) (l 57349)) (n4 (l 0xab03e41b40d502b811802c007) (l 16711753881) (l 57349) (l 57349))) (n4 (n4 (l 3514649) (l 0x2f808003e81ac0ca05c) (l 57349) (l 57349)) (n4 (l 12617834659) (l 0x5580ec05e02d81600ae016) (l 57349) (l 57349)) (n4 (l 0x71036c144091) (l 0x6d834c144091) (l 57349) (l 57349)) (n4 (l 0xee073838819e0c9) (l 0x610288124084) (l 57349) (l 57349))) (n4 (n4 (l 0x4041be0dd06c03581a8091) (l 0x2c008002f016009a045) (l 57349) (l 57349)) (n4 (l 92369178460297) (l 15369650339) (l 57349) (l 57349)) (l 0x58010005c02c015c08201f) (l 57349))) (n4 (n4 (n4 (l 0x33815c0a70510278120084) (l 0xec07283881aa0c9) (l 57349) (l 57349)) (n4 (l 16913219707) (l 0x30a04e0170078020006) (l 57349) (l 57349)) (n4 (l 0x3f41ca0dc06a834019a0ca) (l 0x7202ac1500a5) (l 57349) (l 57349)) (l 15503655087)) (n4 (n4 (l 3514721) (l 0x2fa08003c81d806a019) (l 57349) (l 57349)) (n4 (l 0x5f010007d03d01b0082035) (l 12349464747) (l 57349) (l 57349)) (n4 (l 0x34a0b803b016c0b0057) (l 0x7c839c050011) (l 57349) (l 57349)) (l 0x6a82d4148099)) (n4 (n4 (l 0x8003f41d80c1) (l 0xda06182f413c09b) (l 57349) (l 57349)) (n4 (l 0x3981b40af05481d00cc05802a8148070035019006402c014) (l 0xab05501a00c905c028013208803c81d80e805e02c015c0aa052) (l 57349) (l 57349)) (n4 (l 16711852185) (l 0x2a805b02a814806a019) (l 57349) (l 57349)) (l 0x5541f20d404881f40d8035)) (n4 (n4 (l 0x5e010007d03c81d80b0038) (l 0x6702b813c085) (l 57349) (l 57349)) (n4 (l 0xc105c027c132085) (l 0x6b40e805c02c01540a4014) (l 57349) (l 57349)) (n4 (l 0x5f00fa0740360170082035) (l 0xd0856822807d03d01d80e806d035816c0aa05201a0070030015) (l 57349) (l 57349)) (l 0x1600ad05501c40d606702b814409e04882000fa07402e0154082034)))) (n4 (n4 (n4 (n4 (l 0xfc06d835019c0c206002f4168093) (l 0x2f807d03d0170082035) (l 57349) (l 57349)) (n4 (l 16980361409) (l 0x13407c83941b80d506480f0070035) (l 57349) (l 57349)) (n4 (l 0x6840f407603a01880a4032) (l 0xaa03f01b40d603a01600aa014) (l 57349) (l 57349)) (n4 (l 0xde06c035c1a4099) (l 0x7383941880a4) (l 57349) (l 57349))) (n4 (n4 (l 0x55818e09703b01600ae052) (l 15504023685) (l 57349) (l 57349)) (n4 (l 0xec07383941aa0c9) (l 0x640260120089) (l 57349) (l 57349)) (n4 (l 0x58010005e02e016008201f) (l 0xda0618270136097) (l 57349) (l 57349)) (n4 (l 0x6840f4076032814806a023) (l 0x2ac07602c015c0a4007) (l 57349) (l 57349))) (n4 (n4 (l 12953493654) (l 0x7c839c152091) (l 57349) (l 57349)) (n4 (l 0x3601700af0548270132088) (l 0xc205a0288124034) (l 57349) (l 57349)) (n4 (l 3514715) (l 0x5680f405e02e016c0aa01a) (l 57349) (l 57349)) (n4 (l 0x610288124091) (l 15503966383) (l 57349) (l 57349))) (n4 (n4 (l 0x1f20d606a0320170098) (l 3416445) (l 57349) (l 57349)) (n4 (l 0x7202d00f2075) (l 0x1ca0e305a02b01500a5) (l 57349) (l 57349)) (l 0xdf06c033c192088) (l 57349))) (n4 (n4 (n4 (l 0x4001780b8055029010406a019) (l 0x5500e805c02c015409a043) (l 57349) (l 57349)) (n4 (l 0x7303641aa0b404a8248122079) (l 0x5500e805c02c015c0aa014) (l 57349) (l 57349)) (n4 (l 0xf906e035c1aa094) (l 0xb505402440f2039) (l 57349) (l 57349)) (n4 (l 0x1ce0d70690324132096) (l 0x73838c124091) (l 57349) (l 57349))) (n4 (n4 (l 0x58010005e02e0140082019) (l 0xfc061028812407c) (l 57349) (l 57349)) (n4 (l 0x1ae0d20648300152099) (l 14966939845) (l 57349) (l 57349)) (n4 (l 0x7c8264122048) (l 0x610288124089) (l 57349) (l 57349)) (n4 (l 0x7c83541920a9) (l 0x4001f20c905c026012e092) (l 57349) (l 57349))) (n4 (n4 (l 0x6f834c130097) (l 0xe205782981480a3) (l 57349) (l 57349)) (n4 (l 16040345754) (l 17181909173) (l 57349) (l 57349)) (n4 (l 0xd4066032018a0c2) (l 0x76039415a0a3) (l 57349) (l 57349)) (n4 (l 0x77039c18c0c3) (l 0x7283881880ad) (l 57349) (l 57349))) (n4 (n4 (l 0x1ca0e206202d01500a7) (l 0x2a807d02a810406a019) (l 57349) (l 57349)) (n4 (l 0xe506c0354192091) (l 0x1f00df06d82b8120078) (l 57349) (l 57349)) (l 0x7c8304132091) (l 57349))) (n4 (n4 (n4 (l 0x5581f20e507103681ac0d406202d013209404881d80b0057) (l 0xdc06d8348194093) (l 57349) (l 57349)) (n4 (l 0x5f010007d03a01ac0b803c) (l 0xd00648318110045) (l 57349) (l 57349)) (n4 (l 0xc2051025c124084) (l 16980582616) (l 57349) (l 57349)) (n4 (l 0x7c037c1b40d806b033c1800b404401f40f407803b01780b6016) (l 0xe706b8354192096) (l 57349) (l 57349))) (n4 (n4 (l 0xd506981e40ce056) (l 0x1f00da06a01f40f005d) (l 57349) (l 57349)) (n4 (l 3547417) (l 17181909185) (l 57349) (l 57349)) (n4 (l 0x3701b00b504c82440ac054) (l 0xe6032813809804901700b003c01c) (l 57349) (l 57349)) (n4 (l 0x7e03e01a8075) (l 0x1fa0ed0728270120084) (l 57349) (l 57349))) (n4 (n4 (l 0xd906b035018009103c81d00bc05c) (l 0x6082a412207c) (l 57349) (l 57349)) (n4 (l 99517145071766) (l 0xef07302a014e0a2) (l 57349) (l 57349)) (n4 (l 0x5e010007903b016006a019) (l 1417370) (l 57349) (l 57349)) (n4 (l 0xc20540288124028) (l 0x6f03701a40ce06502b813c05a) (l 57349) (l 57349))) (n4 (n4 (l 0xd806b834818c099) (l 0xe606b033818e0c2) (l 57349) (l 57349)) (n4 (l 0x154072838814807402c01540a4014) (l 0x1d80e506a832415a0a9) (l 57349) (l 57349)) (l 0xe406b02a00f2056) (l 57349))) (n4 (n4 (n4 (l 0x5a80f406e03601ac0ce02a) (l 0xaa01d00b805802b815406a019) (l 57349) (l 57349)) (n4 (l 0xe606b01e40cc059) (l 0x1be0dd06b835019809c) (l 57349) (l 57349)) (n4 (l 0x1bc0db069033818409a) (l 0x1b00c90548280132094) (l 57349) (l 57349)) (l 14429765779)) (n4 (n4 (l 0x7383781ae093) (l 0x1cc0c20548258124066) (l 57349) (l 57349)) (n4 (l 0xe4066032018a0c2) (l 0xde06d834819c093) (l 57349) (l 57349)) (n4 (l 0x1f00c205102480b2055) (l 0x7c024410207d) (l 57349) (l 57349)) (l 0x2ac0d603b01600aa007)) (n4 (n4 (l 0x4601f20d606a8324082007) (l 0x7c03581a8059) (l 57349) (l 57349)) (n4 (l 0x6c035c1a40c906002e0152099) (l 0xab05501b20d005c028013209104401e40ec07402e01600aa048) (l 57349) (l 57349)) (n4 (l 12953198712) (l 0xe405602a014a0a2) (l 57349) (l 57349)) (l 0x40019c0b805b02c015c092020)) (n4 (n4 (l 0x7c02d00fa075) (l 3416427) (l 57349) (l 57349)) (n4 (l 3498293) (l 11678269594) (l 57349) (l 57349)) (n4 (l 0x1ca0dc06c03541a40c9) (l 0x3e41c40db05a026412207d) (l 57349) (l 57349)) (l 0x15607e03981ac0c803e01780b0052)))) (n4 (n4 (n4 (n4 (l 0xee073831815e0a3) (l 0x5e00f207603a0154082038) (l 57349) (l 57349)) (n4 (l 14899708079) (l 0xf807282e016a0b00488220082039) (l 57349) (l 57349)) (n4 (l 0xb0038819c0ae051027812208002f01600aa020) (l 0xf905a82a4122064) (l 57349) (l 57349)) (n4 (l 0xc405202140cc064) (l 0x1ca0e206a831016a091) (l 57349) (l 57349))) (n4 (n4 (l 0x8003e41ae0c9) (l 12147892288) (l 57349) (l 57349)) (n4 (l 0x71035c144091) (l 16980582581) (l 57349) (l 57349)) (n4 (l 0xe506f835c186097) (l 0x7e0390168075) (l 57349) (l 57349)) (n4 (l 0x3b81ce0df06b82bc146097) (l 0x73834c19e0a6) (l 57349) (l 57349))) (n4 (n4 (l 0x3641aa0c905a027012a092) (l 0xe705c02c0152088) (l 57349) (l 57349)) (n4 (l 0xd202000fa07a03a01780b001d) (l 0x1ca0e206d83501780b905a8270122078) (l 57349) (l 57349)) (n4 (l 0x7383941880ad) (l 0x3e41a80b404881dc072035) (l 57349) (l 57349)) (n4 (l 0x7c03901a8075) (l 15503909071) (l 57349) (l 57349))) (n4 (n4 (l 12953395350) (l 0x2d406e03601ac09402a) (l 57349) (l 57349)) (n4 (l 0x7c8304170091) (l 0xe406d03580c805f) (l 57349) (l 57349)) (l 0x1f20c905c02a0122039) (l 57349))) (n4 (n4 (n4 (l 15503868099) (l 14698234015) (l 57349) (l 57349)) (n4 (l 0x2f208002f01600a0020) (l 0xb405602a014a0a2) (l 57349) (l 57349)) (n4 (l 0x720350168075) (l 0x7383881be0cf) (l 57349) (l 57349)) (n4 (l 0x73839418c0a9) (l 15503843457) (l 57349) (l 57349))) (n4 (n4 (l 0xd60610288124056) (l 0x7382d4050011) (l 57349) (l 57349)) (n4 (l 0xf907382a4148088) (l 0xfc07c82e4122081) (l 57349) (l 57349)) (n4 (l 0xfc06b01f00f2059) (l 0x1fa0df06e83581aa091) (l 57349) (l 57349)) (n4 (l 0x1820b00548244110066) (l 0x6d03500fa05d) (l 57349) (l 57349))) (n4 (n4 (l 0x3981b00d60698324188088) (l 0x33815c09e04b8248120084) (l 57349) (l 57349)) (n4 (l 0x3e016009104401dc072035) (l 0x3941c40db05e02d4122015) (l 57349) (l 57349)) (n4 (l 0xb805a82a4122064) (l 0x7c8324170099) (l 57349) (l 57349)) (n4 (l 0x1820b403c8198072007) (l 0x7c0358190059) (l 57349) (l 57349))) (n4 (n4 (l 0x15403e815c0aa044) (l 0x7c82a4122066) (l 57349) (l 57349)) (n4 (l 0x1ca0e205a024410007d03c81d00d805c02c0154070035) (l 0x6082a40cc007) (l 57349) (l 57349)) (l 3121515) (l 57349))) (n4 (n4 (n4 (l 0xe7072831016a0a3) (l 0x1c40d706482440f2077) (l 57349) (l 57349)) (n4 (l 15973605575) (l 3121473) (l 57349) (l 57349)) (n4 (l 14429913235) (l 0x1f20d8050026412c088) (l 57349) (l 57349)) (n4 (l 0xda06b03501a60a3) (l 0x7c82140b2055) (l 57349) (l 57349))) (n4 (n4 (l 0x1a809c04c01700b003c01c) (l 0x2000fd073038c1be0dd06c83581a80d206082c014009a0488218108074) (l 57349) (l 57349)) (n4 (l 3187019) (l 0xec072838816a0a9) (l 57349) (l 57349)) (n4 (l 0xbe035018209104001f40d8039) (l 0xe603c81dc072035) (l 57349) (l 57349)) (n4 (l 15503966415) (l 0x1f80ce057027812007c) (l 57349) (l 57349))) (n4 (n4 (l 0x58010005e02c015408201d) (l 16711590038) (l 57349) (l 57349)) (n4 (l 0xc70610288124084) (l 0x4600b004101c0064028008) (l 57349) (l 57349)) (n4 (l 0x6a02d00f2075) (l 0x7e03601aa085) (l 57349) (l 57349)) (n4 (l 0x80830417a0a6) (l 0x58010005e02e0160082019) (l 57349) (l 57349))) (n4 (n4 (l 0xe407183501980c5) (l 0x3681a808003e81e80b605802a810406a019) (l 57349) (l 57349)) (n4 (l 0xe605702a014e0a2) (l 0x1fa0dd06a82b0120084) (l 57349) (l 57349)) (l 0x7303901c6093) (l 57349))) (n4 (n4 (n4 (l 0x1ca0d506983241520a3) (l 0x1b80db06a831016a093) (l 57349) (l 57349)) (n4 (l 0x7782b01560a2) (l 0x30a065031804800c004) (l 57349) (l 57349)) (n4 (l 0x31004e0170078020006) (l 0x6f035c1aa099) (l 57349) (l 57349)) (l 0x30804c0160070020004)) (n4 (n4 (l 0x2f808003e81d00d805b) (l 0xc005481e40b2011) (l 57349) (l 57349)) (n4 (l 0xd5048819c0c8029) (l 0x7c836016a0a9) (l 57349) (l 57349)) (n4 (l 0xe5071031016a0a9) (l 0x77039c1920c3) (l 57349) (l 57349)) (l 0x730320122079)) (n4 (n4 (l 12953395366) (l 0x72032c1900c5) (l 57349) (l 57349)) (n4 (l 0x2f00e506a832412208003c81d00ae041) (l 0xc20600288124040) (l 57349) (l 57349)) (n4 (l 11678343333) (l 0x11600f006002e012) (l 57349) (l 57349)) (l 16711688361)) (n4 (n4 (l 3449141) (l 0xfd072831015a0a3) (l 57349) (l 57349)) (n4 (l 0x8c02600f20580208058010007) (l 0x2f808003e816c0aa03c) (l 57349) (l 57349)) (n4 (l 0x7e03e01c8075) (l 0x23005502080d4032016) (l 57349) (l 57349)) (l 11745386646)))) (n4 (n4 (n4 (n4 (l 0x8003e416a099) (l 0x5500e805c02a814806a019) (l 57349) (l 57349)) (n4 (l 0x72019009c04c01700b003c01c) (l 0x5501c407402e015406a019) (l 57349) (l 57349)) (n4 (l 0xd605c02000ec05b02c0140040011) (l 0x2f008003c815c0aa038) (l 57349) (l 57349)) (l 0x50010004101e00c0052019)) (n4 (n4 (l 0xe7071035c19e0a6) (l 0x2a805c02c015406a013) (l 57349) (l 57349)) (n4 (l 15369650371) (l 0xbe02000fa0740360170082035) (l 57349) (l 57349)) (n4 (l 0xe607203481840a2) (l 0x7c835c1aa0b8) (l 57349) (l 57349)) (l 0x1f00c005a01f40f003d)) (n4 (n4 (l 1261629) (l 9731768384) (l 57349) (l 57349)) (n4 (l 0x7c82440ac018) (l 0x5f40f406e03601ac0c402a) (l 57349) (l 57349)) (n4 (l 0xd505a8264080007) (l 0x1c40d505a026012a091) (l 57349) (l 57349)) (l 0x68428808003e81e80ec05c02c01540a404c024011402a013)) (n4 (n4 (l 0x7c8354152099) (l 0xc20510260124018) (l 57349) (l 57349)) (n4 (l 0x312042011004800c004) (l 0xf806c826010007802d814009604101e00d4048014) (l 57349) (l 57349)) (n4 (l 17181909161) (l 0x8003d81e40e805801e00e006a024) (l 57349) (l 57349)) (l 0x3e41aa0d306702d015c0a904f02440fa07a03b01600ae046))) (n4 (n4 (n4 (l 0xfc07c83901b0075) (l 3088693) (l 57349) (l 57349)) (n4 (l 3416411) (l 0x4600b004101c006402c008) (l 57349) (l 57349)) (n4 (l 10872938650) (l 0xda05e8278136092) (l 57349) (l 57349)) (l 0xde06d834819c09f)) (n4 (n4 (l 0x1f00c005a02a0130096) (l 0x7c0358130059) (l 57349) (l 57349)) (n4 (l 0xc005a02a00f2039) (l 0x1600ab02000ec05802b814809e020) (l 57349) (l 57349)) (n4 (l 0x4d00f203c01c00d4064024) (l 0xf906e83681a80a9) (l 57349) (l 57349)) (l 0x7202d00fa075)) (n4 (n4 (l 0xe606f83681ae0d206102bc152066) (l 0xdc06d8354188094) (l 57349) (l 57349)) (n4 (l 0x2a807d02d81600aa014) (l 0x6902a80f907102440fa07403601700aa035) (l 57349) (l 57349)) (n4 (l 0x3981bc0d806a83481920c706102d015e0a90530260124066) (l 0xe50548294122034) (l 57349) (l 57349)) (l 0x19c0c00570278120040)) (n4 (n4 (l 0xd505e02d414809d) (l 0x6740f407603a01880a4032) (l 57349) (l 57349)) (n4 (l 0x8003e41ae0d5) (l 0x8003e41820a9) (l 57349) (l 57349)) (n4 (l 0xdf06b026012e092) (l 10268876937) (l 57349) (l 57349)) (l 12349464745))) (n4 (n4 (n4 (l 0x32a04e0170078020006) (l 0x4d00e804101a80c805a029) (l 57349) (l 57349)) (n4 (l 15973703895) (l 3121505) (l 57349) (l 57349)) (n4 (l 3088705) (l 14832599197) (l 57349) (l 57349)) (l 0xe60610288124066)) (n4 (n4 (l 0xe6072038c1ac0d404881d00bc05c) (l 12953444521) (l 57349) (l 57349)) (n4 (l 0x58010005e02e012408e045) (l 0x5e010007903a01600ae038) (l 57349) (l 57349)) (n4 (l 0xe406b01e40ce056) (l 3547445) (l 57349) (l 57349)) (l 0x7e03901a8075)) (n4 (n4 (l 1507351) (l 0x1f80ed06002f416809c) (l 57349) (l 57349)) (n4 (l 0xbe05501f80f906d03581a808003e81e80e805c02d8160032011) (l 14429765791) (l 57349) (l 57349)) (n4 (l 0xe706a834c1900a3) (l 0x7202140f2049) (l 57349) (l 57349)) (l 15503868067)) (n4 (n4 (l 0x7c03701ac0d506903201880b5) (l 0x5f010007d03d01d00d805b) (l 57349) (l 57349)) (n4 (l 0x2c008002d815c0aa050) (l 9731809403) (l 57349) (l 57349)) (n4 (l 0x7682b81560a2) (l 0x3501700b50520260124084) (l 57349) (l 57349)) (l 0xe507103541920a4))) (n4 (n4 (n4 (l 0x288064026012008a042) (l 16980345025) (l 57349) (l 57349)) (n4 (l 0x6f035c18c093) (l 0x6e036c194093) (l 57349) (l 57349)) (n4 (l 12953313433) (l 0xd081f40ec074035819c0a4032) (l 57349) (l 57349)) (l 0x15407e03681ac0d403a01600aa014)) (n4 (n4 (l 0xe505e02e016a0a9) (l 0x2ac07903b016c0ae046) (l 57349) (l 57349)) (n4 (l 15503728809) (l 0xe707103181520a3) (l 57349) (l 57349)) (n4 (l 0x2ac07902f015c0aa016) (l 0x58010007902f01700ae020) (l 57349) (l 57349)) (l 0xce057028c13c090)) (n4 (n4 (l 0x9904882000fa07903a01700aa04101c00d4050024) (l 0x6082e016a0a4) (l 57349) (l 57349)) (n4 (l 0xca00fc05c01e) (l 0x8003e41aa0c9) (l 57349) (l 57349)) (n4 (l 0x2a805c02c0154088014) (l 15973277855) (l 57349) (l 57349)) (l 0x7e83b01b80b5)) (n4 (n4 (l 0xdf06d0270136092) (l 3252517) (l 57349) (l 57349)) (n4 (l 14698168479) (l 0xe40610288124064) (l 57349) (l 57349)) (n4 (l 12684976295) (l 0x4600b005502080d4032016) (l 57349) (l 57349)) (l 0x6082a414c096))))) (n4 (n4 (n4 (n4 (n4 (l 0x7e82d4148094) (l 0x6b82a4146099) (l 57349) (l 57349)) (n4 (l 0xd60618278130097) (l 0x6c03241800b8054828413c096) (l 57349) (l 57349)) (n4 (l 0x7c835c170099) (l 0x73019809c04c01700b003c01c) (l 57349) (l 57349)) (n4 (l 0x10007e83941b60cd) (l 0xd605a829813c092) (l 57349) (l 57349))) (n4 (n4 (l 0xd505a82a4148099) (l 0xd286841f80f905482000b805b02c0154082011) (l 57349) (l 57349)) (n4 (l 0xde06b8318186096) (l 15503483030) (l 57349) (l 57349)) (n4 (l 0x22803400e006002a012) (l 0xfc07c02bc12c07c) (l 57349) (l 57349)) (n4 (l 0x30a042011004800c004) (l 0x2e01540a403801a80c8048019) (l 57349) (l 57349))) (n4 (n4 (l 0x5680f405e02e016c0a403d) (l 0xd806a834818809d) (l 57349) (l 57349)) (n4 (l 0x5f010007d0360170082035) (l 0x1f20a904c82000fa06702d815c040011) (l 57349) (l 57349)) (n4 (l 0x39816a09e04c02040f2066) (l 0xef073831c13c090) (l 57349) (l 57349)) (n4 (l 0xe805802a814808803800c8058028008) (l 0x1ca0d806a8340192088) (l 57349) (l 57349))) (n4 (n4 (l 0xf906b82e0132085) (l 0xe505e02d4146094) (l 57349) (l 57349)) (n4 (l 0xec07283541920a4) (l 0xfc06002d0134095) (l 57349) (l 57349)) (l 0x3701b60d50648310168092) (l 57349))) (n4 (n4 (n4 (l 3449173) (l 0x1b00d706a83401920c3) (l 57349) (l 57349)) (n4 (l 15168397527) (l 12953493656) (l 57349) (l 57349)) (n4 (l 0xd405a027012a092) (l 0x6d02a8146097) (l 57349) (l 57349)) (n4 (l 0x4d00ca04101c00d405a014) (l 0xe505c02d4146094) (l 57349) (l 57349))) (n4 (n4 (l 17181909145) (l 0x58010005e02e0154082019) (l 57349) (l 57349)) (n4 (l 0x6f03701b6093) (l 3121493) (l 57349) (l 57349)) (n4 (l 15168397459) (l 0x7282d4152094) (l 57349) (l 57349)) (n4 (l 2892117) (l 0x7e03681b00d50690300168098) (l 57349) (l 57349))) (n4 (n4 (l 11141324949) (l 0xce0570278126090) (l 57349) (l 57349)) (n4 (l 3088727) (l 0x3601aa0d206202d0130092) (l 57349) (l 57349)) (n4 (l 0x7e83b01820bc) (l 0x4d00aa04101c00d406401d) (l 57349) (l 57349)) (n4 (l 0xed071835419a094) (l 0x7c8360152099) (l 57349) (l 57349))) (n4 (n4 (l 0x3e41ac0d406402600ca055024806402a007) (l 0x7c0350130059) (l 57349) (l 57349)) (n4 (l 0x1b40d705c028c12e092) (l 0x5e41c407402e01600aa044) (l 57349) (l 57349)) (l 14698381471) (l 57349))) (n4 (n4 (n4 (l 0x6c02d4122078) (l 0xd706482e00f0011) (l 57349) (l 57349)) (n4 (l 0x2a80e507102e016a0a403a01600aa052) (l 3449113) (l 57349) (l 57349)) (n4 (l 0xe606f835818e0c2) (l 16980582569) (l 57349) (l 57349)) (n4 (l 0xf906e83601a8091) (l 0x2a805c02a814806a019) (l 57349) (l 57349))) (n4 (n4 (l 0x5e02d41520a4) (l 0x2a807402c015c0aa005) (l 57349) (l 57349)) (n4 (l 0xe706001e4072007) (l 0x1d80e506a832416a0a9) (l 57349) (l 57349)) (n4 (l 3186967) (l 0x7e82440ea055) (l 57349) (l 57349)) (n4 (l 0x1ca0e206202d01500a2) (l 15503843523) (l 57349) (l 57349))) (n4 (n4 (l 16980582584) (l 0xbc02000f207603a016006a029) (l 57349) (l 57349)) (n4 (l 3547457) (l 0xd906b03501a40c804d024c12207603a019c0bc05c02c015c0aa052) (l 57349) (l 57349)) (n4 (l 0xfc06f036c1a80ce06002f416809a) (l 0x6702b811c05c02200f0048020004) (l 57349) (l 57349)) (n4 (l 0x1b80d50690310132097) (l 0xb404e026012a092) (l 57349) (l 57349))) (n4 (n4 (l 0x6e83601ae0cd0648310186088) (l 0x3e019c0ae04f0248120078) (l 57349) (l 57349)) (n4 (l 0x7c8304050011) (l 0x7e03e0168075) (l 57349) (l 57349)) (l 3383643) (l 57349))) (n4 (n4 (n4 (l 0x1f80e506182e413c09d04d825c10007c03c8178070016) (l 0xe506a832818c0c3) (l 57349) (l 57349)) (n4 (l 0x1a1072838810007d03d01d00ae055) (l 0xce05a02b813c07d02a8104048019) (l 57349) (l 57349)) (n4 (l 0x26803c01c00d4048014) (l 0xdc06b83541920c4) (l 57349) (l 57349)) (l 0x16004001780b0011)) (n4 (n4 (l 0x5e40b0038010006402c008) (l 0x3621ad06f02d015208002c015808203801a8080022008) (l 57349) (l 57349)) (n4 (l 0x7303901b6093) (l 0x6d03581a8053) (l 57349) (l 57349)) (n4 (l 0x5580ce05e02c015c0a4049) (l 0x1bc0db0690338198093) (l 57349) (l 57349)) (l 0x1dc0e7071035c1860a6)) (n4 (n4 (l 0xfc07c03900f006d) (l 0xd80678324188088) (l 57349) (l 57349)) (n4 (l 0x77828813a09b) (l 0x7c83601820b8) (l 57349) (l 57349)) (n4 (l 0x31804c0160070020004) (l 0x1f80e405301f00f2040) (l 57349) (l 57349)) (l 0x7283881a20cd)) (n4 (n4 (l 0x8003e41aa099) (l 0x5580f207602f015c0aa016) (l 57349) (l 57349)) (n4 (l 0x15407283881b20a403a01700aa052) (l 0xb005502800f9071035016a0a404882000e805c02a8104070029) (l 57349) (l 57349)) (n4 (l 2793781) (l 0xfc07283701860b904c825c10007c03c8178070016) (l 57349) (l 57349)) (l 0x2a807d02a814806a019)))) (n4 (n4 (n4 (n4 (l 3383639) (l 0x2000b80580280122040) (l 57349) (l 57349)) (n4 (l 0x7103641aa0c5) (l 8926208084) (l 57349) (l 57349)) (n4 (l 0xde06b835419e0c9) (l 0x1f20c205c028812407c) (l 57349) (l 57349)) (n4 (l 0x7202140f2039) (l 0x28008002080f0070011) (l 57349) (l 57349))) (n4 (n4 (l 0x6402600f2059) (l 0x800304178091) (l 57349) (l 57349)) (n4 (l 0x33204c0160070020004) (l 0xfd07c835c1aa0a9) (l 57349) (l 57349)) (n4 (l 0x1d80e5071035419a0a4) (l 0xd606402600f2059) (l 57349) (l 57349)) (n4 (l 0x1fa0cc05e82d4120084) (l 0x6a026c130095) (l 57349) (l 57349))) (n4 (n4 (l 0x1bc0d706a834819e0c9) (l 3350793) (l 57349) (l 57349)) (n4 (l 15168364757) (l 16711876789) (l 57349) (l 57349)) (n4 (l 0x2f015407c03941a00b5048822010007d03a01700aa038) (l 0x39c19e0b5057028813c092) (l 57349) (l 57349)) (n4 (l 0x3e01be0dc06d83541900c4) (l 0xdf06b830c15c090) (l 57349) (l 57349))) (n4 (n4 (l 0xe7072831016a0a9) (l 0x1b60d806a831016a099) (l 57349) (l 57349)) (n4 (l 0x1b00d50678334192088) (l 0x7c832416a099) (l 57349) (l 57349)) (l 0x1bc0dc06d833819809a) (l 57349))) (n4 (n4 (n4 (l 0x3e41ca0e306a02d412a054) (l 14966603935) (l 57349) (l 57349)) (n4 (l 3481963) (l 0x7202e010a079) (l 57349) (l 57349)) (n4 (l 0xe6071835819c0c7) (l 0xdf06e83501a6091) (l 57349) (l 57349)) (n4 (l 0x6e82d414809d) (l 0x7c0390052007) (l 57349) (l 57349))) (n4 (n4 (l 0x7e0350168075) (l 0xfc06d03580ba056) (l 57349) (l 57349)) (n4 (l 98967322140834) (l 0x1e40ec07402f0170082019) (l 57349) (l 57349)) (n4 (l 15504023762) (l 0x77039c1ca0c6) (l 57349) (l 57349)) (n4 (l 0x5580ec05e02c015c0aa016) (l 0x2a807402e015c0aa044) (l 57349) (l 57349))) (n4 (n4 (l 0x1f20d606a0320130039) (l 0xe506a832418c091) (l 57349) (l 57349)) (n4 (l 0x4e02600b805801e00e004000c004) (l 0xf907302b8134096) (l 57349) (l 57349)) (n4 (l 0x5f01a809103e81e80d8035) (l 16711688337) (l 57349) (l 57349)) (n4 (l 0x6b03200f2059) (l 0x5500e805c02c015c0aa044) (l 57349) (l 57349))) (n4 (n4 (l 0xfc06d03580f805f) (l 16980025498) (l 57349) (l 57349)) (n4 (l 0x4001fa0e506d82f0120084) (l 11745452182) (l 57349) (l 57349)) (l 1949825) (l 57349))) (n4 (n4 (n4 (l 0x8c839c1ca05802b81540a404501c00d4032007) (l 0xfc072837c1b40d7065030c12e05d) (l 57349) (l 57349)) (n4 (l 0x7c83501800b805a028012208803e81d80e806c02e0154072035) (l 0x4001e40ec07402f0170082019) (l 57349) (l 57349)) (n4 (l 0x1ce0e206b03201840a6) (l 0xd081e80ec074035819c0a4032) (l 57349) (l 57349)) (n4 (l 0x8003e4192099) (l 0xef07282bc1520a3) (l 57349) (l 57349))) (n4 (n4 (l 0x6b82bc152093) (l 0x3941c40db05e02e016a091) (l 57349) (l 57349)) (n4 (l 0x7c8324152099) (l 16711876777) (l 57349) (l 57349)) (n4 (l 0x2ac07602d81600ae016) (l 0xc80610288124048) (l 57349) (l 57349)) (n4 (l 1851475) (l 0x7c82f016a0a4) (l 57349) (l 57349))) (n4 (n4 (l 0xd404e026012a092) (l 0x73838818c0a9) (l 57349) (l 57349)) (n4 (l 0xf90728354192091) (l 16711999657) (l 57349) (l 57349)) (n4 (l 0xda051827813809b) (l 0x80039c13e096) (l 57349) (l 57349)) (n4 (l 0x8003f41d80e50710330120084) (l 0xd806002e0132085) (l 57349) (l 57349))) (n4 (n4 (l 0x5f40e803c01c00d4064014) (l 0xfc06002d0130095) (l 57349) (l 57349)) (n4 (l 0x730390150079) (l 0xf807202d00f0075) (l 57349) (l 57349)) (l 95668988584098) (l 57349))) (n4 (n4 (n4 (l 0x6082f0122039) (l 0x3901bc0db069032018a0c2) (l 57349) (l 57349)) (n4 (l 12617900195) (l 0x7c82f016a094) (l 57349) (l 57349)) (n4 (l 0x5501ca0e203e81b40ae055) (l 12953493658) (l 57349) (l 57349)) (l 0x73036816a0af05382000f20770330178082019)) (n4 (n4 (l 0xd203c81d40cc007) (l 14698381469) (l 57349) (l 57349)) (n4 (l 0x73838819e0a6) (l 0xd706001e4072011) (l 57349) (l 57349)) (n4 (l 0xf806d01f40f005d) (l 17181663391) (l 57349) (l 57349)) (l 11745435798)) (n4 (n4 (l 16711590054) (l 0x5f010007d03d0170082035) (l 57349) (l 57349)) (n4 (l 0xb805682a414c088) (l 14698234003) (l 57349) (l 57349)) (n4 (l 0xcf0610288124084) (l 0x7c82e4122028) (l 57349) (l 57349)) (l 0x73037c1ae08003e81e80f20740330104078019)) (n4 (n4 (l 0x5501c407402e01600aa044) (l 0xd6067032018e0c2) (l 57349) (l 57349)) (n4 (l 0xb405602a014e0a5) (l 0xce06182b813c090) (l 57349) (l 57349)) (n4 (l 16711491713) (l 0x6c0324188091) (l 57349) (l 57349)) (l 0x2300d706a832418c05801c0080032008)))) (n4 (n4 (n4 (n4 (l 0xab03541a609103b01600ae046) (l 0xe706b82bc14c0a3) (l 57349) (l 57349)) (n4 (l 0xd604f026012e092) (l 0x7283541840b80548294132091) (l 57349) (l 57349)) (n4 (l 0x5840700300148098048008) (l 12617883813) (l 57349) (l 57349)) (n4 (l 0x7383941c40d606402d01500a6) (l 0x1f20d806a02d0132091) (l 57349) (l 57349))) (n4 (n4 (l 0x2000ef06d82bc14c098) (l 0x3e01800b905a02a012e093) (l 57349) (l 57349)) (n4 (l 98966449619093) (l 0xdc06d835419e09a) (l 57349) (l 57349)) (n4 (l 0xe5071031016a0a3) (l 0x34a0f806b01e80f007603a01880aa032) (l 57349) (l 57349)) (n4 (l 15503769763) (l 0x1ce0b504c01e4072007) (l 57349) (l 57349))) (n4 (n4 (l 0xe606b832018e0c2) (l 0x2c008002f016009a020) (l 57349) (l 57349)) (n4 (l 0x1fa0da06a83481860b404f026012403d) (l 0xda0518270136097) (l 57349) (l 57349)) (n4 (l 0xc20578288124084) (l 0x1f00e606b83501900a904f8258124066) (l 57349) (l 57349)) (n4 (l 0x77039c1ae0c3) (l 0xfc06002600f8021) (l 57349) (l 57349))) (n4 (n4 (l 0xe7071035c1920a6) (l 11409809559) (l 57349) (l 57349)) (n4 (l 0xe6067032018e0c2) (l 0xda061827813809b) (l 57349) (l 57349)) (l 15503532182) (l 57349))) (n4 (n4 (n4 (l 0xe506e035c1aa0c9) (l 0xbd05c82a014a0a2) (l 57349) (l 57349)) (n4 (l 0x2f80e507103381700b5057027812208003e81d00d805c) (l 0x4001700b0050024410207d) (l 57349) (l 57349)) (n4 (l 0x1cc0e506c0354122079) (l 0xd706a831016a099) (l 57349) (l 57349)) (n4 (l 0xf807301e00ee057) (l 0x60028413c09c) (l 57349) (l 57349))) (n4 (n4 (l 11745386650) (l 0x77039c18c0a3) (l 57349) (l 57349)) (n4 (l 12617703571) (l 3416405) (l 57349) (l 57349)) (n4 (l 0x6940f407603a01880a4032) (l 0xd60518278130097) (l 57349) (l 57349)) (n4 (l 0x77039c1c40a9) (l 0xfd06d8354188094) (l 57349) (l 57349))) (n4 (n4 (l 3514709) (l 0x5e02d413a099) (l 57349) (l 57349)) (n4 (l 15503655081) (l 0x50010004101c00b404a020) (l 57349) (l 57349)) (n4 (l 0x1ca0e206e035c1aa0d206202a4138092) (l 0x1cc0ce0570278120066) (l 57349) (l 57349)) (n4 (l 0x10007c835c0ce007) (l 3449209) (l 57349) (l 57349))) (n4 (n4 (l 0x77039c1ca0a6) (l 79722646781976) (l 57349) (l 57349)) (n4 (l 0x3b81ce0e20610288124084) (l 2892119) (l 57349) (l 57349)) (l 16711876761) (l 57349))) (n4 (n4 (n4 (l 0xb50548290132094) (l 0x6a82f016a099) (l 57349) (l 57349)) (n4 (l 0x1b00d405c02d0132091) (l 0xe7072831014e0a3) (l 57349) (l 57349)) (n4 (l 0x2300f907383240b004101a0058010007) (l 0x1ca0dc06a834814a094) (l 57349) (l 57349)) (n4 (l 0x10007e83b01ca0e206e031016a095) (l 0x5c02a4148091) (l 57349) (l 57349))) (n4 (n4 (l 0x5e02b81580a2) (l 0x2f808003e81ac0ca055) (l 57349) (l 57349)) (n4 (l 0x4d00aa03801a80c8048019) (l 0xe603c819409c04c01700b003c01c) (l 57349) (l 57349)) (n4 (l 0xef054029c13c085) (l 15503630505) (l 57349) (l 57349)) (n4 (l 0x16004001700b0011) (l 0x1fa0cc06082f4120084) (l 57349) (l 57349))) (n4 (n4 (l 0x4601f2055024010406a007) (l 0x3901b00d40648318184088) (l 57349) (l 57349)) (n4 (l 3481959) (l 0x31204c0160070020004) (l 57349) (l 57349)) (n4 (l 0xd081e80ec0740358148064023) (l 0xbe030814409204001f40ca03c) (l 57349) (l 57349)) (n4 (l 0xaa01f40e805502080e006a019) (l 0xee073833c1920a6) (l 57349) (l 57349))) (n4 (n4 (l 14429790361) (l 0x6082f016a094) (l 57349) (l 57349)) (n4 (l 0x5e00f207603a0160082038) (l 0x1dc0e7071035c14c097) (l 57349) (l 57349)) (l 0x15402d815406a019) (l 57349))) (n4 (n4 (n4 (l 0x7c8364192099) (l 0xdf06d035819c09e) (l 57349) (l 57349)) (n4 (l 3424613) (l 16643981317) (l 57349) (l 57349)) (n4 (l 68726792478765) (l 14161240211) (l 57349) (l 57349)) (l 3424565)) (n4 (n4 (l 56630687883331) (l 0x7303200cc048) (l 57349) (l 57349)) (n4 (l 3342661) (l 0x7c82e416a099) (l 57349) (l 57349)) (n4 (l 7583899689) (l 8255266907) (l 57349) (l 57349)) (l 15906513101)) (n4 (n4 (l 0x7e03900f8064) (l 13624713411) (l 57349) (l 57349)) (n4 (l 97318524526761) (l 0x7203580c8056) (l 57349) (l 57349)) (n4 (l 3260675) (l 3326223) (l 57349) (l 57349)) (l 1204243)) (n4 (n4 (l 0x7282a414a0a3) (l 11275477032) (l 57349) (l 57349)) (n4 (l 811091) (l 1122439) (l 57349) (l 57349)) (n4 (l 3162407) (l 0x77039c18c0a6) (l 57349) (l 57349)) (l 3260685)))) (n4 (n4 (n4 (n4 (l 0x1c80d40660314184084) (l 3211543) (l 57349) (l 57349)) (n4 (l 3178761) (l 2214846489) (l 57349) (l 57349)) (n4 (l 7584145509) (l 0x6c835c1aa099) (l 57349) (l 57349)) (l 0x5a80f406e035818809402a)) (n4 (n4 (l 98966247473176) (l 3557187603) (l 57349) (l 57349)) (n4 (l 1007733) (l 1302673) (l 57349) (l 57349)) (n4 (l 47830433718291) (l 5973401625) (l 57349) (l 57349)) (l 1122313)) (n4 (n4 (l 6778593321) (l 6376087583) (l 57349) (l 57349)) (n4 (l 3342667) (l 0x24c02e014009c044006) (l 57349) (l 57349)) (n4 (l 14630469649) (l 0x688338198090) (l 57349) (l 57349)) (l 70926621089857)) (n4 (n4 (l 0x5b00e006d035019009802c) (l 12885426181) (l 57349) (l 57349)) (n4 (l 17181909208) (l 8121016393) (l 57349) (l 57349)) (n4 (l 14362484822) (l 1540250) (l 57349) (l 57349)) (l 58827026554915))) (n4 (n4 (n4 (l 0x8083f41da0bd) (l 12349390998) (l 57349) (l 57349)) (n4 (l 0x4600b0038010006402c008) (l 11879686315) (l 57349) (l 57349)) (n4 (l 7181475939) (l 14966579351) (l 57349) (l 57349)) (l 3539321)) (n4 (n4 (l 16980091061) (l 8121098281) (l 57349) (l 57349)) (n4 (l 68727060930667) (l 58829979623499) (l 57349) (l 57349)) (n4 (l 12885819456) (l 0x6b03200ac048) (l 57349) (l 57349)) (l 48934106603545)) (n4 (n4 (l 1335443) (l 1007699) (l 57349) (l 57349)) (n4 (l 7852433461) (l 58827026571307) (l 57349) (l 57349)) (n4 (l 46732801187861) (l 917610) (l 57349) (l 57349)) (l 62126769446959)) (n4 (n4 (l 237573) (l 0x2c005e02e01600a0020) (l 57349) (l 57349)) (n4 (l 0x5f010007d03d01d00b803c) (l 52232909938719) (l 57349) (l 57349)) (n4 (l 958563) (l 0x6b832418e0c3) (l 57349) (l 57349)) (l 0x11a00f0070036012))) (n4 (n4 (n4 (l 62129856929839) (l 0x7c03980f0066) (l 57349) (l 57349)) (n4 (l 0x6002d0080034) (l 0x4a00700300148098048008) (l 57349) (l 57349)) (n4 (l 16912449541) (l 10201735192) (l 57349) (l 57349)) (l 3539325)) (n4 (n4 (l 0x6c826412e089) (l 0x72835419a0c5) (l 57349) (l 57349)) (n4 (l 8389599349) (l 1695903) (l 57349) (l 57349)) (n4 (l 1613957) (l 11342766243) (l 57349) (l 57349)) (l 6913024035)) (n4 (n4 (l 0x5c80f407603a01880a4032) (l 16912449648) (l 57349) (l 57349)) (n4 (l 0x50010004101f00f0070030) (l 0x6a8274132095) (l 57349) (l 57349)) (n4 (l 15436226662) (l 57349) (l 57349) (l 57349)) (l 0x5c82a414a089)) (n4 (n4 (l 16980123837) (l 3416479) (l 57349) (l 57349)) (n4 (l 0x73835c19e0c7) (l 1597573) (l 57349) (l 57349)) (n4 (l 0x8083f41da0dd) (l 3539291) (l 57349) (l 57349)) (l 6107603027))) (n4 (n4 (n4 (l 868357) (l 5839151123) (l 57349) (l 57349)) (n4 (l 13422690376) (l 3195163) (l 57349) (l 57349)) (n4 (l 0x5400e00510270130090010) (l 1433745) (l 57349) (l 57349)) (l 14295916691)) (n4 (n4 (l 12885426183) (l 958547) (l 57349) (l 57349)) (n4 (l 2105473) (l 0x7283541920c5) (l 57349) (l 57349)) (n4 (l 0xd806b834818c096) (l 14295916739) (l 57349) (l 57349)) (l 0x7202d00c8034)) (n4 (n4 (l 7584194641) (l 0x1f80c005e82d015809c) (l 57349) (l 57349)) (n4 (l 1679493) (l 1712273) (l 57349) (l 57349)) (n4 (l 0x6d03000b4040) (l 14227996756) (l 57349) (l 57349)) (l 0x7e83741aa09d)) (n4 (n4 (l 0x77839819c0ae) (l 14967038111) (l 57349) (l 57349)) (n4 (l 2214830105) (l 0x7c83641aa0c9) (l 57349) (l 57349)) (n4 (l 647185) (l 17181819102) (l 57349) (l 57349)) (l 14630600794))))) (n4 (n4 (n4 (n4 (n4 (l 1450129) (l 14362386518) (l 57349) (l 57349)) (n4 (l 3178765) (l 3020251173) (l 57349) (l 57349)) (n4 (l 99517413531813) (l 1335429) (l 57349) (l 57349)) (n4 (l 0x6b02600ac018) (l 14967070879) (l 57349) (l 57349))) (n4 (n4 (l 14966972615) (l 0x5500e805c02c01540a4044) (l 57349) (l 57349)) (n4 (l 0x50010004101f00f0070020) (l 3195205) (l 57349) (l 57349)) (n4 (l 1187946) (l 7181492323) (l 57349) (l 57349)) (n4 (l 14362001413) (l 3422773267) (l 57349) (l 57349))) (n4 (n4 (l 14228185172) (l 16980091053) (l 57349) (l 57349)) (n4 (l 0x1b00b804c8258128088) (l 0x5c826412e089) (l 57349) (l 57349)) (n4 (l 0x1a80b404e0254124084) (l 10403111059) (l 57349) (l 57349)) (n4 (l 0xb805802a414c088) (l 14430134419) (l 57349) (l 57349))) (n4 (n4 (l 0x1c80b40560294144084) (l 3162439) (l 57349) (l 57349)) (n4 (l 0x64831c18a089) (l 0xfc06e835019809c) (l 57349) (l 57349)) (l 0x5f00fa07a03a01b00b803c) (l 57349))) (n4 (n4 (n4 (l 8389615707) (l 0x7202600c8018) (l 57349) (l 57349)) (n4 (l 0x1a80cc0640314184084) (l 0x7e03500f8054) (l 57349) (l 57349)) (n4 (l 5436448843) (l 3506485) (l 57349) (l 57349)) (n4 (l 1384489) (l 3187075) (l 57349) (l 57349))) (n4 (n4 (l 0x4b00d803c01800b4054024) (l 8657969217) (l 57349) (l 57349)) (n4 (l 0x22c05600f005c024006) (l 12080783412) (l 57349) (l 57349)) (n4 (l 0x5e02e016a0a4) (l 3449251) (l 57349) (l 57349)) (n4 (l 0x6a03200a8048) (l 0x5580bc05802b814808c016) (l 57349) (l 57349))) (n4 (n4 (l 0x7c03200f0048) (l 8658034801) (l 57349) (l 57349)) (n4 (l 15504007331) (l 0x6c826412e095) (l 57349) (l 57349)) (n4 (l 0xde06c035c1a40c6) (l 3383707) (l 57349) (l 57349)) (n4 (l 0xc105e02e01600a0) (l 6913040483) (l 57349) (l 57349))) (n4 (n4 (l 0x6a02a00a8028) (l 0x4880c40320150098048023) (l 57349) (l 57349)) (n4 (l 0x68832418e089) (l 58829979607107) (l 57349) (l 57349)) (l 3162443) (l 57349))) (n4 (n4 (n4 (l 52232909905995) (l 0x7283341920c5) (l 57349) (l 57349)) (n4 (l 0x6d833c19a0cb) (l 0x10006082f01600a0) (l 57349) (l 57349)) (n4 (l 0xee073838818c0a6) (l 3482023) (l 57349) (l 57349)) (n4 (l 14227767303) (l 0xd80648318188088) (l 57349) (l 57349))) (n4 (n4 (l 3285391) (l 1941613) (l 57349) (l 57349)) (n4 (l 0x1b00b80500264128088) (l 16912621692) (l 57349) (l 57349)) (n4 (l 46734143692867) (l 1187952) (l 57349) (l 57349)) (n4 (l 14832738507) (l 0x1cc0d6067031c184086) (l 57349) (l 57349))) (n4 (n4 (l 1187845) (l 0x6b833c1920c7) (l 57349) (l 57349)) (n4 (l 0x21c04e0170078020006) (l 3375481) (l 57349) (l 57349)) (n4 (l 0x7303580cc056) (l 6107619411) (l 57349) (l 57349)) (n4 (l 0xf806c83581a8098) (l 1220629) (l 57349) (l 57349))) (n4 (n4 (l 3326211) (l 0x50010004101f00e0060020) (l 57349) (l 57349)) (n4 (l 55528894275619) (l 0xd8068032418c088) (l 57349) (l 57349)) (l 0x7e03b41980ac) (l 57349))) (n4 (n4 (n4 (l 1597587) (l 14832607389) (l 57349) (l 57349)) (n4 (l 3539285) (l 3473729) (l 57349) (l 57349)) (n4 (l 0x48008002100f0070030010) (l 5033730115) (l 57349) (l 57349)) (l 3375385)) (n4 (n4 (l 1187847) (l 0x7e82f416a0ad) (l 57349) (l 57349)) (n4 (l 0x6402a0090028) (l 14362001425) (l 57349) (l 57349)) (n4 (l 0x5a80f406e03601ac0c402a) (l 6376103969) (l 57349) (l 57349)) (l 548883)) (n4 (n4 (l 13422960712) (l 13422641224) (l 57349) (l 57349)) (n4 (l 0x6f83641ae0d3) (l 0x7c02d00f0034) (l 57349) (l 57349)) (n4 (l 66526426882073) (l 0x80830417a0b9) (l 57349) (l 57349)) (l 0x5100c804c0240114084004)) (n4 (n4 (l 0x7282d41520a5) (l 16912449543) (l 57349) (l 57349)) (n4 (l 16643981424) (l 68727060930605) (l 57349) (l 57349)) (n4 (l 12685058205) (l 0x6402d0090034) (l 57349) (l 57349)) (l 0x7c83641ae0c9)))) (n4 (n4 (n4 (n4 (l 1417349) (l 0x5900e806c0328188088024) (l 57349) (l 57349)) (n4 (l 8389566517) (l 647215) (l 57349) (l 57349)) (n4 (l 6376087631) (l 5839151171) (l 57349) (l 57349)) (n4 (l 8121131093) (l 974947) (l 57349) (l 57349))) (n4 (n4 (l 1417361) (l 0x7283881880a4) (l 57349) (l 57349)) (n4 (l 10200743943) (l 6375989323) (l 57349) (l 57349)) (n4 (l 14832378013) (l 0x5680f405e02e016c0a404a) (l 57349) (l 57349)) (n4 (l 55528894308389) (l 15435874309) (l 57349) (l 57349))) (n4 (n4 (l 1007667) (l 0x1ac09e04c025c124086) (l 57349) (l 57349)) (n4 (l 1433759) (l 6644359235) (l 57349) (l 57349)) (n4 (l 3473789) (l 1319057) (l 57349) (l 57349)) (n4 (l 1360022) (l 0x7282d415a0a5) (l 57349) (l 57349))) (n4 (n4 (l 5436465223) (l 10200743953) (l 57349) (l 57349)) (n4 (l 11611234469) (l 581639) (l 57349) (l 57349)) (l 0x6c826412a089) (l 57349))) (n4 (n4 (n4 (l 3424537) (l 7315497029) (l 57349) (l 57349)) (n4 (l 1630279) (l 0x7603941c40a4) (l 57349) (l 57349)) (n4 (l 5839167571) (l 13624729795) (l 57349) (l 57349)) (n4 (l 3375485) (l 0x6c8354192099) (l 57349) (l 57349))) (n4 (n4 (l 0x1b00d00648318188088) (l 66526426865689) (l 57349) (l 57349)) (n4 (l 15235375299) (l 12349390998) (l 57349) (l 57349)) (n4 (l 15906480331) (l 68726792478821) (l 57349) (l 57349)) (n4 (l 55528894341157) (l 51133398294605) (l 57349) (l 57349))) (n4 (n4 (l 0x7e03b41c80ac) (l 3473779) (l 57349) (l 57349)) (n4 (l 0x21804c0160070020004) (l 17249050817) (l 57349) (l 57349)) (n4 (l 11208532131) (l 3506547) (l 57349) (l 57349)) (n4 (l 0x6f83741b609b) (l 0x7282b414a0a3) (l 57349) (l 57349))) (n4 (n4 (l 0x640300090040) (l 2097390) (l 57349) (l 57349)) (n4 (l 15906218149) (l 15235080355) (l 57349) (l 57349)) (l 3391789) (l 57349))) (n4 (n4 (n4 (l 0x6002a0080028) (l 4228243499) (l 57349) (l 57349)) (n4 (l 51133398294557) (l 15503581351) (l 57349) (l 57349)) (n4 (l 8658067577) (l 4228243495) (l 57349) (l 57349)) (n4 (l 16040452267) (l 7986798679) (l 57349) (l 57349))) (n4 (n4 (l 0x7e83b41ca0ad) (l 0x6f83641ae097) (l 57349) (l 57349)) (n4 (l 0x6e836c1a609b) (l 3277089) (l 57349) (l 57349)) (n4 (l 62126769446953) (l 68723839311901) (l 57349) (l 57349)) (n4 (l 1237015) (l 0x5680f405c02d814809401a) (l 57349) (l 57349))) (n4 (n4 (l 7583965263) (l 0xde06c035c1a4096) (l 57349) (l 57349)) (n4 (l 12684976283) (l 13422362629) (l 57349) (l 57349)) (n4 (l 0x46007002000c8058028008) (l 6913040457) (l 57349) (l 57349)) (n4 (l 3219847) (l 8120999977) (l 57349) (l 57349))) (n4 (n4 (l 0x77039c1c40c6) (l 0x7c03580f0056) (l 57349) (l 57349)) (n4 (l 46732801122323) (l 2080595991) (l 57349) (l 57349)) (l 14362001415) (l 57349))) (n4 (n4 (n4 (l 0x6a02600a8018) (l 6241869853) (l 57349) (l 57349)) (n4 (l 1302663) (l 0x6b833c18e0c3) (l 57349) (l 57349)) (n4 (l 11476967587) (l 3473785) (l 57349) (l 57349)) (l 15235342531)) (n4 (n4 (l 0x6f836c1ae09f) (l 0x7e83b41ca0cd) (l 57349) (l 57349)) (n4 (l 0x6d827c136093) (l 0x73833c1920c7) (l 57349) (l 57349)) (n4 (l 3539307) (l 10805813397) (l 57349) (l 57349)) (l 14227767301)) (n4 (n4 (l 0x8003f41b80bc) (l 1204357) (l 57349) (l 57349)) (n4 (l 55531042054213) (l 0x5a80f406c035818809402a) (l 57349) (l 57349)) (n4 (l 66524279119913) (l 0xce0570278120086) (l 57349) (l 57349)) (l 11745452199)) (n4 (n4 (l 33538661834789) (l 0x6082e416a099) (l 57349) (l 57349)) (n4 (l 3260687) (l 3408153) (l 57349) (l 57349)) (n4 (l 14429708439) (l 35737953443865) (l 57349) (l 57349)) (l 0x6c835c1a60c7)))) (n4 (n4 (n4 (n4 (l 16711622809) (l 8658034753) (l 57349) (l 57349)) (n4 (l 0x72838c18a0a5) (l 11274616849) (l 57349) (l 57349)) (n4 (l 3539297) (l 6913024067) (l 57349) (l 57349)) (n4 (l 0x7303900cc064) (l 48932092846103) (l 57349) (l 57349))) (n4 (n4 (l 3408193) (l 62129856897071) (l 57349) (l 57349)) (n4 (l 1507494) (l 14630469637) (l 57349) (l 57349)) (n4 (l 68725718556701) (l 0x4600b002000c8058028008) (l 57349) (l 57349)) (n4 (l 0x6b827c132097) (l 29139809902627) (l 57349) (l 57349))) (n4 (n4 (l 0x10007e83b01b80bc) (l 59930565173323) (l 57349) (l 57349)) (n4 (l 3326231) (l 7181459523) (l 57349) (l 57349)) (n4 (l 0x5300d805c0280134094044) (l 385041) (l 57349) (l 57349)) (n4 (l 0xec07283881880a4) (l 8121016361) (l 57349) (l 57349))) (n4 (n4 (l 98967321215016) (l 1581121) (l 57349) (l 57349)) (n4 (l 46732801155093) (l 0x7c83641ae099) (l 57349) (l 57349)) (l 11611234467) (l 57349))) (n4 (n4 (n4 (l 0xdc06d834819409a) (l 6241820749) (l 57349) (l 57349)) (n4 (l 5973286937) (l 0x50010004101f00f0060020) (l 57349) (l 57349)) (n4 (l 15435874311) (l 6241820701) (l 57349) (l 57349)) (n4 (l 58829979639883) (l 8658067569) (l 57349) (l 57349))) (n4 (n4 (l 0x7302600cc018) (l 3408249) (l 57349) (l 57349)) (n4 (l 3288719399) (l 10671579283) (l 57349) (l 57349)) (n4 (l 35738221977645) (l 16643981329) (l 57349) (l 57349)) (n4 (l 1105925) (l 62129856946225) (l 57349) (l 57349))) (n4 (n4 (l 68723839311917) (l 14630649946) (l 57349) (l 57349)) (n4 (l 3490133) (l 3178773) (l 57349) (l 57349)) (n4 (l 0x2c008002f01700b0020) (l 0x4900c802c0140094044004) (l 57349) (l 57349)) (n4 (l 66524816023605) (l 0x6d03580b4056) (l 57349) (l 57349))) (n4 (n4 (l 0x5c82a414e0a5) (l 14228168788) (l 57349) (l 57349)) (n4 (l 5973385241) (l 1433647) (l 57349) (l 57349)) (l 56628003266595) (l 57349))) (n4 (n4 (n4 (l 8389566549) (l 6376054863) (l 57349) (l 57349)) (n4 (l 12684894365) (l 14967038159) (l 57349) (l 57349)) (n4 (l 0xde06d834819409a) (l 0x5580ec05802b814808c016) (l 57349) (l 57349)) (n4 (l 10671562903) (l 0x7e83741b60cd) (l 57349) (l 57349))) (n4 (n4 (l 0x6d03500b4054) (l 16040714443) (l 57349) (l 57349)) (n4 (l 73735) (l 0x29405a0270130096042) (l 57349) (l 57349)) (n4 (l 2885984291) (l 0x4d00e803c01c00d4064014) (l 57349) (l 57349)) (n4 (l 0x7e82f416a09d) (l 1812111379) (l 57349) (l 57349))) (n4 (n4 (l 1744981) (l 0x7203000c8040) (l 57349) (l 57349)) (n4 (l 0x7c03000f0040) (l 0x73838c18e0a7) (l 57349) (l 57349)) (n4 (l 31338296188951) (l 12416622761) (l 57349) (l 57349)) (n4 (l 0x2c008002e01600a0020) (l 10201464856) (l 57349) (l 57349))) (n4 (n4 (l 0x600260080018) (l 0x5e02e016a094) (l 57349) (l 57349)) (n4 (l 35737953542169) (l 7584145449) (l 57349) (l 57349)) (l 46734412128323) (l 57349))) (n4 (n4 (n4 (l 10805829783) (l 7583965233) (l 57349) (l 57349)) (n4 (l 6913040425) (l 958515) (l 57349) (l 57349)) (n4 (l 11745435815) (l 15235113123) (l 57349) (l 57349)) (l 1946378261)) (n4 (n4 (l 33538661834773) (l 1187977) (l 57349) (l 57349)) (n4 (l 1507478) (l 1679533) (l 57349) (l 57349)) (n4 (l 0x6e83541a60c5) (l 0x2c008002f01700a0020) (l 57349) (l 57349)) (l 15235326147)) (n4 (n4 (l 14161600707) (l 0x5c02d4148094) (l 57349) (l 57349)) (n4 (l 0x6f835c18e097) (l 0x6d83341960c3) (l 57349) (l 57349)) (n4 (l 0x6f836c1a609b) (l 0x5a80f406e03601ac0c404a) (l 57349) (l 57349)) (l 14429659287)) (n4 (n4 (l 0xb00548298148088) (l 3326229) (l 57349) (l 57349)) (n4 (l 8121147479) (l 3506553) (l 57349) (l 57349)) (n4 (l 0x4d00e803801a80c8048014) (l 15369789635) (l 57349) (l 57349)) (l 548899)))) (n4 (n4 (n4 (n4 (l 11275378728) (l 2072701) (l 57349) (l 57349)) (n4 (l 0x7c03500f0054) (l 0xfc06e836819809c) (l 57349) (l 57349)) (n4 (l 0x8003f41d80bc) (l 1794139) (l 57349) (l 57349)) (l 0xee05802bc1540a6)) (n4 (n4 (l 1089648) (l 0x6c835c1aa0c9) (l 57349) (l 57349)) (n4 (l 16644087928) (l 0xd204d0258128093) (l 57349) (l 57349)) (n4 (l 0x77039c1c40a6) (l 8389615723) (l 57349) (l 57349)) (l 0x5c826412a089)) (n4 (n4 (l 0x6082c415e0a9) (l 3514795) (l 57349) (l 57349)) (n4 (l 0x6f836c19609b) (l 14430150867) (l 57349) (l 57349)) (n4 (l 13422862408) (l 8121016421) (l 57349) (l 57349)) (l 12080021509)) (n4 (n4 (l 0x6e836c1aa0cd) (l 68727060930661) (l 57349) (l 57349)) (n4 (l 1810525) (l 0x640260090018) (l 57349) (l 57349)) (n4 (l 1646665) (l 10537361557) (l 57349) (l 57349)) (l 3440973))) (n4 (n4 (n4 (l 7181459491) (l 2214846491) (l 57349) (l 57349)) (n4 (l 647199) (l 8120770601) (l 57349) (l 57349)) (n4 (l 0x6a826412a093) (l 0x5e02d4148094) (l 57349) (l 57349)) (l 0x5580ec05e02b814808c016)) (n4 (n4 (l 1859683) (l 0x1b00b8050026412c088) (l 57349) (l 57349)) (n4 (l 917509) (l 48934106603593) (l 57349) (l 57349)) (n4 (l 3359067) (l 401425) (l 57349) (l 57349)) (l 1286277)) (n4 (n4 (l 3178789) (l 68725718605909) (l 57349) (l 57349)) (n4 (l 0x8003e41b00b8) (l 1949918) (l 57349) (l 57349)) (n4 (l 14630469639) (l 0x7e83741b60d5) (l 57349) (l 57349)) (l 0x6082e416a0a9)) (n4 (n4 (l 1335331) (l 0x7282d414a0a3) (l 57349) (l 57349)) (n4 (l 14161584323) (l 14698602707) (l 57349) (l 57349)) (n4 (l 0x6d02600b4018) (l 0x7e03b41c80cc) (l 57349) (l 57349)) (l 15301640209))) (n4 (n4 (n4 (l 868369) (l 12684992677) (l 57349) (l 57349)) (n4 (l 0x7683941c60a5) (l 0x73838818c0a6) (l 57349) (l 57349)) (n4 (l 16643981319) (l 0x6a82d412a093) (l 57349) (l 57349)) (l 0x72833418a0c3)) (n4 (n4 (l 5436465227) (l 0x77839c18e0a7) (l 57349) (l 57349)) (n4 (l 12953526425) (l 3391829) (l 57349) (l 57349)) (n4 (l 14228267092) (l 3457321) (l 57349) (l 57349)) (l 12080463924)) (n4 (n4 (l 0x72832418a0c3) (l 2097374) (l 57349) (l 57349)) (n4 (l 3441003) (l 1187975) (l 57349) (l 57349)) (n4 (l 3244315) (l 0x5680bc05c02d814809401a) (l 57349) (l 57349)) (l 1007735)) (n4 (n4 (l 14161191059) (l 1253401) (l 57349) (l 57349)) (n4 (l 1728595) (l 319495) (l 57349) (l 57349)) (n4 (l 62129856946257) (l 92369177608216) (l 57349) (l 57349)) (l 0x6d03200b4048))) (n4 (n4 (n4 (l 11274616839) (l 12953559197) (l 57349) (l 57349)) (n4 (l 12886089792) (l 0xde06e036c1a40ca) (l 57349) (l 57349)) (n4 (l 3522851) (l 0x6b03000ac040) (l 57349) (l 57349)) (l 1679437)) (n4 (n4 (l 3440961) (l 4228259887) (l 57349) (l 57349)) (n4 (l 1351813) (l 974965) (l 57349) (l 57349)) (n4 (l 0x5e82e416a0a5) (l 12080021521) (l 57349) (l 57349)) (l 12953526453)) (n4 (n4 (l 52232909840411) (l 11275157544) (l 57349) (l 57349)) (n4 (l 16040911055) (l 0x1b00a004c8258128088) (l 57349) (l 57349)) (n4 (l 0x5980ec06e033818808c026) (l 0x6d03381960c2) (l 57349) (l 57349)) (l 3424633)) (n4 (n4 (l 1613893) (l 6912811049) (l 57349) (l 57349)) (n4 (l 0x7e03000f8040) (l 8121000009) (l 57349) (l 57349)) (n4 (l 0xb105702b0150090) (l 7852564533) (l 57349) (l 57349)) (l 62129722712141))))) (n4 (n4 (n4 (n4 (n4 (l 172037) (l 0x76839418a0a5) (l 57349) (l 57349)) (n4 (l 974899) (l 0x8083f41f20c1) (l 57349) (l 57349)) (n4 (l 2039929) (l 1400875) (l 57349) (l 57349)) (n4 (l 0xf806c8358190098) (l 0x7e03980f8066) (l 57349) (l 57349))) (n4 (n4 (l 3227973) (l 8389369947) (l 57349) (l 57349)) (n4 (l 15504023779) (l 0xdc06c03541a4094) (l 57349) (l 57349)) (n4 (l 6107586627) (l 0x5580ec05e02c015c0a4046) (l 57349) (l 57349)) (n4 (l 51133264076821) (l 0x2c008002f01700b0050) (l 57349) (l 57349))) (n4 (n4 (l 0x7e830417a09d) (l 4362346521) (l 57349) (l 57349)) (n4 (l 7584129097) (l 0x7e03680f805a) (l 57349) (l 57349)) (n4 (l 8658067521) (l 0x7e03e00f8078) (l 57349) (l 57349)) (n4 (l 3441009) (l 0x1900a8048022410c084) (l 57349) (l 57349))) (n4 (n4 (l 7852564565) (l 0xd80680324188088) (l 57349) (l 57349)) (n4 (l 46734412161093) (l 0x5c010007103701b00a0030) (l 57349) (l 57349)) (l 0x5180cc04e024011c084006) (l 57349))) (n4 (n4 (n4 (l 10671579287) (l 1859795) (l 57349) (l 57349)) (n4 (l 1417373) (l 0xda04f0270136092) (l 57349) (l 57349)) (n4 (l 7583965261) (l 12953526441) (l 57349) (l 57349)) (n4 (l 95669055742114) (l 29140078370853) (l 57349) (l 57349))) (n4 (n4 (l 974931) (l 15906349229) (l 57349) (l 57349)) (n4 (l 0x10006082e01600a0) (l 14967070935) (l 57349) (l 57349)) (n4 (l 0x7c83041720b5) (l 12416524441) (l 57349) (l 57349)) (n4 (l 8121131109) (l 3408215) (l 57349) (l 57349))) (n4 (n4 (l 10671546515) (l 11476983971) (l 57349) (l 57349)) (n4 (l 3162371) (l 0x5c82d414a095) (l 57349) (l 57349)) (n4 (l 0x6e836c19609b) (l 61030211084363) (l 57349) (l 57349)) (n4 (l 0x67832418e0c3) (l 13422362641) (l 57349) (l 57349))) (n4 (n4 (l 0x7382bc1520a7) (l 16980091037) (l 57349) (l 57349)) (n4 (l 1597603) (l 3195211) (l 57349) (l 57349)) (l 12885426193) (l 57349))) (n4 (n4 (n4 (l 6376104017) (l 1515577) (l 57349) (l 57349)) (n4 (l 12684861589) (l 3440993) (l 57349) (l 57349)) (n4 (l 16040452263) (l 3375457) (l 57349) (l 57349)) (n4 (l 16040845519) (l 0x204042011004800c004) (l 57349) (l 57349))) (n4 (n4 (l 155653) (l 6376005665) (l 57349) (l 57349)) (n4 (l 4362346525) (l 3391797) (l 57349) (l 57349)) (n4 (l 0xde06e036c1a409a) (l 18143619768341) (l 57349) (l 57349)) (n4 (l 16711622825) (l 3522845) (l 57349) (l 57349))) (n4 (n4 (l 3375445) (l 0x1c80b405602a014a084) (l 57349) (l 57349)) (n4 (l 1368103) (l 1106032) (l 57349) (l 57349)) (n4 (l 1392794) (l 6375989319) (l 57349) (l 57349)) (n4 (l 1695889) (l 1679517) (l 57349) (l 57349))) (n4 (n4 (l 62126769446957) (l 0x4d00e803c01a80c8048014) (l 57349) (l 57349)) (n4 (l 44535120453701) (l 1826911) (l 57349) (l 57349)) (l 6376087639) (l 57349))) (n4 (n4 (n4 (l 0x7c02a00f0028) (l 33538661720085) (l 57349) (l 57349)) (n4 (l 29140480991253) (l 14161207443) (l 57349) (l 57349)) (n4 (l 62129856929895) (l 8389369933) (l 57349) (l 57349)) (l 0x7c83641aa099)) (n4 (n4 (l 15906611405) (l 0x5f010007d03d01d00d803c) (l 57349) (l 57349)) (n4 (l 0x6b826412e093) (l 15435907174) (l 57349) (l 57349)) (n4 (l 0x6a827412a093) (l 8121098313) (l 57349) (l 57349)) (l 0x4600b0038010006402c014)) (n4 (n4 (l 11879702695) (l 1482805) (l 57349) (l 57349)) (n4 (l 14027432133) (l 66524816023593) (l 57349) (l 57349)) (n4 (l 1812127763) (l 16644186232) (l 57349) (l 57349)) (l 62129856929871)) (n4 (n4 (l 0x5200b00500248118088008) (l 0x6c835418a095) (l 57349) (l 57349)) (n4 (l 3506497) (l 29138736029715) (l 57349) (l 57349)) (n4 (l 8121147495) (l 68727060930637) (l 57349) (l 57349)) (l 57349)))) (n4 (n4 (n4 (n4 (l 1543675923) (l 8121131061) (l 57349) (l 57349)) (n4 (l 3350935) (l 17181909176) (l 57349) (l 57349)) (n4 (l 0x6482a4132089) (l 7584145481) (l 57349) (l 57349)) (n4 (l 0x1700a004c8258128088) (l 3457353) (l 57349) (l 57349))) (n4 (n4 (l 1269787) (l 14698111123) (l 57349) (l 57349)) (n4 (l 0xe6072038c1840a2) (l 12617859226) (l 57349) (l 57349)) (n4 (l 3408225) (l 0x7c03900f0064) (l 57349) (l 57349)) (n4 (l 139273) (l 1302559) (l 57349) (l 57349))) (n4 (n4 (l 3277083) (l 12684861595) (l 57349) (l 57349)) (n4 (l 48934106505241) (l 1187857) (l 57349) (l 57349)) (n4 (l 14832738501) (l 3506545) (l 57349) (l 57349)) (n4 (l 62129856716849) (l 10403094675) (l 57349) (l 57349))) (n4 (n4 (l 15906218155) (l 0x7282b41520a5) (l 57349) (l 57349)) (n4 (l 1876069) (l 35736342732825) (l 57349) (l 57349)) (l 1663051) (l 57349))) (n4 (n4 (n4 (l 3342673) (l 188423) (l 57349) (l 57349)) (n4 (l 15435956326) (l 51132995624981) (l 57349) (l 57349)) (n4 (l 0x6a82d413a095) (l 0xdc06a8348188094) (l 57349) (l 57349)) (n4 (l 3557187619) (l 0x7683901980ac) (l 57349) (l 57349))) (n4 (n4 (l 12080513076) (l 3506557) (l 57349) (l 57349)) (n4 (l 3359063) (l 6376054815) (l 57349) (l 57349)) (n4 (l 4228112411) (l 2214846487) (l 57349) (l 57349)) (n4 (l 0x7c03680f005a) (l 13758980293) (l 57349) (l 57349))) (n4 (n4 (l 0x4d00e803c01c00d4064024) (l 0x6a83341920c5) (l 57349) (l 57349)) (n4 (l 16040730831) (l 8389566565) (l 57349) (l 57349)) (n4 (l 0xbc05c02d4148094) (l 8121098341) (l 57349) (l 57349)) (n4 (l 6375596059) (l 14966579355) (l 57349) (l 57349))) (n4 (n4 (l 8121098343) (l 0x5f010007d03d01b00b803c) (l 57349) (l 57349)) (n4 (l 15301640199) (l 1450033) (l 57349) (l 57349)) (l 0x8083f41ba0bd) (l 57349))) (n4 (n4 (n4 (l 3490073) (l 5167996997) (l 57349) (l 57349)) (n4 (l 1417261) (l 0xd8068032418c0c4) (l 57349) (l 57349)) (n4 (l 0x6e836c1aa09d) (l 14429642899) (l 57349) (l 57349)) (n4 (l 0xde06c035c18c096) (l 3342663) (l 57349) (l 57349))) (n4 (n4 (l 3547567) (l 1695919) (l 57349) (l 57349)) (n4 (l 0x6b02a00ac028) (l 0x5f010007d03a01b00b803c) (l 57349) (l 57349)) (n4 (l 14698127515) (l 0x8083f01f00c0) (l 57349) (l 57349)) (n4 (l 17181819102) (l 73733) (l 57349) (l 57349))) (n4 (n4 (l 0x6c832418a089) (l 3473761) (l 57349) (l 57349)) (n4 (l 66524816023577) (l 3522861) (l 57349) (l 57349)) (n4 (l 1761367) (l 0x6c8284132097) (l 57349) (l 57349)) (n4 (l 14967070927) (l 17249018049) (l 57349) (l 57349))) (n4 (n4 (l 0x8083e41b20b9) (l 14227947604) (l 57349) (l 57349)) (n4 (l 0x7303500cc054) (l 4362346527) (l 57349) (l 57349)) (l 0xdd06d035019809c) (l 57349))) (n4 (n4 (n4 (l 16711876792) (l 0x73832418e0c3) (l 57349) (l 57349)) (n4 (l 15503532199) (l 0x6c82e4132097) (l 57349) (l 57349)) (n4 (l 16040911023) (l 12416508055) (l 57349) (l 57349)) (l 1851602)) (n4 (n4 (l 0xc2051024810c084) (l 15906250925) (l 57349) (l 57349)) (n4 (l 10134659219) (l 1540266) (l 57349) (l 57349)) (n4 (l 0xe205502981480a3) (l 0x6d03381980cb) (l 57349) (l 57349)) (l 14698569875)) (n4 (n4 (l 5704933443) (l 0x7302d00cc034) (l 57349) (l 57349)) (n4 (l 13356277955) (l 0x7e830417a0b5) (l 57349) (l 57349)) (n4 (l 0x7e02d00f8034) (l 0x7e02a00f8028) (l 57349) (l 57349)) (l 14027448519)) (n4 (n4 (l 62129722712165) (l 1187973) (l 57349) (l 57349)) (n4 (l 0x6b02d00ac034) (l 368657) (l 57349) (l 57349)) (n4 (l 3342701) (l 17249050873) (l 57349) (l 57349)) (l 57349)))) (n4 (n4 (n4 (n4 (l 16711688377) (l 0xd00648318188088) (l 57349) (l 57349)) (n4 (l 0x50010004101e00e0060020) (l 10268893331) (l 57349) (l 57349)) (n4 (l 1122437) (l 0x5680f405e02e016c0a401a) (l 57349) (l 57349)) (n4 (l 12685025453) (l 3457393) (l 57349) (l 57349))) (n4 (n4 (l 5973385289) (l 0x6a832418a0c3) (l 57349) (l 57349)) (n4 (l 3440987) (l 3441021) (l 57349) (l 57349)) (n4 (l 811059) (l 0x5e010007903b01d00b0038) (l 57349) (l 57349)) (n4 (l 14698569923) (l 66524279021593) (l 57349) (l 57349))) (n4 (n4 (l 7584211053) (l 0x6d833c1960c3) (l 57349) (l 57349)) (n4 (l 0x5c82d4152099) (l 0xdc06c03541a40c4) (l 57349) (l 57349)) (n4 (l 3211529) (l 16040468655) (l 57349) (l 57349)) (n4 (l 917521) (l 66524279119897) (l 57349) (l 57349))) (n4 (n4 (l 11745452195) (l 0x4c00e003101700b0050010) (l 57349) (l 57349)) (n4 (l 0x7683941c60c5) (l 3391859) (l 57349) (l 57349)) (l 0x7382bc14e0a3) (l 57349))) (n4 (n4 (n4 (l 0x1b80bc0500274134094) (l 253969) (l 57349) (l 57349)) (n4 (l 6241869909) (l 679987) (l 57349) (l 57349)) (n4 (l 3211591) (l 0x73835c18e0c3) (l 57349) (l 57349)) (n4 (l 0x7202a00c8028) (l 14832771277) (l 57349) (l 57349))) (n4 (n4 (l 7315365933) (l 3227907) (l 57349) (l 57349)) (n4 (l 15435874321) (l 630813) (l 57349) (l 57349)) (n4 (l 1318945) (l 0x7c82e4152099) (l 57349) (l 57349)) (n4 (l 10201415704) (l 4765294659) (l 57349) (l 57349))) (n4 (n4 (l 31339638579221) (l 15906480325) (l 57349) (l 57349)) (n4 (l 0x27807c01e80d005801c) (l 15504007363) (l 57349) (l 57349)) (n4 (l 0x7c82e416a0a9) (l 5973401685) (l 57349) (l 57349)) (n4 (l 16711622837) (l 3178821) (l 57349) (l 57349))) (n4 (n4 (l 17248936159) (l 303109) (l 57349) (l 57349)) (n4 (l 3277077) (l 7584129065) (l 57349) (l 57349)) (l 56630687899719) (l 57349))) (n4 (n4 (n4 (l 0x7e03200f8048) (l 31339638497305) (l 57349) (l 57349)) (n4 (l 47830836387863) (l 16643981418) (l 57349) (l 57349)) (n4 (l 15301640197) (l 1220741) (l 57349) (l 57349)) (n4 (l 15301738596) (l 1712209) (l 57349) (l 57349))) (n4 (n4 (l 12685058221) (l 0x29406a0270130096042) (l 57349) (l 57349)) (n4 (l 0x2c008002f01600a0020) (l 8389369941) (l 57349) (l 57349)) (n4 (l 0x7e03580f8056) (l 1548349) (l 57349) (l 57349)) (n4 (l 1679505) (l 3375413) (l 57349) (l 57349))) (n4 (n4 (l 630801) (l 15369789603) (l 57349) (l 57349)) (n4 (l 11274616837) (l 3408241) (l 57349) (l 57349)) (n4 (l 1286289) (l 0xde06e036c19409a) (l 57349) (l 57349)) (n4 (l 0x7382a414e0a3) (l 0x6a02d00a8034) (l 57349) (l 57349))) (n4 (n4 (l 10537361555) (l 16040714439) (l 57349) (l 57349)) (n4 (l 10200743941) (l 0x7e83b01b80bc) (l 57349) (l 57349)) (l 1351717) (l 57349))) (n4 (n4 (n4 (l 0x5580ec05e02c015c0a4016) (l 35738221977629) (l 57349) (l 57349)) (n4 (l 3277117) (l 62129856897103) (l 57349) (l 57349)) (n4 (l 0xde06b834818c096) (l 70926889525313) (l 57349) (l 57349)) (l 14027432139)) (n4 (n4 (l 46731190542357) (l 3506539) (l 57349) (l 57349)) (n4 (l 0x7203200c8048) (l 13422362631) (l 57349) (l 57349)) (n4 (l 16912449553) (l 16912449642) (l 57349) (l 57349)) (l 14698586323)) (n4 (n4 (l 4228128799) (l 3244303) (l 57349) (l 57349)) (n4 (l 8120901705) (l 0x7c8304172099) (l 57349) (l 57349)) (n4 (l 7449600047) (l 3309873) (l 57349) (l 57349)) (l 0x5f010007d03d01d00d805c)) (n4 (n4 (l 1892455) (l 0x7e83741aa0cd) (l 57349) (l 57349)) (n4 (l 56630687948871) (l 15302008932) (l 57349) (l 57349)) (n4 (l 8120901717) (l 270353) (l 57349) (l 57349)) (l 57349)))) (n4 (n4 (n4 (n4 (l 0x60828413e099) (l 0xcc0560270120084) (l 57349) (l 57349)) (n4 (l 0xdc06c0354188094) (l 5704933395) (l 57349) (l 57349)) (n4 (l 0x5e82e416a095) (l 10805829787) (l 57349) (l 57349)) (n4 (l 0x22c01e00c005c024006) (l 68723839311925) (l 57349) (l 57349))) (n4 (n4 (l 11879686309) (l 0x6e835418a095) (l 57349) (l 57349)) (n4 (l 12416622745) (l 1597507) (l 57349) (l 57349)) (n4 (l 2751766537) (l 4228112407) (l 57349) (l 57349)) (n4 (l 15301689444) (l 0x5500e805802a8148088014) (l 57349) (l 57349))) (n4 (n4 (l 3473751) (l 0x6a82d4132095) (l 57349) (l 57349)) (n4 (l 0x1b80d806a8348188094) (l 8120901657) (l 57349) (l 57349)) (n4 (l 0x7302a00cc028) (l 0xb805802a414c0a4) (l 57349) (l 57349)) (n4 (l 0x73835c1920c7) (l 0xb80548298148088) (l 57349) (l 57349))) (n4 (n4 (l 99517145063587) (l 0x6d02a00b4028) (l 57349) (l 57349)) (n4 (l 0x7e02600f8018) (l 0x688338190090) (l 57349) (l 57349)) (l 0x10006082f01700a0) (l 57349))) (n4 (n4 (n4 (l 4093878293) (l 66526426882121) (l 57349) (l 57349)) (n4 (l 35737953542185) (l 29139004497941) (l 57349) (l 57349)) (n4 (l 8120901719) (l 0x7c02600f0018) (l 57349) (l 57349)) (n4 (l 0x7603941c40c4) (l 14362214486) (l 57349) (l 57349))) (n4 (n4 (l 3252619) (l 0x6b03500ac054) (l 57349) (l 57349)) (n4 (l 68723570810909) (l 12080021511) (l 57349) (l 57349)) (n4 (l 565253) (l 14362165334) (l 57349) (l 57349)) (n4 (l 0x7303680cc05a) (l 0x1d80dc06803341940c4) (l 57349) (l 57349))) (n4 (n4 (l 11879702699) (l 3309861) (l 57349) (l 57349)) (n4 (l 5436448837) (l 0x7c83641ae0d5) (l 57349) (l 57349)) (n4 (l 10201636888) (l 14966989007) (l 57349) (l 57349)) (n4 (l 0x4700b803c0100074034014) (l 15301910628) (l 57349) (l 57349))) (n4 (n4 (l 1089541) (l 52233044189259) (l 57349) (l 57349)) (n4 (l 7583965257) (l 1957999) (l 57349) (l 57349)) (l 663569) (l 57349))) (n4 (n4 (n4 (l 0x6082e4152099) (l 7315497035) (l 57349) (l 57349)) (n4 (l 0x7303000cc040) (l 0x4600b003800c8058028008) (l 57349) (l 57349)) (n4 (l 62129722712109) (l 0x8003f41d80dc) (l 57349) (l 57349)) (n4 (l 0xb805802a4148088) (l 48930482233367) (l 57349) (l 57349))) (n4 (n4 (l 917511) (l 12617859226) (l 57349) (l 57349)) (n4 (l 0x8003e41b00b8) (l 0x5500e805c02c01540a4014) (l 57349) (l 57349)) (n4 (l 48933703852103) (l 3539287) (l 57349) (l 57349)) (n4 (l 3211601) (l 14832345243) (l 57349) (l 57349))) (n4 (n4 (l 0xd906b0350190098) (l 14966595743) (l 57349) (l 57349)) (n4 (l 0x1f00c005c82d0150098) (l 237585) (l 57349) (l 57349)) (n4 (l 0xd806a8348188094) (l 11745468587) (l 57349) (l 57349)) (n4 (l 0x6a03000a8040) (l 7584211025) (l 57349) (l 57349))) (n4 (n4 (l 12885770304) (l 8389369885) (l 57349) (l 57349)) (n4 (l 12953559213) (l 12885991488) (l 57349) (l 57349)) (l 0x6703301960c2) (l 57349))) (n4 (n4 (n4 (l 3162395) (l 66526426882133) (l 57349) (l 57349)) (n4 (l 14027448523) (l 5973401673) (l 57349) (l 57349)) (n4 (l 0x1c40d206503181880c3) (l 1777753) (l 57349) (l 57349)) (l 0x7203680c805a)) (n4 (n4 (l 3539313) (l 0x7e83741b609d) (l 57349) (l 57349)) (n4 (l 0x4600b00380100064028008) (l 14227767313) (l 57349) (l 57349)) (n4 (l 0x6d02d00b4034) (l 0x4d00e803c01c00d4048014) (l 57349) (l 57349)) (l 3277079)) (n4 (n4 (l 15503515811) (l 0x7603941880a4) (l 57349) (l 57349)) (n4 (l 0xc005882b8158090) (l 14698143899) (l 57349) (l 57349)) (n4 (l 14430134467) (l 11275206696) (l 57349) (l 57349)) (l 0x6c835c192099)) (n4 (n4 (l 0x7203500c8054) (l 70926889590897) (l 57349) (l 57349)) (n4 (l 0x6e83641aa0c5) (l 70926889590849) (l 57349) (l 57349)) (n4 (l 3391869) (l 0x72835418a0c3) (l 57349) (l 57349)) (l 57349)))))) (l 57349) (l 57349) (l 57349))
set_option maxRecDepth 524288 in
private def pNeg : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92d96042abf8121642151e47916210a6f9cc85908527092d988955936b2aa6543882936b32ce642c8824b2ab26d6554ca8710526d6656f4a3d144e29865788abe938f2000a149f7b91dc10a2ec4c828385d2aee2089ddd1022509eeba099b884976d64aac824b534109ae12c825b9df2e862125db592ab2b8449b8b309615266e55349d19439272c4125af191ce20045a18ad714f72096d658a341337228641354273f5329da572c426bd9626d64118b8b90b01096ecdc89f10a42d66412d8a190456bf6212dd3712cd2d3648589d195ae29ee4ab4b93106c2df452acbb110772b4256f4a3d10392c5a502ca4190fe288455b8b3114ed28a4491c94d084c7d0c51e8a1191a728bc58b4424b8e024dc4b3499096b3287e4c18a2015e3239c5c8089f10496c5a4131825b45a29da55b8a8a11ca2108554842638022d0c508c8a9884b7ad85248b310849787e47e898312162b7a5a18a3d145e2b7c40bcbd114f92a28428cb4911572c864458a8f10495090fa18a3d154d2b5c4121a43084a733a50d0424bde221642121ca79162108ee6d8a2108467e344eec422be622bb64834a7c94d81088fc68b310843700451e8a1194881042e085b598842742c55acab7955125842105d2991c81080f9acbb28835700451e881aa83f732c4fe4831113b2336202dc5b950f2016a0f9c2e90b6107afbdcb17881f7b8e547c9b9883270045a18819283576c64cbc4183aad22f82099ef815fa1042fa5cb3108327734501440e3cb92eae403440cba962c6e52e840c3a87222420a1d43900d105ee0bd81431722bb645ec4143a7923064c6c4103db9241a4a88417bb2b227a4234b5f882772dc45e84113e0d2044a0adef194ae1072f888b83883a75c64a6841e3e9222ae590c41bbb6629502079db3101e6a7240dd80f353926cc40f1a66917a2c2640e941e381e6a724d9881cb03c5074e0e98d5883c7078c079a9c902b681447e880197672c9657e8a4710272b5020f1da1101e6a7240ad9b3103c6f16409da66902f680e497ca6d90032040c14c88192f325f45d18b09148e23345d3c9bb10186050a081e039020680e497ca6d90032ac655b897d151b22f45d3cb099019504efe2ca03902769b6400cbb391032038a09dfc5940720065d9c813b5a81078ed989c7103c66844079a9c93662064cc18810b01976ec46ac80c3f8a2a3c4061419381e6a72469c9a1138e2056cd9880197672b50497c80195f6204ed3b482992f32adc5d3cba313762e485698a8f1032504ee09ca4715fa23d22061c0c3746105ce97c801902e5070e68888396b9103ce0ad9b3101e6070d2a09c71086229a536c801976725f4558ca7695f6204ec5fc40e3afa2ac653b4afb15a8103ced9881c301e6056c0719b31019604cd20c92f90032ece45fc99915f62d2453b492f156e2b284e3881830356cd648b485b11ce25784dd8b4f154a206cfa88971960b106afc3c81828197032d20c81aa819706ad2a09c710306e1e406540f3b662070cd08815b36624be400cbb3901e606cd67c9bb1025603ed33441dbd1b2e9e20d9c0f31cd103ef20c8bf95f629da55b895e111b203ed52840cbef7245a2079c1ab17d268440ad9b3125f20065d9cb7b922d290645fcafb101629da5948ab71523203cc0519bb102e7ad64af040f3de32aa64a68a21954a1056f934815b36626844079b1f91cd205cc8b48ed101226ec5528aa99014503ce0ad9b31026603cd8fc8e6881e76845c289b314db200645f4a54138e205cc8b48ed170f220c4dd8b3f90146672554cb29154a2a96407940e381c66cc4065b2690366076d4e441bbf8b234e4e3881e3884299a20edc1db4cd2078c0eda669047210840dd41e3f8b21084e3841db8032ece469c8bf9027291c57e881d31ab2042cd0041d3c5d22bc20e5caf102168ba46ac41b381c6032d9349b314a8271c409982391ea206ca0e1e11917a106eee3881b388c2060a0d5fd394cd1068e6f8b7e8833771e439841939ab2062e4dc8d2083079b6400cbb3917f24624a40afb082f79244578414bf12207e20b9f7b902b7b1e54e440e3b6625545cbc80e30196906496ca66902b604ad4e4415bccd29b6400cbb391fa2056c8b48b692262c965168b1b14ed2c44558cb37102e61084e38918966b259e5488b0995d72052a0b9e669047205ae5e88163eb22d9a20adc23902a71da5b34414bd2d235620a1cd5913727f8209de419026799a4095c05917a102ee97c80190175048ed8c8bd08237f4e494ca8388227b1c49f4410b8a226b4437c9a99306280e45b49159376271c48b4b5511a421e459b492914ba28e44da8b17140f20ee51b4a3b16fa27142081e76945a2c96207dea994ae103cf10c8ee881d7a06559040e39a32036ed989c3081a7b2c58bc40cbde621ba418cb569152281a4e98a9e93dd1030f698b92081777da5d3c40b3db7241c2055d43940f1028f638acf94a61026f8c8a13956a27644b48b89179b1024f118a8b149b22242045d0e90f724e42041d0e96562d74203dd2b10c7281e2039f57946f101af3f4acf080c7dee52b8405bf23232c464cb8911021014fbdca6b0809718e55dc4043aca290455dc403bb8f25242019dc9948b247e2015dc794a51008f2dc801b8d720ae2009cf390d72d7a2005c003647285a48348f908007000cc2886b932b1000fa38b4b91171) (q (ReplayFast.packedGroup 6 0x1b4eea88bf91df2e202365f19156a11b0e9b48bf169721ae4c2046bbe8b20f6a359d71904b51aae23898708d475c64331469b806241645f88693f8f265e42cc83d28d17cb646784683a1624e25764826a8cf7d36520ca1a1390119cfe9ca5708cd79b84c584663c522096a055d07162f28e44da880aa8c1742c4d74860a8cb7ccc571c88588ca7cd44bc4ab788c97be65134b3508c872ee5e84463bc5623944a90a0e166a118cfa5c98d88c572c859bc45fba1623cc4d0c85fa8c4742c40f144838992120a30dca190335184ead888f91aa1182e728ba788c07b8040449aa96632a2822fdf5c103b117cfbd8a4194e2117af4b09d508bc7342482845dbd8a210ca2e9f1f90371172f5f495788b87c0c590c4513adf2144a2dddb313551112eee8ae51628100eefc8803a8847108c225ab308b67a4c488845abd7d2b1c4abc45a3c5720e04a68459b807287a40ec40f38032ece4079a9788b2787a4acc81d88ad715ad03085b950f239822c5ca196552c36404945838bf23da40c0457bbf2298622b9d39142f261a2099c13364b115af868a0d15a91016fd28b89900b5158e77c88d17431156f62892192041154e99898608a97006536c97d083c7078d6884543e9b2a7e4d48453b943263e2299d9990a65110e0f0844317910d4f618863156f288447988f1919f20d4a299edd919e10d4e0f0bcd906a66824db484028a574fe4b8c8fb88a47022452c451b8262bb649744513a13214c4654450b9a8244849f44503faa20b4581cae7087e7d3e41f944fbc4327fa2279d1996ba1136e26db4e965626562275e2590561138f76ca2e964710faf1e883ea89b72ba53389a7889a73ee487cad90899797453a8a1716b41130e47c9a31097112ef7f481b88427d36410944b384e212ca1bdcbf106f50eee27c83ba87d741641f544b3da320ee2255c9b10771110e41c8442894720e4628449b90729f42225c311089510ee188843a88670be42194493ba62ba62245f8912f91118f3b4846288d70ce4235445b8672116a229c33908a5120fa58856888f792c42b44473bce25142235ed390521118eb58829088b747c53484453f63273e2225cfb11a21110e388b91888775725c8c4433c5b2e462109c151042503ee7a880fa86d7cb641b5442be5e29962211f7d92321106f36cb4d0882782e4548440bdee2b1a2201ee312c31026e97c809a87f75be48f44083e4e2020a1bdce3106f50eee00883ba81874da40614143a6d2050a1f9ede95cf10faf7e4bc1887c7b7a5a3443db80225fc21e9c0111bf10f2e5f8a5188707c5641c140e3a6d2038a1e1c679202262621dde8e91bf10ecf93883ab95d28e621d1c2f904310e6f9acabb887276de41c5dd3154210e0fe1cb67128210dee8d8861086e740e4c1c436ba07207251784363a6e2104584c8bd114a247441b188717a729ac52b8991961d2d6c21b1f09914a226e4009435bede2af442584353f12298421a5fd191132e2e21a1dd694c31024e049936944610cee3e4a8b084770964fb4823a8667f244874ab9886576ae57f49f7084e715a4139b2188647b7c4110431b9a2261e47d8831137f10c4e0a8a6711b620c2eeecaa8944210c0f94889c885f7b80590c42abc4e20aaa179c2cb24210baf77cacf085c7352423c425bd3f2096a16df7b96fd10b4f888b8588487c7a4e8c8a190fd1098f6389490858733447d0b3508537976468842a38d728ba40c942b38472d9a210dfa5904369f22125c24b057695c2155ec7100750b2f9388ae93bb10a4edec99b885770aec125b1e954d208c4aacacf15772d9a4149a89909d26262149cb3144720a4ccdc42bbad72092ce8c9b592ab2b8454389bd959e266e59c48293ba32c7a5c5087e8849739c5534ad715e32092c14996690576cc44165b599055627c41599cd90546c5a52a0b26905366cc5218b1192472c5c5a48a7694ea22ae4bfc82c357e28fa40ec42b385560acd53482312ab297a5b349cb1513213a58f4816b84620d22151f43147a2af24ccc82a28537d0c51e8ba1929a23be520c859162d2bfa55e482a285570b2cad042c3e6b20aec159ab111ce20b0a165c29354d2b5c416589f105560a6c210a4316822c6a20c9dac14f910a6e15582cb13e2cc44125b43147a291e53d88b1171620a6a155c2932cd243e416589f11ce20acd58882bb16d2aa44155a2d14ed25fe40c99df16522a46558cad1169222ae414996691fa2bc64e8caa6943925344e58ab11552205ac5b8b1696cd2cd64774a4e90862076598cb35082d7ac44008b431153205ace484193d5220aad168a7692ff2b445a488ab9059627c4159ab1116d20a4cb348fd10576bc64738801168627465534a11903268724e4890f9396205af9ac8ee902d693a4d9881d885570b2c4f882b356222da4149966966220aec125801147a20aacad8a7c90d726b02155ede947a2ad85a5cb1f941f20aad7ec42cb8566ac445b482932cd2cc4415d824b05965fe53b4a2d104c6aa44e68ab616972090a131c2cb2ff29da516882b356222da414996691fa2cc4415d824b5e3239c487cb3995252ad842c8b1697162098a121e0f95fb237042c842639a72098d8b4a85948f2090a165c2b356222da598882bb1ce20b2ceec8ae924210b2e159af6156210b0e774af6085770acd588b3a117d20acd58880116862a32556082b38526) (ReplayFast.packedGroup 6 0xb1e415da0012a428b4531083c1124521ee4adb2990216bf6443d895b5092256d94cb94912b50aee085afd90576220c86442bb914620a4085afd912b61e44451a23090f7256c085afd9114655640c8b7f967d221ec12594c890f7042d7ecb7f912b6228c9e0810b5fb2dfe59f4887b6172b1640c88883114121ee085afd96ff2220cab4979912b6228c43da2310802e2c58b4b4e122628e04738913116d2a98559c89f166b20aed114487bb782220e451888367d266e2441c88312b626e443d9c210b22228ce8c927152e29ea5988824b12c625af9ccb59892c7258c36c8ee090f7042d7ec801147a21f2443d4963a1422ee4051488392b6042d7ec88a357d292a5118a1b90f92220a4adc10b5fb2228d3e4895b2ad28c053e4810b5fb234a42c893c96621256e0858bc08a67f4e42994953d79206e24a5f2d95071250e87c932892773f44e0096689267c7e4bec90f904964c82495ec7111a510ae508885947e210aa491da8137b2234a48dc24b43c108ae06d9b98915759a485888b163d2a9a4e8c96694e42c8642e8b0b11155042e115810a9227b44401499b91217b1c402496689207b2c42d848fb8022d0c584c9c9091e7ed6425c48eb8322f42239ddb313ba21ced8b4419380228f45734a8f10325238e0a8b33124a23ba246dc39158721444055dce901550a8e008a3d10545086f5b0821b0d7255a2469c8a33371232e998885891874fc5118809311773bc4cdc41dbcba22ee43c9463bf8b218ec72881da916766c47244893f5a2a342451c8a3143255a4449b59904471ae59884243c472a8e2451efd96622224da5cb598912782655349d1936b2092c449822b5fb2df452ac97793842228c2c89f91048684850e442438456bf6450c9211114616456f4a3d16fa274644499f914e42816598882430fe259a4125a09955024dc48589b592ef2c7e4111b1e954d2a7c4d40b3c911b20c2c16dab1086172ba40a8830a9157bc64b8cbd209147cc44115afd91432c0e4ab4488be6b24622449c24b4132b7a4008a3d104626d64449937158b2a864de8b3111116bf645d088a31922e2858b8af117902b5443e8aed94f91228e445afd9662241a4ab44893e622222d7ec88931832164244deb590595224edac85511116dea43a0488be62206e450c95695ea2d6a2111c23136b22fa4111ab110496c5e5c5c82434d61220ecdc99e9384121eeeac87d090e79d25b38b1a890b79744948891910b521ae1ac97910ad5218f2aca5d12522a2c5118891949b2216f14c856a90a753655e48f0084a76ba4129483bd8e220ea425e55938a1210eddc83b117624c6241decf958b120cf20890709057b2c4411d1b94d61206e9388731437217e43d54813e9b233a4a7485413512a282405c9197a11200e8cc9b7081571c6465445c3f5b2170a3a9c75301551fee3a99a288fe71d4d26047eb8ea6ec823f1c7533a511f6e3a98ea88b071d4c2c147d38ea606023e5c753289112ae3a984aa8f871d4c89047bb8ea656a23d9c7533001142e3a9850a8f571d4c6a047a38ea63b223cdc7535e811e4e3a9b7608f171d4dda447838ea6440203dc75300f515ae3a9a0788e97394520c874b31122fe42b5945971011def8a8b51903b11dce3a9bd008e973c44c5c97d08ea709c43a9af69602296c5248b8d1452229c5150adc100b21d2a3a9c7535ed2c0452d8877327421dcc3a9b9408ee71d4d414476be97212ca361c09910911cafa5c80808ea71d4c138872b5db2f3e23a9c0715ed2c0452d8875336321b0c04046bbea225c6590c475b92b2bba4d544763de32b3c2375caf951f246223a9c7535ed2c0452d886eb0ec61d6de9c8bd14b621aedd5047638e56f3e57b4a5b160223324cb0906909651d2e410874b61d22f423a5c8215962294535891190e951bae3758a710ea61c6fe9ca8388dd751c4395b5608d3715858a84753cb62c0457b4875b602296c57b4820158421cade7c87534da218657bc869b29f21825e9481c9402251c46d885094542e1e55acbaa90112a96437582708d37c0452d8af690402b084395bcf90ea69b4430caf790d369dc4728a41917a26cc4dccafb155927525150b7b9754233c52b8a3310af11d4f7b4a5b160221d4c38da6610402b0857bcb0290e56f3e57b4b0114b6281c5c3cac816a82bfa4a38b54948328ae41c09d511df209c23a9ef694b62c0443adc0810e56a2a238ddaf162b241643c49999162230440e8b5415032e32234df0114b62bda508c869b14e20805610871b5b82f4e45e8875b4cc28564038875361d295c23ade1196022bda52d8871b5b822945e9c8f810ea69ac49a446bb97a2f4e40188b796a729ac435d8a988ea78465808af694b621c6d6e08a517a7247452b8a6b10e9764653c0471be02296c57b4a1190402b08447c80710e36a0e234dc72b30511ccf1a897788e872944e188b7110911c8e5e88f4118622122395c27144421cac39186c314e2bda5808a5b132c21d0c3999b190d351ccf80887331e811d0f808a5b15ed22944d8caf513a411cef20c8e5137311cce88c80528e571c8c36180eb14e11c8e01893691bd22fc4b88a5f88e37f4e434d4713d9621602385f13115a235a2361ef694b62c04436184b28e074b459a846fbcfc2106a379eb6122c22842161ce5135d20b0d0d046ebe3b299c559c46e3f6a27ba236dddb13131))) (q (ReplayFast.packedGroup 6 0xe44288af396722c8642fd88b140d2692473083c92ad1236e48daae111b6216243dc87b462225cc9b888a30216bf6545897590436c5a55ac9d1963d2a9a40f5a0011062246ca0c890b6b32734410585e092170bcc950421b923674658f4aa6903d6a62248de46113e274658f4aa6903d6800417985910216bf64451823136b280e448d937157d23a85254892b716225cd118b1f9116259a58b497591fa2f16598897114922086c125a2d15a225204014890b6172b2c5e88888b0b61246e4f8891b4f929484becab5903068b45310893b3a32c7a553481eb400244c501c801147a2c26447d997966b25d644b1493bd6b274658f4aa6903d68004898818345a29885688802955926d64aac855140e2b844bec82f30b2280e56f4801147a28465e2c81a93822c5a59ac89b9129224ec7749df949d222ad490a21083075f64008a3d103068464e0889b9044655a20c1d1310f025e640c1491b9236ac44105c87b462225cc9b8ab592fb244c4e8cb1e954d207ad00098914072042d7ec88a30462a2c4c7ca8c10fe252c57449d1963d2a9a40f5a0012b6280e5284ab612f3259a4105956892e70bcc2c8810b5fb2228d0c042bbd7d2c2e202dd481559274658f4aa6903d680041c8ac390a22e9e4af0a8d941a2c34402d97d083d707ac15db599614207ad08c810b29810aee179859103d6846415d964083d707ad120420b85e61644451864892d7cd64499fd114ea107ae0f5b1f90212b1e4499b16883d707ac085afd905e616455f488a3708107ae0f5b59926e260c5028810b5fb2228d8f4aa693a3225acb34820b11126a0446c82a364b28b45564a2110fe288c43c8897285470bcc2c888a3428125ae0f5b59912d6d5444b9e7c945d2cc424b5d3716b3260c5028ab6145a2ab25688802921623f4417985910216bf656f4b43147a225ac4b9a6f10546b6024b9c10b5fb2228c484496beb324dc4c18a05156c2bf441c0810b5fb2c5a43c9a41912d507ae085afd905e616446949cd926e2a0e4940b4c117d259a58b4a4190f2625ad48c80891602042d7ec88a310f646a23c9c4e94de21e4a4b5c8a363d2a9a4e8c82a32081220e778ac7129410bce908b31105e6220d588896b049607aa179f31112d608c4dac97116f720bcc4518e6910520bccb3888a336b222eca50488395d221ea179f31112d6228c085afd931f208c4dac971105e659a58f49d1911061fa4451b7b905b639a46c899b891070bccb348883484208c4dac88a30216bf64c7c971144626c24a58a9716f7266e4fd88e689107042d7ecb3110c524f253e44953dca2254a179d6710216bf64451823136b254e4179956931f25c4444189736f72064c73480610af125ceb38953905e655a4451810b5fb288c4441897348426c224b9c8a33a323a64a58a7a952e1220e4b5b3108327228c085afd9446266e44519d1933d2cfa53d49c212962a5c2469d00157710bcf81cb3108547c7a55349d190545082e4519b2885475c641519a809237246c4f84963ecc23ba2151c8a32a01256e274bd0883b7076c5e8487b90f64dc40a8ab5912b60a8cb3489636b3244c5988820b54b20bca105c10b5fb20225d5486b90fe28ba4ab486294f91258e4ad820b12c50a8e151b59912b6258c94ca5e10216bf644ad88a348010a8e4b182a36621258e4ad887b26e205455ac810b5fb2b7a51e889f12832258c469aa590112f324a1488d332d2342515c838131625c2552c808912c627c4a0c895b4b3221ec9b8815156b2042d7ec88a363d2a9a4e8c81934de27e044518a4083270aed3e489f126e2228d7c448d392c627c4a0c895b10f64dc40a8ab592ab2042d7ec88a363d2a9a4e8c9dd90782ace4eb8a4e93502cd64469ac4166b250640a8ab590216bf6445197d90266b302469c10b5fb2228d194496393e250644ad887b26e205455ac810b5fb2228d8f4aa693a328464464a11913e2042d7ec801147a2a10515c838154b2022508c89f10216bf64451b1e954d2746415da7c96f62c5a4630b4d95142f445a60a5d10b229bc4cdcb50135025c64135b31092b721ec9b8815156b2d0c51e8b1e954d27465000895b4232258c46989296952234e4b1a1193a32c7a5534a00110f64dc40a8ab595bd2d0c51e8b5992fb2f164e68b16913e22524469aa590112b8040c9ada091a773444f8913110f64d024b1dd1963d2a9a5000801147a23304e8cb1e954d2800443db44092b774658f4aa69400221ec9b8815156b2256dacc896311a675c414c881940c2c5a4441aa590f825a844f8b87909725d65c2482990216bf644518f88910721eca5448d392b6d6644b1887b26e2234c768b4d91105258ee8cb1e954d2800443d9d8091a7256dacc9d1963d2a9a5000887b26e205455ac88a359c2256dacc9d1963d2a9a5000887b26e205455ac88a35c02234cb34a1a15142eaa58b4bd110fe2de84b34810b5fb2228c09048d3ba32c7a5534a00110f64dc40a8ab591146a184a9c8883cd92256e43d93712fb244c4e8cb1e954d280040a8ab590216bf644518ec090f7bd8443d4923eff2c2e243dc10b5fb221edacc824b1246256c8509669110655a5c988d290b225b64469810b5fb234a42c8866162d22344e8cb1e954d20aecf30492390f6d6644ad86610576228da3042bb8216c10243dea6963d274645b49131110655a4bcc887b62d2) (q (ReplayFast.packedGroup 6 0x51e517488b88787c4e452883c352a2aa640b59db12a32c3855dc43c394a295c5678911966720a0c174929123620f0c7a04abbc5d251e2559e1d110b12aae37dacf087a77045e3c827907a52a8faa89ee0950729cd89c8a6b15062a2d7a44a9bd7e275c4549fac11dd12a2e648acd90f852a0e539b1395262f1043f94a73af323f44a888a6b14e6cba44f9adc9143249c549887a294f70344740b0b894e7bfc5478adc916722865aa8822294d737c48dc816a94c7272c5044a5baf323f4453c8a5117a27004ca8a8592a22a4c42fc87d368510f6e2cc83da94a70144d8c89ba9497b3e413149fb94a2cda43d94a4394868e44da889fa94871b843f58a2a947787c47bc856a94678ba459c4a2bc13271451b493d11447bd6450de699482215aa509c5b162f2282f34c87ea9407aba465449fbc13215ac3f5922893e7d2e5c7c49ebd8e20c84a88ac7133d2cfa4160a099541217e4d24927174829ea44e1b8f90132d2e4a8cadc923627d82021c0430ad5214f358a571326264644ed491b9236214a42dc91b10b5218e48d88628ea7246c3a947fb92361fea3f9c91b0fe51fae48d87ea8fc7246c3f147db92361f6a2c1c91b0b05278e48d9be093b7246d24449d39236bea24e5c91b78511e6e48d879a8f17246c3c5478392361e0a4e1c91b681101ee48d807a9377246c78049b39236a8822b5c91b0ad526ae48d87d34912bea4df087ab6f91268e48d91390ce215aa261c81957e2130a4cdcc9159b202024c9f7d14ab202024c5c91b4e11260e48daea092f7246c4bda7e952a292224bdc91b4fd2a544df0bc290101064e48d879b2e21088e48d8791568288c526c885a90d7246c43548ab9236816549c81c91e01258f99c88fbcd621bece18493be67295c20c1d13171a23e42445e7f95ff24ba2105e9f92711016e48dabe92f4263e5118a40907323ac42b5463ba0727442371fb31646272e437141abde326cc51989aa91f711aaf4989270879752c435583ca91b70164528466ba16219aceec46f39132b8422fdf53120d227a20b5c91b49121fca191cf390e7796e44bca6a105a1200e15c88034b710a8e4e890696bf100ae7088e9175f1244e495915153e2ede5c6cae10925727e4cec83e292e7038c8a8a9f176f250e5708421b9236ed0237dd1190fa7246c3e9424b92369fa5e149be149121dca119fac104650d4e7e496e906a50c2f938830a8cf733a433d4603b5d2180a099d83102650b0e67482c28847df64211458b8c36162a179c8312f011d6ed74875a8ab7cf242ad410b9236d32243dc91b39c11e8ee8087a28d87d044361490becd270c404c8ac910911e8e48da4895f526f843d148a3833226e50b447d3b7c21f4a0f5e8c138a1246e48d9d1963d2a9a40f5a001114673447a8b5991216c5a2451c8a36b3221ed588b7b91236042d7ec887b5622228daccb311452274658f4aa6903d6800417985911a524dc4485b1691ca2092c37da8390b626c659aca7c923124cc4a40821a9147246ce8cb1e954d207ad00082f30b22042d7ec88a312e64dc4750a4a91256c7e445896691fa2244d880497392368144e8cb1e954d207ad000a0390df6d0c51e897d912e600ad46c881964b28b45688afd1290200a4280b31105464625e888e5162d21cecb34832302d660e594c85fa82d7228d8f4aa693a326cc54dc932935022944cdc94b16a010c8e17985915bd2d0c51e883235e211cee48d9d1963d2a9a40f5a00105e61645a18a3d10e7677e56f8402be622246ce8cb1e954d207ad000a0390df60bcc2c888a3054612e4a40a2d162021ae4b34a2e92ad200ad3e442a3e6b225cc151b1e966b205aa151d1b1577125cee8cb1e954d207ad00086fb00228f44118897366220a8c970b3595772626524c87d10bf78ba53e442a3ba32c7a553481eb4002246c15198e91a12bf441c0ad1100528b45564810b5fb2228d118b3110fe25f65028a03951b22065d3ca2111ca253a41e888d941a26a0444496693372d4042fd86f311b6aae593ca7888df7246ce8cb1e954d207ad00082f30b22042d7ec88a32eb288c43f8abe966224dc51488ce912e61bed46c881913321ec40d5b5992fb218ed8688132835774658f4aa6903d68004674891b4522242c0d5b1694f923b44998805b04370944c304973ba32c7a553481eb4002042d7ec82f30b22228d118abe926e233a43f8b0912902132516882a36b32242d8b48ed11ca26ca5d3c42a3ba32c7a553481eb4002042d7ec82f30b22228d118abe926e233a448db31145225f6588082a364b11bee085afd905e6164445197594462afa49b887f1123674658f4aa6903d68005a4486fb6b3218ec7e882a3854659a237ddd1963d2a9a40f5a001123633a4bac890b0356c5a53e48ed14832394402dafb124f22fe231ddd1963d2a9a40f5a0010216bf64179859111465d65118abe926e233a448db31145221fc4becb25945a2ab243d49d1963d2a9a40f5a0010216bf64179859111465d65118abe926e233a448db31145225f6592ca2d155921fc446c9a81111259a4858ba794332228c085afd92eb288c43f89d1963d2a9a40f5a00105e616455f4937119d2246d988a2912fb2c965168aac90c762364d40a0d15a2263a4684802958721444cdcb5010de217ed66488592b124cc437d45fb8de2a2e4e8cb1e954d207ad0008f311236) (ReplayFast.packedGroup 6 0x328daf44cd3f0f20eaa465f4e90ef2232d2f84ccb90d6c1246014cc391723ce55cc8c9b061532ef25089e29967314c5e84bcb97c62f2a2a1c54365d2096517c4cab99363ce2651eb594ad1326f5acb81899272dcc4b0a7591c91322eca8816a8fa71f4c0b5a0e89907d0443e14c7b81b215aa639c6fb41d131ae98c80d13a723a02631c1b10d22154cebc4c1398269cc44389ae961f1304e609a2f92b2206c22a5c54b38e1082e79ca2f904166a4262dcc8935512e6e5cd98d898a72ee43e14c4ba0224a42621e3511d0130ee9f48bb90a1530cee188a5144921f0a3f9c9db0fe61f4ce184b73d5322dca615f2e92a22c0e5c7c4c2385720b2cdb84c1be1e24a4453c852898278ac50fc981091173e451488d509817302c4458f9163b23542605cff1683271a52b44c0390d6c3c25f5ca8917d6a7c2079c0f31eb12fee358897917e7c0e49744b8b97160ae25f5ce814b921eea5f1f8d128324ba25edcc594ea12f4ed2c9bb90f752f2f2b4a2911fe12d0f2d0818310e2d06539890b116852f0ed2c9bb90f952eee26da398976702253504babcaa2e1e4df44ba382b2b9a5c0c4b9ba66295425c9c4db0b92cf643dca568971796e581cb79097073045178b3b121112dae56d8b6b4e612defaf490b171f12dcf778949096d72b6cc644b63d6b21fe25add4d925212d4e45c96d913d10cce1999a79642261425a1cf9152b22d0c4384b4b9696d36593481b096978be476898109687ad641854b3b9616b6420c1c1834ad29245a0c4b3393d65e82595c91954712c8e56da04096371e44e7894b89627826450c93e94a6208444594a7be9e26f643edb1790fd690e448caa4914f5104fe54a2113ed2f342421ca190da71f24049464b8fe218a24f9c9eb60d23802131d4914a623da4d28816a8787038d02c4a338556e4853f4a95102d50ace159b05895b72b6c7e8b8f9078628ca4e5ca1900b52b6e56d8aab94c62bcf4a88a730db2092c085e93138622b0cd204a73cd62298d4a891b90495298e1d0acf178422b8d5048aeb14c62a0e3d99c3095b75e6445c979907862aea069c0d30b6210643f543c3af323f441e18adb2a223ce44f58a8314e69fa54a8aa9902161382539ca831fa25e641e18adb1e7227aca888a7363822bcd1e4a2710852524529897b16272042c55594e095e75e6456db39911712a0ebcc8adb1fa25444541897915e6272d1b04af3af322b6c7e8951107863ce4579826295075e6456d8fd12a220f0c79c8a8315e627cc325826384c689c452dc8b90857ce651e4464baf320f0c56d8f3915e606447e889eb2a2229cd2dca7e95532272c8e88c492f320b4520ca05158f2f1647e895111032192d48c905152121f0468492e110b25d6575c87d134d226ccfd4464baf323f44a88aa9935f2bc6520ca05158f2f1644f598911032afc522494d116b239c50d8864b085652059a892e17a226ac452db0b88857094442c87191171192fe2c979915b2e8c4ce08c016bb2192ca40825110b28744215464bf8b2a9e47e889eb2f324345d18881957e2cd4432592e17a22682585c8f1114b7dfe4c2849f3cca22b6cbcc8fd12a220f0c79c8a8305a229cd2dc901957e275c5c0c913170f224eced44af3af322b6c7e883c31e7266c45794a83bba2c70594cba0113952b6e7e88adb150628656e48fd113e52a0e1e18adb1fa28be4579c9eb33710f0e7e88a7307863ee4bcca5b915e62c2fbc8b39905710f0e1e1a1191992cd041e1d7991fa20f0ca888b0b36627744bd882d145622a0c52db81911729fe4728a2b12f320a655f8ab5956f2022552c82cb57312a0e72888190532afc54a8aa990216360252dd7991fa25444ee882d136625e6441089791ca28ac47e8951110320a655f8b7e15f62ab24a40b90974f2cd445a488d90fe2cd64bac800335f221055dca5f91112c744bb04b0b9fa25e641e195111616296c0c88329089227853f48a8294b75e641e18b0b1fa254442a8901968925e641e1a3a11fa25e641e195113752274d4d88a6296175e641e18b0b47423f44bcc83c32a220ca452d8fd12f320f0ca88ba393b92624414c874922820b4584ca2b112f2814520c88b90da639c446c884335f11b4e728b9091322ab24590923937321b4c209930910d1296e4eda51115052c2e7e897992a220a64afcb6e927d24764531b280878726e4e188fd107862bcc4dc8afb161646e452d9b3132a21264c088a8b52e286e416085c163e239451588fd10532afc5bf089f35f62b72556487c91e412c2e4dc83c31fa22bcc9388a19160727cd6e44afb9be2f522579c9b938f2692456143c39fa22b6d974b39971f12b6e56d89b95ac20f0d0244aebe1b21eaa571d7b114d52b6e4dc8ac2950727854a889da9587b584e1899a114d62a2cdc487c294e729cc56197b108429fa480c893b2f622f45aa89c314fd2b3c45418ad3cfd25ec4618aa0946e2298c8ecbc1109552b0e7e897992a22cd2459c8fd115850f0e2fc8c9113c6098252dc9d313b6278c1604a7394e6296cbcc9c310786502549887d371810f0e5398bd16aa270c42108a5b2f323f441e1af1915a60b44a88897952a2aa643e999a895a7a4c43e9a95115972ce4561e2e971f10f0e5398bd16aa270c421083c352626d043e943c3a03224ec541ecf122323d0524c828294e7296cbcc901914e62a0d44483c36aa2)))) (q (q (ReplayFast.packedGroup 6 0x4ba45e582ca9b273e4c3ed8bcb1f261f6c1548fb354b23eec6c98ca32b71364e6c98edb1f261f6c1548d931f66a9647dd8f7370f2ad64774843152021a6d7a88f9a9ee73dcd2b4469b8d36ddc2791f8790aa5364e6c98fbb1f66a9647c987db05720aa4adca2911947ad646114d939f263ecd52c8fbb1b26c0e43ed8ca34ad28085938b4e89b273eec6748fb354b2a4641f88f931b265ea43ed8ce91e46182c4c88b210246ad6548084314041182e6748f230fb6624471c860b5e32094c7389b1914a227ec544a4816fa21eca791c7db7aa239e46699ad88c17d364305bd511cf2ad6460485e97431182e129a0d10c1642c5a6c8f2319d28c2520c8f511ca2e4c43159989417249a43818bf91c16122c17185c28e07bec4cc894810052170c0f08443179262e43818a288917e4c5c408e0b10d25164fe883c960a2122d6a495f125a21c2c2054d938fb62ca44a581591b262fa5c3c89214b213ece7dd8f9301123ecc5f989690d62ec043a8825356b21f6c7f84e0bf102382c0f04fb39f66b805c988fbb1f261f6c7d1af510ca26c644fd8bd10372356c0d58d7a9f473e4c3ed8fb352123eec7d1af516072d6e40ac8b29024739e5be09b3102453e8e7d98f931f760225c98b4d94d42bd447d18ed37602ddc27d1c7db5c026c644fd8bd13662356cd54af191af51a6fd808b909f673eec7c987db05723ecd2b4808905729a85ea8bb011da53ecf700b93121623ecd96c8b290a862d4c34d4fb3cad20225350bd509f773ce5af48f531f263ce4ebcb5e94522f564c88abf937621f6c154a8911f763ecd0a8aab95ea2c0e43489a9116523e8c0d88f5148322acd0e885eb4ef2c66405545eb8bd63022559f87945222164128a9914c420b4c60481195c313ece3ed9d795122e1e5148af5160721a44d488fa3165206c47a8a4191f668ae4cb483811a122acc5ac49fbb3726c644fd4fc3c52242658ccba1952c230227dde89115d29ce27d9ccd34e711f6fbdc87db1f57602450d4fa3e3f2f2245a5462be9b2df043159aa89f273e4c7d1985132b2c4247c5ef5131b13e8e7d18f929f07022548487c10e953e8e7d1906962122d8f76c94789f47dee445c966113a2d7e27c9cf9337d296e483482b89f273e4dc0c85c920d295a27c9cbcb2182c1c47c98fa35b9295445b199592162d365c3c84db34f23025938830b54b2084ccac9a7964e2334ca18a2b911520e04b80ae0130a2e4c4f78915906663e0c964a83142a262e47c54fa3a1823e4c5e58fa32a2225e465588b970f299c559caa5901121b0439d8db176028f227d1d0691796e3e49748fa354b28d25a744fa381121b053508db11f37f545d8089e89f273ce43fc90696bd13e2fc98b2190b36d4227c1d95934f2136d81c8f7b813613ca7b9ef516b713daf94cba009ec701643e94f5b93b6274c4f1b3289ea7466539c4f4bb7920f8a7a1f031079209ca79dd4193af13cce454847a9e5733a4ce0958934129f84798b3514e3223e420d4f2399d253a5868ab789e3753a55bc474b99d21d2a1e5c3cb7901334f8ec8cd28c1733a43054873af2221ca3a5cf510e9500cf0f8a3a88cd705443354e23b7b2388a1a9ee3106a537cf9508df287970dec1e5468384b21a0a6e5f4f11b95334f9388cd2821746e408541abe3f206aa125e9510495204f868881282672b6c0994bd397a600ca665ebd11995210e74c88429e272b6d5544d63c132358a785cadb47c12c8ec188b2293e754e44f941938732064a2c1e9310b053c0e56d95209df72b6c3c04ef395b6c9626f1f4f11bc5348f0288d228d9784e43654eeba562e2e26e1df914a62370ca484ee398321ac2755ceab05713b4e7698edbcfe2c0e5afc4ed393d2bd445c84ecba56263e2431e6f110c53b0f37880929d7722c5caca9389d6726655bc4e8b9d1622e2755e29112d13a8f6e4aed916713a6edf4aed90ca13a4ed488ce96f21120e241a2109d176565a9889e89d074a656c44df38f561eec6f94e7b98623d042d44e73e0726a4270dc9db1c3539aea5887b29c2738ec7094e63b2a270c2335eb590cd5396e5b5b2489ca79064d6c4e4baa224665c7c4dcb9b96378a721e75946a247e43dd4e3bd6d230c43f444f3e42213ca719c7e959e138ae2558d7bb77235ea711fc3113461d8270dc9e313a6bf826c1c8991b05384fc089b3883e7d3c40f94e0bc8522f22701ec7904d137ee4bc9cd14b7137ce1f182b09897312c4d149fbb4b26ee44fd4debeaf2aee26f1dbd958b1312e1ac8c4a9bb71eecbbc4da3dbf2d4846d14dd38ff6bd626e5e4e1716229226e1f1396dd21eaa6dde8590f8536cf8fca5a145c298a26c1dbd92172360a6d5ca3b6cd1368e4d192009b372265a9083594472306a6c9c15956b26a426c5edf913c5360e4d1b0b89af788e4544b5216cd245444d1a1913622b8426b9dbd91346c2e4220ac58806700cc3dd4ce39ef23404671498b93b6262a6b1c9e11ac535af22c89d28de7af443794d03afb2340a6b1d1d91ab7df452ac87c29aa769644e9a6809a972cc5a904d439df26a4269de2910ef134cf2b4acb932b134ae51da3789a4792449744073c82201ca68ddcb16a42268a689d6512a31342e94c92909a073764d484cfbf1a212ca679fd39500133ae4d489e29977324465d965913c5338eb2893b88757c9c4574ac610755176e2ed829a99b7) (q (ReplayFast.packedGroup 6 0x88c47ed82e31c46a30480189c35801142e68d9d397022102c1519bd9702274e5270ac59303243c428589831eb6bfc470d450b8f9603023e9e95967329642151c2a35fd21f4cdec9d610a166d046f9dbd9574237cd12cb2a10f560bca6f9dbd958b219c46f983e34372a4e2285dbd90fa67584151afe91cd274e5c0886d913560b6d11c8d1b6602b162151c2a30fa6aa64525b0d91ed2b3e4dec9d615742142a7eddd3970223f6a7f1c6710d020b8a299c6996f910a8edec87d33ac20a8cd8c9cd90a6628649448fe317e514ce15185334b826f643e99d613372b364340a1a90ce274e5c08a9e10f961fca299dcd900a21f4c5b187390346cea441187f296c76f646f1ac595912346c6bd42a3b7b21f4c64982a287a726e41e942a3b37232445e899811f171b0d7d04c93b33206e23e9dbd90fa6aa646498dc33542bc047c582a316c5324e3e9aa991496b3e4dec99b93362324a3e9c7d30a66bfa40dcabe914a696247f545338fa66f6429980510f668964cdc8a3963a2bac42bd4a838d8670c2299c4bb0fa51ece5c487d35fd26f643d9ac889c27c0e5c0c47d38fa6384dbdc853337b22a0d11c8d7b6cd274e468d8e8b660287023e9d58137b20c6cd8c87d359e209ec71d884917a11f4ee9cb8113dc21f4a3d9dbd939b266e4ba085a95d621ecc558872323a2400c625a9f0a00774e5c0889d29ff7276c4e9b2a09fe7e3259d8923154313faedecafe95502afa402d867121520f8d49c4c73dfd2af02709ce133a7295c2709ce134d621e246394fe3eff26c22379c80b46f131ce61886fb0491068ee9c81a28a6714cc7e9bd3910a6b6a246dc83111b514ce2999d390ce514ce2998fd37a7219cc02caa994d625b846394fd3fa72cea27ede7a905c5024e0499b095182af44a5041438286ada5c08adf9675219cdbdc8fe16cd25464a84a4990b51050e7c981431fb63f4c0c8a2390de6b6a5b349d3910a61fcdbdc998139b200827edcc91541217e453592709fa73e4c7e99d390fe646e43e5a93159b249c20a1cf937a7219cc4118bebba721fca205cc9113c646e420542dba3721f2d9e046f39f26f0842749bb944722a244ed91511be2244416d86f298c7318daf44fd39f263f4d04cacd9143212cc3d5b2a10f961eec70d8c1966522fac0a1a05971b20f8a7e9cbf31202f0844e94cab94328264e3c9f9119564fa40dc8fcbd82226ea0d5ddb15b51090e638add11a552defc7c8b7b6431330e66185c88a37146d2a846f38de6b844c4ca19104853e8faacb9510f06286cb28aa3897e71ecc3d5a9708c17274c4f1860a881749c4b2ca499418226aa5f5ca8953e22fac3d5b2a10e1724ad02c42e3d2e21bec39848d391a6282cc7c4ecb9d964ce43f598f95eb2844450d4ecbeab258a5d5c8eca9c878d457809151447227ec721448b8d862f42705db193dc1012e435804b2e211c0fbe8a5590f9527efbe8a5590f75094e19d8bd28fb7332d2b04bd397a615c43dd48d391a688c22bddc3112e71b0ca8c49139bd615aa745d9b91506df4511ca9e12ef2d4847454b73f94263e4958856a9507bc04cdcb7d11ab62a0a745fd194bd13e4e7c9aef155323a2cfc88b736dd295c5bdc89131af6182d78089730af53e2e7c599588af77e44465ab29137615ea745ce8b1f26bbc578087db553266e46bd8d636fa21eaa091c3992e21182e3d587c323b13e6ebd8816a9db73b6cd488ed15ce13b6e12c88d10361224f96c900885e7bc45c888d9907c50c6e76988b905f751e45a9d3c94791330f2b4873bddb2d6e23a5ced10e9532afc889bd14a912ecf2c884694be12d8e5b188b883b7bd65d7c8a1a9dc74ba4771a5509b37b74450d40cbb1f2bd64cb88a1a8db78fe43c187eb4c72a2c2465c0513801236e3948ee89c27cea43f94f939f26f4e4709a5714d6274e437d88da96b71e445ad4e538ef2394c4654f8b9f1661427c9cf9339b229452a086db2962032c6cd81da8db73e4d2a09cd914a21b6c5d984cb1e822ee461888491b37b2440dc46db9f2653652408f9317662a8c36d98991c62366a36de5412a321b0c5948e8b9d161b6c60c85fb8bf68f2236dd85160722f62715f8111c55332fe8c88992e212ece7c99cd914a295045d9b7d14ab2356c629a23919961b6ca8c4bb39f2673644318bb29ce73ce4739b5e89f6721ad1d4856a97677364cdc928917a269643e14fbba9b2088a7c9cf931f768be58f88fb90fb64d6597c8ce971f230ac669bb0154b22eccc084fbb9f263eec7d989794b7233a43edb81919565065c3cab991242a96515c808907021cec45c8cc35df2ec05678a3c95e32096a661cfb31f263eec4bca5b90fb6e065c3c9419195633a5a6c8ad921a2e8c4858ab991986334d9388ae954b250c515c821301120b4c1c094e90e76ec051e4970104d63be470ca1510156b862651fb0105a13ece7d98ca325d246643bc4ca39f66bbe4b548f931f661f6c154aef972623eec6c98ca30572e1e55acb4d92162b3c578c867b7aa2d3a5d80892116a60bed52c4ca3a3326dc55acb4d92162328c044a6a144c20c6cb7cb7d908b217aa18df9311946b805d10a9d944a2bbe418d876303b10c6fc3c831b5e725c0593c923920a29884684889305e5328f77ca91954b20bccbb887637431364f2b4919967b13ece7dd8f931f66a9646c9896919d21f6c7f8ab590ef2) (ReplayFast.packedGroup 6 0x260fc089d395532bc6428589830db246e437d99311f562dad2d08b3b1ce6388c5fd8ba339a270c46158efb3662316a7d5c00b1f56aee24c1c9831c46020e1f98a5a80e71e0ce588072978757441648bc2930774e554c89830322b6a53d49db16f91260e3e586aa9fb71a6481c87d09b072b847794ddbb7520b820f9f47906f661c253df6716cd1346fe98b5f8854799c415c4b9bb2b28244c6c8b9b30c29542285c50b0546346c5f4818314f607ca025ce3b59e1346e68d850b0096376d5f48d8313063f6a425e6f11095260fa7889829bb7012c68d82a31bb6a56591c808300f6142a041d7c10106002a6edcd1b0546376c3998ff91886002a399c50b49728964dec873353e101eedecb4f1560201ea715d0110611376e1518d1b0096376c00547338e66b3c26eddbd9784266e4648acd91bb6b3c47158df11c36ae843b54ddbb7b2d3c4ef0a9f143824ac46ed404b9a36142c025abe91ff6d3c47edcfdb0a16afa4decacf13372390c3f48d7b0e053feedec931915124ce498040838546d0647c89bd97842b3c577c8df11316b7e498c91511ce258e416596c10105268f6fcb5208097012da7889a31a36142c1519bd91ff689647fc8c43337295c451caeb1667259445b94c438a166f65e10acf1188637c48a88d8b1be53fee025b4f10ce2268c68d850b05463fec6d1acf1171295c471d8b63667289c451d88491082aee4e1886412ca23d026d1cd1b1b453fee0258d1b0a166f65c5895791ff613ad67887e94eb232e549c44eb9a36b3c488c84889ff7142dc58b4f10ce2268c1519bd959e237c41f18ffb5bf2cea48a891a16672c2c42758d2b147601e4d38a8e93921012e68d850b37b2a7c498cadf959e28d4462186fb0096292463ca2711505012edec8d1b2632b7e5678a9f146a21bec621850b7162012a6d5f2716ba25b045dd4ffbf842270c4f18ffb0561346e68d8dab37b21bcdc08850b57d28704e9c87f31bc71c0ccdc49838fd67782115d9314d611bce6d5850b57d29384dec97a17162292578086f35f413c0e15cbd5125d23c0de2ca4195fa2140411546f38a1636ad5f486f33b6293844c18bb93861260e6d5850b57d25822379eda90de536ae28582a31b56260c7c8b2391bc636cc67589a35db2002c0cc91b90d3240446e4a8816f9133ae6758db39bc60a8c6d589835da2c8e47c8a95922e2a72554caf190a1636cd900b0f9133639c44d1b4f11272d065280a2b90702e864a688fe950d2144a4cdcde31b560a8cdeca1c113360a8c005499b933666e26f1c2a31b56a56591c8f910f7243a44c1850b5b22dfc46f187f1197639c44d1b4f16832c9c4eecaed90016a9640cc91b90606372434ca0316f925d654404cbb9bc633af550850b497289641518dab6602e044e9ca9e1267202042b58ceb42e232ec0054de39a360a8c6d5a9591306378c48982a31f22d06477582a364721ee46e580330a153bae15183ca806700cc9804dcbe4e243a56d4a9e14472c064b1cb6695b62cd6445494316801378e15189830a166f646f1bac91b96e2c406880731dd6bd64405ada91772baa26d5f8113a7236ac80189db13c61dac70d4dab854636ac489d1b90015012e2448c788de76f6562ca4e17162292437941f3e9e207cd8bc85b100968a65c5c4dab9a3636aa4b1f0b122113ece34c82db192249c21adc2b969726fa26d5f8113a721fcc6d5835b10d6aee5abc8fb286b70a8d54c9bd90a16ac041adb8113a7292e50e096e10842258a121d9b90f97b36464887ca9b5736ac1218a3b4752244a121c2430a1692e55e8bd1937b209ec6b94dab85460d6c1e5f3394d61090e1adb8113a72142c151a6b16672090c1e59779147636aa1e5f33957a20f2c65d87cb0e5788e56d4872b6cd1090edeca2594372b36488891f93b62090a1adc35b0a1677857ac8a1b48229a6525c8d731eb6eb24274ada918a6baa21adea990a166f641ad834b1ad6ac04141a6a90d86baa26b5f8113a72142c7ad804b2ef2286c6d5e9e119d61f2a025dbd949724ac46e580d09eb7064512c8d731b9601ca7a1f0511e850fce35cae6913d101eedecb4f153e24c6499c807b59e20a0c6218a497591142e151850b07e63d6c4d186710096d3c46bd8f7959e2aee46d588410fd25944a4ca7590f768624005404b85463d6da78804a9eb7142c7ad9bd907e6a7c498c8a895bf235ac6cd89e346a2b3c27f5c7eb0ad6bd650b8a8b080f734c403daf588f571becc988b73ba82aee27addbd907e6a7c519c8e812632ae8499c8f5b0e062dca025f33907e695c2671ea5979923bca1f9cd1b07e5222e62c822287e73d6dc089d390a160fcc445aaa16ff28da5980a9e1267215ac6cdbcb113c619652ac8ce35162aee4025a5609b3712cd994b03932c10fce7ad83f355320a8cdecaf011b36aa85bfca9e1096602059ccb3289b376f65270ac593032b5a487887eb1b36076c3e58c715f413d6e151850b0015222e1519c289a47348c4454e2389223e4581ca1688e57d6455c0450b8a16aa646d14d53e7322f627f1cc19647112af66c8c910955366e3f5af591b36076a285dbd90a164aa47f1bc2143529705d848d529fc7142c1519d397022aa84205888105c6b36450c8fe353c212cc395afe08a17142c6d1fc2159e237c46d187f29fb76f64954450bba72e044205850b702274e41518a197942))) (q (ReplayFast.packedGroup 6 0x2fa4285900309663e4c0d1887b13b63f4c5e549db93b6274c4f18cfb043521ee5f488228967400c0c18beaa0072fac5f4850b6752400c7c981a31046276c4e989e309668a447b1887aa0072fac80188213a722fa5358882b04561fa2801cd2317d520afc089d3917d620ac801898b13b6278d24884b297d7142c0a18bea92772b4d6b04beb97d624ec4c1bc410016bbc5678a35101c52fae49daef117d6260d5d0860b31c124ee49d89a30a16c1c46fd8b6b42d2d0654aca73110e26c847c88b430136226d4189431115241a47bd493b927637ec4c1acf11c76268c6bd874317d61fa400589fb08561ae41f9bc5117a6cda5afc4abb8d7295a2215c9fb117210ac5e9b369157537ee49d8beb130695c56788df10fe6b7e4b44afa10bf275027bdf27160722ba47bd493b9276268e4c1882113462fac4c18dfb42d2b3c47198f9146a2bd4581c800b03321244071825341321b6a6fdcdfb25d2e3e46fd89a31a96ada445c850b17d6d7a52d08c1b0572c405168aac978a20fcc721b5f89a97260c5f58e329bf7268c6fd86b92a2137ee2858beb1346260d6788e3b1836968435c8dfa81c766e407191509bf72fac4c1acf10fd2142c79c8dfb60c28b455648d4a98370ba4141a6a9267288e5c048c1b49325ca26a5c50b1e7260c59cca2e900168f246a5947881c788e44fd4e43801660c45f589831c66352f678a35104a639c43c1bca91a961fc472142539512d5644fd825326721faa4d1c9831042268a7d1d8c11372a80400089c295f726e457d49a39306142d2d08beb59e2bbe46f8a5710fe6b7e44d1a6a96cd254657d08783143603a580c91b1493232455048fa32632eae45289b3132a23dc4e28a1191af2038daf48f910572f5447288f0281c76244e2096394b42354cb3880e3116203cd4e4917165a221c54ac8d516472b64587c87b91f0635c532040f395b63bcd168ad115fa2ab24a4080290a02c544079ab912e628be58f8adc91f721d2cc084d1b89c63e4468d995889c7138c31981989fc7354c7c899595fe227a26a9cd531fc612425f5c50b028630c519c898317d695c43d5acf097d72fac49dc9831275038e071892b078618ed49c4d53e972354a04df41952b2c9c4438b2d122e26c84a9c8f9101362d0c44d8ae942a2aae4a1881c3115231a436584f28e078464f704bc38d724ba25f5cbeb4672260c5e1a1691f22002d67899315b521c0d81caf5109223b2c0cc4bc397d68ce44c18bc359e264c56d4870308160fcc35cbc511d96d7e2205c8b967328ba51e48ecb28f12f0e5f5800a878724ac1e14ecb8db63b2a5f5fc211307260dc088bea9307142c4c18bc31f26f4e44114bc39306aa6578c850b60e22f0c5b5840b42d208ac04de9596832c9c4d9088714e6296847c88b4315d2226d81caa592862b804454b08109e641a47ec809a8817aa642058bc301b5102f54c8bc316d6142d2d089834ca2bb4578c840b2ce20b6c3958c9b38b20de5a748cdb4ad222e4005bc516bf22c6dd4c923945a24f8584094d17432c1847ecb2b92aa2070c21180b955b20fea58dd8312162ab25310b1e151422485e88b35907a22c6c0114c9b99360dce35cab98993760c435ca2e97032326ca3c889b54b28ae4044ae0179920e0545093e160c25345e88b3193662846496c837305a11cae4c1822bd9621da4115abb885b7142c009440b9786020a2d9ee69117110ae35c842a9787aa648dc8bc34e62e3e5a5cadc945d21b2434c8b389787142c4c1882b3642208dc089d395e322f0c2d9a9591f22d064574b27156b2776515c838104b61244205872b05b516ce5e185b360c28464cc045b395b62f0c2858983105646e554ca5a15e32b444014b081116201042d982db0356df222d9e5a1364216cc3e9b4e88b67bf441c08adb5a2200a5168a621559246e42d9ab590d820b2c7d545b395b6b444014b081116295a40ac8c190b9228642d94bc38a16260c438b5e906c62def174869099c77344671a5a89307142c0a189828487bb652a84983f022260c1218b7b1786002ccdc88531325036ea8886b971f12dee121898316f622e5e288aa36bf12dee35ca2e9154651e2429e2395b529aa599c88528487260c8dca6b11786cce5354a2390485260e285aa994b42bc644c1967116f62dac06da9c922e2a5647c8ad914e6235450b4887119d242c5908906900e62ba55ac8cd364e219ac7e1830b54b289a4c5cae010b86110a039e1691f22bd440cc800b5532142c5e188711aa29cc56c88b6b5e32d0640398c6b2072c3e43159b311bb531af54caf013a7231ac2b8b7d101963d2c3f5a0592672258c0684c6bd5324424040a23953c231ac38540dbd5322dec285af190016036daf4b8f925d20ae5880ad110052378a06dc50b5e32aa645bd800b1786004c01186b92a2225e5880ad110052036c9f04de3a7c22f0c06dc0db3b62b6a46f14b7ba372260c285aa994b42bc65358b33900e62dec311a9591f22138c7c8b2390f72142c4388d515b22cb448b8a9c9237259c40cc8fb30d3288e56d4a9e16cd2c0641dd837b2c72cd640f98fdb4232c3e47c1a41907e2a4646b88b5910b270e53204b7b97864aa2311cadb2372260c285aa994b42e044e9caf1906b6102c16dada93b62df24458862371f24ba45bd8c896201188e56db4b90ff2b7252a8862362013eae4f48b6116f5) (q (ReplayFast.packedGroup 6 0x3ba496cb35907b50a2e87c8adb27010f6ee4883db51d2aee21edc3db14a11e0f248b5f883a7276c5e849fb93f606c25bdcb7b03a660c4674ad9136420ba40e9983119d22ded6c8878361e24a4453cba296cd1026ea10a3d88f072dece20878312e266e45bd81d330626c84674ad913882026de18a6f10f060a2c174b6690fd61d643b987910332262c2e89ca15ea285a23c1c1d3306233a45bdad913642710404da6f1786277843c18e9376f20a2c4c9b1c90fc2b3c24c9cb7b03a660c4674ad9138826c844c999b885170ba436c884105153a4e5bd9b2103a660c4674a6a95b21264fe1882e94de2264db34b4115772384f754989896f762045bd82a96f72384c5398b7b03a633a44c582a96f72384d2dcb03904823a4a709c1d319d22dec2958fb91c2609a4d7482a917d6dee49fca83911b2318c828805912d23aadea04c6383a633a45bd82a96f72a0e463180591d55318e68481d319d22dec29582a917d64fe446c8fb91c2609a4d748c635c02a464a68a41901d625a2631c1d319d22dec29582a96f72318c3288fb91c2609a4d74898b57e26aa4d988c1b12d24cc4c30b35905b6208d50480e320e114ae5f5852a98c759845bdb7b90551384e5bd82a96f720a225bdcb7b5c522dec7098fbbb9b24a02709ea4103a6054473cabf126b26ba408d8ff1179690645f5ac1910f65c6548c81bbdc0206ecd544b7b97d6b2845f481d3548205440ac8b7b26b2abc44c5abf158324204359a9195c023f4a341d7190d052def52081d302a205645bd8e128d2753643c899790d2661641844e139316074c0a88e1296f7046c0e9aa4102a2254c4d9888b16f6d6e2445ca1929b21e455a0997947721a4a5bdc1d302a2a9040ac93c913151a4e3c886929177a1646ad88bb0ee5262e0e98151306233a47c882b9548295a24f1c9e35eb1074e0e9898b6bd2074c5bd81d32032710450c8c812a821e4535480091116e8a20e9f5e910e2074c7dd82a96f7229cc7dd82a910e2dee40e990c114322fac395a571618282a4259472bb282bc027ddc1d310e2a904db08a191f761a44395ae2927926a42395c87154826d840e98a191f764aa439589bb18c63b0e50c863b2bf23b0cfc8861b38f237c41794c63d4828be45a58c6366b2736458df66974529d4264dc8b131811cae60d887083a721c40e986916bd2bd4479c42dbef72036f2b8a6b11c76102ec8c84b283a7074cc404ecb9bf6906537c8b5883a75985bdc9b190552ca2411180a898c706c4ebca41951223cec6318f9917d60e041a8908103a51b2e108b0e90fe5070e74c8c91225139ae74c84e91cd6a2c231dfc112bf21dca435e09910d641e550c94392af10dae0e4903917060dac0c8a80956d29c8417943c3bed29344fb88c1933f124ae0a1b2e0847727a411d99588f576504eb04dfbc52237ea319c2b904d23aac4b4b7911bf73be46fd474ba7321dca7c1c3835c11082f70080895712150ccf0820a90b72865c10a8b149b2216a2e9fd1120f2174d5bc40f3b3d2cfa43b981c09f374fa47cd94909e07c8a5398b0f9187212421e9ec712551354f45898f978628da42b54ea394321cef86082e28a3732247794c1bfa72ac8240de02152823c8a6a5c4ab0e6222c4d648d4b02f6206c0cd87a3183612645e8a54100b20145358851b17d62fa5bdcb2410b461cec74d8ea31c8688659348d529c87824457deed96ee13a6ecfcaed94cf1354fa8897190122354d52ca2b90f82b8041c0b21929a2906474da0916ee2e1e4261473b8e7617226a9cb4317563ba22d1e4d171f20ae5ea8a56964d25c6520ca2190122168d2d444ab9a96b3642558a191836354c57d8e4283472fad268871b50724ba45f4b7b948322e4c0d1a56895f777044dc8afb363206e41e9aab106d226ca721cd531a96b3642558a19183632440bdacf14d62390c39c8bd16822be82721c1b914a658826a9cd4b59b212ac50c8c1b0fe65a0424c89b95aa29ac45e8817b0e72294c1794c1b9836354c27189b915f65a043f94c1b9f226565e988c1b6bf21fcc4dc96809837f4c57f8b5f915f627a26a5e3391862f08408584b28db7a5453f49c790a661fca129cbeb2bd11aefc9886ba97a7cd64a10a2b95f811f8ea1c87e288576c652f84f539ea6d7a24fdcdb15ce11d0ed44ab78917722ecc7c4d7bd9f271e41558f7bac420bca04dc2e920e216c58b087ea9687e34565ca671078137ef20c88d13aa1268f380a2108c17cf2589440e38fd60cc534c834893072364fb4ba08931760c40094f9b9ba2c3a41714bf3b182c3644dc8a191752a804cd08bf35412e4a47cd49e3a872c3c4c54a2792e71274e5f594688f77988556480913ed2bf04eeca21105b203e505899c1420228a476c8bc92f721eece30920907a2274c4f190208f77ab24fb4a211416202444708db1262219a5bc089d3d5928845058a26113a668224d5c0913722ed45a40b42154628d62049ec71214255e51b4a8708b17caa586c861b1432162ca5886d101251f2e44ca8708957324425587cb0f7626aa115cbeb571120aec08bd4163e13d8e4a8b0797191086e50db66899f7e36504caa8093c7a705628866893a76884c5c86692a913f4e0dd932893b7c3a4259487bd1224d6560c88d903a5068e2d183c089672fad0e45003c9a24ca5c7c42c39ea2e1e527882c28a175b040d04beb97d6) (ReplayFast.packedGroup 6 0x46644bc4f539ea63ce211dc8d90475372e48989e89a7746647a99fe91a761a0d97c4eebb0a269e48cc995892278f248cca5909b27364dc0c43b3cff20eca65dc2397661144fbf8a0313462aca5afc499b96d26a6501c8ff14aa236cc4b44253ae32094a1f1ebe95fd29865c889db907c50a4e14981429b6736cc675c79b472233aa615e559185533ae3cdbc3161e21e6de189de90fd689e467549e3906636cc3cdb4f12ed2f0c44f1b0f119d771453e08c2a9b67290cef08c038fd68ec485c8c0362911bcf63c8adb2e324ca598cb3e083d7af451d881ea9d476284efc9a511d465242541e2e9057134af26887bb2e920ae2749f87916f6c76434daf5107663a4c348469bdea297c2749ea590d7202257a88e9303327e2581c869a89d7bd452684a3bece23fea5b1cbb324c1368f2c889e963b20eca4b9c97311f5362ec8c89da9be750e434048db930630423e1c7c338611cee259bc2096e72dcc9f4949134a2236c39d4b73c132af8431d487390e66fc45e8b1a91ff7b124641b2208ed728640c14e1bdfd2afa5c88a61957620f8a621dcd90e6717e4528407b8b0670c262dc55116f670225c1ee511705218f544a5a88d07236434143e3d7d23d2c1f1a1814bf2af457104cfbcc32e444edc8f4b07c633ed0c042238446ca244318c2befa21dca5d1eec906010fef4b08dfa872707841c983fa93577da4048b059646226acf7488f146b1290e521a6f11d8539cf66c8c9118a52cef138805a8bb799056d881693b32176a7edcf1926f288420f9cec33371060e0a8898892c72fac4b1420b96f6082a2f5d4190bd5012fe5c804a99c72da46714f43f2623d0a119cb7b04653b4e769818283c72b6c0f146d39d321b4a44dc1511135188e31190e0987718ec61d4dc38c76370a669c83119a53b0f9f48ec28ee7c5c43b94fb38eb21dca311ead10ee5378f89c8772930743c43b94bb3e3921dca215c7710ee53b0ecf487729237f0e43b9496bd3321dca395c019216215445bd92f974f1356e4298bd12282356ccdc485390a62f42161e5113bf264e2429c63b78222fac7444a9b8c16d3a27e5c8d9244100ef974b9314791130e0b585a29da72fa57708bca92975c6477c86b316b28865e2447bb82d6f5422d1cbcb0b464ba20f1d0b143f2078d8304a8bae322a2a45dc8bb17a11aef77c83da82d75605d8089e92d92b945c7c816b1f26934445c96d963f21aedd4cb9314ee21eec4a58ed28f772fa5bdc87ba9707774402883eb2282254c5c14a8b97d693420b5c05102d51eefaf48b7b49a295a510c9c5906f22bc556487bb33c105ae528a93117a2a164ca88a6b02d62a2c66dc9410e61236e5cc8a8a95c72b8c0cd4aeb80a27744575bc010c752bae028ae5130421c848a08aeb0501208e56d8f91104622e5c98b8f93f22236c66dac290571236e56d8f915bc22fad2688adb1f22dee52b4a2197a724ba45f488231172e4c5c7cac713f22aca5afc88193ae2b0a40dc82b942320145c3ca02111b6a964cb4bd110f823424abc84c357d22e6a411c82315b6b4a47c8482395b63e44411afe9097600ec6bd8fcb7241208fafc8adb1f222fad26888196bd2208dc7c8c1b25d200ec0e4bd516f622a6d65082b910a60b0cd18a5690e56656254df8f917d69344b8cb5e911b2f54520cb1f915b63e445f4b7b90e72168ca68a569523248e4044a62119c225ac54d403b95b63e4460d92e917d639a40dcac2917d2dee402885a290472b6c7c89f911046336c1208cab03720ae5bdc803b12363b0c5c94cdb95b63e4440cb5e919b6dee5e9ca56925d2a405ea88adb76023e4266dcadb04823e42411cadb1f227e447348adb1f22d7a5bdcbd39104695a4974aa590112336d350842a99b72b6c7c88beb49a22fa5bdc8cdb7a724ba4411a2b907022ecc15c9cd915b64a047c84bb395b63e45af4b8f92e32d364a68a4190857ec05ea8482395b63e44eb88b7b17d2dee52b48cdb3bb1032ee3c8cab349218ec01d4ddbb632376a01dc03b0335376e560a44104f2f202385cbeb13021c2c6ed80cb5a52208a065c9816f72cf2406598910856a0e2065c9815482cf24db880eb0ef2032cd6c8f516f721c2c218a5f10e5669e4d188bb3130639a57f4a73881972605bdc8ddb679264a44a580ca904799e4395aed933f11cae211b7b9548220cc50c872b3612208c07187e28e17dee44b1483394261e6c198883292c795c535899191c761fa447d99315772546534cb4115131032f2c893c94be127ee76d8b7b721288444fda0909bb793459e4b4e88c57a5857e04c6bbaf2e4243a84fc3cad23fc473c8dfb02b119af81cbd5085170ae41459be89f573ead39c4073b6324a024c9c97905a26be445c8f3913268f243e988d900e51b4f2ac86d280e76a246fd4853c9a2f5444c182b89257a8a4495b7b914253eaed6c9fe92e926dc23e9c2d135f2d6052dc41ab9e72068539c4423ef7229ca501d8d114050bcec28b9315b913aaf2dcb9311f71318e424911909d23d024c9daf93ed23ce2749e6793ed21a424c5ea710ee51f0e24c87c29f3763e43f1c7e362f100eefc89c79007664647cd4ae3bf220904e3c86d915c664e21edfd394d610a2e60cb7908f071e0c328bc596ee22b8508c8beb380299e459c971921f2194501c828b07b6d6e5658882123c2102d35843dbd4b2a46510c809129a2))))) (q (q (q (ReplayFast.packedGroup 6 0x372ee2c8c3bdf725fa42acb4515af283641a086bb187537ce2f5a6317a2268e5bec9c1952122fe5928b7b136621084b4c4c3be5e25be570ca3110f728204f7845eb8996cb455e4b4c10b17f2649e49c5889978ba4e2c43c3c9a2bf05af4428ba2e2a7257404edb8e96c2e25c9f93112f1352e5f08ad88e372faca78465bc4b223acabc476b8a6240c5d0c43139d8689c5864b1892af290244dd87730ad61c22351d8f979425c422f9ca4319d691e585c4f8b9486afa4675b0b9185642e43f599489f9791a47e547a3c202562421c843363221b8a645d98119162f42355c9832af1364eff4a4f14e713aefd54b4d90fe2e86475db08089f71a84c2446bb8d76b4a427d473bc67230c439d46bb89f61aed77cbb011376364d358acf10d5632443d189db4672364c7c547a3b8622f456a887391ef51aaf77c92710d561e8c2fca0a88a87ec0473cb2690d522ded448908110f619ed48c90512b720224684a8a17a22a6a59ac85536692d6e26b9efe91396afa4761a9488957a7e44a546bbddf2014c27d8d930d7612ad694822b17d635cc5e5908116f6150c3bcb1f10d623fc4129825b52c20b2a2a1d0810a861c2c2f986a34e727fa59ecb2f906261acc3b59a788d4742049e48691167299e5adc889b52c21a8a2f9e5913522cba4fb8815911368ae41c0bd791ec112ae5f586bb1b2613ec6b9aef90e1656056948053179612ad2c886b157b2b4c5e4cae7165d22e44fb8815902d2c9a520c93316f625c65a888ae94432534491c90514c422384684a6b960b2c8c42f9865b09a24ae450144ab89f656056948d7309561c6c9e4b770895735cc35d93c902611c6e4688d731df2bbe427dad2917d6364c385a29148321c6d2f88b394cf25c645aca9192472b80531084ab17d699e5a8897190e6222c590cabf10b06014dadc458395d29d8238dd3c91ae5364e6c980590e36364e27d8d930b06bbe46a592a88b071c2c27d8d9364c2160c804a83903727e445f5b7b9172635cc76d828b63f242045bd83c30ff23064d4843c39a8632441e1ab797a22b4a42654edb96f62e4c8408eda8b0713ed77c873124e2b3c53f485829a9782643989fb10371364e6c984fb5df273646a58a190b1649c276dcd431db60f0c4fd4d439796ab24044923954b277647e14edb9db6a2440d89d791a8690642f54d4b89f6bbe46a54d939b2613ed77c9c49185228646488c3b6f9271e46f98c5315e6028a6f9ec7159f242846f995789877324450cac7159f2b544a488c3b04964284abc8699287226ec6bd8ba09b272bac27deef909f6014c6c944fbddf213ec1ed8dca89f735cc8ccb8d117d613ed77c870b07b63bac36d9ad92b021c2d77c8d7307b600cdc688beb09f63bac40191990db66b647498d3b1652964269deef91ae60f6c0198beb1dd6200c74991990e16e34427d86db35b2224c69d4eebddf235cc1ed919917d63bacd6cabc912a6324c0dc8d3b03929642775eef91ae60f6c0198beb233213ed3b88eeb1bf696447a98763dfd2b0a27a9e41971a2bbe47a98ed10ec65342775eef907b635cc5f584fb23328944d6ca9195c0248e53109fe916863bac019870b71a2334c401869b5f22de64470808902e207a54ec8fd365f221ac5bd8f533ed23b444718ce144220d04ce0a46902962d05918b19113553f4ed6c8beb3fd2c9a5c988fd28d37e344385a6b966b22d6c34d4dcb806635cdc688beb09f61c2d5cc9af915d2372c16885a34832544593497196a22534491ca62111c2102535c4dcb9ae600cdc688beb09f6bbe43858dcb4b5232ad15cb2d90702392c48981c92072382d6788bd10d963dea725cd7317d66be55ccb8d109f61acc8048e4a9b9735cd5cc8ae917d66be427d870b1006af244a98c930372544411981c92e328ae46e583810cc532afd80831a8b4700cc6b98ae923322fac27d870b0b46224c1688cab29b2c984940823307f6372a655c89305a235cc5f59af971a232aa2d1c8cb1ae64664a3c803371a22fac27d870b05a2168ce6c881b1005168e0dc9f91063513ee27da21923326be2669e5a919a613ea655e21917d635cd77c870b4ee232ac36d8ae90b46200c4b4a4190c6648e531082cb04660f4cd7046338c665344fc89c790336bc6504c94908b4735cc385a2190db6bbe441882cb54b28ae4cb4808907023424ba485a33af201ec3b185628b473d442d146dbb6e21de52d48f510db532ae6b9870b63f23b444688cab64c201ed08c9b710ef296a436de2b932d20e0468485a29957bbe4d488f53033671e504c8cab0db6524203de7715df201ec401b79105561b6c405407b9ae6466441882cb32d2342403d45a3ddf2e1e520c88593872b3c578cb3d080f7c9846b9aef900f66c640198f2328f135cf77c870b0f762fad26880534ad288646b982b90b460f6c5f192e9483296a552ca2b9060602241c0a6a16bd2c98567cac713632294d67899b95e320bc4a6882a111a2e5644f4a61907c61fc45c9851332b1168f77c805317d605ac1ed85a29ae72fad268870b5df2d3a4029a56944321eec08d8be325d29065614b1f91ae6e3e4b8cb51129a248e531088e16462c165a4c823908c29ae26b9ec295df2b3c5198a54090d7c98567cac71185221ad67c8c2b2af22145878480b937635ea03ddc4959f2b1c4eb08de30c4601ec9f4476b8ed648e2019d2e90ef2) (q (ReplayFast.packedGroup 6 0x98cb9882e315c645c456d90f940a2146c325410b9372ca6452845ab85c62b8c2d5917084c70b8c571917104c628c42d5cd390b55098e6a590d10bd6c1a58e0810b04c50b8e57191711a960ea2569cae3715139ae735a9708c3771e450c861b1be2a5c456982e28bd717acb988d4b1556434262dcae3673245c25b9dc793bf22dca2f5d53932222b8c8b88adb43f26e85140afd10bd6c184571917149220de22f5cae322e2352c8688b094232352c8688ae322e22f845e88a5103e217e5d2c8a311916072fd848dba95c782e57188ae32e62072c01485eb322242c5a6c8c5a8bd7072c0148ae32e6282e57188beb3601072e0e583e90a3217ad5ec8beb02361802325e0b926521c6a0e5c1cb322266446a590d10bd6af64571973116a282e5a6c914903966444cc885eb0a91072ecc885eb57b22b8c2d045eb86f217ac571973116a282e57188beb29e2d444b8ca9f9752211e59bc81cb164230649e48eb903e2192c3309dc155f228c41f48f5151c117ae5f985ea98b7ea44b8c871a97e70de49e481f11a9643445f98fa314612fceb388ae34ee212a457197313222abc4b388bf307d2316c2f5ceb918320de262de77132222b8cb988c5b55f24a643104bf3ace29dc44d98ae32e6264455788d4b21a299445f98eb918b6abe444585ea98b742c46a590d116a282e4728a97918b604a25f9e77115c65cc4c88aaf1216259c45a8a0b91b62316c3444ae386f22b8c0f88bf300e6af625f9cbf318323ae2571cbf35db23ae25f9cd4b21a22fcc0f88a1915c6104f5ec93c906f1192e6a590d116a2b8c41bc93c91df207c432587988bd70de49e481f09a97352cb9885eb082673222d5cb514172b1e5028a41907123bca209c5eb08263ae483483788827104c6a59731112628c4495a79116a282e45f5bd3929e20de41f480914432906412daaf940423d4552ca2b90112a4241c097492a6223a46fd99117a22c7e42d5abd884b753646ad4d4bc172b8c5c988beb29e2d4442f5971931e2ea65700a6215232352c5f4b7b97a729e441bc83e90122886412daf514042af640f8aaf9165231cc518a2893221352e2f59661082707c57a883788bd745c435c83789107382531c879a81d79565be886aa8d1763e400542638496098a4e9c9d30d1603ac9ec8883572217ad06cb4515f725fa56bc85590826c0246a5b2d11b96a145bec96f960e202446b9a21967a2c9a548c92393b420225310bc9935422dec6b0468bcc6203ac9ec8883572217ad06cb4515f725fa56bc85590826c0246a5b2d11b96a145bec89d3581103ae4e980eb1106ae442f5a0d968a2bee4bf4ad790ab2104d8048d4b65a21a2d318b7b95bc2c9a5e4c8ba307351a2e6a5b2d101d666646e5a8516f721a2a075cd4b65a203ac6a5b2d11f26a9059f84f93cca2352d96884131f2651a55fc9c5941b2d1457dc97e95af2156580488835722e4c42f58dcb50a25be52cc8c3b1ca298c596c8d7369b23d84341a9197932b8042dd836a9877352d96884131f2651a4441ab8957f22ded5c885eb2df22365a6c87431ec1220e6a5b2d11b96a144d8c8d4b65a2c98444196990bd6104c6a5b2d11b96a1455fc8f9328d2236461dbc9904b23bacda49ef1523248e4495a2089877352d0844eebc1b2d1457dc97e95af21564209b3209107352d9688dcb1e1117ae6a5b2d10bd64f644419c588827352d9688dcb67013a8e31d9c791d45216f138abe901e69022685cceb61728da43fdb0f087375c64cc44d4b9a96372d428a3c11a965a65028839b67e280e46858dcb50a268e5bec8ef310b6bf44c74af191ae68e2242dcd0b6fb25be44608ef28737372d428b5512fd2d14506c85595af2bee41cd9ef10f22216d80486b938b10e6ebf4b45141b215656bcafb90736ad226b9d71913a5132faa882228737372d1604d0b9b96a14508c8d4b2d3234e4e68a63167e2342d8fc90f91bb25f655c8bc9957f23fcc6d04d0b9a965a65028a11915b6df64b7c89d320c2aea46a5dc591b96a14435c8d4a9fe7082433c8ec28897b1c4cccb1c1089695e47f94dcbc1b2d1457dc97e95af215646e5b0095ea271622c5e25958b1372f7dc855941b2d144bf4ad791b96162c685839b14325d659789a392df27164265b2d152e234646b9abf915c6306dd80ab912d3298c44e9b7b145223d84824439bb8f271641cd841345d2cb42209ebf916f671655c8b2f16fb25be435d8beb13a62364b8cb4d94dd2a46529c808905a6104c3f8853b4622306c775ae18873771646858a1965e25be55f48a2179428c440c984cb65a21aed6f084bb5fd2aa045f4a11910f23b0d70cac99236270659f887c10736a082685cd0b0996cb42685cd0b27b2716461d8883c52203ae07596989877342c9ec9c5917d651a461db4390702bb64f788a197042a2c4441ab912e3266258fcb12091078ec450c88836f720902441c8833371342e685b3f15f725fa42acb4515af283641a08a010e1617ac418afb92fd21565a28ad7941b20d0597896f938b21aed70cad594c42bb642c19ef128d228641494dcb90c2bb64e2c45ebf1a27162685c4cb65a2342c2f5a5d161e2846494cb3592d32e0a54c882d31b9517ae265b2d11a1617ad3188df363f23a0ce2c8c3b07f23424b4cb7b10406e0a2685dc5971a24f646858eebc5225a62685edb91a1537ce265b2d11be6) (ReplayFast.packedGroup 6 0x380c0598b7b03322f6c248a7f142d2326e95482239d8655825edc0b31c0606644f987a116f6afa45ed8f915ea24aa50b44e1bdea23e42701cb7b1c06386ca6c82229c37380c4f99dc117c62dec330883104d225a45f593f94432386c7dcb2691935386e5bd8c43d9f2aca264dcb7b0cc209a520ca3e957e23ee429594d152326a85700b7910602c86464da5b89a67cba49e4b8f89c072dec701afe913e60c6c50c88311a662dec62181f29c0727cc4188e03585234ce328b79127920ae2701c1b910622ded5f48e031a6696e470d944113762c2cd3888789a6720c470186515ea20ae24f9c0b3683227cdc0c8d3356523dca1a1ebe90732e3641a18e089a6702cda0c89f370322ded7f48159607295a24f9c0b368322dec4f985c901c2bfa40ac8c191a6527ce059b4195a5227ca6e5cec32551070eeac81c293e72dedadc89f35fd21a8e0ac93c94ad127ce0dcb5b913e628645bda569279205655f4a18128826c2458588790d46332cde4895b34e29862585ca19032686024f9cb7b4ad227cdadc93c902b2354f7f48e0293e71e455e094d90c529e652e84e0396f6afa45ed95791856016a059c0b316d26a642e48b7b2032bc24265b5b945d295a25edcb7b4132492476140b3816680e480c963916f62f6c87c8dd91c06f304114b79119d627ca701cb7b13d6c7e501cabe92f4255e43cd8ceb4f82380c7dc8d5313052f6e059a03916f62f6c4f58c031f722c2d13889cb0045354fb74a188961780e40598c031615284eef48a1298072dec6018d5316f633ac6e54c0396f633ac6014bdb816640645bd953917b633ac7c58c0398062dec67580e917e53e2e5bd8a4319d63e2c3b0a3690ff6372e5f9845097b702cc5ed80b316f61facb1ca3e91b965c655f885f35c02c864458a18940720ae45bd80233bd22864541b39952e21945bc89d590e960aea2f9c0b316f617cc4cd8a0b0fd677a420c890294172dec2f9899b0ed22dec2f99489133517ce0598b7b0be6282c6a9c7fb46d28ec46a94a0b8be6282c0598bdbc0722dec15cb39917b5282e50580b28be7372c2f98e7140a2a464b8c80b340722ded7ac87eb17e60ae59ccb79113c6b5a4134a41916b280e43f58bf305723be5bc88a7b13c72ded5f4a6514072406585c82bb10f23b0c328b8b15ea235e4399a5b897e71fac5bd8a4321722fca2f9e0515232372cb8c80b3407258e45bd94d174329065cac85f304d233ac8c087fb13c517cf028a9192e32e865cac94d125b229651f48a6960b208e501c85f318f69044505a91916f61e6c15c86636f22afa40ed4c7bc072a46502894d125b217cdd0cb95916f631ec19882b90cc62f6fbc88a21004531ee3cd8c7b0fd615ad1b4baf898f7b5a406c45f396f633ac52185f348f28da468587fb786231ea059c0b316f62f6c710a7d90ff68522059da9917b602cd2a8a051073664046e5b0715c82b7247108e7157e239cd48c818b32b102ce5bd8bdb1c421e6d65880b30c720a0a1cdda9932b240645bd839b09c539cf048ba817a810e6e7f1800b146671e48dc853297b72f6c1cd8e2116f6b1c44f99a9918526564739824b52a22a8c7a589bb67322f65138a08954323dec3b98dd13f8139ce5bd90191ce689c47f14e7396f6b1c550ca5311ce6000a5edce2105d20e6c5ed8ba3d772d9a43619c311a0276c4bb04bdb85d22ded23c8bdb0012c604141439bbbc238820c5d0195c024ca4d98800b0316138a6b9e4b96311372e5f5811a98072dec6e9a3691aa72dec5218ceb617242e46158d528237046d01c93f918062decd4c99f919d67782601c11b40726a645bd8beb27f267e46758a4318052fce370a0196171046e5b48beb5831146e44182bb81e60aea4bdc4db3bb13daeee88f6b12f50b8f398971917d66ae23d1c43b08711e2f3ec879b0f160cc483849d398b6352a145c9d305153fce7f989d30f45176e4e98ff30bb5280e4e98ff314053cae7f989d31e55110e7f9844281573fcc4e980aa83f7274c0fd443b9fe610ea219cff30865316e7f99a0884c73fcc4e991c085373fcc4e9829a8e37274c7f9a98095a73fcc4e9816096e7274d08041cb93a63002209c9d3145116ae4e995888bd7274d6a44d4b93a66702129c25363e12b8f5ccb0394b21192f268a4f16bd12b2e565b0610d228ba5af44133bed22364bec81329fe73fcc3258ae322e2352c868ba491fe617ac2d594609fe7192c2d583e915c645c46a59cc08c97192c7f9841303962dca7f9cae322e23fcd3c8913115a68b453108b6907821c6a325cad35a2200a4571917115b643e43254b739fe6136d3c84ad395a607c457191711fe69e445b491311de6b1e45b98a3095a7104c57191711fe69e445b4bd311d72072c89890f91de5104e2098ad303e13fce1bc8d4b21a23fcc2f582631442316d5ec42638b560fa5658826283972b8c8b885eb13d65cc46a590d114322cea131cff30bd60cc43cd8a1295a716ac1f48d4b5d813fce7f98eb896e72b8c8b88d4b21a243e45b94ff395c645c5a5c837896e75cc46ec8b7357b116ae57191710bd616ac4f58adb16a282e487c864b66f22c847e08ae322e217ac2d589eb15b643e4325a2815fa2c40557c8ec348f229e47f9b88915a607c22d5cd4b21a217ac57191710b5628c4131a1195b3273440f8aaf913726e046908001330219e40e587f284c7))) (q (ReplayFast.packedGroup 6 0x74c3518beb5bc20904840a8910d524d644498e79594256e433d83db1fe1224ec9486a283a7306c5e543db80b20f6c6f881d34ae1318e1edbd3918c53b4e5f589808d4795a40ac86a36b723b4c60c85c89da73b4c4498e791086a2445f590813b8213ac12d95b92e92ab2491c8fc29da72fac275884351227da40ac8259210277047f886a926b23b4cfd0ae015232198d2b44ed397d61aa4275884351227da48409dc11fe23b4c44595b901423e8c73c48439086310c314853b1996372a621cbeb09d6310c9acb5110d5205643308e7911a27704255484397d613ac62193596a221aa40ac86611cf22344ee0b7f9108612aefd0ae01523212acb3048439886286442144ab97d613ac5f484ab4ad1210e4dc912880e72fac275908151227da405080730d51372e6e58beb1086070c330acf912b6024a1d5f41952b23e450b4b21123320eaa0adce1b59e119ce349af190ce51a4e5458beb09d688643498ae917d61aec275809102b6094cb7480b31062d74429588a9286224cd35c42538d262ba4129841b04264cc45f586bb02b60b2ca18996905a6342570c83eb463234cc559852b5c526044499855295674cc447c8ab288372fac27597190835060f21c8ffa8837106c5f584eb206291a5038a2a971f2684569481835c82132c195809104a6056c35d869315d20f0552c943101121f04454b03909e6cba5574811116526044375852b0f2231ca375e4191ea22acc37580aa98e7536463983e145f2174d2e844cb96f620c4265441bf1f21a4c5748beb5a52060d72086930d7613ac818a46971f20cac048825302b6106c66982330997132c295441bb4226244048943132d222a468484f303424d4581caae95022cba420d8b2909e293e4c08871b03969064e74a1316662a342499f3591477a6a5b348a3b4a81060e5f584eb2e32b4a419589b3a0d2e3e2445c7915782222dc10853913651c2e055885899f72024629432b87d65442109c3eb16711a4f97c83ebae322fac2754c63b2520164b308a5117a238ec631415b97d2056a46dce215e51010f3ec804281d782640754d8bcae22f446c5a6b089f73fec5e849cbc132a86274dd0f9203296844f5a2e13952c7e474d972157d2272cabc8a136dc13a6e74d90194b428b84e54b1f909f6236a74dd01945c272a481cb2994b42c7e56b4b1a1182248c443ca259490236ea46dd0396532236c3f98c2089f740651709ca9207296858fc99512c925444509936091b740e594c8e290ad6962512c8da966d236ec46d44eb89d613ec74da4d089f7b4a4d7ca4d109d641a4cfc44eb89d613ede9c95e889f7406427d93f907d67dc571486931376084c195abe919f5084e27d93f939b2084a6a9fca131f29864ec497108427084c1f59f712502f34427d93f95c525bc41a88ed109d6dee484086934cf2354d268ac1917d21c2cff481830596094552c85530112cd64499b02084271a4d33ca4d11432bd44d7c469389f64fe41f59f7109d6dee560ca651578253643c88c733f220f841a8bcd10d26cd6429ca5f94ba28c44385bd1104250faf268a65109f64fe4b3889b3279299e24d9c79157821a4c4d99631029113ee38584eb6f72b0653288be909f6f3441f596f117060d4484088634d412e0f32883eb4b32934567cab294cf226ec1f193c93ee10fafd80ae5156520fac2258b8289f713ec1a88f2357d2326c0bd4f2389f60d44275a4d16f72b0645f4817b0a76560518896f1170265a46848f235a5299e20bdc4fb06a254e480c9af902f67dc419584bb14a6284a27dd53909d6dee560c88314b3293445f4ab594b52a964044a6a175525bc43f8bb013ee213ed81c9af889f7ec0450c8fa309f513af2b884eb1432c3053588a730816276da9444ebb5f25984275a67882f7c0e52684e1bc67230c42594f9b82d2280a209c41317913ece53089239bc62f42509ebe972229864edc90a90982016a76df7b91065220eef4888290b7032442d88838fd6220a765cef91d95300e91c822391c20aca4f9e9512051138e61599b88f97af443e54e038ee6a8626a9cd5316f52a2e545b8f8816702cc70184e313e6088c7c88b7b1806afa424893c903321facef48edb1426248d0b481c358e2bc02601c4e313e6088c3f58b7b3bd23b6c5098c0344621f24469492396f6c0e57a8849170020662509c9f30446284c07484e30fd62decef4b66916f63b0db3889231f65284e271822313e61fac5098b7a9db72ded04cb7d14ab2396476d42239c06138c4f980b304463e447cd8b7b1432c5e4838a1690f36c0e50b88e090921088e5bd84e313e6088c3cdb4a11d8602cc70199b916f61e6c50ca1691c363824248b0391f21386e50ca1694c72386c0cc422397d202cc7018c035b22138c4f9963916f6bd659ac8a1b0ed22fad1b491811aa26ae4c7ca5f972b28265be8a5592eb2c2e562cbd111306b982601c4e3180627ca701c9f3548227cd8848b7b09c6380c4dd83e3063628645bd89bb07c6088ccdc4e03ab022dea271c9f301662dec271af291c0605ed7f4b1209c072dec701995954522f6c5ecb03930a219840e189b31bb52f6ed508b7a9c072dedbf882b91832bb65bc89aa10ca1138e4f980b354823e44005b34909c527ce4f98e032f82c9045bdac295fd205ed65c8b7b5852bfa45ec99596072b4a4c284e0393e62dec70187a10996) (q (ReplayFast.packedGroup 6 0x19cc5f584eb56b281c44158e4312961eea721c55119e6390c71cab5945720e045a5867317d613ac0489f6931625c25918ba1906e2054552c80894422c64509c88cb0725390f5ac867345720e043ddab5945720e042a88b4b0ce620add0cb95929a22fac2759f6902a2a964044ab7944221fc57008f831df2390d20cb3190d6222add484e43da52390a455c8b15a5222aa7c1eb5902a23e0c339822363f2208c18d8cf301b62fa40b9879354b28ae41c094d110561eec30182d120d282423c9c22301b61ce45f48f8306362fac24584ea82e7088c06d873917d20c6c7c18beb09d615440b987931366bf059aca75116b62f4473d8cfa936738e411180db17d23e0c679b1f90ce62fac275ab5954b28ae404483810f76232e4d988ca82e738e411180db0e722fa47c1831b0aa215e467996711046c7e43398beb09d605cc245efc166b2122db3440db9f06036a0b9c0913ed2ad640a8855154b262c4044ae012e1205cd5bca21106463ead918b05976a284e58c881e164226744221bcd92592052cc5c82691f721d6cf74431b844601440e4831b02d6cd6449986b17a7259e5a9c812a92672fac499b8796f2105ae7c1822303920c6d974a3c94ee2208d8fc867317d613ac0489f6956b205442a8a07102d6e3457e0848154b262c4044ae0104165c251089aa90b36c8c509cb1916572d705034838b20d2078218dcf830ce62fac275831b02d6ad65c68862b04d50c6e7c1867317d613ac0489f6956b2cd6418d8be9180605aa18dc2230392598418d482384463e0c41182f305660724151803a85670acc111b1f91f0619cc5f584eb0122ad640a885510af2318c5c9941909029064168b93130210ace7c182b31d56e1e460d8b92854730640b548238446c7e47c1867317d613ac0489f6956b2154471c882371a2232d9ac82a30af29dc46958c03980609aa151cbeb09d63e0c339822363f238e441188cb71a27da55ac96711a56306c5c9893301423aaa5c9cb9363e1208e1118f830aa205ac411857891970244fb4ab5902a2e3457e0848154b262c515c80892e120e055bca2116462c165380826b632283c40f088cb79b1088e7c1867317d613ad5ac8cf317c6088d7e082a345720e043dd826b1a569dc4768a289172620aa695cd2b7262328d1e442239f06088a159cbeb1265088f9ac8cf30ce62fac27580913ed2ad64111923913661464b8482b28447cd645f584eb0122088a4d9f35917c619cc5f584eb3ed2ad640a887bb04d626ccba4b8790ea2ec0435849b393663b45144ab79020225a24d9cd2b69b2a285e88a9a96f22ec0413442a39f0633cc5f1867317d613ac0489f6956b205457e0aa5931628ae4044ae012e120e0582c87bb04d60a8c4d9a6e174221cad6148eba8e5738e43398beb09d65d24c5c8d2b69b21cac36085c34e02110a4d9c2a31c723e0c6798be317d613ad7e0a2b9070219cd5ac87bb04d6a965700808902a2b0a475d974906a634aec08bb0165d10d4fa6cb0810e560d4c7b04ebb9f723aedbc847bb8f768a2497442a397d613ac7c1867319e60a8c695b4d92a2226cd6e44d2b81227da55ac8be35f8262c4b84b05954b202240a8848156f283c46958a5359a2232e0a583da85472fac2758f8340e233cc5f1a59909860a8c5e89b311196d36408148cbdf82a965700932902050a8e0289b19054533ce02cbd391b153e0e7c18cf31196074d594ac2905470a8c695d2e94aa241a44bc42a397c62fac2759f6956b20544151aa5932d202246848d2b0fa627edc3ca6a115f62e6a4fdef510ca10a8e5f1809107823ba501082a317553e0e7c1bd3917d27e458fc88cb03a62fac275809156b20545038833309b625ec35d89fb1a868ae47718b8b04760e044998ae31b56140c76585fb17b13e0e0e984db3f22232c4fdaca1171527ee5f584eb01227da55ac81510aa281c44fd8c1b1a85074e4658beb09d6074c7c192810d46306ce6c92e90ea225a4ba487790112a96444d4f8383a60c6cee08bfa83a7074c7c1b1f91da2aca43dd82d15ea2ddc27c1d4194ca22fac27580913ed2ad640a8855140e23e0c36989bb13267e446e1a0991aa61fc5108808954b280846114dc397d613ac048ab595e0266e46e1b7d15e32092c6f1898b386208e4ed8b42117a6aee24c9d4194ca22fac27580910aa2264c5c5a7410cd6b9c2369db1925021b4c4298fb294a77da552c98b145720224b84838156f2c165144854176a248221edfb5133a27ba2351cbe956422f8a0e9dcd91ab51d8e3b181d30d462fac275bb01183639e47f8bc494ad20f6c940a1193632294ce6cb5b92b720f8c840a8913ed23b4405097491ca2bc644c88dc316423424dcc85533662cd646809c3087b71a8c3b1bb0107b621ed7f49aa11376284a43dc6a3760239e49acb26907b6e065c988beb09d6d4443548c1b78923fc40e99081512221ec050a919037656e23b1c3db703217240e986a317d61d8c73c8cc363f27e457f486a916f64205448822b18363fc405095b939b241a40d14cc383726c6466147638d462ca466143db8d46ec0435183db0ec61a8c44983db1f764d65e9cbc491fe295a40e98beb0a850f6e449bd391cf23fc40e986a32b720f6c52580730195292ee3c8a4b146635ec36c853313750f6e9ac8beb1126f4e5e248ff14ad2074c351ad290a8626ec1f18cc29127) (ReplayFast.packedGroup 6 0x108c77d8b6945a2b44531080290166cbe5154900281676cc45f5932909d5400ed988beb0596400a211c36317d613ad4e4a9594e624ea4171b5115a02ea6570088e10846c16591880b3239291448108c417422274a509c36363f28b852d0bcc158222bac509440b86c62fac0c18a5142326cc42758ed35e32c3a412586cb0fe6102d964a2c94d622dc453cac1153722dac5f4992117d613ac7698e9b1df6b444014ad0163e23ee51548ce280a70d8c5f584eb68322b6c029862359e29ac45f48abb2802196524c824b38622944960935965926cc45b88a7965324ca57848c891b052aee55d9c314c022aec60d83636411306e55d8bd10c469ac460dabb96b220f2a60dc62300a62aed3588beb3132226460dae4917664aa255dcbeb1c760d8cd9886234d622fa5678af1900a6d0645f58b2b3b62294508c8abb6cd2320c7fd818895772fac5959db114a2d5e4311a6b159e2750455da5e914f21284cdcb7d11bc6386a55dc3630c469ac45f5a339165676c4ea08ff114a28464d988be959e2bc65a0cbd1943225e459dcaf09157636edbc44abb86c6bc65a0c8beb1cf2386c7898de34251188e0298623157632845f58ffb1b112aee1b1b41938621bec6f88abb7031188e0298beb28029264e18805314d6e0641b18abb6831014e1b18beb1862014d87480994ae2be85b3481833a82cce2029dc316bc230c55b480530c46a8243f4405386c62f446188e996fa282a52b8a56900a663e4bb0abb900c7d64599c405386c6d0642b8b39902b1306e1b19c311e82190599c43cb86c60f2a139d6d96a2209ca2a9e2910aa51aee5f584ea8487090c0984e0b91b275e21b1cbeb06c66c64705a48117a238ef7d08ffb15010d8e1b18e3b0d76306c02980630f366465054a4111bd61fca60dc6bb1c76306c3e58e134322046c2d4a5411ff69802709ebb96cd2ede47fd8e128d7738ec60d836300861f2c35d80fb0236d9a4025bb792a51046f0c8a5e881f716a40c1a5409c770d8c71d81f301f6046c6f19bd11075046e761811b19061b0cde89d088237046ca8c40fb86c607cc76180fb183695045e880514e52ea24850b0b90e726f452b8a6b10c46102a71dc0fb0d7638ece189fc11a02b2a521c804b2a5138ee07d8c1b06c6060c52885a900a29ca471d90a1659138ee71db0e959e1060f24c81831a011aee35d84eb0ec6024460d8bcb06c6a82464885f9185229442d48693098684640288b2b1216c0648d8b3590fb6a2c4d7084db1776108ca1882511152394c0458b9a81f70d8dbdc805300c603ec7708df10816276d504a0a888479884470a219078202cf1f480b364610d8e1b184230ec63e0c34881431836420479d80cb6bd219cc0a1ab891f069ce4275809116f6160cc5897095ea2c16479c82390e761ead7d040cb9f060d8c348b5e92792bd44d4880cb1e71108e07d84230f56dee535880634152102a3d5c1430f55108e21180fa86c7c4243b18f836bd21d8c7c183630ff2b4a48348f3886c71d8c7c183633af2050c275809136322decb30ab2916b62fa58fc90811dd2a96570086d35a522f4517c8b533662e4c49944b5b9f06cd65c3c8b5b7ab1032f69480ca81f7dee44b1477bc0723bca17dc9691b6675e24e9ee9155d2274a685f0b91a168da500c8dd295e7200464144fb94f2932427db6688237d4857d089c102b5034f13484328f17b2c43c5acb101a5162fc58858a89d713acd5c811b35f21ae52684043bbd2010a08dc11b15e6386c17d9c3161d21b2c535a2c92222be8566c8c82823713acd5c8adb54a2f0852b8acf117d237c43f9a4d1747224ede688e9b05f62944e18a11936620264ca8b66921c25bc59acb591192257a599ca41905d2286c08d93f9337267c47798f715a22bf44c7480290a0234243bd80fb0e150bee2759ab949a226e5174a6788b173b0c2c582fa9307260c3b98d789c073b0c2c58e02832729e5354ba2900112caf5dc81838306546208dc4eb02366ae2575ca19337203cd5f4944170422bac7d4900158e23b0c5959c314c92cb22595cb2b57d2510450ca1817162064c43c4b2b81e6afa4a20b82115d63ea424480f357d2e08457590011d86256c5248b2a95d7afa476181409db79565c0043ab9816bc24d3083aa85f73b0d62caa1949721d2c2b54e039d86380a305cb7b10e27da4305492b9ad2176442c43b38766364a569cad31bc10b6f63c89a11bb20b445a5a3c896a72d4c79c8f837032dee445c82db048224ac17d42db9f060b6dc0c4b5392f22d4c1688edb17d66be5c0ca21915d52d4e33094791172ec045a94aeb97d6e0647c18f3915d6c7e593488d12a228f2563881b95502afa42e5805b48121f2d438a5591856048c1a1a8c11c112baf20c88b91f063ce457594d13aa237ed78c867372b28f2567cac71014682242e5805b4ab2314a575c8b917d66be404892394c429e855cc86bb05962ba4b7480b36ba1298f574bab164612d2e550a0090c752ccf1388b329f073e0c5a58a6315d601445288c8b17a217e41089ca11b752bae57580510db2362a531cf83169601456788df119152d2e7c18b4b15e63e0c5318b4b97d613ac5a58be35f82cd6451d815156b23e0c6798b4b17c62fac27580913bb28c457e0b35940e2130c2458b433632aee45d5900141012f8e6798be2969733cd0388bcb45720e042a88cf31696)))) (q (q (ReplayFast.packedGroup 6 0x246c3a48aab1715246e48d8efb1026056c1748bea90270b8c27587131a46014c0318c0b1026316c71d91793fe2352a62dc2e30e26348c02984eb102689a4c5c80631816316c29d91791c7514ef13498b905c613ac60586bb1032a3654e8843111b2274d9188a590112b8042e1a2108e27102d188871285070ba4141a6a974529d45878b55163011d0efb488d90e868a22061c2e9429122ee71c80631c761ee4769475386b61d4d9a48d1a8ea70d6c555840b46221aec9548a4302461d4c53c88ba8ea7102c1ada3110ea6b2c45f48aab2552290c19986bb02462dec7b880c30a7684443f88ef11ba61fec2158e714ea2846417d8053165613ac56182e379526a2514442fb86662dec779a2d15592884417d81b145f25c6478940c388160d6d1888aab2552290c35d81231432290cc7c8ef1018625ad7ac88c317a11d4e50c875331f1008e0318ae91c750d6e011835a880718c5a88840321b2e4e424984a36b82164d82cb571679242451ac402380462cedbc8849b12e6056c00d896940a21f6456d86bb14322badeac84d33ed204cc46c8b2345a2b4457e8aac900520e05108852b7432186c7dc8f0b0b36170c31881e28a572cedbc880230c3614aa24dcb7b15d6236a59dcb3b0571078e46c815b2fb281440998fb90a56078c37985410806482424db9389677ce640ad494395b6250a269c15b09a65f6459dbd5892e7102c47decb14d6295c4c8c815311f6f2e43f94353ae320d4a685ca431a15298f9e48a629597c1c5438406be0e25ce209df0712a51048f838994089f7c1c5af8435391b20d4a7f9c0191fe5194e67486528cb7cfa432d42db85b60cca685cceb1a152fae5f584fa94c77da453146ab9d861aaa599d53916652cef6388b3a9ae79f646b9435b86b6056a611c0131585008e011815a8f071e0c1e5401b95c2006ce688c2312f28464664430bdcd21ac248de0710815308e00d9cd11785006e570a119003633252dc4de3efa295646f14b8b9c762fee5b18983dea20f2a1b1c3631305182e1b1860a91b70d8c46d4d1b86c6346a171c36305c53dae1b18f6a85170d8c145468b86c61a2a7f1c3631fc5388e1b1a6889a470d8c6914e5b86c6396a619c36318652dae1b18b6a9e070d8de6048a386c6228a309c3630c25134e1b184d298270d8d17043ab86c635e21e5c3630331302e1b1a9c880a70d8c6a8418386c67442031c36352b138ee1b18f909df70d8da0c497b86c61242275c3634e610cce1b1a5a095870d8c438415b86c6b642595c36361f12d8e1b1a1689da70d8d91c400b86c6002a16dc3634d122d2c681440b88162fac16d8c311da670c4fe09db15262aee4a8c8b634b013b4e1b182db11f62fa420597c117d63b4c5959db132621964528acf14232bc640ad8de31586774431d99b946626f44199960109d625ec794aa5946c2f32477d44eb86c6102cbe08e791e26d622199c36308160b6c5f58b2b0cb276c40ad8ac30666c06447d8be92f8213ac769b41952b216250b483c1286222a49c891991f21056e16d8beb165664c40ad48fb98628ce45f5a6b111f664c459542db97d60b6c71db08963a266e403183634902ca64250a57117d6060c2e0b33885b7102c5f59c3100c626e59b4afa100962d8c540ae489df73bedd40b47105b5018e1b18d1b0817102ce1880631a02aee5b349db12ec257040298f41143266e4e288ef11765014e1b1840b3862018c680abb93b625d84ae0b0196cd22f4508c80531da626e5aa8b2990c82012d784a5f95162302c1e583ab0fe6826577c99194eb24764609abe91e06388c5fdb8791715304e1b18c131845018e2059c312fc2102c5e89c3100c68a64b88a4d91236a8244dca0c97041246e1b18beb2a32012ca00a4395c92246c5d9830b00c68a64b88a4d90246cd642058bd14232014d85c813b18169585aa8806b15963e450b4af51033104ee2058bd138621905ac8813b00d6336c4b9430b86c6018d14c971149b2102c5e8805316f61e849f89079391288c2031c3632a3290e59ac840b17a28464e18805317d63b4c0319ba91372d54594c864166d21b44025af094bd20f2c605a5f95c921fccc8ca7590fe22ecc8ec830b5e423c0c711c3631c463bed168a62117f6368d9cc85b286170d8c5f5822b18260c2c77da2d14c423ba41d983c286170d8d4ac8f9146420c2c4384063aa32102ce18806b19b6018c02586fb0966b3c2031c363081670c466d8bd15412a4c43f9a0a900c695c266dcbeb56d28ce4a008f411be2286466d406baa3270c45f5806b28022a4d19cbc411e8101ae025893b00d52a4e1b18bd100c623ea7fdd11902b5102e5f58b2b08162fac7fd993159e2386c6f1924095973b4c565a2d14c422a4a671f7d11de271427fdefa1313222647fd440b97d6c22432cb0190815364fb34ba294c11308e5f58efb45a2308c6c9877919c66dc2611e7a14c422fac2758c2349e2192c57481aa9847308c77482cb70f24ba2205c36317d6060c528a1194ab2014c769840b59e295c577c8be914d6284cee8b3390b8221cd784850b18520d8d3448beb75823bed168aac91f563bed168a621059622e5e28b5f88a170d8d4ac93a942d23e441658ae90a15284e1b18beb03062944029840b59e295c45358be914262dac2114a6b86c629ad99c809902c5108e5f5818314a284643789b311da6) (q (ReplayFast.packedGroup 6 0xf6d74880d32ae10f6efb4aac911c2ade41edb4209e377da44988f1a9607348c581856b1d862bac5b18e3b110603ca761c56b12f638ec761b03916c53b0e581856b1c7625ec954ac711d86070c9e483ca8ad715ac58180c325d22bac35c8978818715ac061830b12f1030e2b586b1155615ac061835b003637643bdad1100522c0d8f892a91ae63b0a2b5cb030ad62bad5f48b3310668264345483396662c0c2b5888315d620cc4ad879b2d7227cc6dd8dea92b72c0d5f480c35eb25e8585ca6997162256c4758cb296672c0c2b58aeb1066030c1ad86bb00362b6cbb480e916663a6c3bdad1100522e8c76189eb26526cc409d4ba3af42e2c45d1456b8ad60fcc2b5ae6914b50fce1f9a3c88ad72c0c061835b2552b1c476189eb1d3615ad88040d3b172034a581c00b1606b1c439d86bb1fc63b0c0218e99018669255d884fb0fe617e55048a510d96654404ca6494ae2242c1d5821b06f60eec074802b0fa104ee35d9c3149323404a8ca699009604ea2b5ed11005235ce35d8adb26526cc55044b0396063f8c6b98a1b44e227cc2b54b039606002c71d8ed30e7666e4648acd95f42320cb24aed907952c0e5818e9b0186236c00d8ef35a2200a435d89433662002cb248d1a91470d6d08c88f911462942675c43151b2ecc26f5c79b0086242c6f58f408187030c3cd8ceb472238ac68d40c381860ba47198db30b62bd645d18d73185289c5c5c89cb1c0618e51dc8c535d621b64c38824a9c6736cc7f149f393e637ac1258a331c65190e5d9afa08ad7e2e42b54c53c4e2b1c529894916dd2314c6b9864318521fed8e8abb88c8789c5638a5312922dba462988990d76190cd28813b1a2515ae2b5879b543224657ac40f3dea21ae41e54883910603cccdc48838816220c76d82bb6fa21d2c3f5878a91778c4445d8ed300463bec42d875312f61e2f5f4878b5612bc8476d88830a36204d2fc858b1492314cdd495c12a311e2f5f4878b109636ec6858e996fa207ca685c78b1a16290c5154d0b8f16bc046598d0b61720ead3ec8bd10d86086a659c3631965212f5f486bb58e289c4425af014812044c1d5865b1245044f13881136dd21aaa3a9c75316c6c0e471d485b8ea62d8c71d885b607225ea42dc8bb10b61aec031b3c90ea62d8d9088e3b22f27fc472d8ac311b27da45bd80231df659c40fd89831656388c3a1882100a6348c161a41902b6352c2a9ab789a971aed2348b2b15862364fb4b3c918160f646a585ab02960e8c1ed81e15d22ecc20adc6bb15862364fb48b7b14b2dda40448d0902b6ade23a1c6bb00c6bc64161acb112c50b0e56188d916f6302c0298d2305861d0c91c88e10825260e5b189831c7507ee3a988bb10b61aec031b3c916c6c84471d91793fe2396c0118efb03f6054c4c1ce6b1ed6260a0a9c6bb15862364fb48b7b67922cac711a2110a32ab24b849239684208e40a982c380a6348d14441fb8ea62d8c45d885b0d76018d9e4b2111c7645e4ff88e5b15862364fb48b7b00463bed78c882100a6348c7358b2b1c4690651088553d59248e42f49d5082b72cac5618c0b1ca20f640ad83cb03f6154a735ddf93ba239ac1619fc11c65104efb4b3c96462d08574884129cb72b0c46c9f6916f62d8c60584eb05c6396c5b5833309063d0c52ca6e104e6d08428c967156f2104e0f099d1082509ce171897b09d63c0c139448396d60ccc24147538ea622ec769a31100463bec3f18a194622714419d86bb33722aac7f5812303d6a30444ca17100d6bd627f5caab143266e5188878b1b7628aa3f1c33b1432a2c43f1acb114321aeccdc8feb2962692439992711386398c1d54febd1823b0d5e8889900d63faa19dca190676a8044dc98c131f236e43e189c28ea796643a9433bcab20cea409f7d16ff263e22b9d9f1102615ca58dcdb305d22c6a42dc85b1866bc64609891b0e2622ec42987531715214e769a5990756214c528acf12552bc05690485b9866bc6460986bb0e26014c48d8b2b4832348c45d8ed310b62b0c71188d902b65d2556492393aa217a471d415b9da6056daa88d5a90b7b1c420599b92552b3c442d8d634eb222ca619cc1312361c4c45d8ed3462230cd6388183081666e46f18bd138620eac368885b4bf22c4d1b48ff91445060e6098c3358e222ec769a5990ea62d8c0c184e36511060e35da3110796060c425ec7144e2afa58c4884b481233ac189abd11595060f3f8897a98671aec389805312362cac691a9d108622b0c711874311b28a24728923902b62385a1082394d52102a609c6bb12362cac3898d2300a6206546ca9d111763b4d18884eb05c6304c6198ac303061d0c46ca2897a22394548c815b0112b80594487537552c8644dd8b630fe222c4b6cb91112f530ce2058db31c7628accdc92a95e02df445b1b03912f630cc7fd851b23a229257d04c339066242ce188c334d325ae432182ba94573b0c51594b10f920eac528491b91763b4d188891b158603ac2058dbb8d7636eccdc8ec31456010ca5891b15eb270c4a8ca69932a204ea6ddca196fa295646dd8bd13862ca647fdcffb1e8103af638b069638277441259c313b62102d5dc99b914368da4075491b8e2622ec769a3110aa2246c12c833312f63a8c12c897b0aa20ccc5a58b8a9cd718ecc104ea394323a8ce3c8e6a9027c06450dabb89237) (ReplayFast.packedGroup 5 0xab255bca2614f42018d9e488bb181649644cc80d308c6bc65674acf10516bbe5748b5d08dc71aec46c9f695592ade51088f1b4f4223841758063679222ec60586e30de23e6d234af391f96298d82c9051082608e495c8d092792be84508870307953e6e07886bb67923e6d80c9e692a32280c65d42eb8d76018d9e488bb11b27da4605b35943b24b45b34abb90472c06417592391f9633ac291b8311f3635c51ec93b101125085130a21156f21acdd9889d343322aac501845b2da22d8a7cdf3c91f35274f9e489d37662026c2ed45238d76018d9e488bb3ed2302c23db21158a203c45b18aab036511ef9e4847b11523e6e9c88f9b5b6133aefb4a26931720f444e9ab790a4633aa175c6bb679223853d086e3684203c578c82eb272117ae4e984330bd64264ba8a0a1011211ca2f5f3c90bd62dcc131843902d27ba5ae8809b766110ce03188bb4522302c219828b0b5673a40b490995c311b8efb4aac956f2884513088e167921b8d0508ff28367236460584eb05c606cc1ed8a59753248e404483528dc7cf24fb4aac911c289855bc843313a655c437143dbd5920f6d13087a28d672364fb4ab79181613ac17186b31346104a091c12300362f0c4bc401b96062dec5f5801b1a463bcd16886bb00267da4611812315b62a6c35c8b0316f62fac1ad801b1a463bcd7e883810d76004c46c8adb02468b446119f6915361dac0998f311f96ab24ba494810a96ae641688d936792156c81080f108660a6d768824b01052a6e54d88b88027048c58180129847048c611837369d1308e5f5835b1a461aec00d812316062dec779a2d15fa20e046118fcb559202ec46c974901a6bc64b8c8a8b0d720b4404195109517bc65ea88a8b010739ac0414c239606308a091caab00162fac35d8b0325521cec09180e35f420cec5d98aa919c5002e005822b16062fac1ad86bb158623646918053155613ac171867b1656042c68d422b960608ac19982db15563ca2115c00b17d6006c35d8b0316f61f641158b1b032695446918b2345a2b4457e8aac911c200a41c08fcb1e162aad6e4419396362c0c5f5801b06b62dec6918ef345a2ab2411586bb0326382c9748243021631aa0c9cef345a2ab257e883815a222385a5c80290fb21aec7e58aab1e16e3e258dcb0316361fe2115caab04552c6e581b4b96bd10a0e5818aab06652fae5f582829b27bf441c0ad1100528b44470aac912f254447e58f0a97d72c0c1748beb5772d9a46c98b1b032657044209db11c362bcce184f0b91b288455bc8adb2e323c2c4a18f610de6170c7ed840285072c0c1748beb0505268f06889a281a723859e49f696462))) (q (ReplayFast.packedGroup 4 0x48e47e5876b1e36228c219871910b235a520c8ad32bb22cad6748eb30ca63cc45b58f3301e2302a5b5c6bb00c6cf2445db83116d64e447d18d7107961f050b04c0b8d76018d9e488bb3ed2302c799b21158a22d8c21d8aab08727ba40d94f339e664e42759d259272235c49d880891d6611aa451c05306b61aed08c88a30c263d443c18bd10fb22cac3a49b3116d64ca4275443388661bc45818b7b0d762fac1ad812300a62b0c71d800b1a461b8d6ac92391f9623643b58e3905d63c6c171806311767da460586531ca22cac23d8b6b15564aa4469873b1de2190a5b5cb6316d6bd443a483ca91a7002c5f58a191f46234a23dc0f1679211ed370935111e510ce5818b7b0d762fac1ad812300a62b0c71d800b1a461b8d6ac92391f9623643b58e3905d63c6c171806367927da4605843337223cc513086530a322644451b00166c2c8448cc85731e5510ce031843358a217aa171d25944d262e42f54f1b8d76018d9e488bb11b22c6478d94e90a8214644c882e36002114c55585f109e62d8a2f5c06311762364fb48c0b0bd51b8e5bd8e3915860bac03186bb11b27da5564974956f22cac37187190c161364069892b0bc63f2a069d8b900c61aec46c8c0b01a640c4231460ba9021aec5bda16107963e8c3a48b6316d6182a231c6bb3ed2) (q (ReplayFast.packedGroup 2 0x2c0c7118333158609644bd8b4b15562fea005c12363f2002c5f586bb1606388c1998d03050677447358963027670c4125a9510c7676c55dc99b927d254640748a1b2d72df441c18f6309f600ad6f841238d76048c031b3c911762c0c56188d91a4638ecfb48053001638e45f5835b16f60bac37182517532) (ReplayFast.packedGroup 0 0x40b881623ec0058e3b0246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okNeg : (runProg 7 (evenMask 217) (sNeg,get4 sNeg 0) pNeg).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def sPos : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (n4 (l 92919873921177) (l 0xce05a02b813c034) (l 1089541) (l 1089541)) (n4 (l 0xc20538288124084) (l 12349513861) (l 1089541) (l 1089541)) (n4 (l 0x37c1ba0d806b035012e091) (l 0x1ce0a403e81b40d6011) (l 1089541) (l 1089541)) (l 0x77039c1ca0a9)) (n4 (n4 (l 0x5500e805c02c015406a013) (l 0xde06e036c1aa09a) (l 1089541) (l 1089541)) (n4 (l 0x1b60d5064831016a099) (l 0x5c02bc152096) (l 1089541) (l 1089541)) (n4 (l 0x1cc0d806b0354192091) (l 0x1ca0e206b82d414a091) (l 1089541) (l 1089541)) (l 0x32a04c0160070020004)) (n4 (n4 (l 0xee073839415e0a9) (l 0x6d02a814609e) (l 1089541) (l 1089541)) (n4 (l 0x2f808003e81ac0ca03c) (l 14429913241) (l 1089541) (l 1089541)) (n4 (l 0x7382e0146096) (l 0x5501f20da0648304168007) (l 1089541) (l 1089541)) (l 11208507546)) (n4 (l 3449175) (l 0x1f80da06c034818805d) (l 0xf80610288124078) (l 0x76039c1ca0a4))) (n4 (n4 (n4 (l 0xd6067032018e0c5) (l 0xbc02000fa07902c015c052019) (l 1089541) (l 1089541)) (n4 (l 0x7e03681a805d) (l 0x5580ec05e02c015c0aa046) (l 1089541) (l 1089541)) (n4 (l 0x7c83901a8075) (l 0x840120050009) (l 1089541) (l 1089541)) (l 0xe706f835c18e0a3)) (n4 (n4 (l 3514711) (l 95668384538779) (l 1089541) (l 1089541)) (n4 (l 0x7c835c1920b8) (l 0x1cc0df06c835c1920c605782a412c07903301540a4035) (l 1089541) (l 1089541)) (n4 (l 0xda06702b813c05a) (l 0x10007d03d01700b605802a810406a014) (l 1089541) (l 1089541)) (l 0xe404c01e40c8059)) (n4 (n4 (l 12349415587) (l 0x7e03500f2075) (l 1089541) (l 1089541)) (n4 (l 8926503005) (l 3416373) (l 1089541) (l 1089541)) (n4 (l 3088725) (l 0x3981c80d606a0324184091) (l 1089541) (l 1089541)) (l 0xe405a02b014a0a2)) (n4 (l 0xe407183301900c5) (l 0xde06d834819409f) (l 13826089157) (l 11141374099))) (n4 (n4 (n4 (l 0x32204c0160070020004) (l 0xfa05502080d4064019) (l 1089541) (l 1089541)) (n4 (l 0x1fa0dd06d82b0120084) (l 0x17803c815c082035) (l 1089541) (l 1089541)) (n4 (l 0xe406b01e40c8059) (l 0xd804b02440f205e02e015c0aa041) (l 1089541) (l 1089541)) (l 0x7c039c1ca0e206a82440fa029)) (n4 (n4 (l 0x8083e412207c) (l 0x1b80d5069032416a099) (l 1089541) (l 1089541)) (n4 (l 0xdc06d835418a09a) (l 0xab03e41b40d502b811802c007) (l 1089541) (l 1089541)) (n4 (l 16711753881) (l 3514649) (l 1089541) (l 1089541)) (l 12617834659)) (n4 (n4 (l 0x5580ec05e02d81600ae016) (l 0x71036c144091) (l 1089541) (l 1089541)) (n4 (l 0xee073838819e0c9) (l 0x610288124084) (l 1089541) (l 1089541)) (n4 (l 0x4041be0dd06c03581a8091) (l 0x2c008002f016009a045) (l 1089541) (l 1089541)) (l 92369178460297)) (n4 (l 15369650339) (l 0x58010005c02c015c08201f) (l 0x33815c0a70510278120084) (l 0xec07283881aa0c9))) (n4 (n4 (n4 (l 16913219707) (l 0x30a04e0170078020006) (l 1089541) (l 1089541)) (n4 (l 0x3f41ca0dc06a834019a0ca) (l 14429986969) (l 1089541) (l 1089541)) (n4 (l 0x7202ac1500a5) (l 15503655087) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 3514721) (l 0x730390122079) (l 1089541) (l 1089541)) (n4 (l 0x3601920b80548280132094) (l 0x2fa08003c81d806a019) (l 1089541) (l 1089541)) (n4 (l 0x5f010007d03d01b0082035) (l 12349464747) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x7c839c050011) (l 0x6a82d4148099) (l 1089541) (l 1089541)) (n4 (l 0x8003f41d80c1) (l 0xda06182f413c09b) (l 1089541) (l 1089541)) (n4 (l 0x3981b40af05481d00cc05802a8148070035019006402c014) (l 0xab05501a00c905c028013208803c81d80e805e02c015c0aa052) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x5541f20d404881f40d8035) (l 0x5e010007d03c81d80b0038) (l 1089541) (l 1089541)) (n4 (l 0x6702b813c085) (l 11208515738) (l 1089541) (l 1089541)) (l 0xc105c027c132085) (l 1089541)))) (n4 (n4 (n4 (n4 (l 0x6b40e805c02c01540a4014) (l 0xd0856822807d03d01d80e806d035816c0aa05201a0070030015) (l 1089541) (l 1089541)) (n4 (l 0x1600ad05501c40d606702b814409e04882000fa07402e0154082034) (l 0xfc06d835019c0c206002f4168093) (l 1089541) (l 1089541)) (n4 (l 0x2f807d03d0170082035) (l 16980361409) (l 1089541) (l 1089541)) (l 0x13407c83941b80d506480f0070035)) (n4 (n4 (l 0x6840f407603a01880a4032) (l 0xf806b0164092019) (l 1089541) (l 1089541)) (n4 (l 0xaa03f01b40d603a01600aa014) (l 0xde06c035c1a4099) (l 1089541) (l 1089541)) (n4 (l 0x7383941880a4) (l 15504023685) (l 1089541) (l 1089541)) (l 0xec07383941aa0c9)) (n4 (n4 (l 0x640260120089) (l 0x4600b0041014806402c008) (l 1089541) (l 1089541)) (n4 (l 0xda0618270136097) (l 0x6840f4076032814806a023) (l 1089541) (l 1089541)) (n4 (l 0x2ac07602c015c0a4007) (l 12953493654) (l 1089541) (l 1089541)) (l 0x3601700af0548270132088)) (n4 (l 0xc205a0288124034) (l 3514715) (l 0x610288124091) (l 15503966383))) (n4 (n4 (n4 (l 3416445) (l 0x5f010007d03a01ac0ca05c) (l 1089541) (l 1089541)) (n4 (l 0x7202d00f2075) (l 0x1ca0e305a02b01500a5) (l 1089541) (l 1089541)) (n4 (l 0x5500e805c02c015409a043) (l 0x7303641aa0b404a8248122079) (l 1089541) (l 1089541)) (l 0x5500e805c02c015c0aa014)) (n4 (n4 (l 0xf906e035c1aa094) (l 0xb505402440f2039) (l 1089541) (l 1089541)) (n4 (l 0x1ce0d70690324132096) (l 0x73838c124091) (l 1089541) (l 1089541)) (n4 (l 0x58010005e02e0140082019) (l 0xfc061028812407c) (l 1089541) (l 1089541)) (l 0x1ae0d20648300152099)) (n4 (n4 (l 14966939845) (l 0x7c8264122048) (l 1089541) (l 1089541)) (n4 (l 0x610288124089) (l 0x7c83541920a9) (l 1089541) (l 1089541)) (n4 (l 0x4001f20c905c026012e092) (l 0x6f834c130097) (l 1089541) (l 1089541)) (l 0xe205782981480a3)) (n4 (l 16040345754) (l 17181909173) (l 0xd4066032018a0c2) (l 0x76039415a0a3))) (n4 (n4 (n4 (l 0x77039c18c0c3) (l 0x7283881880ad) (l 1089541) (l 1089541)) (n4 (l 0x1ca0e206202d01500a7) (l 0x2a807d02a810406a019) (l 1089541) (l 1089541)) (n4 (l 0x1f00df06d82b8120078) (l 0x7c8304132091) (l 1089541) (l 1089541)) (l 0x5581f20e507103681ac0d406202d013209404881d80b0057)) (n4 (n4 (l 0x5f010007d03a01ac0b803c) (l 0xc2051025c124084) (l 1089541) (l 1089541)) (n4 (l 16980582616) (l 0x7c037c1b40d806b033c1800b404401f40f407803b01780b6016) (l 1089541) (l 1089541)) (n4 (l 0xe706b8354192096) (l 0xd506981e40ce056) (l 1089541) (l 1089541)) (l 0x1f00da06a01f40f005d)) (n4 (n4 (l 3547417) (l 17181909185) (l 1089541) (l 1089541)) (n4 (l 0x3701b00b504c82440ac054) (l 0xe6032813809804901700b003c01c) (l 1089541) (l 1089541)) (n4 (l 0x4600b004101c006402c014) (l 0x7e03e01a8075) (l 1089541) (l 1089541)) (l 0x1fa0ed0728270120084)) (n4 (l 0xd906b035018009103c81d00bc05c) (l 0x6082a412207c) (l 99517145071766) (l 0xef07302a014e0a2))) (n4 (n4 (n4 (l 0x5e010007903b016006a019) (l 1417370) (l 1089541) (l 1089541)) (n4 (l 0x2f808003e81e40e805c02c010406a024) (l 0xc20540288124028) (l 1089541) (l 1089541)) (n4 (l 0x6f03701a40ce06502b813c05a) (l 0xd806b834818c099) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xe606b033818e0c2) (l 0x154072838814807402c01540a4014) (l 1089541) (l 1089541)) (n4 (l 0x1d80e506a832415a0a9) (l 0xe406b02a00f2056) (l 1089541) (l 1089541)) (n4 (l 0x5a80f406e03601ac0ce02a) (l 0xaa01d00b805802b815406a019) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xe606b01e40cc059) (l 0x1be0dd06b835019809c) (l 1089541) (l 1089541)) (n4 (l 0x1bc0db069033818409a) (l 0x1b00c90548280132094) (l 1089541) (l 1089541)) (n4 (l 14429765779) (l 0x7383781ae093) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x1cc0bd05a82000ee06602f016c0b0020) (l 0x1cc0c20548258124066) (l 1089541) (l 1089541)) (n4 (l 0xde06d834819c093) (l 0x1f00c205102480b2055) (l 1089541) (l 1089541)) (l 0x7c024410207d) (l 1089541)))) (n4 (n4 (n4 (n4 (l 0x2ac0d603b01600aa007) (l 0x4601f20d606a8324082007) (l 1089541) (l 1089541)) (n4 (l 0x7c03581a8059) (l 0x6c035c1a40c906002e0152099) (l 1089541) (l 1089541)) (n4 (l 0xab05501b20d005c028013209104401e40ec07402e01600aa048) (l 0xe405602a014a0a2) (l 1089541) (l 1089541)) (l 0x40019c0b805b02c015c092020)) (n4 (n4 (l 0x7c02d00fa075) (l 3416427) (l 1089541) (l 1089541)) (n4 (l 11678269594) (l 14630756475) (l 1089541) (l 1089541)) (n4 (l 0x1ca0dc06c03541a40c9) (l 0x3e41c40db05a026412207d) (l 1089541) (l 1089541)) (l 0x15607e03981ac0c803e01780b0052)) (n4 (n4 (l 0xee073831815e0a3) (l 0x5e00f207603a0154082038) (l 1089541) (l 1089541)) (n4 (l 0x5f010007d03a016c0aa03c) (l 14899708079) (l 1089541) (l 1089541)) (n4 (l 0xf807282e016a0b00488220082039) (l 0xb0038819c0ae051027812208002f01600aa020) (l 1089541) (l 1089541)) (l 0xf905a82a4122064)) (n4 (l 0xbe02000fa07a03a01ac0ca03c) (l 0xc405202140cc064) (l 0x4001f40ce05b02c015c092020) (l 0x1ca0e206a831016a091))) (n4 (n4 (n4 (l 0x8003e41ae0c9) (l 0x2f008003c81d806a019) (l 1089541) (l 1089541)) (n4 (l 12147892288) (l 0x71035c144091) (l 1089541) (l 1089541)) (n4 (l 16980582581) (l 0xe506f835c186097) (l 1089541) (l 1089541)) (l 0x7e0390168075)) (n4 (n4 (l 0x3b81ce0df06b82bc146097) (l 0x73834c19e0a6) (l 1089541) (l 1089541)) (n4 (l 0xd202000fa07a03a01780b001d) (l 0x1ca0e206d83501780b905a8270122078) (l 1089541) (l 1089541)) (n4 (l 0x7383941880ad) (l 0x3e41a80b404881dc072035) (l 1089541) (l 1089541)) (l 0x7c03901a8075)) (n4 (n4 (l 15503909071) (l 12953395350) (l 1089541) (l 1089541)) (n4 (l 0x2d406e03601ac09402a) (l 0xe406d03580c805f) (l 1089541) (l 1089541)) (n4 (l 0x1f20c905c02a0122039) (l 15503868099) (l 1089541) (l 1089541)) (l 14698234015)) (n4 (l 0x2f208002f01600a0020) (l 0xb405602a014a0a2) (l 0x720350168075) (l 0x7383881be0cf))) (n4 (n4 (n4 (l 0x73839418c0a9) (l 15503843457) (l 1089541) (l 1089541)) (n4 (l 0xd60610288124056) (l 0x7382d4050011) (l 1089541) (l 1089541)) (n4 (l 0xf907382a4148088) (l 0xfc07c82e4122081) (l 1089541) (l 1089541)) (l 0xfc06b01f00f2059)) (n4 (n4 (l 0x1fa0df06e83581aa091) (l 0x1820b00548244110066) (l 1089541) (l 1089541)) (n4 (l 0x6d03500fa05d) (l 0x3981b00d60698324188088) (l 1089541) (l 1089541)) (n4 (l 0x33815c09e04b8248120084) (l 0x3e016009104401dc072035) (l 1089541) (l 1089541)) (l 0x3941c40db05e02d4122015)) (n4 (n4 (l 0x1b00d00620244110048) (l 0xb805a82a4122064) (l 1089541) (l 1089541)) (n4 (l 0x7c8324170099) (l 0x1820b403c8198072007) (l 1089541) (l 1089541)) (n4 (l 0x7c0358190059) (l 0x15403e815c0aa044) (l 1089541) (l 1089541)) (l 0x1ca0e205a024410007d03c81d00d805c02c0154070035)) (n4 (l 0x6082a40cc007) (l 0xe7072831016a0a3) (l 0x1c40d706482440f2077) (l 15973605575))) (n4 (n4 (n4 (l 3121473) (l 14429913235) (l 1089541) (l 1089541)) (n4 (l 0xda06b03501a60a3) (l 0x7c82140b2055) (l 1089541) (l 1089541)) (n4 (l 2793753) (l 0x1a809c04c01700b003c01c) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x2000fd073038c1be0dd06c83581a80d206082c014009a0488218108074) (l 3187019) (l 1089541) (l 1089541)) (n4 (l 0xec072838816a0a9) (l 0xbe035018209104001f40d8039) (l 1089541) (l 1089541)) (n4 (l 0xe603c81dc072035) (l 0x1f80ce057027812007c) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xc70610288124084) (l 0x4600b004101c0064028008) (l 1089541) (l 1089541)) (n4 (l 0x6a02d00f2075) (l 0x7e03601aa085) (l 1089541) (l 1089541)) (n4 (l 0x80830417a0a6) (l 0xe407183501980c5) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x3681a808003e81e80b605802a810406a019) (l 0xe605702a014e0a2) (l 1089541) (l 1089541)) (n4 (l 0x1fa0dd06a82b0120084) (l 0x1ca0d506983241520a3) (l 1089541) (l 1089541)) (l 0x7e03900f2075) (l 1089541)))) (n4 (n4 (n4 (n4 (l 0x1b80db06a831016a093) (l 0x7782b01560a2) (l 1089541) (l 1089541)) (n4 (l 0x30a065031804800c004) (l 0x31004e0170078020006) (l 1089541) (l 1089541)) (n4 (l 0x6f035c1aa099) (l 0x30804c0160070020004) (l 1089541) (l 1089541)) (l 0x2f808003e81d00d805b)) (n4 (n4 (l 0xc005481e40b2011) (l 0xd5048819c0c8029) (l 1089541) (l 1089541)) (n4 (l 0xe5071031016a0a9) (l 0x77039c1920c3) (l 1089541) (l 1089541)) (n4 (l 0x730320122079) (l 12953395366) (l 1089541) (l 1089541)) (l 0x72032c1900c5)) (n4 (n4 (l 0x2f00e506a832412208003c81d00ae041) (l 0xc20600288124040) (l 1089541) (l 1089541)) (n4 (l 11678343333) (l 0x11600f006002e012) (l 1089541) (l 1089541)) (n4 (l 3449141) (l 0xfd072831015a0a3) (l 1089541) (l 1089541)) (l 0x8c02600f20580208058010007)) (n4 (l 0x2f808003e816c0aa03c) (l 0x7e03e01c8075) (l 0x23005502080d4032016) (l 11745386646))) (n4 (n4 (n4 (l 0x5500f205c02c015c0aa014) (l 0x8003e416a099) (l 1089541) (l 1089541)) (n4 (l 0x5500e805c02a814806a019) (l 0x72019009c04c01700b003c01c) (l 1089541) (l 1089541)) (n4 (l 0x5501c407402e015406a019) (l 0xd605c02000ec05b02c0140040011) (l 1089541) (l 1089541)) (l 0x2f008003c815c0aa038)) (n4 (n4 (l 0x50010004101e00c0052019) (l 0xe7071035c19e0a6) (l 1089541) (l 1089541)) (n4 (l 0x2a805c02c015406a013) (l 0x2f007902c015c082035) (l 1089541) (l 1089541)) (n4 (l 0xbe02000fa0740360170082035) (l 0xe607203481840a2) (l 1089541) (l 1089541)) (l 0x7c835c1aa0b8)) (n4 (n4 (l 0x1f00c005a01f40f003d) (l 1261629) (l 1089541) (l 1089541)) (n4 (l 9731768384) (l 0x7c82440ac018) (l 1089541) (l 1089541)) (n4 (l 0x5f40f406e03601ac0c402a) (l 0xd505a8264080007) (l 1089541) (l 1089541)) (l 0x1c40d505a026012a091)) (n4 (l 0x68428808003e81e80ec05c02c01540a404c024011402a013) (l 0x7c8354152099) (l 0xc20510260124018) (l 0x312042011004800c004))) (n4 (n4 (n4 (l 0xf806c826010007802d814009604101e00d4048014) (l 17181909161) (l 1089541) (l 1089541)) (n4 (l 0x3e41aa0d306702d015c0a904f02440fa07a03b01600ae046) (l 0xfc07c83901b0075) (l 1089541) (l 1089541)) (n4 (l 3416411) (l 10872938650) (l 1089541) (l 1089541)) (l 0xde06d834819c09f)) (n4 (n4 (l 0x1f00c005a02a0130096) (l 0x7c0358130059) (l 1089541) (l 1089541)) (n4 (l 0xc005a02a00f2039) (l 0x1600ab02000ec05802b814809e020) (l 1089541) (l 1089541)) (n4 (l 0x4d00f203c01c00d4064024) (l 0xf906e83681a80a9) (l 1089541) (l 1089541)) (l 0xe606f83681ae0d206102bc152066)) (n4 (n4 (l 0xdc06d8354188094) (l 0x2a807d02d81600aa014) (l 1089541) (l 1089541)) (n4 (l 0x6902a80f907102440fa07403601700aa035) (l 0x3981bc0d806a83481920c706102d015e0a90530260124066) (l 1089541) (l 1089541)) (n4 (l 0xe50548294122034) (l 0x19c0c00570278120040) (l 1089541) (l 1089541)) (l 0xd505e02d414809d)) (n4 (l 0x6740f407603a01880a4032) (l 0x8003e41ae0d5) (l 0xdf06b026012e092) (l 10268876937))) (n4 (n4 (n4 (l 12349464745) (l 16711295040) (l 1089541) (l 1089541)) (n4 (l 0x6e03601aa085) (l 0x32a04e0170078020006) (l 1089541) (l 1089541)) (n4 (l 0x4d00e804101a80c805a029) (l 15973703895) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 3121505) (l 3088705) (l 1089541) (l 1089541)) (n4 (l 14832599197) (l 0xe60610288124066) (l 1089541) (l 1089541)) (n4 (l 0xe6072038c1ac0d404881d00bc05c) (l 12953444521) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x58010005e02e012408e045) (l 0x5e010007903a01600ae038) (l 1089541) (l 1089541)) (n4 (l 0xe406b01e40ce056) (l 3547445) (l 1089541) (l 1089541)) (n4 (l 0x7e03901a8075) (l 0x1f80ed06002f416809c) (l 1089541) (l 1089541)) (l 1089541)) (n4 (l 0xbe05501f80f906d03581a808003e81e80e805c02d8160032011) (l 14429765791) (l 0xe706a834c1900a3) (l 0x7202140f2049))))) (n4 (n4 (n4 (n4 (n4 (l 15503868067) (l 0x7c03701ac0d506903201880b5) (l 1089541) (l 1089541)) (n4 (l 0x2c008002d815c0aa050) (l 9731809403) (l 1089541) (l 1089541)) (n4 (l 0x7682b81560a2) (l 0x3501700b50520260124084) (l 1089541) (l 1089541)) (l 0x3941700b50580244110028)) (n4 (n4 (l 0x6402440f2067) (l 16980345025) (l 1089541) (l 1089541)) (n4 (l 0x6f035c18c093) (l 0x6e036c194093) (l 1089541) (l 1089541)) (n4 (l 12953313433) (l 0xd081f40ec074035819c0a4032) (l 1089541) (l 1089541)) (l 0xe505e02e016a0a9)) (n4 (n4 (l 0x2ac07903b016c0ae046) (l 15503728809) (l 1089541) (l 1089541)) (n4 (l 0xe707103181520a3) (l 0x2ac07902f015c0aa016) (l 1089541) (l 1089541)) (n4 (l 0x58010007902f01700ae020) (l 0xce057028c13c090) (l 1089541) (l 1089541)) (l 0x9904882000fa07903a01700aa04101c00d4050024)) (n4 (l 0x6082e016a0a4) (l 0xca00fc05c01e) (l 0x8003e41aa0c9) (l 0x2a805c02c0154088014))) (n4 (n4 (n4 (l 3252501) (l 15973277855) (l 1089541) (l 1089541)) (n4 (l 0x7e83b01b80b5) (l 3252517) (l 1089541) (l 1089541)) (n4 (l 0xda061028812405a) (l 14698168479) (l 1089541) (l 1089541)) (l 0xe40610288124064)) (n4 (n4 (l 12684976295) (l 0x6082a414c096) (l 1089541) (l 1089541)) (n4 (l 0x7e82d4148094) (l 0x6b82a4146099) (l 1089541) (l 1089541)) (n4 (l 0xd60618278130097) (l 0x7c835c170099) (l 1089541) (l 1089541)) (l 0x73019809c04c01700b003c01c)) (n4 (n4 (l 0x10007e83941b60cd) (l 0xd605a829813c092) (l 1089541) (l 1089541)) (n4 (l 0xd505a82a4148099) (l 0xd286841f80f905482000b805b02c0154082011) (l 1089541) (l 1089541)) (n4 (l 88521290514584) (l 0xde06b8318186096) (l 1089541) (l 1089541)) (l 15503483030)) (n4 (l 0x22803400e006002a012) (l 0xfc07c02bc12c07c) (l 0x30a042011004800c004) (l 0x5680f405e02e016c0a403d))) (n4 (n4 (n4 (l 0xd806a834818809d) (l 0x5f010007d0360170082035) (l 1089541) (l 1089541)) (n4 (l 0x1f20a904c82000fa06702d815c040011) (l 0x39816a09e04c02040f2066) (l 1089541) (l 1089541)) (n4 (l 0xef073831c13c090) (l 0xe805802a814808803800c8058028008) (l 1089541) (l 1089541)) (l 0xe505e02d4146094)) (n4 (n4 (l 0xec07283541920a4) (l 0x3701b60d50648310168092) (l 1089541) (l 1089541)) (n4 (l 3449173) (l 0x1b00d706a83401920c3) (l 1089541) (l 1089541)) (n4 (l 15168397527) (l 12953493656) (l 1089541) (l 1089541)) (l 0x6d02a8146097)) (n4 (n4 (l 0x4d00ca04101c00d405a014) (l 0xe505c02d4146094) (l 1089541) (l 1089541)) (n4 (l 17181909145) (l 0x58010005e02e0154082019) (l 1089541) (l 1089541)) (n4 (l 0x6f03701b6093) (l 0x7282d4152094) (l 1089541) (l 1089541)) (l 0x7e03681b00d50690300168098)) (n4 (l 0xce0570278126090) (l 3088727) (l 0x7e83b01820bc) (l 0xd40610288124054))) (n4 (n4 (n4 (l 0x4d00aa04101c00d406401d) (l 0x5500fa07402d81600aa014) (l 1089541) (l 1089541)) (n4 (l 0xed071835419a094) (l 0x3e41ac0d406402600ca055024806402a007) (l 1089541) (l 1089541)) (n4 (l 0x7c0350130059) (l 0x1b40d705c028c12e092) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x5e41c407402e01600aa044) (l 14698381471) (l 1089541) (l 1089541)) (n4 (l 0x6c02d4122078) (l 0xd706482e00f0011) (l 1089541) (l 1089541)) (n4 (l 0x2a80e507102e016a0a403a01600aa052) (l 3449113) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xe606f835818e0c2) (l 0xd506082f016a099) (l 1089541) (l 1089541)) (n4 (l 0xf906e83601a8091) (l 0x5e02d41520a4) (l 1089541) (l 1089541)) (n4 (l 0x2a807402c015c0aa005) (l 0xe706001e4072007) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x1d80e506a832416a0a9) (l 3186967) (l 1089541) (l 1089541)) (n4 (l 0x7e82440ea055) (l 0x1ca0e206202d01500a2) (l 1089541) (l 1089541)) (l 15503843523) (l 1089541)))) (n4 (n4 (n4 (n4 (l 0xfc07202a00f8079) (l 0xbc02000f207603a016006a029) (l 1089541) (l 1089541)) (n4 (l 3547457) (l 0x1840a805102480f2065) (l 1089541) (l 1089541)) (n4 (l 0xd906b03501a40c804d024c12207603a019c0bc05c02c015c0aa052) (l 0xfc06f036c1a80ce06002f416809a) (l 1089541) (l 1089541)) (l 0x6702b811c05c02200f0048020004)) (n4 (n4 (l 0x1700a004c8250126088) (l 0x6e83601ae0cd0648310186088) (l 1089541) (l 1089541)) (n4 (l 0x3e019c0ae04f0248120078) (l 0x7c8304050011) (l 1089541) (l 1089541)) (n4 (l 0x7e03e0168075) (l 0x5f00fa07a03c8170082035) (l 1089541) (l 1089541)) (l 3383643)) (n4 (n4 (l 0x1f80e506182e413c09d04d825c10007c03c8178070016) (l 0xe506a832818c0c3) (l 1089541) (l 1089541)) (n4 (l 0x1a1072838810007d03d01d00ae055) (l 0xce05a02b813c07d02a8104048019) (l 1089541) (l 1089541)) (n4 (l 0x26803c01c00d4048014) (l 0xdc06b83541920c4) (l 1089541) (l 1089541)) (l 0x16004001780b0011)) (n4 (l 0x5e40b0038010006402c008) (l 0x3621ad06f02d015208002c015808203801a8080022008) (l 0x7303901b6093) (l 0x6d03581a8053))) (n4 (n4 (n4 (l 0x5580ce05e02c015c0a4049) (l 0x1dc0e7071035c1860a6) (l 1089541) (l 1089541)) (n4 (l 0xfc07c03900f006d) (l 0xd80678324188088) (l 1089541) (l 1089541)) (n4 (l 0x77828813a09b) (l 0x7c83601820b8) (l 1089541) (l 1089541)) (l 0xe403e81b40d604e02600b803c01c)) (n4 (n4 (l 0x31804c0160070020004) (l 0x1f80e405301f00f2040) (l 1089541) (l 1089541)) (n4 (l 0x7283881a20cd) (l 0x8003e41aa099) (l 1089541) (l 1089541)) (n4 (l 0x15407283881b20a403a01700aa052) (l 0xb005502800f9071035016a0a404882000e805c02a8104070029) (l 1089541) (l 1089541)) (l 0xfc07283701860b904c825c10007c03c8178070016)) (n4 (n4 (l 0x2a807d02a814806a019) (l 3383639) (l 1089541) (l 1089541)) (n4 (l 0x7103641aa0c5) (l 99517145055380) (l 1089541) (l 1089541)) (n4 (l 8926208084) (l 0xde06b835419e0c9) (l 1089541) (l 1089541)) (l 0x1f20c205c028812407c)) (n4 (l 0x7202140f2039) (l 0x5e010007903a015c0aa038) (l 0x28008002080f0070011) (l 0x6402600f2059))) (n4 (n4 (n4 (l 0x800304178091) (l 0x33204c0160070020004) (l 1089541) (l 1089541)) (n4 (l 0xfd07c835c1aa0a9) (l 0x1d80e5071035419a0a4) (l 1089541) (l 1089541)) (n4 (l 0xd606402600f2059) (l 0x1fa0cc05e82d4120084) (l 1089541) (l 1089541)) (l 0x6a026c130095)) (n4 (n4 (l 0x1bc0d706a834819e0c9) (l 3350793) (l 1089541) (l 1089541)) (n4 (l 15168364757) (l 0x2f015407c03941a00b5048822010007d03a01700aa038) (l 1089541) (l 1089541)) (n4 (l 0x39c19e0b5057028813c092) (l 0x3e01be0dc06d83541900c4) (l 1089541) (l 1089541)) (l 0xdf06b830c15c090)) (n4 (n4 (l 0x1b00d50678334192088) (l 0xfc066830017a0b4) (l 1089541) (l 1089541)) (n4 (l 0x3e41ca0e306a02d412a054) (l 14966603935) (l 1089541) (l 1089541)) (n4 (l 3481963) (l 0x7202e010a079) (l 1089541) (l 1089541)) (l 0xe6071835819c0c7)) (n4 (l 0xdf06e83501a6091) (l 0x6e82d414809d) (l 0x7c0390052007) (l 0x7e0350168075))) (n4 (n4 (n4 (l 0xfc06d03580ba056) (l 0x1e40ec07402f0170082019) (l 1089541) (l 1089541)) (n4 (l 15504023762) (l 0x77039c1ca0c6) (l 1089541) (l 1089541)) (n4 (l 0x2a807402e015c0aa044) (l 0x1f20d606a0320130039) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x4e02600b805801e00e004000c004) (l 0xf907302b8134096) (l 1089541) (l 1089541)) (n4 (l 0x5f01a809103e81e80d8035) (l 16711688337) (l 1089541) (l 1089541)) (n4 (l 0x6b03200f2059) (l 0x5500e805c02c015c0aa044) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xfc06d03580f805f) (l 16980025498) (l 1089541) (l 1089541)) (n4 (l 0x4001fa0e506d82f0120084) (l 0x6c035c1aa085) (l 1089541) (l 1089541)) (n4 (l 11745452182) (l 1949825) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x8c839c1ca05802b81540a404501c00d4032007) (l 0xfc072837c1b40d7065030c12e05d) (l 1089541) (l 1089541)) (n4 (l 0xe406b01e40ac029) (l 0x7c83501800b805a028012208803e81d80e806c02e0154072035) (l 1089541) (l 1089541)) (l 0x4001e40ec07402f0170082019) (l 1089541)))) (n4 (n4 (n4 (n4 (l 0x1ce0e206b03201840a6) (l 0x8003e4192099) (l 1089541) (l 1089541)) (n4 (l 0xef07282bc1520a3) (l 0x6b82bc152093) (l 1089541) (l 1089541)) (n4 (l 0x3941c40db05e02e016a091) (l 16711876777) (l 1089541) (l 1089541)) (l 0x2ac07602d81600ae016)) (n4 (n4 (l 0xc80610288124048) (l 1851475) (l 1089541) (l 1089541)) (n4 (l 0x7c82f016a0a4) (l 0xf90728354192091) (l 1089541) (l 1089541)) (n4 (l 16711999657) (l 0x80039c13e096) (l 1089541) (l 1089541)) (l 0x8003f41d80e50710330120084)) (n4 (n4 (l 0xd806002e0132085) (l 0x5f40e803c01c00d4064014) (l 1089541) (l 1089541)) (n4 (l 0xfc06002d0130095) (l 0x730390150079) (l 1089541) (l 1089541)) (n4 (l 0xf807202d00f0075) (l 0x3901bc0db069032018a0c2) (l 1089541) (l 1089541)) (l 12617900195)) (n4 (l 0x5501ca0e203e81b40ae055) (l 12953493658) (l 0x73036816a0af05382000f20770330178082019) (l 0xd203c81d40cc007))) (n4 (n4 (n4 (l 14698381469) (l 0x73838819e0a6) (l 1089541) (l 1089541)) (n4 (l 0xd706001e4072011) (l 0xf806d01f40f005d) (l 1089541) (l 1089541)) (n4 (l 17181663391) (l 12953493649) (l 1089541) (l 1089541)) (l 11745435798)) (n4 (n4 (l 16711590054) (l 14429888665) (l 1089541) (l 1089541)) (n4 (l 0x5f010007d03d0170082035) (l 0xb805682a414c088) (l 1089541) (l 1089541)) (n4 (l 14698234003) (l 0xcf0610288124084) (l 1089541) (l 1089541)) (l 0x7c82e4122028)) (n4 (n4 (l 0x73037c1ae08003e81e80f20740330104078019) (l 0xd6067032018e0c2) (l 1089541) (l 1089541)) (n4 (l 0xb405602a014e0a5) (l 0xce06182b813c090) (l 1089541) (l 1089541)) (n4 (l 16711491713) (l 0x2f007d03c81d80aa038) (l 1089541) (l 1089541)) (l 0x6b82a414609f)) (n4 (l 0xd705c02a4146099) (l 0x2300d706a832418c05801c0080032008) (l 0xe706b82bc14c0a3) (l 0xd604f026012e092))) (n4 (n4 (n4 (l 0x7283541840b80548294132091) (l 0x5840700300148098048008) (l 1089541) (l 1089541)) (n4 (l 12617883813) (l 0x7383941c40d606402d01500a6) (l 1089541) (l 1089541)) (n4 (l 0x1f20d806a02d0132091) (l 0x3601800b804e0264128088) (l 1089541) (l 1089541)) (l 0x2000ef06d82bc14c098)) (n4 (n4 (l 0x3e01800b905a02a012e093) (l 98966449619093) (l 1089541) (l 1089541)) (n4 (l 0xe5071031016a0a3) (l 0x34a0f806b01e80f007603a01880aa032) (l 1089541) (l 1089541)) (n4 (l 15503769763) (l 0x1ce0b504c01e4072007) (l 1089541) (l 1089541)) (l 0xe606b832018e0c2)) (n4 (n4 (l 0x2c008002f016009a020) (l 0x1fa0da06a83481860b404f026012403d) (l 1089541) (l 1089541)) (n4 (l 0xda0518270136097) (l 0xc20578288124084) (l 1089541) (l 1089541)) (n4 (l 0x1f00e606b83501900a904f8258124066) (l 0x77039c1ae0c3) (l 1089541) (l 1089541)) (l 0xfc06002600f8021)) (n4 (l 0xe7071035c1920a6) (l 0xe6067032018e0c2) (l 0xda061827813809b) (l 15503532182))) (n4 (n4 (n4 (l 0xe506e035c1aa0c9) (l 0xbd05c82a014a0a2) (l 1089541) (l 1089541)) (n4 (l 0x2f80e507103381700b5057027812208003e81d00d805c) (l 0x4001700b0050024410207d) (l 1089541) (l 1089541)) (n4 (l 0x1cc0e506c0354122079) (l 0xd706a831016a099) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xf807301e00ee057) (l 11745386650) (l 1089541) (l 1089541)) (n4 (l 0x77039c18c0a3) (l 12617703571) (l 1089541) (l 1089541)) (n4 (l 3416405) (l 0x6940f407603a01880a4032) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xd60518278130097) (l 0x77039c1c40a9) (l 1089541) (l 1089541)) (n4 (l 0xfd06d8354188094) (l 0x5e02d413a099) (l 1089541) (l 1089541)) (n4 (l 15503655081) (l 0x50010004101c00b404a020) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x1ca0e206e035c1aa0d206202a4138092) (l 0x1cc0ce0570278120066) (l 1089541) (l 1089541)) (n4 (l 0x10007c835c0ce007) (l 3449209) (l 1089541) (l 1089541)) (l 0x77039c1ca0a6) (l 1089541)))) (n4 (n4 (n4 (n4 (l 79722646781976) (l 0x3b81ce0e20610288124084) (l 1089541) (l 1089541)) (n4 (l 0x6a82f016a099) (l 0x1b00d405c02d0132091) (l 1089541) (l 1089541)) (n4 (l 0xe7072831014e0a3) (l 0x2300f907383240b004101a0058010007) (l 1089541) (l 1089541)) (l 0x1ca0dc06a834814a094)) (n4 (n4 (l 0x10007e83b01ca0e206e031016a095) (l 0x5c02a4148091) (l 1089541) (l 1089541)) (n4 (l 0x5e02b81580a2) (l 0x2f808003e81ac0ca055) (l 1089541) (l 1089541)) (n4 (l 0xe603c819409c04c01700b003c01c) (l 0xef054029c13c085) (l 1089541) (l 1089541)) (l 15503630505)) (n4 (n4 (l 0x16004001700b0011) (l 0x1fa0cc06082f4120084) (l 1089541) (l 1089541)) (n4 (l 0x4601f2055024010406a007) (l 0x3901b00d40648318184088) (l 1089541) (l 1089541)) (n4 (l 3481959) (l 0x31204c0160070020004) (l 1089541) (l 1089541)) (l 0xd081e80ec0740358148064023)) (n4 (l 0xbe030814409204001f40ca03c) (l 0xaa01f40e805502080e006a019) (l 0xee073833c1920a6) (l 14429790361))) (n4 (n4 (n4 (l 0x6082f016a094) (l 0x1dc0e7071035c14c097) (l 1089541) (l 1089541)) (n4 (l 0x15402d815406a019) (l 0x7c8364192099) (l 1089541) (l 1089541)) (n4 (l 0xdf06d035819c09e) (l 16643981317) (l 1089541) (l 1089541)) (l 68726792478765)) (n4 (n4 (l 14161240211) (l 56630687883331) (l 1089541) (l 1089541)) (n4 (l 0x7303200cc048) (l 3342661) (l 1089541) (l 1089541)) (n4 (l 0x7e03900f8064) (l 13624713411) (l 1089541) (l 1089541)) (l 4093911069)) (n4 (n4 (l 0x7203580c8056) (l 1204243) (l 1089541) (l 1089541)) (n4 (l 11275477032) (l 17249050817) (l 1089541) (l 1089541)) (n4 (l 0x77039c18c0a6) (l 0x6082f416a0ad) (l 1089541) (l 1089541)) (l 3178761)) (n4 (l 0x6c835c1aa099) (l 1958119) (l 3557187603) (l 1007733))) (n4 (n4 (n4 (l 1089553) (l 1302673) (l 1089541) (l 1089541)) (n4 (l 47830433718291) (l 5973401625) (l 1089541) (l 1089541)) (n4 (l 1122313) (l 6778593321) (l 1089541) (l 1089541)) (l 6376087583)) (n4 (n4 (l 14630469649) (l 17181909208) (l 1089541) (l 1089541)) (n4 (l 3457381) (l 8121016393) (l 1089541) (l 1089541)) (n4 (l 14362484822) (l 1540250) (l 1089541) (l 1089541)) (l 12349390998)) (n4 (n4 (l 0x4600b0038010006402c008) (l 11879686315) (l 1089541) (l 1089541)) (n4 (l 7181475939) (l 14966579351) (l 1089541) (l 1089541)) (n4 (l 3539321) (l 16980091061) (l 1089541) (l 1089541)) (l 58829979623499)) (n4 (l 0x6c83441920c5) (l 68726792429645) (l 0x6b03200ac048) (l 1335443))) (n4 (n4 (n4 (l 5436448841) (l 1007699) (l 1089541) (l 1089541)) (n4 (l 7852433461) (l 0x2000c105e02e01600a0) (l 1089541) (l 1089541)) (n4 (l 46732801187861) (l 0x6f83641ae0c7) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x5f010007d03d01d00b803c) (l 52232909938719) (l 1089541) (l 1089541)) (n4 (l 0x6b832418e0c3) (l 0x7c03980f0066) (l 1089541) (l 1089541)) (n4 (l 0x4a00700300148098048008) (l 16912449541) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 10201735192) (l 3539325) (l 1089541) (l 1089541)) (n4 (l 0x72835419a0c5) (l 8389599349) (l 1089541) (l 1089541)) (n4 (l 1695903) (l 1613957) (l 1089541) (l 1089541)) (l 1089541)) (n4 (l 11342766243) (l 6913024035) (l 0x6a8274132095) (l 15436226662))))) (n4 (n4 (n4 (n4 (n4 (l 16980123837) (l 3416479) (l 1089541) (l 1089541)) (n4 (l 0x73835c19e0c7) (l 97318121824421) (l 1089541) (l 1089541)) (n4 (l 1597573) (l 0x1b40d606a034c184092) (l 1089541) (l 1089541)) (l 6107603027)) (n4 (n4 (l 868357) (l 5839151123) (l 1089541) (l 1089541)) (n4 (l 1433745) (l 14295916691) (l 1089541) (l 1089541)) (n4 (l 15906513073) (l 12885426183) (l 1089541) (l 1089541)) (l 958547)) (n4 (n4 (l 2105473) (l 0x7283541920c5) (l 1089541) (l 1089541)) (n4 (l 0xd806b834818c096) (l 14295916739) (l 1089541) (l 1089541)) (n4 (l 0x7202d00c8034) (l 0x1f80c005e82d015809c) (l 1089541) (l 1089541)) (l 1712273)) (n4 (l 0x6d03000b4040) (l 3288670245) (l 0x68833c19a0c9) (l 0x7e83741aa09d))) (n4 (n4 (n4 (l 14967038111) (l 0x7c83641aa0c9) (l 1089541) (l 1089541)) (n4 (l 647185) (l 17181819102) (l 1089541) (l 1089541)) (n4 (l 14630600794) (l 1450129) (l 1089541) (l 1089541)) (l 14362386518)) (n4 (n4 (l 12953460909) (l 99517413531813) (l 1089541) (l 1089541)) (n4 (l 1335429) (l 0x6b02600ac018) (l 1089541) (l 1089541)) (n4 (l 14967070879) (l 14966972615) (l 1089541) (l 1089541)) (l 0x68832418e0c5)) (n4 (n4 (l 0x5500e805c02c01540a4044) (l 0x50010004101f00f0070020) (l 1089541) (l 1089541)) (n4 (l 1187946) (l 7181492323) (l 1089541) (l 1089541)) (n4 (l 14362001413) (l 3422773267) (l 1089541) (l 1089541)) (l 16980091053)) (n4 (l 0x1b00b804c8258128088) (l 0x5c826412e089) (l 55531042086981) (l 10403111059))) (n4 (n4 (n4 (l 0xb805802a414c088) (l 14430134419) (l 1089541) (l 1089541)) (n4 (l 0xfc06e835019809c) (l 0x5f00fa07a03a01b00b803c) (l 1089541) (l 1089541)) (n4 (l 0x6c83441920c7) (l 8389615707) (l 1089541) (l 1089541)) (l 0x7202600c8018)) (n4 (n4 (l 0x8003b81d80d0) (l 0x7e03500f8054) (l 1089541) (l 1089541)) (n4 (l 99516071190675) (l 5436448843) (l 1089541) (l 1089541)) (n4 (l 1384489) (l 3187075) (l 1089541) (l 1089541)) (l 12080783412)) (n4 (n4 (l 0x5e02e016a0a4) (l 3449251) (l 1089541) (l 1089541)) (n4 (l 0x6a03200a8048) (l 0x5580bc05802b814808c016) (l 1089541) (l 1089541)) (n4 (l 3288670217) (l 0x7c03200f0048) (l 1089541) (l 1089541)) (l 15504007331)) (n4 (l 61030076833871) (l 0x6c826412e095) (l 16040911055) (l 12953460905))) (n4 (n4 (n4 (l 0xde06c035c1a40c6) (l 1630343) (l 1089541) (l 1089541)) (n4 (l 3383707) (l 0xc105e02e01600a0) (l 1089541) (l 1089541)) (n4 (l 0x4880c40320150098048023) (l 58829979607107) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x7283341920c5) (l 0x10006082f01600a0) (l 1089541) (l 1089541)) (n4 (l 0xee073838818c0a6) (l 3482023) (l 1089541) (l 1089541)) (n4 (l 14227767303) (l 0xd80648318188088) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 1941613) (l 0x1b00b80500264128088) (l 1089541) (l 1089541)) (n4 (l 16912621692) (l 46734143692867) (l 1089541) (l 1089541)) (n4 (l 6376104025) (l 0x1cc0d6067031c184086) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 1187845) (l 0x6b833c1920c7) (l 1089541) (l 1089541)) (n4 (l 0x21c04e0170078020006) (l 3375481) (l 1089541) (l 1089541)) (l 0x7303580cc056) (l 1089541)))) (n4 (n4 (n4 (n4 (l 6107619411) (l 0xf806c83581a8098) (l 1089541) (l 1089541)) (n4 (l 1220629) (l 0x50010004101f00e0060020) (l 1089541) (l 1089541)) (n4 (l 0xd8068032418c088) (l 16980484325) (l 1089541) (l 1089541)) (l 1597587)) (n4 (n4 (l 14832607389) (l 3539285) (l 1089541) (l 1089541)) (n4 (l 3375385) (l 10671595675) (l 1089541) (l 1089541)) (n4 (l 0x7e82f416a0ad) (l 0x6402a0090028) (l 1089541) (l 1089541)) (l 0x6c832418e0c5)) (n4 (n4 (l 14362001425) (l 0x60828413e09d) (l 1089541) (l 1089541)) (n4 (l 0x5a80f406e03601ac0c402a) (l 6376103969) (l 1089541) (l 1089541)) (n4 (l 13422960712) (l 13422641224) (l 1089541) (l 1089541)) (l 0x7c02d00f0034)) (n4 (l 66526426882073) (l 68725718605853) (l 0x80830417a0b9) (l 0x7282d41520a5))) (n4 (n4 (n4 (l 16912449543) (l 12685058205) (l 1089541) (l 1089541)) (n4 (l 0x6402d0090034) (l 0x7c83641ae0c9) (l 1089541) (l 1089541)) (n4 (l 0x5900e806c0328188088024) (l 8389566517) (l 1089541) (l 1089541)) (l 6376087631)) (n4 (n4 (l 5839151171) (l 99516339658901) (l 1089541) (l 1089541)) (n4 (l 8121131093) (l 1417361) (l 1089541) (l 1089541)) (n4 (l 0x7283881880a4) (l 10200743943) (l 1089541) (l 1089541)) (l 6375989323)) (n4 (n4 (l 14832378013) (l 0x5680f405e02e016c0a404a) (l 1089541) (l 1089541)) (n4 (l 55528894308389) (l 15435874309) (l 1089541) (l 1089541)) (n4 (l 1433759) (l 0x1cc0ae054029c144086) (l 1089541) (l 1089541)) (l 3473789)) (n4 (l 1319057) (l 1360022) (l 0x7282d415a0a5) (l 5436465223))) (n4 (n4 (n4 (l 10200743953) (l 581639) (l 1089541) (l 1089541)) (n4 (l 7315497029) (l 1630279) (l 1089541) (l 1089541)) (n4 (l 0x7603941c40a4) (l 5839167571) (l 1089541) (l 1089541)) (l 13624729795)) (n4 (n4 (l 3375485) (l 0x6c8354192099) (l 1089541) (l 1089541)) (n4 (l 0x1b00d00648318188088) (l 66526426865689) (l 1089541) (l 1089541)) (n4 (l 12349390998) (l 15906480331) (l 1089541) (l 1089541)) (l 68726792478821)) (n4 (n4 (l 55528894341157) (l 17249050817) (l 1089541) (l 1089541)) (n4 (l 11208532131) (l 0x6f83741b609b) (l 1089541) (l 1089541)) (n4 (l 0x640300090040) (l 2097390) (l 1089541) (l 1089541)) (l 15906218149)) (n4 (l 15235080355) (l 4228243499) (l 15503581351) (l 8658067577))) (n4 (n4 (n4 (l 4228243495) (l 0x49006802c0140094044004) (l 1089541) (l 1089541)) (n4 (l 16040452267) (l 7986798679) (l 1089541) (l 1089541)) (n4 (l 0x7e83b41ca0ad) (l 0x7e83b41ba0bd) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x6f83641ae097) (l 0x6e83641aa095) (l 1089541) (l 1089541)) (n4 (l 1089543) (l 12080685108) (l 1089541) (l 1089541)) (n4 (l 68723839311901) (l 3473749) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 17249050873) (l 1237015) (l 1089541) (l 1089541)) (n4 (l 0xde06c035c1a4096) (l 6913040457) (l 1089541) (l 1089541)) (n4 (l 6241624093) (l 3219847) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 8120999977) (l 0x6082c415a0a9) (l 1089541) (l 1089541)) (n4 (l 0x77039c1c40c6) (l 0x7c03580f0056) (l 1089541) (l 1089541)) (l 3424615) (l 1089541)))) (n4 (n4 (n4 (n4 (l 46732801122323) (l 14362001415) (l 1089541) (l 1089541)) (n4 (l 6241869853) (l 0x6b833c18e0c3) (l 1089541) (l 1089541)) (n4 (l 11476967587) (l 3473785) (l 1089541) (l 1089541)) (l 15235342531)) (n4 (n4 (l 0x7e83b41ca0cd) (l 0x73833c1920c7) (l 1089541) (l 1089541)) (n4 (l 3162383) (l 10805813397) (l 1089541) (l 1089541)) (n4 (l 14227767301) (l 0x8003f41b80bc) (l 1089541) (l 1089541)) (l 1204357)) (n4 (n4 (l 55531042054213) (l 66524279119913) (l 1089541) (l 1089541)) (n4 (l 0xce0570278120086) (l 15436128358) (l 1089541) (l 1089541)) (n4 (l 11745452199) (l 0x6082e416a099) (l 1089541) (l 1089541)) (l 7315267629)) (n4 (l 3408153) (l 14429708439) (l 35737953443865) (l 16711622809))) (n4 (n4 (n4 (l 8658034753) (l 0x72838c18a0a5) (l 1089541) (l 1089541)) (n4 (l 11274616849) (l 3539297) (l 1089541) (l 1089541)) (n4 (l 0x7303900cc064) (l 0x4500a803400e0054024004) (l 1089541) (l 1089541)) (l 3408193)) (n4 (n4 (l 14027432137) (l 1507494) (l 1089541) (l 1089541)) (n4 (l 14630469637) (l 0x6b827c132097) (l 1089541) (l 1089541)) (n4 (l 29139809902627) (l 0x10007e83b01b80bc) (l 1089541) (l 1089541)) (l 59930565173323)) (n4 (n4 (l 7181459523) (l 385041) (l 1089541) (l 1089541)) (n4 (l 0xec07283881880a4) (l 8121016361) (l 1089541) (l 1089541)) (n4 (l 7315234853) (l 98967321215016) (l 1089541) (l 1089541)) (l 1581121)) (n4 (l 46732801155093) (l 0x7c83641ae099) (l 11611234467) (l 0xdc06d834819409a))) (n4 (n4 (n4 (l 6241820749) (l 5973286937) (l 1089541) (l 1089541)) (n4 (l 15435874311) (l 6241820701) (l 1089541) (l 1089541)) (n4 (l 58829979639883) (l 6241869901) (l 1089541) (l 1089541)) (l 0x6f835c1a6097)) (n4 (n4 (l 0x7302600cc018) (l 3408249) (l 1089541) (l 1089541)) (n4 (l 10671579283) (l 35738221977645) (l 1089541) (l 1089541)) (n4 (l 16643981329) (l 15235063971) (l 1089541) (l 1089541)) (l 68723839311917)) (n4 (n4 (l 0x2c008002f01700b0020) (l 66524816023605) (l 1089541) (l 1089541)) (n4 (l 66526426865737) (l 0x6d03580b4056) (l 1089541) (l 1089541)) (n4 (l 0x5c82a414e0a5) (l 14228168788) (l 1089541) (l 1089541)) (l 5973385241)) (n4 (l 1433647) (l 7449862223) (l 56628003266595) (l 8389566549))) (n4 (n4 (n4 (l 0x2d806d035019009802c) (l 6376054863) (l 1089541) (l 1089541)) (n4 (l 99516339626131) (l 12684894365) (l 1089541) (l 1089541)) (n4 (l 15906676941) (l 14967038159) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x5580ec05802b814808c016) (l 10671562903) (l 1089541) (l 1089541)) (n4 (l 0x6d03500b4054) (l 73735) (l 1089541) (l 1089541)) (n4 (l 0x29405a0270130096042) (l 0x4d00e803c01c00d4064014) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x7e82f416a09d) (l 1744981) (l 1089541) (l 1089541)) (n4 (l 0x7203000c8040) (l 0x7c03000f0040) (l 1089541) (l 1089541)) (n4 (l 12416622761) (l 0x2c008002e01600a0020) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x5e02e016a094) (l 15906676909) (l 1089541) (l 1089541)) (n4 (l 10805829783) (l 6913040425) (l 1089541) (l 1089541)) (l 11745435815) (l 1089541)))) (n4 (n4 (n4 (n4 (l 15235113123) (l 33538661834773) (l 1089541) (l 1089541)) (n4 (l 1187977) (l 1507478) (l 1089541) (l 1089541)) (n4 (l 1679533) (l 0x6e83541a60c5) (l 1089541) (l 1089541)) (l 0x2c008002f01700a0020)) (n4 (n4 (l 15235326147) (l 0x5c02d4148094) (l 1089541) (l 1089541)) (n4 (l 0x6d83341960c3) (l 0x6f836c1a609b) (l 1089541) (l 1089541)) (n4 (l 0x5a80f406e03601ac0c404a) (l 68726792478797) (l 1089541) (l 1089541)) (l 14429659287)) (n4 (n4 (l 0xb00548298148088) (l 17248936173) (l 1089541) (l 1089541)) (n4 (l 16980484269) (l 8121147479) (l 1089541) (l 1089541)) (n4 (l 3506553) (l 0x4d00e803801a80c8048014) (l 1089541) (l 1089541)) (l 15369789635)) (n4 (l 11275378728) (l 2072701) (l 0x7c03500f0054) (l 0xfc06e836819809c))) (n4 (n4 (n4 (l 0x8003f41d80bc) (l 1794139) (l 1089541) (l 1089541)) (n4 (l 1089642) (l 0xee05802bc1540a6) (l 1089541) (l 1089541)) (n4 (l 0x6c835c1aa0c9) (l 16644087928) (l 1089541) (l 1089541)) (l 0xd204d0258128093)) (n4 (n4 (l 0x77039c1c40a6) (l 8389615723) (l 1089541) (l 1089541)) (n4 (l 0x6082c415e0a9) (l 0x6f836c19609b) (l 1089541) (l 1089541)) (n4 (l 14430150867) (l 13422862408) (l 1089541) (l 1089541)) (l 8121016421)) (n4 (n4 (l 0x6e836c1aa0cd) (l 1810525) (l 1089541) (l 1089541)) (n4 (l 1646665) (l 0x8003b81d80b0) (l 1089541) (l 1089541)) (n4 (l 10537361557) (l 8120770601) (l 1089541) (l 1089541)) (l 0x6a826412a093)) (n4 (l 0x5c82c41520a7) (l 0x4500a801c00c0054024004) (l 17249018049) (l 0x5e02d4148094))) (n4 (n4 (n4 (l 0x5580ec05e02b814808c016) (l 1859683) (l 1089541) (l 1089541)) (n4 (l 33538930286643) (l 0x1b00b8050026412c088) (l 1089541) (l 1089541)) (n4 (l 48934106603593) (l 401425) (l 1089541) (l 1089541)) (l 1286277)) (n4 (n4 (l 68725718605909) (l 1949918) (l 1089541) (l 1089541)) (n4 (l 6241361941) (l 16040730801) (l 1089541) (l 1089541)) (n4 (l 14630469639) (l 0x7e83741b60d5) (l 1089541) (l 1089541)) (l 0x6082e416a0a9)) (n4 (n4 (l 1335331) (l 0x7282d414a0a3) (l 1089541) (l 1089541)) (n4 (l 14698602707) (l 0x6d02600b4018) (l 1089541) (l 1089541)) (n4 (l 15301640209) (l 868369) (l 1089541) (l 1089541)) (l 0x66832418a0c3)) (n4 (l 12684992677) (l 0x7683941c60a5) (l 0x73838818c0a6) (l 16643981319))) (n4 (n4 (n4 (l 0x6a82d412a093) (l 0x72833418a0c3) (l 1089541) (l 1089541)) (n4 (l 5436465227) (l 68725718556749) (l 1089541) (l 1089541)) (n4 (l 12953526425) (l 14228267092) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 3457321) (l 16040911023) (l 1089541) (l 1089541)) (n4 (l 12080463924) (l 0x72832418a0c3) (l 1089541) (l 1089541)) (n4 (l 3178833) (l 2097374) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 1187975) (l 5436465225) (l 1089541) (l 1089541)) (n4 (l 1007735) (l 1253401) (l 1089541) (l 1089541)) (n4 (l 1728595) (l 319495) (l 1089541) (l 1089541)) (l 1089541)) (n4 (l 0x10007703b01a00b0) (l 0x6d03200b4048) (l 11274616839) (l 0x27804001e80d005801c))))) (n4 (n4 (n4 (n4 (n4 (l 25841543503907) (l 12886089792) (l 1089541) (l 1089541)) (n4 (l 0xde06e036c1a40ca) (l 0x6b03000ac040) (l 1089541) (l 1089541)) (n4 (l 3440961) (l 4228259887) (l 1089541) (l 1089541)) (l 1351813)) (n4 (n4 (l 974965) (l 12080021521) (l 1089541) (l 1089541)) (n4 (l 12953526453) (l 11275157544) (l 1089541) (l 1089541)) (n4 (l 0xfc07683901980ac) (l 16040911055) (l 1089541) (l 1089541)) (l 0x1b00a004c8258128088)) (n4 (n4 (l 0x5980ec06e033818808c026) (l 1613893) (l 1089541) (l 1089541)) (n4 (l 6912811049) (l 0x7e03000f8040) (l 1089541) (l 1089541)) (n4 (l 8121000009) (l 17248919729) (l 1089541) (l 1089541)) (l 7852564533)) (n4 (l 172037) (l 0x76839418a0a5) (l 974899) (l 0x8083f41f20c1))) (n4 (n4 (n4 (l 2039929) (l 0x77839c1c60c7) (l 1089541) (l 1089541)) (n4 (l 1400875) (l 40134926082057) (l 1089541) (l 1089541)) (n4 (l 0xf806c8358190098) (l 0x7e03980f8066) (l 1089541) (l 1089541)) (l 0x6082f416a09d)) (n4 (n4 (l 3288719403) (l 8389369947) (l 1089541) (l 1089541)) (n4 (l 15504023779) (l 0xdc06c03541a4094) (l 1089541) (l 1089541)) (n4 (l 1958095) (l 2105593) (l 1089541) (l 1089541)) (l 0x5580ec05e02c015c0a4046)) (n4 (n4 (l 0x2c008002f01700b0050) (l 4362346521) (l 1089541) (l 1089541)) (n4 (l 0x7e03680f805a) (l 8658067521) (l 1089541) (l 1089541)) (n4 (l 0x7e03e00f8078) (l 7852564565) (l 1089541) (l 1089541)) (l 0xd80680324188088)) (n4 (l 0x6a834c18a095) (l 3211569) (l 10671579287) (l 1859795))) (n4 (n4 (n4 (l 1417373) (l 0xda04f0270136092) (l 1089541) (l 1089541)) (n4 (l 12953526441) (l 95669055742114) (l 1089541) (l 1089541)) (n4 (l 974931) (l 15906349229) (l 1089541) (l 1089541)) (l 0x10006082e01600a0)) (n4 (n4 (l 14967070935) (l 0x7c83041720b5) (l 1089541) (l 1089541)) (n4 (l 12416524441) (l 8121131109) (l 1089541) (l 1089541)) (n4 (l 7449485359) (l 3408215) (l 1089541) (l 1089541)) (l 0x12a01700b0056022)) (n4 (n4 (l 10671546515) (l 11476983971) (l 1089541) (l 1089541)) (n4 (l 0x67832418e0c3) (l 13422362641) (l 1089541) (l 1089541)) (n4 (l 0x7382bc1520a7) (l 16980091037) (l 1089541) (l 1089541)) (l 1597603)) (n4 (l 12885426193) (l 35737416605737) (l 1515577) (l 12684861589))) (n4 (n4 (n4 (l 3440993) (l 16040452263) (l 1089541) (l 1089541)) (n4 (l 3375457) (l 16040845519) (l 1089541) (l 1089541)) (n4 (l 4362346525) (l 0xde06e036c1a409a) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 16711622825) (l 0x60828413a099) (l 1089541) (l 1089541)) (n4 (l 3375445) (l 1368103) (l 1089541) (l 1089541)) (n4 (l 1392794) (l 1695889) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 1679517) (l 1826911) (l 1089541) (l 1089541)) (n4 (l 6376087639) (l 0x7c02a00f0028) (l 1089541) (l 1089541)) (n4 (l 8389369933) (l 15906611405) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x6c82e4132095) (l 3195157) (l 1089541) (l 1089541)) (n4 (l 0x5f010007d03d01d00d803c) (l 0x6b826412e093) (l 1089541) (l 1089541)) (l 15435907174) (l 1089541)))) (n4 (n4 (n4 (n4 (l 0x4600b0038010006402c014) (l 11879702695) (l 1089541) (l 1089541)) (n4 (l 1482805) (l 14027432133) (l 1089541) (l 1089541)) (n4 (l 66524816023593) (l 16644186232) (l 1089541) (l 1089541)) (l 3506497)) (n4 (n4 (l 3288703019) (l 8121147495) (l 1089541) (l 1089541)) (n4 (l 1543675923) (l 8121131061) (l 1089541) (l 1089541)) (n4 (l 17181909176) (l 0x6482a4132089) (l 1089541) (l 1089541)) (l 0x1700a004c8258128088)) (n4 (n4 (l 6376071201) (l 1269787) (l 1089541) (l 1089541)) (n4 (l 14698111123) (l 0xe6072038c1840a2) (l 1089541) (l 1089541)) (n4 (l 0x7e830417a0ad) (l 12617859226) (l 1089541) (l 1089541)) (l 3408225)) (n4 (l 0x7c03900f0064) (l 139273) (l 1302559) (l 12684861595))) (n4 (n4 (n4 (l 1187857) (l 14832738501) (l 1089541) (l 1089541)) (n4 (l 10403094675) (l 15906218155) (l 1089541) (l 1089541)) (n4 (l 0x7282b41520a5) (l 1876069) (l 1089541) (l 1089541)) (l 35736342732825)) (n4 (n4 (l 1663051) (l 3342673) (l 1089541) (l 1089541)) (n4 (l 188423) (l 0x6a82d413a095) (l 1089541) (l 1089541)) (n4 (l 0xdc06a8348188094) (l 3557187619) (l 1089541) (l 1089541)) (l 3506557)) (n4 (n4 (l 1368199) (l 3359063) (l 1089541) (l 1089541)) (n4 (l 0x10006082f01700b0) (l 0x8003b81a00b0) (l 1089541) (l 1089541)) (n4 (l 6376054815) (l 0x1cc0ce064031c184086) (l 1089541) (l 1089541)) (l 2214846487)) (n4 (l 11745419427) (l 0x7c03680f005a) (l 13758980293) (l 0x4d00e803c01c00d4064024))) (n4 (n4 (n4 (l 0x6a83341920c5) (l 16040730831) (l 1089541) (l 1089541)) (n4 (l 8389566565) (l 0xbc05c02d4148094) (l 1089541) (l 1089541)) (n4 (l 14966579355) (l 0x6e83641aa0d3) (l 1089541) (l 1089541)) (l 15301640199)) (n4 (n4 (l 1450033) (l 0x8083f41ba0bd) (l 1089541) (l 1089541)) (n4 (l 0x6e836c1aa09d) (l 14429642899) (l 1089541) (l 1089541)) (n4 (l 0xde06c035c18c096) (l 1695919) (l 1089541) (l 1089541)) (l 0x6b02a00ac028)) (n4 (n4 (l 0x5f010007d03a01b00b803c) (l 14698127515) (l 1089541) (l 1089541)) (n4 (l 17181819102) (l 3422740499) (l 1089541) (l 1089541)) (n4 (l 66524816023577) (l 1761367) (l 1089541) (l 1089541)) (l 0x6c8284132097)) (n4 (l 14967070927) (l 17249018049) (l 0x8083e41b20b9) (l 14227947604))) (n4 (n4 (n4 (l 0x7303500cc054) (l 4362346527) (l 1089541) (l 1089541)) (n4 (l 0xdd06d035019809c) (l 16711876792) (l 1089541) (l 1089541)) (n4 (l 0x73832418e0c3) (l 15503532199) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x6c82e4132097) (l 16040911023) (l 1089541) (l 1089541)) (n4 (l 1851602) (l 0xc2051024810c084) (l 1089541) (l 1089541)) (n4 (l 15906250925) (l 10134659219) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 1540266) (l 0x6d03381980cb) (l 1089541) (l 1089541)) (n4 (l 14698569875) (l 2105537) (l 1089541) (l 1089541)) (n4 (l 8121147481) (l 8120901689) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x7302d00cc034) (l 13356277955) (l 1089541) (l 1089541)) (n4 (l 0x7e830417a0b5) (l 0x7e02d00f8034) (l 1089541) (l 1089541)) (l 0x7e02a00f8028) (l 1089541)))) (n4 (n4 (n4 (n4 (l 14027448519) (l 1187973) (l 1089541) (l 1089541)) (n4 (l 0x6b02d00ac034) (l 368657) (l 1089541) (l 1089541)) (n4 (l 3342701) (l 0x6082f41720b1) (l 1089541) (l 1089541)) (l 17249050873)) (n4 (n4 (l 16711688377) (l 0xd00648318188088) (l 1089541) (l 1089541)) (n4 (l 0x50010004101e00e0060020) (l 10268893331) (l 1089541) (l 1089541)) (n4 (l 3162411) (l 1122437) (l 1089541) (l 1089541)) (l 0x5680f405e02e016c0a401a)) (n4 (n4 (l 12685025453) (l 5973385289) (l 1089541) (l 1089541)) (n4 (l 0x6a832418a0c3) (l 3440987) (l 1089541) (l 1089541)) (n4 (l 0x8003b01a00b0) (l 3441021) (l 1089541) (l 1089541)) (l 811059)) (n4 (l 0x5e010007903b01d00b0038) (l 0x26003101700b0050010) (l 14698569923) (l 66524279021593))) (n4 (n4 (n4 (l 0x6d833c1960c3) (l 0x5c82d4152099) (l 1089541) (l 1089541)) (n4 (l 0xdc06c03541a40c4) (l 3211529) (l 1089541) (l 1089541)) (n4 (l 16040468655) (l 66524279119897) (l 1089541) (l 1089541)) (l 68726792429613)) (n4 (n4 (l 11745452195) (l 0x7683941c60c5) (l 1089541) (l 1089541)) (n4 (l 0x2a00510270130090010) (l 0x7382bc14e0a3) (l 1089541) (l 1089541)) (n4 (l 253969) (l 6241869909) (l 1089541) (l 1089541)) (l 679987)) (n4 (n4 (l 0x73835c18e0c3) (l 0x7202a00c8028) (l 1089541) (l 1089541)) (n4 (l 14832771277) (l 7315365933) (l 1089541) (l 1089541)) (n4 (l 15435874321) (l 10201415704) (l 1089541) (l 1089541)) (l 4765294659)) (n4 (l 31339638579221) (l 15906480325) (l 15504007363) (l 0x7c82e416a0a9))) (n4 (n4 (n4 (l 5973401685) (l 16711622837) (l 1089541) (l 1089541)) (n4 (l 2105597) (l 17248936159) (l 1089541) (l 1089541)) (n4 (l 303109) (l 3277077) (l 1089541) (l 1089541)) (l 3359011)) (n4 (n4 (l 56630687899719) (l 0x7e03200f8048) (l 1089541) (l 1089541)) (n4 (l 88520954929301) (l 31339638497305) (l 1089541) (l 1089541)) (n4 (l 12953460911) (l 0x7703b01a00b0) (l 1089541) (l 1089541)) (l 47830836387863)) (n4 (n4 (l 16643981418) (l 15301640197) (l 1089541) (l 1089541)) (n4 (l 1220741) (l 1712209) (l 1089541) (l 1089541)) (n4 (l 12685058221) (l 0x2c008002f01600a0020) (l 1089541) (l 1089541)) (l 8389369941)) (n4 (l 0x7e03580f8056) (l 1548349) (l 1679505) (l 630801))) (n4 (n4 (n4 (l 15369789603) (l 1286289) (l 1089541) (l 1089541)) (n4 (l 1237127) (l 0x6a02d00a8034) (l 1089541) (l 1089541)) (n4 (l 6241755211) (l 0x7e83b01b80bc) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 1351717) (l 0x5580ec05e02c015c0a4016) (l 1089541) (l 1089541)) (n4 (l 35738221977629) (l 3277117) (l 1089541) (l 1089541)) (n4 (l 12953559221) (l 0x1800b105702b0150090) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0xde06b834818c096) (l 0x7203200c8048) (l 1089541) (l 1089541)) (n4 (l 13422362631) (l 16912449553) (l 1089541) (l 1089541)) (n4 (l 14698586323) (l 8120901705) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 0x7c8304172099) (l 7449600047) (l 1089541) (l 1089541)) (n4 (l 3309873) (l 0x5f010007d03d01d00d805c) (l 1089541) (l 1089541)) (l 1892455) (l 1089541)))) (n4 (n4 (n4 (n4 (l 0x7e83741aa0cd) (l 56630687948871) (l 1089541) (l 1089541)) (n4 (l 15302008932) (l 8120901717) (l 1089541) (l 1089541)) (n4 (l 270353) (l 0x60828413e099) (l 1089541) (l 1089541)) (l 0xcc0560270120084)) (n4 (n4 (l 68726792364093) (l 0xdc06c0354188094) (l 1089541) (l 1089541)) (n4 (l 5704933395) (l 11879702697) (l 1089541) (l 1089541)) (n4 (l 0x5e82e416a095) (l 68723839311925) (l 1089541) (l 1089541)) (l 11879686309)) (n4 (n4 (l 0x6e835418a095) (l 12416622745) (l 1089541) (l 1089541)) (n4 (l 15301689444) (l 0x5500e805802a8148088014) (l 1089541) (l 1089541)) (n4 (l 3473751) (l 0x6a82d4132095) (l 1089541) (l 1089541)) (l 8120901657)) (n4 (l 0x7302a00cc028) (l 0x73835c1920c7) (l 0xb80548298148088) (l 99517145063587))) (n4 (n4 (n4 (l 0x6d02a00b4028) (l 0x7e02600f8018) (l 1089541) (l 1089541)) (n4 (l 0x10006082f01700a0) (l 16980484301) (l 1089541) (l 1089541)) (n4 (l 4093878293) (l 66526426882121) (l 1089541) (l 1089541)) (l 35737953542185)) (n4 (n4 (l 29139004497941) (l 8120901719) (l 1089541) (l 1089541)) (n4 (l 0x7c02600f0018) (l 0x7603941c40c4) (l 1089541) (l 1089541)) (n4 (l 0x6b03500ac054) (l 68723570810909) (l 1089541) (l 1089541)) (l 12080021511)) (n4 (n4 (l 1958063) (l 14027448521) (l 1089541) (l 1089541)) (n4 (l 14362165334) (l 0x7303680cc05a) (l 1089541) (l 1089541)) (n4 (l 0x1d80dc06803341940c4) (l 11879702699) (l 1089541) (l 1089541)) (l 0x7c83641ae0d5)) (n4 (l 10201636888) (l 14966989007) (l 15301910628) (l 1089541))) (n4 (n4 (n4 (l 868359) (l 1957999) (l 1089541) (l 1089541)) (n4 (l 663569) (l 0x6082e4152099) (l 1089541) (l 1089541)) (n4 (l 0x7303000cc040) (l 0x4600b003800c8058028008) (l 1089541) (l 1089541)) (l 0x8003f41d80dc)) (n4 (n4 (l 0xb805802a4148088) (l 13893198023) (l 1089541) (l 1089541)) (n4 (l 12617859226) (l 0x5500e805c02c01540a4014) (l 1089541) (l 1089541)) (n4 (l 3539287) (l 3211601) (l 1089541) (l 1089541)) (l 14832345243)) (n4 (n4 (l 0xd906b0350190098) (l 14966595743) (l 1089541) (l 1089541)) (n4 (l 0x77839c1c60a7) (l 0x1f00c005c82d0150098) (l 1089541) (l 1089541)) (n4 (l 237585) (l 0xd806a8348188094) (l 1089541) (l 1089541)) (l 11745468587)) (n4 (l 0x6a03000a8040) (l 12885770304) (l 8389369885) (l 55531042021443))) (n4 (n4 (n4 (l 12885991488) (l 0xd10670330190090) (l 1089541) (l 1089541)) (n4 (l 0x6703301960c2) (l 66526426882133) (l 1089541) (l 1089541)) (n4 (l 5973401673) (l 0x1c40d206503181880c3) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 1777753) (l 0x7203680c805a) (l 1089541) (l 1089541)) (n4 (l 11879702701) (l 0x4600b00380100064028008) (l 1089541) (l 1089541)) (n4 (l 14227767313) (l 0x6d02d00b4034) (l 1089541) (l 1089541)) (l 1089541)) (n4 (n4 (l 3391845) (l 15503515811) (l 1089541) (l 1089541)) (n4 (l 0x7603941880a4) (l 14698143899) (l 1089541) (l 1089541)) (n4 (l 14430134467) (l 0x6c835c192099) (l 1089541) (l 1089541)) (l 1089541)) (n4 (l 0x7203500c8054) (l 70926889590849) (l 3391869) (l 0x72835418a0c3)))))) (l 1089541) (l 1089541) (l 1089541))
set_option maxRecDepth 524288 in
private def pPos : Prog := (q (q (q (ReplayFast.packedGroup 6 0x122c310aa396442af8511ca55108f60fe5af48d5964b2606422592b106f27a64908840a89173564c0caca888f74044d288a911ab2606423d8f593de2188593cb2a10907c0c4225447bebd2606423d85911bf111ee8088a9134a2112d81888f165428bc414144739282b6a4f84433386661a22235c0d10046c3c2231dcf95b51116f858a4491f3110afaf4981959a210aa229e7811e120f42225f5e9303237e2221f5e91ab2372221de5316a6110ce080abd93fe110ae910ac50884700442dc441bab6243e4c504413ebf236c2205f5793932d5446a8b2f08807c964c0c9f1106f10fee27c92991f010fce2cc811924310faf3dc83a087c76de5a1c43dbc2b291e51b043d3ade294821e5f23967210f0e6f4aaf8877784a515c43b387c2bf621d5f5f954410e8e1f09870873760442484393a3322dc42a8438bb45226621adc20106b50e0e54cb03122610def510835086e79044910436b896296421b1e8990ad10d0eacc834286b78605430b06121427b821a9da7115410d2e53c80510217042c32c434383d2126219dcaa905750cce04482a886570544b48849086472f446cc92f886371da59ac4313d57262643e8430bbd522be50a8b5108607d6c53cc42fbe6224962179c99132b2464214df0b1053506ce4ac81b281d7744407542ebe2e23962171c6191de10b6e30cb0d085a745650d842cb92f22b62161de191b0102af0c880aa857770450fc42b3e122cf6201dc23900750aaf678a13928b10a0e141865885470e446fc428385068d4214dd77965f20fa2149c0a166310a2e0ec8a6885078044bfc8f9884f72b64009c0131f2109cf5b48d1084d72464f18860884c70e4557c40a3cfa2028a121f29946d1094f94c807a8047008d94c82530486096e27cb5308047c744011424bd4f213e565c4253e532094d1b4a8b1049650c2129f2996a61092e774929909f2090c0b59fe95b6221e2121c24313b212e4758424398a208ee048b3f084673564f8c80928457a5e4c8c4223992282820f9dc1110e2a4c41ac81f28437d5a43e84213d93287820edca115562076a071cc91366221e2105c95967e1000e774a37080c7256403141aba90212420b5f0313822c2440b541eb87d27a220d9dc11612206ca0fdc1fb0406cfc20f9cb312861080e101975943b22564f3889112bb216e4508aab1523201c45dc4203c672aac50ec82035b72d042101e1d92eb28ce44889e712bb236447ac841103f693c51b88bb96532c0e56f48ee93fd2324511ca2f107d25fe5008a35104065c6523c81f34f01080eff4b09110e228442f8a2d10e62d2c4d7883793c6221e2035cce9468107ef2cc81fb1b2201ad94cb0395bd2b6e500ca4f1040607ac9b4ac712f5217a50b4b39921d2b4c40d5a9590006aac50eca4790415000e6c8ade940324da563897a90bd28be5558a1d90006be451a88991402292e4bfc80e30417d0459b440e3e8f2a1c43e8a5b11eb28f650f483e8800736456f4936945f27045848975955629785570b35920726c4467480033c624862035c20303f607ac9b481ab49e201ad00c80e360727045848a3692472b2e504883991dd250c46748c193fd1038e6c89c116122b7a5a988ee93fd23245178945901c616457ec97f940228d44230820880d7364584886b132328e44b8c825923e23d6581c85e95bd218c52f08c9146a28bc4035420383f63644bd0841103f6364584886b15392c5040fdc1eb03560d020f9dc790bd1058ee088871283215020f5e1d92eb20c64f389c1161222564a2ca1d92eb20c64f38b03110f207ad81c811b02c507af0ec9759063279c44ac8f610355078e4ac9c11612251620edc071523106aebaca1d9035696820e9dc11612216c565c41cbca225ec20ddcab1566254e432c41abaeb28764488b1f11f121ca45dca169673243a569881ab4b3293c584886b10be281640dda53107822ee409dca99027506ee5dc8721607261640dd8a990387064c43c41bbe3e24da40acb131673217c502c9fe953624f84e3881d96b22aee48149c11612221c512ca2d928b106cf65c94591dd2c0c51c041abaa02c7c49b48d89607240052cca4f12eb28764488b1014032704584886b128b2c6c51c841a3cb32066f94cb3f08327c2e594c813b24727fa57e89ac88317ca64a2c4183bdb248e2081dc1110e2c5a4081417b92b203c20b9c95932f1050e0a1b03882d716c4a2c4143e1726bc40a14163b5e27fa20adca1953d1052f58ca2f10295054e158968882973fe43204143bfd204eee08b0912eb2aac4774811b026748659ac412b81a28062091e1796a61046ee08b09112b2010a089cee966b1042ea38802082078964a1840fbd9d203cd234a8f900e503cf92880f13c22024a075e3f155b20bc2061c8110185038f558975938224864a2c40dbb032d7a59788c1962d23902069c0d315d2c5a433c40d3db62bf4591840cbcb62d082061d7111f6102ee1089b314ab1022edb8808a81673d6447c40abcf72d2e2051d1d130f1024f47c8092813780442fc409398e261e2045df113231020f5c883f080f73ba5a98407380f265e2035e0112ff20fa2031cee95121016e77494e880a78c64025d6f12471010e774acb880770a64d8c4033a56244c476ca7d130f100af94ca89080474a644aca8908037ae445b4401394a2cc449f8400b9632a5c2001f47944e1) (q (ReplayFast.packedGroup 6 0x84c6c8812b607205ac0e141dbd562060ce4084fa825704ac1098d9103b6108a109c2132f41158ebec9c1110e2ce655b48563286115ae165b5588ac740c41f59c9883e790640f9455bbea20fa5a2c8b095f92cf255bc86d90cb1150f13885113e32150a2a9d5594162012a2a5c1d944e2144489892b13e323b642a1f119009514efacc8231009514cf92899796a32024a295d6f10a5623e5218804a8a575bc4291c29119710d0e1a184990aa297c4d7483a88a37b3a4289df1128b1142f6f4850b07d2b0c4ac8a49147c29e02285f4594bd2bf2441486590872924227df09110e211c2201c4036251130e20193408037100ce9044638806692206dc4031b51140e201970088e7100d6a444ab88068c82221c403659113ce20188008997100c2e0447b880681a2235c4031f81028e20180a28947100d80440f3880603ca049c403012503ee20180fa87f7100d234440b88062402019c4030065012e2019878897737a495c44d3872289620d1ed010807100c0d1843b882201ea201c4030876d4e40d1841120222a44d2884d32c02034425da46123e2246581097616a627c8475844d389a6100c025843b6a72068c208840b20222a44d2883fb46d2b0e50488bb904164a4580844d38346d6a2025f2f108165be48088a9134a2012ca0c960080972a44d28901108165be4025b1695341012e0d194c88807068c8088a9134a2ca84201ac9903f1100ed288a912022ca840d184113e62c3c412c840345a2012d438443b834610448088a9134a2250421db2a13e62b265878a46104b2134c251443bb4a240445488941034610ec23581f8887769448088a911282c08404883fb0875134e728a8708347068c8088a9134a2134d7d084d30346a702269d4a9034769448088a9108165be40d184d30df22c654d09e510f62580226dc9596a61134ed288a912022068c269abb142b2580420596f92ba2a0a2269da5120222a442699f0908165be4e0c84db58a211ec26584f36542110d7e484ab34a240445489f0920222a44d28847288870664d2890111522134cf8484cb09e6ca8422190890346140c7ac80db08c662446cca4990aa293c44f0973964a1036ed288a912022b7c42699f0909e6ca842219cd11072136d62881a332e2b5e58dcb3691d625a6508c4503b4a2404454884d33e12132c279b2a109b6b144281847388e62c854d0a09101b5140e80cadf139a220e426dac51034611ed92c98195af2c6e4238833949322962279c40b2df240445489a5164f213cda2c866889e7136d628840b2df2706423d9011152269457e484f3095758052f0941909562502279ce7120222a44d2884735342036d048adc0899769448088a9108165be426581a289a7102cb7c81a320222a44d2884d30997132d23044d38da2102cb7c9c1908f640445489a5109a6ad44284ac8131a28d44279a9a11e320b82269dcd10da2102cb7c9c191072b7c40d1847b02d240445489ef934a2134c9888cb15af2140d9d8a2310036b785a38942938b23d645ecb2796542130c20596f9216216442d880f08a07136d62886d109a673440d188395be24c456bc850308165be4e0c84fb58f1140e20596f920222a44d28b1311282140d8b4b2f089f711ec368840b2df2134c65884fb31a21944e6881a31072b7c4988ad793832136d62890111522694422882490a0662459d0a4f10a165ce4640a4996542afe59288f592a222962285c40b2df2706423d84d339a2068c41cadf12622b5e48089a51152239a4590b2a08a07d7a592c8e795162ce4227dc40b2df270640b49ef92792b205a38942935b22f6563c84c3ad22130a269c40b2df2706426dac51034611ec8088a9134a219c41cc960109e68d44a38b30109a513ce8088a9134a2068c1cc960109b6b1458dc847b08165be4754941912820924271ce7900b5134e33886d108165be4e0c81693df24f2564084d30312138c9e4b1b908165be4e0cb5e964b240445489a513032b1e589894191282092473c847144b2adc4a7444e3ad221145a34a8d961029702269c6d108165be40b49ef935b2b1e4b4884513ef2134ce74b061610262e55fc44db88165be48088a9134a2068c26d839909c513ae7a485d889c76bc4b0044dbb4a24044548840b2df2bf454d044c3bef2134d83044ab849243c56d444cb84b2580448ca8288347068c8088a9134a2132c25584c28097d4c59f8ad6964d112ae79ca87134a212aca5044cb8996c3c402581a28997132d97844d397627be4b74b2b92d11132e2059fe0896713e51b841a3b4a22a4480884c31ab2c9640d186f9089212ccd1ca3d16532128a0d1ca9134a24045400862103f272a420596f920222a44d28b279190219a524c9ab90702068c2a844c3ac0212ee205b528896774e5438447b88f6126d87844abaf023ce4251c3fb6a61126eb8c8493e53248e2239f2593032450223dc40b0d51120e9eca9388917b6e403d440bebd2606491090111522694420596010916120d9508ff948c211ec20884728917122d878840bebd2606594c923924420e64239442b9f320702245d01115226944245842b534111ce548b53167e20fec27cad694f823ac2225edb96a61122e8088a9134a2122d230847b9232100a245ca9134a2404424586215472c8855f0a2394aa211ec1fc844b16325b85598863108e5112e5489a512022) (ReplayFast.packedGroup 6 0x1ac4438b03950f2c3652a885e94032a1a40c9b4591612180403590408327954500c9f3101c6af021b1f399142285a5000b09110e2cd059cc8a1142d28004071b2c083f7ce64508a1694002038d8f89f513ab207ed81c8363032637c488c961911c217a42b1b45928c2c48500cb2793d720f648a49119028621e409d92a88ac7038c5d4419383f6c0e41b180e363e2064cea881590ac50d8f9cc8a1142d280040718780832707ed81cb399142285a500080e363e27d44eac813b1ac207ed81cb399142285a500080e363e27d44eac813b0c02064c9b4b3a1314246a42f488314832c9049b4814310f204ecc904193e73228450b4a00101c6c7c4fa89d5902764385a9c856380d207ee071b1f150f27cc59cc8a1142d28004fa89d59028621e409d9d4081c7a0240a1887901c6c0e40fd856303260a849b483633fd2a6c5524943106b2070c0a18879549250c477085e942a2ce64508a169040625822b1c0e36072064c770820302767382101c1433881038f0b48a116732b7a4f9883633fd288e407185e938f2080d00081a146a20284c30856281c7064c58c814310f2038c0c9814903262c6513481928407050c43c820306c64722101c13b1952050c43c81933c6204ec95840e38326050c43c813b43b260c4ffcac1101c607ec3e440e3828621e4ffc8193027629840a188793ff2b04407192b911b260c41b1b0a081c7050c43c9ff906c67fa511c81930276038c9589201466217a4ab09f31570293c4f98ade925c214e500c8f59040604a2071d26106c7064d8dc83628327050c43c813b19d2064cff4990119d2064c0219fe8832789840a1c1930285088e1fca87945f207ec69042ebc922296580c82ea8427924452cb46960323a641754563a50257640e1416383f68822021f29900850d8e09d81cb9dd20bc20b5dc5159b229620f9cd31608106cec988f4880d7c244438ab6969e201aa021dc116122010a0e1cbb9027704ec6c881c30366c0e209dc1fb0276070d81c8e713d325d640f9b1f111b205ac43c868135e27fa40e5836282d7070d81c8a99239107ce0f9813b02d6070d81c9e9902c62a64e3881d93fd258859dc8db10ac5058e09da5d10386c0e4bac88796b82058a0f9c1c3607207cc2f482132e32c364a9c9b1140324f643e8421383e617a40b5813b3d32aa658f89d590386c0e543cade9042628450b4b3992eb2088c9b4b1311d528d449e4849101c613ac27d89f9234113ae09db1f148327044438887908a21502071e419382221c4e38985110f22cc422894308447070d81c816b02767a6554cb1f150f2084c6d8822346a29e0511c9fe95672aa82111c16b02767a640c898511b6207cc2f4aa9963e275640e1b03950f2b7a41098a1142d2ce6405082232c427a458cc9281622213ec071afd88447070d81cade90426088a0f9c16b0d6204ecf4caa9963e275640e1b03950f2b7a410988714b226864b8ca5b154b2aa84ff4a2390cb28d4405081f326d20644c28962104470764111887883e7070d81cade9042688e432ca3512792c4c422981f3675104ee0b59e99142285a59cc975907f204ece3881d913f2588440c928109d64da408185e90ab6c7c4e7881db2571156e2f4803138e20764b10a4e919228bc40e1b03915327fa511cade9042602e43c883710ab604cc32c810b46a24f24050b209675231057ec8931083681c4c74833282671ac443897190451156e1b881c36072b7a4109a171142285a59cc883116228624085a0011732156c4b88760820704ec0e1b039612221c4081a1691422ce64f4c816b2eb204ece3889f910324a040ec96215562a4641fc84fb63e2076c95c88b92731076e0e1b03915327fa5208820889d785a4508b3993d3205acbac813b38e227e440c928119228bc40e1b03915327fa511c81d92c42aac548c83f95bd2084c27585e903b6196427da35163e202848788f49453217641f49e911eb2d0e20edc1c36072c2444388103ae32c364f2c9b11301113eec0883710386c0e454c9fe94472b7a4109865902168d4441886d101426c446208f593de278c56688ce889d77a65afcaf9909d504ee43c81c360726bc409d9fe886c7070d81c9c11612221c4d78b35920628264ff4416b9ce2aac4bac816b03967fa41b19431243270444389c7145b28964e4cb1e90b11072f5589759153248621b1c1c356d2c0e21ddc3bb0595074f9bc82ca82d77045848b35952b251620e1c1c310f22a640b59431382221c4e38b3990486a2c41d0a25945b2062a0b5c1c310f22a640c58591192205ac6c8a2f138e2ce646788f4904860fe41099e9903a64da4e7c8ed163e217a4fa89d595fb2d164d5c8b0967120e0594caba924728064b8ca4991cd21544d88a59903061764674a5b106c5074ee08b09103a6ca6565c41d3838621e454c9fe906b2a6c5a9c818b45b23dc42c88c9102d636451788cf103b271c4b10824303f6084d0b88a1142d2ce650bca471575280640e9a0012702d1640e584191832ae6427d41d3bd3283842bc81f12571062ee08b0910315070f85c82432eb2070d04894310d02b6c40e99fe88387c2e41219c1110e25d65ae081d33fd2b6c4a18a8b10385074f85c8243612221c4e8881d31af282640818ce903b65ce408841d3b822c245558975903a604ca0e1f48130a2896227dc4fb19d104ae0e0a4908427))) (q (q (ReplayFast.packedGroup 6 0x30e30585d94222af8232dc57b0b06162c4a0420381a2080a311c6230c0688e4758865b52125cc4281a1408cb7188d43895d11d62d084301a23958e2196d2cc80c306a25e448bcb1d10632140cb2440c3ae62140d90cb1d136721ec40618a9909d1196e311865b1d61030fa7880c308f65da232de3710c574a6408946238c0688e4311ab390c560d44e3ca909661245e524c865b4b320ec4ca8831959f21e859b4a439423253c4dbc838b65b2aa640dc438ba23237c42a8838b34b1196e321a3708ca7b6e43218d388c976264a44464389f24a64261463b82268dc2315c6235672184c315863341d1052f2eca3596862052ca984633ba225b64255462b8c46ace4b9884c10985188f11cac712f22184c31197690c5613a454c82f12e6211ea315c6232ed21ec4d9c95d1637204cd8c083628c475065a7884e936722a64ae881c28c3701652644613e4328ee41b1460b8ae6d222301e23958e291e5168a87158028f4552c97912e6297e428193288bf7096da98929906c517af8d885ea8be78ac43e845eb8fa28ac404945e3b132d3a402545abd0f28be407181b88ba703cc2d585d28bb7824412145d381e265e403c84028b97c944cbc85abd1f2100a2e1c5c3246217442d545c3bac2006cf4c8cd11bd2c1c58ec85bbea32724402545b3e4a265e5a8c801a8b577a64025801b5251168e4ac85a301e6724423545a392b214ca2cde2d146e23ac458c97608b2735a46009b3129c1038e978b3212f224bc5508ac1112827a652fc81ca8a57038c295453b81c614ea2a1c0e30a8514ce07185328a97038c2a5440381c6100a261c0e30985006e071801a81b7038c06d458b81c6d0222c1c0e30e1115ee071acc88ae7038cd94446b81c611aa051c0e3014508ce071823281e7038c079409381c6024a07dc0e301f50fee07183fa8817038c205442381c64422019c0e300650cce0719d008837038c210404b81c6012a219ecd9086504ceb88966883b7038c28187095992d02426594e88ab7038c59c84f10095040ee989ef089f7038c51444eb81c644820e1c0e33c622f049588ed90a85154e0718552872712641c983ba8ac7038c201b03104c5010fa9881131d61062e2789ed088c7038d818826308c5046e071a4112482abe495881096b3274c402541fba962cce5264928887d74a65448436381c61c24261422381c6cf02089e1990a07038c281416381c60244d94b4090e12068a251f0b11ff22682229ec7108a50a0f6f48282869727a41a543c3a3a20f0a085c6314101050f4fc80e083678de40d9413b81c69f22101c0e36ac111ee68080e30e12b325a04847a83c7794458c9b3958e2b662281f4090a05038e07181e31b21038e07185910406c7c409d814310f244c41ec810b0bd275659cc8a1142d2128d000b0b102c6b264089b0394aa2088ce04411382269282085c163673228450b484a35851058e670a01902c633a40858f20832790646fc410b81c61644e08b0910215058e0b18d910447038c2c8820363e2756543c9f31673228450b484a340024c4551c814310f204ed558913155f23b0520c8d310712ce64508a16909468005228aa394052978511c936904467fa2101c1132862050c43c813b3e01128e251820360728a84251971902869502101c1132862128cb8c82032981128e25188c080d728651684223822650c409d87488947128c1fc8b8938f2088c2f444a38946050c43c81132862904409d9e408947128c6c880e30b22050c43c813b00d6c804898406be3e201ad81c8ab101a24da52f0a3512792064a251c06b6072c7c455880d1028621e409d8a1142d2ce64251936906c64c24940b2d907d619651a893c9092290640fdaaf887d7044ca18813b2e81128e035b539022650c4e0888716732128d23ca031393240c408d83ea8947c7c581c8ab101a297851a893c95f2292a5898ac71022650c40a1887938221ac443884a3031695c4021b5808317050c43c813b2711128f81cb1f1156203452f094710702050c43c85e9094692640c5406b828621e40899431549285658f892391502350420893690bd29264251818b03322c241808193828621e409d80e30c91128efb4a5710945062e09d8a1142d2ce64021b440822707ec089818b6071044e0fd9c116122ada408941e383f6078a089c1133fd1042f6dc9458808728450b4b39900850d8e09da24880873664021928082c7058d00c4043827694020fdc14310f216458188d9101c7038d86481fa81c707ec071b1f13ea275640a18879382221c500cac9900860d8da2c8b095f92aca41b1a5e910526ae41c083313452d16458480434032b2640fd883901c6c7c4fa89d59028621e409d8a1142d2ce64085a571104204ed460410b840633a500cb1f10276caa21b1c0434032b2640fd80e363e27d44eaca1d9028621e409d8a1142d2ce657ec98610a7237c50f492811eb20d8d5608f5959327d44eac814310f204ed43c810b36810d8e0a1887902764122021e019593207ec071b1f13ea275640a18879027628450b4b3992e322724b8ca019028621e584888712882d16458497194032050c43c8a11040633a4b28ace102b26284418a2714ae28b44021a7c083f7038d8f89f513ab21ac44388a1142d2ce6500081fb2e320d8c0c9afa95752064e1b19719673228450b4a00101c6c7c4fa89d593822) (ReplayFast.packedGroup 6 0xcee4255445b89865f451688eb11632116a35dceb145a20d2425546b3ae623ac2261c5830986140c75846aba6b21fc2351c69b2932034560c469bbe62b2656e846938aa67bc2221d50910325a0597484428427188cd98828288b77a44f644683acb236e42394613e8623544f9c438b8c460e2d7d8424bbe72b2440dc438b8c460f22271d1010c710d6f41c96a08cb7038c920441b8c4691021bdd23118e203c22f9c04b0bc617ca2b9e0b90bc519af148a938818706446d8881155a20d8a23dce7929d1174e4ac85d28c47b1c4b0c9119043237c4311847b018619ac42c949108626ce5228843b1dd215cd2cc844b50320deda9889590eb2c9e420d84e905e23ec4b98b2910cb64a456a8a2991592d1641989ab928c268a41c091e167a292c41ad849969e2ac444f8839286b702641fc93a91082038c08d441bd8e219ac23d87b136710def638866b08f66ce40618a991f5115ce00180c287572a6408d466b818619ce33981ebe3a21a2d4ac816303c75cc4758806305811a2fa98867363a28ee40b14673eb428dc4f108673391219ec30584f31d61030f11c80c361321a2c0f1ac712f2211ec311809946e2cfc427c92995b72756409d81b91ca241841b040c383c6082a345c1e344721a2d11c81e3018688e40f181eb58e25e44335acf91ae2188c3dc847b0cf29144b0c8df164f22b25a2ca5e928c220a49b0b4f11c222ba417083ab06a119ae0f1a23903d619accb498b10ae6030d11c81e303d6b1c4bc8837b0c461ee423d867948a253644a8acb12c3208646f8b2791592d1652f48b0928c220a48f0936125a2384452c82e123320d44830841b03721d441ad4573c472078c34541ebbe62034584cb02122f119af11cac712f22078c1bd866b06a2082d84c81eb3872154524c80c3a2f218ef6dcb3f08cd719ad11cac712f22078c23d841bb4e219e5a78ac4915d2d7e499caa2117d29e44f4ca11157c204ec7f08d3146e2cfc42d5e47122610dee1fc9c790b560dea335c4b303c7188d11c87b958e25e4488c8df14b3202458e883190276b3e40f1b0993e628a640f59c390cd60d44d38a98122f22b241989a2934b290e4ad493988cd771e42a884994932b5648bc84f95b724d6565c41eba23208646f880a122c207aa0f1e23958e25e458e880910276136e27c84da88f788e5638847b03c65e440dc80e30cd6106c048b1d1063204ecdb0441b8cd6b1c511c847b03c606e407197910c46418420d8ae921e20ca40c88db11ca2ace409d863b5ac1106e335ac714472078cbc88cf1083657a4a588e5139923d24061441bd8e288e40f1979108f606e48308cf1083619ac07186531e9204ec50497d157c22ee51b8b35121b211c2329d29946e119af11c81e358e25e4433591790ca615cd9f04653c472078d638979108f606e4329983101c6138a335e23903c6b1c4bc8847b037219ac1c5820b447211ec0f181b90ca660c563880e32f22188c3dc8091063215ccbe8a54944720d4524c80d138f2c36563897912c32092c0cca8d167125184414936114b20f6419c847122d2106c764424bc472b1c4bc885734b3292640689c796ab2b5644ac824a8717078d11cac712f2211ec0dc866b06a2194cc1880e30c461ee410c8df161327cc593c84c909c717651b88e510c85194f11c81e358e211ec0dc98510ca519aed3890611632a8042b941e3d8e2078c335843b63724c44271b26150320e2cb6c8a9919f225042749e8158e23ac552c861355228dc5a98a5990d0695456388431292258646f8b27918026cc5a2c9ab94bd2116ca30838110520be49b085312b7292642a48212871711ec335ac7125f2194e0718bb889c711ec335ac7125f2038c00441e38c46b1c442c847b53b2c6e40f18b2888f7188d11cac7108f621643dcb1b909c6078ee88806289c7188c23da2390f72c6e40e5447b88f65c64ae493c108f788e5638961908f65e44271a5b134e2394559c83515662078c105b0994202194c8bc41e38da2586488c821963a20c6409d958089c7b1c511c847b2f22138c0f1983150926d2450480910715078f11c847b09c6b1c4bc8a5d10132552511c847b4f42b1c511c847b2f2263242bda8510c15138f11c847b09c69e85638a23908f65e4542481e358e288e423d979101225864f34a1c106a224648bca1010d17082d84c41e38b069e441c544e3d8e288e4bc891192bf22fa460885d90c16aa0223df1b91d62b1c423d84e3637204cc0f1a3b90cb6b5a51e8aa9164c2a0659f8ac712c321a2a0f1f1b908f604cd63884e326225864a7482f1237274444a09e810cb6c605930b53103c6a065548868bc2021a0e4ac875889c7c6e4271447be37211ec75885190c66072a23dc66b63724c44758a2d10c26078cf64983129d29324fa0466b8cd6c6e47f0847b2d9119ee26c84ca8ce73944309466be372018a1c5ca0963a2160a031cfe11d6256843098633415212aa301ecb906224ee415946238c46180c0488e5150e2574475894b146e2cfc4774a4714f821cc469891315891180e311a23958e25e44301875900c644e52d446038c46b1c4301a819684228647e893d90715198e774adb91a710e2f6dc88f88c07b1c431186035522026410c8df11ff20e2d1b8a59922724a451b0ad5149328a642a89c39014293841f4438bd8e288e4774979088f797e4e88858b45c1)) (q (ReplayFast.packedGroup 6 0x13e461c92c966d2d3e42a982d166b214ed998aa088d670c64b98a2d112561acd23c84f903f653a2109d6713e721fe5188a2f1042524ae39c892b01d6248c341d831108630e426da82166d124ae18c92910e7224ac341895b2e622ee4b6c86ba8c87a9c51e48682844715a4098440b8446102a421c8430ab6220c3214583b4f2cd62421d5d91106c664421888346e10f2f19883ca9107220c39c92910b061d4c250aa090ab62fe439da41109f258a4b9894e951e26a4545cb3588ea7220c3a9873300c207c42ad81030e95016e5b088128ea71ce494888830b0613e439d95d90e6601840f8855b6af2040c5fc96292e621d4c02d47338e661ce494888830466160a3a9d11166b108cec1882330e7630e5504b36913f20b4599886ab4a51220e94887390e76220c3a9a41118b21c4c27585030b161ecc2659af100b604ea389c73b0ea604e462c871325221ce438d47538e264a4439c873b0ea624ec2bd85030b16132c4a5805b44b20b4402588fb0ef51d2eb588df88ef757643bd8bb892771ccc38985610e76280418c976150e23ac493c875ba8a216e2389d2910e721cec441871348221d6c27587b335e224ec09d475b89f2112c389873b18b211cc27c873904660b6435c875a91872c6591c88c28e271ccd184873a820714ec081471b88e6154c38d4443c8f2a1c248dc91b21a123eeb58a7d11bf11cee39d88fb0c86156a47dc8fb11061cecaecb1995bf212cc32984fa91f723ec2ad873b0c878dc50d0884389f24a656fc84c28367254d84c48fb8e7623ecaec8819633206cc42185d93d225a64321b1e09087576439db199103294e442195d934c2110c38980a33d41210eaec873b1032210d8ccadf90e9694e4a8488834012258c051856111b2236c6fca3490f321d0c3ed933092c7576439db1995bf223ec4b1a37092a76bc448deb694bb1258e94c8962908712cc39dc7390e76220c9488843123613ea421c8fb0e76210c48dc73909f2246a22dc6396a22b6c55f4473ba5221ce4aec873b09422c05504845b3ff21c044a9445b91f60c64948873908b6034a4b1c4f90f666bc409d4943e8b2bf24409418bc1b2070a421d2910e7204ed5b488428e77220d994477ba5221ce42bd858b587123ee47d83190ef508ce4ac823292b78ee4a8c82f112b653a247dd5d911f626a4d30873b0e724a4448580811dd21dcc0ed81210d0211cc61c818a8e777885a249a612f121cea47dc8fb0ef778851b8b2190ef6130a47dc739252223ec4a189629237156c278ad313af22fe415d891b16f1250e948873911062a6509092b112861dcc3e18ec10af6108c20049638e661ce494888fb1106576494887390ac2236484c9cf112c613ac42194190f65258e239b4c092871ce4948894292b75b65264495388e6130a441f29911051b6e39c929103c21b6a2bdc739252215ea4a5c5830af63282441c7631106d4c555494b1022665224a1e4c90ee524ee77481da92671ce4261492bba32162d264a3b9088123eee88858b477223ea491e3b908e6a98248dc53b66b1244eb9894e8921703ac2c54903d5e2c7e2279c4f309965dc2465c57b0b16232a47dc2f155b29464e6081da8ee75dc40898fb08eb71d6c2dc939908b21dca479f5e10b7123ae53894f88fc771c40ec847281a7034d2ec87e321a1238e159a56908b216e246de12155f2ccc402548d3ad627bc2445d3591115232e26584ab0bb1230f53c88bbafa20442459ccd91157516418890d90565228f8b4a35891376cc45f848939ca20d8a445d9191972a744a444883a192130a0c1f299030521ef94c8ea0832716440c94873a3a2098a435c1192d6200ca431c5530192012a42df29942c1214e050a10883371c8d94c876303364a44261440bdb7218ec12d84ea86f725641bd840b0b950e4ef58839290971f65474b0a89087160c2bd858b04910e4e30c83928a17188c2854393b8520e4a1a1dc2906851f0eaec87c28a177cc428541e3c772078a0b1f1d102c50a0e31182828697188c1a5432be9320caa381d0710e05164f17885929077188d0d44573a5e215ca395d1710e5520ce311840888372ac420d418babb2062a415c6234181208e311b4c88377188c0dd481b8c469e02409c6230cb10f0e54c83c28a77c46429d480ba3d2a5440a14803c6e2a1c427c92990dc51feea2c82ab0575054f10881528a9795c42a547f39a1215e23f5f59919b251623f1cc1949b1036e06d848908051ece2c187b28fb734c427947d38716ad223e5e7b153211f0eb58855b40111eef6dc825a8f67162c2bd98888ea704643a94573e3928c042b9a5888f57a9454e887d08467cdc40799979012608ccf1c8b010ac11def6fca1a10ef51e8ee3c81308f37100d8ec479388b20aca3c5dc2950f24fe23c1ea5909551d4eaecaab90ea51dee2ada2008ee794e5a08476b852640823b1c73907d51d6e9cca8f15bf2162a3a9c55b257117cfa2885f289f7160c27d474b81b215ea3a1dc7103b212aa39dd6590af63a02399ed314342156a309f4313e725e6467c86130e57c4c40544723e532096a38ddc490b151aae27cadb90d551c4e40cb1992d7294e4025470be522a6645c847038aa6252434946fb9ba26cc47bc46f39bd21a4a375dca10b151b2e36587588dc78f441b146db8a060d8cdb446d3bd2212aa111df3104451b2eeac92f88d87) (ReplayFast.packedGroup 6 0x256428141fb83f6920404c9ac160620e6c0fd8099358292046e0879b02f605cc4ac8403417233646fc9e3111551e6e0fda4811b8241c408c879b040626e21cdc1fb490237047dc970903f602641cd9ac0858727440d14563e062158c0bd435bb5220d6a0fdd67103f60aae43d9f2883f759c40fd8b210b6214cc860827b2d822a6581882ab058603c419d879283f707ecb384023d33222ea0fdf29946d207ec01184d283f707ec3f944d39d427ca20fdc1fb0336a3a545883331d425b04f94b03102e6082c0bd8463046271c44dc858905a2134a0fdd08142c261641cc9f296a12070c69446cbe522b5a426142db8ad2afe451c82da8fb77464fb487db226115af08895f9034509ee0cdb3608a872a6491091311db2150a3d5c7ab29110dcf508ac110346bf02195d18906562be44d4aa1158224bc40d1a2214ae20dcda88432ba31226a5508ac1125e2068c894a57106e51dcef6087728fc73c2440947d3c7e25c4426148938c62206a281f56901e2c9445f0801a86c70d8c281a2888737c0c5240486390c60e6c64c44f3828213658dc8a9941926004ad084f339122124449424b9f72c0c4b8447cba2a21c4493846c384060da248dc0a12792c444c0886615fb2124566c90f91262c184080a12962b2aba482c891b0dc21a2503886c30f96088248dd3c930221244498b11122c211456c881d140421b0e9e4849112622b8436196888297080c0d94603840678a230de4c90c36cce430141b3c7f23264d98909090c78d6422892e890873ba54d44603ae22180a465d1c157f11eee69880488ca7c0c4f8047cb90c213440e846c3d842cae40e89c688ec7b5a445d42638096006c131404385a2010cb888ed966b1102e205b4209177080c874466beb3226e227de3991701102f1e8840b52f2c8e427d866b11760d8c68caa590ec522ef4bcb239117513ee205a97964722c451588b5909f61b0c3e5b3911a320d8c45dcaf1117513eee8c87628f971b0ceb885e30f96012a021e2512c228962205dd396bf23c454bc93d95272cda54c8abc92d32a045244466bd2f2c8e45c0903167228e6541c85e30cd6012a3b1c4ab125779e43f4967886770aad57cb33921b20cec18842abd5f20aaca2c833b8ed20cea101c19b040624ac20886a32192096c3b1840a8457c1e41154203833624ac20890c90406c08439c84db06c6010a101c92b082243243b1825b040613ea495c19b12561eec32944b3c8327822209ead1082524ae4958d7109661eec7d088cb32c124ae49587bb0c7524ae49584b30f76210c43181b357d28dc494c84fb0296b7e5814a388829752642aca2f1108659c4eacb52109661eec27db0895bf28e249cc8f59416222648288071064272c51b8952942f24e8401988a883671eec0014863908624ada90884109661eed1b88ee92532130d844adf9471274649cc8da11eb2c0a505883a120a2946403895f108b600cd168a03110c65c64ae8881306668d4563493c9014206cceac814b0922114448d492b8f76082a22de3d1088512ce3dd84b2926700cc85c804a8f771eec94889328f771eec391845b19e20c64495838b108621043a8a59909b6d4841259f7126a215657d8add157d259c4a4cac913ab2c4c517887d338621f8c31caa6968b26ae4584860107020cad44084991e0281e413d47d3bab2afa57d893513ee2c3a41c58ac968b26ae430087d3070215ad440424b9086136da90845b12560c64420824b2f2233e540c86cb0eb28bc44a188590fc637824a1e55112862b22125c45b063224ac27c824b03f61f8c359486383726bc43fc47e383f61f8c439886b10c5092e42184db6a420c64495838b10829664125878b00b66384b8c86da8f17210d2cc8319108224ac1c584db6a42092d898845b19e21d451a8af9128e24f2525483815102b024a10878b12b67565aa084990aa2d404f5882cb3972004a4adc92b06320e2c26d88436a429664420824b5f2292a5440ac094b62a4c422db09935e24ba439c895b0c8679843418eb108e651455f88903273115af174a0792dd2cae4c1496891e0286e49f881510ad5092e92893f927227ce412587790372a765188b2794aa2a405178828346a2be44ab4afc931d2c9c5640a4a910522b040809a0160c2c5647ec81530ec26a64b74b2b945d25a220a9dad94422054cf5cb3d125a20b8d24c82ea88b7210c22d837b6a4224ac18c88410ea29664139892361d27dc42acafb15ba2afa5a8894993ab21cad178b3190c0202840cc83e91e026d441a1492392560c64491827308b6210c1bdb52110720c64495838b10821ce52cc859b0c266384b8c854b67024b242dc93990fc611cc2a9ad31067647450f888ea8c27c4c51a8af9128e2bf249e480a149520e04ac48613510269043c59d596a828bc456083215fb21264c50b5010bc263a41c984328b37254c5748293a8324342139c843125609ca22dc92b06329664421827309b6d48422d85595f62afa5a88949909c21caceac82930641116e18c892b0e72248c341884309b6d48418c884109f2116c2cd805a88b71ce422d895b1086136da90a599063224ac139884146a2be4525480eb0c25256e34187e292475e455b4976881d70c652ccb13134828bc4614445b9256116c495831909f258a4359ec490b375f442cd4273ace209cc0dc492b92561acc075892303f7)))) (q (q (q (ReplayFast.packedGroup 6 0x4ce7388133115202cc0a5884b1ce204cc454802b0bb67544295402b8296212c7388133115200ac2ed852a805700ac37dac991ce204cc454819b03660dc4299802b0df612cc368b280896739c409984b31151226e018a3e936b28f62099c1335892052c425889b38f2a1e517c86430a5607cc07188c302c6d2a420984c2913739c410181b34532060401586fb1ff2052c42589431136254c32183fb41b2c8e4461892b08b6130d438a4f90f06346481843fb80561bec738820303668a640c08ff91286226c4a9864341b2052c425ade90c460fec05da3316bf2200c29581f34b326bc4c9c957150e2246d2d8b3195811254e738820303668a656f4802b0df620eccb48952900700ac37d8e71040606cd14c81811ff2250c44da0d91005254e738820303668a644a9802b0df63fe56f4814b017607eca9ca4991076206cc5894712ad2044c1c0882949a2d7440b583ba92a700ac37d8ff91ce2080c0c093b15bd206cc71883e968b2bf244a9881b07f20fecd78814b109604cd62480993502138c411a2f90a56038c58ca84091578364455495387f66bc473881335bd200ac37d8ff9040606049d881b31c620fa56249ab9070254e5adc864323321544f34acc0829739c467881330296254c454412b82560fa20a5c2431ce2080c0d9814b03e614cc01586fb07f273e4768852b0c86b2643e084b390f6226a0a5d1f90c66190c01586fb07f639c564ca4992c82052a059c6330c8500ae738895b07a622a211dc23b00561d8c89ca3a88a271e4c34843cb97d231641e5495b8c7639c410181b3453206056dc895b0b22144d6ac8ef9016607cc0b1935909f2b3c2059e5995bd2d4e517c88bb093295e40cc9c395f92028440d83e92e3202ca289edb90266164428943fb82660fea4adce7107a67cc4454423b8e460fae1f5823b098507ee7b4b27118f104ce1298e71040606cc0c0867303e63ba409988a961f2112c03d86fb08228a644a1889b34d2d3c40fd4663e37253a2099c591109604cc331b3392e22256d27cb3595b72238a331c84b0cc646e425946638cc61dcc3e9891309851dce9a484d28cc7212d49886630ee60d4c0f98e710266228c1558e7111527cc517c890b1035198f498884b06a607cc73881331146190c33188a93e62224c485ef91495220cc0a5466386a607cc43d889b0bb6198a3b5c03145321dacd4c46638a6614ad8989d5909522c25a2c902109161bea3b9c35303e639c409988a30ee6a4c512891b90cc61bec4858643095622a443d889b0a6696c40f98e7152d2066c0d98d9900628a643b5ad10895796c47388ff90c62114c018814a92178f4448587828cc71dcd12883530ec6198a3b9d3490ee612ac259cee902411dce9a487d329d20484b9886d314810d4e73c934906a639443b943539ce204cc73c93490ad60d4c199864311464c842ec8c11116614ad2cc83f9516222a4f989d59104620ed1a894710df64f241c0b4210932226d6ac86d1096504ce774813363729724e8896d909563ac2099f1b90266130c3e9847b117678824a9c95305250fee8689b312f31144e289ac4891971b444654633e53234223b9c7d36a920cea3d5c7ab1822064556886330ee51eaef4c8c090ad5044ec548c7931b2c702451c113114507ce67c9b3109d1228e45181f30f5607ec44da45107f622a2295df3936621fe2425f43136629762451c7ab03e64ba4bdc81135f729144454884b1145004e101888082271ead6dc971903e61eada10920945a28b2408992990895044e08987631a711eaeb8c87ab2f72004d60c47abae3207ec3d580131ba11eae0fd971936623de4009d039092622a20f9c1f303f6190cb2886fb03e6190c0fdab59113679644549719002641c5a74852b0f55004e0f981fb0c86ad64009889b913650423d5d6f169d20a443d5815a83e783e4bdc96515832796445496f156b2bee4b8c81f369d2148a0f9d7b941f2ad657dc96515832004e9ec801303f607cc321f4d936626442009d7b941f207cef2c88a9059207cc524495bc9f20c4236dcd490da630822a5e5d11166c4220e1c1c36a12152c3c5dc710345192e7a893194301022ef88adb968421acc0458fd10c951ace48c8cb88b87170d2b8879a92374f2448da56086c7096c225891967e24a65438ad6906c51fce878811a9197232d5bc4943dbd2250a0d5cab103551f2f64887ca89a7134d8b0479bd8221e6a0d1c1f10345134e5a881a28677ace40d14793b9e2068a201cb11034505ce17481a28f37a8440d1451bd0e215ad08882036311002f91c800a8357a7e589881ab31c10fee3ec8f3945a2cfc5a9892095332044a155de5150e118cf7cc86328cf77944d38867b280215aa33dde511da2a8858d0a1c10cf66202455f479629114ce10187eb03010faf8e883ea84f724a413d98590b651fae2d887eb0a65024ec7881a28057130c45d84f900551fae3f5809336f214ed9b444ab8a3212aa3f5c5b132f203c42dd85b1247241c43f5807919b2c16413d88aa911752c444541fbd4326cc526c466be4a219ac07844b3896689621b5e2b106d522ce45981fb69325784b608ab1218218e2459c8b303f67d4455882ab293122ce1cd81fb13d22ac4e1885b1606265e407888b307f650e505c8cd91bf2abe428da8a09167c0c42d880f132f272442dd827b11650ace159b3588737) (ReplayFast.packedGroup 6 0x6b841b1871901b6136c9a888c311a24fe40cd836965b2232d68ca459045611a4ab88199387209ed64448cb89b6ae22115d2d949a2a16444895793eb21e8d690436389b64d44461aa2881b7136c9a880db0822230c468ac9906c61c623d1c4db26a2230c2c04223a1e290441b981088bf77a643ed856a8747076437d44db89b6230c468826109b61c6406883a34432a8e42fd88c311a238e483c8813044651c4ab4a599002638a226dc3a34432a8e42fd88c311a2136c21887a30026088c2089f315bb21b0cf8880fb0456232c09842238bf641e44bc86c11025136e3d188c311a224641d1a219547217ec71c907909b6b764f98881328e2a1c5600b3014b62088a26dc4db02c6c0823d1c8c311a28be42189e690f450e8e46188d11122934496c9f592af2a1641d185730e32102d68c81c32832a3820e1c8c311a215cc13587188ae70e8c2fd80d10ae625e4a389569070220a4b548f5910d28b249fc843110121b0a2b9c8c311a257442b980d10bf6106c40993f95632070cab843a38ae6230c46885fb1c7241e409883a32ae2d424418abf9660251c424d93f91046106d6ec824b0e310e8e448a4d125b27d64abca859074649a2009cd990d85126eae881c28747230d4a045738f4615cd17c84308ae70fe446188d12ba21b242b585736bb2a10568c45fb91862344b8c85fb0e3254e52a8813144320e8c1fca2f96bb2a1e4218ad1927f2150d42043a38bf61c6406897190c4641e44bc86c361c223242fdc8c311a27c442fda21961b204c41d1add959d208af9f884db6a6208ac215c16300450e8e2fda21954727cc446188d13e2241e44bcadb967e21acc361a5991eb28a6588883a307d117ef6dc88c311a2022da1092090bf5150e6449e790f35230e96ca4d150b22244abc9f5911866a242a1acd126a1150e2a180da919738e483c88b327f2604596c9d511195150e2a192d949a2a16444895793eb2230cd44842b2e3259440988d41093510ae215a2195932230c98880132d523d6452482c91a621d6d3e04013d9324b65268a859112255e4fac88c3351260e41c08c195a32090c738907912f20fe504880136ba110afab8b27931f2b264b5498d101424064a308e7125b2934542c88912af27d644619a8945e210acc548ac90a66126e60cad188a6793c4c10819b1101230f42c88913eb29344abc92d91186a38429987b126a114ce299a8593eb24b6526888912af2230d470b1c11c7241e424db1695a321fad6ec98a91272098c328843b46d20305024960907f210c409893f957f20ecc368832a88771fad6ec85332de221ec38c842b4431098e3f5add92792028413184112de221ec7cc871964f28862131c7eb5bb203050249609086204c49fcb131076612a4195c32b4431230e461935104c60f643f5add908762a658b88e3920f225e4774849304861b0c178971907f28a655cca1496ba110ee245843a9187230da78ad189187210c8dc826315324c44461935110f614ac77482f1124234c470c835b0b063b02295d6090a5691c4d1048c39532230c329add93e62230cd1080a31532194d6eca4111cf210c48dca93104c64c4436181cb006234c57c482c30f36d5e495c848307f26de4229a5b10125230e54c826310e64c449fc88c35bb2c0c42b1808300961dc40bd408382323b0469881ca91872a64131887323720f658b88e3911868864b58a57100960b0c241882360a2020c9f4ab990705120eb8c90390fa2626438c48c39532098c1ecb1711c729144461b05101064fa55cc81ca84c7098c9a887b1090655c21c1cee92f91230f22888228907a1644489f5949a255e496cb1c104c64d44241a21948a2a8e4461add945e22a640199e0124421645a78ad1948224fe4411a35101427cc47ccafd91eb20dc406483689187098c9a8a85911227d65268957925b20e0c461426384c6036e3f5add884c7120d10c853350b22244faca4d12af24b658e0b0010856150e1e9871887670564eac83b308d110af858b27931f2b26421596a886571fac029add90877b26438c4483890621ec9a84483d0b27d6496ca4d1112255e446184835bb210ec418832b1c7241e454c9f310a865c6440d9471660200cd5fca2b10261120e21d8831065638e483c848304c6104406887191f721445a28813157f219449e487b12ae22a6406d8369029622cc9fc98114741052f55c884b0295098e241843b0656a1644489f5949a255e496c82631185120eb8c90390a223ee438c4263953220c471c907904c651c5980abf902628ac400d913084c7204da7888b30ca6b46221dc43b5bb27bc491885d10f62d3c4ab8ad191532098a21dc43b090604c4f2c832b50b22244faca4d12af24b658e0a2f13de23d6414185913c0204ca241c32b09061c642098a895bb1104e0689039103655a441496a91eb291e549c4483e8a2120a461c7b151c10cae04c87b12ae20cad23c85428ae7a1e5aec9c7945f24fe568c81310ae610c20f9df311d71190e101937083471e6c878b1c96852d5e408483330346012d11444b38b86904442592b90f16aae400d82688dc7c604371a8708df71e4dabc452baf9282441d5a4110f3641a2015e5b14872024a425c46b2462212a3c5c1d90f15212e23596b13de211acb589e11003611e4668b4610f151a4e00d825155721a4cc34414b8036cb42059c17365c1)) (q (ReplayFast.packedGroup 6 0x1a8cf389b791c9118ce459a411245219eef4c8b490f351a4e91488b30347aae4051407380e648a435185e301d101ce20888b324521e24d10a41120e201ccf4c9c7103b21e2c0d192b96af23365198833344b216259f84073be0222ca2d9ede9109622cd58c92e93442c26404c92290f12b344bdc4093d26296c521480929097256442588b30b6603c42dd80731165212e45085c38ba622ca339c2030ce6a8e59fc85c31166ac651fc884b1111170e339aa39563222cc101b3f947f2212c2e186928ce7b7a41018c98880771c40ec840283c7644431884e88fc704cd7ec45f38e02134a2a1efb11b32080c75c40fbd9f202a47f8464b8c860f2a361c6c301f6192a321c0fb2d1121ae07d86c350c1030e36180fb4301256e07d86c353c1124e3619a0090471b0d09446e38d860aa2231c6c368d10f2e361b0608117b66431cafd157d10f8fab483e30cd503ee07d808b07967dc42318951669203ec371882369c103ee045882364220f2cfb884635a81022e04580fb0926030c4ad40fb87967dc407d80b13e6221ad1a880a15bd26184321408b90d6be4525483cb3ee2188d17c808a92b703ec058882364220f2c4ad9f7090d721acbf883cb3ee203ec058ade93e62204ce3c8543656121ae24983cb3ee203ec058ade90f6264e40619f3145f2204a249c49310d65fc2249cdd90796d3c4fb840c387967dc437180e340a2118c4a88a990fe516ce8d8846b0b6521ae411b21108c61d022a1c3cb3ee2118c4a8a2f90a8503ee411b21101f61b8a2a1e0516bb21eac6ec482387967dc4371882301c6188d5e88ab945f2022c9bc852138c20f2cfb886e31046038c311a2f901160a04a38a90135f21e6da3ca4790a86942443597f09047118c4a886e307967dc4411b2b101865c6481ca5512fe26be58dca5812e4200058c09e790926130a061c0c340a217cc1e59f710c468be406887e30115208e2f983cb10467dc2061c5f307967dc4061b2b1104754e441140c388c6254437186e920c2078c06145f387967dc42319e4890d70f2cb944873953221cc43585f28dc71b8d02884630ce625423d5ce796bf21eaa371f53927220f2cfb8862353f2010414094710dc66384208846300f62542371c3cb3ee2118c4a8b5892e32118c4a883cb3ee29025438a2d12fe297e4f2cb2b10dc6124ebc4878287972ae509883cb40a2124d254867b2722c4c40ac86328cf7124d25483cb40a22ae509882035601124e249b211173219ec6ec820300a6d002045cab93092190a249c493272228c423189510cf637641e5a05157a22ae40acb06909264e44518867b18d1124e518867b1bb20f2d020467b8cf60f2d028846312a2af4455ca13123f2080d94c849326e2aaa4b8c80311b32cac568893790a4215a524c848b642118cf6888d990c8519ee33d8633656119ee67883cb5be2c6a41e5a051272245c433d99390116c4c4231895157a22ae4368b1790a961ea233dedf1079681449c89171626233c55e88ab908a2152d4c443cb879664e594c80c11bb219ec231924912a119ef8b497f08797ca641e5825964228564d7c846312a219ed9588ab91ec24e44b3086512792a4843f580b08797190c23189515372ca259589ae127220fe55e88ab9079688c4290887b35f21b458bcab5909e65fc21e5c8e9011721ecd7c446388c6814404583cb1f91022e1e59f71011622cd6f4aa39563202c4d7c99390966222a045c46340a2022d958a9810116cac4fb883a308c6814458c851b3542222f5b48dd881177dc4045888b6422208f5e88ab938f2034524c86291025222f66897f10796b7c4231a0511232222c1f5408bdbe2c364a9c9e5935f2c84404597f087970f2c4119af965327dc55b4acd135e23764bf899393c626dc4d0485e323a20a8a1e5f2993ee20e8c1e5993910466be43b580b13c62d5a56c443cbe5326bc4fb8476be5327dc4d78b21110466be594c9f7108c681443b5993907964e45908820326e20dc4c08b11165327dc56f4882335f2104566897f13c62106d43ca3512792028424881935fb10f2f94c9f7135e264e44119af909360e8f66897f08ed754e43b54823e5327dc410193715b72256590880b145329545888b22968b2bf2594c9f7108226bc4c9caa3908c6814441588131046cac41fcb5d959a24e446ec97f101c6046d20883cb07451daf164b2b088c7118d94c820326e200c54d88ab94262118c6cc817126f2148598c93c957a28da41fca1612fe230646ec93010bb6cac49c888e948426be4029b21088c7080c9b8a1313ee220ccfb89af13272a6c4101937159a25fc423180b10ed605e564881228ed7c4456f48031157284c4208adb9642220cd17c8d9945321dad98c845335f20284b8c83e91eb26822091e9b16be284c40914463b5e264e566897f156d237654d8b5396be284c44acb03132f2118d0b8819b2722a7e40208123a8f251a4091841883370c2485c846a919751a420c46fb83b271c437d40c382c6030a361c6c31196066d6ec83630862036c96ca4d150b22244abc9f590f466a2426d93511186234483c897941e2c444009a29930e2a5a40cc9c3930822c24050ad19594222cc3f048cb8262066d6ec83630862036c96ca4d150b22244abc9f590f466a2426d93511186234483c86c31211066e26d87eb26a10d8e26d9351118623441cc84db26a2) (ReplayFast.packedGroup 6 0xd2cc81eb5aa21a2c75c872303161844201b3f91016326593c81f30d66206d1a880a139121e6c4d4885347f1202e3458c9903e63ae4359881b28e20e057c8a4a946a202849e48ad117a22204405a9210356b0241a5a10909463c0563094d14f120f2a201c6110d163ae400181eb0e46062c64c81f30d66206d7c8a4a95bd2b5452cc840317a22205604883b4b62110d6b84403b4d2050c07c418b92b201ea135c5b90a27144c9cc410b9e62066e6188cc109a24764d58819b27a11bef1fc885bb5e2b3e20a1c68b1d72d3c566887b11fe2b3e41b9a3f88d671acc0a1885b47f1050e3458eb90d6603e481c861102864f640a1868b1d721acc07c90390c2279656b881f32e32b7a473886fb0fa221a44188bd15802b544510948102151ace0a186b347f278c43458eb92e3209ac30895395ae2100c0c546b3ae321a2c75c9af12b92b3e20a1c68b1d72cfe52a8a45161b203e56b881430c221acd19884fb0096c1e400546b38c221acc3458eb956d23fc20a1c68b1d72c3656b8971958021a2c75ca45101f2954430881430d67902567c4143bc52b5445e8868b1d72914407ca5510c22b7a473881f3110242440c0ac910286d1641f48f593e22b6e435941438c462c259e486d90285042e3458eb901f2042d6b8882320729144308b3f969e2b3447f8887359f1208e3458eb91036638587c8bd159a23fc41b9acf88df71a2c75ca87938f22f452c4ad708fe7904437d87f29197b544465a3714b32208a465ed510d163ae517c88391dd2140d67cb3f104160d64208adb948e232640c08ff10c22c9e44a1a551050693c45a0813348227c041d59e9918924ae2411c44b0c221a2c75ca90128e20e051a880a15f920345498a2f92122a8e4568b53112b232640c0894315824e045a095990b2204ccc74882353528ae567c835940f23fc416583ab6ab221af24cad7084a71a2c75ca2f92122188c568a599297287451b8b3f1041685e477484115b7232640c0acf90c22c9e4129ac914aa2a404285886b60a206c44654853980242420d5e9f91ff2a7c52a881ab103624c4429a35086e72a645dc837348224b04910817b19920e0a0bde4110f363d021d5e3310755140e94c80230ec644e5694af811d61172e2e582030a06d5a40bd866b0bd60f8c794a0d923011fae459a91104066c823fdf01914b1256e4ad8e088807100d138446bb8f21685aec835115d26a85544856a8cb743c432d43eb84b60faa11df29967e201ec11d40f384060602425c01b46e1144ef1c86da89f75fa427d43abc8227c04f4c86fa86d71b6d43844fbd2f213ea391e2f90e4522af91ca0d906d622aa391c0991082038d1b093a907f21c8d5d0a4110756d5e408d9f608e471c8c04c884146c24ea41fc851300951c8e04ca3612752c8e458c884107f25fa56d08691096289e462c84810f05012f91c8b190096130ce10451381328d849d4b23910820fe51e89f492f22046c6f0400bc7a2002a025f239163214a4025a8a918b2ab243f487830a25094f2a8aa391026250cab495992ef2b0c4414846302d76d440b5828290b71a2c75c87b101f11a2e345885b01f28fe57e8825359f11a2f94cb3f104762a64f60b5310d16008c3b1b2488477d4c54cc87230475006f99c94b111751eee54c87bb2261046f208b39139320164e94ab410235066f1e083ca84470724111801b0335210e878ab088567cce494c82b290f721ec421b03110f6210c459884b01e665e403c846b0ee2116418487fa9097210c425a33902f5212e208884b0fd6170ce18887b10860ae4459b1d91eb216ec00882031bd226056e88eb955f237e56ac9e9938e207641ec92b911b220c43c981608fd71fac421487b9086212c2e187eb2891170e2e188439086398443d98c09087210c45983d30482126c1e9884b1166b664339b5111832afa44d4879b2fc119ce1e98843048222cc339aab90f16028cf80467390960f4c4598843048219cd1988af921e2150d7d883f9482219ec95ca4f104865ac52b8855b1d7214ed57c807338e200ac2a8a4990626b742015da1104327ba40cc9c390c0245851ec802b34b114ef278884b04820ae44599a11043214edacc80e93ce2b74434d9b79493215440cc86013532024d1ec42439166904433d92b9061214ecf7843d390b60f4c1218843116673e5048b0b165323a85a6888b118321ee454ca9491dd224854d49ff90c35210e42588b32932210d84c818360925ee460c85db46b1060e42594991086c264459a09146b2306442d97b89087212ca4c88b310866304974a96141228d658b481832f71210e4259499249221ec54c88b304868244e7ca94912427fe442188b3412273e41e9b2990c35212e45980995bd2ac64425922925d216cd1acb4f109365ee2189c8b314320c4c051806b6a1203a528488d30bc61e6c95c83c319b21aad3e048d3916637a42f188d3009516cf6f4ab1910964ba404c92290b6619ce459a4110cf6d5e43c5811a8b67212d6f485b356324ba4459a411013248a4339867b03464ae233dc67b116519ce339a0f11096b7a445990f10b521d6519883f90d2616cc04c9229057293c5acca3b1627214ecf389b7901d2b7a558c92e9013248a445982193a9250240cc86013de220ccc24a57101251a4e2d9ade95632212c97488b348220264914867341e21a4c31992b96b32))) (q (q (ReplayFast.packedGroup 6 0x2aa365c20304d61b2c101811b13628dc400d833b6181046e520a91902321b6a365c20336120b6431186cb46e2046c72885aa823708ec101851345a2188c365a37167e23ba4208811b0716080c289a2d12e3215c52d880f30a86206d6f4a3515f220285254864b035221ea325e5b104066124465487b87d23d659b492992d32130a2a1c23b0406232d87485595f62a3242a180310a02cc6430091610d166965258887b31d26b441108ac16922192a08dc23b07f28d8442095411d220dcc08d46cb8476080c289a2d12e3296c446580f34b32b5a40b186cb0986008c2e48bc96a6247c523c8e9107720e2c208ab210406232c07987231036be452548501503221640d489428c4708ec10188cb2932188c305803346e2d4c4208862b48020b6528c81631d628b44ca087590b9296c48f8a479163261249148f0900b518ae3158eb1380218ac369823b1d111b4e315803346e2182c261b2911df21b4c2dc9e395352028c40946d380668dc430584c31df218ac101a91920120464409974902e626a2315c2030c7608ed2d880336a6210451b8a5990c165264101826b28a28b44b8c862b66d21b4c36d84288c57080c135945145a275e4019b53146e25704315b41148f2d2845dc9c710676006a315c23b0066d4c4101b33904d65144ae0ac1945a25c652d8841146e29664a4c8599046282c52dc92290c561e0cd54462b84769664a4c820341f2006c41d833b4f5100ce30580330c561a8410186db215118ae3158eb08067182c101a4010c1626c42d5d2990985182e10194b10c16b5a4b4c826b46e2cfc45208c6100e216aa305ceb141123ac430584d30e6234c528c9399546200ca305cee93a32b4a59f8a8711d6252c53e0a4715b722c64aa888b31bf29ee4305489b84766bc4a4c4813d0e23ac53e086f166b122ce11d949911664c4507cac192a721d64318862367d2080c46580310d4675242d488131076be44a38956910a2c54596ca4a966020e04414889b47b2ad84419b55912d2a4c4331b09901528ba423182cb6b924fc59bca2b90186190c181a3291fd25d4400c82f36102cae416d46639dd2198a459c23b116648a424d97c08c77290436da2808a2794642899b008d1702848b0a29930c221eed08887b4961192f8c89d690c95232e465868b1d7218ed9fc82fb105632644ac83eb5aa2168c5e8a8790836be45254a1e90c46094cd4c48cb8c76cfe44158c9912b20fac465463b8c7603e43458eb903d6b34567c463b8c7620ac64c95d1043518ee418863b0c221a2c75c85cb5ae254e524c85d317a2a1e406881bb28e2cc0401ca5b13252a1c493cb3688b97174c41585cb1931174e41585d31931118e23181d29057a90417d441b8d163ae431d86114aa2a8e4068841b520220ac4098bd15aa2b5c5aec81431fe203e43d582230df50bee17db3f910b68fe41cd8c9903d6b3e4065a35101421a2c75cade90c76184406886b35ae207cc44083e910763d652cc85b966d28dc4c948703321281820f9c6b35ae20bed9fc885b47f20e6c64c81eb59f2032d1a880a10d163ae56f4863b0c2203440f98bb90de61e2c95c870349e20fa441d8f594b32b10414546b385f6cfe442da3f9073632640f5acf9019651c5980a35101421acc3458eb95bd218ec30880d106d691e47ac855350e20fa52d8a4f1110205ac0f984ba8de71e2d06886f281971acc3458eb90c761844068841b01962f441fcb5d938f2196d6688ff15ae222ac07c439b85f6cfe442d839b47f10daf23cadc906d6cda22e5c9590b95216e3458eb903d6216a0f9c1f30f3505ae31d86110d163ae4418b4795ae271e4a9042fb85f63264105c95904160fac281b53085f7424417d863b0c221a2c75c80d103d6b3e40b5a3f90536a404065882b5aa2038c1fcb5d95ae21fcc7f8429b8c76184593c81eb59f205ad1fc82fb0d163ae52a880d115a28d44ab480a110522b249c0829b2b321644c7484931fb2ada56688ff105d60eac435416b8d166bc475c42fb9ce21a2c75c863b0c2203445e8888150f2250a32dc68b1d72d764391a2f90cb63fc231dc63b5b72112c281b3f08c77b6e431d825b02c5032e3458eb90d66206a0f9d0910ae21a2c75c862315a257c497880e30e46168c64c81815bd21acc0f9881b46a2be44050a4a90196184417d97792b3205ad1ec9a9903663e649c09b5107961b8d444809b0f768fe204dc09b0d163ae43118ad11ad2088569c864339b242c40a182d28f77032c308868b1d724bc439185a3193207cc359881b46a202840c081b32702cfe56f48f991eb27a64c84a5710d324ac20d9cad10d163ae42b8909101c64bc439185a31932060435981f30196184417d816b1036be4525495f13d3274642c881b33e021eec07d416bc3a252e40b542fb819618443458eb925e21c8c2d18c9903e61acc40da3510142b7a40c09e9921221f8d7ec8321204216447acb3f9321295c434c8cd082d7206cab4882946a28904bbc9599586205ac1e582fb0186142c13c810b50621b0c01d819a82179f64085450b8ff6142a065c0cb4b3218ea065c68b1d724bc439185a3193207cc359881b5f2292a407195f10c468f64d4c80cb1196cfe20f5c48b000696640f5ad510d163ae4391818b0c22100d9fc8c9903e61acc40daf9149528d440508623101696c51eca1e92be24e044d481b29017) (ReplayFast.packedGroup 5 0x232c079949911522be5464868b3872112d6e8a4995a124a842a896715ab2210c185484b8c46080c13589b11095188e31186db6a62cfc56b4842a8db708ec36db3691eb2188c101863b361201c45dc88f31132144c36584110dd6140d0bca37102c61d8c385808a8dd7080c311863b0a268b4436db36908223d64b8c9b0900e22ee447988990d9603cc375a47969428dc50bc83f3098639444e080e3026600a2375c23b0406188c31d851345a21b6d9b49631361201c45dc88f320a21b2d6bca3d10dd60fcf160ac488db7080c311863b0a268b44d848071177223cc82896d10d965a6436d86eb07e64a651b8b4a11df247c415948f391e61a8d9b448f389022c65a50b3f108228dc50bc97190406144d9309b0900e2226482886cb01e63d644798e511382140c07188b3026704cc14181e30c62164da6c4503847652642ac85930c711a8e2408b1969428dc41018513361201c4828969911e74a6437546238c461b2d43895d149823ac43f488f30de21a8d69481630a06028c45d48f387e6402447946a384769304351a87116325744758b1b92e321b2c730820311968dc50bc9299098658e444d813330c2d1657e4881b09c204aa40dc81b35026bc4235489ba5d2226d84c412b84761a8c7308203119603cca4c85590c7222a55f4add151922be47cc8593493272c409595291e621f2c4ad46239d62080c31181734a3290049cc913946e291c59f8417384761b2c31183f30b22a1c4b8c8eb11cc2080c46580f314829f04804a43902e63ba403d848b0b722ee51b884116832d7847aca5995a52058c45da47924f2154c1ed83331312010c30188810426696562c8e211612bf24d5c886310361faa311ceb10c462ee4398a7c12db235e4269a37103b63be424588e366b1188e11d86cb02e6b12404541738406722452081730c46a4642dc9e390005188ee4482030232000eba4ad2900051b2e3658eb10c466c042dc94512012a46483881194ad23ac419189333d3271c42f984c325328dc4051cef966b1188e3658eb105124e64f1c86cb1d62188c10180a301561f6c18d832302c67464e448d31480237e4af485fb0bb236c4d188f488637188c36580ab3c72028d4388eb1667279850cca0390ad687259ac8df950720c6c15d9a9118210c6f41c831b05751f6e75887db0646866442547db9d6207643ed4323cf823ba54d4a3716522b4a40ed40ab847678e4051a4391eb2a1c4758820301e663258dc95d1163293043f49551245237e4351b411483202ad1b083230f362e8484c9d088647080c4658b410c060fa5a2c8331161268a4248832334b102ae0b1856b1b628dc42ec9a312532)) (q (ReplayFast.packedGroup 2 0x3ac4f3094512e6216e49cc80b35b0108ee11d862304b610443658e61040603cc135945113620b65168a3712e329664425833b00c669c42b58bb9076209c44658e0110761f8d624b45967c2bf2440d483b84761b2c730a0f910768aa2465c23b0d96188c101826b05b2212c19d89b146e269c52cc825b0822) (ReplayFast.packedGroup 0 0x105c20b0d96080c31194b10476)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okPos : (runProg 7 (evenMask 217) (sPos,get4 sPos 0) pPos).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b

theorem readAllFits {f : Nat → Bool} {s : Store4} {a : List (Nat × Nat)}
    (valid : Good4 f s) (ok : fits4 s a = true) {d : Nat}
    (hd : Sat f (mkLits 64 d)) : ∀ i, Sat f (mkLits 64 ((a.getD i (0,d)).2)) := by
  induction a with
  | nil => intro i; exact hd
  | cons p tl ih =>
    rcases p with ⟨j,w⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    intro i
    cases i with
    | zero =>
      change Sat f (mkLits 64 w)
      rw [← ok.1]
      exact valid j
    | succ i => exact ih ok.2 i

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  intro h48 h52 h91 h93 h117 h122 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have sharedGood : Claims4 f sShared := ⟨⟨⟨⟨⟨⟨Z2269,Z189,(R Z2430 u112 112),Z141⟩,⟨Z2762,Z3837,Z3566,Z141⟩,⟨Z1760,Z1417,(R u57 Z3122 57),Z141⟩,⟨(R u70 Z1947 70),Z4151,(R u65 Z1673 65),Z141⟩⟩,⟨⟨(R u6 Z647 6),(R Z2376 u112 112),Z4125,Z141⟩,⟨Z2303,Z875,Z3982,Z141⟩,⟨(R u71 (R u65 Z115 65) 71),Z3510,(R (R Z2645 u116 116) u123 123),Z141⟩,⟨Z3376,Z1744,Z2253,Z141⟩⟩,⟨⟨(R u71 Z301 71),(R u48 Z2230 48),Z141,Z141⟩,⟨(R u52 Z2663 52),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u52 Z2655 52),Z141⟩,⟨Z3996,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R (R (R u91 Z1373 91) u95 95) u123 123),Z141⟩,⟨(R u6 Z1923 6),Z552,(R u70 Z1086 70),Z141⟩⟩,⟨⟨(R u71 Z730 71),(R u93 Z1514 93),Z4103,Z141⟩,⟨(R u65 Z31 65),(R u57 Z2924 57),(R u57 Z2956 57),Z141⟩,⟨Z440,Z3422,Z3735,Z141⟩,Z3181⟩⟩,⟨⟨⟨Z1168,Z1774,(R (R Z601 u5 5) u29 29),Z141⟩,⟨Z4155,Z4050,Z972,Z141⟩,⟨Z2243,Z3980,Z1736,Z141⟩,⟨(R u57 Z2947 57),(R u70 (R u65 Z68 65) 70),(R u91 Z926 91),Z141⟩⟩,⟨⟨(R u57 Z2929 57),Z4004,(R u93 Z1511 93),Z141⟩,⟨Z3875,Z1789,(R u65 Z23 65),Z141⟩,⟨Z2112,(R u57 Z2070 57),(R Z3929 u117 117),Z141⟩,⟨(R u71 Z302 71),(R u121 Z2100 121),Z3953,Z141⟩⟩,⟨⟨(R u57 Z2917 57),Z3264,Z1733,Z141⟩,⟨(R Z2220 u123 123),(R u121 Z2098 121),Z4056,Z141⟩,⟨Z1533,(R u70 Z276 70),(R u71 (R u70 Z345 70) 71),Z141⟩,⟨Z2038,Z2374,(R u127 Z2427 127),Z141⟩⟩,⟨⟨Z2263,(R u7 Z287 7),(R Z4135 u117 117),Z141⟩,⟨(R u71 (R u70 Z344 70) 71),Z3920,Z3372,Z141⟩,⟨(R u71 Z309 71),(R u65 Z22 65),Z4022,Z141⟩,(R u127 Z2424 127)⟩⟩,⟨⟨⟨(R u71 Z2002 71),Z2138,Z3378,Z141⟩,⟨Z1610,(R Z4006 u117 117),(R u57 Z2499 57),Z141⟩,⟨Z3958,Z577,Z472,Z141⟩,⟨(R u65 Z405 65),(R Z1002 u116 116),(R u121 Z2106 121),Z141⟩⟩,⟨⟨Z896,Z1829,(R Z2381 u112 112),Z141⟩,⟨Z3183,(R u57 Z3111 57),Z4025,Z141⟩,⟨Z1741,Z4121,Z3569,Z141⟩,⟨Z3866,Z3984,(R (R Z1317 u89 89) u122 122),Z141⟩⟩,⟨⟨Z3861,Z2192,Z4110,Z141⟩,⟨(R u121 Z2529 121),Z557,Z3946,Z141⟩,⟨(R Z2217 u123 123),(R u71 (R u65 Z127 65) 71),Z3881,Z141⟩,⟨(R Z1634 u95 95),Z2547,Z3661,Z141⟩⟩,⟨⟨(R Z1637 u95 95),(R Z2646 u123 123),Z3335,Z141⟩,⟨Z3957,(R Z1849 u116 116),Z3823,Z141⟩,⟨Z2753,Z579,Z4012,Z141⟩,Z3619⟩⟩,⟨⟨⟨(R u70 Z1940 70),Z3380,Z1798,Z141⟩,⟨Z3900,Z1777,(R u7 (R Z298 u5 5) 7),Z141⟩,⟨Z3858,Z4126,(R u57 Z2076 57),Z141⟩,⟨(R Z2272 u112 112),Z421,(R Z1850 u116 116),Z141⟩⟩,⟨⟨(R u65 Z32 65),(R u65 Z1684 65),(R u70 Z679 70),Z141⟩,⟨Z3715,Z442,Z3432,Z141⟩,⟨Z3940,Z1525,Z1827,Z141⟩,⟨Z3388,Z3995,Z2139,Z141⟩⟩,⟨⟨Z2722,(R u1 Z16 1),Z3992,Z141⟩,⟨Z3954,Z4060,Z2233,Z141⟩,⟨Z1626,Z1716,Z886,Z141⟩,⟨(R u6 Z1069 6),(R u93 Z1513 93),Z2257,Z141⟩⟩,⟨⟨(R u57 Z2953 57),Z459,(R u57 Z2949 57),Z141⟩,⟨(R u70 Z272 70),(R (R Z2591 u116 116) u122 122),Z3943,Z141⟩,⟨(R u70 Z674 70),Z3927,Z3960,Z141⟩,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨Z522,(R u71 Z311 71),Z947,Z141⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z3359,Z141⟩,⟨Z3756,(R u7 Z1965 7),Z3979,Z141⟩,⟨(R u70 Z1089 70),(R u7 (R u1 Z101 1) 7),Z3434,Z141⟩⟩,⟨⟨Z555,Z1746,(R (R Z2589 u116 116) u122 122),Z141⟩,⟨(R u57 Z2067 57),Z3373,Z3873,Z141⟩,⟨Z2264,Z1847,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z141⟩,⟨Z2758,Z863,(R u6 (R Z264 u5 5) 6),Z141⟩⟩,⟨⟨(R u127 Z3294 127),(R u65 Z821 65),Z878,Z141⟩,⟨Z3966,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u70 Z1102 70),Z141⟩,⟨Z4035,(R u91 Z942 91),(R u48 Z3276 48),Z141⟩,⟨(R u71 Z1152 71),(R u57 Z3013 57),Z2797,Z141⟩⟩,⟨⟨Z3908,Z1419,Z474,Z141⟩,⟨Z2301,(R Z2219 u123 123),Z3974,Z141⟩,⟨(R u52 Z2650 52),Z1801,Z3320,Z141⟩,(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R (R Z2641 u116 116) u123 123),Z4129,Z431,Z141⟩,⟨Z3959,Z4021,(R u65 Z824 65),Z141⟩,⟨(R u65 Z1682 65),Z2796,Z1778,Z141⟩,⟨Z3382,Z3922,(R u70 Z670 70),Z141⟩⟩,⟨⟨(R (R Z3207 u122 122) u125 125),(R u65 Z21 65),Z1707,Z141⟩,⟨Z1390,(R u71 (R Z314 u69 69) 71),Z3928,Z141⟩,⟨(R u71 Z1148 71),Z1413,Z3433,Z141⟩,⟨Z2143,(R u91 Z519 91),Z1392,Z141⟩⟩,⟨⟨(R u91 Z1411 91),(R u48 Z3283 48),Z2577,Z141⟩,⟨Z3981,Z4147,Z3615,Z141⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),(R Z3208 u125 125),Z2706,Z141⟩,⟨(R u7 Z286 7),(R Z2592 u122 122),(R u52 Z2656 52),Z141⟩⟩,⟨⟨(R u70 Z1091 70),Z4032,(R Z3970 u117 117),Z141⟩,⟨Z437,Z2259,Z3762,Z141⟩,⟨(R Z2327 u125 125),Z3967,(R u48 Z2342 48),Z141⟩,Z2209⟩⟩,⟨⟨⟨Z4026,Z3859,Z1492,Z141⟩,⟨Z4009,(R u65 Z828 65),Z3713,Z141⟩,⟨(R u48 Z2458 48),Z1388,Z4123,Z141⟩,⟨Z3918,(R u48 Z2236 48),(R u57 Z2952 57),Z141⟩⟩,⟨⟨(R u48 Z2387 48),Z3968,(R u127 Z2425 127),Z141⟩,⟨(R Z2328 u125 125),Z2194,(R u91 Z506 91),Z141⟩,⟨Z2363,Z4114,(R u7 (R u1 Z89 1) 7),Z141⟩,⟨Z1292,Z1526,(R u65 Z25 65),Z141⟩⟩,⟨⟨(R u1 Z373 1),Z2117,Z4099,Z141⟩,⟨Z3803,(R u91 Z1403 91),(R u48 Z2461 48),Z141⟩,⟨(R u70 Z661 70),(R (R Z1318 u89 89) u122 122),Z3710,Z141⟩,⟨Z1387,Z3944,Z3956,Z141⟩⟩,⟨⟨Z2724,Z1698,(R u71 Z717 71),Z141⟩,⟨(R u57 Z2918 57),(R u91 Z929 91),(R u65 Z837 65),Z141⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),(R u70 Z279 70),Z141⟩,Z3739⟩⟩,⟨⟨⟨(R Z2378 u112 112),(R u48 Z2459 48),(R u65 Z1676 65),Z141⟩,⟨(R u65 Z1681 65),(R (R Z1319 u89 89) u122 122),Z2214,Z141⟩,⟨(R u91 Z510 91),(R Z1000 u116 116),(R u57 Z3002 57),Z141⟩,⟨Z3863,Z1293,Z3948,Z141⟩⟩,⟨⟨(R u121 Z2522 121),Z3906,Z3158,Z141⟩,⟨Z4120,(R Z2379 u112 112),(R (R (R Z1560 u27 27) u29 29) u63 63),Z141⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z3930 u117 117),Z2251,Z141⟩,⟨Z3934,(R Z417 u89 89),(R (R Z2642 u116 116) u123 123),Z141⟩⟩,⟨⟨(R u57 Z3110 57),Z567,Z1194,Z141⟩,⟨Z3337,(R u7 Z706 7),(R u121 Z2093 121),Z141⟩,⟨Z3916,(R u52 Z2649 52),(R u6 Z1920 6),Z141⟩,⟨Z2329,Z4020,Z469,Z141⟩⟩,⟨⟨(R u70 Z664 70),(R u57 Z2506 57),(R u52 Z2667 52),Z141⟩,⟨Z451,(R (R Z1320 u89 89) u122 122),Z578,Z141⟩,⟨Z3733,(R u7 (R u6 Z318 6) 7),(R u70 Z274 70),Z141⟩,Z2335⟩⟩⟩,⟨⟨⟨⟨(R (R Z3101 u122 122) u123 123),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z3961,Z141⟩,⟨Z892,Z2361,Z880,Z141⟩,⟨(R u121 Z2102 121),Z4001,(R Z4005 u117 117),Z141⟩,⟨(R u70 Z1100 70),(R (R Z2644 u116 116) u123 123),Z3973,Z141⟩⟩,⟨⟨Z457,Z2639,(R u91 Z1407 91),Z141⟩,⟨Z3708,Z3994,Z1290,Z141⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z3942,Z3445,Z141⟩,⟨(R u57 Z2919 57),(R u65 Z403 65),Z2064,Z141⟩⟩,⟨⟨Z3945,Z3990,(R Z2323 u125 125),Z141⟩,⟨Z3616,(R u70 (R u65 Z67 65) 70),(R u57 Z2914 57),Z141⟩,⟨Z1306,Z3983,(R u91 Z1402 91),Z141⟩,⟨(R u127 Z2849 127),Z575,Z3860,Z141⟩⟩,⟨⟨Z1693,(R u52 Z2657 52),Z4100,Z141⟩,⟨(R u52 Z2661 52),(R u57 Z2955 57),(R u6 (R u1 Z40 1) 6),Z141⟩,⟨(R u57 Z2922 57),Z3303,(R u57 Z2496 57),Z141⟩,Z3052⟩⟩,⟨⟨⟨(R Z2274 u112 112),Z4156,(R u48 Z2332 48),Z141⟩,⟨(R u121 Z2516 121),(R Z2166 u122 122),Z2191,Z141⟩,⟨(R u48 Z2456 48),Z1523,(R u48 Z758 48),Z141⟩,⟨Z4138,(R u48 Z3280 48),Z4165,Z141⟩⟩,⟨⟨(R u57 Z2954 57),(R Z1851 u116 116),(R u71 Z723 71),Z141⟩,⟨(R u121 Z2942 121),Z2145,(R u70 Z277 70),Z141⟩,⟨(R Z628 u69 69),(R u91 Z1406 91),(R (R Z1053 u69 69) u117 117),Z141⟩,⟨Z856,(R u57 Z2921 57),(R u70 Z1103 70),Z141⟩⟩,⟨⟨(R Z1638 u95 95),(R u127 Z2420 127),(R u91 Z1409 91),Z141⟩,⟨(R u57 Z2948 57),Z3718,(R u91 Z512 91),Z141⟩,⟨(R u65 Z830 65),Z3317,Z3319,Z141⟩,⟨Z3991,Z931,(R u65 Z33 65),Z141⟩⟩,⟨⟨Z3989,Z1174,Z1375,Z141⟩,⟨(R u70 Z676 70),Z3760,(R u71 Z1155 71),Z141⟩,⟨Z3758,(R u71 Z2004 71),Z1784,Z141⟩,(R (R u1 Z18 1) u5 5)⟩⟩,⟨⟨⟨(R u48 Z755 48),Z3564,(R Z2325 u125 125),Z141⟩,⟨(R u91 Z1410 91),Z3707,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z141⟩,⟨(R u71 Z303 71),(R u70 Z278 70),Z3491,Z141⟩,⟨Z3998,Z1800,Z2382,Z141⟩⟩,⟨⟨(R u48 Z2383 48),(R u65 Z409 65),(R u65 Z26 65),Z141⟩,⟨Z2265,(R u70 Z1951 70),Z569,Z141⟩,⟨Z3180,Z550,(R u70 Z1944 70),Z141⟩,⟨Z1393,Z4010,(R u57 Z3001 57),Z141⟩⟩,⟨⟨(R u57 Z2950 57),Z3328,(R (R (R Z3100 u116 116) u122 122) u123 123),Z141⟩,⟨Z187,Z574,Z580,Z141⟩,⟨(R u93 Z625 93),Z188,(R Z2537 u117 117),Z141⟩,⟨Z1522,Z3759,Z4150,Z141⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1794,(R u70 Z667 70),Z141⟩,⟨Z2232,Z315,(R u70 Z1949 70),Z141⟩,⟨(R u65 Z399 65),(R u70 Z1093 70),Z884,Z141⟩,(R u7 (R u1 Z99 1) 7)⟩⟩,⟨⟨⟨Z466,(R Z2168 u122 122),(R u57 Z1225 57),Z141⟩,⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u48 Z2389 48),Z141⟩,⟨Z1795,(R u91 Z935 91),Z4137,Z141⟩,⟨(R u70 Z1938 70),Z1291,(R u57 Z2497 57),Z141⟩⟩,⟨⟨Z1730,(R u57 Z2951 57),(R u71 Z727 71),Z141⟩,⟨Z3965,Z3437,(R Z1846 u116 116),Z141⟩,⟨(R u91 Z516 91),Z3620,Z4038,Z141⟩,⟨Z3184,(R u93 Z616 93),(R u6 (R u1 Z36 1) 6),Z141⟩⟩,⟨⟨Z1394,Z1742,(R u127 Z2422 127),Z141⟩,⟨(R u127 Z3297 127),(R u48 Z749 48),(R Z2377 u112 112),Z141⟩,⟨(R (R (R Z3102 u116 116) u122 122) u123 123),Z1775,(R u91 Z933 91),Z141⟩,⟨Z563,(R u127 Z2850 127),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z141⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u65 Z396 65),(R u70 Z677 70),Z141⟩,⟨(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R Z840 u89 89),Z3570,Z141⟩,⟨(R u121 Z2109 121),(R u57 Z2072 57),(R u57 Z2923 57),Z141⟩,(R Z787 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z1670 65),Z1520,Z4061,Z141⟩,⟨Z4046,(R u71 Z1991 71),Z3902,Z141⟩,⟨Z894,Z3789,(R u127 Z3291 127),Z141⟩,⟨(R u91 Z1408 91),(R Z1848 u116 116),Z1613,Z141⟩⟩,⟨⟨(R u91 Z503 91),(R u70 (R u65 Z62 65) 70),Z2299,Z141⟩,⟨Z1312,(R u48 Z2234 48),Z1721,Z141⟩,⟨Z468,Z3876,Z3075,Z141⟩,⟨(R u121 Z2107 121),Z1395,Z1415,Z141⟩⟩,⟨⟨(R Z2164 u122 122),(R u71 Z1146 71),Z1391,Z141⟩,⟨(R u93 Z1041 93),Z2573,Z3835,Z141⟩,⟨Z937,(R u7 Z285 7),(R u48 Z2330 48),Z141⟩,⟨(R u57 Z2928 57),(R Z2270 u112 112),Z1786,Z141⟩⟩,⟨⟨Z3976,Z4041,(R u70 Z1946 70),Z141⟩,⟨Z4003,Z1421,Z3384,Z141⟩,⟨(R u70 Z1950 70),(R u121 Z2528 121),Z1416,Z141⟩,(R u48 Z2224 48)⟩⟩,⟨⟨⟨(R u91 Z1405 91),Z3806,Z1754,Z141⟩,⟨Z4111,(R u71 Z1999 71),Z3611,Z141⟩,⟨Z164,(R Z4159 u117 117),Z3925,Z141⟩,⟨(R u70 (R u65 Z66 65) 70),(R Z2275 u112 112),(R u93 Z1512 93),Z141⟩⟩,⟨⟨Z3719,(R u48 Z2460 48),(R u48 Z2341 48),Z141⟩,⟨Z4130,Z1481,(R u1 Z376 1),Z141⟩,⟨(R u70 Z273 70),(R u6 Z257 6),(R u121 Z2523 121),Z141⟩,⟨(R u70 Z271 70),(R Z2326 u125 125),Z928,Z141⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 Z2003 71),Z141⟩,⟨Z2723,(R (R Z3209 u122 122) u125 125),Z845,Z141⟩,⟨Z2193,Z1493,(R u65 Z27 65),Z141⟩,⟨(R u93 Z1508 93),(R Z2222 u123 123),Z434,Z141⟩⟩,⟨⟨Z3955,Z4011,(R Z4160 u117 117),Z141⟩,⟨(R u6 Z1074 6),(R u121 Z2096 121),(R u48 Z2240 48),Z141⟩,⟨Z1420,Z3179,(R Z790 u112 112),Z141⟩,Z2372⟩⟩,⟨⟨⟨Z1763,Z4002,(R u48 Z2235 48),Z141⟩,⟨Z3962,(R u7 (R u6 Z317 6) 7),Z771,Z141⟩,⟨(R u70 (R Z280 u69 69) 70),(R Z2169 u122 122),(R u57 Z2074 57),Z141⟩,⟨Z1307,(R u71 Z714 71),(R Z495 u27 27),Z141⟩⟩,⟨⟨Z3898,Z1494,(R u70 Z1095 70),Z141⟩,⟨(R u91 Z1404 91),Z3415,Z2141,Z141⟩,⟨Z463,(R u48 Z2242 48),Z4042,Z141⟩,⟨Z1780,(R Z1001 u116 116),Z4030,Z141⟩⟩,⟨⟨Z3439,(R Z1636 u95 95),Z2231,Z141⟩,⟨Z1386,(R u48 Z2229 48),Z4029,Z141⟩,⟨(R (R Z2588 u116 116) u122 122),Z3854,Z4113,Z141⟩,⟨Z3947,(R u6 (R u1 Z42 1) 6),Z4134,Z141⟩⟩,⟨⟨Z1952,(R u6 Z1918 6),(R u71 Z310 71),Z141⟩,⟨Z2252,Z3904,(R u71 Z1993 71),Z141⟩,⟨Z3926,Z2278,(R Z3969 u117 117),Z141⟩,(R Z789 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z1418,Z4096,Z141⟩,⟨Z551,(R (R Z3205 u122 122) u125 125),(R Z1003 u116 116),Z141⟩,⟨(R (R Z3103 u116 116) u123 123),Z2140,(R u70 Z668 70),Z141⟩,⟨(R Z2271 u112 112),(R u71 Z721 71),Z141,Z141⟩⟩,⟨⟨Z1427,(R u6 Z255 6),(R Z2167 u122 122),Z141⟩,⟨Z3801,Z556,Z3722,Z141⟩,⟨Z3375,(R u48 Z2345 48),Z3914,Z141⟩,⟨(R (R Z1901 u69 69) u117 117),Z2226,Z141,Z141⟩⟩,⟨⟨Z3936,(R u48 Z2228 48),Z1687,Z141⟩,⟨Z2223,Z3833,Z4133,Z141⟩,⟨Z998,Z2365,(R u7 Z1967 7),Z141⟩,⟨Z553,Z3993,Z141,Z141⟩⟩,⟨⟨Z1295,(R u91 Z939 91),(R (R Z2593 u116 116) u122 122),Z141⟩,⟨(R u93 Z622 93),(R u121 Z2104 121),Z2258,Z141⟩,⟨Z4116,Z3277,Z3874,Z141⟩,Z1727⟩⟩⟩⟩,Z141,Z141,Z141⟩
  have sharedFinal := (runProg_sound (st := (sShared, get4 sShared 0)) 6 217 (init4 sharedGood) ((init4 sharedGood) 0) pShared).1
  have defaultValid : Sat f (mkLits 64 0x7c8364192099) := Z2269
  have B := readAllFits sharedFinal commonOk defaultValid
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h120 : occ 120
  · have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
    have u56 := (R u120 Z2859 120)
    have good : Claims4 f sPos := ⟨⟨⟨⟨⟨⟨⟨(B 0),(B 1),Z35,Z35⟩,⟨(B 6),(B 8),Z35,Z35⟩,⟨(B 9),(B 10),Z35,Z35⟩,(B 11)⟩,⟨⟨(B 12),(B 13),Z35,Z35⟩,⟨(B 14),(B 16),Z35,Z35⟩,⟨(B 17),(B 18),Z35,Z35⟩,(B 19)⟩,⟨⟨(B 20),(B 21),Z35,Z35⟩,⟨(B 22),(B 23),Z35,Z35⟩,⟨(B 24),(B 25),Z35,Z35⟩,(B 26)⟩,⟨(B 28),(B 29),(B 30),(B 31)⟩⟩,⟨⟨⟨(B 32),(B 34),Z35,Z35⟩,⟨(B 35),(B 36),Z35,Z35⟩,⟨(B 37),(B 38),Z35,Z35⟩,(B 39)⟩,⟨⟨(B 40),(B 41),Z35,Z35⟩,⟨(B 43),(B 44),Z35,Z35⟩,⟨(B 45),(B 46),Z35,Z35⟩,(B 47)⟩,⟨⟨(B 49),(B 50),Z35,Z35⟩,⟨(B 51),(B 52),Z35,Z35⟩,⟨(B 55),(B 56),Z35,Z35⟩,(B 57)⟩,⟨(B 58),(B 59),(B 60),(B 62)⟩⟩,⟨⟨⟨(B 64),(B 66),Z35,Z35⟩,⟨(B 67),(B 68),Z35,Z35⟩,⟨(B 69),(B 70),Z35,Z35⟩,(B 72)⟩,⟨⟨(B 73),(B 74),Z35,Z35⟩,⟨(B 76),(B 77),Z35,Z35⟩,⟨(B 78),(B 79),Z35,Z35⟩,(B 81)⟩,⟨⟨(B 82),(B 83),Z35,Z35⟩,⟨(B 85),(B 86),Z35,Z35⟩,⟨(B 87),(B 88),Z35,Z35⟩,(B 89)⟩,⟨(B 90),(B 91),(B 92),(B 93)⟩⟩,⟨⟨⟨(B 94),(B 95),Z35,Z35⟩,⟨(B 96),(B 97),Z35,Z35⟩,⟨(B 98),(B 99),Z35,Z35⟩,Z35⟩,⟨⟨(B 100),(B 101),Z35,Z35⟩,⟨(B 102),(B 103),Z35,Z35⟩,⟨(B 104),(B 105),Z35,Z35⟩,Z35⟩,⟨⟨(B 107),(B 108),Z35,Z35⟩,⟨(B 109),(B 110),Z35,Z35⟩,⟨(B 111),(B 112),Z35,Z35⟩,Z35⟩,⟨⟨(B 115),(B 116),Z35,Z35⟩,⟨(B 117),(B 118),Z35,Z35⟩,(B 119),Z35⟩⟩⟩,⟨⟨⟨⟨(B 120),(B 122),Z35,Z35⟩,⟨(B 123),(B 124),Z35,Z35⟩,⟨(B 125),(B 126),Z35,Z35⟩,(B 127)⟩,⟨⟨(B 128),(B 129),Z35,Z35⟩,⟨(B 130),(B 131),Z35,Z35⟩,⟨(B 132),(B 134),Z35,Z35⟩,(B 135)⟩,⟨⟨(B 136),(B 137),Z35,Z35⟩,⟨(B 139),(B 140),Z35,Z35⟩,⟨(B 141),(B 142),Z35,Z35⟩,(B 144)⟩,⟨(B 145),(B 146),(B 148),(B 149)⟩⟩,⟨⟨⟨(B 151),(B 152),Z35,Z35⟩,⟨(B 153),(B 154),Z35,Z35⟩,⟨(B 157),(B 158),Z35,Z35⟩,(B 159)⟩,⟨⟨(B 160),(B 161),Z35,Z35⟩,⟨(B 162),(B 163),Z35,Z35⟩,⟨(B 164),(B 165),Z35,Z35⟩,(B 166)⟩,⟨⟨(B 167),(B 168),Z35,Z35⟩,⟨(B 169),(B 170),Z35,Z35⟩,⟨(B 171),(B 172),Z35,Z35⟩,(B 173)⟩,⟨(B 174),(B 175),(B 176),(B 177)⟩⟩,⟨⟨⟨(B 178),(B 179),Z35,Z35⟩,⟨(B 180),(B 181),Z35,Z35⟩,⟨(B 183),(B 184),Z35,Z35⟩,(B 185)⟩,⟨⟨(B 187),(B 189),Z35,Z35⟩,⟨(B 190),(B 191),Z35,Z35⟩,⟨(B 192),(B 193),Z35,Z35⟩,(B 194)⟩,⟨⟨(B 195),(B 196),Z35,Z35⟩,⟨(B 197),(B 198),Z35,Z35⟩,⟨(B 199),(B 200),Z35,Z35⟩,(B 201)⟩,⟨(B 202),(B 203),(B 204),(B 205)⟩⟩,⟨⟨⟨(B 206),(B 207),Z35,Z35⟩,⟨(B 208),(B 209),Z35,Z35⟩,⟨(B 210),(B 211),Z35,Z35⟩,Z35⟩,⟨⟨(B 212),(B 213),Z35,Z35⟩,⟨(B 214),(B 215),Z35,Z35⟩,⟨(B 216),(B 217),Z35,Z35⟩,Z35⟩,⟨⟨(B 218),(B 219),Z35,Z35⟩,⟨(B 220),(B 221),Z35,Z35⟩,⟨(B 222),(B 223),Z35,Z35⟩,Z35⟩,⟨⟨(B 224),(B 225),Z35,Z35⟩,⟨(B 227),(B 228),Z35,Z35⟩,(B 229),Z35⟩⟩⟩,⟨⟨⟨⟨(B 230),(B 231),Z35,Z35⟩,⟨(B 232),(B 233),Z35,Z35⟩,⟨(B 234),(B 236),Z35,Z35⟩,(B 237)⟩,⟨⟨(B 238),(B 239),Z35,Z35⟩,⟨(B 241),(B 242),Z35,Z35⟩,⟨(B 243),(B 244),Z35,Z35⟩,(B 245)⟩,⟨⟨(B 246),(B 247),Z35,Z35⟩,⟨(B 248),(B 249),Z35,Z35⟩,⟨(B 250),(B 251),Z35,Z35⟩,(B 252)⟩,⟨(B 253),(B 254),(B 255),(B 256)⟩⟩,⟨⟨⟨(B 257),(B 258),Z35,Z35⟩,⟨(B 259),(B 260),Z35,Z35⟩,⟨(B 261),(B 262),Z35,Z35⟩,(B 263)⟩,⟨⟨(B 264),(B 265),Z35,Z35⟩,⟨(B 268),(B 269),Z35,Z35⟩,⟨(B 270),(B 271),Z35,Z35⟩,(B 272)⟩,⟨⟨(B 273),(B 274),Z35,Z35⟩,⟨(B 275),(B 277),Z35,Z35⟩,⟨(B 278),(B 279),Z35,Z35⟩,(B 280)⟩,⟨(B 281),(B 282),(B 283),(B 284)⟩⟩,⟨⟨⟨(B 285),(B 286),Z35,Z35⟩,⟨(B 287),(B 288),Z35,Z35⟩,⟨(B 289),(B 290),Z35,Z35⟩,(B 291)⟩,⟨⟨(B 292),(B 293),Z35,Z35⟩,⟨(B 294),(B 295),Z35,Z35⟩,⟨(B 296),(B 297),Z35,Z35⟩,(B 298)⟩,⟨⟨(B 299),(B 300),Z35,Z35⟩,⟨(B 301),(B 302),Z35,Z35⟩,⟨(B 303),(B 304),Z35,Z35⟩,(B 306)⟩,⟨(B 307),(B 309),(B 310),(B 311)⟩⟩,⟨⟨⟨(B 312),(B 313),Z35,Z35⟩,⟨(B 315),(B 316),Z35,Z35⟩,⟨(B 317),(B 318),Z35,Z35⟩,Z35⟩,⟨⟨(B 319),(B 320),Z35,Z35⟩,⟨(B 321),(B 322),Z35,Z35⟩,⟨(B 323),(B 325),Z35,Z35⟩,Z35⟩,⟨⟨(B 328),(B 329),Z35,Z35⟩,⟨(B 330),(B 331),Z35,Z35⟩,⟨(B 332),(B 334),Z35,Z35⟩,Z35⟩,⟨⟨(B 335),(B 336),Z35,Z35⟩,⟨(B 337),(B 339),Z35,Z35⟩,(B 340),Z35⟩⟩⟩,⟨⟨⟨⟨(B 341),(B 342),Z35,Z35⟩,⟨(B 343),(B 344),Z35,Z35⟩,⟨(B 345),(B 346),Z35,Z35⟩,(B 347)⟩,⟨⟨(B 348),(B 349),Z35,Z35⟩,⟨(B 351),(B 352),Z35,Z35⟩,⟨(B 353),(B 354),Z35,Z35⟩,(B 355)⟩,⟨⟨(B 356),(B 357),Z35,Z35⟩,⟨(B 358),(B 359),Z35,Z35⟩,⟨(B 361),(B 362),Z35,Z35⟩,(B 363)⟩,⟨(B 364),(B 365),(B 366),(B 367)⟩⟩,⟨⟨⟨(B 368),(B 369),Z35,Z35⟩,⟨(B 370),(B 371),Z35,Z35⟩,⟨(B 372),(B 373),Z35,Z35⟩,(B 374)⟩,⟨⟨(B 375),(B 376),Z35,Z35⟩,⟨(B 377),(B 378),Z35,Z35⟩,⟨(B 380),(B 381),Z35,Z35⟩,(B 382)⟩,⟨⟨(B 383),(B 384),Z35,Z35⟩,⟨(B 385),(B 386),Z35,Z35⟩,⟨(B 387),(B 388),Z35,Z35⟩,(B 389)⟩,⟨(B 390),(B 391),(B 392),(B 393)⟩⟩,⟨⟨⟨(B 394),(B 395),Z35,Z35⟩,⟨(B 397),(B 398),Z35,Z35⟩,⟨(B 400),(B 402),Z35,Z35⟩,(B 404)⟩,⟨⟨(B 405),(B 406),Z35,Z35⟩,⟨(B 407),(B 408),Z35,Z35⟩,⟨(B 409),(B 410),Z35,Z35⟩,(B 412)⟩,⟨⟨(B 413),(B 414),Z35,Z35⟩,⟨(B 415),(B 416),Z35,Z35⟩,⟨(B 417),(B 418),Z35,Z35⟩,(B 419)⟩,⟨(B 420),(B 421),(B 423),(B 424)⟩⟩,⟨⟨⟨(B 425),(B 426),Z35,Z35⟩,⟨(B 427),(B 428),Z35,Z35⟩,⟨(B 429),(B 430),Z35,Z35⟩,Z35⟩,⟨⟨(B 431),(B 432),Z35,Z35⟩,⟨(B 433),(B 434),Z35,Z35⟩,⟨(B 435),(B 436),Z35,Z35⟩,Z35⟩,⟨⟨(B 437),(B 438),Z35,Z35⟩,⟨(B 439),(B 440),Z35,Z35⟩,⟨(B 441),(B 443),Z35,Z35⟩,Z35⟩,⟨(B 444),(B 445),(B 446),(B 447)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(B 448),(B 449),Z35,Z35⟩,⟨(B 451),(B 452),Z35,Z35⟩,⟨(B 453),(B 454),Z35,Z35⟩,(B 455)⟩,⟨⟨(B 457),(B 459),Z35,Z35⟩,⟨(B 460),(B 461),Z35,Z35⟩,⟨(B 462),(B 463),Z35,Z35⟩,(B 465)⟩,⟨⟨(B 466),(B 467),Z35,Z35⟩,⟨(B 468),(B 469),Z35,Z35⟩,⟨(B 470),(B 471),Z35,Z35⟩,(B 472)⟩,⟨(B 473),(B 474),(B 475),(B 476)⟩⟩,⟨⟨⟨(B 477),(B 478),Z35,Z35⟩,⟨(B 479),(B 481),Z35,Z35⟩,⟨(B 482),(B 483),Z35,Z35⟩,(B 484)⟩,⟨⟨(B 485),(B 487),Z35,Z35⟩,⟨(B 488),(B 489),Z35,Z35⟩,⟨(B 490),(B 492),Z35,Z35⟩,(B 493)⟩,⟨⟨(B 494),(B 495),Z35,Z35⟩,⟨(B 496),(B 497),Z35,Z35⟩,⟨(B 498),(B 499),Z35,Z35⟩,(B 500)⟩,⟨(B 501),(B 502),(B 503),(B 505)⟩⟩,⟨⟨⟨(B 506),(B 507),Z35,Z35⟩,⟨(B 508),(B 509),Z35,Z35⟩,⟨(B 510),(B 511),Z35,Z35⟩,(B 514)⟩,⟨⟨(B 515),(B 517),Z35,Z35⟩,⟨(B 518),(B 519),Z35,Z35⟩,⟨(B 520),(B 521),Z35,Z35⟩,(B 523)⟩,⟨⟨(B 524),(B 525),Z35,Z35⟩,⟨(B 526),(B 527),Z35,Z35⟩,⟨(B 528),(B 531),Z35,Z35⟩,(B 533)⟩,⟨(B 535),(B 536),(B 538),(B 539)⟩⟩,⟨⟨⟨(B 540),(B 541),Z35,Z35⟩,⟨(B 542),(B 544),Z35,Z35⟩,⟨(B 545),(B 546),Z35,Z35⟩,Z35⟩,⟨⟨(B 547),(B 548),Z35,Z35⟩,⟨(B 549),(B 550),Z35,Z35⟩,⟨(B 551),(B 552),Z35,Z35⟩,Z35⟩,⟨⟨(B 553),(B 555),Z35,Z35⟩,⟨(B 556),(B 558),Z35,Z35⟩,⟨(B 559),(B 560),Z35,Z35⟩,Z35⟩,⟨⟨(B 561),(B 562),Z35,Z35⟩,⟨(B 563),(B 564),Z35,Z35⟩,(B 565),Z35⟩⟩⟩,⟨⟨⟨⟨(B 567),(B 568),Z35,Z35⟩,⟨(B 569),(B 570),Z35,Z35⟩,⟨(B 571),(B 572),Z35,Z35⟩,(B 573)⟩,⟨⟨(B 575),(B 577),Z35,Z35⟩,⟨(B 578),(B 579),Z35,Z35⟩,⟨(B 580),(B 581),Z35,Z35⟩,(B 582)⟩,⟨⟨(B 583),(B 584),Z35,Z35⟩,⟨(B 585),(B 586),Z35,Z35⟩,⟨(B 587),(B 588),Z35,Z35⟩,(B 589)⟩,⟨(B 590),(B 591),(B 592),(B 593)⟩⟩,⟨⟨⟨(B 594),(B 596),Z35,Z35⟩,⟨(B 597),(B 598),Z35,Z35⟩,⟨(B 599),(B 600),Z35,Z35⟩,(B 601)⟩,⟨⟨(B 602),(B 603),Z35,Z35⟩,⟨(B 604),(B 605),Z35,Z35⟩,⟨(B 607),(B 608),Z35,Z35⟩,(B 610)⟩,⟨⟨(B 611),(B 612),Z35,Z35⟩,⟨(B 614),(B 615),Z35,Z35⟩,⟨(B 616),(B 617),Z35,Z35⟩,(B 618)⟩,⟨(B 619),(B 620),(B 621),(B 622)⟩⟩,⟨⟨⟨(B 623),(B 624),Z35,Z35⟩,⟨(B 625),(B 626),Z35,Z35⟩,⟨(B 627),(B 628),Z35,Z35⟩,(B 629)⟩,⟨⟨(B 630),(B 631),Z35,Z35⟩,⟨(B 632),(B 634),Z35,Z35⟩,⟨(B 635),(B 636),Z35,Z35⟩,(B 637)⟩,⟨⟨(B 640),(B 642),Z35,Z35⟩,⟨(B 644),(B 645),Z35,Z35⟩,⟨(B 646),(B 647),Z35,Z35⟩,(B 648)⟩,⟨(B 649),(B 650),(B 651),(B 652)⟩⟩,⟨⟨⟨(B 653),(B 655),Z35,Z35⟩,⟨(B 656),(B 657),Z35,Z35⟩,⟨(B 659),(B 660),Z35,Z35⟩,Z35⟩,⟨⟨(B 662),(B 663),Z35,Z35⟩,⟨(B 664),(B 665),Z35,Z35⟩,⟨(B 666),(B 667),Z35,Z35⟩,Z35⟩,⟨⟨(B 668),(B 669),Z35,Z35⟩,⟨(B 670),(B 671),Z35,Z35⟩,⟨(B 672),(B 673),Z35,Z35⟩,Z35⟩,⟨⟨(B 674),(B 675),Z35,Z35⟩,⟨(B 676),(B 677),Z35,Z35⟩,(B 678),Z35⟩⟩⟩,⟨⟨⟨⟨(B 679),(B 681),Z35,Z35⟩,⟨(B 682),(B 683),Z35,Z35⟩,⟨(B 684),(B 686),Z35,Z35⟩,(B 687)⟩,⟨⟨(B 688),(B 689),Z35,Z35⟩,⟨(B 690),(B 693),Z35,Z35⟩,⟨(B 694),(B 696),Z35,Z35⟩,(B 697)⟩,⟨⟨(B 698),(B 699),Z35,Z35⟩,⟨(B 700),(B 701),Z35,Z35⟩,⟨(B 702),(B 705),Z35,Z35⟩,(B 706)⟩,⟨(B 708),(B 709),(B 710),(B 711)⟩⟩,⟨⟨⟨(B 712),(B 713),Z35,Z35⟩,⟨(B 714),(B 715),Z35,Z35⟩,⟨(B 716),(B 717),Z35,Z35⟩,(B 718)⟩,⟨⟨(B 719),(B 720),Z35,Z35⟩,⟨(B 721),(B 722),Z35,Z35⟩,⟨(B 723),(B 724),Z35,Z35⟩,(B 725)⟩,⟨⟨(B 726),(B 728),Z35,Z35⟩,⟨(B 729),(B 730),Z35,Z35⟩,⟨(B 731),(B 732),Z35,Z35⟩,(B 733)⟩,⟨(B 735),(B 736),(B 738),(B 739)⟩⟩,⟨⟨⟨(B 740),(B 741),Z35,Z35⟩,⟨(B 742),(B 743),Z35,Z35⟩,⟨(B 744),(B 745),Z35,Z35⟩,(B 746)⟩,⟨⟨(B 747),(B 748),Z35,Z35⟩,⟨(B 750),(B 751),Z35,Z35⟩,⟨(B 752),(B 753),Z35,Z35⟩,(B 754)⟩,⟨⟨(B 755),(B 756),Z35,Z35⟩,⟨(B 757),(B 758),Z35,Z35⟩,⟨(B 759),(B 760),Z35,Z35⟩,(B 761)⟩,⟨(B 762),(B 764),(B 765),(B 766)⟩⟩,⟨⟨⟨(B 767),(B 768),Z35,Z35⟩,⟨(B 769),(B 770),Z35,Z35⟩,⟨(B 771),(B 772),Z35,Z35⟩,Z35⟩,⟨⟨(B 773),(B 775),Z35,Z35⟩,⟨(B 776),(B 777),Z35,Z35⟩,⟨(B 778),(B 779),Z35,Z35⟩,Z35⟩,⟨⟨(B 780),(B 781),Z35,Z35⟩,⟨(B 782),(B 784),Z35,Z35⟩,⟨(B 785),(B 786),Z35,Z35⟩,Z35⟩,⟨⟨(B 787),(B 788),Z35,Z35⟩,⟨(B 789),(B 790),Z35,Z35⟩,(B 791),Z35⟩⟩⟩,⟨⟨⟨⟨(B 792),(B 793),Z35,Z35⟩,⟨(B 797),(B 798),Z35,Z35⟩,⟨(B 799),(B 800),Z35,Z35⟩,(B 801)⟩,⟨⟨(B 802),(B 803),Z35,Z35⟩,⟨(B 804),(B 805),Z35,Z35⟩,⟨(B 807),(B 808),Z35,Z35⟩,(B 809)⟩,⟨⟨(B 810),(B 811),Z35,Z35⟩,⟨(B 812),(B 813),Z35,Z35⟩,⟨(B 814),(B 815),Z35,Z35⟩,(B 816)⟩,⟨(B 817),(B 818),(B 819),(B 820)⟩⟩,⟨⟨⟨(B 821),(B 823),Z35,Z35⟩,⟨(B 824),Z2269,Z35,Z35⟩,⟨(R Z2430 u112 112),Z3933,Z35,Z35⟩,Z2762⟩,⟨⟨(R u65 Z412 65),Z1760,Z35,Z35⟩,⟨Z4107,Z3641,Z35,Z35⟩,⟨Z4151,(R u65 Z1673 65),Z35,Z35⟩,(R u6 Z647 6)⟩,⟨⟨Z4125,Z368,Z35,Z35⟩,⟨Z3982,(R u120 Z3305 120),Z35,Z35⟩,⟨(R (R Z2645 u116 116) u123 123),Z1518,Z35,Z35⟩,Z3351⟩,⟨Z2253,(R u127 (R u120 Z2837 120) 127),(R u57 Z1226 57),(R u57 Z2915 57)⟩⟩,⟨⟨⟨Z3901,(R u71 Z301 71),Z35,Z35⟩,⟨Z478,(R u48 Z2230 48),Z35,Z35⟩,⟨Z141,(R u52 Z2663 52),Z35,Z35⟩,(R u48 Z2386 48)⟩,⟨⟨Z3997,(R (R (R Z3099 u116 116) u122 122) u123 123),Z35,Z35⟩,⟨Z3780,(R u52 Z2655 52),Z35,Z35⟩,⟨Z3996,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z35,Z35⟩,(R (R (R u91 Z1373 91) u95 95) u123 123)⟩,⟨⟨Z552,(R u70 Z1086 70),Z35,Z35⟩,⟨(R u57 Z2493 57),(R u71 Z730 71),Z35,Z35⟩,⟨Z3864,(R u93 Z1514 93),Z35,Z35⟩,Z1860⟩,⟨Z1836,Z2770,Z4103,(R u65 Z31 65)⟩⟩,⟨⟨⟨(R u48 Z2022 48),(R u57 Z2924 57),Z35,Z35⟩,⟨(R u57 Z2956 57),Z1639,Z35,Z35⟩,⟨Z440,Z2201,Z35,Z35⟩,Z35⟩,⟨⟨Z3181,Z2395,Z35,Z35⟩,⟨Z1774,Z4155,Z35,Z35⟩,⟨Z972,Z3935,Z35,Z35⟩,Z35⟩,⟨⟨Z3980,Z3879,Z35,Z35⟩,⟨Z1736,(R u57 Z2947 57),Z35,Z35⟩,⟨(R u71 Z312 71),(R u70 (R u65 Z68 65) 70),Z35,Z35⟩,Z35⟩,⟨(R u91 Z926 91),(R u57 Z2503 57),Z460,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u93 Z1511 93),Z3331,Z35,Z35⟩,⟨Z1789,Z978,Z35,Z35⟩,⟨(R u65 Z23 65),Z2112,Z35,Z35⟩,(R u57 Z2070 57)⟩,⟨⟨(R Z3929 u117 117),(R u57 Z2080 57),Z35,Z35⟩,⟨(R u71 Z302 71),(R u121 Z2100 121),Z35,Z35⟩,⟨(R u120 Z2901 120),Z3953,Z35,Z35⟩,(R u57 Z2917 57)⟩,⟨⟨Z3264,Z1733,Z35,Z35⟩,⟨(R Z2220 u123 123),(R u121 Z2098 121),Z35,Z35⟩,⟨Z4056,Z1533,Z35,Z35⟩,(R u71 (R u70 Z345 70) 71)⟩,⟨Z4093,(R u52 Z964 52),Z2038,Z2374⟩⟩,⟨⟨⟨(R u127 Z2427 127),Z2263,Z35,Z35⟩,⟨(R u7 Z287 7),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z35,Z35⟩,⟨(R Z4135 u117 117),(R u71 (R u70 Z344 70) 71),Z35,Z35⟩,Z3920⟩,⟨⟨(R u120 Z1204 120),Z882,Z35,Z35⟩,⟨(R u65 Z22 65),Z4022,Z35,Z35⟩,⟨(R u127 Z2424 127),(R u71 Z2002 71),Z35,Z35⟩,Z1826⟩,⟨⟨Z2138,Z1610,Z35,Z35⟩,⟨(R Z4006 u117 117),(R u57 Z2499 57),Z35,Z35⟩,⟨Z3919,(R u1 Z385 1),Z35,Z35⟩,(R u93 Z1516 93)⟩,⟨Z577,Z561,Z1710,(R u65 Z405 65)⟩⟩,⟨⟨⟨(R Z1002 u116 116),(R u121 Z2106 121),Z35,Z35⟩,⟨(R Z2381 u112 112),Z3183,Z35,Z35⟩,⟨Z1830,(R u57 Z3111 57),Z35,Z35⟩,Z4025⟩,⟨⟨(R u120 (R Z2906 u116 116) 120),Z4121,Z35,Z35⟩,⟨Z450,(R u6 Z1909 6),Z35,Z35⟩,⟨Z951,Z3866,Z35,Z35⟩,Z3984⟩,⟨⟨(R (R Z1317 u89 89) u122 122),Z3861,Z35,Z35⟩,⟨Z4102,Z2192,Z35,Z35⟩,⟨(R u52 Z970 52),Z4110,Z35,Z35⟩,(R u121 Z2529 121)⟩,⟨Z2818,Z557,(R u120 Z2838 120),(R u120 Z1207 120)⟩⟩,⟨⟨⟨(R Z2217 u123 123),(R u71 (R u65 Z127 65) 71),Z35,Z35⟩,⟨Z3341,(R Z1634 u95 95),Z35,Z35⟩,⟨Z814,Z1869,Z35,Z35⟩,Z35⟩,⟨⟨Z1731,(R Z1637 u95 95),Z35,Z35⟩,⟨(R Z2646 u123 123),Z3335,Z35,Z35⟩,⟨Z3957,(R Z1849 u116 116),Z35,Z35⟩,Z35⟩,⟨⟨Z2753,Z579,Z35,Z35⟩,⟨Z4012,Z1695,Z35,Z35⟩,⟨(R u48 Z2436 48),Z1798,Z35,Z35⟩,Z35⟩,⟨⟨Z3900,Z1777,Z35,Z35⟩,⟨(R u7 (R Z298 u5 5) 7),Z3858,Z35,Z35⟩,Z4126,Z35⟩⟩⟩,⟨⟨⟨⟨(R u57 Z2076 57),(R Z2272 u112 112),Z35,Z35⟩,⟨Z421,Z1612,Z35,Z35⟩,⟨(R Z1850 u116 116),(R u120 Z2790 120),Z35,Z35⟩,(R u65 Z32 65)⟩,⟨⟨(R u70 Z679 70),Z3715,Z35,Z35⟩,⟨Z3432,(R u93 Z609 93),Z35,Z35⟩,⟨Z1525,Z4036,Z35,Z35⟩,Z1827⟩,⟨⟨Z3995,Z768,Z35,Z35⟩,⟨Z2722,(R u48 Z2439 48),Z35,Z35⟩,⟨Z3992,(R Z4108 u117 117),Z35,Z35⟩,Z4060⟩,⟨Z2233,Z2339,Z1626,Z886⟩⟩,⟨⟨⟨Z3975,(R u93 Z1513 93),Z35,Z35⟩,⟨Z4051,Z2257,Z35,Z35⟩,⟨Z2566,(R u57 Z2953 57),Z35,Z35⟩,(R u48 Z2384 48)⟩,⟨⟨(R u57 Z2078 57),Z459,Z35,Z35⟩,⟨(R u57 Z2949 57),(R u70 Z272 70),Z35,Z35⟩,⟨(R (R Z2591 u116 116) u122 122),Z3943,Z35,Z35⟩,(R u7 Z1973 7)⟩,⟨⟨(R u70 Z674 70),Z2297,Z35,Z35⟩,⟨Z860,Z3927,Z35,Z35⟩,⟨(R u71 Z311 71),Z947,Z35,Z35⟩,Z3877⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z889,(R u7 Z1965 7)⟩⟩,⟨⟨⟨Z3979,(R u7 (R u1 Z101 1) 7),Z35,Z35⟩,⟨(R u6 Z1924 6),Z1746,Z35,Z35⟩,⟨(R (R Z2589 u116 116) u122 122),(R u57 Z2067 57),Z35,Z35⟩,(R u65 Z1679 65)⟩,⟨⟨Z3873,Z2264,Z35,Z35⟩,⟨Z1847,Z2239,Z35,Z35⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u70 Z1941 70),Z35,Z35⟩,Z2758⟩,⟨⟨Z863,(R u127 Z3294 127),Z35,Z35⟩,⟨(R u65 Z821 65),Z2306,Z35,Z35⟩,⟨Z4090,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z35,Z35⟩,(R u70 Z1102 70)⟩,⟨(R u65 Z834 65),(R u7 Z1124 7),(R u91 Z942 91),(R u48 Z3276 48)⟩⟩,⟨⟨⟨(R u7 Z1127 7),Z866,Z35,Z35⟩,⟨(R u71 Z1152 71),(R u57 Z3013 57),Z35,Z35⟩,⟨Z2797,Z3204,Z35,Z35⟩,Z35⟩,⟨⟨Z2203,Z2156,Z35,Z35⟩,⟨Z3897,Z3908,Z35,Z35⟩,⟨Z1497,Z3712,Z35,Z35⟩,Z35⟩,⟨⟨(R u120 Z3301 120),Z474,Z35,Z35⟩,⟨(R Z2219 u123 123),(R u52 Z2650 52),Z35,Z35⟩,⟨(R u6 Z653 6),Z3320,Z35,Z35⟩,Z35⟩,⟨⟨(R u52 Z2662 52),Z1200,Z35,Z35⟩,⟨(R (R Z2641 u116 116) u123 123),Z4129,Z35,Z35⟩,Z3787,Z35⟩⟩⟩,⟨⟨⟨⟨Z431,Z3959,Z35,Z35⟩,⟨(R u48 Z2333 48),Z1783,Z35,Z35⟩,⟨(R u65 Z824 65),Z3862,Z35,Z35⟩,(R u65 Z1682 65)⟩,⟨⟨Z2796,Z1778,Z35,Z35⟩,⟨Z3382,(R u70 Z670 70),Z35,Z35⟩,⟨Z3917,(R (R Z3207 u122 122) u125 125),Z35,Z35⟩,(R u65 Z21 65)⟩,⟨⟨Z1707,Z1390,Z35,Z35⟩,⟨(R u71 (R Z314 u69 69) 71),Z3928,Z35,Z35⟩,⟨(R u71 Z1148 71),Z1413,Z35,Z35⟩,(R u6 Z1073 6)⟩,⟨Z3433,(R u91 Z519 91),Z1392,(R u91 Z1411 91)⟩⟩,⟨⟨⟨(R u48 Z3283 48),Z2577,Z35,Z35⟩,⟨Z3981,Z3764,Z35,Z35⟩,⟨Z4147,Z446,Z35,Z35⟩,Z3615⟩,⟨⟨(R u120 Z2049 120),(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z35,Z35⟩,⟨Z3921,Z507,Z35,Z35⟩,⟨Z847,(R Z3208 u125 125),Z35,Z35⟩,Z2706⟩,⟨⟨(R u57 Z2505 57),(R u7 Z286 7),Z35,Z35⟩,⟨(R Z2592 u122 122),(R u52 Z2656 52),Z35,Z35⟩,⟨(R u6 Z1076 6),Z4032,Z35,Z35⟩,Z1587⟩,⟨Z437,Z2259,(R u93 Z1035 93),(R Z2327 u125 125)⟩⟩,⟨⟨⟨(R u48 Z2340 48),(R u48 Z2241 48),Z35,Z35⟩,⟨Z3967,(R u48 Z2342 48),Z35,Z35⟩,⟨Z1866,(R u48 Z2331 48),Z35,Z35⟩,Z2209⟩,⟨⟨Z4026,Z3859,Z35,Z35⟩,⟨(R u93 Z618 93),Z1492,Z35,Z35⟩,⟨Z4009,(R u65 Z828 65),Z35,Z35⟩,Z1496⟩,⟨⟨(R u48 Z2458 48),Z1388,Z35,Z35⟩,⟨Z2237,Z4123,Z35,Z35⟩,⟨Z979,Z3918,Z35,Z35⟩,(R u48 Z2236 48)⟩,⟨Z1110,(R u7 Z1978 7),Z911,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R Z2776 u56 56),(R u48 Z2387 48),Z35,Z35⟩,⟨Z453,(R u70 Z673 70),Z35,Z35⟩,⟨(R u120 Z2791 120),(R u127 Z2425 127),Z35,Z35⟩,Z35⟩,⟨⟨Z2194,(R u91 Z506 91),Z35,Z35⟩,⟨Z4114,(R u7 (R u1 Z89 1) 7),Z35,Z35⟩,⟨(R Z1874 u5 5),Z1292,Z35,Z35⟩,Z35⟩,⟨⟨Z1526,Z2117,Z35,Z35⟩,⟨Z4095,Z4099,Z35,Z35⟩,⟨(R u91 Z1403 91),(R u48 Z2461 48),Z35,Z35⟩,Z35⟩,⟨⟨(R (R Z1318 u89 89) u122 122),(R u120 Z2792 120),Z35,Z35⟩,⟨(R u71 Z717 71),(R u52 Z2651 52),Z35,Z35⟩,(R u91 Z929 91),Z35⟩⟩⟩,⟨⟨⟨⟨(R u65 Z837 65),Z1275,Z35,Z35⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z35,Z35⟩,⟨(R u70 Z279 70),Z2148,Z35,Z35⟩,(R u48 Z2459 48)⟩,⟨⟨(R u65 Z1676 65),(R (R Z1319 u89 89) u122 122),Z35,Z35⟩,⟨Z1883,Z2315,Z35,Z35⟩,⟨Z2721,Z2761,Z35,Z35⟩,(R u91 Z510 91)⟩,⟨⟨(R Z1000 u116 116),(R u120 Z2887 120),Z35,Z35⟩,⟨(R u120 Z2794 120),(R u57 Z3002 57),Z35,Z35⟩,⟨Z3863,Z1293,Z35,Z35⟩,(R u121 Z2522 121)⟩,⟨Z3906,Z3158,Z4120,(R Z2379 u112 112)⟩⟩,⟨⟨⟨(R (R Z3206 u122 122) u125 125),Z2276,Z35,Z35⟩,⟨(R Z3930 u117 117),(R Z1158 u95 95),Z35,Z35⟩,⟨Z2251,Z3934,Z35,Z35⟩,(R Z417 u89 89)⟩,⟨⟨(R (R Z2642 u116 116) u123 123),(R u57 Z3110 57),Z35,Z35⟩,⟨Z1194,Z2317,Z35,Z35⟩,⟨(R u121 Z2093 121),Z3916,Z35,Z35⟩,(R u52 Z2649 52)⟩,⟨⟨Z2360,Z2329,Z35,Z35⟩,⟨Z1799,(R u120 (R Z2907 u116 116) 120),Z35,Z35⟩,⟨(R u70 Z664 70),(R u52 Z2667 52),Z35,Z35⟩,Z451⟩,⟨Z982,Z443,(R u120 Z3308 120),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨⟨Z2196,Z2488,Z35,Z35⟩,⟨Z1270,Z578,Z35,Z35⟩,⟨Z2225,(R u7 (R u6 Z318 6) 7),Z35,Z35⟩,(R u70 Z274 70)⟩,⟨⟨Z2335,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z35,Z35⟩,⟨(R u6 Z651 6),(R u120 Z2895 120),Z35,Z35⟩,⟨Z3961,Z2361,Z35,Z35⟩,Z1412⟩,⟨⟨Z792,Z880,Z35,Z35⟩,⟨(R u121 Z2102 121),Z4023,Z35,Z35⟩,⟨Z4001,(R Z4005 u117 117),Z35,Z35⟩,Z1720⟩,⟨(R u70 Z1100 70),Z2574,(R (R Z2644 u116 116) u123 123),Z3973⟩⟩,⟨⟨⟨Z457,Z1725,Z35,Z35⟩,⟨(R u7 Z1962 7),Z2346,Z35,Z35⟩,⟨(R u91 Z1407 91),Z3994,Z35,Z35⟩,Z35⟩,⟨⟨Z3512,(R u120 Z2839 120),Z35,Z35⟩,⟨(R Z4058 u117 117),Z1722,Z35,Z35⟩,⟨Z3689,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z35,Z35⟩,Z35⟩,⟨⟨Z3942,(R u48 Z2016 48),Z35,Z35⟩,⟨(R u57 Z2919 57),Z527,Z35,Z35⟩,⟨Z2064,(R u7 (R u1 Z100 1) 7),Z35,Z35⟩,Z35⟩,⟨(R u120 Z2909 120),Z4104,Z3945,(R Z1502 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z1005,Z3990,Z35,Z35⟩,⟨(R Z2323 u125 125),Z4092,Z35,Z35⟩,⟨Z3616,(R u7 Z1118 7),Z35,Z35⟩,(R u70 (R u65 Z67 65) 70)⟩,⟨⟨(R u57 Z2914 57),Z3983,Z35,Z35⟩,⟨(R u91 Z1402 91),(R Z4043 u117 117),Z35,Z35⟩,⟨(R Z2804 u117 117),(R u127 Z2849 127),Z35,Z35⟩,Z575⟩,⟨⟨Z2620,Z1693,Z35,Z35⟩,⟨(R u52 Z2657 52),Z4100,Z35,Z35⟩,⟨(R u52 Z2661 52),(R u120 Z2900 120),Z35,Z35⟩,(R u57 Z2955 57)⟩,⟨(R u6 (R u1 Z40 1) 6),Z2586,(R u57 Z2922 57),Z3303⟩⟩,⟨⟨⟨Z3052,Z2632,Z35,Z35⟩,⟨Z1004,Z161,Z35,Z35⟩,⟨(R Z2274 u112 112),Z4156,Z35,Z35⟩,Z1519⟩,⟨⟨(R u7 Z1113 7),(R u48 Z2332 48),Z35,Z35⟩,⟨(R u121 Z2516 121),(R Z2166 u122 122),Z35,Z35⟩,⟨(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z3295 120) 127),Z35,Z35⟩,Z2191⟩,⟨⟨(R u48 Z2456 48),(R u48 Z758 48),Z35,Z35⟩,⟨Z4138,(R u48 Z3280 48),Z35,Z35⟩,⟨Z4165,(R u57 Z2954 57),Z35,Z35⟩,(R Z1851 u116 116)⟩,⟨Z2152,Z3546,(R u71 Z723 71),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z628 u69 69),Z35,Z35⟩,⟨(R u91 Z1406 91),(R (R Z1053 u69 69) u117 117),Z35,Z35⟩,⟨(R u57 Z2921 57),(R u70 Z1103 70),Z35,Z35⟩,(R Z1638 u95 95)⟩,⟨⟨(R u127 Z2420 127),Z1414,Z35,Z35⟩,⟨(R u91 Z1409 91),(R u57 Z2948 57),Z35,Z35⟩,⟨(R u7 Z1120 7),Z3718,Z35,Z35⟩,(R (R Z1025 u5 5) u29 29)⟩,⟨⟨(R u91 Z512 91),(R u65 Z830 65),Z35,Z35⟩,⟨Z1773,Z3991,Z35,Z35⟩,⟨Z931,(R u93 Z1517 93),Z35,Z35⟩,(R u65 Z33 65)⟩,⟨Z3989,Z1174,Z1375,(R u70 Z676 70)⟩⟩,⟨⟨⟨Z3760,(R u71 Z1155 71),Z35,Z35⟩,⟨Z3758,(R u71 Z2004 71),Z35,Z35⟩,⟨(R u48 Z755 48),(R Z2325 u125 125),Z35,Z35⟩,Z35⟩,⟨⟨(R u91 Z1410 91),Z777,Z35,Z35⟩,⟨Z3707,Z898,Z35,Z35⟩,⟨(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R u71 Z303 71),Z35,Z35⟩,Z35⟩,⟨⟨(R u70 Z278 70),Z2382,Z35,Z35⟩,⟨(R u48 Z2383 48),Z4045,Z35,Z35⟩,⟨(R u48 Z2343 48),(R u70 Z1951 70),Z35,Z35⟩,Z35⟩,⟨⟨Z569,Z3413,Z35,Z35⟩,⟨Z3180,Z504,Z35,Z35⟩,(R Z4153 u117 117),Z35⟩⟩⟩,⟨⟨⟨⟨Z550,(R u71 Z1142 71),Z35,Z35⟩,⟨Z1269,(R u70 Z1944 70),Z35,Z35⟩,⟨Z1393,Z4010,Z35,Z35⟩,Z3618⟩,⟨⟨(R u6 Z1060 6),(R u57 Z3001 57),Z35,Z35⟩,⟨(R u1 Z370 1),(R u57 Z2950 57),Z35,Z35⟩,⟨(R (R (R Z3100 u116 116) u122 122) u123 123),Z187,Z35,Z35⟩,Z574⟩,⟨⟨(R u48 Z2442 48),Z580,Z35,Z35⟩,⟨(R u93 Z625 93),(R Z2537 u117 117),Z35,Z35⟩,⟨Z1522,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z35,Z35⟩,Z3759⟩,⟨Z4150,(R u7 (R u6 Z316 6) 7),Z686,(R u70 Z667 70)⟩⟩,⟨⟨⟨Z315,(R u70 Z1949 70),Z35,Z35⟩,⟨(R u65 Z399 65),(R u70 Z1093 70),Z35,Z35⟩,⟨Z884,Z2541,Z35,Z35⟩,Z751⟩,⟨⟨Z1852,Z3696,Z35,Z35⟩,⟨(R u7 (R u1 Z99 1) 7),Z466,Z35,Z35⟩,⟨(R Z2168 u122 122),(R u57 Z1225 57),Z35,Z35⟩,Z3878⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,Z35,Z35⟩,⟨(R Z1635 u95 95),(R u120 (R Z2910 u116 116) 120),Z35,Z35⟩,⟨(R u48 Z2389 48),Z1795,Z35,Z35⟩,(R u7 Z691 7)⟩,⟨(R u91 Z935 91),Z4137,(R u70 Z1938 70),Z1291⟩⟩,⟨⟨⟨Z1730,(R u71 Z1994 71),Z35,Z35⟩,⟨(R u57 Z2951 57),(R Z1316 u89 89),Z35,Z35⟩,⟨(R u71 Z727 71),Z2144,Z35,Z35⟩,Z3965⟩,⟨⟨Z1163,Z3200,Z35,Z35⟩,⟨Z2362,(R u91 Z516 91),Z35,Z35⟩,⟨(R Z2221 u123 123),(R u71 Z313 71),Z35,Z35⟩,Z4038⟩,⟨⟨Z3184,(R u93 Z616 93),Z35,Z35⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u1 Z382 1),Z35,Z35⟩,⟨Z1394,Z2170,Z35,Z35⟩,Z560⟩,⟨(R u127 Z2422 127),(R u127 Z3297 127),Z3097,(R Z4118 u117 117)⟩⟩,⟨⟨⟨Z4117,(R u48 Z749 48),Z35,Z35⟩,⟨(R Z2377 u112 112),(R (R (R Z3102 u116 116) u122 122) u123 123),Z35,Z35⟩,⟨Z1775,(R u91 Z933 91),Z35,Z35⟩,Z35⟩,⟨⟨Z563,(R u127 Z2850 127),Z35,Z35⟩,⟨(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R (R u65 Z34 65) u69 69),Z35,Z35⟩,⟨(R u70 Z1099 70),(R u65 Z396 65),Z35,Z35⟩,Z35⟩,⟨⟨(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R (R Z1902 u69 69) u117 117),Z35,Z35⟩,⟨(R u121 Z2109 121),(R u127 (R u120 Z3299 120) 127),Z35,Z35⟩,⟨(R u52 Z3060 52),(R u52 Z3072 52),Z35,Z35⟩,Z35⟩,⟨⟨Z4057,(R u65 Z1670 65),Z35,Z35⟩,⟨Z1520,Z4061,Z35,Z35⟩,Z4046,Z35⟩⟩⟩,⟨⟨⟨⟨(R u71 Z1991 71),Z3902,Z35,Z35⟩,⟨Z4053,(R u6 Z256 6),Z35,Z35⟩,⟨Z3817,Z1624,Z35,Z35⟩,(R u127 Z3291 127)⟩,⟨⟨(R u91 Z1408 91),(R Z1848 u116 116),Z35,Z35⟩,⟨Z1613,(R u91 Z503 91),Z35,Z35⟩,⟨Z3517,(R u70 (R u65 Z62 65) 70),Z35,Z35⟩,Z2299⟩,⟨⟨(R u70 Z1097 70),(R u48 Z2234 48),Z35,Z35⟩,⟨Z1721,Z3737,Z35,Z35⟩,⟨(R u120 (R Z2911 u116 116) 120),Z3876,Z35,Z35⟩,(R u57 Z2927 57)⟩,⟨Z3075,(R Z1186 u56 56),(R u121 Z2107 121),Z1395⟩⟩,⟨⟨⟨Z1889,Z1415,Z35,Z35⟩,⟨(R Z2164 u122 122),Z3352,Z35,Z35⟩,⟨(R u71 Z1146 71),Z1391,Z35,Z35⟩,Z2771⟩,⟨⟨(R u93 Z1041 93),Z2573,Z35,Z35⟩,⟨(R Z2034 u56 56),Z937,Z35,Z35⟩,⟨(R u7 Z285 7),(R u48 Z2330 48),Z35,Z35⟩,(R u57 Z2928 57)⟩,⟨⟨Z1786,Z4041,Z35,Z35⟩,⟨(R u70 Z1946 70),(R u6 Z1077 6),Z35,Z35⟩,⟨Z4003,(R Z4027 u117 117),Z35,Z35⟩,(R u1 Z1644 1)⟩,⟨Z1272,(R u70 Z1950 70),(R u121 Z2528 121),Z1416⟩⟩,⟨⟨⟨(R u48 Z2224 48),(R u91 Z1405 91),Z35,Z35⟩,⟨(R u127 (R u120 Z3292 120) 127),(R u127 Z3245 127),Z35,Z35⟩,⟨(R u6 (R u1 Z41 1) 6),Z3417,Z35,Z35⟩,Z3477⟩,⟨⟨Z1754,Z4111,Z35,Z35⟩,⟨Z554,Z1389,Z35,Z35⟩,⟨(R u120 Z1198 120),(R u120 (R Z2908 u116 116) 120),Z35,Z35⟩,Z481⟩,⟨⟨(R Z4159 u117 117),Z3925,Z35,Z35⟩,⟨(R u70 (R u65 Z66 65) 70),Z2011,Z35,Z35⟩,⟨(R u93 Z1512 93),(R u48 Z2460 48),Z35,Z35⟩,(R u48 Z2341 48)⟩,⟨Z4130,Z1481,(R u70 Z273 70),(R u6 Z257 6)⟩⟩,⟨⟨⟨(R u121 Z2523 121),(R u70 Z271 70),Z35,Z35⟩,⟨(R u71 (R u65 Z125 65) 71),Z4052,Z35,Z35⟩,⟨(R u6 Z1914 6),(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,Z35⟩,⟨⟨Z845,Z2193,Z35,Z35⟩,⟨Z1493,Z3602,Z35,Z35⟩,⟨(R u93 Z1508 93),Z1210,Z35,Z35⟩,Z35⟩,⟨⟨(R Z2222 u123 123),Z4106,Z35,Z35⟩,⟨Z3955,Z4011,Z35,Z35⟩,⟨(R u121 Z2096 121),(R u48 Z2240 48),Z35,Z35⟩,Z35⟩,⟨⟨Z1420,(R u7 Z1130 7),Z35,Z35⟩,⟨Z3550,Z3179,Z35,Z35⟩,Z2594,Z35⟩⟩⟩,⟨⟨⟨⟨Z2372,Z1763,Z35,Z35⟩,⟨Z4002,(R u48 Z2235 48),Z35,Z35⟩,⟨(R u7 (R u6 Z317 6) 7),Z771,Z35,Z35⟩,(R u70 (R Z280 u69 69) 70)⟩,⟨⟨Z3178,(R Z2169 u122 122),Z35,Z35⟩,⟨(R u57 Z2074 57),(R u120 Z1196 120),Z35,Z35⟩,⟨Z1307,Z1494,Z35,Z35⟩,(R u70 Z1095 70)⟩,⟨⟨Z2161,(R u91 Z1404 91),Z35,Z35⟩,⟨(R Z4148 u117 117),Z2141,Z35,Z35⟩,⟨Z3721,Z463,Z35,Z35⟩,(R u48 Z2242 48)⟩,⟨Z4042,Z1780,(R Z1001 u116 116),Z873⟩⟩,⟨⟨⟨Z4039,Z4030,Z35,Z35⟩,⟨(R Z1636 u95 95),(R u120 Z2793 120),Z35,Z35⟩,⟨(R u6 Z650 6),Z2231,Z35,Z35⟩,Z1386⟩,⟨⟨Z433,(R u48 Z2229 48),Z35,Z35⟩,⟨Z4029,(R (R Z2588 u116 116) u122 122),Z35,Z35⟩,⟨Z4113,Z1500,Z35,Z35⟩,Z3947⟩,⟨⟨(R u127 (R u120 Z2841 120) 127),(R u120 Z2043 120),Z35,Z35⟩,⟨(R Z4127 u117 117),Z4134,Z35,Z35⟩,⟨Z1952,(R u71 Z1139 71),Z35,Z35⟩,Z2252⟩,⟨Z3904,(R u71 Z1993 71),Z3926,Z35⟩⟩,⟨⟨⟨(R Z3969 u117 117),Z2806,Z35,Z35⟩,⟨(R u7 (R u6 Z319 6) 7),Z1418,Z35,Z35⟩,⟨Z4096,Z551,Z35,Z35⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z1003 u116 116),(R u71 Z1997 71),Z35,Z35⟩,⟨(R (R (R u93 Z1478 93) u95 95) u125 125),Z2140,Z35,Z35⟩,⟨Z3724,Z3690,Z35,Z35⟩,(R u70 Z668 70)⟩,⟨⟨(R Z2271 u112 112),(R u71 Z721 71),Z35,Z35⟩,⟨Z2633,Z1427,Z35,Z35⟩,⟨(R u6 Z255 6),(R Z2167 u122 122),Z35,Z35⟩,(R u93 Z1032 93)⟩,⟨Z4091,(R Z4097 u117 117),(R u48 Z2345 48),Z1701⟩⟩,⟨⟨⟨Z3914,(R Z2059 u112 112),Z35,Z35⟩,⟨(R (R Z1901 u69 69) u117 117),Z2226,Z35,Z35⟩,⟨(R u48 Z2228 48),Z1687,Z35,Z35⟩,Z35⟩,⟨⟨Z2223,Z4133,Z35,Z35⟩,⟨(R u120 Z1193 120),Z553,Z35,Z35⟩,⟨Z3993,Z4054,Z35,Z35⟩,Z35⟩,⟨⟨Z3776,(R u91 Z939 91),Z35,Z35⟩,⟨(R (R Z2593 u116 116) u122 122),(R u93 Z622 93),Z35,Z35⟩,⟨(R u121 Z2104 121),Z2258,Z35,Z35⟩,Z35⟩,⟨Z4116,Z3277,Z3874,Z1727⟩⟩⟩⟩⟩,Z35,Z35,Z35⟩
    exact refute (finish_target 7 217 (init4 good) pPos okPos)
  · have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f sNeg := ⟨⟨⟨⟨⟨⟨⟨(B 0),(B 1),Z3895,Z3895⟩,⟨(B 2),(B 3),Z3895,Z3895⟩,⟨(B 4),(B 5),Z3895,Z3895⟩,⟨(B 6),(B 7),Z3895,Z3895⟩⟩,⟨⟨(B 8),(B 9),Z3895,Z3895⟩,⟨(B 10),(B 11),Z3895,Z3895⟩,⟨(B 13),(B 14),Z3895,Z3895⟩,⟨(B 15),(B 16),Z3895,Z3895⟩⟩,⟨⟨(B 17),(B 18),Z3895,Z3895⟩,⟨(B 19),(B 20),Z3895,Z3895⟩,⟨(B 21),(B 22),Z3895,Z3895⟩,⟨(B 23),(B 24),Z3895,Z3895⟩⟩,⟨⟨(B 25),(B 26),Z3895,Z3895⟩,⟨(B 27),(B 28),Z3895,Z3895⟩,(B 29),Z3895⟩⟩,⟨⟨⟨(B 30),(B 31),Z3895,Z3895⟩,⟨(B 32),(B 33),Z3895,Z3895⟩,⟨(B 35),(B 36),Z3895,Z3895⟩,⟨(B 37),(B 38),Z3895,Z3895⟩⟩,⟨⟨(B 39),(B 40),Z3895,Z3895⟩,⟨(B 41),(B 42),Z3895,Z3895⟩,⟨(B 43),(B 44),Z3895,Z3895⟩,⟨(B 45),(B 47),Z3895,Z3895⟩⟩,⟨⟨(B 48),(B 49),Z3895,Z3895⟩,⟨(B 50),(B 51),Z3895,Z3895⟩,⟨(B 52),(B 53),Z3895,Z3895⟩,⟨(B 54),(B 57),Z3895,Z3895⟩⟩,⟨⟨(B 58),(B 59),Z3895,Z3895⟩,⟨(B 60),(B 61),Z3895,Z3895⟩,(B 62),Z3895⟩⟩,⟨⟨⟨(B 63),(B 64),Z3895,Z3895⟩,⟨(B 65),(B 66),Z3895,Z3895⟩,⟨(B 67),(B 68),Z3895,Z3895⟩,⟨(B 69),(B 70),Z3895,Z3895⟩⟩,⟨⟨(B 71),(B 72),Z3895,Z3895⟩,⟨(B 73),(B 74),Z3895,Z3895⟩,⟨(B 75),(B 76),Z3895,Z3895⟩,⟨(B 77),(B 78),Z3895,Z3895⟩⟩,⟨⟨(B 79),(B 80),Z3895,Z3895⟩,⟨(B 81),(B 82),Z3895,Z3895⟩,⟨(B 83),(B 84),Z3895,Z3895⟩,⟨(B 85),(B 86),Z3895,Z3895⟩⟩,⟨⟨(B 87),(B 88),Z3895,Z3895⟩,⟨(B 89),(B 90),Z3895,Z3895⟩,(B 91),Z3895⟩⟩,⟨⟨⟨(B 92),(B 93),Z3895,Z3895⟩,⟨(B 94),(B 95),Z3895,Z3895⟩,⟨(B 96),(B 98),Z3895,Z3895⟩,(B 99)⟩,⟨⟨(B 100),(B 103),Z3895,Z3895⟩,⟨(B 104),(B 105),Z3895,Z3895⟩,⟨(B 106),(B 107),Z3895,Z3895⟩,(B 108)⟩,⟨⟨(B 109),(B 110),Z3895,Z3895⟩,⟨(B 111),(B 112),Z3895,Z3895⟩,⟨(B 113),(B 114),Z3895,Z3895⟩,(B 115)⟩,⟨⟨(B 116),(B 117),Z3895,Z3895⟩,⟨(B 119),(B 120),Z3895,Z3895⟩,⟨(B 121),(B 122),Z3895,Z3895⟩,(B 123)⟩⟩⟩,⟨⟨⟨⟨(B 124),(B 125),Z3895,Z3895⟩,⟨(B 126),(B 127),Z3895,Z3895⟩,⟨(B 128),(B 130),Z3895,Z3895⟩,⟨(B 131),(B 132),Z3895,Z3895⟩⟩,⟨⟨(B 133),(B 134),Z3895,Z3895⟩,⟨(B 135),(B 136),Z3895,Z3895⟩,⟨(B 138),(B 139),Z3895,Z3895⟩,⟨(B 140),(B 141),Z3895,Z3895⟩⟩,⟨⟨(B 142),(B 143),Z3895,Z3895⟩,⟨(B 144),(B 145),Z3895,Z3895⟩,⟨(B 146),(B 147),Z3895,Z3895⟩,⟨(B 148),(B 149),Z3895,Z3895⟩⟩,⟨⟨(B 150),(B 151),Z3895,Z3895⟩,⟨(B 153),(B 154),Z3895,Z3895⟩,(B 155),Z3895⟩⟩,⟨⟨⟨(B 156),(B 157),Z3895,Z3895⟩,⟨(B 158),(B 159),Z3895,Z3895⟩,⟨(B 160),(B 161),Z3895,Z3895⟩,⟨(B 162),(B 163),Z3895,Z3895⟩⟩,⟨⟨(B 164),(B 165),Z3895,Z3895⟩,⟨(B 166),(B 167),Z3895,Z3895⟩,⟨(B 168),(B 169),Z3895,Z3895⟩,⟨(B 170),(B 171),Z3895,Z3895⟩⟩,⟨⟨(B 172),(B 173),Z3895,Z3895⟩,⟨(B 174),(B 175),Z3895,Z3895⟩,⟨(B 176),(B 177),Z3895,Z3895⟩,⟨(B 178),(B 179),Z3895,Z3895⟩⟩,⟨⟨(B 180),(B 181),Z3895,Z3895⟩,⟨(B 182),(B 183),Z3895,Z3895⟩,(B 184),Z3895⟩⟩,⟨⟨⟨(B 185),(B 186),Z3895,Z3895⟩,⟨(B 187),(B 188),Z3895,Z3895⟩,⟨(B 189),(B 190),Z3895,Z3895⟩,⟨(B 191),(B 192),Z3895,Z3895⟩⟩,⟨⟨(B 193),(B 194),Z3895,Z3895⟩,⟨(B 195),(B 196),Z3895,Z3895⟩,⟨(B 197),(B 198),Z3895,Z3895⟩,⟨(B 200),(B 201),Z3895,Z3895⟩⟩,⟨⟨(B 202),(B 203),Z3895,Z3895⟩,⟨(B 204),(B 205),Z3895,Z3895⟩,⟨(B 206),(B 207),Z3895,Z3895⟩,⟨(B 209),(B 210),Z3895,Z3895⟩⟩,⟨⟨(B 211),(B 212),Z3895,Z3895⟩,⟨(B 213),(B 214),Z3895,Z3895⟩,(B 215),Z3895⟩⟩,⟨⟨⟨(B 216),(B 217),Z3895,Z3895⟩,⟨(B 218),(B 219),Z3895,Z3895⟩,⟨(B 220),(B 221),Z3895,Z3895⟩,(B 222)⟩,⟨⟨(B 223),(B 225),Z3895,Z3895⟩,⟨(B 226),(B 227),Z3895,Z3895⟩,⟨(B 228),(B 229),Z3895,Z3895⟩,(B 230)⟩,⟨⟨(B 231),(B 232),Z3895,Z3895⟩,⟨(B 233),(B 234),Z3895,Z3895⟩,⟨(B 235),(B 236),Z3895,Z3895⟩,(B 237)⟩,⟨⟨(B 238),(B 239),Z3895,Z3895⟩,⟨(B 240),(B 241),Z3895,Z3895⟩,⟨(B 243),(B 244),Z3895,Z3895⟩,(B 245)⟩⟩⟩,⟨⟨⟨⟨(B 246),(B 247),Z3895,Z3895⟩,⟨(B 249),(B 250),Z3895,Z3895⟩,⟨(B 251),(B 252),Z3895,Z3895⟩,⟨(B 254),(B 256),Z3895,Z3895⟩⟩,⟨⟨(B 257),(B 259),Z3895,Z3895⟩,⟨(B 260),(B 261),Z3895,Z3895⟩,⟨(B 262),(B 263),Z3895,Z3895⟩,⟨(B 264),(B 265),Z3895,Z3895⟩⟩,⟨⟨(B 266),(B 267),Z3895,Z3895⟩,⟨(B 268),(B 269),Z3895,Z3895⟩,⟨(B 270),(B 271),Z3895,Z3895⟩,⟨(B 272),(B 273),Z3895,Z3895⟩⟩,⟨⟨(B 274),(B 275),Z3895,Z3895⟩,⟨(B 276),(B 277),Z3895,Z3895⟩,(B 278),Z3895⟩⟩,⟨⟨⟨(B 279),(B 280),Z3895,Z3895⟩,⟨(B 281),(B 282),Z3895,Z3895⟩,⟨(B 283),(B 284),Z3895,Z3895⟩,⟨(B 285),(B 286),Z3895,Z3895⟩⟩,⟨⟨(B 287),(B 288),Z3895,Z3895⟩,⟨(B 289),(B 290),Z3895,Z3895⟩,⟨(B 291),(B 292),Z3895,Z3895⟩,⟨(B 293),(B 294),Z3895,Z3895⟩⟩,⟨⟨(B 295),(B 296),Z3895,Z3895⟩,⟨(B 297),(B 298),Z3895,Z3895⟩,⟨(B 300),(B 301),Z3895,Z3895⟩,⟨(B 302),(B 303),Z3895,Z3895⟩⟩,⟨⟨(B 304),(B 305),Z3895,Z3895⟩,⟨(B 306),(B 307),Z3895,Z3895⟩,(B 308),Z3895⟩⟩,⟨⟨⟨(B 309),(B 310),Z3895,Z3895⟩,⟨(B 311),(B 312),Z3895,Z3895⟩,⟨(B 313),(B 314),Z3895,Z3895⟩,⟨(B 315),(B 316),Z3895,Z3895⟩⟩,⟨⟨(B 318),(B 319),Z3895,Z3895⟩,⟨(B 320),(B 321),Z3895,Z3895⟩,⟨(B 322),(B 323),Z3895,Z3895⟩,⟨(B 324),(B 325),Z3895,Z3895⟩⟩,⟨⟨(B 326),(B 327),Z3895,Z3895⟩,⟨(B 328),(B 329),Z3895,Z3895⟩,⟨(B 330),(B 331),Z3895,Z3895⟩,⟨(B 332),(B 333),Z3895,Z3895⟩⟩,⟨⟨(B 334),(B 335),Z3895,Z3895⟩,⟨(B 336),(B 337),Z3895,Z3895⟩,(B 338),Z3895⟩⟩,⟨⟨⟨(B 339),(B 341),Z3895,Z3895⟩,⟨(B 342),(B 343),Z3895,Z3895⟩,⟨(B 344),(B 345),Z3895,Z3895⟩,(B 346)⟩,⟨⟨(B 347),(B 348),Z3895,Z3895⟩,⟨(B 349),(B 350),Z3895,Z3895⟩,⟨(B 351),(B 352),Z3895,Z3895⟩,(B 353)⟩,⟨⟨(B 354),(B 355),Z3895,Z3895⟩,⟨(B 356),(B 357),Z3895,Z3895⟩,⟨(B 358),(B 359),Z3895,Z3895⟩,(B 360)⟩,⟨⟨(B 361),(B 362),Z3895,Z3895⟩,⟨(B 363),(B 364),Z3895,Z3895⟩,⟨(B 365),(B 366),Z3895,Z3895⟩,(B 367)⟩⟩⟩,⟨⟨⟨⟨(B 369),(B 370),Z3895,Z3895⟩,⟨(B 371),(B 372),Z3895,Z3895⟩,⟨(B 373),(B 374),Z3895,Z3895⟩,(B 375)⟩,⟨⟨(B 376),(B 377),Z3895,Z3895⟩,⟨(B 379),(B 380),Z3895,Z3895⟩,⟨(B 381),(B 382),Z3895,Z3895⟩,(B 383)⟩,⟨⟨(B 384),(B 385),Z3895,Z3895⟩,⟨(B 386),(B 387),Z3895,Z3895⟩,⟨(B 388),(B 389),Z3895,Z3895⟩,(B 390)⟩,⟨⟨(B 391),(B 392),Z3895,Z3895⟩,⟨(B 393),(B 394),Z3895,Z3895⟩,⟨(B 395),(B 396),Z3895,Z3895⟩,(B 397)⟩⟩,⟨⟨⟨(B 398),(B 399),Z3895,Z3895⟩,⟨(B 400),(B 401),Z3895,Z3895⟩,⟨(B 402),(B 403),Z3895,Z3895⟩,(B 404)⟩,⟨⟨(B 405),(B 406),Z3895,Z3895⟩,⟨(B 407),(B 408),Z3895,Z3895⟩,⟨(B 409),(B 410),Z3895,Z3895⟩,(B 411)⟩,⟨⟨(B 412),(B 413),Z3895,Z3895⟩,⟨(B 414),(B 415),Z3895,Z3895⟩,⟨(B 416),(B 417),Z3895,Z3895⟩,(B 418)⟩,⟨⟨(B 419),(B 420),Z3895,Z3895⟩,⟨(B 421),(B 422),Z3895,Z3895⟩,⟨(B 423),(B 424),Z3895,Z3895⟩,(B 425)⟩⟩,⟨⟨⟨(B 428),(B 429),Z3895,Z3895⟩,⟨(B 430),(B 431),Z3895,Z3895⟩,⟨(B 432),(B 433),Z3895,Z3895⟩,(B 434)⟩,⟨⟨(B 435),(B 436),Z3895,Z3895⟩,⟨(B 437),(B 438),Z3895,Z3895⟩,⟨(B 439),(B 440),Z3895,Z3895⟩,(B 441)⟩,⟨⟨(B 442),(B 443),Z3895,Z3895⟩,⟨(B 444),(B 445),Z3895,Z3895⟩,⟨(B 446),(B 447),Z3895,Z3895⟩,(B 448)⟩,⟨⟨(B 449),(B 450),Z3895,Z3895⟩,⟨(B 451),(B 452),Z3895,Z3895⟩,⟨(B 453),(B 454),Z3895,Z3895⟩,(B 456)⟩⟩,⟨⟨⟨(B 458),(B 459),Z3895,Z3895⟩,⟨(B 460),(B 461),Z3895,Z3895⟩,⟨(B 462),(B 463),Z3895,Z3895⟩,(B 464)⟩,⟨⟨(B 465),(B 466),Z3895,Z3895⟩,⟨(B 467),(B 468),Z3895,Z3895⟩,⟨(B 469),(B 470),Z3895,Z3895⟩,(B 471)⟩,⟨⟨(B 472),(B 473),Z3895,Z3895⟩,⟨(B 474),(B 475),Z3895,Z3895⟩,⟨(B 476),(B 478),Z3895,Z3895⟩,(B 479)⟩,⟨⟨(B 480),(B 481),Z3895,Z3895⟩,⟨(B 483),(B 484),Z3895,Z3895⟩,⟨(B 485),(B 486),Z3895,Z3895⟩,(B 487)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(B 488),(B 489),Z3895,Z3895⟩,⟨(B 490),(B 491),Z3895,Z3895⟩,⟨(B 492),(B 493),Z3895,Z3895⟩,⟨(B 494),(B 495),Z3895,Z3895⟩⟩,⟨⟨(B 496),(B 497),Z3895,Z3895⟩,⟨(B 499),(B 500),Z3895,Z3895⟩,⟨(B 501),(B 502),Z3895,Z3895⟩,⟨(B 503),(B 504),Z3895,Z3895⟩⟩,⟨⟨(B 505),(B 506),Z3895,Z3895⟩,⟨(B 507),(B 508),Z3895,Z3895⟩,⟨(B 509),(B 510),Z3895,Z3895⟩,⟨(B 511),(B 512),Z3895,Z3895⟩⟩,⟨⟨(B 513),(B 514),Z3895,Z3895⟩,⟨(B 515),(B 516),Z3895,Z3895⟩,(B 517),Z3895⟩⟩,⟨⟨⟨(B 518),(B 519),Z3895,Z3895⟩,⟨(B 520),(B 521),Z3895,Z3895⟩,⟨(B 522),(B 523),Z3895,Z3895⟩,⟨(B 524),(B 525),Z3895,Z3895⟩⟩,⟨⟨(B 526),(B 527),Z3895,Z3895⟩,⟨(B 528),(B 529),Z3895,Z3895⟩,⟨(B 530),(B 531),Z3895,Z3895⟩,⟨(B 532),(B 533),Z3895,Z3895⟩⟩,⟨⟨(B 534),(B 535),Z3895,Z3895⟩,⟨(B 536),(B 537),Z3895,Z3895⟩,⟨(B 538),(B 540),Z3895,Z3895⟩,⟨(B 542),(B 543),Z3895,Z3895⟩⟩,⟨⟨(B 544),(B 545),Z3895,Z3895⟩,⟨(B 546),(B 547),Z3895,Z3895⟩,(B 548),Z3895⟩⟩,⟨⟨⟨(B 549),(B 550),Z3895,Z3895⟩,⟨(B 551),(B 552),Z3895,Z3895⟩,⟨(B 553),(B 554),Z3895,Z3895⟩,⟨(B 556),(B 557),Z3895,Z3895⟩⟩,⟨⟨(B 558),(B 559),Z3895,Z3895⟩,⟨(B 560),(B 561),Z3895,Z3895⟩,⟨(B 562),(B 563),Z3895,Z3895⟩,⟨(B 564),(B 565),Z3895,Z3895⟩⟩,⟨⟨(B 566),(B 568),Z3895,Z3895⟩,⟨(B 569),(B 571),Z3895,Z3895⟩,⟨(B 572),(B 573),Z3895,Z3895⟩,⟨(B 574),(B 576),Z3895,Z3895⟩⟩,⟨⟨(B 577),(B 578),Z3895,Z3895⟩,⟨(B 579),(B 580),Z3895,Z3895⟩,(B 582),Z3895⟩⟩,⟨⟨⟨(B 583),(B 584),Z3895,Z3895⟩,⟨(B 585),(B 586),Z3895,Z3895⟩,⟨(B 587),(B 588),Z3895,Z3895⟩,(B 589)⟩,⟨⟨(B 590),(B 591),Z3895,Z3895⟩,⟨(B 592),(B 593),Z3895,Z3895⟩,⟨(B 594),(B 595),Z3895,Z3895⟩,(B 596)⟩,⟨⟨(B 597),(B 598),Z3895,Z3895⟩,⟨(B 599),(B 600),Z3895,Z3895⟩,⟨(B 602),(B 603),Z3895,Z3895⟩,(B 604)⟩,⟨⟨(B 605),(B 606),Z3895,Z3895⟩,⟨(B 607),(B 608),Z3895,Z3895⟩,⟨(B 609),(B 610),Z3895,Z3895⟩,(B 611)⟩⟩⟩,⟨⟨⟨⟨(B 612),(B 613),Z3895,Z3895⟩,⟨(B 614),(B 616),Z3895,Z3895⟩,⟨(B 617),(B 618),Z3895,Z3895⟩,⟨(B 619),(B 621),Z3895,Z3895⟩⟩,⟨⟨(B 622),(B 623),Z3895,Z3895⟩,⟨(B 624),(B 625),Z3895,Z3895⟩,⟨(B 626),(B 627),Z3895,Z3895⟩,⟨(B 628),(B 629),Z3895,Z3895⟩⟩,⟨⟨(B 630),(B 631),Z3895,Z3895⟩,⟨(B 632),(B 633),Z3895,Z3895⟩,⟨(B 634),(B 635),Z3895,Z3895⟩,⟨(B 636),(B 637),Z3895,Z3895⟩⟩,⟨⟨(B 638),(B 639),Z3895,Z3895⟩,⟨(B 640),(B 641),Z3895,Z3895⟩,(B 643),Z3895⟩⟩,⟨⟨⟨(B 644),(B 645),Z3895,Z3895⟩,⟨(B 646),(B 647),Z3895,Z3895⟩,⟨(B 648),(B 649),Z3895,Z3895⟩,⟨(B 650),(B 651),Z3895,Z3895⟩⟩,⟨⟨(B 652),(B 653),Z3895,Z3895⟩,⟨(B 654),(B 655),Z3895,Z3895⟩,⟨(B 656),(B 657),Z3895,Z3895⟩,⟨(B 658),(B 659),Z3895,Z3895⟩⟩,⟨⟨(B 660),(B 661),Z3895,Z3895⟩,⟨(B 662),(B 663),Z3895,Z3895⟩,⟨(B 664),(B 665),Z3895,Z3895⟩,⟨(B 666),(B 667),Z3895,Z3895⟩⟩,⟨⟨(B 668),(B 669),Z3895,Z3895⟩,⟨(B 670),(B 672),Z3895,Z3895⟩,(B 673),Z3895⟩⟩,⟨⟨⟨(B 674),(B 675),Z3895,Z3895⟩,⟨(B 677),(B 678),Z3895,Z3895⟩,⟨(B 679),(B 680),Z3895,Z3895⟩,⟨(B 681),(B 682),Z3895,Z3895⟩⟩,⟨⟨(B 683),(B 684),Z3895,Z3895⟩,⟨(B 685),(B 686),Z3895,Z3895⟩,⟨(B 687),(B 688),Z3895,Z3895⟩,⟨(B 689),(B 690),Z3895,Z3895⟩⟩,⟨⟨(B 691),(B 692),Z3895,Z3895⟩,⟨(B 693),(B 694),Z3895,Z3895⟩,⟨(B 695),(B 696),Z3895,Z3895⟩,⟨(B 697),(B 698),Z3895,Z3895⟩⟩,⟨⟨(B 699),(B 700),Z3895,Z3895⟩,⟨(B 701),(B 702),Z3895,Z3895⟩,(B 703),Z3895⟩⟩,⟨⟨⟨(B 704),(B 705),Z3895,Z3895⟩,⟨(B 706),(B 707),Z3895,Z3895⟩,⟨(B 708),(B 709),Z3895,Z3895⟩,(B 710)⟩,⟨⟨(B 711),(B 712),Z3895,Z3895⟩,⟨(B 713),(B 714),Z3895,Z3895⟩,⟨(B 715),(B 716),Z3895,Z3895⟩,(B 718)⟩,⟨⟨(B 719),(B 721),Z3895,Z3895⟩,⟨(B 722),(B 723),Z3895,Z3895⟩,⟨(B 724),(B 725),Z3895,Z3895⟩,(B 726)⟩,⟨⟨(B 727),(B 728),Z3895,Z3895⟩,⟨(B 729),(B 730),Z3895,Z3895⟩,⟨(B 731),(B 734),Z3895,Z3895⟩,(B 736)⟩⟩⟩,⟨⟨⟨⟨(B 737),(B 738),Z3895,Z3895⟩,⟨(B 739),(B 740),Z3895,Z3895⟩,⟨(B 741),(B 742),Z3895,Z3895⟩,⟨(B 743),(B 744),Z3895,Z3895⟩⟩,⟨⟨(B 746),(B 747),Z3895,Z3895⟩,⟨(B 748),(B 749),Z3895,Z3895⟩,⟨(B 750),(B 751),Z3895,Z3895⟩,⟨(B 752),(B 753),Z3895,Z3895⟩⟩,⟨⟨(B 754),(B 755),Z3895,Z3895⟩,⟨(B 756),(B 757),Z3895,Z3895⟩,⟨(B 758),(B 759),Z3895,Z3895⟩,⟨(B 760),(B 761),Z3895,Z3895⟩⟩,⟨⟨(B 762),(B 763),Z3895,Z3895⟩,⟨(B 764),(B 765),Z3895,Z3895⟩,(B 766),Z3895⟩⟩,⟨⟨⟨(B 767),(B 768),Z3895,Z3895⟩,⟨(B 769),(B 770),Z3895,Z3895⟩,⟨(B 771),(B 772),Z3895,Z3895⟩,⟨(B 773),(B 774),Z3895,Z3895⟩⟩,⟨⟨(B 775),(B 776),Z3895,Z3895⟩,⟨(B 777),(B 778),Z3895,Z3895⟩,⟨(B 779),(B 780),Z3895,Z3895⟩,⟨(B 781),(B 782),Z3895,Z3895⟩⟩,⟨⟨(B 783),(B 784),Z3895,Z3895⟩,⟨(B 785),(B 786),Z3895,Z3895⟩,⟨(B 787),(B 788),Z3895,Z3895⟩,⟨(B 789),(B 790),Z3895,Z3895⟩⟩,⟨⟨(B 791),(B 792),Z3895,Z3895⟩,⟨(B 793),(B 794),Z3895,Z3895⟩,(B 795),Z3895⟩⟩,⟨⟨⟨(B 796),(B 797),Z3895,Z3895⟩,⟨(B 798),(B 799),Z3895,Z3895⟩,⟨(B 800),(B 801),Z3895,Z3895⟩,⟨(B 802),(B 803),Z3895,Z3895⟩⟩,⟨⟨(B 804),(B 805),Z3895,Z3895⟩,⟨(B 806),(B 807),Z3895,Z3895⟩,⟨(B 808),(B 809),Z3895,Z3895⟩,⟨(B 810),(B 811),Z3895,Z3895⟩⟩,⟨⟨(B 812),(B 813),Z3895,Z3895⟩,⟨(B 814),(B 815),Z3895,Z3895⟩,⟨(B 816),(B 817),Z3895,Z3895⟩,⟨(B 818),(B 819),Z3895,Z3895⟩⟩,⟨⟨(B 820),(B 821),Z3895,Z3895⟩,⟨(B 822),(B 823),Z3895,Z3895⟩,(B 824),Z3895⟩⟩,⟨⟨⟨Z2269,(R Z2430 u112 112),Z3895,Z3895⟩,⟨Z3778,Z3933,Z3895,Z3895⟩,⟨Z2762,(R u65 Z412 65),Z3895,Z3895⟩,Z3566⟩,⟨⟨Z1760,Z4107,Z3895,Z3895⟩,⟨Z3641,Z1417,Z3895,Z3895⟩,⟨(R u52 Z2666 52),(R u57 Z3122 57),Z3895,Z3895⟩,(R u70 Z1947 70)⟩,⟨⟨Z4151,(R u65 Z1673 65),Z3895,Z3895⟩,⟨Z1190,Z4125,Z3895,Z3895⟩,⟨Z3323,Z3390,Z3895,Z3895⟩,Z368⟩,⟨⟨Z875,Z3982,Z3895,Z3895⟩,⟨(R u57 Z2926 57),(R u71 (R u65 Z115 65) 71),Z3895,Z3895⟩,⟨Z3498,(R (R Z2645 u116 116) u123 123),Z3895,Z3895⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨Z1744,Z3424,Z3895,Z3895⟩,⟨Z3351,(R u48 Z746 48),Z3895,Z3895⟩,⟨(R u52 Z2648 52),Z2253,Z3895,Z3895⟩,Z2726⟩,⟨⟨Z4016,(R u57 Z1226 57),Z3895,Z3895⟩,⟨(R u57 Z2915 57),(R u71 Z301 71),Z3895,Z3895⟩,⟨Z478,(R u48 Z2230 48),Z3895,Z3895⟩,Z141⟩,⟨⟨(R u52 Z2663 52),(R u48 Z2386 48),Z3895,Z3895⟩,⟨Z3670,(R Z919 u27 27),Z3895,Z3895⟩,⟨Z3997,(R (R Z2061 u112 112) u120 120),Z3895,Z3895⟩,Z3282⟩,⟨⟨Z2776,Z3913,Z3895,Z3895⟩,⟨(R (R (R Z3099 u116 116) u122 122) u123 123),(R u52 Z2655 52),Z3895,Z3895⟩,⟨Z3996,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z3895,Z3895⟩,Z1017⟩⟩,⟨⟨⟨Z3199,(R (R (R u91 Z1373 91) u95 95) u123 123),Z3895,Z3895⟩,⟨Z552,(R u70 Z1086 70),Z3895,Z3895⟩,⟨(R u57 Z2493 57),(R u71 Z730 71),Z3895,Z3895⟩,Z3864⟩,⟨⟨(R u93 Z1514 93),(R u52 Z2665 52),Z3895,Z3895⟩,⟨Z2755,Z1860,Z3895,Z3895⟩,⟨(R Z4098 u120 120),Z4103,Z3895,Z3895⟩,Z2227⟩,⟨⟨(R u65 Z31 65),(R u57 Z2924 57),Z3895,Z3895⟩,⟨(R u57 Z2956 57),Z1008,Z3895,Z3895⟩,⟨Z440,(R (R Z4158 u117 117) u120 120),Z3895,Z3895⟩,Z1172⟩,⟨⟨(R u6 Z258 6),(R u48 Z2457 48),Z3895,Z3895⟩,⟨Z3181,Z2395,Z3895,Z3895⟩,⟨(R u57 Z2916 57),Z1774,Z3895,Z3895⟩,(R (R Z601 u5 5) u29 29)⟩⟩,⟨⟨⟨Z2810,Z4155,Z3895,Z3895⟩,⟨Z4050,Z972,Z3895,Z3895⟩,⟨Z3935,Z3980,Z3895,Z3895⟩,Z3879⟩,⟨⟨Z562,Z1736,Z3895,Z3895⟩,⟨(R u57 Z2947 57),(R u71 Z312 71),Z3895,Z3895⟩,⟨(R u70 (R u65 Z68 65) 70),(R u91 Z926 91),Z3895,Z3895⟩,(R u57 Z2503 57)⟩,⟨⟨(R u57 Z2929 57),(R Z4163 u120 120),Z3895,Z3895⟩,⟨Z1609,Z460,Z3895,Z3895⟩,⟨Z4004,Z3895,Z3895,Z3895⟩,Z991⟩,⟨⟨(R u93 Z1511 93),Z3875,Z3895,Z3895⟩,⟨Z1789,(R u65 Z23 65),Z3895,Z3895⟩,⟨Z3198,Z3741,Z3895,Z3895⟩,(R u57 Z2070 57)⟩⟩,⟨⟨⟨(R Z3929 u117 117),(R u57 Z2080 57),Z3895,Z3895⟩,⟨(R Z4109 u120 120),Z3443,Z3895,Z3895⟩,⟨Z2034,(R u71 Z302 71),Z3895,Z3895⟩,(R u121 Z2100 121)⟩,⟨⟨Z3953,(R u57 Z2917 57),Z3895,Z3895⟩,⟨Z3264,Z1733,Z3895,Z3895⟩,⟨(R Z2220 u123 123),(R u121 Z2098 121),Z3895,Z3895⟩,Z4056⟩,⟨⟨(R u52 Z2871 52),Z1533,Z3895,Z3895⟩,⟨(R u70 Z276 70),(R u71 (R u70 Z345 70) 71),Z3895,Z3895⟩,⟨Z4093,(R Z4119 u120 120),Z3895,Z3895⟩,Z2374⟩,⟨⟨(R (R Z2855 u117 117) u120 120),(R u127 Z2427 127),Z3895,Z3895⟩,⟨(R u48 Z752 48),Z2263,Z3895,Z3895⟩,⟨(R u7 Z287 7),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z3895,Z3895⟩,(R Z4135 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3920,Z3895,Z3895⟩,⟨Z3372,(R u6 Z1063 6),Z3895,Z3895⟩,⟨Z882,(R u65 Z22 65),Z3895,Z3895⟩,⟨Z4022,(R u127 Z2424 127),Z3895,Z3895⟩⟩,⟨⟨(R u71 Z2002 71),Z2138,Z3895,Z3895⟩,⟨Z1610,Z3633,Z3895,Z3895⟩,⟨(R Z4006 u117 117),(R u57 Z2499 57),Z3895,Z3895⟩,⟨Z3919,(R u1 Z385 1),Z3895,Z3895⟩⟩,⟨⟨Z3958,(R u93 Z1516 93),Z3895,Z3895⟩,⟨Z577,Z561,Z3895,Z3895⟩,⟨Z472,(R u65 Z405 65),Z3895,Z3895⟩,⟨(R Z1002 u116 116),(R u121 Z2106 121),Z3895,Z3895⟩⟩,⟨⟨Z896,Z3642,Z3895,Z3895⟩,⟨Z1829,(R Z2381 u112 112),Z3895,Z3895⟩,Z3183,Z3895⟩⟩,⟨⟨⟨(R u57 Z3111 57),Z4025,Z3895,Z3895⟩,⟨Z1741,Z4121,Z3895,Z3895⟩,⟨(R u6 Z1909 6),Z3569,Z3895,Z3895⟩,⟨Z951,Z3866,Z3895,Z3895⟩⟩,⟨⟨Z1079,(R u48 Z3284 48),Z3895,Z3895⟩,⟨(R Z500 u27 27),Z3984,Z3895,Z3895⟩,⟨(R (R Z1317 u89 89) u122 122),Z3861,Z3895,Z3895⟩,⟨Z4102,Z2192,Z3895,Z3895⟩⟩,⟨⟨Z4110,(R u48 Z3281 48),Z3895,Z3895⟩,⟨(R u121 Z2529 121),Z557,Z3895,Z3895⟩,⟨(R Z2217 u123 123),Z3881,Z3895,Z3895⟩,⟨(R Z1634 u95 95),(R u57 Z2490 57),Z3895,Z3895⟩⟩,⟨⟨Z4037,Z814,Z3895,Z3895⟩,⟨Z1832,Z1869,Z3895,Z3895⟩,Z3661,Z3895⟩⟩,⟨⟨⟨Z2287,Z1731,Z3895,Z3895⟩,⟨Z1880,(R Z1637 u95 95),Z3895,Z3895⟩,⟨(R Z2646 u123 123),Z3335,Z3895,Z3895⟩,⟨Z3957,(R Z1849 u116 116),Z3895,Z3895⟩⟩,⟨⟨Z3823,Z2753,Z3895,Z3895⟩,⟨Z579,Z4012,Z3895,Z3895⟩,⟨Z1695,(R Z4008 u120 120),Z3895,Z3895⟩,⟨(R u70 Z1940 70),Z1798,Z3895,Z3895⟩⟩,⟨⟨Z3900,Z1777,Z3895,Z3895⟩,⟨(R u7 (R Z298 u5 5) 7),Z3858,Z3895,Z3895⟩,⟨Z4126,(R u57 Z2076 57),Z3895,Z3895⟩,⟨(R Z2272 u112 112),Z421,Z3895,Z3895⟩⟩,⟨⟨Z3327,Z1612,Z3895,Z3895⟩,⟨Z854,(R Z1850 u116 116),Z3895,Z3895⟩,(R (R Z2803 u117 117) u120 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z679 70),Z3895,Z3895⟩,⟨Z3715,Z3617,Z3895,Z3895⟩,⟨Z760,(R u1 Z1647 1),Z3895,Z3895⟩,Z3432⟩,⟨⟨Z3940,Z1525,Z3895,Z3895⟩,⟨Z4036,Z3995,Z3895,Z3895⟩,⟨Z2722,(R u48 Z2439 48),Z3895,Z3895⟩,(R u1 Z16 1)⟩,⟨⟨Z3992,(R Z4108 u117 117),Z3895,Z3895⟩,⟨Z2197,Z4060,Z3895,Z3895⟩,⟨Z2233,Z1626,Z3895,Z3895⟩,Z1716⟩,⟨⟨Z886,Z3975,Z3895,Z3895⟩,⟨(R Z4162 u120 120),Z2768,Z3895,Z3895⟩,⟨(R u93 Z1513 93),Z4051,Z3895,Z3895⟩,Z2257⟩⟩⟩,⟨⟨⟨⟨(R u70 Z275 70),Z2566,Z3895,Z3895⟩,⟨(R u57 Z2953 57),(R u7 Z297 7),Z3895,Z3895⟩,⟨(R u48 Z2384 48),(R u57 Z2078 57),Z3895,Z3895⟩,⟨(R u57 Z2949 57),(R u57 Z2920 57),Z3895,Z3895⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z2591 u116 116) u122 122),Z3895,Z3895⟩,⟨Z3943,(R u7 Z1973 7),Z3895,Z3895⟩,⟨(R u70 Z674 70),Z2297,Z3895,Z3895⟩,⟨Z860,Z3927,Z3895,Z3895⟩⟩,⟨⟨(R u57 Z2925 57),Z522,Z3895,Z3895⟩,⟨(R u71 Z311 71),(R u1 Z1656 1),Z3895,Z3895⟩,⟨Z3877,(R u71 (R u70 Z343 70) 71),Z3895,Z3895⟩,⟨(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z889,Z3895,Z3895⟩⟩,⟨⟨(R u7 Z1965 7),Z3979,Z3895,Z3895⟩,⟨(R u70 Z1089 70),(R u7 (R u1 Z101 1) 7),Z3895,Z3895⟩,Z568,Z3895⟩⟩,⟨⟨⟨Z3434,(R u6 Z1924 6),Z3895,Z3895⟩,⟨Z1746,(R (R Z2589 u116 116) u122 122),Z3895,Z3895⟩,⟨(R u57 Z2067 57),(R u65 Z1679 65),Z3895,Z3895⟩,⟨Z3873,Z2264,Z3895,Z3895⟩⟩,⟨⟨Z1847,Z2239,Z3895,Z3895⟩,⟨(R u65 Z1685 65),(R (R u91 (R Z1372 u89 89) 91) u123 123),Z3895,Z3895⟩,⟨(R u70 Z1941 70),Z2758,Z3895,Z3895⟩,⟨Z863,Z2334,Z3895,Z3895⟩⟩,⟨⟨(R (R Z2801 u117 117) u120 120),Z3839,Z3895,Z3895⟩,⟨(R u6 (R Z264 u5 5) 6),(R u127 Z3294 127),Z3895,Z3895⟩,⟨(R u65 Z821 65),Z3840,Z3895,Z3895⟩,⟨Z2306,Z878,Z3895,Z3895⟩⟩,⟨⟨Z4090,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z3895,Z3895⟩,⟨(R u70 Z1102 70),(R u65 Z834 65),Z3895,Z3895⟩,Z3528,Z3895⟩⟩,⟨⟨⟨Z4035,(R u7 Z1124 7),Z3895,Z3895⟩,⟨Z2336,(R u91 Z942 91),Z3895,Z3895⟩,⟨(R u48 Z3276 48),(R u7 Z1127 7),Z3895,Z3895⟩,⟨(R u71 Z1152 71),(R u57 Z3013 57),Z3895,Z3895⟩⟩,⟨⟨Z2797,Z2203,Z3895,Z3895⟩,⟨Z2309,Z3472,Z3895,Z3895⟩,⟨Z1181,Z1497,Z3895,Z3895⟩,⟨Z474,Z2301,Z3895,Z3895⟩⟩,⟨⟨(R u48 Z2019 48),(R Z2219 u123 123),Z3895,Z3895⟩,⟨(R u93 Z1462 93),Z3915,Z3895,Z3895⟩,⟨Z548,(R u52 Z2650 52),Z3895,Z3895⟩,⟨Z3320,(R u52 Z2662 52),Z3895,Z3895⟩⟩,⟨⟨(R (R Z2641 u116 116) u123 123),Z4129,Z3895,Z3895⟩,⟨Z431,(R u7 Z697 7),Z3895,Z3895⟩,Z3959,Z3895⟩⟩,⟨⟨⟨Z4021,(R u48 Z2333 48),Z3895,Z3895⟩,⟨(R u71 Z308 71),Z1783,Z3895,Z3895⟩,⟨(R u65 Z824 65),Z3862,Z3895,Z3895⟩,(R u65 Z1682 65)⟩,⟨⟨Z2421,Z2796,Z3895,Z3895⟩,⟨Z619,Z1778,Z3895,Z3895⟩,⟨Z3809,(R u70 Z670 70),Z3895,Z3895⟩,Z3917⟩,⟨⟨(R (R Z3207 u122 122) u125 125),(R u65 Z21 65),Z3895,Z3895⟩,⟨Z1707,Z2725,Z3895,Z3895⟩,⟨Z1390,(R u71 (R Z314 u69 69) 71),Z3895,Z3895⟩,(R u71 Z1148 71)⟩,⟨⟨Z1274,Z1413,Z3895,Z3895⟩,⟨Z3386,Z3433,Z3895,Z3895⟩,⟨(R u91 Z519 91),Z1392,Z3895,Z3895⟩,Z2198⟩⟩⟩,⟨⟨⟨⟨(R u91 Z1411 91),(R u48 Z3283 48),Z3895,Z3895⟩,⟨Z2577,Z3981,Z3895,Z3895⟩,⟨Z3764,(R u57 Z2502 57),Z3895,Z3895⟩,⟨Z4147,Z537,Z3895,Z3895⟩⟩,⟨⟨Z3615,Z2813,Z3895,Z3895⟩,⟨(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z3921,Z3895,Z3895⟩,⟨Z2348,Z549,Z3895,Z3895⟩,⟨Z507,Z847,Z3895,Z3895⟩⟩,⟨⟨(R Z3208 u125 125),Z2706,Z3895,Z3895⟩,⟨Z3430,(R u57 Z2505 57),Z3895,Z3895⟩,⟨Z1926,(R u7 Z286 7),Z3895,Z3895⟩,⟨(R Z2592 u122 122),(R u52 Z2656 52),Z3895,Z3895⟩⟩,⟨⟨Z4032,Z1587,Z3895,Z3895⟩,⟨Z437,Z2259,Z3895,Z3895⟩,(R u93 Z1035 93),Z3895⟩⟩,⟨⟨⟨(R Z2327 u125 125),(R u48 Z2340 48),Z3895,Z3895⟩,⟨(R u48 Z2241 48),Z1611,Z3895,Z3895⟩,⟨Z3967,(R u48 Z2342 48),Z3895,Z3895⟩,⟨Z1866,(R u48 Z3278 48),Z3895,Z3895⟩⟩,⟨⟨Z4026,Z3859,Z3895,Z3895⟩,⟨(R u7 Z1116 7),(R u93 Z618 93),Z3895,Z3895⟩,⟨Z1492,Z4009,Z3895,Z3895⟩,⟨Z3896,Z2863,Z3895,Z3895⟩⟩,⟨⟨Z1496,(R Z4136 u120 120),Z3895,Z3895⟩,⟨Z3713,Z3412,Z3895,Z3895⟩,⟨(R u48 Z2458 48),Z868,Z3895,Z3895⟩,⟨Z1388,Z4123,Z3895,Z3895⟩⟩,⟨⟨Z979,Z3918,Z3895,Z3895⟩,⟨(R u48 Z2236 48),Z1110,Z3895,Z3895⟩,Z911,Z3895⟩⟩,⟨⟨⟨(R u57 Z2952 57),(R u48 Z2387 48),Z3895,Z3895⟩,⟨(R u70 Z673 70),(R u127 Z2425 127),Z3895,Z3895⟩,⟨(R Z2328 u125 125),Z2194,Z3895,Z3895⟩,⟨(R u91 Z506 91),Z2363,Z3895,Z3895⟩⟩,⟨⟨Z4114,(R u71 Z2000 71),Z3895,Z3895⟩,⟨(R u7 (R u1 Z89 1) 7),(R Z1874 u5 5),Z3895,Z3895⟩,⟨(R u1 Z798 1),Z1292,Z3895,Z3895⟩,⟨Z1526,(R u1 Z373 1),Z3895,Z3895⟩⟩,⟨⟨Z2117,Z4095,Z3895,Z3895⟩,⟨Z4099,Z2636,Z3895,Z3895⟩,⟨Z533,(R u91 Z1403 91),Z3895,Z3895⟩,⟨(R u48 Z2461 48),(R Z4028 u120 120),Z3895,Z3895⟩⟩,⟨⟨Z4019,(R (R Z1318 u89 89) u122 122),Z3895,Z3895⟩,⟨Z1387,(R u52 Z2654 52),Z3895,Z3895⟩,Z1698,Z3895⟩⟩,⟨⟨⟨(R u71 Z717 71),(R u52 Z2878 52),Z3895,Z3895⟩,⟨(R u52 Z2651 52),(R u57 Z2918 57),Z3895,Z3895⟩,⟨(R u91 Z929 91),(R u65 Z837 65),Z3895,Z3895⟩,(R u6 Z638 6)⟩,⟨⟨Z1275,(R u71 (R u70 Z342 70) 71),Z3895,Z3895⟩,⟨(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),(R u70 Z279 70),Z3895,Z3895⟩,⟨Z2148,(R u48 Z2459 48),Z3895,Z3895⟩,(R u65 Z1676 65)⟩,⟨⟨(R u65 Z1681 65),(R (R Z1319 u89 89) u122 122),Z3895,Z3895⟩,⟨Z2214,Z1883,Z3895,Z3895⟩,⟨Z2315,Z2721,Z3895,Z3895⟩,(R u91 Z510 91)⟩,⟨⟨(R Z1000 u116 116),Z3420,Z3895,Z3895⟩,⟨(R u57 Z3002 57),Z3863,Z3895,Z3895⟩,⟨Z1293,(R u121 Z2522 121),Z3895,Z3895⟩,(R u1 Z17 1)⟩⟩⟩,⟨⟨⟨⟨Z3906,Z3158,Z3895,Z3895⟩,⟨Z4120,(R Z2379 u112 112),Z3895,Z3895⟩,⟨(R (R Z3206 u122 122) u125 125),Z2276,Z3895,Z3895⟩,(R Z1158 u95 95)⟩,⟨⟨(R Z3932 u120 120),Z2251,Z3895,Z3895⟩,⟨Z3934,(R Z417 u89 89),Z3895,Z3895⟩,⟨(R (R Z2642 u116 116) u123 123),(R u57 Z3110 57),Z3895,Z3895⟩,Z567⟩,⟨⟨Z1194,Z3337,Z3895,Z3895⟩,⟨Z2317,(R u121 Z2093 121),Z3895,Z3895⟩,⟨Z3916,(R u52 Z2649 52),Z3895,Z3895⟩,Z3907⟩,⟨⟨Z2360,Z2764,Z3895,Z3895⟩,⟨Z2329,Z4020,Z3895,Z3895⟩,⟨Z1799,(R u70 Z664 70),Z3895,Z3895⟩,Z3674⟩⟩,⟨⟨⟨(R u57 Z2506 57),(R u7 Z688 7),Z3895,Z3895⟩,⟨(R u7 Z296 7),(R u52 Z2667 52),Z3895,Z3895⟩,⟨Z451,(R (R Z1320 u89 89) u122 122),Z3895,Z3895⟩,Z2196⟩,⟨⟨Z2488,Z578,Z3895,Z3895⟩,⟨(R Z3931 u120 120),Z2225,Z3895,Z3895⟩,⟨Z3733,(R u7 (R u6 Z318 6) 7),Z3895,Z3895⟩,(R u70 Z274 70)⟩,⟨⟨Z3488,Z2335,Z3895,Z3895⟩,⟨(R (R Z3101 u122 122) u123 123),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z3895,Z3895⟩,⟨Z3961,Z2361,Z3895,Z3895⟩,Z1412⟩,⟨⟨Z792,Z880,Z3895,Z3895⟩,⟨(R u65 Z1675 65),(R u121 Z2102 121),Z3895,Z3895⟩,⟨Z4023,(R (R Z2800 u117 117) u120 120),Z3895,Z3895⟩,Z4001⟩⟩,⟨⟨⟨(R Z4005 u117 117),(R u70 Z1100 70),Z3895,Z3895⟩,⟨Z2574,(R (R Z2644 u116 116) u123 123),Z3895,Z3895⟩,⟨Z3973,Z457,Z3895,Z3895⟩,Z1725⟩,⟨⟨(R u7 Z1962 7),Z2639,Z3895,Z3895⟩,⟨(R u91 Z1407 91),Z3708,Z3895,Z3895⟩,⟨Z3994,Z3512,Z3895,Z3895⟩,(R Z4058 u117 117)⟩,⟨⟨Z1722,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z3895,Z3895⟩,⟨Z3805,Z3942,Z3895,Z3895⟩,⟨Z3445,Z2298,Z3895,Z3895⟩,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z403 65),Z527,Z3895,Z3895⟩,⟨Z2064,(R u7 (R u1 Z100 1) 7),Z3895,Z3895⟩,⟨Z2862,Z4015,Z3895,Z3895⟩,Z4104⟩⟩,⟨⟨⟨Z3945,(R u93 Z1510 93),Z3895,Z3895⟩,⟨Z3990,(R Z2323 u125 125),Z3895,Z3895⟩,⟨Z3486,Z4092,Z3895,Z3895⟩,Z1905⟩,⟨⟨Z3616,(R u7 Z1118 7),Z3895,Z3895⟩,⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2914 57),Z3895,Z3895⟩,⟨Z1306,Z3983,Z3895,Z3895⟩,(R u91 Z1402 91)⟩,⟨⟨Z2291,(R Z4043 u117 117),Z3895,Z3895⟩,⟨(R u127 Z2849 127),Z575,Z3895,Z3895⟩,⟨Z2620,(R (R Z1904 u69 69) u117 117),Z3895,Z3895⟩,Z3860⟩,⟨⟨Z1693,(R u52 Z2657 52),Z3895,Z3895⟩,⟨Z4100,(R u52 Z2661 52),Z3895,Z3895⟩,⟨(R Z1212 u120 120),(R u57 Z2955 57),Z3895,Z3895⟩,Z2756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2586,Z3895,Z3895⟩,⟨(R u57 Z2922 57),Z3303,Z3895,Z3895⟩,⟨Z3052,Z1004,Z3895,Z3895⟩,⟨(R Z2274 u112 112),Z4156,Z3895,Z3895⟩⟩,⟨⟨Z3635,(R u48 Z2332 48),Z3895,Z3895⟩,⟨(R u121 Z2516 121),(R Z2166 u122 122),Z3895,Z3895⟩,⟨(R u57 Z2081 57),Z2191,Z3895,Z3895⟩,⟨Z2130,(R u48 Z2456 48),Z3895,Z3895⟩⟩,⟨⟨Z1523,(R u48 Z758 48),Z3895,Z3895⟩,⟨(R u52 Z2659 52),Z4138,Z3895,Z3895⟩,⟨(R u48 Z3280 48),Z4165,Z3895,Z3895⟩,⟨Z3828,Z190,Z3895,Z3895⟩⟩,⟨⟨(R u57 Z2954 57),(R Z1851 u116 116),Z3895,Z3895⟩,⟨Z1704,Z2883,Z3895,Z3895⟩,Z1769,Z3895⟩⟩,⟨⟨⟨(R u71 Z723 71),(R u121 Z2942 121),Z3895,Z3895⟩,⟨(R u70 Z277 70),(R Z628 u69 69),Z3895,Z3895⟩,⟨(R u48 Z2025 48),(R u91 Z1406 91),Z3895,Z3895⟩,⟨(R (R Z1053 u69 69) u117 117),Z856,Z3895,Z3895⟩⟩,⟨⟨(R u57 Z2921 57),(R u70 Z1103 70),Z3895,Z3895⟩,⟨(R Z1638 u95 95),(R u127 Z2420 127),Z3895,Z3895⟩,⟨Z1414,(R u91 Z1409 91),Z3895,Z3895⟩,⟨(R u57 Z2948 57),Z3718,Z3895,Z3895⟩⟩,⟨⟨(R u91 Z512 91),(R u65 Z830 65),Z3895,Z3895⟩,⟨Z3317,Z1309,Z3895,Z3895⟩,⟨Z2311,Z2703,Z3895,Z3895⟩,⟨Z1773,Z3991,Z3895,Z3895⟩⟩,⟨⟨Z931,(R u93 Z1517 93),Z3895,Z3895⟩,⟨(R u65 Z33 65),Z3663,Z3895,Z3895⟩,Z3989,Z3895⟩⟩,⟨⟨⟨(R u48 Z2437 48),Z1375,Z3895,Z3895⟩,⟨(R u70 Z676 70),Z3760,Z3895,Z3895⟩,⟨(R u71 Z1155 71),Z3758,Z3895,Z3895⟩,⟨(R u71 Z2004 71),(R (R u1 Z18 1) u5 5),Z3895,Z3895⟩⟩,⟨⟨(R u1 Z5 1),(R u48 Z2444 48),Z3895,Z3895⟩,⟨(R u48 Z755 48),Z3564,Z3895,Z3895⟩,⟨(R Z2325 u125 125),Z528,Z3895,Z3895⟩,⟨(R u91 Z1410 91),Z3458,Z3895,Z3895⟩⟩,⟨⟨Z3707,Z897,Z3895,Z3895⟩,⟨Z898,(R Z3972 u120 120),Z3895,Z3895⟩,⟨(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R u7 Z1976 7),Z3895,Z3895⟩,⟨(R u71 Z303 71),(R u70 Z278 70),Z3895,Z3895⟩⟩,⟨⟨Z1178,Z1294,Z3895,Z3895⟩,⟨Z1800,Z2382,Z3895,Z3895⟩,(R u48 Z2383 48),Z3895⟩⟩,⟨⟨⟨Z4045,Z1286,Z3895,Z3895⟩,⟨Z1277,(R u65 Z409 65),Z3895,Z3895⟩,⟨Z2807,(R u48 Z2343 48),Z3895,Z3895⟩,Z2265⟩,⟨⟨(R u70 Z1951 70),Z3180,Z3895,Z3895⟩,⟨Z504,(R Z4153 u117 117),Z3895,Z3895⟩,⟨Z454,(R u52 Z2664 52),Z3895,Z3895⟩,Z550⟩,⟨⟨(R u71 Z1142 71),Z1269,Z3895,Z3895⟩,⟨(R u70 Z1944 70),Z1393,Z3895,Z3895⟩,⟨(R u1 Z379 1),Z4010,Z3895,Z3895⟩,Z2809⟩,⟨⟨Z1821,Z2158,Z3895,Z3895⟩,⟨Z3618,Z424,Z3895,Z3895⟩,⟨(R u57 Z3001 57),Z2767,Z3895,Z3895⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z370 1),(R u57 Z2950 57),Z3895,Z3895⟩,⟨Z3328,(R (R (R Z3100 u116 116) u122 122) u123 123),Z3895,Z3895⟩,⟨Z187,(R u52 Z2653 52),Z3895,Z3895⟩,⟨Z574,Z3656,Z3895,Z3895⟩⟩,⟨⟨Z580,(R u93 Z625 93),Z3895,Z3895⟩,⟨(R Z2537 u117 117),(R (R u93 (R Z1479 u89 89) 93) u125 125),Z3895,Z3895⟩,⟨Z3759,Z4150,Z3895,Z3895⟩,⟨(R u7 (R u6 Z316 6) 7),Z686,Z3895,Z3895⟩⟩,⟨⟨Z3446,(R u70 Z667 70),Z3895,Z3895⟩,⟨Z2232,Z315,Z3895,Z3895⟩,⟨(R u70 Z1949 70),Z3831,Z3895,Z3895⟩,⟨Z2869,(R u65 Z399 65),Z3895,Z3895⟩⟩,⟨⟨(R u70 Z1093 70),Z884,Z3895,Z3895⟩,⟨Z2541,Z751,Z3895,Z3895⟩,Z1852,Z3895⟩⟩,⟨⟨⟨Z3696,(R u7 (R u1 Z99 1) 7),Z3895,Z3895⟩,⟨(R Z4154 u120 120),Z2124,Z3895,Z3895⟩,⟨Z466,(R Z2168 u122 122),Z3895,Z3895⟩,⟨(R u57 Z1225 57),(R (R Z2802 u117 117) u120 120),Z3895,Z3895⟩⟩,⟨⟨(R Z4059 u120 120),Z3878,Z3895,Z3895⟩,⟨Z3716,(R u48 Z2389 48),Z3895,Z3895⟩,⟨(R u7 Z700 7),(R u7 Z691 7),Z3895,Z3895⟩,⟨Z4137,(R u70 Z1938 70),Z3895,Z3895⟩⟩,⟨⟨Z1291,Z1730,Z3895,Z3895⟩,⟨(R u71 Z1994 71),(R u57 Z2951 57),Z3895,Z3895⟩,⟨(R Z1316 u89 89),(R u52 Z2658 52),Z3895,Z3895⟩,⟨(R u7 Z701 7),(R u71 Z727 71),Z3895,Z3895⟩⟩,⟨⟨(R u52 Z2652 52),Z3182,Z3895,Z3895⟩,⟨Z3965,Z1163,Z3895,Z3895⟩,Z3200,Z3895⟩⟩,⟨⟨⟨Z3437,(R u6 Z1912 6),Z3895,Z3895⟩,⟨Z1057,(R Z1846 u116 116),Z3895,Z3895⟩,⟨Z2362,(R u91 Z516 91),Z3895,Z3895⟩,⟨(R Z2221 u123 123),Z3651,Z3895,Z3895⟩⟩,⟨⟨Z3620,(R u71 Z313 71),Z3895,Z3895⟩,⟨Z4038,Z3184,Z3895,Z3895⟩,⟨(R u93 Z616 93),(R (R Z3316 u112 112) u120 120),Z3895,Z3895⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u6 (R u1 Z36 1) 6),Z3895,Z3895⟩⟩,⟨⟨Z1840,Z3761,Z3895,Z3895⟩,⟨Z1394,Z3534,Z3895,Z3895⟩,⟨Z2170,Z560,Z3895,Z3895⟩,⟨(R u127 Z2422 127),(R u127 Z3297 127),Z3895,Z3895⟩⟩,⟨⟨Z3097,(R Z4118 u117 117),Z3895,Z3895⟩,⟨Z4117,(R u48 Z749 48),Z3895,Z3895⟩,(R Z2377 u112 112),Z3895⟩⟩,⟨⟨⟨(R (R (R Z3102 u116 116) u122 122) u123 123),Z1775,Z3895,Z3895⟩,⟨(R u91 Z933 91),Z563,Z3895,Z3895⟩,⟨(R u127 Z2850 127),(R u91 Z1356 91),Z3895,Z3895⟩,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1099 70),Z3895,Z3895⟩,⟨(R u65 Z396 65),(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z3895,Z3895⟩,⟨(R Z840 u89 89),(R (R Z1902 u69 69) u117 117),Z3895,Z3895⟩,(R u121 Z2109 121)⟩,⟨⟨(R u57 Z2072 57),Z4057,Z3895,Z3895⟩,⟨(R u65 Z1670 65),Z1520,Z3895,Z3895⟩,⟨Z4061,Z4046,Z3895,Z3895⟩,(R u71 Z1991 71)⟩,⟨⟨Z2754,Z3902,Z3895,Z3895⟩,⟨Z4053,(R u6 Z256 6),Z3895,Z3895⟩,⟨Z3817,(R u127 Z3291 127),Z3895,Z3895⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u91 Z1408 91),(R Z1848 u116 116),Z3895,Z3895⟩,⟨Z1613,(R u91 Z503 91),Z3895,Z3895⟩,⟨(R u70 (R u65 Z62 65) 70),Z2299,Z3895,Z3895⟩,⟨(R u70 Z1097 70),Z3829,Z3895,Z3895⟩⟩,⟨⟨(R u48 Z2234 48),Z1721,Z3895,Z3895⟩,⟨Z3737,Z3876,Z3895,Z3895⟩,⟨(R u57 Z2927 57),Z3075,Z3895,Z3895⟩,⟨(R u121 Z2107 121),Z1395,Z3895,Z3895⟩⟩,⟨⟨(R u52 Z2860 52),Z1889,Z3895,Z3895⟩,⟨Z1415,(R Z2164 u122 122),Z3895,Z3895⟩,⟨Z3352,(R u71 Z1146 71),Z3895,Z3895⟩,⟨(R Z4007 u120 120),Z1391,Z3895,Z3895⟩⟩,⟨⟨(R u93 Z1041 93),Z1186,Z3895,Z3895⟩,⟨Z2573,Z3835,Z3895,Z3895⟩,Z937,Z3895⟩⟩,⟨⟨⟨Z682,(R u7 Z285 7),Z3895,Z3895⟩,⟨(R u48 Z2330 48),(R u57 Z2928 57),Z3895,Z3895⟩,⟨Z3644,Z1786,Z3895,Z3895⟩,⟨Z4041,(R u70 Z1946 70),Z3895,Z3895⟩⟩,⟨⟨(R u6 Z1077 6),Z3321,Z3895,Z3895⟩,⟨Z4003,(R u6 Z262 6),Z3895,Z3895⟩,⟨Z739,Z1421,Z3895,Z3895⟩,⟨(R Z4027 u117 117),(R u1 Z1644 1),Z3895,Z3895⟩⟩,⟨⟨Z1272,(R u70 Z1950 70),Z3895,Z3895⟩,⟨(R Z1506 u29 29),(R u121 Z2528 121),Z3895,Z3895⟩,⟨Z1416,(R u48 Z2224 48),Z3895,Z3895⟩,⟨(R u91 Z1405 91),Z3632,Z3895,Z3895⟩⟩,⟨⟨(R u127 Z3245 127),(R u6 (R u1 Z41 1) 6),Z3895,Z3895⟩,⟨Z3417,(R u52 Z2660 52),Z3895,Z3895⟩,Z1754,Z3895⟩⟩,⟨⟨⟨Z4111,Z1389,Z3895,Z3895⟩,⟨Z481,(R Z4159 u117 117),Z3895,Z3895⟩,⟨Z3925,(R u70 (R u65 Z66 65) 70),Z3895,Z3895⟩,⟨(R Z4149 u120 120),Z2011,Z3895,Z3895⟩⟩,⟨⟨(R u93 Z1512 93),(R Z1875 u5 5),Z3895,Z3895⟩,⟨(R u48 Z2460 48),(R u48 Z2341 48),Z3895,Z3895⟩,⟨Z4130,Z1481,Z3895,Z3895⟩,⟨(R u70 Z273 70),Z3563,Z3895,Z3895⟩⟩,⟨⟨(R u6 Z257 6),(R u121 Z2523 121),Z3895,Z3895⟩,⟨Z3905,Z3827,Z3895,Z3895⟩,⟨(R u70 Z271 70),(R Z2326 u125 125),Z3895,Z3895⟩,⟨Z928,Z4052,Z3895,Z3895⟩⟩,⟨⟨(R u93 Z612 93),(R u71 Z2003 71),Z3895,Z3895⟩,⟨Z3903,(R (R Z3209 u122 122) u125 125),Z3895,Z3895⟩,Z845,Z3895⟩⟩,⟨⟨⟨Z2193,Z1493,Z3895,Z3895⟩,⟨Z3602,Z2812,Z3895,Z3895⟩,⟨(R Z2222 u123 123),Z3279,Z3895,Z3895⟩,(R u70 Z1935 70)⟩,⟨⟨Z434,Z3808,Z3895,Z3895⟩,⟨Z4106,Z3955,Z3895,Z3895⟩,⟨Z4011,(R Z4160 u117 117),Z3895,Z3895⟩,(R u121 Z2096 121)⟩,⟨⟨(R u7 Z694 7),Z3385,Z3895,Z3895⟩,⟨(R u48 Z2240 48),Z1420,Z3895,Z3895⟩,⟨(R u7 Z1130 7),Z3550,Z3895,Z3895⟩,Z3179⟩,⟨⟨Z2594,Z2372,Z3895,Z3895⟩,⟨Z1763,Z4002,Z3895,Z3895⟩,⟨(R u48 Z2235 48),(R u7 (R u6 Z317 6) 7),Z3895,Z3895⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨Z771,(R u70 (R Z280 u69 69) 70),Z3895,Z3895⟩,⟨(R Z2169 u122 122),(R u57 Z2074 57),Z3895,Z3895⟩,⟨Z1307,(R u71 Z714 71),Z3895,Z3895⟩,⟨(R Z495 u27 27),Z1494,Z3895,Z3895⟩⟩,⟨⟨(R u70 Z1095 70),Z2161,Z3895,Z3895⟩,⟨(R u91 Z1404 91),Z1640,Z3895,Z3895⟩,⟨(R u52 Z967 52),(R u7 Z703 7),Z3895,Z3895⟩,⟨(R Z4148 u117 117),Z2141,Z3895,Z3895⟩⟩,⟨⟨Z3721,Z463,Z3895,Z3895⟩,⟨Z2165,(R u48 Z2242 48),Z3895,Z3895⟩,⟨Z4042,(R Z999 u116 116),Z3895,Z3895⟩,⟨Z1780,(R Z1001 u116 116),Z3895,Z3895⟩⟩,⟨⟨Z873,Z4039,Z3895,Z3895⟩,⟨Z4030,(R (R Z2062 u112 112) u120 120),Z3895,Z3895⟩,(R Z1636 u95 95),Z3895⟩⟩,⟨⟨⟨(R u6 Z650 6),Z2231,Z3895,Z3895⟩,⟨Z1386,Z433,Z3895,Z3895⟩,⟨(R u48 Z2229 48),Z4029,Z3895,Z3895⟩,⟨(R (R Z2588 u116 116) u122 122),(R Z4128 u120 120),Z3895,Z3895⟩⟩,⟨⟨Z3854,Z4113,Z3895,Z3895⟩,⟨Z1500,Z3947,Z3895,Z3895⟩,⟨(R u6 (R u1 Z42 1) 6),(R Z4127 u117 117),Z3895,Z3895⟩,⟨Z4134,Z1952,Z3895,Z3895⟩⟩,⟨⟨(R u71 Z1139 71),Z3495,Z3895,Z3895⟩,⟨(R u6 Z1918 6),Z2252,Z3895,Z3895⟩,⟨Z3904,(R u71 Z1993 71),Z3895,Z3895⟩,⟨Z656,Z3926,Z3895,Z3895⟩⟩,⟨⟨Z35,Z2278,Z3895,Z3895⟩,⟨(R u48 Z2028 48),Z2806,Z3895,Z3895⟩,(R u7 (R u6 Z319 6) 7),Z3895⟩⟩,⟨⟨⟨Z1418,(R u6 Z1915 6),Z3895,Z3895⟩,⟨Z4096,Z551,Z3895,Z3895⟩,⟨Z2757,(R (R Z3205 u122 122) u125 125),Z3895,Z3895⟩,⟨(R Z1003 u116 116),Z534,Z3895,Z3895⟩⟩,⟨⟨(R Z3971 u120 120),(R (R (R u93 Z1478 93) u95 95) u125 125),Z3895,Z3895⟩,⟨(R (R Z3103 u116 116) u123 123),Z2140,Z3895,Z3895⟩,⟨Z1804,Z3724,Z3895,Z3895⟩,⟨Z3690,(R u70 Z668 70),Z3895,Z3895⟩⟩,⟨⟨(R Z2271 u112 112),(R u71 Z721 71),Z3895,Z3895⟩,⟨Z1427,(R u6 Z255 6),Z3895,Z3895⟩,⟨(R Z2167 u122 122),(R u93 Z1032 93),Z3895,Z3895⟩,⟨Z4091,(R u52 Z2865 52),Z3895,Z3895⟩⟩,⟨⟨(R Z4097 u117 117),(R u48 Z2345 48),Z3895,Z3895⟩,⟨(R u93 Z1509 93),Z3914,Z3895,Z3895⟩,(R (R Z1901 u69 69) u117 117),Z3895⟩⟩,⟨⟨⟨Z3441,Z2226,Z3895,Z3895⟩,⟨(R u71 Z1988 71),(R u48 Z2228 48),Z3895,Z3895⟩,⟨Z1687,Z2223,Z3895,Z3895⟩,Z4133⟩,⟨⟨Z3832,Z2365,Z3895,Z3895⟩,⟨Z553,Z3993,Z3895,Z3895⟩,⟨Z4054,Z1295,Z3895,Z3895⟩,Z3427⟩,⟨⟨(R u91 Z939 91),(R (R Z2593 u116 116) u122 122),Z3895,Z3895⟩,⟨(R Z1213 u120 120),(R u93 Z622 93),Z3895,Z3895⟩,⟨(R u121 Z2104 121),(R Z4044 u120 120),Z3895,Z3895⟩,Z2258⟩,⟨⟨Z4116,Z3275,Z3895,Z3895⟩,⟨Z2154,Z3277,Z3895,Z3895⟩,⟨Z3874,Z1727,Z3895,Z3895⟩,Z3895⟩⟩⟩⟩⟩,Z3895,Z3895,Z3895⟩
    exact refute (finish_target 7 217 (init4 good) pNeg okNeg)
