import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s1650183 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 117661166649416) (lf 1335443) (lf 1335443)) (lf 105015777091735) (lf 6510288921) (lf 8255283293)) (node (lf 120407194837147) (lf 69823216672799) (lf 140202699612319) (lf 3211535)) (node (lf 1324087980348211239) (lf 56630687948871) (lf 132506789404841) (lf 3473749)) (node (lf 15906349229) (lf 6376005711) (lf 9372026984762366017710) (lf 3506559))) (node (node (node (lf 1695919) (lf 131956025983066) (lf 1695919) (lf 1695919)) (lf 3825541145) (lf 104576584825608357357961290) (lf 115457138711704186634747966)) (node (lf 12684861589) (lf 140200551866543) (lf 123710025212065) (lf 3195163)) (node (lf 1035927981531652258) (lf 1035945575865442498) (lf 130307900137643) (lf 3440993)) (node (lf 12819226795) (lf 8781650092566125297862) (lf 141303419347153) (lf 102264782405656))) (node (node (lf 118208171548823) (lf 33539064487963) (lf 123709890977997) (lf 8658083937)) (node (lf 14966579355) (lf 96718788228421268288241712) (lf 195720318353506) (lf 3391797)) (node (lf 128104984289417) (lf 128107132035209) (lf 130307833036972) (lf 3441003)) (node (lf 132504104607917) (lf 712787) (lf 1007667) (lf 123156577386536))) (node (node (lf 10330573028833030774806) (lf 4362575931) (lf 69825364418591) (lf 17248821441)) (node (lf 864779649745649816) (lf 9445602264933595545776) (lf 130857454854310) (lf 3277119)) (node (lf 129204361715875) (lf 981897982156300482) (lf 140203907735787) (lf 3309943)) (node (lf 1499191) (lf 122610110881991) (lf 1908921) (lf 109963645616186)))) (node (node (node (node (lf 110512261243017) (lf 128656283091016) (lf 110512261243017) (lf 110512261243017)) (lf 101167352037526) (lf 15101272279) (lf 8657805373)) (node (lf 120407194820755) (lf 106115691405495) (lf 9371954918371161129118) (lf 3326223)) (node (lf 127004935774371) (lf 127007083520195) (lf 16175145161) (lf 3408215)) (node (lf 3288719399) (lf 7449731143) (lf 9372022478413690945710) (lf 1523770))) (node (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 12953526455) (lf 121510733373595) (lf 115457101795695841518534718)) (node (lf 2080595991) (lf 7084410014100092207262) (lf 141302345474257) (lf 3211559)) (node (lf 10920940896786848227366) (lf 1477237858288402505) (lf 1071986469458493610) (lf 3375461)) (node (lf 16040583343) (lf 132505178595533) (lf 9445818464107210014928) (lf 119856968712216))) (node (node (lf 118209782145171) (lf 94905178124558541550665770) (lf 121510666272924) (lf 70927023611969)) (node (lf 8191210140627843104918) (lf 96718788228420168508112928) (lf 23891640424) (lf 3522869)) (node (lf 8560118005452542083208) (lf 8560262138234951729288) (lf 69826572574827) (lf 3375473)) (node (lf 1080969475564880044) (lf 186923151458386) (lf 13651140118577370775602) (lf 139649252048936))) (node (node (lf 101715631349897) (lf 106115557187741) (lf 123710025195727) (lf 3219847)) (node (lf 11476967587) (lf 9445602263833815416992) (lf 1908841) (lf 3522881)) (node (lf 1053937981860438178) (lf 13758980293) (lf 132507192058063) (lf 3375485)) (node (lf 34638307680279) (lf 122060287959190) (lf 17248755897) (lf 126456320278586)))) (node (node (node (node (lf 1417373) (lf 123159664394326) (lf 1417373) (lf 1417373)) (lf 4362543159) (lf 14564384921) (lf 1711438235333001276)) (node (lf 981871590655615122) (lf 106115691372719) (lf 53332690051153) (lf 3277079)) (node (lf 100617059360931) (lf 118211393151171) (lf 1080992019110232232) (lf 3539287)) (node (lf 4228243495) (lf 14966989007) (lf 62129856716849) (lf 1785946))) (node (node (node (lf 10470228117) (lf 139653412798566) (lf 10470228117) (lf 10470228117)) (lf 106115288604825) (lf 122060556427418) (lf 140203773386943)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 8302034753247350751392) (lf 3408169)) (node (lf 97318121824421) (lf 114912455614601) (lf 7584194667) (lf 3506533)) (node (lf 1369155862660497448) (lf 123709085556937) (lf 9445818464106941382832) (lf 131951596797976))) (node (node (lf 963870386419859607) (lf 105015911211163) (lf 69825498701915) (lf 70926084087873)) (node (lf 1297089473536073758) (lf 141300197744825) (lf 108203214782563847118798886) (lf 3473719)) (node (lf 163831125229611) (lf 58829979639883) (lf 69826572574799) (lf 3482023)) (node (lf 483379) (lf 22817767512) (lf 7986798679) (lf 117659958689846))) (node (node (lf 7969822186296669536392) (lf 105565801250972) (lf 140202833862871) (lf 3350935)) (node (lf 94569275629730) (lf 111063963566275) (lf 62129454243913) (lf 3408201)) (node (lf 11611234469) (lf 14832771277) (lf 140203773485287) (lf 3473789)) (node (lf 65424633159703) (lf 1777753) (lf 1007707) (lf 109964048269376)))) (node (node (node (node (lf 647215) (lf 139652339056726) (lf 647215) (lf 647215)) (lf 35737953558553) (lf 14564270233) (lf 2089087)) (node (lf 14832345243) (lf 140200686117023) (lf 106390194929471084095471648) (lf 3424537)) (node (lf 819750800968704162) (lf 963883583378350274) (lf 109412288176133265261609034) (lf 3318163)) (node (lf 11879702695) (lf 16040714443) (lf 111225898279994892218925104) (lf 1966192))) (node (node (lf 87421443301523) (lf 864792845495894168) (lf 6510321755) (lf 1153061708313116862)) (node (lf 12819112095) (lf 35738356162593) (lf 9445746396616225063072) (lf 3195179)) (node (lf 101716705222821) (lf 128107132035269) (lf 132507057873101) (lf 3457383)) (node (lf 132503030849705) (lf 1008921229322191048) (lf 974931) (lf 105564391079976))) (node (node (lf 48930482233367) (lf 103366643761306) (lf 52232909938767) (lf 141304358904001)) (node (lf 123708011454623) (lf 141300197728433) (lf 131407277777095) (lf 3391803)) (node (lf 102815948431523) (lf 129207314784459) (lf 69826438291535) (lf 3473779)) (node (lf 169328817668146) (lf 103367511432038939215151174) (lf 2105577) (lf 128655075131446))) (node (node (lf 155035032076315) (lf 69823350956087) (lf 122610245099727) (lf 3514795)) (node (lf 1368103) (lf 13691822274) (lf 7584161833) (lf 3178833)) (node (lf 12685025453) (lf 15906611405) (lf 140203773485231) (lf 3383707)) (node (lf 93696104703966975552176150) (lf 53332287348809) (lf 8523833403) (lf 126456722931776))))) (node (node (node (node (node (lf 1597587) (lf 119860189937736) (lf 1597587) (lf 1597587)) (lf 105015642742935) (lf 5973286937) (lf 8255283261)) (node (lf 120407060603027) (lf 96111964126363120197550110) (lf 140202699579599) (lf 3244303)) (node (lf 1324114369164197927) (lf 1468229559387799623) (lf 15638257865) (lf 3490133)) (node (lf 8707709976289488486564) (lf 7449747535) (lf 8855513644349823500462) (lf 1245208))) (node (node (node (lf 13825851550) (lf 139652607492186) (lf 13825851550) (lf 13825851550)) (lf 35737953443865) (lf 104576584825608357357961242) (lf 115457138711704186634616894)) (node (lf 14832345237) (lf 140200551866527) (lf 123710025179345) (lf 3277083)) (node (lf 1384489) (lf 12101532535098593321030) (lf 131407411765419) (lf 3473761)) (node (lf 16040452267) (lf 1712209) (lf 141303419314385) (lf 105563317338136))) (node (node (lf 118209782161559) (lf 33539064422427) (lf 123709890977949) (lf 8658083905)) (node (lf 12819095703) (lf 96718788228421268288241696) (lf 195720318353506) (lf 3424565)) (node (lf 6789194545579406164104) (lf 8560262142083443769540) (lf 131957301805228) (lf 3457387)) (node (lf 132504104607913) (lf 745555) (lf 811091) (lf 126455112319016))) (node (node (lf 1261056277933719577) (lf 499771) (lf 105784551419033653416149022) (lf 141303419248833)) (node (lf 1008894837821505688) (lf 9445602264933595545760) (lf 127558852591782) (lf 3375425)) (node (lf 129205167055019) (lf 1053955576194228418) (lf 132507192090831) (lf 3449251)) (node (lf 34638441930775) (lf 119311441649815) (lf 1777849) (lf 117660227125306)))) (node (node (node (node (lf 11275534473) (lf 131954818023496) (lf 11275534473) (lf 11275534473)) (lf 855785096552431766) (lf 123709622509721) (lf 7315628093)) (node (lf 120409073901723) (lf 106115691405487) (lf 9371954918370892693662) (lf 3162391)) (node (lf 100617059377319) (lf 118211393167559) (lf 16175145129) (lf 3424599)) (node (lf 4228259887) (lf 7449862223) (lf 1974385) (lf 1572928))) (node (node (node (lf 84672462880915) (lf 139653010145376) (lf 84672462880915) (lf 84672462880915)) (lf 101717107875993) (lf 122610245001371) (lf 141304358887647)) (node (lf 4228112411) (lf 9371810785588751548590) (lf 141302345474209) (lf 3227943)) (node (lf 1333122668064743462) (lf 128106595147973) (lf 129758144315562) (lf 3391845)) (node (lf 8781505959783715651750) (lf 123709085573321) (lf 9445818464107210014896) (lf 123155503644696))) (node (node (lf 118209782210711) (lf 94905178124558541550665754) (lf 123160135041180) (lf 8657969249)) (node (lf 1318945) (lf 106115691421873) (lf 1892455) (lf 3359031)) (node (lf 8560118009301034123400) (lf 8560262142083443769480) (lf 69826572574823) (lf 3408241)) (node (lf 1080969475564880040) (lf 186923151458386) (lf 8523800679) (lf 102266795671606))) (node (node (lf 6789122479188201341064) (lf 105565801365676) (lf 140202833862875) (lf 3252619)) (node (lf 11476983971) (lf 13356277955) (lf 7584161895) (lf 3547567)) (node (lf 1053944579064430763) (lf 14832738507) (lf 132507192058031) (lf 3391869)) (node (lf 30239992635415) (lf 118761685827734) (lf 140753059381432) (lf 128655343566906)))) (node (node (node (node (lf 1679517) (lf 126458199326806) (lf 1679517) (lf 1679517)) (lf 3825655849) (lf 15101272265) (lf 14020102023849020457020)) (node (lf 10805813403) (lf 106115691372703) (lf 53332555735073) (lf 3293463)) (node (lf 127005338427555) (lf 127007486173379) (lf 1925227) (lf 3359067)) (node (lf 7449468967) (lf 16040730831) (lf 70926084186161) (lf 1835104))) (node (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 12953526441) (lf 120960977551514) (lf 140754603065566)) (node (lf 6375858207) (lf 1581121) (lf 9445746397716005191840) (lf 3424553)) (node (lf 101716168335525) (lf 128107668906183) (lf 7584194667) (lf 3359079)) (node (lf 1369155863667154990) (lf 132505178579145) (lf 9445818463007429755056) (lf 139648178307096))) (node (node (lf 963870386419851410) (lf 104466222637226) (lf 69825498701911) (lf 17249067249)) (node (lf 88521357631641) (lf 106115691323553) (lf 108203214755541699262988326) (lf 3506487)) (node (lf 163834346455083) (lf 113813212455107) (lf 69826438324327) (lf 3359091)) (node (lf 3959873587) (lf 1761367) (lf 7986798647) (lf 119858981978166))) (node (node (lf 7969822190145161576584) (lf 1564735) (lf 123710025162911) (lf 3416479)) (node (lf 11275640994) (lf 112713432342723) (lf 62129454243881) (lf 3424585)) (node (lf 12684992683) (lf 15906513101) (lf 131407411994831) (lf 3506557)) (node (lf 93694038668630720082395158) (lf 6510288983) (lf 1007675) (lf 117660629778496)))) (node (node (node (node (lf 148439304618014) (lf 123159932829786) (lf 148439304618014) (lf 148439304618014)) (lf 31339772715033) (lf 1008925627905540248) (lf 70927023726687)) (node (lf 10805813397) (lf 105015911309487) (lf 106390194929471083827036192) (lf 3490073)) (node (lf 1035923583082487970) (lf 1035941177416278210) (lf 109412288176133265261609002) (lf 3342687)) (node (lf 12819243183) (lf 14966972615) (lf 141303419363561) (lf 2080894))) (node (node (lf 100615582834835) (lf 1531963) (lf 6510321755) (lf 140203706269886)) (node (lf 14966595743) (lf 35738221944865) (lf 843875) (lf 3260715)) (node (lf 101716168319113) (lf 128107668906181) (lf 132507057873069) (lf 3506535)) (node (lf 132504104607919) (lf 1080978823360118984) (lf 974899) (lf 109962437656616))) (node (node (lf 48932092846103) (lf 104466155389082) (lf 69825364451415) (lf 141304358772929)) (node (lf 123705863938201) (lf 141300197728417) (lf 128108608413863) (lf 3440955)) (node (lf 129204227498147) (lf 120410416439491) (lf 69826438291503) (lf 3506547)) (node (lf 20669988914) (lf 103367511432038939215151126) (lf 2105561) (lf 131953610063926))) (node (node (lf 155037179559963) (lf 69823350956079) (lf 140202699612375) (lf 3547567)) (node (lf 30239724216359) (lf 13691846853) (lf 7047028777) (lf 3375445)) (node (lf 15906250925) (lf 8707854109071898132676) (lf 140203773452495) (lf 3408255)) (node (lf 93696104730989123407757334) (lf 53332287348761) (lf 8255266907) (lf 128655746220096))))) (node (node (node (node (node (lf 1597603) (lf 123158724870216) (lf 1597603) (lf 1597603)) (lf 104465954168998) (lf 53332287234073) (lf 8255152189)) (node (lf 120409073885339) (lf 96114251527134608856825886) (lf 140202699579551) (lf 3260687)) (node (lf 96218610196643) (lf 113812943986883) (lf 15638257833) (lf 3539285)) (node (lf 1433647) (lf 7449731147) (lf 9372026984762365821102) (lf 1376296))) (node (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 106115288719529) (lf 122610379350219) (lf 115457138711704186097745982)) (node (lf 14832607389) (lf 140200551833775) (lf 123710025113761) (lf 3178785)) (node (lf 57727649128487) (lf 1477237858288345158) (lf 130857723322570) (lf 3490145)) (node (lf 12819226791) (lf 62128917192777) (lf 132506789224625) (lf 109961363914776))) (node (node (lf 100615985488019) (lf 32439015923739) (lf 123160135155916) (lf 70927023743073)) (node (lf 14966579351) (lf 96718788228421268288176160) (lf 23891607650) (lf 3473717)) (node (lf 8560118009301034123428) (lf 7969930299079227113608) (lf 1957999) (lf 3285391)) (node (lf 864788446912544936) (lf 6107619411) (lf 811059) (lf 128654135607336))) (node (node (lf 101715094462601) (lf 532541) (lf 105785658228184424664121374) (lf 1157564758318907584)) (node (lf 1008911880453079196) (lf 9445602264933595480224) (lf 1071984270166769830) (lf 3408193)) (node (lf 129205167022243) (lf 1053962173398212802) (lf 132507192090799) (lf 3187075)) (node (lf 31339772698647) (lf 122609976533143) (lf 17248887001) (lf 119859250413626)))) (node (node (node (node (lf 13423018121) (lf 139651399532616) (lf 13423018121) (lf 13423018121)) (lf 104465886920854) (lf 14564384969) (lf 1711438235333132380)) (node (lf 120409073868947) (lf 106115691405471) (lf 9371950412022486253726) (lf 3211543)) (node (lf 127005338443943) (lf 127007486189767) (lf 132506789159081) (lf 3473751)) (node (lf 7449485359) (lf 14027448523) (lf 62129856946257) (lf 1638472))) (node (node (node (lf 86321931657363) (lf 128658296356966) (lf 86321931657363) (lf 86321931657363)) (lf 12416639145) (lf 122060556427466) (lf 141304358887615)) (node (lf 6375596059) (lf 9371810785588751548574) (lf 123709622460577) (lf 3260711)) (node (lf 10920940896786848227366) (lf 110514274869385) (lf 130857655943338) (lf 3424613)) (node (lf 1450033) (lf 132505178595529) (lf 8892402629997261095088) (lf 126454038577176))) (node (node (lf 819742003801809042) (lf 105016045559963) (lf 1826911) (lf 8657969217)) (node (lf 53330676293657) (lf 106115691389105) (lf 61029942616103) (lf 3408183)) (node (lf 8560118009301034107016) (lf 8560262142083443753096) (lf 62129856897103) (lf 3441009)) (node (lf 1080969475564863656) (lf 22817734738) (lf 8523800663) (lf 105565330604086))) (node (node (lf 7969714099905612644488) (lf 105565801365660) (lf 123710025195679) (lf 3285391)) (node (lf 93469629776035) (lf 13624713411) (lf 7047274569) (lf 3227975)) (node (lf 1053944579064422562) (lf 15906480331) (lf 140203907735759) (lf 3416479)) (node (lf 34638307581975) (lf 999917878962077846) (lf 1040507) (lf 131953878499386)))) (node (node (node (node (lf 1679533) (lf 128657222615126) (lf 1679533) (lf 1679533)) (lf 3825655833) (lf 123709622395033) (lf 1711434935858593852)) (node (lf 10537361557) (lf 140200686117047) (lf 106390194929471084095537232) (lf 3375385)) (node (lf 127005875298467) (lf 127008023044291) (lf 61030211084331) (lf 3391835)) (node (lf 7449600047) (lf 13893198023) (lf 111225898279995991999184976) (lf 1884262))) (node (node (node (lf 47832447000599) (lf 139653681234026) (lf 47832447000599) (lf 47832447000599)) (lf 12953526425) (lf 122060489179290) (lf 140754603065534)) (node (lf 10805829787) (lf 35738356260913) (lf 9445746397716005126304) (lf 3457321)) (node (lf 101716705222823) (lf 119310502125705) (lf 893035) (lf 3408231)) (node (lf 106114751783085) (lf 132506252353741) (lf 1007735) (lf 100066832859176))) (node (node (lf 1253401) (lf 104466222637210) (lf 69825498701903) (lf 17249067233)) (node (lf 106113677910169) (lf 141300197728441) (lf 108203214782563847118569510) (lf 3522871)) (node (lf 102816082665643) (lf 120410416455883) (lf 61030076833871) (lf 3391859)) (node (lf 169328817668146) (lf 48934106488855) (lf 7986667575) (lf 123157516910646))) (node (node (lf 7969822190145161560200) (lf 35738356244535) (lf 140202833862863) (lf 3449251)) (node (lf 11544076450) (lf 112163609419970) (lf 57731273269289) (lf 3457353)) (node (lf 15906218155) (lf 14832738501) (lf 131407411994799) (lf 3539325)) (node (lf 93696104730989123407855654) (lf 5973401673) (lf 8523833451) (lf 119859653066816)))) (node (node (node (node (lf 1433759) (lf 126458467762266) (lf 1433759) (lf 1433759)) (lf 4362543145) (lf 1794139) (lf 69826438225983)) (node (lf 12684894365) (lf 105015911309471) (lf 106390194929469984315408416) (lf 3522841)) (node (lf 1035927981128999074) (lf 1035945575462789314) (lf 131407546245323) (lf 3375457)) (node (lf 16040468655) (lf 16040714439) (lf 132507192074449) (lf 92369177608216))) (node (node (lf 118207768879251) (lf 34638710399003) (lf 761947) (lf 2105473)) (node (lf 10671579287) (lf 70922862567457) (lf 876643) (lf 3178801)) (node (lf 128105521160357) (lf 128106595131529) (lf 131957302051020) (lf 3359083)) (node (lf 106114751766697) (lf 1080987069898670284) (lf 1007715) (lf 117659019165736))) (node (node (lf 10330573028833030774806) (lf 1548349) (lf 69825364451407) (lf 17248952545)) (node (lf 123708011454621) (lf 106115288670369) (lf 131407143297191) (lf 3522875)) (node (lf 129205167038635) (lf 129207314800843) (lf 110620845065368920025317422) (lf 3539315)) (node (lf 20670021682) (lf 103367511405016791359471638) (lf 2105529) (lf 139650191573046))) (node (node (lf 87421711769747) (lf 69823216705591) (lf 122610245099679) (lf 3383707)) (node (lf 56628003282983) (lf 1630279) (lf 62129453998121) (lf 3391829)) (node (lf 12684992677) (lf 1695823) (lf 140203773452463) (lf 3441023)) (node (lf 93696104730988573316399126) (lf 48934106505241) (lf 8255266875) (lf 131954281152576))))) (node (node (node (node (node (lf 13020446866) (lf 126457259802696) (lf 13020446866) (lf 13020446866)) (lf 104465954168982) (lf 123709622509769) (lf 8657936477)) (node (lf 102815008776339) (lf 96114251527134608588390430) (lf 8265145767599913156766) (lf 3293455)) (node (lf 100616656707747) (lf 118210990497987) (lf 128108608430249) (lf 3359063)) (node (lf 3288719403) (lf 6375989319) (lf 9372026984762097385646) (lf 1490998))) (node (node (node (lf 10403094675) (lf 128657893703776) (lf 10403094675) (lf 10403094675)) (lf 106115288719513) (lf 122610379350171) (lf 115457138711701987074490430)) (node (lf 2214846487) (lf 140200551833759) (lf 123709890961617) (lf 3277089)) (node (lf 1333096279248805926) (lf 12101532535098593321030) (lf 130857723322538) (lf 3514795)) (node (lf 16040452263) (lf 1513262256791076936) (lf 141303419117745) (lf 117657945423896))) (node (node (lf 118208171532435) (lf 67623924883483) (lf 123160135155868) (lf 70927023743041)) (node (lf 14966841503) (lf 96718788228421268019740704) (lf 23891640418) (lf 3506485)) (node (lf 8560081976655523119240) (lf 8560226109437932765320) (lf 62129856929895) (lf 3309935)) (node (lf 1080961229026328744) (lf 6241853523) (lf 679987) (lf 131952670539816))) (node (node (lf 101715094446217) (lf 106115557187757) (lf 123710025195735) (lf 3187075)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 130857387475110) (lf 3440961)) (node (lf 837765199746654370) (lf 14027432139) (lf 140203907735783) (lf 3219847)) (node (lf 65424767508503) (lf 122060287959238) (lf 17248886969) (lf 123157785346106)))) (node (node (node (node (lf 13423149193) (lf 119861129461846) (lf 13423149193) (lf 13423149193)) (lf 1515577) (lf 119311441666201) (lf 1711438235333132348)) (node (lf 837756402579759250) (lf 140200686117051) (lf 1843297) (lf 3227927)) (node (lf 127005875314855) (lf 127008023060679) (lf 15638012073) (lf 3490135)) (node (lf 3154468903) (lf 14027448519) (lf 62129856946225) (lf 1753174))) (node (node (node (lf 10470203538) (lf 131956831289446) (lf 10470203538) (lf 10470203538)) (lf 12416639129) (lf 999920078253801626) (lf 141304358756543)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 9445746397716005191888) (lf 3375401)) (node (lf 1333122668064800809) (lf 119311039013063) (lf 1941613) (lf 3457381)) (node (lf 62126769446953) (lf 132506252353743) (lf 9445818464107209818288) (lf 128653061865496))) (node (node (lf 963857191877664914) (lf 103916399583387) (lf 53332690034775) (lf 8657838145)) (node (lf 1297071879269629976) (lf 106115691389089) (lf 108203214782563847118798918) (lf 3424567)) (node (lf 1400875) (lf 1663051) (lf 62129856897071) (lf 3457393)) (node (lf 450611) (lf 22817767506) (lf 8523800631) (lf 109963377180726))) (node (node (lf 7969822190145161576596) (lf 103916332482716) (lf 123710025162959) (lf 3318163)) (node (lf 95119098552483) (lf 13624729795) (lf 7047274537) (lf 3375433)) (node (lf 11879686315) (lf 14027432133) (lf 140203907735727) (lf 3441021)) (node (lf 65425170161687) (lf 122060220711062) (lf 1007723) (lf 139650460008506)))) (node (node (node (node (lf 13691617436) (lf 131955757547606) (lf 13691617436) (lf 13691617436)) (lf 35737953558569) (lf 15101272217) (lf 1711438234393477180)) (node (lf 12684861595) (lf 140200686117039) (lf 106390194929471084095537184) (lf 3408153)) (node (lf 127005875364007) (lf 127008023109831) (lf 61030076801099) (lf 3440987)) (node (lf 11879702699) (lf 14966972619) (lf 111225898279995991999184944) (lf 1917034))) (node (node (node (lf 1252047979033116695) (lf 139654083887216) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 12416524441) (lf 1810525) (lf 140754602934462)) (node (lf 10805829783) (lf 35738356260897) (lf 9445746397715736690848) (lf 3506473)) (node (lf 97318121824393) (lf 128106595147913) (lf 925805) (lf 3424615)) (node (lf 106114751783081) (lf 132506252353737) (lf 974947) (lf 102265856147496))) (node (node (lf 31338296188951) (lf 855787295844155546) (lf 69825498701855) (lf 17249067201)) (node (lf 123705863954585) (lf 106115557105825) (lf 108203214782563297027211302) (lf 3359035)) (node (lf 129204361732267) (lf 120410282221763) (lf 69826438324303) (lf 3424627)) (node (lf 169328817668146) (lf 65426915254295) (lf 13798732086115580952630) (lf 126456051843126))) (node (node (lf 1269787) (lf 69823350956091) (lf 140202833862815) (lf 3482023)) (node (lf 11544101029) (lf 13423386818) (lf 7584161865) (lf 3490121)) (node (lf 11879686309) (lf 15906480325) (lf 140203773485263) (lf 3359103)) (node (lf 93696104730989123407855638) (lf 5973401625) (lf 8523833435) (lf 123158187999296)))) (node (node (node (node (lf 1695903) (lf 128657491050586) (lf 1695903) (lf 1695903)) (lf 4362543129) (lf 52232909905995) (lf 115457138711704186634747998)) (node (lf 14832378013) (lf 140200551866551) (lf 141302345490653) (lf 3162395)) (node (lf 1035927981531660455) (lf 1035945575865450695) (lf 131407546245291) (lf 3408225)) (node (lf 11745452199) (lf 16040845519) (lf 141303419363505) (lf 100065759117336))) (node (node (lf 100615985504407) (lf 33539064487979) (lf 794717) (lf 8658083953)) (node (lf 12819095707) (lf 96716463925156082222497824) (lf 7181492323) (lf 3375413)) (node (lf 101716705222793) (lf 128107668971721) (lf 131957302050988) (lf 3391851)) (node (lf 132503030833321) (lf 1080987069898670280) (lf 1007699) (lf 119858042454056))) (node (node (lf 1261056277933662230) (lf 4362575931) (lf 69825364418639) (lf 17248952513)) (node (lf 123708011454617) (lf 7121298999747529801888) (lf 130857454854342) (lf 3244351)) (node (lf 102816082649251) (lf 129207314768067) (lf 132507192090855) (lf 3252619)) (node (lf 20670021688) (lf 103367511432038939215052822) (lf 1908953) (lf 105565599039546))) (node (node (lf 102815008792731) (lf 69823216672815) (lf 140202699612367) (lf 3162383)) (node (lf 56628540153895) (lf 56630687899719) (lf 16175145191) (lf 3424597)) (node (lf 15906218149) (lf 5436465223) (lf 9372026984762366017742) (lf 3473791)) (node (lf 105015777091751) (lf 6510288969) (lf 8255135803) (lf 139650862661696))))))
set_option maxRecDepth 524288 in
private def p1650183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x643c2805900ae00cc0f581f103da230427480f900aa13343ca88b3001a1e3427b87990cda1e4c066878b0d2308cc0e1814a8cdb102427184e107d20c5c2b584730045133626684ed03b61e3435f86c7081a19f433c83e90eee1c0c22683d10c5210fc3cd84710f25063e2b780228313006407c8057015200cc35581018f0e00dc34686910cd219b435086ad00f201ec08085ff0322063c0e888af0d7e19f436b824904be06243c546ab8f1e00643c280f900b2015c01981eb0d56143c28585050f1a1e643ca84bb119e23343c948d18cf21c0a467c3a506521bc4339872b0989233620484c50e5619cc378832505fa0faa465c4c511930f34463c72f0ea21c02461c657048d23062df82bc917b076c38188b78e4e1b1a45ac6f10def1db437e46ef8d461bba355c6ab0f2a22cc3c681db0d8219cc37888c306491aae25d88bd03b51aa643986c48d471de43bb412588f60fba081c43b0c2103ee25d84c4803303e402c8057015200cc0928019006a1e1c08180fb08b316fc2e082bd8ebe076a123c5ed0f35090e2f9878881f70df407c80fb0f1201e43508209041a19a41148273053e1a043c5879b0036064c12187770cfa1afc122c26503bd090e2e686430c4103ee45781d10d7e19f436b81890f16097c07d8248831308a410441038dee1aac3c5878904be22bc0e886bf0cfa1b5c07d85f3049103ee139820c803303ec092805701521e3c0c480370d1a1a3c34886690cd619b435086830d5a01e403d81d1115e17fc35f867d0dae006400d81910d45006600c84ef0205062607c80ff08b21e5207dc12501f2016402b80a9006603ec01a8787031204bc35786b10cfa19cc3bb86c1115e1e2403c86ab0d420824106837d0cd208a4139829f0d021e2c3cd801b0326077c2e682bd0c4217040ed41898f0e03e40c482450b6a091c081824300361a0433486a1071701e42ff807a848b03e43c3824503120e2c2dd85d103b6040c35f86a90cfa19a436b86a10d4601e21c5c0f90f0e09140c482470206090c00d86810cd21a8403c81d104c6219412482bb8cfa1b5a121c37d0dee1e2c15d86ab0f12074412188650b7a16fc33e87070e660e2a355c2870419090e1be86f70f160aec15c81d110ca1de412142478d521aac334866b0d421a0c03c807b0bfe091a37bc22904161b7e149829100450a1e14e829b004503ee0928057015200cc07d8787006e1a3434786910cd219ac33686a10d061b7c356807900f617fc0e888af0d7e1b0433e86730dae1ac4097818904c6091c08182490b960ae4143424781f207440c4801b04c6219433e8243048b09cc15c820b04521e2a121c1ad01961b5c3bb824904ba0aec3c5822904860ba207dc78f01f2016402b80a903d603fc07d879511661e3412286730de2091a351c26304910c0e33982458d82076a121c63d0cae197c3cd87990aa218820a8c6790ded04960c78125060613bc05481510486091402b86a287170c041ec838b099d0c0e09280a9031e0544121824500b2015c18181030d521ab4334866d0d421a4403d8037078a07560ea875f8d8e1bb633c870307991ade38587630ef91a8e09788b10d610c0e3ca80f900b2015c01a878f0606116645984fb0f190dfe18784e286071e3c3ca812f0d6e19e437b88b30f1a091e1bf832500360c0c341875f0dd90496054818f02a2091c121824500b2015c09286a300f622dc460878f078a22d42e888650cfa1c1c3a9845900361a0433486b902a612fc2e448c585fe0c9222cc5d1078a116418083d8916b0f140c780f90f2a040c355866b0d06006c22c81d50d7e1b04362867d0ce619dc38386f10e5e22d428188c50b6e1312462c3d911870bf427148c1831e0f4c01b868d0d2219a433686b90d5a054c08184bf117f075445ec6c50cee1cbc26248bb854e0a9401148b78152063c09280f900b2015c01a80ff116d22e61e183cc916f1e3c3ca815104860914459878d1172006c341866b0dda0c0c45b832491730dfc45bc6f1116319cc36081d48d770a6414b80228d4704940c786a10d4619a433686810d1a1aa435d801b02a603e402c805703aa1afc360867d0ce61ccc37888b1006a03fc3c78795116622d63c6837f864a0dfc19448b3861e140c27148b1806e040c2e88301097e1554267415180f2054435187450d7522be0e8826303ad22b60e7821301fe076c26988ab8d7e22a63bc8732914f12ec26148a58bf60f0c2e448a3839e22863bb867d10c9227e1ce888a913b15f444dc39d004522660b2852c912f042428284e2912b15a401148938abe14b2448c4bd0a6a1462447c4bd0a6a221c28c8769111b1de439e488b8352008a444c6530c65221e13286430c1d22161af8165000d220e2a3882491030db4219487f845e013a43ec08b004521ee15182a1004521e636887398ea21ce243bc2a3090a18ea43ac08d086121ce33b872e90e300d40fb486f90ce1c1a436c2ff100921ae240886988fe008a433c67d0df5219635f81d890c7149c296818106da005a430c1a501d9217e1ac801690bb15e442dc577004521662a384d090af0d7c29548558ef21b2a429c5cf04fa1882428c537109f0994307484d861e0f9a425c5d1099d2126182884786b60bc2422c6810035210e33a876e90830bb4292483f86960d241b783bc907b0bf4269483b80860faa41cc10f09c5) (ReplayFast.packedGroup 6 0x1ae603d80330f1e091648f8246831b100c3c683f1061e0faa03dc01900f60fdc01a878700660634139824511d61e2a337c8430d85091610f8244831b01ec01a878700320fdc0548033031a083c337879b043e235a349c43f03e223da345c8430dfd19be01980a9003201ec01a878707ee063410785cd043e1e2c2c98789048219f43a9822103a21e14104810f07821e5425d85c88ccf152c25d84ce8baf12ec26942418df623da0d8c6ef0c41063603b80630d2e19cc36081b104ba06343cd82c70481063603181b10d2e19cc360818d0f1608a42c982418f1209040ed45938512081a2abc10f09c10b1e14f8254831b018c34a867d0eee1a6433a86e70c86063416343ed88a61734311418d8b9a188c310845f08b606343b3423d890607962bd863282a70c3c26f407b815207940f080370d1a19a43508079003200cc03d8273047a054c0d8820f040d06c603181df04fe1a5a0a9c03303ca01ec13980a903c200dc34686690d4201e411e878f07e2016c0ef86c10ce61ac42aa822d04521e143c588e50f360fb43ca84ef025603e4106407b815207940f080370d1a19a4350807b00f21e3c00c803302a606c4107821f0f161554204879308720f4437e86730e3e155c46a879a8aaf114432084968aab0fa41f58209040e031c22ec39b06a3069401142bf8dfe127433a872083e31c0c30886790ee507ae43387768363018c34b86730d8222ba0a9c0a903ca078401b868d0cd21a8403d80790d2619bc3b0868f0cd61a0c35c868b0cce1af43c7801900660fc402d8153030f08a41f483eb0412081c1cd81a50526008a0a9c78f03c21e2c45781d104be1afc36086c50cfa19cc33b86d70e7a1d4c3bb86e50e5e092416182bf030e006c0a9835103d616dc32185d70aaa14642c981b103df13bc26241eb83d61e6c1f68795097e22920f5c45d0aae18a20f2c78f003202a4019878703e21e2c0f281e303da07bc0f481eb0d950e0e1c1861e8d97244c3c586818d020c0c358468187e2247434085eb04660fac3c2830f025613bc3ca468189d2143c47c427f8eda1b020f5c6610cae1e4c3cd827f04fa01e435086690d02006c22a88e70eee19f434a890d00c5079600c890f124e1b2c0f281eb1166244a499c3a50f3124c645c8791125f119c1f4491b923e1e6a48cc6a30c4122ce1f880f908061e3448d88b30bd61e541198918924f00cc2dd85d303ce173c3ca879b07da244e03183030d2d0fb61f883ec8d97006448986ca92431bc4395c76d0e55244e02d88d2921f0064054863d1242243c0f2890d00c61a5433e87770cc21e4c48986230c42115422881930ecd24862e78912921f006448686ca8d371c9c34d46cb842a018c34a86970cfa19cc36586fd121d244e32b879a921b1004330879283e31e3c019891303e2249c13988e50f362484486492787e21e1c3c789270ba6173c3ca879b07db100420187930f1a11c41f6492d913e18ca495c79b121b1004486492992421e6a493c21911a5249631e88db0c461e5422683ed861e0fb2491c55309ad248632a84010f251b8e36587790dc507c63c7891307e21e1c10c803303e207b448f879b1147190c1f4844d04ca228c311491f87e210043648792923703e4459891a923b100c3c6491b8f2a143c48cc0ff0f09245e33e87770d5a188a48ac26505861b9433986c103bd244e3c38219003209161228062922310241f442458d2e19cc3608244921f07d42e383cc921b1e4c485c4710c6d242634c86750dce23fe13282c28ecf006c03d868101a31d9c350405789d203fc0978795035e13fc3cc4019815201dc019805700b2006401a878711fe1e2c06882d585aa0a5414489078f3623b62fc878885ab17c42f985ed0f221e243cd825b05aa18dc106819f10d503463c5878701a21e4c4768273052a1e6c2e684530c82188c3bb867d0df623a2482c8af0f111a9627588a68d3f142c3cc42d5840e0b5412a40d1891e034435286670d3e01e447dc8fb115d23b6476878a87130f641c4861e9207070c17349018be617b43c4829f0f3523fe00c805900ae23f612288fb8d8e19e438188f691f304ac3c2458f84ca077c35f86c10d8619f433986750eee1b943b786210582163c30748f787820f3247ac2610c2123ce362812b0d6b19dc35a48f18046069c10648ef8b921afc3bc875291830a3414580230ed711e41ae843480330064139878f006623043c5876b11db1e1c475c229040d1dae139805900ae02a403b803303d21dac3cd827d00f21a7c33381db0d4a1b1c06886790e0623a621f83d091cf18f432f861f0aa21e6246fc7770cfa1afc0ed476b81961dac46f879091831e3c01980cd0f262394460879a91cb02a413b827900f200dc35087670d1921762b386348ed711ec218843507de032431d82ef06d60e5442e8362857b1db43b540198032016402b80a9057a00dc34686690d4201e4470807a91c708b446e48e183a2237e0ed86c70cf21c0c45c48dd821e082246dc63d0cba18842a5879891b311cc1f448d78f16235614a8206857b234c2dc85bb0579234e0e781db03ea233e42a86be919b19cc39a48c188121b2623883e88d5b11341f446ab88fa0fba336c48300ab121401140198066006402a80350f0e1e1407c84cd845a08220c4c35f0869040633d86c880ab006407c8057015200cc08081890f1e)) (q (ReplayFast.packedGroup 6 0x23a438186790d8e083c019812b0c821e6c1c188d50f0d0e0e10781cf042607743c2825d04c6070c3498788825700643c184110f1e0fc420b87930d021e2c10780330706097413187890b261e1c0f1821302561e143cd81c30d270a3c17046818c9e1a4a122c0570c7a1b043c586610cae197c3c9879b0f320914340878e848b083c00c878300661044122878703ce078c1f4844d0a6e10fc31186d78b1e1832360c20f0066084410e87870f0a0914360878e8d27099434946c18c7a081c1048273021e09943ca85d107061e4c32e86550f321e6c42888db0b1f1a8c3b4438387e61a4a122c0190f0600cc2088554815313a4281838280af02a400c87830b1e1e3c02b8033048a1e2c36b84590e5e19dc36286c088b313a422c46d7806617ac3b087030cf21b1c360c1db115e073c3c485930f0d091602b86c1048919ce37e87010ce619dc378872f0dae0ca2360c4e904ca1bbc0ef42458bd6091420b879280af08bc11a82370f0e1e2c3c281cf0baa076c36086730d62015c385476187e223da385c1db0d8e19e438186c30cea1dbc35f867d0ea609143c983c111ee17241e783f5097a12ec21e878d0f2e1e543c8870b0c8619343cd879908d61cf62b088888e170994428860f0f3214bc1db855f0b51163e00c8783006610442c785550bd61e1c27481cf03b61bbe36286770e5e116622c84c90d9714dc3cc458f80321e0c2088033045e08d43c3878b039e076c35f867d0eee0fa4122844d0f261b243cd86430d65091632786ee80af13a402b41ed80e601c404d812781760392054c63d006602a409381ed0f26198432e86550f161e643cd85cd0b1e09cc12241ed8c7a07b43c5865f0f321a061f9827a83db18f437741278c7a00643c1822f046a08dc2f387870f161e140e785d503b61afc360867d0ce61ddc35886e5024e1e6c13c88d30c4203e407f854509c21e52093c63d0ca61e640d7812703da0994160466988a61aca054c0190f0600cc3c784110d9619a405487930cc224c4340878a815318f4474843f0dde1c0c054878b0cf2098c363878903b6164c37046ef84ca10fc05446e1839e1e1a334c78f0d9600643c18411006619a236bc459126519a631e83e907d6113433487930cc2119c3c5879104ca10f405446698c7a0ffc21f878d061e1e5425d80a904ca098c3c587890cae197c2c9879b0f321e1c2e7854b0a6e187c33484c68d9700643c184110c7a00cc1178235046e1e1c3c58785039e076c35f86c10d8619f433986750eee1b943b786cb0f26197432a87990f3609940d7827905811b2e1f4863d089a1acc3cd847b0f22099408146b38b9e09e4311468f8ec61c2a344c86f07b107ae3bc87068257105c3c988f703d60fb202bc057025519c6454872888b313a427f838381f61e52141c01b05060e0634287450dc1090e17f84ce84830e041c1407b8e3600de00d86710d11006601b803300f600d43c3801908b2083c121401980f600d43c38037003200cc347820f043e1e2c2c982410f1219f436b81d10d651ae631f87988d67081c13986af84c6092a34ac6690c3d1a3e03d8035006e00cc22cc78711fa1e2c114859311f61e2215fc273040d01ee01b803300f6116410782150f0e090e10f878b0b26090a03dc78f006e00cc03d82bf081210343c9878d11d21c0410a82210cee1e1c3c2872f11c61e5427680fa8d1b248419442bf841e155410a878683630afc1e8418d8dfa1db438f41878b960e94278854b03620ca203dc78f006e01ec0c681868d0719dc39784c6831b10243c9818d0f16178c47486fd0e0619cc33c86970d8e018c0ed81df115e032c12e81cf0f120b8c1448786830f1e3c01b80330d061e2c0c38787039e076c36386790e0624c447487928d0700cc01b878f031a1e4c49886818e06099433c86c703bd0b56175831a848b09e4103878680f718f401b82d5006e01ec3cd8655048901ee03d8273006609e43c3866b8bba081a1c5c5cb0ab2187a03dc63d006e01ec16ac78b0cc2197c3c9879904f710fc1e886ff0cea1dbc29b860c80f71e3c01b807b081209160c6879280f718f401b807b0f3619543c980cd1212018a03dc63d0f1e00dc019807b0f1a06343c9865d0f3224c437e86730d6209142e785cb0f0e1e544718785035e13f40974245922e1bea0c6c0cd00c61a5c33986fd11d101ee31e807b0f2624c437d87030cfa19e43bb86c7124a16ec0ed407b819a018c34a867d0eee0fac1f4830f089a1e542e5862280b712ec29b84c6806f0fdc019878f048a00da02cc08d04b500de3c7805b07e200cc01b878b121a061c3c381cf00b207b4340405980b6243402c89271166234a01bc78f00b60fc4019807b0f0e1554116878508021e4c48f879b031a09cc057827b006e1a3c335820d0d0603e400d82d506fa1ab433e877707161e542e585590c86187a1c5c11707150636321818d0f2a172c34646a18ec61aca346c3f10aaa08b43c283e9089a13bc07d86230cd31a8c394438b91b2008a16ac6af0d7e049c15a81de80f71e3c03d82d504e609e449542d58066246c02d83f10066173c451407b80b6016403d8279125102a60ef866f0c2101ee31e8914803300cc00c807b015200d43c3838b00ee0b543c5821f0d950e2e1fb80a98d7202a403d838b0d4219a4346803700320854365c5bf00c61a5c33986fd0799) (ReplayFast.packedGroup 6 0x16ac1b985b08e9f18fc1d2895913451c8e3a787510e45283e05d82e687bf073c2ea8035042a07e449e83de8de70af438443278ec61bcc1934a0d813e005a505c5950e5a1d3249dc269127528263b787630d860772503c5ed0c1d28160b182529407143c20c85ea9403009c04a802e93ff03a407a49fd81d6094a3bbc7770b2d27ee004841900e527e62f8843b0c19153e4ad860e8a9b052c07380f502fa05c4129438189c603e40fc42858a9a153c00d8381050927de287840d0bd527d62a9861e93e7059412949f1873e008a4f7c30707d527b605a809301c527ae06c808b01911d261ba82fa8e671d2439949e985ce0b8404e80e293cf031401149e58b2e183c4f1c2bd0e9514fe12d8253012e218a29ec53d002a14fa4f0c4bb0b96152c26849df821e08124eec4f91269276e429862113b309dc3e649d793ae173c2ea881893af1f442e687dc93ab1f2c2ea87e293a720c42e68812855b045410642ab855a007415544618502118431149d1806a0ff41ee413d86320e3c1ce85ac827704f409d834c939f0e942a384f10a6616524e6c3f311b10a4e149803f040d272e3f582610ff527261b983b8938f193c4be468789761a1a4e2c21703a609d40fa47558eaa17224e1c56f054218d24e0c1b90ade16c24dfc3ff07860f224dec299004526ee0e881cf0f95229645284c110e61d624dbc02310f626da4dcc023054e26de2428636936726cc45349b581860fba3b2c4bb097a20b233fc7650cfd26ce35481d693630bb41b149af899e19c426049398b9224e41ec49ad8792231c26249858ba226124d5c26313531dbc30a49a7839e21c24d2c5ef0a6a18324d1c5ed122d26862f6860c8b3306bc2cc499f89d613024cec77311a22362396c7630e5a13024cdc53713331d1c30646ff8ec61bfa4cbc5710c65265632584f7132718344c8c8430985263e3b1872c8d331d8c34c498b839e25f4108898a83df12ec0f7498d8ec61bca4c5c76f0d9e07da36ac6eb0da9247e0018029123d26262fa8620930f000c18a804d07dd259e25d8966930b0f6426789838e721c324a0c3f91281260649f861e92ff1514292497d84ca18424bdc7510e9d22de1d283228e071c0c45b81d892f309dc31049778a6225ba4bac03504321c1c13c893d03ed25ce42a86fa92e307440ec496f897a130a4b6c5450b5d1c96393872492d717bc299860c92d3000c046891e8ceb19d436181d892cf14dc260471d819a1c1c38e849692cb097430849638be6098c30848f58be623d238ec1eb0e392586075816892bf22a43b4495d8c22256e3ba810103ad25662ca87778eee1d263bc874892af161c29249558b1e18424a9c58f0c3d254624b8611129f0af438f494d8a8e252e25f84ce9293073c0eb492b8bea24aa4a3c0cd092d251607f84d092870ffc4a0c3a50929233607f85c909a223343aa46cf8ec61b3a49fc77d0e6f1d8c39b47198e321e0249ec70f0e4e1b4a49dc031005524e6384876d0ea924de2e883c105fe1a2634488d88e0f175401a83da8cfb1bec2ea80350cfa1c1c1ed49319262076249ac1af0b2d24ce325860c926307ac35f492b8a92187a334c6490cd11a5634a84c2925315143194927822a139a492c11509c524861b1842c923f0d8c21a46e98bde185233dc67b0dd124761b184329237154c267491788a6187a48ac3c1087e0f2c345861492270e943258598921f1854421c8430e5924361d28594921319441d2859892030bfc26948fd8c7a18ca47dc55309a123e629a861491d709d40fb48e78a6a183a472c0ff09a5238e0e781f691b7113425a48d987820f2a46bc27304a5235646484c091a70bfc1ec47478ee61c6646883ca8d0f130446383c88abb006c2ae86870e321d1a461c5b711861aa426146258c8e09dc31248c38b7608840ed426d85da0da417c426b84da004413548b38bda18443b4867d0eee214a451c10f029522562b58867822613823b3c22504091d8631986370532227a13dc31704f51cbe02580228e17137c271856b02311bf637e88050812200237ec40d0826204237ac37505f11b0636084f709f21eea377c56b0b611b26275881280c7088403146c1901613ec3e3469f8d26201c27d87c28d2713b427787ba8d0302dc06182e48cf30e641c685b08cef037c0394673882a12da302c30d09bd180e2be86018af6008a2aac56b112911662fb86b287af16cc0ce85a887ab041c10443838ea21bd213dc56909bd091617e84e683cf03e40fa412b8a6a1e5a02bc05703ce083c12285c10b7e09ec22c812b0e5e077430286770e020f3a13dc5c10b7e16f42f5812b07e207741e686030e06131c33c8730848b00cc02b81e7041e230c3c582110f0e240410341e780ae17040ed812b8d8e19e438186c50cee1cbc2df85bd098e18041e7405780ae091409584e9041e00cc22c87290e5e19f433b87330e02079c3c788f707aa0fd41eb878d0a1e140c3c28795042612ec3c384d301f208220f3c033025600643c1827b041e0e0c3c984590e5219f43bb855507d21b243c3844d0f36079c0f182130c461e1431f869e8707116439786770e02083c47483f307fe1e3c3c685550a1e1e1c109878484f713a41f88419082e10443c687930f1e19cc47b412b841e00643c185eb07e2105c3c9812b0f32192c13d412b80321e0c208878f07e2105c3c986810f16))) (q (q (ReplayFast.packedGroup 6 0x263c36184c30d2b17140eb4491817603821d3c3c315690ad6218818b886a02941b58016816714dc27585cb0a9626bc275853713c217b431f854b0b961a5430f8387056a18840c580b309d612ec29b85950cfe1be426088730ee2183424883a68d2b13ac29b81910ef90ad62a585cb09d612ec31f85ed0a6e1a5422682ff0a96172c275863f0bda14dc59385950b2e0e8c1d280fb0f261e3c39488730d461dc4310860d0c1e0ad421b878b08122c42593c4eb0a6e27863a68191931e229a0c5c54b09d618fc29b8191031627843998596964b1d841f34b23890615ec31d4b21817a013258fc10f045a052242cc4bf10b12c7606f80749637157c2704b198786108a58bcb170f31246648c8768962f098c2fc81d103ba040429b87750c1d2c563b78b13931e1322588c661095d14562fc86db0efa1452587c1d1158f015c0ed8ac70f05145612485150c412c363b486eb08412c2e36e8774961323443ac4b07897a1d4a582c21f03b12c0e19582eb05e9118e27c897680f701ec2314b018c3e24ac2a5882c95ff11bc0114afd90e61a1257dc4bf0e4d2be629884c095ef1df457ac6ff11b12bce176836905e92bc602f8962941328243c94aef857a1b32576c3a50f752bae11081d89413098c0e88a0915d310fc4b14ae784c62822572c43b12c52b4e10f8ad295c70f041ec4ae18a06054a56fc40d10992b7613b862295b32b642164a2b84ee097c5154adb8a9220a2122c0f904892b66060843295af0d7c0034ad582220812569c1d10ce92b460a785269507074c5414acf86ce0ee2161c261019a0b0a566ca810edd2b2e2c786229593258c3b786c3115d017e3b98725092d006600c805e958f1b1c34d805e958b23bc4574ac388222a42560c7390d09117e25d88be8713117c1c44abf83a22af613181dc88ab1dbc37f88e8848311541204aaf88a62a72249c8290a92209a031c6c70d362344362838310e61004557806309260ca255dc0eb02cd1ab6366877b03ee188c01986ac8ceb097c33a4ab98782206255bc7ff04ea1f72381c70311b12ad6389872909852ace18b8022956301dc2184aaf89f60f242e184c48483090424a4aad87e623da555ca6d09912aa64e687f2954f152440a4aa58a961fe2551c7fb0a921ff2550c23504521e7a54fc40d069919d633a8a2a82b7056c2934a9d87820f6a33ac6750dcd2a6e1cb89b09533157c26f48bd917a1af254bc3a5080a125235ec401079506ce35e81b2952b14c41d285490b292a4e06680609523010c1f44a8f8086081a546c2290fed2a2e07f88fa951320cc1d28808950f0fcc1fa8804950b1bfc1e54a8384fa07da540c6c312e129fe1ce831894fb0e3c1dc4a7b8066081a53cc20f03b129de25d84bd0fd215c43f54a758e261bec1e54851835e2142422c1d10e4d03463be86ff117101e606880788d4f17e42ff8822819f20542b888128037006c35380ce81a3034442249a384be268a539c5f913b129c65388a731036116c4084a7388a2114c4074a719056206422788229493074c0fa49d993b22922537c39107360d2a536c7b909f21ff2535c1650a7d29a629a87d894cf068c0d380ec94cb044c2734a63942e1492530c021072e14b4473816694bf17cc2f787ea80a303140284a5d8be217bc40f48fb897e172c47d4a5b904e10ec40f4a59809a0faa52bca4913b229142e587d694ab09dc13e87cc93b3188c52289d8949b2934529c5351069294652287db12561f62527c0c1011d29364b7883494971d9429a84c094931f7c35987ca948f14dc29a8832948b173c13e862291cb1f2441887dd0976174c4724a43803a122a520c0c5009d28fe49e81f89107220c4134a3d947a1ed410c879c947b088c10b879e94771ea401a87d2947301241034a378be217cc3f24a35838e05ec519c16f0a4d28c613185f30a6e22bc337860e945b004c04749b38a4a239c2a140f181d203c24d1c1d1126f08740eb492384ea085c160491586be0bc2473c52502ea14b2428c5d310a103c60b880f090a3074c13a821701fe07d437182c08ef313bc4d9476d87e624523b1c3f5126d1d7632688508eb719044d1466789d6199a3abc5ef11cd1d562e589228e8b065c516401b8e8a006a3a9c7630ead1c9e3b687548e2b1db438a46d98eda1b62389c7790ea51bae3bc87128dbb1bac36e469d8dd61a72387c7270e1d17263ae85c88eb31d6c2e447578eae17223a9c7530b911a163ac85c880371a1400d48a5897a2292456c5d311590a162a582848e9f17343a749758baa25d245fc4fb117d265629b8994935f12ec4d7464589da1a1a0c3c645030d259e2788966911f17bc44744578b9e115a230c5cf08c1273e32589ce93a317544e849a38b9a268a333c5cb0ccd18962fc8624924712fc4914a03846e280a4f0c4eb13c127ee11b89fa8527089c1494a2f89de229a429c5f910a5221e2f68886912317bc44849ff82e227fa4d8c369136128b60b781c89457033410f82c2945302942258a27802a09c2512c00900e5288e1cf83910b6128862d583930b651d461ae85730a491d0e3a88742943f002403a4a1d8d4624aa361c7630d851cfe3b6873e9437024c1714a198182095250bc5390a76005a33fc67f0035252e17f894a942b06540c981f488af0a0422b86229427170c2604087810e001a508c5330c1d12b625685b292b3) (ReplayFast.packedGroup 6 0x248a5f2c4bd17c92b762fc8adc92f3173c4bc49a78baa269a5d5c21d17552dc610f8b70945719245154a61873e298248dc4bf1235307e2f98c1e909713c44254af9897a2be25f0c55317c114062b58500974717345d143298c860ca2522c5f9148930e62b884e6969f08945a74abb833e2aea38dc3950e3505c60748170964300a45904c378ba2075c2dc85b5186e15dc1cf856d105a18dc417863d0caa209421f83f317f930de2e881d70b6a18d432a86570ca620943fc882f087e1d7461ac76f18631bfc4e641d78ba21e542ea8787054e0a541528c31186e075c61a4c37854a0a9c30041d7804616dc2da81d71872137c1cd830d0c662224360863d0caa30dc3e34c398b6e16d427484ff0bb21f1c319864d08ea30de60887c083af09942dd85b70b6a087445f81d70d861dbc3ae8c3709be13fc281880a986f0e6c1868889101530d62db85b5004615ec61a84df07360c3431988890d8218f432a87fd18221fda61ac57b0b7216dc27485d90a0618cc3f8847507ea1fdc21f89ac8c0b18140114c338af622741a884e29863043c2828557113a138a5d9c029176530be13e8a48985b09944a4c211129130ae14f820491e723cc0ed4c298e321d6a613c641134130962f982630a9d308e10a81d8924709844914c218c9e236a60fc2630c1d307613c8bc497ef12ec5fb4c1b9722248a4b8c21309921aa44b84a138dee1cac5094c19820e081260bc001005d19662b08659182b0a3c31a4c138a1e0d32509ca130791304621f8bfe981f001418c472192aa1882111c43f134104be27d8223019a06bc1d2849b025e1c82606c94f13411bce2e68453078210fc1ec86f313412cbe59b8b2f0695302e25d84d0974b087c5d24aaf87e62aba438c53512dd1166324845108b11c6e177831a8d430a5431b4465843209940e78b5f10e104be350812e806f00dc38d8464871307ac3518388981317cc130860e90e309e44384c0786be10b2602c1670a59300e0468258980309940ec4bff8a6e264a5fec53313312be627b8af897f702342194bf9939e10fc3a582bd12d5282e1d28a0a97ef10fc1ff8bf58c8a13042df8bf390e61dc430640af8ba602ba5f8c2130ef12fbe395870897db074c5604beb93fa04625f4c07500e600940294be786962cbc1a64be58a6214625f1c7cb0fde2a2c3f54b9584122e541034be18b9626225efc1650a55218628e817f10c214fa5eec2a10af218ea550caa117b70fdc46c4bd983520ac400f858493cb19344f24bd786f2029400b4bd58c9628c2280c50117a704342704bd1890a2f3e14c8636979b15f414b863497970edc33184b8978f13845e384de97930c240034bc786120454003418d831a23625e2c1cf042207d25e1c0a50132095a057c213015d2f062fb845b0c3d2efe04b808e82e305c40b34bbd81360b925ddc09f01c52ee64bd890891b7099430b405d87b6236c02e4bb78a1617aa5a6c57516992ed62b88634976702f40274bb189f22ca2464c4fb11921d7a5d7c47d07d12eb627788c49757097c0e887789753012c1064b838236069c5c1475f8ebe171426245a78b4e05325d3c5450a4d2e9621f8b710b8e1af215fc033057d2e8e2fb845b0c452e861e2844f07b52e7e17f82b8973b10fc46c4aaf8b9a2aba58fc505163d2e6e216839f0a492e662bb847f0c75166e31d859b0c6d2e5e205892e972b069408d4b93835e09944f24b91857a1b925c7c659052a18d246dc0cb11b52bee2f78afa971b0fdc3834b8b887a17c43084ae98c9e2ba25c4c16304b52e1e3728b85857a25f25c1c19f0a4d2e060b1852c96ff06a41574b7d82c60a8412d48a184ca073c10888a096f7190c2f6843d08b62b2c1944b7984ca190c1604b7782d209625bac27104a92dce2fd84bf0eb12dc6132843f0802076436386c311a21dbc1e585bf138d2dbe1fb870296db193429b861696d7100c1e8467d87860fdc46c845b0cf92cae07f8b2a96d3197c5b3c5090bd51d7e27d875e96cb04642704b638232139a140c5cf050207dc058862296c311442fb8623084609cc03b825496bf233c0ec4b1d882e2c725aec75313512d6e04584350a46096a5acc2ff13a12d5e27c8976919b151c25f88cc96ab06740e34b53836e06aa5a8c46b0c6d2d3e085829104152d360b1852692f309e40fa496d8bf225e235ac6f707910ca62f6897c825b12ec07f85d314921b34368872b0d6a0e0c39c84c1025a0ca4268852f035a0e8c4b6406380c6076a3afc4c503b6170c3af4923835e248a5a5c7590e1e2742425c2ff097e212a498c3c107ee24c4383497587ee25d2373c4f9035e1be437382c0969317544384b47831a125a5a2c50306312d0e14786570c6d2d0632589410e421c7c34782bd07b216fc3064b3f817e10d259ec7130ed12cee1f983c10e0e21bc35e4b39817e0aa2469c5d111a5212e2a3884a9307004c0088540857317441ee898309a507ee07f80350ba20bfc27a89d10e1a1c4435a869d0daa04b403082b903f52cde284834c966b1b542e44b3387820fdc1e641d587820fdc0ea4b31876e0d2a597c2eb06412cb61db84b896571cd4268428584aa05cc12d40af839e13ac25d8a2f0ef203fc39482651152215426881f903ea02bc142485184c22142594c265043a1be2593c4f9097a15242608b1193ba2786395874a92ef12f457e89768df3)) (q (ReplayFast.packedGroup 6 0x1fe461687d68d4b12ec63d85450c760a845fb44458e6e1bfc63e86570c7a230c6418c85097613ac267894d0a8a18ec2928273117629743fd898b0fb10b5644d8c7d088a0fa42ee86570c7a0bf44618013002a09c463b82d5065a1a9400e80c3008202f40e4863b04aa15142c18a370a5618344ff8abb0ede050c37f8737190a31ee25d8c808d4b004c32b8c7d07d2177431e80e518f6008c5ee860d0d4a1dba5eeca5d17ba28da352c98f0dfe320c3528c85904a1fe45d287ac990720a43fe8ba50f612fde4dd871307862fdc40e4c81899e13bc27587c698ff209441484bb09d6133a63ec43f087a206a63cc023000e31e40264c7b807a00bc03a432d865a0cc41bd4c7991762b5216ac3bf05aa0dea63bcb5f071e0c4417b837a91370fa432b8435085a02f40148099086e28a4225808f06f2226c63c830b060e31dc0114c798cae18f417e88c3064f0c9c417897f9052292c405489b948e315c5ee889a864f14dc4bf88250ff2201c46d83ff074a13dc193876e92ff14dc25d84eb12fe14dc525879292ff1fc446d876f0e6e2534267897f101131de00382a118eb057c1294c7398e210d4216809906e2112a638c38d06ce0ef2637c26d086a10b404c8375089531b6560894c968f10040668b470d7931ae08582049527087c5494c6982c614fa633c0a104e13196116825b01d6046a631c0c5188d31861528c5a98bf120c62ec5770c65316e2bc863498b308d41714c518352160a5afc483164b0c2c1f3405d839e0f0401a83f7042a2d2436686d30dee1a6c38783cb086e0172574cb5f16912a3647789a286930d241a5836f05f111c632a84711215230e46181d70b7616e42da8a8d15d2120c59285d318a211c431985770ada0e741cc8a4707ce0fc4208840d18b2291c21f86450f9e1e9414a8b710fe131661f886fd0c8a10dc21e842d10353146241863d0caa195c329862d0bb60f9c1ca830b18ae31443fb8829100a213c421896698a3292c6284c578a5e14945234c518fe21f3c5b88a910f492c965468ae9090616dc2da8b250caa194c2ed8825105e0f9c4d3830b100d2c9659287f9151a2ba424188c30b7611c43198825073a2dc41f384110f592c965468ae90906230c2db85b50cae2c942388633081a20942b68807134e20ba574ca8d11862ba462886bb0ff131464618a8d15d209cc2dd85b70b6a0994628863d0caa194c31785d90bba176c412882f07d22dc429b86e7134e030c3d687c3100e0d4401180090336052a628c8c3151a2ba445d87d704ca16d42388825087e193c627c97d18971dbc361894888e3102423883e90c660f9c620c0c3113d2ba645d85bb0ba63104011829703520a843e687cb15d21f542388bb18caa18ca574cbb116e22ba43cf876f131e1b0c4d187b5046e312c329805b0fb5312e2f589f70a161f3c4b387da98830a6406184850f9a0fa45d8c409082231043ea4a8d9186075c3c748c38b6e16d45d888c3151a313c23a839f102218d421f863d0ca6312c40b4c4f9762230c54685b70b6a18dc31e86550ca6204440b843f18971b245ff4a8d890618dc31d85db073a0f9a461c79517622a3432a86570ca617746288c4b0c7618f46278207018a008c088810b18b216ec62a8a8f18ae1ee43d187fd09d6230a62bc5bb18ae16d4427876f131e28ba62cc52f1706291a62bc7c116e21e7262ac7f3102e1ef41328537043a1de2627c5d3189d314e004814c98a3174c1028c4f8faa1f6c3e6843f0a6e3084626c76f131e016a625ca8d0bb617742ec86530cae19542e985bb0b6e16d42a2862b187a311c10287d50fb6008c3e684eb0a6e269c593819d16e21f3c3da879f189300240a54c47834e008a622c04b07d130f661e83e9009601043ea8c438f9a31065b8879e987b1f4440887f3040e00fc61dcb710f4d2a362e986350c6e2a343e88c3d034e30fc01180c5040e08b411787bd18761e9a61fc5350a6e20542b08816987b2a342e987d10c6e18d4102820d045a08bc06287bd0f4e13bc01188c30af215bc5234a8d8c6e015431a81a70ade15e42e98a8d148e1f6c102822d045e1f1c3d88c3b89de230a546c58b121618d42e985b50af2069c5238c3b12661f54102875d151924ce21f89329877174c3c3876f0d8616ec1028c37841e076a5fbca2f0f7d2ec62da85d50ba230dc3eb8bf70c6a18ec32b86530bba1fe44178205040e1d7429b80c50ede008c0858bb10f852fde2ea85d10fae30dc2dd8bf70c6e30ec417856f004611dc0628825040e08bc11487ad16e21fe261dc5bb0ba230dc2ea87d717ee18dc2a285b50a6e30ec41284770046069c102822d04521f0c3fc84f9164d30ee29b85b90b6a10fc1f989998c9626625fbc6550cae177441287f9040a081c5b881a70f5a2fd601f8022815f14dc0574b9389da2fd2466c4f31199292e2768bf6934f192c5c940638442018a0fdc3fd03f5191e29886469263073c498491b8a26292a2c0c215134d15fe2e5891a888f15fc0108580888b1114009844697eb12ec5fa4a0b89ee282a466c5d311991b9e10e86e6982314dc4f24bfd8bde2ff25c9c4f718211d7e27d875e80c713ec0314b278c9a2e4a0fdc21703f5191e3238b2695eb0fdc57a4a518bf229421c4c5cd07112eb61fb8bac96f717345bd4931842a24c2161c64f058529ce11d8a7293b717e44ed49238c9a) (q (ReplayFast.packedGroup 6 0x35e66bc85d50ba6204a6bcc7d10ba21f5a6bbc7cf0fb61f643eb89cf0fa916f6523872b057a35d42de84c09aeb213c3068d73887e1fda6b8c085014209626b7c3790a4935b61ba82f09ad7005c1ac8a629ad3030c05e825a9acf06941574d65817a00a40294ccb8b9e332a6b1c43d1039358617f83c1064605443ac426f802600541374d5f8cc633826aec36f06ea12e2636c4bf18d9356e14882e69ab323641e483c3101d19ce1db86729aaf15c431d4047808e0fba6aac3e707d20c5c02080229a5b0c3c6964d5384da0d1a6a8c533164d353e231853116213536060825b143205cc0b44d3d822e083469e83e514c9352e1318c1f1a932c2c1254d4788721af26a2c2a70045350e47087de9a830c540034d3f8096180a69ecba919da180c69dcd39000d2ea61538ba89a730c542734d378512095269ac39f018e222a699c04907dd34c62d885a902f607124f2c485009613741f74353835e2792161c35307420dbc178410384c20b0c37282bd020534be0a5814902ee0722696c50709c934ae1c783189a53045c15282049a4f0a7c31d4cf188da33c2692c3c10b9a24e2506c23305c20b8c0de8a0c9a47270c31a856d0045217e218842d010a217a3f2c22f045a002a248c4b9092212ba2fdc5fd0bf61f92572c64f15c9348623186a9115d347e1528ce89303154c4c088fa94ff268c25d88ee8a37138453f84e2847f1df43bd873f0ea608fc28d416182c2008a68ec57d0c69168e2d184b29a3709a413380169a3305641294d178ac615940114103883a28dc0814d1584a609540ae8d13810a005a688c17d01e924de2dd8936972714d45c948f191e218d2687c83704f21ff2686c3e500a121562e988a910aa33d42e281f89a171f5407f88249a1312cc25b83710775341e21f89a49a0b140c1a383430832002a111c6410445310610484e318821382681c9e30b2934061cc8435024a10b467fc099077928660638a1899fb069c08c493f8b96189c49f8c0a99f717b42f8882299f306840b34cf78fda17fc4104cf581fe13d42694bb78466197c5db4cf3872a0bbc1b04cf186b2005c2218081086133be28284e086ff141c1bf4ced80920832675c01d00420c64001804e99d315f431d43bd817a0ef22d0c4b30b4212c2673c43d1341339604282588a1b14346244ce3817e10c2670c0df096d337e2b6863299bb011c0034cdb804622540034cd9818600aa66bc52f074616a266ac113004530362d885ab074614bc6068494965f2cbc669c13f0015334611b8a1e999f16a4567c38d159d333658a860c999709f40e981fc99930f041fa899a807300e40034cc78bbe17642574cc581120ab40034cc38bda26842e78952998303140638206997f12040114cbd82de071265dc5e105cd32e627f845c996f284c38f4cb58bc6052a659c40d0e3532c64b6858f181132be3b7898f098d32b60238089005532ae20483e69953045c2704ca78bde254c4d24ca5817e008a651c34f11212136206884c994311d4011445d818e138422e84de96a7039c5a980f6993f05f41294c9d86be0d64042808d002e21840034c9b8bc20b8264cc4690045325e2c78adc992b1a8c37586230c3e10840ca83850ab9324e08980ec99230fd41e084bb11a6181c3844c8f86ba32361af83188cef08d433b4c8b87ea17341e084bb05fe13b430387090e6a234c30d84ce8c0f1cac37b84c10c0e0f22644ca130de1321e28483b708262da425782350466002c641cb3719030d2c17586f498ff0bfc63cc4ed135d31de1e083f50c89315e2848413068530f61b58362909b213416a48eb842223aa616c7f90fee1ff43f984bb087e14dc5fbc3c117bb2cf4306494d8fda1edc3f480af0f95226e108821d0f69147e06182a8888b10d42168099011d0b561f383e906ca176416a8c6f18e6226c1ca871b05de0d34222863b01860d4445d80230342066c4a6803d0012001c07680f7002a05fc28f8362929b0f9c177839507d20d942ee85d918f2002c5908001028a10c407a836b0d4b0044225444587ce0fa41b282d511360bbc1ca85dd0cae18f41e9862d088a00740258041017a160c2188523086e096c4a68b5f137630f44b1876f0d4a14dc3fe4b5f8a6e1fb24a6c94d0ede18342f988db0fbd25364dd8c3d0d4a1e8c3ef821518491a963618c2c888b008c2bc81a306c6004c00a836b04e210c412983bd8052023a1b2c637188218ca16acc7d07ce0bf4461863d0cae1774222876f06ca0b5462b839d07790d9663e863d088a1dbc39b83e907ce0bf41e9839505de0d941b08013002a0db4138851f0a8a18b4291857918fe094c011804b00821a92453c21904ea0b0a28fc63b0a4e030c0d08022888b253429b87fd104217c44be43bd87d2291c1de8023008214bc019844485ab226c63e85dd0cae18f417e88c3129a1dbc4c7898d05aa14f41de851f00462d7c4538825105e201c45bc4f707fe22da453c8a7131713b4275880a8a3f1cdc1f483d30186012c02080bd0c76151428f8c7f04b61a9636186ff18fa26ec61e86a50f461fd41e186bc8d4b099410881d8877b15e431d8327834214b216ac2d50c7a195c44d8c7d129a1dbc2ec82fd11860c9c1858307077a0be4352834c929b18342f888db0fe91a96461863d0cae31f419383e90066263c3618737088a2a44020800900462f7430687690d4a) (ReplayFast.packedGroup 6 0x74c55a493f84e624fc2e582910c8f191c3e14e3583fe09b437a80031c5b38b421a4e338eca264a718ca5f000638b421b8435018e18bc318847b08fe11ac1a880231176112c273819b052e014c051809f0b5e01b4523850f1afa35ec306876f13761bfc64288d918a938be15e860c9c5b026405f808e91431f6c45087fc9b37366c41b4e2b91421aca69ac875000d07fe0ff826d085a34d42924e298a12140c2c34e2794c2008a712c1a90a49383643a8e0d0859388e011839717f52316404882d118a2052710cd97106a203441b883117f220aa70fc9bb162e1fac6d587cb0fd21edc46687ec9a9707446a54e1d87de0f9c2088b2097c71fa45f187b69c130fa470483e69c3720a441288270faa21643e04d8d9b1a371432687fe9c332c5c3f14e17901a0fd440c4e15906a203441b881910620bfc1e084bf0a8e261200cc0190f05384e3f585330fd9384641a8533106d07ee0fd87a090971fcc3f887f910961ff2707c021055138361768006939f273c41b4e0b903220345298831135f0bfc4d74025804a001a704c0491bff0c440034dd18aa61fe26bfc029009d35ee6bf87fd0c9e20a242ac2650dcd1abe079818283ff3744357826d1b7e0cac0ff827309d237fc6c788551b0211346bd802308f211a41cf89d71b2e2d8c6f7850f1ba52d8e2828b629af737fc6c0844d1b1e09b46df827309d20a24011847908d2365c2de8de50ef6188c6c485cd1af6140c701c80107fe2042700c26d1bab10cc6d0c08d000d21563578dd11bfe363c1368dbf06de09cc27485090a1613fc17d800f00460054219842d08f211a41cf844d1b1217642d781c505a60a246d08d65140201ac42a8da50efa37dc311485981fe21626e8c6af04da09cc0d481a505160a840cd829b085a0dbc19584e91baa11342748e011c06139c7038dc509d2381c3b289d71b1e3742703c835106e293440c8831101a1ca4454884a9c07363c22684671b2e139c6ef8dee9c0317642d746af8d5e38026ffc26d1b7e37fa700c26d1b7e38047018a2d004610b423485091c0b140c36e4e0384da10ca700c26d1bff008c6fec47f085935ee2dc85cd1af537ee41a880d106e20ac25e89a69bef19044028825192220426f9cdf30bf217d43f54df38fde17f441a46af803a09b42198a2d085a113413984e91be61abc6fb82910a06143c6ef8c11012a374a6dac3c116ad025631f8db4804f009c04a4df784da10cc21686af003a28b4226827309d2140c2878c110dba119c6c48dc514be188c6dbc77d131e36da36ecd971b791abe52f801d145a09cc152829708f6140c2878df71af21d9403b8df9129a26ec35786dd0b9137e66d683c10c9a1fca6fbc077148e25344dd8d4a9beb130455a88731b561dc46044df3803a14245164df1901a20c464888189bdf1d946e88de89bdb291c3074deb908630226f4c80d1062294c525882a945b0bdc17d800314590dbe19c836f05f5379e1b785ae86570cac17582f69bcb20dc3ff8a4d10861d726f1cda50ef937863ee87c910621ffc52981cf042609943bc4ddf9b8e1f742e988309bbb03bc0c14ddb87c20c62608c27318220a4449f8dcc9bb306946ebc15f01d9369e151802283ff369c0ff800504e613a413682f717be10b4063802305160a8414d8dd58a06143c284844d127e37346e98dc58c7e363249fcd8f089a275c6e28467127d374e6c787651b9a3746311877d131e373e52384c08c8f20bc41686470ff137363e48831106a20dc3ee8a4d01fe1ca445488589b97294c46a4dc9835206842934da7800a0be413680131b4d304648387c910621fbc41a87ff106e06bc2a38261182137166e28dc78b96173c3eb4dc58b7616e43e48831106a23343ee4dc38cc616ba6e0c50f01ed369e6d38dbf818e02fc2174da78002369a6deca090fde1fa46ddc0b30fd9025604a808e9203362440c8831120220326dcc1d10d5d36de52384c89b6b20cc3f687c70fb614d44b8c26312e136ce0388073013600ba6d8c4bf09a136be3f687fd10522b4c3d84dad8782205a685cd0b0f8136ae1e087e29b530cec19583e683ff07fc00f800500020be413680131b4f023c2194855901a1f2441a881910621f743d982ff123603fc01a821b10aa1ca26d2c98f1b471d942624d899b12274c40c4da185a20b342d741ff83fe00146c9c50905ed2c063b28a471b1e367c6c989cf13a62c04396877c939f20ac4068835106229344f089ce9b3f291c41b882f1066205c6c189d30aa626ba49fc837105e20cc3e388290fb6154c07f8641127d3676059882508a6204a6cdc7c9106202bc3ee4d99906e205c22988289b0f0bfc40a4981906e20bc4c088329b0720bc17f880a83ff360c00284e905f209b417b8013002a0dbc19d833d0656140c28781ff1b0d274e2e589d283ff11a423c8bdf0866094407b802103fd365e6c988370c8220a26c2c82b07e620620ffc44d04e603b408f8289040607fc09380731afa36146cacd8d1b2718fc325882a9b1b20dc32187fc9b0b363c2de87991b1a1dec6c28d919602362e6c588189b1f17b42f788349b1b16e46c48d7a9b172ab44154d898ba2274a6c3cbdf088e0e823a7c5490e9d361637d87010d4621cc52685ed0c45360e23f8d8184da10b26bfc64d0c961fda6becd7d07e60fdc3d54d7d902210043d34d7b9022205c40a843f17f9))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc0038c7598ea008a6c8ca9b15b211342748d8f1b2634d44fe825302be008c1cd839f08f211a42738d89148e1d9476c860d1d62131439487310d4623446c84d35953637520b0c0951a6a380443a842d0862217c045817d06ba05840034e0183fe025476f8e009a6b02540ff89f31a6a07fc04a89f31baa10ac12a4edf97be10ac7614edd820a06aa76dceb710693b663b78769131e1a8c5268ed79082187a689c42d08620da46894ed58116096a3bbc92b0a921dda769c39b073e139a66accd51b3d3b460ac80ec9d9f073c3ed84630f693b3642089529d9720bc31f88309d9318dc31a847f14ce160a687cd0f0fb53b1e3fc82790fad3b161328a109d87059412d4ec18eca291c6bd84c110e61dc430b8ebf887e1e4a75bc91b10861d5a753c0230222367a74bc08b08da10ba6ebc82f105a39f45fe4da98a921f6a6cfcdd7004536765ef80069aa3149473d858696033a5c0274a438042290a4e7c9cf1b3e36745804be39d6e2eae08b820486571f245d587fe812b0cac17b85090a061b7417b85030a1e142417c801304da1bd419581ff09d235446d48be31d4e255c04a4e1f962e253204ac907012a387a5f1c22917c5354617b85030a1e142419d82f9002609b41b786f5065607fc4ab8a5f09d236346a88eb717c7081c1de843292df1dbc3b4898f0e6e1a8c4b7885317c53a9e6ef87ef106220dc3ee84bb0a6e241c0e98ea71d7b2ae455a4ebb94121fba6a8c851162e1edc3f487ef0fda1f7c3f5854b1aa1255e73d8b9b12ad21463f78831106e1f243ff88510fb93ae61318aea9d6f179c117849086570cac759c50305ed25c629b89709ca71f0c4d187f89c77202442c87ba865707fc5a884e905f20bdc1958013002a0cec284850f1ca638ec32b86370c6a09bc2408b5505c20b9411a80e29c772d447598e039c061f9c3f48eb70fc5380e7018d7b1c753ade25d8eb587823ad271dc5f31d5a1dbc37f89cd102638ec40b4e039af6380c4144eb587e626b2759cb511d663a725d5c53717553ace6bd8eb1087e380e3e087f7043a28c245aca870fc21f9c3f487ed116a1f8a543ca871c053ac621f882896a319545a84c97992e23d2757c9070c22098c3f783290fbd271607f89c49d5b184413187e7138e1f7a755c26314353aa6308860d139614cc3f688f50ff93a9e233842c954b17e456e8aa50c3d24063f7883510621f243ee8ab903a603fc25f89010d093a962d282e6973b1f8413b87f094a320545ce882692db29444b687ea9b53119c6d44ea3962e1fb2750cb170fd53a7e0148006956f2adc3f749018e72240274ec43f0fcd3a6e3f482770ff13a5e0628e969d3309e43ef4e97817a10ba723ce790c3d25b649587ec922f245c4b68e470fcd2e6e1ae8b9a9d2b06d40c1416182c2389a749c16101d92a9655287fc9d230d74234842c9c4f149c6238e269b0f20b44048a891b0e0c8a747c431086611fc4d84e8d904a090c4024e8b90261c1c3d64e8990161ec43ed8d8313a122d61d282ff173a22d41914a1b84ca1f7a04bc09714353a1e3e788d30fad2ef60508bbc9d0b10fc4084e839cf6008a740c2e105ca08c44f64e7f8ffa09d43ed4a65804629940034e7d887e209273dc525034614aa73cce790a961f6c52287ec9cf31fa452287d682af055c003810501d939de07780ec9ceb185c30885f316bd39ce4b187ec9ce302240034e6f8a6e307a6bfc0230457042c102820d045635fa736c0b30fb539ae05987fc9cd306dc1704e6787822ad264cc46d193139963ef82790f95398e06c8bca82b70204044815b002d245e3ff87f30fee241c48b415b82b6001a6e9c815104e374c1f64e61840a001c08880229cbf045c106487192de09f44384e5b906a293442189a486730cec19c84ae90e321c43f5496f8fb229a44b74e5787da2f844134dd38fd609dc3fd4c118c2226944e548419082152c2a4882c908320bc2a98832867b1e0439288a112861fc20ffc33d1cb6210449f82eb05da00140ff8375086e13a417d836f0a12143c2818e57088e374c008844b1cbe0a2c6c68c109cbf008c72ec469074130466c78c109ba709cc00b80850886029421a89f11b2e11346ef8dd29caf0014150828f1cae072c21a809904a2093435780169cb71bd40ff42f58a120bd272cc1a10336060a5bbc5330ff927c614d8b7690830bb42958dc91082094421a80c713e1165e26088730e561dc43a58597134a20ca72bc2a110d139560ae852a927f031c49f492d88f624b4729c47b07cd39466e4815d1c9f149c295835d0b0d393606180229c971f6429987da9c931094292839f0b0d391e3ad87e2961717cc1318b0b12c538b6001835f1c5939163e48aeb0f65390e41587ff168e1eca720c443002d2fe64008811102a204c5fc88169c27258c709860c8563007c1584e3592d61faa168c1a90c650b3e16782d1096d389e076800699c3196c670433d867a07fc71a84251c4a031c37a80051c4d38fe2298cc296172c2c1244e3d8056001a71dc4bb17fd38e632186410fed0ac601082b09c63192c5ff4e2f948e38ba49fc01f017e26c421a433d83fe0dd417d833d06761bd41b7832b04da10dc2748a5f1c6238d4063893f004611a428485031b2e30465238e32927f10dc27485090a1e140c608893f0eca291c52f8e331b1a365c31f829108ce1fb46d687db1c6f) (ReplayFast.packedGroup 6 0x297c5fc4b558cae0b945aa863497c73a3c527801305f528b626482f5012a0bb40b08be31b0e38145164dbd84c61fa26c3cbe305da000c1b78a2d067610cc52780930bb212e2516c01d14591cb63b2872c97c73264528874f89d2365c3a785031b79294623c898588fa008a3a7ca471b2e3aec5048e191d423a8c3f0874f0fcd1ba61cf85848b7b11b401144c985ea0254176816103fe13a42198ad9010a2f8c264863d1b2e35ec31a847f08f6151462380231a3a06745238765078e3a04287823304ba2a1c6158d7909821ca43988873115223443b88a510dd23a1421f8e8c89932f8c04a82ed0866021456c82f502c207fc27484c9130a11fc23d80231b96143c2828a870b7a1bc470587930bde361a705c765148e26446ba4dcb89d2372c2888def8bb234725fccb151ae9212e42587fa930b13245f1809505da10cc0428ad905ea11340b081ff09d226145fc850f0a0a37bc1168c6a9bdf363c6fd8ddf1bde375e68780b31d8d2fe6010848b024e0bac00184e917f2372e1798503002e3b040aa8d1384ba094a5fcc2fb001e00542ef85e107d600bc138807504a601344e7c19f040926161768ad909d2008c23c89cf089a0bb456c8023073e11e42198085024e00140018d130bbe17841038205005e2c0408d80750a06003a264cbe3012a0bb4219808515b20bd4226816103fe13a4264847f08f6195c31a80231a3a15140ce8765078e143c7408a8704ba2fe41e08dd7130a0bfc75b8808878f0014079851105e60f1a264cbe3012a0bb456c82f502c207fc2648dca9bef176417044c99b1e13a42ec85e115e6097452384c89b9b10fc3ea4dcb889a13a4011839f08f2372c4e7c50f0a0a273a6e5cd8f000a13a46898229040a046c523850305f600540b48df704a5344e175800509d22d8c4eb8dcd1b1e13a470a877d131e291c3b284c097c702541768433010a2b6417a844d02c2000c0ff84e916a211a4233802317c618f46c68dcb0a1e141411981b71a260b9c17080df04ba29045a78e0a9b97363400284e901e60f1c1798e39106a2ae470b84bd1b9538e66c6863d06de113400185df0bc212e457980df04ba29042c98e0b8c7e379640b87db12621ec25f1c09505da2b64234802302c207fc5a882f51c160bb456c846900462d446c784670866021422684e906de177c6db8de51c2a2f8c4eb892a9c2b362476b4e0b948e19846c784e90bc22bcc6fbc25d099313244398df18ee237b2579c253032e0b82338c8090f8a20541e08edb11910f1e68d8af3002d0bd604a82ed05ea142400182fb0026293c21942f5812a0bb456c8df1078e0bd43388c9b9c7220ac32787fe8ce30bd431e809505da058456c8df11b1e0f1c27f8509089a07fc2748671106a20344158831149a14d421f8c9110e620643b884790c2a008c12e81bb193519c628580950a120bd431e836f05da2b640b083c709fe07fc2748df708f2008c0dd85e10b5e311c10286709bef11346fb42f58a120bec00a809505da2b646f88433010a05841e381ff1c16385423c80230bb20bd476c4e15800a122c01081691db1382e1e384ff0a120254176816115b237c46f4836f1b1e1d9422681ff09d2197c7058479004606ec2f085af0a8a311c1028ddf1d91382e6f48d8f089a274c54387651b4a1dbc3be861f098a1cc44688a510aa6341c4124df188fe270c01143c7812a0f1c176846d0a1228b65168432878f0254176846d08d2008c73d846703fe2d4427f850b0a12113400184e91d0638541e38df1118b190c3f987f919221fc21e3c4a51b1e362432e844d0376037c2d78a410a8a311c705820d0eca36943be8629078e13143948731115207ac0a888c51dc73b6c40084030f4d3b6e1fa83f70f4923164628ee30b8e3b6a1e3c7651dca131439487310e2623441e083c710022dac3d34ee58eca1314394873111521c4c0a888c507823b8e3de881315161f42770c213039e1de276ecc8b0fe13a0e04a846d08d2008c32e82ed0866021417a81ff16a239ec27f84670a1211342748e15094a0bec00a8e831db13b6e54e81e91d0d3b6613882529d93187c759c77d1d2b263c2624e839b1e362432e81bb0b5e15147058de30c3d385632e836f0bbe12e22d1c5a30961383638387aa9c031fbc76d82610ffd379e29884bd0a92282a6eac7fb104e2a4c3d74dc184ca22fa6c9c72b12352e6e1338af29257188c19c892b1a1d2bce0aa8e9495370f0446943698a6a292a17ac19705e90ce63fd86b30fb10bd60aa81a31bce005a0b0cad917363a0a04ac1ff02c218f404a842d06d20bd431b8d9706722bca16bc00704ce27ca04ac09503fe380454d8bfb15b20b5c23f80070046057c4e18dc104a5357641488171d621f6c59d87b085af02540b0863d1c022a6c56c8bfb03fe13a46c780071d66364c6c68d97088e11a423380231b12057c1298d1b148e1d9469a85110676357416b81ab0222373431f8dad0fb636060e78ab49a6b06dc76e4d139c2e3852338cd130ce2368a689c641104e342c47d882482c3360404a8d1302c22a6c56c81ff1a6a375423f80231386370675985d91d9205f46e082f69387194c4e14dd59a26058412e8eb3089a13a46c98d8f1db621046c8861f0b963adc4164d918ef60af46f64d198fb2205449887ae9a27058404a81ff1b22383468c8d129b232a6c5fd8ad91b22)) (q (ReplayFast.packedGroup 6 0x20242a9880c8b3b0f041fa8c8b0b3a181c3e484370de212bc5d684170f65167663b8c8b14a5166e32787f083f707ec32986330c6e38bc2cd850b0a1213a435d8f2b150e15142ce8e851425167661f8d79150e1d9452f8f5f0b8e34043f587e11d3a14d432241fb8ca618cc717859b0c6e1aec795859d0ade1514329876514be142c28484e91af23cec1548437017212dc1f88417142630fc7af85c71a021edc3f087cb03f61f7a680c1d30f9e29a44d74c3f9af21d9452f87e91a0220b2509cd790a8a36c461f8a130e693d7e6bc83c10d0a172439c86d5048628b2628c63318a218da680c8130fae14d40e98e668c733d3431c4c6d85fe31b267ac1d3158233d2628cd0118a133fe2168cff08692fde21f8bf69a93074c2f98261181209d46a44e13905e36b470988329ebb1f0c3e284bf0f7a1f141e08f029eb70e641b149c58ffa1f6c4e287c69eb320545a487ae9eaf209c06687ae9eab20a43fe8a930f61383e00f8e0e9ea709d45a44f518faa1af43cf4f4f873a0e647204f4d803e00742c1465b8cb62f3a678c67f19e210b2709c4bf1e0534061ce8d00923f297c75f8e12805300a448f843506d610c271ac9631c6a39ca7a5c35d11cd26f60d489bc9e9318dc0d48d449e8f0d744d94f458172030c0394f438c1a18445af853704c21ff27a0c82f0fd239f429b85f30c193cce6d68f330fb535be1ac8d6e9a9717cc6a54f3f86f210b279ec0b500453cee2ce856f096a3ce605c82a89e6f0dac21a4f359c5e008a5f8c42705092b460e9826317e11b6650b8424849309842f982bd0db23024124852f15a13c0e2fe8f029e67074c3934d23853e348a798c535109d3cbe40083c11e05166e23d8f1d1c5e166c2b78f2700453cae7178f2a9e5b0a9431a4f2b8c66166c2b78d449e4f11ec06180bf1e4e10d2794ca5f1d7e3042793c3330ac53c961508f2394d6001a0b0c35f02c13c8671788ba9e3f185c30785f31d393c7623d86328c730a6424086389e373a143f988f50fc53c6601e80069e2b1ff478a87ec9e2f057460148458bf2211278ac5f904ee097c0e88ba69e2702cc4144f11947230640034f0f880e0f9a786cb7f13653c2e22083b1095d3c2605988169e0f073c1098a8b06070c0c39a4ce599ca0214782c1a104a93c0e0e887129e031bec5ed4eff82aa094a77ec6cd03e90b9668d828b05c927d62fa89f49df707443f34ef99a36345277bc2630fd53bd63f088f50fe13bce1ac8bde99b3062c66c80229de30d7c212859703fd3bbe04284349c0b02340c5876b04b611f40b1802298172f7c4f983591a35156e1af8e0481fb03f42ad8c0a867f005c06e833e9ddb11041bd4b03816a024e04980e094231cfc15e89a51606224211fc77b047e2842775c049060e001a774c3b5002d3b9e3f485530fd53b9641988271512165276cc46d08610d4e13083529d9300ec0034e4f97063b240888e4e86670fbc19983e8974f1b6c3be82490c42053c5d34ec981d62e0a760cd1b1a6d2c062f686230c3e343c2a58ec6844f0834102822716013a861338e8f82ea094a741c36317f53a0604282709cb710ac720c2f1000d38e621f88049c5f11fc66f487981fe2a2c0e7887912f1386612d81ab10f938561af82f10a4a0e746a84e0b97be0594076835d0a4e069c2c346d78dae1882702c30705e137ce218842d010a0d5c00b4b03886e0d3c216418b811a21d4142818b04a928161428a04867f19fc19f4a11857a2842527c26713fa3b4216dc4af05b612c2502c2b504a90cfe25a833f096525be42480068d4b3724502467f88823902205c40b1abd165e6e484a08ac71c6c1f744a18aca31a2212c35d0ac614920d9c67f03650f1e1ad802286df0054352433b82fa09c204ac435011a05640aa8007062207fa047c09506ea128404741ff8046022c21a408f884a07fc0478b5118dd023e1e3809506ea0bec2878a4f05f20014001833b06de09b4212843703fe13a4637843508860ef4047801f003a02d46a8811b096e37cc31e85e70cc2396c105884112de30421e3c09506ea0bec2878a4f05f20dbc1368b03084a10dc0ff84e918de10d42218cab0116005c6c48e55088e0e840118155078e111c5238d8f0eca363472d8e2f1082191c39a84d101f206ac0d685969c07295455b4db18f7a204c40a87d101fe36c26e5c83506521fea65dcdb109aa0bfc4044b558976090a250c50305f5109604a8375149e10940ff84a116a20bec2878b54977f209c32887fa96ab112c6bd8011013e02945aa44a1812a0dd452784250c7a07fc6cb84430942363400b8c99036a32ea212c095084e0dd40ff8bbf084a119c23d8dcb0a061b7422580a504a9372e3a480949303377c3e3882f0fb603fc4c04d878f8e1fb43d8822115911d3e68d8256831b06344a14425884a07fc5a88bbf012a109c1ba843709d2112c008809f014a0bec287850316aa09547014425977e02541ba81ff084a290c17c82fb0896001428180111c9205a45e1874e97c70b942f382de884b2efc04a8425089a0dd421b84e919320bec73d85031cb6363c70a8e2f0ef52efe04a8375149f142417d4a2d8fc21eec40387cf138a1fc2264c1a3033e139a17ac553194d0bb6594876e812b0254176842d05ea02541768161000607fc27484c9145a2d447478481149e2efc008809317c6143c5aa8a471af6) (q (ReplayFast.packedGroup 6 0x3c24059880b1b0631e21e8c1730a1e01ec50985df07450cfe1ff83d10edd05ce03d84e91e4e05cc19f8cab05fa1b6c518cd01146218fc3e48f3b0fb91b6e25d8f5e867f05cc6ef89bb00f6241c6808f6b106e36b43e387db0976084c07f827d108a3bf20b9c07b0a223c9c209832b045205cc7878b25125e0c1c024804b0db505ce03d851106563c9c19f843702e50cfe114866108263c2c19f8011198e12cc21883ab1e7a0ef4148820682e7362403d832b04523c9c4838d0104c607447b58173148e384c3b486149ed7074425d80b30a6e1f2455c8afd95fa28ba0b9cd890cc214442098f0b067e36b43e384bb0b921d4c080876f15d618543d8852f01be12dc1d581729ed3241c75ec4bb016614dc75e4f61886210b438d8e1c9d473404651879894273d8471c8eb1120e284c41584bb134d28c670f87c90fba084c518432b9b1a3a8c68080b306553a8e75188369ecf205c63b880a92ff291c4bf4f658cc20b827b1c3790a853d866cb8907142620dc4068cc910313d7e3e388ad0fb53cee29b8ad09e6720645b787b29e57387c56487ee82e719840b981b51b920b9a0b9c6610a2238a451a80230a4e03640b982e89e4f01ec36e4edd86ae001a75cc1c705cd3ace420854710693a961d185e518a1222e1d185e50c6e31443198f2718be222a4bfce211b2e02cc4bf4e018f1a14dc4b38873135e1dc43f98deb8c9a30226ddcd790fda205c6d6880b1b061ec43ed85f313a23ccc3844d8b8cb6008a651c5370166203465187fe9a4b0d64220842c9a07340c3064d019b761fba595c7c70fb63ccc5954cf5902e20444008cb18a6e292a651cdeb12cd30fe6bd8eb1105230d47a14bed8ede263c054485b8cae18dc31982970532216a5d6c6570d41284e30c8f0901663ac44058d990ec5232e059879880f701ec3ca48c784420752396c831104a04b63208a0880f701ec39e812d0a1213a43968ee71c2e2ae425d88ca8e5b01ec39e812d0a12203425d87ef0a161f24274882b087e07441318063117e3ad43d9821310322b0c3ee43d18dfe0f42096c07b0e7a241c284872d1dce231c321812d12033b743f9412d8a123b9c09687e319161f82096c4bb0b96142c284812d120223ec3dd8f2f0f4a1afc0e88eb891f712ec6458a12825b12ec32e85cb0a1614242748a4d11f6322c0964b4b92022932463c50900f61cb4773873d120e231c3c484bb0b96142c2848b4b0f761fc479786bf13452d2e285826309762d2c5d3c7bd0fe608740e888be9697098c2748ab587ea0f0417f84bb0b9607444228d25156a1d4c39a852f16aa18745d34abf83a62d2a545c70f0eb1231e3c484bb0a123b9c2e588c71e5e1afc55f48c78cba142c27488c713762934545812d8f7a1f443d3840302592a2e25d85cb07ea245e1e08916949b1974284850b001e08d406f841700e612dc5f480c31d49231e25d850b1202231c509c7bd0f4e0744131891b844222fa463c4bb0b9613a41e088c6922f2c2447b48c783a2231a480c2290a12142c00780df082e01cc03a85a30076110c01748fb8f4a1eec40087cf006a0f040e980ff166a332a463c7130e521312438c0e7000d1cb628585090976086c32087c1100a1f9c645881107463bec2088263117e08843d5459d8fc61f843f38e9d0b391b7e1e087bc8db71b7c73043a39d660fa210dca090f1101ee2ec807a83f7374c2a9891680f714243c684e900f607ec1d18796825b09f410d812c874714d448d88730ee2088c3c941fb83f613a4526882b0e6210fc1ff88d107a105466c48151074620544138ebf0b3b114c3b143a38a6a154c39689af0ede3a14613881082a3362c4638a4c80f701ec0fd84e902a21fa4418882d0ff2190c1308eb682a301ec0fd850b0a1213a47738d890db61e5c6c4853502a21fcc40c87e31b860ae20a8c91b0e62054439488a90eca0fd417f83230afe0e8c2ce8e008db7202440687f10fc2181c29a82b98c8632c2056c4090f1d01ee0fd850b0a1213a47738d8900f602b440c8813102a370c48d8729115236c447d82290db502b63b28bad1b12297c0568765057220243f083c103a233d215cc22905fe1d941e083f514f60ae436dc0f9040902b66c4876514be2fb44808ca31516090c39a872b10e101ee0fd85091dce36242478a5f0a1613a420e8273187e0df450985451a0220643f187bd1026205429a891b0e5a1ca436d877d115218a407e807b015a36e2680c4e90a121d945d684e90a12142c0fd8ee7187e284c2a283af04e6297c284850b09d21e343b2859d1a0130fe6c48765187e204c40a8dc30a6a130439488a90dbe36c2773c409125e3ace1f3871b19fd30fe13983d30dbe2fb461f4cf58a6a2ad25f6c3d31b121d9452f8901194633d4545c7bb10121f843e783c117da2a2a67ac2430e721dfc645862099470f4c6c486071dce154c1e082ff0f8a33d43ec4a1383f6142427483af14263acc6c48801102a14d439687411026205429a8dc318f20bf465183a09d67102449783e7072a33fa6e1c8190aa62052509c7650a1213a45098bad905a201c29a83c107ea2352509c1fb14be0f4c6c483af04e61d94285850909d2284c5d68d01101a3acc3104d0187a636243b282430e6a1ce4395877f0c4229325d6c59d0f19284e1d787650a1213a41e0860707ea26b421b84b505a6370c29788d48c0f) (ReplayFast.packedGroup 6 0xe8c5d686571376230c3198f3b18422d7c3f3885b14ee297c6288bf70fc5308645683a31e76098c4de87691cea3c7c29b8eb0937b17cc32b863704e618cc15d8db900ee10d41cc89bc96e32dc43d0488b9376098c2f98d610a6e153a1d1cf3b115a222c42683a30822308462ac7e9104a1fe47bb87ac9843222c4568f3b109a0e8c2088d7b0f2610fc610876f1ce632c477a4c21887e263c37f8b6b174a1ec44b387a4911722b4461888b0f252ca659e875c91173cec6bd807b16521fa441787f91e82204c2f9876f03a22dc444586c30f5a201c6858e5296533cec6bd807b18aa17042f987ed16be3a743ef84eb1842292c5b8876f0fc21e845948d0b0f6d315625d8f3b1af601ec21f8ead0ede263c62a81d100b61fb262acd7b087e3ab43b787531b560f0462a8cf51a1630ea2b1c40d004602fc061856308693dee52f8f290c9e10fc7b84f73869e10d279dc8ad111215bc2a2873d0eca297c3298e2f0c6e230c01180bf01860a641538435086226ec1a7843706d63d6c17781251e763ca47b8864f04ca23e44134f718fbe1fec13188f89e771dbc3b887530e860f0444888149e272094789882a9d4b269c2e1899a9ac326ec3ed87b11ce6098c10a895a915b22b436e4af595ea1dba685c419001229266378c73069922b64568f7291d71b3c4754845908a1dea467c7f117261fea0fdcc9b03f522b64568d61041e08cc11482351bbe1cb475287e710561f5468588af04fa233c5244ea593763a9479d83e9164210c279dc3f1081a10fc79d4ea5887e3a926b0cf710f25335e1e084bb0d0a21cc2768b551ac213042a28cd69ee322b47bd8f710e593dee03d865f0bd61034218842d1ec21c6c1f7804b077a004c00880970522008c1ae8399071a15042d44f719b1201ec4568431087e197c2f58f7b13da241c7b887ef10322ae43d981d109762c245ed4f7180ee19043c489070cbe3dc40e8826312c6070c3b482e7057609cc1254f7b87e210644838f7b0fde2ae40e88f6c9ef704b42ce4f759eea1ffa657ccaf1d5922b645687890c7a28227bcc7b31eef07445b84f7596e21eca456c8ad1ee7326c10d4efd8d162e925b5c7f116d61e8a61dcead0ede1d4c1e08c3b0fe526be595882a915b10dc03d89af041e08cc11482350bc61cb477e83e705fa3dd47b98a090f6e22b43e54f758f8222b43ea4f738c821f243ee88ad897613bc4564efd93763a9477e87e6935f17ac7b381c30e5a0fc421b8f7307a610342088f750fde26bc3f34f7587e207441318f750dfa1f043d584bb12353dd60e88a091e7619043e482210f653dce21b87891ee31e4c50483f10c821f2425d8f6f89de23f27b6c4bb14e93dae41587c1104e1f542778f069ecf3d7c7b3844a9ebf0de47af4f67814a027c1744f5f86e216ca45fc263117d3cee79987ef135f190434989ae9e67282432082630f92117c4064efd90221eac1318b6e9d4b26ec7528dab117a1e82752ca090c82098c3ee87c904263cca396c72d0fd1399e500806a987f1f8c40887f3187e1e9a6dac3c10f1d31fe7b3882e938b084c45e491f8f8e1fb441787fd123e271263cc7f30f7a353c40a4c3f8ca22b4a5f6c04917292ec66ca8d0f1b5d2cae40687c900c61eca0d8c58b1b2a20343ff882b0f660e9406681b0951b3bec3e088111b6a209a4d7c4bb14121edc3f087e70f42018c2e389ac91fb2ae44d648b5901a282c415488b904a39f43258cc880f701ec3ca4333842608843cf417383a21e2203dc07b02e62fb445a888b0a1e0ccc206803307ce0d9431e86550cae26ec4a68efd0a6e307c3b7898f0d9e28bc3da87b90ba623aa45acbed02e601ec47e88b4923f233c4d148fd8a1e25346bc89bb09d223f429b84bb0a1e35e427485f31cce1ef456887d091fb12ec3f68a8d0be62cac32b8928916b2fb46bc817300f613a448f8c3f0a6e23f43f187e1116a2ec44d748fd9c0231e42a288fc987f205c7528c3f176315145d8491f97da35e40b9807b09d2195c31985451d4a14dc48f87e318fe1f8248fc4e900f605cc32b86330a8a3a9429b8637052e2fb46bc89bb0be6247c6c58399085a10dc746880104c6243e48789669d1b17cc25d83c11c271d4c4d5491f8cae18cc2a28ea50976216c48f88110c9633d248fc3c10ea61c9c3b78735123e192c7464bed82e601ec2748bad1c262fb45a8865504e618cc787850f10ab2a3429b8afd0f6e1f7c326885495fb14dc25d85f318aa17441e08f3b0c9a1ee40e88afc9e7714dc6268c1e951b12ec3f688171b5a1f1c3fe85f30ba207445464f0f854e0a942a28ea50a6e3c3c3f18f2f8fc23c9e2e88c7e9e1f15141318e010ba21fcc011864d0aee3adc40a4ea589761fb440b8dad101617cc2e88b5503a22b02709ce1306661034024804b07ce0c2c18383650046001c2f382a515a9384e75283a30bca18dc6308c5f1a892fb6709850f1af613a477e853717da1f9c74e87b70fbe2ca43b78c2097db14dc5f68c1e98ab074462a4efd9af61fb43e38eb10ffa3af610e8ac89c2735ec67a85d1187e14dc63c87e714961f8263cc5370976307c2f9876f0ed2263c4b38f2e987f1fb42f98c3e87a30f440598eb318f220321e8c8371016210463c417382e6143c03d84e907a23b9c6c48d83120e340455ac26303a23af440b88371016322c55a4d839b12291c70388411427)))) (q (q (ReplayFast.packedGroup 6 0xbf419880490cc2243c2f5820f045208cc5908431086e3cac7658a310f8e13bc36d40498746092c0c78cab08120fa402484a8866310241f48331195512a63f48d01066319541b2404984960e8c773879504960e8c6558307061610241f48033031e01ec254863d0caa1b2456188ad0092012c00380231cc204440cd81a10656052c73b83310cfe12c404984308d93377c3cc80b30a6e1f743ff8c0903a623ac3b744a984960e8c20483e9031e01ec2f58471041e22b46c6832b14062c8421884371115092e1d1824b0cc2063c03d86c90fd22d7c68087e30c6612a42a28f2e8d9301ec1d1824b121e063c2f986c9105e204c37e85371db621945d6826311ee3b2c345860e90cb1b241d1824b00f6243c43287d6921f198420b82350bd5219640987ad10ab074c131821503a91bf6330807b082612a42f58ecb106208a41198e1e8d9317cc1d1824b0cc2063c03d86c9045217ac2098bad1316362455a8d828d9312ec1d1824b0cc2063c03d8d790d92262c37e85eb046a26ec6dd8f6916a218cc14b82cf0726362a37ecd79097617cc330848f082e36ec0598537157e2d4431982971b160e64216843713763a34131890f0df91b266bc84bb0be60e8c1258661031e01ec20985eb041e26ec25489d1158912a633084130bd62d4432d8297059e0aee1d580228497063c1d1807b04961fa45af8d010fc61f7c5a886550c6615140d48f270fc2104c42a8f390fd2340432a85eb0966083c21b894d137609945b782370f41092e3ca824b031e0e8c15d898b095218f432a8ea28953063c2548d8d1d4512a61d18b511e1e18ca15dc4bb031e0e8c6bc88651af2092c0c783a300f60aec20b891e857735e425d85f31b7602cc2758abf0c661514700424b8be6063c1d1807b08261b24564882f0ff214dc326826118121dbc3b486c305762bf459786551062394c0e88e9b0012092c2548ab095fb193429b8c090eea19ec20987d71a92248c03b87c3046e00242f584a908612b261d18413031e12ec56484bb0746063c6bc8afd10cb18f432a8864895312a4640834c95fb35e436483a30826063c03d891f8bd608dc57e891e8d931b243ca4b2f8bd608b47294b0f83a608647a946c98746104c0c784bb0d922b2642a863d0caa3624432c86513a336b40598ab8915b08b419548658be6098c0e887530ede37b460f852f0a6e3c5441b4855831e0e8c03d85eb045a0cac5a8827310a91b2625d85f3031e35e443288170fe61b243e885370c9a074c6fa4865897622b41078d7909760f042f9826313761c4c43248ad9af20e8c209818f00f617ac31e8655078217cc4dd87530ede307c29b88370ffa1ec423287da831f0e8c32e88ad041e063c1148c87046608d477389bb137a22fc3f18dab0f6e1e843f08edb119126f64098edb159122fe25d89bd100222fc3de49bd897617cc34f8d7907821c4c39480fa831f22b41d1865d00f6063c20483e91dce0edc463c673096e12bc04f80b701c1063e1d188ad00f6063c116822f118e1f8c6d587b70f420fdc46487e1082626f42c448c7915a063c117822d04c6274440987c30f5a074446349d1915a063c131822f045a0e8c107807b097627444de8589161e3b6c5d349d1915a063c1f8822f041e2c3a0c7c3a3115a083c03d8b2f0fd236ac3ef87cb0976063c20b82370ce626ec3db8dc10fc1063e3f187e90cba01ec3d089d10fc2104c1db8589096e2d444448e2f0172063a4e8c3f705fe2744610c7090dee23da597c795074622b467a8b2f0f1d2e9e5d38800965f12ec2f98d790cba01ec1e08b2f046e26ec39386cd0e6a19cc51683f519ad19ce32e83b70ce612bc0348c82965f12ec2f98d79041e197403d8d610b123b6c6588c208b1319741db84b7095e027c33f80e1003e007459785b30b6214ec2c44d618be619745a888890ade0aa413189bb017212cc25b8437076e2dbc76d8c2099eb35e41d188ad00f61e3c32e83f1082617cc20b8c210976083c67a8cb1957e29546584cf5841e19745a88273196326ec1e084bb0e4e1b3439a8b4919ae1f3a456c8ad0f112b263d68813100e1f0c1e088c984422322563c26303a217cc1f88ac9158e206447d86fc958f12ec1e087130e4e1afc39a8aeb19ae1eea456c3a300f619742f58409115a2b1c6c484170826003424781d104c612b465887c30f5a231c4094cb184c607442f983f109762b2448b86fd18a3246c3de491783a217cc48b44ad8386052c0a680e71a2203d4174817f095930863cf81d315912b1e32e8b511c5e1aea456c3a3158e22b255fcab9101a20643d987dd05fe2afa563c07b0cba17ac20b840908260fc44de8d890f2a07442f984bb161e2b2410f87f3158e1fc2564c4bb0f4a1e9c563c3c115832b0466b49bd8cba3c845a848ad874601ec32e85eb082e0fc44dd8ac711571e1c42dc211042a1e8a1d1c8ad0746195c3198545175a3cec42d820f046625344de88ab0c9614dc4128ac90fa922ae41787db0f8e12ec2e988af09de22ac4a249bd929a26f47588e7d087e373429b8ac995a21f024decac91299216e79d8c2119623cec03d88ad0746195c2f58c51083217cc13189bd0e521da442d88251052259c4024c519e7630846288cb18fda192c3f34c519e7622b41d18bad137617cc13189bd0ed21afc42d87d518461eaa42dc43f10b6291c30a4c21915a) (ReplayFast.packedGroup 6 0x12b45db41d98f1e36244228d8d03b2105c31e83c103a2098c2f98c9100461c4c35f8add0c861fc428483d7140617ac29787b91853083c3bc4add8ffe20344d18a030f9107666c6863d0782074413185f319221c4c35f8add0c861fc420981d9041e2d9a56ec7ff160a1eca422c3c103a236242f987590e261c9c38787690ef62a6c60f80230a5e2b741eb88450a6e20da1ebc65d0a120edc1eb4add8fe22b744064b4f837230ea080c101139312ec3ca488b8cbe08cc0e18a230916031c50742bf8b6206464e485aa82031e5402481910f1e040415f888b0fda1f9c3f7854b07e60f0474e8c2894f328bc3e3488b82020afc6cb8a088203230c32b848108fe0afc22681010fc61fb43f3802307e60a5c31a819d0af2222c11a82e701961fac3f38a5f1d3a192c299805f0c19222e32b82970c6a15e43d087eb0fce297c74e864b0a662f6c2cec68b0c19040615f847f0902195c2268101046a167401182970c6a06742bc82e104ba20542fe88171d0a14cc30a876f131e267a2cec3c103a2195c2ce8829004617cc14b87270c6a1c242bc8a9b100a280c546459d8782074432b82630be610fc38987690c2a008c523859b852e316a080c48108fe11346be81d10cae04044088e85102e008c131864b052e258c57886350ede032c0ce86c314f20b9a080c3c103a2098c2f987270b921c240808a9d0066166c3d580230e0e2bac3ea8b4f0f81166e0e883c10be61c4c37d843f18a62f6c32587b0857f197c15f8d891c5e30da15fc44d0b361f8c6d587e71d3a32bc3f789070c820afc3d08dc50b390afe1f986bd16761bec3e586a303d608a41f682bf1539166e226888b195e37145438db5078207442f9859b12720bfc40686411009371611a841916d1222e657888b1b6b20640968810911707441e08db5105617e4131888a9b6b0f040e8843f0be6314c38986410df635ce5ed87b2995f11fc61bc48100460a5c61641918322230c6c44c2d8ca615bc31a4aa5883200242878a6f0916031405d89fa908b2114552486d90e603ea0fdc21f0f3d064602481fb10da35ec74e87df04ca1fb45af8e7509d606443b7486d83f617cc0e88d7b185a21b46d683c11d0a14dc657486d8be60744629871310521da43ae41fb8f1211340e885f303f6326c43683c10ea6314c3be87f715ba20aa436ce851032325c3f9459b8be607441e08c5310da24e20fdc1fb0be60744226847f0902194c6da8ddb07821c4c39386fb0d7e1c2454d8d731b8a166c2848419186e17aa2cdc59b100935ce13181d1160a35cc5ed4db58ca6158431a8db50be607443898c530ed21afc3fb80231aea268c0cd852f0f8230ee28585aa83f717cc0e88c3b03f6326c7944c3b889a30ea6e2c7ab0c9e1e8a61dc6530be6074461d8ddb07821c4c39387690d7e37143848f7b15361fdc40289a314061f026edc8110c9e1fca6e2c26303a21da435f8f7b0f562c143fb4c3b8ca617cc0e88f290ede1da436187530782205474288110fe614d461d89a314963d74501880085bb0b742d9423f8a6608fa6e0ca5f1ee1040e11d8102992313b46484b5396a603d2097c405025d21960e7886497db00045f64d4d8c9a353269ec2a51a7932760638c9c96ab13b45aa40fd8b9603f242cc4f310b135862c58d60992b15c478e8bb5047a18cc2428c949b7715c432a863308d611d431a80c7192b0d442738023034214b46e4836d19e50cf6320833c8bef17dc64a4c0d8d822c5211fc5fd047d2d063208c0c8d5b173c35643f987f22d02256c663095924ae30c892a99b3023466c41038c9e040a02ec5d500b90d4e2f983529b6335e46d84b0b83a22c2a6dccd8f1bf5362e52f8ea89823297c60848f3844223ca5a9c9ff16a51bce32086f2825f19440974a4d949a243a65dc5d1197521e610e88789a9b17bc7624af385162bca115c01d0455325e3218c969a7b15f469e4975878225d264ec01d1a9914862908c9c990f197c64342d588e20b52430c16510c111962ea8464929717444a54b558ba22d524a2c5d3128903f627780fc90b3174c42c4ce3818e338a464c4031191090e2e8824295271004549484d88e22132612c1d1184927d62e589f495370fd454d4d838af23c9232dc4770cb535862658eb29a03388c43a4cf59c5a301a66bc3c31a8d315e1db8c569507173c5414cd1822e2aca659c23b1c0532c6159885a8663119c1984c838c323712640c39b1bb5274e30c89d297af06045eb4c5383a210fc2f98b3d12c530261188c52974f2cf475641878bf2061a5cecb9d100a1fc456987a495832b043f64b2f904a20bc4168ab1100d2bf61f48cb307dd2ba674587d6959310341f48eeb07cd2b163fb87fb15621fc2560c7fd04ef09dc6d741b1836220da55fc7b315a61ffa55ac7b11016018c3e34ab18a62282a518cf6b104925362d98a21077119d63ea86750f3d247e31986371c5e15bc2b148eb91d613d427887c691d7202c27987ba918f1ffc3f78f79105522b6623814a9117172408081dc90cb085457446fd8832334236dc8530fa91b2620b8672812712d4049842e8ce708dc2f545898dee23620fdc76f0ed21a8c0fd8ab9106a12fc3a944b19c1e18ea254c09f01910e8e3718b0e849719741db88c70bd5063e1fa83c10ba212ec560407b8cba104c2f586730b1101261d1807b031e092c655840907d2)) (q (ReplayFast.packedGroup 6 0x81c01980a7030a363c1f9843f1bf6294c322880d1b8a2ecc69b825d0ed906163c980a90d66029c2c58d890a2606140f1824107e610fc25d8af7097610fc1f983c10cbe114c32087630f1a371428483010a8a2d040e08d6b002609a42c18d148483197c0e1850b0466222c7b38cbf10be10c429d808b0b2e008a0f1c825106239f43eb83c107e617b432081cf0d6a1b34384871f0ef62abc120875b08ae0fb40f18a150ab92bde7b787c88c732cb4384458384e62bda180c5ed0eb61df437f8753039e3d420c2c6b301520a2411482051df2004c00a85391de635ac5c18d170a16222c5ad40a78d6602a411d8b991bea195c14786370c7218d4226847f0a8a311c2c18ddb030a068c6bc8a470782029c4128829104e1f5479380af039e20143e08afb14061c246be8e0c814f291c6bc8657051e18d42a28637089a1d9415983c11c02094c21f825d014e192c3ed8d5d18fe20cc0e78a0315f61f1c39a84ef1289029e21f83f30782185c3b787730dfe1a3c3928bdb153a0f6424b80a70602006a700c82f105a1f5c32585ef039e2fda6facb991b123c4c6cb8d8f1be92e660548b9911971e6c46587949bf70fcc6108aae9beb0fcc21f88d90df61bfc351876f0c1a38442298ed695ef17b421f845315ee188a4e2c1cf1389376e1148c2a9b6b1ebc59d87d89b4f37cc00344f389e620c2344c3c10d11360e12e89549103150c7b1888092af0d7c4ab8e151cf639246374859833e0512399c1af0eed13ce3ff8837106a1f743e48e111ac213cc42c8733126932be14281689923300c0034be19aca01c2588c08504b52ab60e7875290db2c4451746b38d661e4c3c787990f2a13ac556886d0e012e665cc887b18ca008c5becbe1011a2df2632c01d0902022c0c58ec3000e30de1af81fe97c315e40b18d8306be14b25ccc47f17320d742bb8dfd086a0dbc7b182510a512b2e7618006950b073c59e484986de3d8a3abca19050a319c0154703840e319410646e18c46187c139854514d51ace0548c371b12326c38180210dc211341cf88490eae3a1440988110fe60ca42f6876f0ed21bfc3518ba50d66188c4fa87a70fa209cc40a822f040a29ac212811b0a5e2a9452588008eaf30dc370870310920e5c2268c9b1b1202a43ab86d9084a021429784331452095413989198bda2b2c6ba47579b1e326c648878b04ca32bc41389f50b1e1d5a424c44d193620c440c882b157210fc25d87631c86203455287c909de3ad2370c703186e326c0548c6f0dc232fc48c8a851d0a204c40887f3102a0ca46e185350ede1da44478a4b131e1bfc351834f100228bc5d28be1086a21243de87a704e602346d38006950b30dc38180a9197e24643708d8f150a324641287f9105a099429a876c950b1e2c1e08ebf065232443b78a871509324664d80a91b1e31bc194876f0ed21bfc3518bdb1cae09cc0c58caf192225bc3d58da7846e306248cc81912321ffa65fc35d1dde1b6248cc265123220aa370c7030042007c61b8c9b1b1202a41578a05010a1b643b286e118a7363c4158ab90fba294c21f8885839e2f72381cc3701521c0c2458a431432030406280c71452096c142843304e2004c050802b11091c0e61b80a918761c0c62980230536316c5028d7f1923324474288130fe620543de83290a6a13bc1764c91997e209464887f8997f363c64d8cbe82a313b40a84cbf995e1fdc41387c104ca14d427782ed0c1d32be3c58c91887e2b741944c539876206441580230ffe316c13289199b1e294c3b64703815230ec61b87030046316c370cd8f193636243708e85102620443f987d1138e370c13c89188dc30f043708c5298b7165c29d8a1710be28a46724c538bda326c6c487650e261da46ba85351d7e372a381cc37103220ac6c287ff0fba10fc13281cf04221c0a628cc5114950276072809d19c91de63ff87dd0422073c13288310f9237843bc8c518a5e165a61dc01d011610c421a836b14520dbc225825901463364442c88506c600140b44c37815230a64e186531c5e32fc32989c31b4e18da5e5c41717d12ef60a6814903320482596c6f7155916262c4870895bb1dbc37f8aac927b1c1c49e8b0e93a314bc2d548fb854a30b245fc5650b5502a64e480a88ce708cc28785ea815302a43ca42dd8a1619ca054c0a90f1104062098b2c81530124054810083b321142848adc815311b4234846b089a07640e88d890be60b7445f8ac707821d643878a9b0152274440540a98be6074456383c10e261ca413184130152198448788fb0bd52b1e40c863f102d274631f880c91f708cc1148de50c7e2ef245fc1d91b12211445f850b0a1217cc13181d113a2206447d880093a30f0464887130f4a1eec35f8aea917f2b74006866103a2362424784ad158e17ac1078229117d0b76236846908d611346c482dd13a12ef655c88ef1c8927462f981d113a21c4c3b486cb183d0b760ec8d89108a0b7256ec413076e2edc48bc00b17cd2116330890f01be08d420b8dc50a16003c5f4807500e600ec011802f03760a445de42dd84c6074416e850b0a1221143d387bd12362002422cedb122d0b7613181d105ba008c3d38845100200342568c50908b104c1eb8bb716d214bc61487bc85bb17cc33081d10782063c389876912c6307c21b852f0f1a198420983b717960b745b444ad8466) (q (ReplayFast.packedGroup 6 0x29ee2f683290ed21a8c311802304e612824a4cc5b12911916322878a90a303d45de46458c4e1e0a0e6c047014e08b44c481cd1936199c4a48645104a1fe43d6882d1dfa341a322c0a7008e08b44c486671292326c0e686450f56201420188508c8b050c3224a738cce08b426683ef15fa081c0838435053a0d440468dfe929332fc467cc3b0045214640288271d7e2e4a333c22d13122942322cc9b0c8a10fc46746459936090621f82410c4f3bf419442418f4a2e4c3d741cd845a0902097c12f1d8e188a0c3c3e707d206141858b2c82870ffc20087a482770f9c1f4871b027504be4fa8338808f061c09780471b2a21440978047009211346ef8d95028623aa0c3c12f1bbe011c024844d1b2a029c0c3840d137625245d88a7b0c4e1df434c86c30d9e1cdc53981cd041e19944fb41cd9376073433382fd07d600cc32281f715063a6253dc7ef156e2afc4154a738fce1fdc3d5825f1609189e73c8a731cca189a4a4c6651405061e0238049089a04bc6ef8d951e26061c3f78831194620da24dcb9d0fc10cde24d87fa839b07343fc432b9052201457c8826830f050c3ef87f90ffa1fc452a83ff030d050e3c48a730efa1b0c12f89490f0d04be02380a70cca050c09783370656315219bc40d008608bc54483eb066e17aa097c0a714f610440a18047009211340974a7b8286003c0238049089a029c544812e828719940538047009211f423c8d95045a29ec011897f02160824021800d040a06840cd81a91b9214b40a1817f08562202544c043045e2fb46d9498194121f9a475ca090fbd04be09787ef10560744595412f9b2a2b0450487e70fbe1f843db812f0f41073674d87ad15a61fa2023cd95014e011c0e6840d12fd1b46475882f0f8613f440345839bbe363c4c0843f0b05088e3fb88291a9a209a0e6c0471b2a029c0e68a471e262a24368844d044613ca596cb21158b10d461e843095133654023897f1e26073433280a7140629642268a89155f1f74549c1cf1ee92a26523822294b30fa4592802914b107360238d8f0cca111c6ca80a71e2625fc53d8301039a11344ab8a47108210fc613876f0ed21bfc3518c850b96187a0e6c3e707d22b24185804b050e008c0af811104a607340d54a7b845a27da4bfc7651b7225fc4208b2e8937209c7ab8a8909352856416883310da1f120e6c1790399262614d8c6a8da3377c368895790621ffc41b87c9106a35846a746d190821ccc36887f90f721fec5368f068e671f643e687db1a9e1ed2368c27907ce0fa417e80330e66210436886cf0e721df463d89891059238e56287fc8e67084447146458f9a1f54549879e8b07250c71d88068abb1f643e687db0e661ed20c2c3e707d20bbc09dcb210869011e09d8f13047636540538047081a160c5578007030a366c2ae844d08f211f411180230a5e29ea2aec58307d22c9452c804100460cf4424842d0a4210c219ece0b0d4a06c60be80f6830b029c206855d10922cb41f48b25085a10c4025833c808f04ec7898d95014e19144ab8047000e178c0d8847908fa008c53d852f109206141438e608363029c3598e0b036203dc1b78f608d672124218842d01160d7419ec521004506c60b28e4f17be149c102835d0352161a023c0a712ae04ec789843f04763654702808d0ed60c6c1438ddf1b36011c22681b11602099419e4047814e02343b58f61008e2852322c13b1e2636540538aaf0d6619142978849030a2bdc596c47908fa3a9c57dc17f01ed2bde1f3871b0859061611d8d9b030a3d82557c957014d06162268222827719940538185081a280c4fb822d12ae160c003816514b211e423e8023020a39dc0768a7b0a860dcc1bb813a94f7372476f4a5987d22c9461d804c8b073814046876b0b0602343b588751876285651488490d4a008a0d8cddf0bda255458041859e2610fc6ca80a7030a00344ab8a1514b20fc42f185df14f62abc29788491ec2113411181b0955f05940008e0b17be149c438835d0b0e2a860ce814a94f73c44083829b1a5d296600080a70c8a212453d8f6108f211f418d8a5894f705941168f11020e0a1c73b847910bd285600386b31c0a02343b585e30bbe0a1c5de89ff1a22300a4abc35f12ae2124603843314a202140b1852d03521db6129875b830209c2359c0071c0a02343b5831b07ce160e23e802302c6372460183d5830222020c2cf131b2a029c20882370b0606141ea86450a5e21247b0844d044620c4525880c8447377c11187690d462c02322c16517be149c1ae871b0b0e06a476f83e687ab010c1ea458386be255c4248c0708662b645288a01013a01bc1f2891506ee0bea120c2411585157605389570aba05947058bdf0a4e03dc1ae858702fa1a922aec0071592294414d8e0486032b0c1178241951e11e414341e386a208220c2c007007a02341f5876b0635029e053878e82a32c2435e40a7814e02a461486b3015236240c287651b1e05444128831105a39f43208535184e2fdc3b781cf0dfe1f5c6fd8aa1051229ea0a8c1850d66029c0a887930782363c3b28d8907e610fc0f187dd14a6073c3228713101a1bec6e28d7283c710fc1e084530ec61e346e283010aa636d20a8c0a90d66029c0c2824103c605444024241851208a410382051b8a2ecc502825b050a290c4b041e3878202a435982890452) (ReplayFast.packedGroup 6 0x20b43208eb686031d946c78ddf1bd22a24560876f0e6e134c2bf80ff0f8906163498025839a011c0538301081a0cf46e2858707d22c940c28b21004a2814000828d00990cf605383010a9a011c19e847908fa0ea4011828b02c631a477c8c47002a0d6407b852b1b3e0ddc2ad8006867b10341f383e906160c1c01281651ad2008c145833d18d23a841f1c0f714cd009600380251c0a0a2c66c43018a9a073402380a707c60c042c3c47908fa008c14584a0875311f423c86b31c090c060538f6106de0ea4180800502ca32fc07b831b01da387408f82b512310c0618085391de2001a1f1c1cd008e029c41e83e28603029c1808f608a9b029c0238233039a161c23c847d0ef221c4206850f16d2111c011828b036e153442c815f020a386242cc985011a0a1412d80f510b11536004854d181121c61198693176e070c2858411001a052c0a683510046067c0828d1104a51de6053858708fa11e42268047046607343bc840d13ee2da431e8f1300460a2c0b18c6904a63be42a2825d06b23544297843f0c2e1dbc4c788711062330c3eb48719182016c41b4779814e161c23e8479008e08cc0e6883d176e070c2858779082200340a5814d06a23814438483d88fa11e42268d971e26008c467828b18d222d476f4587814e011c11981cd11d63d842c3883c91d7029c0238233039a10342878b2516d20fa46858b21140a1d5614686b38516008a2c3c0a7008e08cc0e68f610eaa0f8e02383e30d6605945ef8c0b0a4e0d741458586919f365c78980230516058c702800706be215c29688b58a5e151445a88310fae39f466148b59b2e10fc4608837097622d2460ccc31cd920f634987558cbe070c2858f668d27365c4bf460b803e007404581ff02d20dac3a743e3814e31bc0e680471ec2212470a80070753381404688c08603112c17ac08515ae10d20e6c0470512029c1148593009628e41028a8f039a11e41f28023188e39840cc819f18d2094c12d8d1b085627b417882e705e618f432f897e839b011c14481cd0452081407c80a70b26012c5478a0513da0bd46c787650602182c31e8d9705ce0b8c0dd825d1a36008c1aa83a9085a10dc1f188250c8220c21f1c63d0cce1cd41f185bb0b9626ba333c72b057a185452986411495182e0e68047051208a40538a8f0b26012c180820505ea363c50289ed12fe197c171825d15121dbc4c784f58d3e368a1f1c4f507c60e842a2869309a113d62f583e709d220f2180c40d15922c9456a802285eb3be400a835910be0de45ef8b82839b029c02382290b26012c1448a390cce262460c8023000e0d6c1888435085a0214225837106ea0de41d08915088e197c0e1850b0b65011e05380470092113464d82f5039a10445048ebb120e1f7c45887ca85eb326c0538047009211f423c81e3118e23ac4c0850d14121e820f1c043045e078a120c1b90216052a0f1c1e3151d073664d88c711da1e4c52b877b057a10fc7574047808e029c0e68c9b0602377c120844d08f211f41b482f51b1e28c4097858f12910bd623e8479089a1de42f682f5087e29ec27a87cd0f72001c0e7821311be1b82120c3011936029c120840d039a011c46783e71b1e28c417e8de112921dbc39b860b0ff21f343dc87fb01fe1d52305c76f131e22c43eb87b513de1f62180cc9b008e0904053840d039a0c045418d8f1526113430588310ffe1f2441a826514e5182e4fa8a891aea099430589a50ff527d63b787690dfe1a8c64289f5104e1ebc5d287fa952710345648b2518760a1c75389ff193e03da541c87914a2233a539c4ef1d6d29662c78a88929310fc55f49199e0a09623bcc35f14a215945c044f58bda3814011827302c6188c6c18c028483073402380a7193609043bc8d8f146237a4569841109e91de66ef8c9b1292113423c847d15060da63bc80228483326c0e68047014e0c0448c8d8f1bd209041b487f884830994544876f131e1bfc642824114971f0441389ef8a6a28ba120c14304812466053894914a221e614d84a08c4f16cc2d4819d038913d60e68063084a10fc31387ad0f4a1e743d784f510f1018e3e687f10f461ee40e780628a1b10fc31342f58bda1fdc71587d4839b011c05381cd05ea20ac48c872f0fba292c549847908fa143248cc2f51056029c02381cd0e5e27bc55742f5814e011c0e6840d12321cbc64d8d8f1bbe292c226847908fa143417a87928a1b103411b8009004606e404e850d13f601d40cf803d1ae200ba525c40d14b22c941f383e9046e30ec183803d0046001c0dc81050a190bd621f8a4b0ff20bd43fd4a4b9162109248cc0a7008e07342068c9b0e5e377c467844d08f211f401184a10b2e09cc48c49ef881a08dc4f788cf98b62c9446749ef88f211f401184a103720d44286472f881a08b43338a7313122c943974985800e01344f74425887e189c3cf41cd808e0734415883119362034525852f1bd2029c4a48597084a2612544cebf0c21191670e8434839b07346ef80471936029c5448d8f0c8a1044569cad30ff222c43eb4ad3958222c41b4c7f70fe20da43fd48b1839e099413c821111621ab2560c7d50f9e29a452546458f263afc3224abf9a0e372a544c0a71292113423c847d15072a0c3fc8e7d14f52a0e54187f70faa008c13c8597123314bc48c4a83887e29ec3f88c510045)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b2c1fb83c10d0d2b066cd8abf86e61cb457a89a0827f142409f80230b6216cc0d1876d93061db2476cb7f11da0aba279c509027e008c2b285b087533634279432788820d6474b8b7f064e0aba0b0cbfb02c23672185c2af08da022c18583a919e12abe6e48e51055e19fc236885e952720643ff87dd0f6609944324a838ab61dec15e8dcb134225f45bb4a7b902a2ccc3d74a73948e210452c486d90da1f2252cc5ed0c421dec15e8a0704ca158a182c3ab060a0f1c72e4a538fe61f343d183c11719293623682b49497062c0108667000e28c66cf8a1381e22846588833a937b1d9450889bd1b461ca445482431b61154e2a989bc860720c440c880d05fe0c0a508c8070f9e202478387ba93ef293423688b4895b197428584ad0d9200324faceb70f2d27be2f686230b1e281a4f4cde3025d27465d9825a935f1fe43dc87fb1e0e1f324c2ce1711f923e647c8dca8c0f201c40087f10c0e202465d864314221cd24c0ccd9000d117e418880d0ffe1f743e482650422073c22f48cf919e105c257497f920209944bcc7f90fe63c9c3f849018e42190c48087f88e4317b43904975838a05bc0bc825291cb0ebc51084af0cfe2f5c747418f8f0e1e3c0e785ed11ca1fe40c787f092cf05fc07a495f8cfe37ca4a4c3c10e4e1b344bc81f9006a1e8a49dc815111e1fca496c75b1dfd247e00e80210346311c12d8253028e021419d48ed833616c2475c8190fba24c43d948e592ea1e0a467c4b5160610c2460c87502be05546d341b5836a0b92288c661121e08d406f841717d20506288814105cd22fe1198e68916b08d406f8bca915b20c440c8ab91c2e203441b88d317de259a428c2d51b1a362458083730bda1df43bd83c1057a073c3a984bb0ff21d7441743e387c63b5a077c00d05aa0c6c2238d8f1b12221c27488511a36005c57981bd078e0534077800690a300541aa885100460a2c0af8d34910f0dcc1e08765148e3602438c3c10fa1218621b84410cfe346c41e828d0516008c2c1c2731b1239447a3852f0a8a31fc2c1863f10b317b436b483d8cfe3c5c4f9858686e73c2440942db90ea301c0038165004a362477c8c0b0a7e27cc1b9852f0a8a097416d8583082e1cb441e876f140e210e5098eca907b1b0c3bcc1cf18451cb63d680b30f611b7643a842d1d22217c2c3802310c21a940be8e0a8d2719fc42f466786be301c33f8bd71ca9161e003835f180e110417d89b3122a3d3c18f458390622064793880c8ac739ac3fc455b908218822a6c8410c420f8e3be877b0e6e0af4443884a875339440ae8bd704b10c6e418898b1c0d0c2e045843085ab1f7473687d6856b029c045818b1595029e00e801f186d011e045829d050a19fc76c4025814e009423d80491686011c0e68653123e24b431b4291851e18da023c47b05aa0a442ed8f1d0c6e0a8414f889f008e158a148c01f10ee0a8c6328f4c839b007c61d404787321912012c0a7008e0094024844d08f211f4148840d0dba197c6e28509039a2edc39682b506161fbc3e487dd00462b440dd852f117e294a185c72d0c821f9c51887d50f82008c2b28ad10376274215ac72d00463aec50481bb13023a743db87cb0f4213bc78384010fd615945a04291814e0094024847d08f2011c14881cd056a1cb410d89bb06161fbc41587c90fba084c799430b937619043f387d50f822014131821308bd0ad632f8233176e070c2858411057e003445641cd8cbe08a40f181cc8523009436e41cd804606ae0dd829113d1061600980110a8504760d3852c804b011c05381cd0a9a009408e840d030a113423c847d0356197c6e2850900160ad44c2802302be0a2c0dd82531a36099c1f18958856b11f423c8003011a008c1a4891907ca24ea0d5ca311b1e377c11d8d97148e10fc6cd8ecd184d0616053811d081a00946c7854d039a377c11d8047030e0f9c1f48dc500820bf418583070052008c6cb8765148e001c145815f04a6097413380f71b3e03e46cd860f10821dbc4c7873709ae20bc3e1846310590476012854d039a011c053800f030a113423c847d056a197c5188583023a0c6c0018a51051606ec1d481ab057e177c2f08af305ce346c134824f01c60d5c017807108660f946b643a99bbe15140d1825304ba161c1d4431b8636156c003458394620ad4011828b0376057c129825d04ce03dc53382bf09d2160c2c3c64110621f243ee8a531dc1160e3b28d8f151215fe74a876e8ab7197c046802312320a2c0dd826904b6068c15f85df0bc20fac173803d01c50ea66c78de90603296430f42b59b1e377c6cb86d11c423b5c3be877f0f021cdc4bd87251c36160c6bb41858a9a073402380a71ec20dbc07b82b500020614146828b023e03b4128843515fa1c6c026841107cd061615a8005004a15340e68047030a197c0538f61140a021470e844b05fa0c6c1ce838f06f216a42748a3106061904180882d1a0e0cf64218da286071f243ee88e50426073c1814301946237a43cb8d0712be15fa15ac0a7039a3d841b78025008e0c04146828b004605a415a8007078e0c4432242b5811a0ad46014301804a15340e68a31008e061432f80a71ec20dbc21b818b0c16281400380851c3a112c17e831106f20dc401181bb1ebe16bc27485e10a8a2bcc12e833d0eca363c6ef84cf0602199c39a433d9062) (ReplayFast.packedGroup 6 0x363c3b28a4706360dcc42083c10ea61df4421855a8223218436e40ef804a011c2568233020e1984502818b0116021428880ef1a36005c0de8f6481df11041f180ef0859041e0128661051208a42c98205022232641148289004a1984182810701be10547858d1b05c504460cf819904b60b9c06f8bb2820f08a414480250cc228141828a01121e037c20b8b4b028201d2023c02502ae1974023846908da044408384130a120edc2f58be711da04fc11c806902022fc433f413f8a1223b4279813e820f0444012804708da11a422681571b12041c64c869f06d223142f689e90942165c139852f142e27bc12e8ce4820f0444012804708da11a422681570cba142c161800d004606e40b0810711da359c5bf83b5028e2d3c0bf8540820f06e4285891f020e260c5a74161894209cc0c78a9282230094023846902ae197408884130a120edc2f587e517cd0446012804708d211b403d844d02ae326434f8879053604444188819101a20d454d8d930e11044634f8d8f118a1a7c6c4878d1b4a1df430f8111041e08bc2a986708223081407c830a80f70604011404782ae00940b0807b008e044434f8de1135e190c13289f48223011c012815700f6058432e8d890a160b0c006811104e62a4c18f8437088619fc0df831d0a8a16ac0bf875b02ea051c12c808b1acd0c7e161850b0cba10c40458b03055e359c25981b919690446161850b0cba281404580851606041c01183af119e12dc33f85e3037e05340bf8a20820f06e448f85ab12b224b42a04047804a055c03d81610eca041c34f8047022209cc1938437063e2612193c3af004219742168cc7073234c218fc69f1b120c746d2876f065237446e5431d92fe240429a82650ff504460ab802500f6011c1d781070d3e05843b2865d119e10dc4c2802502ae01ec0238107004225d418e820702c228146c78110863b19742f085e311c9044634f8bb3045e081407c831c80f7142403d4047804a011c011829b031628140ab865d063e0c9c1828b031766178c25b84b3041a0ed4214811105f63902193c1070d3e0584012804700460a6c3b2822f15aa2e54102803301f20c9c41888191572385c5cf880c864f1a7c6c7831d8c0e0c2e34f87651b1236943b78da30e5222a418587f9105a190c798430b8bae134417f8dc2820f009402381570cba142c0c082c300f6008c1d7830b011a2c0c5d984b5099a110433f810705f606fc7a785b0861710c421a867f037e19e2182ca0504572ecc103416182ae36240128cbf02c21a4c0ae853b1caa215c2cb852704da0c842a28c5704560b0c22f802301160ad4218825904e610dc12e89008587197428586c8845732fc0118d8901160ad4678843104e6057429d843704b2149c549825d0a8a24020b0c02510f2011c01141579b1200940ab844d08d211b401181610586060416a81cf04561e6a161ca471b1e36344ab8ed70ef60af44278562830308b44c4416188da11a401182c302c605841938aaf16fe06020b0c25304b60214213842b0eb605820abcd890616363c3b2815705aa073c1158ab9106e2ca43ff422b8eca363c6c68d8906e60f043a98dd70efa156a0abc30b088e055c6c68d89004a011c115827305360a1c182831d14e6255a18ec025050e0eac209850f063a023412884eb000e0e54083842d1cee19fa18ec431086a1bd41ca834284570094023830b088e055c502818b04560c72275c3ab082639741368429198e0d0a18ecd8d12ae363c5238765063a10dc306876f131e191c4cf8a78863b2104523842d069e158c4478a14845708b46bf822b18320c14003430b804a0c741f183f506162abc0d481818a8606044d984d78a4224621fac3e3140a062c0428d150cce1d6c19d8e0b000d0f8e00a844110bd0d6e00482371b650c760128157082636346c48047063a09cc14383ab1d220d7421b84410cfe26cc7288545113e14bc1ad8a59106220dc43687fe86b73634287834b00122afc4188819106e1ffc3d984eb09762ffc132821f0b822dba18ec025008e055c502808514020c741ad8e9106ba110433f8d150eb639521adc02302c631a41298c4714950c76209850f045a35fc2f582071d2212ac37e8bb282af36346c4802502ae1134234846d115a008c2f688510586291c1f142c3853631a40b18c4700b20834102822f1481055e6c68d8902ae111c18d8d8f0eca291c1b988410a9a0f044bc827304f2213c502818b05aa1dbc045868f0e6e0c7411682c3040e081417e803301f20f7426b83f5100d0c763688da4858708b46bf8c19000e0d6c16182fb05e1055e012883d02ae0c7418f8583180d055e0ab8587064e0c2c55782fb02c6150c0bf8181122a37646484587831629342c386dd13e629ac2c18c471461055e569832706162abc17d81630a8605fc0c089151806055a569c18b149a161c36e816514d619fc2c18c471ced20f601280470dba110c33f815d0b060a1c41e818b0eb60cec3338e268b0719fc0ae8443088210dc2c1835d107a1d6c2954ad19a2e285c2944a8394e60ea248bce1904a6096c0bc8e8087a3291c6c78d8d1bbe245c1e88830922f377c6eb8a828d0f13a4343852f1ca2291a1d8c661082619cc4878916836b0ec42528d1b036a339400b4acb93fe005c5278b9b000e0c140114ac191d60dcc498872c8d0f2b046cd872d158e)) (q (ReplayFast.packedGroup 6 0x1c16b842c864f209c40a8ebf1c7e1f6218fca47063b09746068a8885af00841cc804906aa0e5449385051a362fac27342cf9b9a3d4209fc0631b2e21d4012842d08620d3c04582cf1b1e008c46082d7000e0d8c1298cd50226005412e80f716a61d9c28280af112e151468582fd1afa04fc18d831d17ca20d218eca4717ca0c4218dc7431be10c4641386f310290b5e4608df304ce094a167c06310ea301c16b885e80c7009403182cf03162124637831b003e0c5c3a883e707de0c44208804d0bbe249218dc02500c6062c63782cf10920b141888c3b145231d2188c36f000e3504178836b08962f0c2648168859f21d42168431059e0c5c18183991c3a249c00342cf90ea10c4042808b059e008c460825306763354185cd4107ce177c12542cf88620214045842d10ea301c1ac80071a2a077e19d8cd480c7077c010801f004a018c281830d0c0a0e4c167818b0616001444b86f51a090c2e637896e859f077c01280630a060124216406383be008400f8d95004a28140428a0101ca0b3c21b830506de28a45238db904a626840b480eb0ede011c4c785050bbe17840078075040a018a182c8490ea10b3e01281df059e365429e8a471b1e0c0c17b8875000e0c14695839506f610bc042801702b2094c12e833b15123b440848c0c860b36545238d8f004a225c6068d7485b7291c36082db027609e46db86208607008400f83c708590b6e3e887d508a61572167c8750ae6301c79141df804a062c61d82cf0a06077c4248a29058a094c011824b02be2f220efc025059e140c50280851876062c0ef802304962304184800704a60cec64942cf9876281404280e51b2a00941818437109228a41678253148e36e4011819f0346268467784e10ede003c2ef85e1131e0b6a181cc3b140a0214072818b1b2a00940ef842d1b1e291c01188c11aea094c3b7833b131e335400382ef049607ec2ef85e1001e0b6e5d58be900c7018c7678174859f0094162c2b5169a008a125c4e309be069c2c241fb8a0a043427141df8316009415a8c07000e07665358575004506d62c28b628337124c41541878d82061c40b8833097a3ad20c3c1870a92063e25e88fc830f202464488b68303138408980eb1daa008a0a0c4e714ca03ac76a406380c605040bac7fb147a19c20a0c14115b620aa0a0cb2b0a922ad2031c14100c61fda0a0c793147a19c44eb8d9516562ad42fa8c7902220f043348b070ef904fe6cc8de482771fec25e88e282231f543e787d9097a282a083c8b7101104162718c4709bd02be18c8897000d024e177800680930e641ca84de808f13841ce84e2804b0094023846b009230a4023802508d6012411d8b5105461954319889f0a8a0a7c1508b430662024c2098f0b10f60eac2bb8399095e12dc29e8435086e19fc04682511aca0934581835b0396060c079800505f20d0c27480a90ff21ee43e680af0ff902a6523876504ca02a4261864d0e5220bc3e387db11522512049c047004a11ac32a86330a8a01245a8829f04e62d0c198887b012615dc1cc8393082e291c29e842d086a12dc4bc8437088219fc0468251049a032c1328c7f05f63d3c32688db0eea19ec47f82c5113606b46ee40ef8c9a1d343b7893512d61f12054ca470eca264430b4093853e11ac3198545054621ec2bb83990726291c0498979086e31fc132864d11b61dbc36181df012b32c40fd4047804a011c05484670091011e012804708ce102465583e9027e03bc3308095164a321c78580230516044204ac46707d204fc57b871b088219fc68d809504a60a24145813b0046037c1c784b681df0094023846708120fa407781050a12092a082c047004a102423380ef164a0fa409f8023020e377c65583071b1a04141398d6716fe066c0a08187150605862878237189105061f186931ca226cc008875b09ad041616a8d8d08ce0fa409f802303160fd400384471b1e057c48b8105075222c42b1413f8116030c502410795921cbc02582871d4e03c4509825281df011c012846719560bf42048af70e3610dc22084430cfe10d404a808b01de04ec09f82c315a21a7c6c78de1020e09944d7413f886a022c1e88f0d07e903be012804708ce32ac38d84350116102457b867f012a110c21b8ac301c203bc32e8ad1096e363c1d7802300f60a6c129825d020f1a7c19e88f881df0094023846719561c6c21a808b08122bdc33f8095086e0fa46c680ef050e227c1018e0911ce39dc6c78765148e1a7c4c940ef9b1a119c655871b086a022c2048af70cfe025421b825307ea09746c78a470c261dbc4c784f5045a01ec1888f10808f00940238661020e03bc226846908da04fc20981d905aa008c0da83b10bc22bcc12e8d1b088212e406f8ac0827f1acc09f84ad108a008c2508140827f198416a88ad004614441b9872d1262097412988bf02c60502077c047020e0094330823b01de104c3398c871e160444146828b00460eac16784af096e17ac21b867f01be1a1a088cd1b140a062c09f825301160214223853d159503be0238107004a03bc007811113ee050465f86930a7604fc2cb8157851a008a0a0c69f060626f42a987c5066619c209fc3e31df1044611d8047020e03bc34f8d89004a0b546cd85ed110e2184088828d05b503be02381071b12009425682d5039e03bc139828d0222) (q (ReplayFast.packedGroup 6 0x1dbc32181b58dfe2daa0bfc55f0d2605160ae853b0a4d05060028001003a0a342c2814081d3039c074814509cd05f607380e909c205160b08252814f05140028063014e363c0128a47158a022c0118cd502fe13a428285030bb2178407b801502fa0eec5798cc71b1a10dc666417f800a2b1404580230226057c66a824b060a06040ce825302fe05f4330890f01ee08cc0a585eb066a00320bfc00508be0d8c21684350886022c0ef414580c6029c01281450a7a14140c380f3000e07640bf895f002a2e6c133802301163b040da41d99a8232aa0bfc17f028906d60c380070a0a03cc29e843508620bbc33f81b502aa396412b417f858a00942818505001e018c2ec85df0bc234240ec817f14022f84581417f940a24640bf41d983b20ad450242c5804a140c031845f077609746c680a7148e13a46c78cc7086e073215acbab10f9076614d817f8172008a0a2c0a700c6009412581871a82001c04982ef061210dc220867f03fe007418281d90a7a05143308b9b1a362834079414580c619fc0aa8443086e094c01284e10a8a097419d814502fe0834102822f19d505160ce891f028a08dc00641d982aa363c0cc810d148e14f407986c103062e6c12e8d8d039b2c54308417f9b1a275c6c782b51a1e31e41e087331992073c4048b570f75029e0318025014e073428181d90d2617642ef8d090172008c66a817f16990ad616585ed0c421dec45082bd049b14dc50341d9856a07620e6c0a702ca018c0128693002207341398305053a0a340458d8d0862096421b825d10c605f42a280ed0212137465589d705a5073615a82c502fe3352053c025039a140c03183e30d260eec053824d10ea3c5c0118bd71699029e3498011003a029c526800719b202e401885d9082e12da0e6c063004a0f8c3498011082a00740538a4d000e3364061828d00622e5c0e64415860a062c126c00706be008c2ba89b2839b009403183e30d2600440e689d71b1a057400e80a7149a001c6718cd904e6030c05c8f17086e00c412e88630a8a0934271831913f60b4e39082cb906e1ffc3e485370dcd09364eb8d8d01f21c8441b87ff0fba14dc5e28aef11b507360e68305058a1d6c68a41cd853a29320c3c08d049a21d2031c025030e13fc03184150002001444a81cd003e15a413d80470c0a137c084811501d634ac00782af00a6197c2d882d3059a0b2c2f582591cce106a22fc013144d111e3fb8bc50fa91056012818709fe07342b4804909be10d41898da0839b061c031802509fe07321fac9d7106a12f462943a986de112c0b480a518050b6e6d683c1154e31e2128c35d0751061e16d8187004a09441fa85050a060f4675f83d087eb31bc6398025008e0124084842d086e0e741e8ca471b1e365c606860c875315cc44c436987320e5449342db830e0084031802505b60a241b4839900920dae1ca8b6286d3061c21a808d06790946128802485b7009403181870042007c1578251067a023443a836f145227c2128c75106ba2124216424d9e6e25a20c3c0630eaa00941268505030e094400280251876335407b801506de2482128c025049a14140c380251876008c66a8afb169909360318025039b0c141468c3a830f018c3aa8025039a140c1288db90a7a291c03181611b1e14146cb80f306d2022c046824d00460d44003829b1cb2139c6f982fd1a8210dc54389d70f26061c16d4369804a018c0e6825102c210d4218836b06de28a41b189f105de04f40da425180c60da40468251000e301c424885686d3018c21a843106d60d7c424844b1b92028c4c041cd80c600940e68305820a0d4444f84e082c306a42c2413f9b521cca09ec1a509cd018e012806309fe04f413d813e827b018c0c5802509fe058400f80210ad2011c024860509be0c4c1c78007021203ac4fe825b010a04f432f8d1b1e7e16a209ec4ff12ea1d6c09e4161804a13fc09fc13f060a197c0c5802509fe0584003809306de182c0828023061206ec2b582be827f009427f813f060b225401182f58116281209fc18b004a13fc0b08007012604fc17781ff086a15ac04284e1089606641bc83710b59024e21684310116024c082416183160b1417a8a16827f0dbc01284ff09c6137c2b58c4702d2022c083ca2904ad018e0128063031604fc083801f062e0f9c1f78411009a08a410285df022a31bc7a784de820f0094031813f1b2e05846c78a47060a2814045802319aa057c089825304ba099c07b837f112e0bf4544876f131e2634083830b897a131a083c827020e20ca182c025027e062c1858161831600941628849085a301c28e8f22827f0094031818b027e0dbc0b0801f00420c1419e83a9008e141428181c706d22f8c5dd82351bed0ea600286f513fa042468d837106d20e761868d0486d3363c6cb831e867b00940038c6f05af0c4c4234161827e00940c58d9705ae363c19e800502c214142818319063e050412981a30b090586002802506de291c6c784371b2e092c0c0831909ba16140ce8a670346094c12e80f702c235f4306876f0dfe1b0c1e581dd8b8e077219ec2d7004a018c0c5813f06de291c21b8d97000e182c011833d0a0a140c6dc8c0d13410cf65238d9704960bf41848a871b720c444d280f5181a0c0e119810d036e051216bc13f004a2124162413f80c6009443a813f0606) (ReplayFast.packedGroup 6 0x34dc08c413f80060b5c011813f1a82122a079c02502261414079853d0a06018c02e846708d2008c1458b9b028a001c18c84c900b1051633f8063004a01742348023022614f40478003027e136c1778433010a005c1bd84a500c6009402e846900460a2c33084670226291c2818505001e13a422682270bc222d44eb82b515e60b9c12e81ad11d618fc3bb8d18827f0a2c26482f108560d5c3a74113804a017409e83050046024c02c8169020a018c09f800519aa044c12d8253084e10ac68d853d036208cc0a5832d015e0bdc23383bf06f504fe012805d027a0c14011809300b2041400382c51a820bac18482ef04a60094049805900ba018c4878a410cc2363c226825d1a36099c72f80f50a7a275c4758de506063bb4251863f0bd637b41078769143a19c2031c05d004a018c27f813d027e001444a802308da022c0638a191d8628a422f891c827f009402e806309fe04f409f855f028a35ac042815f08da0b4a0bec7d110e20f620afc305030e008a09fc02500ba018c09f801d03fd04fe27f813d060a04fc003802302ab024c02c413f89fe04f4182800300460b142b5809302d219743b685aa827b0e6c1cf84de81d320dc27b880c813b205c6d683d880c7018c02e844d004a027409e84e90a061784074847d0116031c6608ec305f503a6012805d00c6027409e85030a0a13a40028d8d089a008c66a815f061606c4074825306320a1c23381551b72173c09f87d8827b04f400e808b018e3b0c2c28180827b0c140118cd502be0c2c508817c813b0094031805d02fe0b6c04e830b0046022c166800706be2b644248525011e136448a409d85b605fc02e853d011e327401285030a0a003c031805d0916008c09e83e11a820f94046802b0bc2027448c80a100e600c209ec13d00490b6e012806300ba0b6c2de830b969a15d40b1852d08560f5448c42db80ba11b4233802502fe140c2748063089a008c16d84db05f6178414d820485f7275c0aacd8f1b1a0554523884f0ffe36dc49542db82fe009429e808f027b018c02e84c9027a016472d825a827b058409e42c589163504082417f82fe018c02e8025058a0b6c2458105060a38146a042db858a05fc02e808b05a7031c166800706be2b645148254859b031406387568597122c5598104858b05fc031805d004a092c162801d1486024c18280591a810b16031805d004607fe04580c7031f32bc12d417f804a018c02e846d060a16f40bf81878aea058c296805915ad05fe012806300ba11b4182810508ce008c0498059000e0c240bf8bab10fe397a0bfcd8f00ba119c6c6844d13ae05546898dec82d306740cc84e082ab1dbc3b4898f0d4624ac41b883515f22032049c19f03461382031c02500ba0e7c1cd84df0a0614147698021003e018c1288115055e0552031c02500ba0e6c1cf84df072e11a4010801f00c61d444d9884906ee340416b800680c711a4010801f0a7a023c16b80071a020dbc51481691805017603180250126017427f865d0ad20ebc02485b10b5205ec053415990321f742c087b282ab27f412e8d8d148e363c606860e80bb024c031805d03fe009402e85050a06003c274818700c6024c0ef815502fe291c6c7801f086e110433f8d1b02b2094c14488b5056a0b1441a8e17031d0b1631f8ccc856b36b40c5c7b10f8e2324405405d80c6061c33080250126077c0aa817f0a7a291c0028d8f008e012448780f90212045407380eb085a10dc220867f0dea346c527818b030609cc36082cd0bd60fc4253805d056a151426f82fd16261dbc306863f158e186c3ed83df0f61017640c87dd00ba1eca15ac9d70dae18fc56381cd8fb601743d841878126018c0e6818703ff10b41c68cc6830f024c01281cd09d2018c0aa8186839b0094031809302fe00140aa8021003e011c0248109022a10b415784370dea27f40c5825d0399077e18b8caa839b1b046c68a471b1e07320c5c3ab073905fe012806301260554010817f03be14f404782d7000e02340c5843505120e641b541df804a0124216843508820234003831305e2137c1c982fb036b243c3308413069619cc005417f804a024c031815502fe14f404782d7000e13a443a8187886e291c6c68d8f199905fe0318d8d004a024c0aa8d8f003e011c024842d086a10dc220808d000e076418982f109be15141c9817f148e061c306417f886e043c029810f13ae03e46c782fb08260d2c1ad817f04ca1ffc3f987fb0f9a12f40e7885b1291061e3b78771131e25ec5558187106e27743e441878dfe0b6c1e7417f948e36346c780090c221dbc4c786ff061629ea0aac35d0ae63d2c053c67f0859024e0318025014e13fc0bf8093000a2254011808b1589024e0128063014e05fc32e84ff030e001c049895f088206d468d81c102aa008c146868113d506d60318025014e05fc0c3800712be077c0aa81ff13620bbc62b81b482ab13fc00e8155060a094a0dac1df004a029c27f806302fe061c049843703b2137c08284e30a8a15ac04581ff069e363c12a8273053a04644eb82c3152624ec0da86430ff61f341e08b6b097a073c58441b58e42188413281b50ef9077e01280a709fe018c0bf8187012610dc003895f03b2363c32e825d02f22f5c2d585b30a8a15ac1db802303fe022c1778a0509c609cc14e811913ae0b0c54988f90e42)))) (q (q (ReplayFast.packedGroup 6 0x34a20f3c57d03cd0396031802501ca1ff43f68833097a0e343e389a30d8a21cc6e744278baa1f6a072c79700c6009423d80e4882b278448442458baa1b3c34781f5048a2b8a072c57d01ca2a1c28183e319520fe61b885fd07f21fcc3de87d104be14c413a86e687f30fcc3ea85d515190dc63f383f30fc503962be844d01ca140c3c4838d03cf32a44dd81e70fe60f041fc41e786e209d40f387bd00bb097c02e41e78bfa0f0425e81e686e30dc43da41e784ea08442ea89390b920bf436a81e709c903961c680e50fe21f843dd8e391d79039652380e515f221cc3b88c1e81cb03943ef43f993761f7c3dc87cd0bfa17545ab40e58fce1edc1d280e487c70434677438d8a0a0e32106c1cf041a1f5a1afc50706bd0f5641384630f810e5621a839505de2b121e8c23114490c6e2f7831b0a310f1e18482f082b7301c216843106b2020450b815a85f711ec0108317063a34cc17d43bf81122b121dec63b063a0c121d4c63b07520a940878023072a13921d4c38d05510e8e52f82bd0e7e37b444889ca873b0af4608438d8afa2f4a1bdc2bd109e352c3ef42d785ae008a1b8c9a30d52118a1b5ccff06c62b1400983bc86bf0434272435b85a61f3a19ec63b017e2b1421a833b85de137a196c01d0c7602fc5628435000a0bbc5b1431f8d8230443b8897b0e862244772431d8af612c2162c2c50ff90c062b3888885a7073c13282d281df1b04077898f06021d2c15e88da86270a9468e430b82da1aba17dc2fb08890c063608ee50b2a118c57687c085f70f1c1b4800685eb08743ce42e584ca313a16dc2651896236a169c95b11b50b362a387968597008c6238aa0844720443ea87e70f56088c5778b0e858b1ec43ed8829102e1fb41d188a6856b26ec3b786c3180107de0fb86e311fd0a1e412864f0ff109463b78dc104ca1852127ce530fd1089e23f81e483ff008c0c3c65709022f3a0c0c13d009210d20bac57517a505562b98f4682830c64082413f821e08b462089de824f1f7c3e584650f41041e2a4881519922022047c04905de0412046c505021e08b467784e3113e277a035c7e31b561f2c5c687a080c70164031848105460bd2031c05900c6194c4e18f3480c701640128107011e01ac14f813f024e000c046818704aa11fc0118b7d00c504fe14f81150c0630ac27085e70c69049e02c810700d60a7c012812703fe11fc0118d290bce3472093c10700d60164012813f08fe008c2be8ca8820f01640128657051e2d0c68e886880d70164012814108fe01ac01182a11bdd03962988af913c21662035c059028211fc01280e500d6008c150815481cb008c43d857d030102161508d1c80d7023c02c814108f6089c029847f004a008c2be82a116fa001c26f863505de1384049810d001e02140358174810b041c219406b810a2804072812700d505d63608a471af605d42f78bf8844f01640a0847f004a008c2be80070612137a0a0c08f00b200940bf81870282008c2ec81e483ff023c0c3802500b205fc19e8022831b12f45584187804a01640bf8001011a21d4011843506ba0d541d4417f854233a20a2c9e30b31050609f8023004a01642bd84df062e014c02381090c0a0944024814103c901ae2f4806a81cb021450080e500d905063608a47001e18f42ed85dd085a36cc21b81750bde333209fc059004a001c09f830519d2008a09fc57b0626137a047c05916a2009423586550117079443d406388be28a4741405d8a621b9a02cc05d011e11b4012805909fe018c23e888b018e022c00e8145027e157c7618b64827f00940318059011e007402e846d08fa022c06384ff1116051409f89d7027a11346c781410302286412d854504ba03ac27183191b8a23ac180864110221f5449887aa828300740c7413f89fe001408c84e10abe063a047c02500ba016427f813d011e03ce44a8022811f018c012805909fe197c02e813d020a023c2458315060a0b2c0aa8006811f04f42de856b03761bbc4ac84a505c9016602e808f018e022c01280630176007402c8505050a17642f08eb880b30174047847d00c605144eb80f308da007c226813f00b20bf418c82ef15b210dc1b78f630a4a15140a0405980ba023c236847d027e2a1c031814513ae031c04580f31d8600946cb844d09be15140bf800700b22864291825d15b210dc0af8819105620dc0c6880c82ff0d7c178874915b104fe02e808f08fa018c0a289d7018e022c0798ec3004a11b46cb80c5089a04fc003802b14323be414280a104ba0d64440803115b2149455284370dea0dc42a28d0505fa057c40c8d850d11057e2f689550c3d05161148cc082832a1c6cb81410bda187c3be877b0d1e0af4089809c828320644158837101a14dc1fc413f81e60d7c02e808f004a018c0638ad906120bc41ba8ef8822714dc4d040f380ba023c063808b08fa00740318025031e007400f8585000a05045a28180811f023c02e8025061603cc128802281e7009402e8063011e03cc1858023061614147698397073e1d447a581190a5a28d444082890452093c6fb40f3827a0c2c011408f804a044c281850500c6017404785d90bc203cc23483d081e7008c66a81b115e5023e01281130a7a023c52385030a0a363c031805d01e6365c09f8007011a051423c8023063a24620a2cd971b1e122c521831f1da6) (ReplayFast.packedGroup 6 0x2ce40f98dbb14be0c0419884e9148e07f407288331b5a1f6c25e8e3683fb00ac012806308d619545a88187167207cc01580251b76018c23583010caa18cc2a284e90a0a291c2818a5f086a10c41a784371b161dbc3b8898f0e8609145f283530f8907ce031802b08d619543198a77004a0c042a28dbb0fd61fb429987df086a0d3c132831a839714ec51985aa831b0a7c31b41878afa18ca015c02b0c7a00941138155004612040c383011af5055631e8bcd1a3a15f46bd8cb9111104962b78f2c822336b43f688330bfa12f43a987410a310396213881681032dc43f3402b81ca009401585710c66195c6ab830100c60e340888b390a3e020421883e9024a1794270408180c60e3407280250056355c2b886330cae0c040888b390102140c2708431024b0dbc4248abb0a4d0446251835d0ea23cfc0aa408181ca009401585710c66018c6ab8cf501020c642ec84de8103018c01282270cae0c72015c02501ca00ac04084c705f6130c01280e50056020417d85670a8a2b7c0c3806306aa0094072802b01020bec2b38a4715be151408884c70c6e061c0318a5f031a04ec196827503a601dc1ca8435024a0f9c1a7803300820fc42f283a309c61b3407c81fd03e616e410c899b0f61020601281cb0a06018c015818701ca020431b82a70c66159c523831f0a8a02fc139893f18e60e5421a83471a0a138c1a7800901f20e8c1628223187e26ec36681d7178a310a0e5c02b01ca020431b80bf039610dc21841cb804a039404086330ace291c0158637054e1514088806314be2a1c26d81d3030e0c7c05f827309960e5421a834f07461b3412f8211019e07d407c81cb09c5033e52385450b6e075c18d80ce81030c2c31680810ca600ac0c38063004a03946378c73059e094421b843100ee10fc1b8433d940201ba167c01f059e0dac6628ac4859f140c184813f1a09094632980e518e631bc1858081148e00ac0c3801f00c600941b4836b158a01dc05a831f0bba176c4dd8a0100de0dc452f833d04a2352437f8871059d0da628183090bb60d0a19ec7e30f9629dc1de431f94be1fdc3fd87df097a10aa077c1d3097a2f72040c30b0c5a194c0158187003e018c012838d01ca31bc19e80ef086e10c456c808104170bbc18c40ef81ca31bc2a28a870056061c00f8063004a0e3409d820b01022b1421a8431069e0d5c1d1844b0d2e027c0648033007e3d5452381cb09c6043c07741cb948e141418f40818a7a02f40448081055a09ac00382f11dba005c0e585051071082e01581870a8a018c523813b004a039426e8395017a082c117822d01de361a19ec30b0a8a194c015818700c6039419e8355886e3a742188077065b0cb409d433d8ca6291c1858545022218b4543802b030e007c0318a5f004a03942ec84db02760cb403b8395086a10c41a783a30d9a2b141ab81d304ea112c271809f01f2032401981fd0baa1e3a088c1110fb50cb65238443148e352423d430b8056039417dc63b054e007c012832d067900ae0318025071a0c2c32b802b05f6008a185c025071a0394041c1e5004500ae26c8025071a18b4015803b8a061812015c063071a136432b82a90c5a194c01280e518de0b5c0158437085a020c1b488ba805700941c680e518de0b5c3298c73150e018c26c8657055218b413984e5124e020c01183a1000e0d54214844b014600ac019803b1b5e30fc1ce83c10d2e2ff46ea40838a7a018c218842d0046001c1aa8083002e0c2c13581ca8617018c01285050751072e0e5830a89cb018c52f8653150e136c0728a4709b209cc1ca80771a95136e6d5899b0fd91366012838d01ca180431d44d78fe61fec2ea8b49097a2cd2268c70f07b9133615e8f2885f7007c17d42498fee09243fe44c7818602fc1ca8124898734fc4f28125055a33b46a0418d8fce1fac3f6818d0fc112c63ec85fd17ca1f6a253c0eb0231128e6a28d5689431f640e987ea875318ec15383a91bf9124e3f582750fb1085e10b87ea848b09143fd447f8212011a23dce4b02210e3601280e500c60e32221cd490fb510ae3e681d30fe60ef62ea8bf686e30dc43f3438d803a15f46748633054a0a5c2ec83bc86e31f5441387f70a6a3522124c8b70fe1091657c87f0842f2be43f0411798e2354a072c86b08f603945be8579004a0e346168bb50cae05d408b8217150e0dc428180930a4e14bc60f87750cf609141f987f30fa2205c49187bc848b1fdc1248828822f00941c68bb50af2045c2ec84e0842f03940128175071a2ed432b8c2d16fa120423f847b089a10ac10b87f31e361f4440b87bd04c2306a10bc44d08f611fc24080e516fa00941c68c2d176a195c21585f3042e1fdc3fe87cd087e175412282fd088318e45714245820a140c66487f0842f00940ba857908823ac43ed87c71cfe23d40e98217048a1dba220c02502ea15e4124843f15ba23d2124c7d50f82074c13a892304921b92215c7e70fc63a744ea842b05fa3084571442b8fda04145af84e90a061f8465b894082eb14140ba438d804a15e4240847f08f606940d08305187214b42818c8c81cb0394012865717990396072856f004a32e461641e79e061f7a072c02500c603943f687fd071a1f1c4d186c30ede3ca2072c47b004a039403181e687f313e43de41e78f2e1e24274844d071a079c6be83f9045e)) (q (ReplayFast.packedGroup 6 0x1f4c40187bf0d261ea230dc7f30fbe074430d47b783a21eda342c8c90f4519d625e87fb160a1eba324c9bb0f9a1f543e586490ce91a0e341868487530ea43ee41f383e61f7a309c7a30f7223243f845fb8bf61fac2ff881e849f26ec3618613049d21260d381990b55211e2068503108b0c3c56f839f0da1210e32b8c14907b037c33182e8835700740d542578be20af438a86110846097403b825690731d9c31a47e98376356a3bbc6a10cb632822aec55d09bd1db662f8c6113711dae063831a8ebf11d43af4767873e0c6a3afc4770045134626887588a37001428d424d8c421c843bd843d057a09344104607803e181a0acc76f0ed21b3c351862902b10d86293852d06da0d823abc3d907ba113c51d429b85362e223aac5bf0b860f0c40d8821134e200a3a8c80b0166201a3a7c4bb13591d364df880a8e83250c3c6473f84b2094c05f82ae8e6f30c43be47338fe61f3459d87a2847b20443d58bdb10de2e3202ac23d00a91c8e11e887b00ab18dc68e8054892b1c8c24a472f950e0f22328c7a90f3e1eb43d781cf0ba62dca1c5c651074a0e2a38ec64108a2330a38dcd8f1dad109e50084268e1718f45b38d8c8df3339c377c68b11711b9e0b282588dc710ec58689f8859734bc00e82ca8dbb0c5436cc3e708de1b461f5859707cd1b163d985490f5d1ade09e81048d6700842b98c048a3b0db4679851c8d5f0a3412946a982ea008a0abccf90342055a170cd4109be3d3c12542b18d520ac417081b7026213840238584856302e415883048d530ba4171813117b213822d6c0c71369147628e84de86cf157c00985390b5a0d9c531469b887a356234bc539076a16a2349c4030426073c0ed86a90ebd1a4611a868d882217aa1aec76b06ba11e421680990ae61d4447386d91ec513e6015880e87f312f425d87af1b761eb202fc7a70f7a2324400404589d2137c17e85570d1a1b045e381530c0a0a9c0228207045208bc31a8a6d005618f432a805f0d261a5c1fc84f908760fec34844f989f21e7234bc4f90f811a4e27c87be8d230f1422784050ede1dcc361868f0e4a0f6424b80cd0f3a099449b405f9042205c3d8882907f6113c066843b0be2017c4be468d89d232a21afc3b71381071e2418485061e0d7c011416f82de071a343c7ff00561fd20cac61f032a188a338c4ff162d08c611889028ccf0e94325843b1a05166e32d86550b36191e011847518b918e633085ea8c4b1fd44d187be8c370f0430bc8ef03b5184e25d87528c17383c31a839f0c6d181e01082ae8c070fec1e2871c8c030024609455994de20fa2a7caf90fb113563f088010f4a153c3e7449d8cae166c62f8bd100451016325853713f10e2e066840509390e1e1c58559070e13520bdc17b0391006e00d84968bfb10e41e188bc8bdf074453f40618d361c3c03083db0196113468445e78e12179637b8b328baf10f453a45bd8a161a422d9c4130a122cc22ccc0a50891071615f81c51a6100f6020803d19b515ae3f8863d091e1e9424d802b100638e466b85f10d16271a0c8c47b02d215ac0c8459787ca03140824587881a160e187850307ce04f408280c507d5126e40687f1091e1e9424d805910060f0c21c8451168d100627d8401074a1a3457c455d99fa138a2adc77d0c51154e3ee88190f661ffc3f7854f87ee24f2070c4af096e027c070454d8cc2104c339454188a6113c3ee802b0fa5148e58a89a0838b0ee400a81c48a4309740af451f902210ec40745198d461162288c8150a6a0d4a27ac2eb0e1513ce1b783c889d7114c1f686b715c5139655c802b05f512c618c8d2b004212c226dc7f3078207ca26ccab71966399226bc6430fbd131e51d880e89871f4c13c87f4896315a469844a38f4e20444a387f2890f190c3e644818c861fca23dc1690ddd11ae1308612888711cc488442b984a286c2a74427850a319c12a43bd8faa11443e9433992560ce42e787db0f9a1f2c2a4862487530e743ea43a193b63994310439d8f3e1f3451587ca871b13e429b86f886df050c40284030f550da65488209040e11cc237835086c71c2437b88b886ab141409f43538fa21f8c6a487f2866301241b1411d95760472196c0c506350c760a58149037a03d218dc4870056122a185c2fb18fa0f2a17dc3c30782203a167cc7d1ce90b161b9881885830e4c1cf84b684a30f0c4114245807a34ea113c4030799088e36388d1079d07fe4ec858f1d5d07f613281af0c9a2e1c16041f5843e099421e8b6e830f307c3e54111805611e41f0824a819f00ac23c830f049500ae015846b004a195411386331e9200ac2358025060207d406783311bf22d440318655030e0aa46dd81fd0c66151452f8a4703fe039441987fd0fb609840e984bd02221d4c1a7876f1b7e10dc30a41ff8056018c23580251b760c040fa80cf066237e45a88655030e2ce40fe86330a8a297c32687fb0fe61f342ea81d3097a1d4c3a08f73112107f63f6864d0fbd033e0fa802b08d619543198025044e3d2406741f5805611ac32a8025044e061c0ff41f38f9a1e8c0e984d6819f00ac031846b004a36ec0fe8b510caa061c59c81f30c66151413982270602132c1988ac5086a0e542188005069e138c21b83a301f204646c586cd0d921dc44dd82630e86033c258885b03e907f60158b5100c611ac32a8025030e) (q (ReplayFast.packedGroup 6 0x21943e6404d804a00ac02c85311162013464d841306aa1c2c26c820f0c86136a026c8b1008e0094282802b00b214c402684130cba0edc2f5835513ae013c2a28555074211b43bd84af057a10dc757404f89c204d42d8404d9e521dbc3b486a31ba612f429a804d009e204428687f2809f1bfc1e085cd0ea6079c5d28efa809b1e843d587a703a217345fb4047804a00ac02c85310112011c02683550f36291c02789bb019e2a8c10f842a809f1ec43d986c50f421e9c3d185cd057101360238089009a0094027840908ce24bc014c1df0051013e52380250056016413b88c70b0e3ca43b78771131e25ec195849b074a13dc2ca86c50a1a2a8a023c04d00020094282802b00b208cc023806b009e029c057814d06060034011847d15bd02be1198001004a141468880f5002200c4656830501c60b7a035c2330a0a19842a6800d06aa01ac0a6404f8112009401580590a620d5402740a781120134012850508f20c5c56f81df1a660232023c1b7008e1984044804d004a141401580590a620d54040804e811b00ac6dc877f0b9e291c01280590a620c5c02484df1c3a151421784371c6a1b5c3b7827d131e085c3f640818102008c559813d014d020623e808e809f03bc0278ef6808f06dc1198089009a0094282802b00b214c42f58355010202bc20d80ef04ba02346378c73011e008c1868047026e0d1a057c111011e008c55980a780921912047c003003e0efa046c13d0916031c05d82e2810308cc28285eb000600ac2a6840901010226026800300020094282802b00b218f46cb8d8d046615341aa85eb001a1024035814d0103020409e8c81049502060de867f0a9a000c28280a708620124044814080d73444158404d804a1414015804d011e020403580af09be33bc175810d05ae3264046863d1b1a08cc09d408d805601640268005004a02bc677810d02da02040358c990a62023428284df061203a417582d7011e14f452381270266033c330813b81b2029c59f82e68267291c29e80250a0a0134047802b010201ac002808d015e33bc298805909be0c24074810d193205b4093800d026605340d680a709b22a8c427809517222de2053c1bd014d04ce4dd85050a6234440998aa30cc20ac2099c84f04ca02544ad4127805601641198133026a09ac26c81830cfe10bc03b83531a96049a057c02b004a0134040806b011a275c02c89bb0a0a14c42a280af03f604340b48309001a03a40a5820f0466363446f83a0815f0094282808f0056016464c8585003e1112046c0250a0a00ac0468557003e00742c24081800a14146a0839903f6138c08786e880d700ac0268025148e141402c85311afa01ac17e83091b720c441aa804f9b2e26ec4eb804f01dd01ae6cb8a4709c6137c08785451376275c1fa80ef064e013e25e82630f421f9c74e8dab02a101360128a470a0a00ac02c8531000e11fc084889709c216140ce8161003a01ac0268d97015e0c3c02782ad01de0974040823305be27b4562408193760c7c1318080815f00ac6cb80250a0a11fc08484e10b0a06742a28059001a052c09f820f04663afc09d404d804a001c0848505015e10241bf892f001a0134116814a815f00942828007021213842a2847f00560164057804f0a9a0ab46c6879b019f13644eb86210ef60af460f81270fc501ae0128505000e11fc015810909c2161400e81610a8a291c02c8531089a033c23380af009e15341568d8d08020ce426c89d70efa05643478c1f00d5033e22680250a0a11fc015810909c2161400e8161033a01646cb848b019e165c6dc800d055a052c1198336811f00ac1ab808e81df291c4eb86db106a20ac3f784e50fba10fc07746db93ae291c3ef86db1b311f7e6c8896c8db7183c3b486a30fbe114c0cd86db0fcd1f7e3e888150fc63a142a488b284ef36543fe883704ee1fb23c0c801102220546f388168eff1dfc3ec44a189421dfc0e987e70fda379c3f0477f8fb61f546f387ce81d3275c41a87ef09ca1f740e9883701d225da26dc4db0fbd154e2a787ce867720d419d8836866f13646d7853106721df43bf8781131e25ec392832b0286126c19b84f7152910062728552867720ac3d9880d08021f22198c5b90b9e1faa047c08f06760cc21ccc31509bd023e1cc85851eb6007404748b180561e6a298ca5d0056363a045c08b0c6d105627e81af0a62105423148a1839e228208fc1a5023d22b62db85cf0f9e269c3ed48a18f7223343fd452389fa148a1c6c21d0eba09941c6876e8a4714dc291489b98fa1bbc4be489582860f22447c01f01b211cc68448899042202c3d887ed08062382443c0b91a1122063b7887f8dfe0f3a17ac87d05ea1e8a43ec221043e1ee243dc48319bd21e651b8eac90eb253c5c546bd8fee1af43d1486d90da209a333c5f10ccd0ad66a187f4827704ec15a8d8a90df10e466b874d15f21e92436c7af19ae207a412c7ad103a351c41246e98dd2161400f89868dd319b4374486b8ffe17343f9460b976a15c44cb80c70636182c530839b124d218e0e88758844f1eec113879c900f218c4034869840e081452080010235218e3e188c90f5921863e883c50fa517ee3b285fb0e4d217e1ff89ac8d4f1fbc3ff87c910621a9c2f748578fc61fcc3de85ef102521463f087bb0fe217bc40347eb8f6a1e7c46487ce8f97) (ReplayFast.packedGroup 6 0x26aa045c2630c29021632a808b010a1d7a16fcb170f110b5e282855685a710ec1e286e30a2e2f7215cc289040907263dd81c90fe10ac62398c448327134c0c984ce855b194c4e1887b136d0a4e00983b506ea1242140c5d3039e23bc3bc42778a321da2135c43d0d11093669e866c8407080c273424b8146112a11fc4ff0ca60c4c2b3830110ba16a41538391004502461f583e700821ada01ec315062e00f2000c091017a0002048ce9f017a0242118c55f1636072c55d422584ca2e2a10ec84502a5085e1db866308f6155430241ff992a2ed414a860a83fb08a431c41fb872e1daa0fbc3ff1d49079e187846707cd045e08b810e83b3073c0a841c985da213a0dfc65504521ddc14a8f2d034e0812063c22f011e10440218a8f004a0fac548839b018e1222092c125171e089414a86a10ada279c10341b98ebe18da0dbc2f50c3506ce2f6824c8337241c0ff4199839e07da093c3d3024d060e30c871a82f7371c723412f9b8e04ba0bbc21d03f905b600284f482d717cc235416188da33c20acc3f30de501f62e68bc0805f15c4292400780fa001a016c02d000d000e001802e8123000c048400180020242029c00100a505261538350828f10f43df4141887a1fd209fc21905a504ee40786f9103104e61e187f48267278c4894131921a24d43f841298f822c9c3fb41279af22ba474383db11a600d43d2411798c20a9c32341118caa043c15182a10c8d043e32a86370c6a15e43af410788b61f4413c87f281ff008c2b9860481fb13b43a740f580860da2079c43b0e3903be39380e989de03fc35886cd0e6a1dec094828101fa0e1c0d940e5846a195c14a82050c6e18d4149839f188d038e615829f0caa18dc31a847708ea311a00dc4530c821bec37b86a307121c7c23081950035033e0728aad0fb502be20c85030bd5029e12e895c811f08bc2088a911076029c51c808e814f104441d83171522031c0f1408f9a820f94156408d818e0c12044c43b010316d413289c70cde24da037c025017e009c1ae86a880b305340a48745033207240bd80150a5633cc08b404d8a360c72023c96701ea00544a640298faa15043e84027804a00a401380470a8a0f8c0264047804a1414014802700d600ac20c879b06aa280c02380590a6202bc1618080809b1414035802b0c0a138426f81090612001c047846d1549009e012850501120f8c2ab802b00b200942828029046e011c0538023004e0134298802b04f6060403b808c804f141411b84170d9211a40248181085a33fc01384ab00dd029e0148237004a1414015801f014e105c16180d708da092c1ca80bd0679029e0158025005202fc4eb8089008e141402c853119360fd4067844d014e2762067c01f0056326c1fa8a8713ae136427084df01f20bf418c82ef011a01dc2178437019e1df43bd86cf057a111c2758f1a819f326c1fa89bb13ae13646e984bd1e522e9c29a876f10e20c7c3678bc4811b326c1fa84d906e213343bd83ed0a2102260238029004a00ac02c85310a8a02241618555011a02bc05fc41100822eba057cc9b13ae0fd41d080a7899a1dea046c237007e2372044c02506aa011c0148237004a14140158059009a105c364879b010300ac26c8d8d148e14c404089d707421dec1d1837b069e01dc21a849f0865020623386dd125e077c1b5404d8056016429886650d1a0132023c029004a14140158059121e011c20886910f362edc1aa863d148e01ac3bf80810a8a022422683e707d2023418a836a8113173c4b68cc30ef63a7415e8c1e810300942828047005201ac1aa8411176e00ac1cc84e105ee0424086808105c101ae4238152808f00942828029121e00ac023806b001210645528a4880d700a402380250a0a243c0128531005601641aa804d9b2e36e4523804d097a20cc75f8107064d0136250877f13ae1e045fb83c103361f9c4148827047e214a023c0250a0a243c11b802b0cbe070c7b3888b085a10c428086791e7a008c05f823080530094282802b008e00a4119865f03861404026804f0a9a222c7b38431085a27b433c8ca505cd013e5db84ad08350136012850106aa070c32f8233176e1414204840d04f63d9c0068023057e16f423e84dd1c3a10c2014c047004a0134044802915be34b423e8554805300940268355008e141401481b900d600a4006804f0272011c0dc802b00b206fc0b5808901d900a60068089004a01341aa80470a0a052c0a38029000a11fc079847d012b00ac02c85e306d60fa2014c02501ea259c00a80950812119c497802903b10256107802b00b213644dd85311936231c794894d0c920af42f486ac811300940268355008e1414084810d00d5013e012804d06aa011c28281b9009e0524084806b804a00ac02c808104f6350401186ab0da2137c528803319fe0fc42048545069e326c794876f0ee21a643a188911ba9013e02381bf00560164012804d06aa1364282853101ea04c423f889719de03cc2a2859f08fa17ac20483951936231c79480770ed21dd41b886a30cf60e742e78620809b0094282802b00b214c4026800d009e08b40878b1f1146146c0bb80f4809f13644eb804f0fde1ecc40c88550fb9013e02789bb00d602543c1808914d210aa044c265160a119421586c3102a14543f1406b8f9a216c26d404f89ae120432182630f46))))) (q (q (q (ReplayFast.packedGroup 6 0x13a405487f911421f32071c035015a06a401b865501c603ec2b3857b0a06008c2f580b9041e12cc21b8a470f123aac298810f959a185207dc0e30a621e240e8861908e2139401a80ad035200dc32a88c30eca04ac75587130ed2185421b84b3095e02e415d40e38f12186423884e5006a02b40d480370caa00ac08b8dbb0ac20aa46bc80b9146e3aac259843701c6280c4558a810ede1b2c30a40e39d561e641278537135102b632a863680c306a472640358caa038c01a80ad00c211c446186350c6611343af829701f6272414b802b146e1e24131861909ca1d4c43187130e2e1dbc38786bf021e189421e84210c2a0d3c2978e250255043e32a850f1406294c3ae835f0f3103ee0158a370f12098c30c84e5006e19543ca84bb0ea61c9c3b786cd021e03ec3f987d110ae1d74140879905ba1e9a087ca2d0fe213543ae82c30f3103ee3c48a370976218c3878a9a80c3195403040ad8caa038c05689ba81c718d431982a10ebd02b6027817280c318cc796875e806b02143c481d1006a36ec32a802b08e218d4319875f08ba0c4c27484ff0fa21f4c3ec8e4b03ae229201ac0351b76195401584710c6a18cc22e84e909fe141452387c50f7a1efc2ea88a4806b02143c48dbb0caa02b401a821308e218cc65c8060806b084c05685d507a61954319847708ea117427484ff0a0600d2056c6550c69018640b8d21102900d60158dbb010a1e240308123001e291c0f08531006e19541e280351b021e641fc84bd116a0e343fd40619042348440f4035806a291c6c084bd115e202436383fd00c1020e14b829900461d7c32a8cde80bb193402e404f8caa0a7c071818d0c6a242c11784770ebe11d40d1831e806f00dc0278655015a0a94153875f010502b601b8dbb0a6202b43c4804f082e10241f886551376177c09f819301f60fe408740fb842a03ea0c9c0371b760b8209fc5310c32139401587d10fa61f640eb84bd0bad043e01b8dbb0a62186420484e5082e0fc4015879f0f4e1ea42ea85d681f726ec139861909ca175401a8b4903ea1b34369827f0e1e1c1c1ee844d05fa0794082829903e6097c33a40b189761bb4431403788121e3c02780fb054a0a9c011875f0caa045c14a80ad0812104c1f8848f06fa14c43c4861909ca00ac66f8a4701621c2439a80371096043c41788d31015043e6f5876f0dfe23da058c789057a02c42e881d10bf502c6087882e806f00ac38487351096098401b8d63037100de30c878d09ca17443b282ff07ba02c42768193048200da07dc409015a013c1398413082e0fc401580fb04860ad437b813f0d361f4a09fc3f10812105c209804f04e602b43c480fb04860ad425d8d790c32139401581d3039a04fc2fd42b58d9a1bc415a87a50b021f3a15ac2ff09da0c92121cd790f121864272802b103a1eb43eb8d630bfe074c53a85e50eca1c2409fc73d089a049a07dc04f04e6105c07d87ad0fae1794366858081f7104c4c5813f0e5603ea09fc0ad0f1200ac32a83f10812105c209861909ca04fc4c58243024e113439a878d12522d52121c4bb081235e420983f10e121c3439583830e7207343e782ff16aa0c8c2c684c0839b1c4436a8709015a1e2430c840909ca105c01581d30e4e17ec2ff859b0f522c3c3fa413f9af233dc41787db027e12ec0e98a8a815b013c15182a1004619543af86330ada044414f828f010a186420484e50826105c1f8802b015a1cd439d82bd0e1e04fc0e6880f102a0bd43f941cd857a04fc08782b5039a200c17a87f0839b35e417f805707b9043e4168d63021e1fe209fce89102d02b602782a30542008c32a875f0c6615b41c9829f04e6105c20480ad039a205a056c413010a1024027828f05460a8401186550ebe18cc2b681111096151414f84170056193412188010f4e20543e880ad0a6604fa121c413010a1024027828f05460a8401186550ebe18cc2b68111109600ac20b861909ca09cc14f854507e20cdc0568339105a1ebc15a87d909e21c4410c82430daa17147ac43398c9a2ff219bc4130f190bd621e810f8c9a25aa056cd63087a13c4407894b103d013e2048413082e0fc432a810f015a013c042863505ea18dc7a6875f08ea068c18f861909ca18dc22681270e121bdc387802b1666194218fc9d111e1013e056810f0a62186420484e508260fc40158789009e06dc18f8d631b7a06e218fc5d1063e14c40e88337101212fc2eb43378ba2090418fc5311006074427b881d18da207a188c43d10050c0e47087be85ef238440142ed903e1ebc3e2822111c10ad640487af16b21f620fac5d50b92134436a82fd070106de32a82ec809f1e64056810f082600ac0fa804f105a207c1208808809f07d43c480ad0826105c20483f1005606dc027881c837304ac4ce8614809f1eb40e888e1037208843fc804f0f8507d632a885c837307d43d641b7815a174425f86550812105c209810f0a620bdc0db81b8848304ac21e8c76836f048c3c486190812139420b81bf0bde06da0dcc789015a104c20b800d0c32102427283f10caa00ac15a83030a1609040dc43038f3a051c7818f00856b083c114822d056a1edc3df81f50f390bde25f861909ca0fc44dd85d109961d643878127089a18da17ac655138606e2176cd1d03710b860428789081200ac407853107e210f40958d590dfe) (ReplayFast.packedGroup 6 0x12e458e8341001d019e22d87f480cb104c1a6809906950176284865d076e019c02e801506ee189a02ec06700ba104c284865d0bd6019408080690b66026617582f880cb019c20985090cba17ac02e822f076e00d437a816d05d600942d98cfb0b32019403483eb096e051c01082c11a61019e02e84130a1219742f583b718ae2cdc03484b9096e0e6c0a9806708f634c4011855f08da112400889830c4d019e284865d076e104c2f5805d166e01a425c815318ae12dc1cd806500ce08bc01a802519f633cc2cc84490022026431380f71306051c18384731c7a008c4768ec3023a3a4a0a3cddf089a0bec246801d143234c43538545028d054e00a83790c4d051e26c824f0ab501761db865d0a12104c00585b3069a0bac14982f8808b377c4424037824600dc022878f00ba1e4c3cc81530116051c2a280510f15054e0158c7d0c9614c461a81a8821b31f44cd40518cae013e31a845d0c6501160868147008a014411a82290b0e08cc360820f0f32048c2a2804f06de0cec421878906060bb40d38bd50f5504360a3804500a208d411485870466048c01a880d0f661f7434987c880a301140a3808b0a8a054c0288661081217aa028c08b028e01142a28399024636e432b85eb09be32043b0404582461e6c022808b00a217ac31e81470a8a137c18b8ae109c214c4015803502b61214336859719a2043400781ed18fa291c0b581770f960cac437886c82b7137c18b83e90c76030c1824051828e1514570808b09be0e6409184091902176c3198db8808b017401a802b18fa35ec02881470a8a14c4523816b008a056c0bb832b0eaa22520bbcd7b0b39056e0e38ade808b14c4028805d005600d46bd8a4702d605dc0a38799011615140058239008a0f540ad830f081a156456f416b98fa2fca099c53302d50176091879a80a308dc091853100a215140a38ae1046e05dc3cc8531005600d46bd805d0fee1fc43dc853309fa04ca02ec0350f2605dc3cc8533006a35ec11b8545028e2b8404781870f1205fc02e8784830f051c2ee872282ff1e2413a87b5030e1f3c0d7877109fa2ee20bbc1470f32048c29888350ff600ac01a881f104e067404782370f8a296c0bf849302ed06763cc8123106a00d429887af177e209c0158a5b033905ae4918b9102d506a64be8d4d14b505fe2a2808b09be151443b80351af606a4042802b062e0c3c011817f05420f841f2808b0a8a1e6429884e10bba04342138a470d82003c038815b0f5d06a63cc8531087606744b5876f0dfe335a0cec7fb12fa087c3b987750e4a19ec2a28265019a23fc16482730b2218ec22684988327113c301414588721d3209fc40311a9022e04588b1024706743cb408b8f2e12f40c98035027e13a4298808b1016200c0918804811715140a2819310861e2401a8a47027e14c43cc81a918fa0cac4398771011506a60d4843b132906a601a89a71035069e1108d208327064c0cec5490f31064e0a385050f92208c0c9873111a2094421e83ce8327118c41b41458f3205143cb8549006d05160a38a470a0a04fc2748d7b032620cc40487c5103e1fec4138405074a05120c9cd7b028e291c282813f09d214c43cc815b0f820e343fb415b82661efc21d84bd17fd04ce099815b082a07220adc43b0fe904ce09987f1097a2652099c1af039204cc4b541478f320b343ca413f8f32291c2818765108213a409f8835005600d440f88831322101209fc5030eca210427485310a8e20c40158035103a220c091c43b1c61013e01580270f92018c0278788822f1dbc37f87550795044628281750abe09ec528815b004503ee2af852681c717d42a48be4819f113c2298686815b363401a8d7a810b18cc31a82a10cd9020e059838d0f8501463ff8837071a1f22027c7dd12e220da01bc79b006b021401a80370caa013c2b3857d0af606dc3af80fb0045013e04280350caa00ac46180830ebe18c42bc856f033a068c2988765025602a4027876f0c2a038c0df805105ce08d4119843d0f95013e298861908e21394042898f0ea607440e78789009e154c0674051806a1d7c2bc812b0eca14c40d3856f0c62113430c847109ca230c0428545005606fc06f80511bca346408888a9015a1c4a088c7290ed22be418886148107186423884e51186021401a8545006e195431b81a9010603ec0118577072614c43b2812b095e10dc63f811112f20a4435087891376384a088c75d0c9a1dbc5ee898f03a2073c3c4829f00b61f5a07dc01f110d020e01a81a9006e19542b6873d0106008c2988765025602e415382a3096626ec755843716b902b60e7820d0f9e2d543e84085815a00d4042875f0af215f43b28531034615bc318844d08e200ac30c88c309ca291c05480e30ede1da43a986eb03a2073c3c4804f04b61f4c03b843d1631038e30a8141087a1d7441040ad806a02143af85790afa1d9429881a30ade18c423880370caa00ac30c8673037e230c2728a47015202b43b786151ac6051c2778d81087a1f4a056c98f0ea63b3c0e787d88153097413182530f11021601a80850caa00dc339802b0c6e196c3b081a900460eac16084af19c20374005844906ea0d12042c471006a151401b86550056186405681a909ca038c0428111053e0a8c298889f00460eac2b682c1095e038421b809f14061e6422483750686)) (q (ReplayFast.packedGroup 6 0x2740be8a450f12018c17d810c819300bc6cb8247005a041c543806305f631f44cd8798816f00b4543877b033a1e2403182fb18fa1ad2023cd9713ae091c023806f80c600a63c48029033a1dea014c8530052187a023cd97150e091c020ca7118fa054c30f402d800e00bc12381750a0a01ac0168691121e104431e865f012201bc18b8c7d004601041f48755008e097450c82630f11011e4408610805b1414035800706aa00bc3cd8175001a00b418a83170046011c05b806308fa032408880cd0a8a13840848e71086a10c471e8359049503363cc8d970f12091c75f8263019a22cc0fb87ce822300bc003850500d60034023802d062e05d40118355016e11f40648d9700c626ec3c48b21086210dc5738962819b1f542e7827d0a6e2162064c0d90191011e2568046816f02dc06c8473019310243308d08816f091c6cb879918fa0dbc3aa899a813731f43aa84f280b30c740b384dd0a5a1474293403385b2052c0a681091a2100b6282806b005e091c1aa879b02ea225c54c84e309be03e42a2857300461b442d683f10812365c01687990066026c50c8e1d04a900ce3c482630f1231f402c82cf00661dbc3b483ef0dfe1a8c22688530c3e16e47a8409b84ba31f43aa81f10791016663e8789059e1dbc3b986cf0e4a332c3cf87cf0faa0ef454b402d8d5611f4590818919b9001e28280071532137c2b9802d0da210242088058805b141400384df0a8a0d540178a990f32363412381710f35001e017824706aa1e6c28282fd005a22ac00389d701362c6c07c80b700c60bec05f80c90f461fcc3fa81410cf903260e788ab04ca3074366827f0d2a1c9a05fc7d10f3e1f4c1fb845b04d5026e4eb88ab048e1e6c6c687990136151427080f9016e018c081876f0d9e1a3c0338c1d0f0d02de4eb8789033a1b34617878681371e646c689d7048e056a003c02d02ea141418a831700d6008c006800700b211cc204844319ba02dc0848d090bba34ba02cc355005e1e646c6850500d61e6c02c836f1b1a31f408b811280b322ac123806313763aac75f895c800f05d40118355005e14142af8b1b02123374221800700c611f40888e71055635bc254844a800f33742218c9b0abe01ac45582470f3631f402c83e90bb6026c0038a63142e333a04dc2bf035a38f4018801301360ee406485a904e614bc6ba876f0eea1bfc33d8b7902721af202cc45d018238f421389bb023900b617e8355005e05d4282823700b2064c27080f90212033416181cd07322acc20880bf00820fa406080bb1c7a01cc016813714c60d9c67941cd8f36275c54381cd0fe61fdc2298440839b07343668709183a00a40be41cd857a0674194878900c631f2066c79b1b1a1e6406689d7039a1dbc3678787183a1e2a0e6c2470206018c0d38788819b03345594193848e1e6c2a2855f0ae636343cc8023019a05c64eb815b819e1dec15e810300c6041e0ce87888207044c3ae8140819f041c03183a0819b104402085eb0886199202cc2370a0a0024184830d00b2157c26e82ca80b3002411b84190a0a05d407f8f45140600bc2708109007227ec03880d301ae109c3328a63142e09b4293860102e2169a017c1750a0a00ac01a857100a21384084815b019a00bc11b81030f32033c0c98059033327fc4b3852683271864272802b006a31f45438a371335033e066802f0a0a15c411b81030f3205d402882d702b600d4015804f0bb6064c543861909ca00ac63e80cf101e17c44cd40cf8c3213940158c7d0ae2137c17e81cd033200a429b82db019e1e4a0ccc19907b107362da899a83331c2438682bd070609241328b6c8327002407f80591e8a27fc29f41038ca6013a066c5050ae218f4027402f83da00d4282857100a20b5c26f82fd09c203e40ba815b005600bc3fa881b101e131c3e985d5019a075c0cc844d04e6355a017c1ed006a14142b8805105ae137c17e84e101f205d40ad802b039a040c43080290f9a1f543e8843b019a0fec24b871f057a1c54210834f13f214bc017410383da14142b8817500a213840ad80f909be0bf401a81030fee079c3f94103820600d43c9410383da086401a85050ae2014416b84df05fa138407c817502b600ac0e6843b032635f40f984a3089a355c1808273102e0e2c40080ff0546040c3c441f388762e1438f41ed806a14142b8805105ae137c17e84e101f205d40ad802b039a1e8c3d587a90f3e10ec17241cd839a17c43d441cd8be207343fa82190fa5079e22781d787f60f7a0e6c5c10b7e16d42f88793101e131c3e987a907f628fc3ab415b8ae219b464a85db02b5071e3368d5480b3002402c41998422066204bc0970001039e47386b2808f08cc32f81c30a1616f40a680e7008d06fe20381e682d316a42d584e109be0ebc1db8169181e04620dcc5370371023609e808c83731ff44148ae5104106de19987b5042a1e720d7c43f0c82258a0d4c6df0799069e31f8e6e833b074413f8abc830f0054008844882ff3c6449741798062000c764820682db2eac5fa820682d7048c5238ca7064d019e3f9806714a5041e30f81070c41054e17d8718820f041c2614147989a101208ec789120e098c4ae40f78a5e1852052c04108850266281841300ba0edc6e281b50016085c184834d0dea398a034c90f046a037c17382e304de05e400b80a50142) (q (ReplayFast.packedGroup 6 0xa64eb810d0036140c00a87930f361904123843f1b8a28246be878900c61e4417d8033153204ac01c813b0ede1da437f868f0d463d44436861f00520b4a019c2fd061a0c24019852f02562d3458d855f023203ac1b040338c82056409d401b8b0e1e4c08689d70f36190421f878f03360fcc03187910b12015c5d040158f261e6c3208247087e143c00a80630f220f0c01989d70036010406a8419046e002450180070cca140401c80bd0ed2008c35186eb016a3d145b08285031e109c02982708083006c01989d70f261e6c00a80630f221144020800700f31e4c320843f02d5006e01989d70f261e6c00a80630f220f0c123843f00f20acc02082d506e60fcc33e801a808300cc4eb87930f360054031879108a2143c3208247087e2edc0e1865f1b8a0fc45a085450c3e01043bd407980661e4c3cd801500c61e44228850f0c82091c21f80d5083208dc00480790072163c097407993ae0f0c03c80050dc205941a4877b0642181c12b4079977a34444b389ff00f100ce3c9879b002a018c3c8845107861904123843f081a00cc6ef814b0efa1dec37f82bd0e2a335c4e38c2700722e2c210852f04ba0d3c5ef8121176e1fe43e684bb15590486287872d0ac608dc004831d0d4a04820a5c0331bbe10343c9879b002a018c3c884510786143c32082470c3e15140a586e1029a2c0411987990332152c5de8009080a1a2c412414d8f36091c3208451081a377c0a5861f0a8a188c2878bb71d8e12ec0a08237001206645de4141878610fc0a087a303b21f320a5c183176e04ba019c40d0a1e087200ac7930f3619041238789033a1b943bd814b002a11443c885870049005620687890f3629140198bb714ae00541d440338f121e6c2c3803282971e4c3cd81af0ede1bfc0ce877b0c8210fc0868a45139a1f420a0c43f065209dc21240d5848e1e6c3c9843f021a1ccc4e3850d084a1da406a87a680b71c04439805a826700bc09941178ca6045a09fc8430cae08a40c682b90b260e7c63141398fb61f643cf87cf09ee12f41e1813e81c72234389841f01c502662a68098826f11bc5924135837e0092099c02b0ae2138426f830d06120d84098c19f094d04a613d84e103220afc09a81c4823b194c27f81178ace013a088c19d0e96034c094410d8f261e3c229844f0f3600ac3c841098c6e18cc2b686ba81a704c448687ba80a7002450f807101a6014a083c817058a101427c40bd861a0eb41a540b5816a02f403940ff94de0cb418d80bb00e5025e11485930512025c69b40e78cc2037c62c40d58d4619a2060c29f11f6348c06280c10e05033631a81fb0a4903263f48022817f1f443f987bd102a147c09940b7874a125448640b38636008c1688636813b09ec2aa8ca9004502461f383171a11006e00d88d8810f12ec409402d85ce00b412d40798d4a1cfa037c0b30f85016631f87c6809b02ac03c40478586371402e403982561832019c5f902f500c6226847308de060c311802302c6235a016c19702dd00a62e3845307da07a41ed40158a0e0c3c2078090802708d405740118c6a18cc6e4866c801b06dc4444007805e1e6c0ba850506aa001c01689d7001a153407f80471b2e00a42ed80330a8a137c27082fd0612042401c8d7d002200c400982fb14e231f40378015009a14bc02c406f99e626ca009c0631ce238f46868cff08620d642254011800e0034282817501fe00a42ed802f06aa00b402380330a8a137c18484e1021200e400980110a86013201cc0d500720f42019c54d1b2e275c123879b00de15346cb89d70466091c3cd850514e2187c3bd8041001203547a280330dfa280412a8106808331f417d8d7d0d6900a6003800d0a9a00bc0238d9706aa00b44eb82470f3614145018d7d010e137c2a2802900c60102043c505000e08cc2f5800d1406153401780471b2e0d5401689d7048e1e6c19a80870a8a01bc6be8d9713ae0102043c00d05fa00b4003854d1afa00bc0238d970a0a05d407f835513ae08cc3cd84e1021206640a681bd009a14bc7b1854306da2b6417d8a7118fa016605f813b02b208f2026c50509c204240068309005a001c2a68d7d005e011c6cb817501fe007c123852702ae2aec031808718fa095412e86110ede1bfc1854047801a001c11985050abe2da432f8a9903860cbc2d8400d800e1414006855f0cbe2a640e184ad057e0e3c2d8400d801a00bc35c879a801b14140038233008e19842f583f1121e00340178355005a275c1238175009a016464c809c80b30bec3cc8059016e203a02cc059016f10f44cd4059898e1ea42f38a9c809b001c119802d0a0a011c487800d009a03e433085eb07e200bc1aa89d70f36016403187990a6e04ec22d84c70fa61ea40e7821503f225cc5994059889a001c119802d0a0a011c487800d009a0424330802f06aa275c3cd81750f12027402c85730092039a02cc00d009a042401180d9016e151426f805906320bbc47340b7816e09bc171827304c606ca05bc3bb096a10dc2cc82e304e6098c390409d809a0424692809d0ae6008c06c8161037a0ba4688814c813b137c7a3820b1365011e0168355005e1e6c2828d97008e151426f809d089a18745388d990a6e018c3c48d4b00ee06240c08318813b1414017879b06aa00b4023854509be0bf46cb8a8713ae091c05b80c90e12) (ReplayFast.packedGroup 6 0x1bfc3b784050f32014c3c482630157194c01587910be21854297812b0e7a158406640899186005203fc089002a012c04e80ad00561e443c9807f01560fcc3c7407f84ca01fa055c4551715027614a82290cae026e31b8cc11071022602580150ca6022414a8229024a03940d588690c6d022600a80530f12194c025802b0f22230c04485090bd6083c1178d7d11c1022600a878903a23aac329802b0f2217c41e18793087e022444a89bf05ba2142044c6fb0dfe1c4c3b784bb050e184203fc7fd028e1fe2035c43f0ffa07dc3f84057887e05dc1e5404b80ae005401587910be20f0c3c9843f1186012c2ed840d0eda22543b2812b0df61c4c0e88789027e014c0bb404b802a00ac3c885f10f2610fc035804b175a0f9c17e83650ca6213404d87010dfe0e0c3b789c70491012e03f801500d6012c0158791090619b41f288bb11f60814085819f188e002c0548f2d0c7a17645c5883f0ede1bfc04d407f802a01ac01587910be21e4c21f85dd0bc208a43f282010eda18dc09584830cda0f9447d883f02ee026a035c3e90906121445d866b11e1015e00a822f0822010c5488a8f0412120c0a440538ca603040c640338be2226a00dc3c30e8d005600d801503c21e4c3cd8641048e10fc019878900c61e441e1845100a601ac044807f0d461bac31180570c3d02261e1843f01032204194407f8df61af40638aa880d71e24031879107860784159865f012e09745c5815f0ed21a8c375862300af0654210842301560e14141405380661e240318791003600543c9879b0c82091c21f85cb00a6015c2868cd70ff21bfc32f876f12ca025a029c79b0b9a16dc019878900c61e441e1801b002a1e4c21f835500d6031c3de80810f16197c02984fb10bd01ae00a83550f3617342dd80330f12018c3c8879300d61e9c3de82210bf901ae00d84ff00661e240318791078600543c9879b0c82091c21f809d00d6012c14e8895040e1bfc2ee82290ede04a42af8038806700cc3c940578f36172c4e980c70f59013616f879a80371e4c00d8789006704b43cd401b8f26005401987730e4a1da4375876f0dfe1e6c123801b03c2190421f823b00c61e443cc83c308a2335c210842312860d3c02b804d00f2188c30f8195015615142a889b305060acc22f404d848e1e4c00a80330ed21bac3cd80630f2211441e1843f084601dc210834f0c821dcc392876f0dfe1e644a18cd70b9a0134114859305720a24760825b01d601fc0638ec91b12200417983c680ff1e6c2e585cd0f22335c1e18825112a161c3d3404d8f36172c026879080af091c3cd80630f22114421180770c822d8469b85cb009b1994026808900a620941aa879c80a71e6c2e680c7045e36240578800809b1e8c063886a80671e6c3cc81af0f12018c2028790803719040294015802a015c3c8804d1bbe1e4c21f80330f261e6c22883c30c82091c21f861f0a8a006c37d86ff0dd61dbc2108c2700720d3c297852480371e4c21f801a809b1e4c3cd80570f2211441e1804d002a1904123843f099601fc2c580d10ede1da437f86a30dd610841a780d5025603a42e7845701e617dc28b8aac81d326fc3e740d58cbe13fc003855f15322c6c292853914fa11ec08c88990435034632f84ff0c82309c01c852f000e157c58d85a910922b3c08c80eb0a5101fe265879b08a20f0c3208247087e22b403f80790a26034420281450fb61bec22b85f681a31e6c2288641087e1dbc3b986ff0e4a1d040a2407f8efa1dec37f82bd080a051203cc03712a600e202bc7930f36190402b4027800e009a02bc0630435013600a87930f361904123843f009a015c3c8806300f213643ba82bd07da19ec03f806309b21e243cd8641048e1f3c3f8880103a6229c3d28411017b0844356407f8f2610fc3cd8641002a015c3c8833f00f1015e026879b0c82091c21f845100fe0ffc4df86f70dfe1c7c3b784970c22015c6ef8623056e1e2a03fc7cf08b21fc202bc4cb0f361904123843f080a269402b84510786173c22b84590bee1fc437d89be809b1e6c320843f0ef60af403c804d0f2101e6123861100c63aaa026c43f00671df437f801b937e1e3200ac7930f3610fc00d80251bbe1e442288079002a325c3c540158f26006c3cd80250f2211441e18ddf0c82091c21f80150ed21a8c375861f0c4606542108423070a013200ac07900661e4c00a801b11961e6c012879108a20f0c3208247087e2e2c03f87370f1d01fe2c58ddf0f36188c0148ec680f3006c01280330f26232c284879b0f2211446ef8641048e10fc32f8dc5141235f43c480d10c3e188c2a28273168207040dd807f1716097403c407f9afa1bba03ccc270a5e16a41d983ad002e008c03f825480af271c3e640338f26005400d8033004a1e441e1843f00ae1f0c3eb89c50f59015e3c9801b006612ec2068793002a006c465858b0f3600943c883c31bbe091c0a082b316d2083c3c384bb0c8210fc0e7872702a203a43ce403391961e6c3208247087e37143c582e50f0d00a625d82650f9a1ee40e7821301dd006e281806b0036140c00a87930f361904123843f021a275c014807905be018c019830d0612015c30f86e10a8a13841b081630231015e3c9879b0c8200a4029c2df00c61e443bd82bd008310143cc40338aba137c27180eb0a8a15cc62385210d5d)))) (q (q (ReplayFast.packedGroup 6 0x242098583001200d4123879b001a0024209813700c61e4421e8035048e1e6c330801100020b546ef81cf0f3218fc0378213014e005411a801916421b9c12a825902ba055a00cc0630f2210f41e18009006a091c3cd83e90886113401880230ef60a2c0b18256802b198420980350bd62bcc00a8443004500565798e29004628d4340400184520a2404b8207040a09a40008ec30536046a008c0090cc2018c3c8843d078600d4123879b00261ae4008401384520a2404b8207040a099c134800104b6067c4b040118eca04ac02282d4801b158c0418798801300243ca800d002a00ac3c88793028e1e62006c00d0012006c00a802b0f220f0c3c9843f00220064461801280330ab44dd40118ca600ac3c885f10eca127439e8561089a19b404280110c6a0684755852f0a5a18541a78b0c8027005401587910be20f0c3c9843f0ea61dbc156878904c61854329852f02561584008400d8012006c00a802b0f2217c41e18793001a162c00983f308aa1012009cd790fa2041c0438a84801b003400d80091af2005401587910be20f0c3c9843f0f32004c00c87d1010e1fcc0e787131b8a1bec4df88008033004c0068799003600246bc810d002a00ac3c88793087e0fcc00c87630be20f0c21f87d70ff2073c4df86fb0dfe29d4375876f0eca10842b08659069e14946de80f680331e346e2878a8027006c004801500561e442f883c30f2610fc009879307e6193c00a802b00661e42009cd790fa2021c0e78b3d138d00363c18d7d0036005401587910f26335c382869d001a06dc00c400d802a00ac3c887830f26335c37d81eb021a006c21f85f10dfe1dbc4e38a530466195c1e180091afa2ba46bc84bb00b605446ae89bb03860424421828f141e1d9a004c01300120034086801b002a007401781171ab900be009801b002a04cc0958009001a35f401587910be20f0c3c9843f13310076009800d021a002400d801500561e443c9811700823572009c009001a35f4086801b002a00ac3c885f107861e4c21f84ff00a63572006c009002a00ac3c885f107861e4c0068505005e04ac2c3801300a2047400e40138026002400a800d0b0e00bc095802b0f2217c41e187930ace227400e865705320152009c015001a161c017812b001200ac3c885f107861e4c00985670af615f401185ad003a195c02a401d8286015a009c00d0a0a00243c980150b0e050c017812b00561e442f8843f00a204740bb88e8801b00540048013023a195c391849d0b0e04ac3c487930286006c00a802b0f2200dc00686c10272199c3d2821505ed004e00a8587023a00ac3c88793003a325401b8012803b00540048587023a02b401587910be20f0c3c9843f0ad607dc0c54013815a17c421f812b0d8200e40bb8771028a25ec06940098076140c20c821d002a00ec00985030832045c00e804b046e002407f863b19d215ec69784dd107d004e32b801280971e4c00a803b0a06045c3cc864b003604cc01b802b0f2217c421f804b18f100ee00e801500561e443c9803b009e1e64020c64b0081013e329885c808317c41e1843f0081012e56e80388077007400a802b0f2217c43c9841100aa2c8c0e3811d0c7a195c2ec857d07c633a404987990d820e6422683610152030409581c8803b005401587910be21e4c21f804b009e10440e38021003a15f414b8155034a0684182811d1a720d8401d8798809f012c00a802b0f2217c41e18793087e013c31e865300821e62027c04b150e005401587910be20f0c3c9843f009e141404683010f32014e325899a809f012c543810d0036005401587910be21e4c21f800f009e13fc2f085df0f323d1432580b317d215ec0658af112a21e24132884300d5013e01587910be202340278301132e151461987990d8204ac14c864b016e0722025c01b002a00ac3c885f10f2610fc28185870266045c01b812b0f3224cc325876f0dfe012c0578a03046a273463c404b8a06045c3cc81330b0e00ac32b862d09be13841868351054602e4061878913f6273405f4041950e266a01dc505006e00e44f1864b09d201fa00dc0150096006c01d804100a60a7c14a862f0f1207fc117812b015e00ac3c885f1009e0d5427484ff01161e64056811080a700ec00d822f0096014c2ec813d02d9014e00a804b0036023c117809a8083023c117862b0c62026a01dc04b003608bc00a803b0af622ec0b6403b8096005402988bb03ca005402982951a4e012c68f8793087e18f432980410ede1bfc01d407f8256034a01dc01b002a1e4c025808f087e0a9c0158791078600ec39740538c76005200dc04b002a006c12680150096006c03f80530c7501fe2bd857d004627945d4405391760c5c10183ee808300ac3c885f11e85006e3c9843f002a012c00d805300fe00ac020879080ff00ac3c885f10c1a14bc11f4053813a0474056401b8f2610fc6be80150056006c3c8404b802a00ac3c883c30f2610fc03f83f10e8e01fc04485e9002a18f40258053013a00ac3c88793087e00ac5c5887904ba0a7c11582c6811302242f1807e811300540258053013a022401587910be20f0c3c9843f018e0a7c3c48eab03a203343b78615015606e2066c6ff0ea612ec64240c7802a012c04d405380fe1064029878c818310fc32588751285014e025801500561e443c9843f137e) (ReplayFast.packedGroup 6 0x8e420b81cb002e036c098852711261474177867f0962004623385a0800f001c00480350f360034321800b048e00943c883c3087a006411682370466377c3e680110ff2073c7b64019801200d43cd800d0c8618f40058019095a142c3f887f90bd6322c20484808033002401a879b0d720032008c7a308061fc2006c00b001200d4123801b082e006400780110cba007400f800d09fe17ac107822f004605a427084df004214bc0d2819f096202a4177860f0a5a1dbc4c186c30eb6094c4824023801200d400e801b0022197420b800d09fe17ac11789d700160064007801f048e1e6c2a2855f019e04ac3bd82bd033a339c3c480630f21008627084df02320014258400d8012002c00d8019001e004400e801f0cba162c20b8035048e1e6c0128d890f2210f4006822f0bd6009c01580231a2e00841d7802d142e036c03a80a3097100b62938cbd0b5d008e013848d004600a406d8565142e37244e7852680571a7c0958e32805301d42d184b7030e028c774402781ae00fc039401f8cba105c48780df046a01cc00f80271e8a031417385a51abd009e11a80df0cba032445a401f882e037c11a8073163a197400f83af116a357c25c839707361d2405182f1182e3b2200ec009002219742c5800b0032003c00d8035048e1e6c052801d004a1e4401380431bbe003411a8b1d0006008c1d7846f0815000e06f8043037620f417381b10142047c0d080ed00063c62013c01d004a1e44004801b014a00442c5800b0032003c20b8035048e1e6c1f4846f03c6377c33b800d87861a7c3ca84bb00190076004801b014a004432e800b0032003c20b84ff04f6155448785eb0db20c1401184e1041e00f423d884907d21294297806d084e30943c440118032002400d8417001600d4123879b0f3200740138029014a00cc011802b046a178436e8305012602a429b802d0022219c0bf83608057002400d8029014a00740198023004e002c00c800f082e00d4015802f0062053c0cf81a3006e0914038892f084e1e443c484d9087a2c2a01bc009003600a4052801d0066008c018819f003203c4005802b19aa3a4c755812b002100ce23781de806300bc05480090016006c00c801d005200ac0138799082e00d4123879b005a00c42978527025500c600480350f36091c005801b082e00643cc801d004e00a4015802d005e004463482de8023002401a82470c1e1dbc4c782bd0016006436081c90052009c00d8799082e00443cd402d8d8215d40958ded03921dbc15e802c805f0024005801b00320074014802b004e1e640078417006a091c3cd8f450c0e2dfc6b382ab055e34e403181a102060d843b782bd0f1a00b64c780108057003c20b866101be223c58e809100e6280423783e500461324015806106a2139a015c661082e096c0344029804e006c3cc800b0032003c0048417006a013401888b50cc2037c11a8f45016a00b2013c01d00361e640058019001e002420b80350f3608bc07a82df00620ae414480e7163a04541348178803b1e6400c800b001200d43cd802500de1d443c8843d0a450066004801b006a1e6c00c82c3005d004657c854f00221fea00dc01b00321e4421e800b001200d4123879b003a009c67386f90ed2100c014880b0ea2001c1aa812310121f3c66184bd0b9e073c071402980321e4400480350f361be420183f1087a002c32e84ad0a161fc42f5821f045a0d6a013c0190f2210f41e188810256001c29b80190f2210f41e1800b0012089401484ad0fe2009c3fc4029901620bc013c40301f9007600d80190f2210f41e1800b001200d43cd83cf0dfe1dbc1128ce70f4614dc25687b08037002c00480350f3600743c883c3087a21fc3b78ce70a6e062c32e801b036e1fac0e7822303b500763c1801d0ede1b0c031878904c60744005802715d6100c3dd401d80c61e240128009006a1e6c0d38c1f0f3214bc095865d09fe0072013c0630f12098c0e88025001200d43cd86ff0d8622bc57581b710fa06a4204867103f9007611880fa80371e4421e83c30016002401a879b12c60ca45c5878904ba025c30940158abe2c6c54c81cb1576323c449400d887a00a42bf86108017002420980350f3600343c4801d008e197428485eb033a098c384800b00ba08b452a801500321e440338b7b00561e9a00cc02700490056004801d001604d400a8790801714241db80470a9a321c00d800b08de11cc00c8a9e8057074410f81d50f1d00760048035001a1e6c35c804c801b002401a879b00c6003400e86b9001200d43c8843d0f3600ac3cc4031801200d43cd8c8300c61e4421e83c3048e044c3b486a30dd600c422d85cd174601f403c8421084609cc2a2834f00ee149412a81850eb500be3c8802f0f3100c63de838d0fe500be21e802b87862204089401d80c6104c02383b70cba006c00e84af096e03840c38b03013e02e45ba401d8826011c32e85090bd600740318035091a286405d845f0b32040200ec3b7003e03845118cd314dd006e28483b70132321c0da839b0761003603187910012104c0068047076e19742848137002a19cc643800b08e62cdc00cc06500460ddc1eb4015801200d43cd878b087a0f0c040400d8012018c3c8843d082600d4123879b001a153464185870ac60ca415e813700220b54158807a8023073c13c80bc801b)) (q (ReplayFast.packedGroup 5 0x18243c880630f120744008805f0b9a074400f86828023170c1e086df1002246c3d34005801200040958035048e00143c880630f12098c30a876f0d86077443f400580120004095800d0c7a00d4123841d0786004c3c4826311021852001c017000204ac00480350f36003431f863d0016091c3cc80050f220bec00a87651b121a7c001801d100e004c0b98010802b00143c8843d002e0bec00480350f36002c006863f0f320004095824709fe243c0fe805f0662116c00a87170ede1df458c861500ee0974131801b0f12008e12a8259051a227c09884e08037002401a82470f36137c2ae84e30a8a03ac31482730151005617d887e800b002401a879b0016003431f8799002e0004095863d048e009403184ff0f1217ac48781fd033a098c1078709002a137c2b4855d000a04ac08280d908da2b142598429003500561988ee304c60bf400a801b089a2b8c0be88010f7a008634987a6803710b421b810e802f000400480350f36003431f863d0812005c012846700661e641f384ff062a02542f540178f2210f41e1800900161024000812b006a1e6c006863f0c7a091c00b801b0f3213fc48781fd066200843f581cf0e261bec1e7402180160f0c000801f897a1ebc3e288c9101100761e187eb039e0e9a00dc2330a0a17aa00bc017003312b43cc40178eca1e441e1863d006a091c3cd87990006201c2e58011039e1fac0e880130f1100461e187130e521bec5178226801f0bec22d8363024d001e004800d006a1e6c321878a8003001c00480350f360034321863f0c7a002c12387990022009434f87910786000420b80030fe21fe464584bb0b961fcc26287290e26073c243822f01e9000e20b8025001e08d458e890f01be01cc01480c5003e000c57f4001801200d43cd800b000e003431f8799002200943c883c3100e172c21e86430c7a091c0128791078612ec00b87a50fe21eec1108617004a000200bc4bb004a1e441e180170f461e740f787290e2600060e88000802f12ec01287910786232420180b10f7229d4000c789039e00043f540118022001c006863d0016002401a879b0abe13fc58d84df0bd60bf40e583f1082e102400a88931576018c3c882fb087a017c2e6845b0d110056024820a8023001c00480350f36003431f800b002e08d411480110f62202c3ed869300b1004600b8229000e003431e800b0012157c27f8b1b0d2e137c098801119e6224a008c55f09fe08a458d81310a4e285c06e853b00c619fc00a85e30021005e0038009006a1e6c00686430c7a002c64187f10f7213fc58d84fb01f2005c11786850f46171c479401789fe157c26f86971636) (q (ReplayFast.packedGroup 2 0x2401a879b001a18fc00580190012000c20b8017001600440028001078221c436f8021100100060048003082e002c01a879b002e004400283310bbe0fc4000812b048e017c43f87170ede1df430a825d04c61e240318791001e116c58c801b00ee008a008c009082e0004095800d001600d4123879b087a) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1650183 : (runProg 6 (evenMask 217) (s1650183,get4 s1650183 0) p1650183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h2 h60 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R u2 Z3907 2) u90 90)
  have u42 := (R (R u2 Z3917 2) u106 106)
  have u50 := (R (R u2 Z3925 2) u114 114)
  have u62 := (R (R u2 Z3935 2) u126 126)
  have good : Claims4 f s1650183 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1354,(R u42 Z2236 42),(R u62 Z3166 62)⟩,⟨Z610,Z1553,Z2424,Z3384⟩,⟨(R (R Z919 u3 3) u17 17),Z1763,Z2680,Z3712⟩,⟨(R u70 Z1103 70),(R u7 Z1967 7),Z2854,Z3885⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4136,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u26 Z1389 26),Z2297,Z3233⟩,⟨(R u70 Z676 70),Z1575,Z2465,Z3443⟩,⟨(R Z950 u67 67),(R Z1798 u67 67),Z2736,Z3760⟩,⟨(R u71 Z1150 71),Z2005,Z2899,Z4018⟩⟩,⟨⟨Z507,Z1434,Z2357,(R u62 Z3267 62)⟩,⟨(R u71 Z727 71),Z1609,(R (R u50 (R Z2562 u34 34) 50) u58 58),Z3564⟩,⟨Z996,Z1844,(R (R Z2804 u114 114) u126 126),Z3805⟩,⟨Z1204,(R u57 (R u42 Z2067 42) 57),(R u57 Z2925 57),Z4040⟩⟩,⟨⟨(R Z552 u4 4),(R u62 Z1485 62),Z2401,(R u124 Z3309 124)⟩,⟨(R Z786 u72 72),Z1635,(R (R Z2642 u113 113) u123 123),Z3610⟩,⟨Z1043,(R Z1900 u69 69),Z2834,Z3856⟩,⟨Z1322,Z2201,(R u124 (R u122 Z3093 122) 124),Z4078⟩⟩⟩,⟨⟨⟨⟨Z187,Z4108,Z187,Z187⟩,(R (R Z1372 u89 89) u123 123),(R u124 Z2255 124),(R u62 Z3174 62)⟩,⟨Z619,Z1561,Z2432,Z3390⟩,⟨Z928,Z1775,(R u124 Z2690 124),Z3718⟩,⟨(R u7 Z1116 7),(R u7 Z1977 7),Z2858,(R u2 Z3911 2)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4143,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u124 Z1408 124),Z2311,Z3237⟩,⟨(R u7 Z697 7),Z1581,Z2475,Z3500⟩,⟨(R Z973 u18 18),(R (R Z1825 u4 4) u34 34),(R Z2750 u125 125),Z3775⟩,⟨(R u71 Z1156 71),Z2040,Z2906,Z4023⟩⟩,⟨⟨Z516,Z1450,(R (R Z2380 u106 106) u126 126),Z3274⟩,⟨Z735,Z1613,(R (R u50 (R (R Z2567 u18 18) u34 34) 50) u58 58),Z3570⟩,⟨Z1001,Z1849,Z2808,Z3826⟩,⟨(R Z1213 u72 72),(R (R u42 (R Z2138 u34 34) 42) u58 58),(R (R u57 Z2929 57) u58 58),Z4047⟩⟩,⟨⟨Z570,Z1510,Z2410,Z3320⟩,⟨(R u65 Z824 65),Z1639,Z2647,Z3619⟩,⟨(R Z1053 u69 69),(R u70 Z1938 70),Z2838,Z3873⟩,⟨Z1334,(R (R Z2219 u105 105) u123 123),(R u124 Z3097 124),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4124,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 Z1376 26),(R u124 Z2259 124),(R u62 (R Z3181 u58 58) 62)⟩,⟨(R Z628 u69 69),Z1565,Z2437,Z3427⟩,⟨Z935,Z1783,(R Z2696 u114 114),Z3724⟩,⟨(R u7 Z1127 7),(R u71 Z1993 71),Z2869,(R u2 Z3921 2)⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4157,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,Z1418,(R (R Z2325 u105 105) u125 125),Z3257⟩,⟨(R u7 Z704 7),Z1586,Z2483,Z3509⟩,⟨Z978,Z1832,(R u50 Z2754 50),Z3782⟩,⟨(R (R Z1186 u8 8) u22 22),Z2048,Z2910,Z4028⟩⟩,⟨⟨(R Z525 u67 67),Z1468,Z2385,Z3284⟩,⟨(R (R Z763 u8 8) u14 14),Z1620,Z2616,Z3577⟩,⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z1866,Z2814,Z3830⟩,⟨(R u57 (R u26 Z1223 26) 57),(R (R u42 (R (R Z2143 u10 10) u34 34) 42) u58 58),(R u57 Z3013 57),Z4067⟩⟩,⟨⟨Z577,(R (R Z1533 u90 90) u126 126),Z2414,Z3328⟩,⟨(R (R Z892 u66 66) u90 90),(R (R Z1687 u105 105) u113 113),Z2653,Z3653⟩,⟨(R u70 Z1089 70),(R u70 Z1946 70),Z2843,Z3877⟩,⟨Z1342,Z2223,(R u62 (R u57 Z3111 57) 62),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z4131,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1381,(R u124 Z2269 124),Z3211⟩,⟨(R u70 Z668 70),Z1570,Z2459,Z3434⟩,⟨(R Z945 u67 67),(R Z1794 u67 67),Z2721,Z3756⟩,⟨(R u71 Z1142 71),(R u71 Z2000 71),Z2885,(R u2 Z3931 2)⟩⟩,⟨⟨Z501,(R Z1422 u90 90),(R u42 Z2330 42),(R Z3262 u123 123)⟩,⟨(R u71 Z720 71),Z1595,Z2487,Z3519⟩,⟨Z988,Z1837,Z2782,Z3789⟩,⟨Z1196,(R Z2059 u72 72),(R u57 Z2921 57),Z4035⟩⟩,⟨⟨Z534,(R (R Z1479 u89 89) u125 125),Z2393,Z3299⟩,⟨Z775,Z1628,Z2626,Z3591⟩,⟨Z1035,Z1886,Z2823,Z3839⟩,⟨(R (R u26 (R Z1292 u10 10) 26) u58 58),Z2191,(R u124 (R u122 Z3089 122) 124),Z4072⟩⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z1541,Z2419,Z3337⟩,⟨Z898,(R (R (R Z1744 u66 66) u106 106) u114 114),(R u50 Z2660 50),Z3689⟩,⟨(R u70 Z1097 70),(R u70 Z1951 70),Z2847,Z3881⟩,⟨Z1346,Z2228,(R u57 Z3118 57),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1365,(R u42 Z2238 42),(R u62 Z3167 62)⟩,⟨Z613,Z1555,Z2425,Z3385⟩,⟨(R (R Z924 u3 3) u17 17),(R (R Z1772 u3 3) u33 33),(R u124 Z2681 124),Z3713⟩,⟨Z1105,(R u7 Z1968 7),Z2855,(R u2 Z3903 2)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4139,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1392,Z2299,Z3234⟩,⟨(R u70 Z677 70),Z1576,Z2466,Z3446⟩,⟨Z951,(R Z1820 u34 34),Z2742,Z3761⟩,⟨(R u71 Z1152 71),Z2011,Z2902,Z4019⟩⟩,⟨⟨Z510,Z1436,Z2359,(R u62 Z3268 62)⟩,⟨(R u71 Z729 71),Z1610,(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3566⟩,⟨Z998,Z1846,(R (R Z2805 u114 114) u126 126),Z3806⟩,⟨Z1207,(R u57 (R u42 Z2070 42) 57),(R u57 Z2926 57),Z4042⟩⟩,⟨⟨(R (R Z553 u4 4) u10 10),(R u62 (R u26 Z1488 26) 62),Z2404,Z3310⟩,⟨(R Z787 u72 72),Z1636,(R (R Z2644 u113 113) u123 123),Z3614⟩,⟨Z1045,(R Z1901 u69 69),Z2835,Z3861⟩,⟨Z1328,Z2205,(R u124 (R u122 Z3094 122) 124),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4109,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1373 u123 123),Z2256,(R u62 Z3178 62)⟩,⟨Z622,Z1562,Z2433,Z3422⟩,⟨Z929,Z1777,(R u124 Z2691 124),Z3719⟩,⟨(R u7 Z1118 7),(R u7 Z1978 7),Z2859,(R u2 Z3913 2)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4146,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1409,Z2317,Z3245⟩,⟨(R u7 Z700 7),Z1582,Z2477,Z3501⟩,⟨(R (R Z975 u4 4) u18 18),Z1828,(R (R Z2751 u113 113) u125 125),Z3776⟩,⟨Z1158,Z2042,Z2907,Z4024⟩⟩,⟨⟨Z519,Z1451,(R (R Z2381 u106 106) u126 126),(R u62 Z3278 62)⟩,⟨Z739,Z1615,Z2594,Z3572⟩,⟨Z1002,Z1850,Z2811,Z3827⟩,⟨(R Z1214 u72 72),(R (R u42 (R Z2140 u10 10) 42) u58 58),(R u57 Z3010 57),Z4063⟩⟩,⟨⟨Z574,(R (R Z1529 u90 90) u126 126),Z2411,Z3322⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),(R u50 Z2648 50),Z3620⟩,⟨(R Z1054 u69 69),(R u70 Z1940 70),Z2839,Z3874⟩,⟨Z1336,(R (R Z2220 u105 105) u123 123),(R u124 (R Z3103 u123 123) 124),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4126,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u26 Z1377 26),(R u124 Z2266 124),(R u62 Z3182 62)⟩,⟨(R u70 Z661 70),Z1566,Z2450,Z3428⟩,⟨Z937,Z1784,Z2700,Z3733⟩,⟨(R u7 Z1129 7),(R u71 Z1994 71),Z2874,(R u2 Z3923 2)⟩⟩,⟨⟨⟨Z474,Z4158,Z474,Z474⟩,(R u124 Z1419 124),(R (R Z2327 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z706 7),Z1587,Z2484,Z3510⟩,⟨Z979,Z1833,(R u62 Z2755 62),Z3784⟩,⟨(R (R Z1187 u8 8) u22 22),Z2049,Z2911,Z4031⟩⟩,⟨⟨(R Z526 u67 67),(R (R Z1476 u89 89) u125 125),Z2388,(R u124 Z3295 124)⟩,⟨Z766,Z1621,Z2618,Z3578⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z1879,Z2817,Z3833⟩,⟨(R u57 Z1229 57),Z2170,(R u57 Z3014 57),Z4068⟩⟩,⟨⟨Z578,Z1534,Z2415,Z3331⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1720,Z2654,Z3654⟩,⟨(R u70 Z1091 70),(R u70 Z1947 70),Z2844,Z3878⟩,⟨Z1343,(R u42 Z2224 42),(R u62 (R u57 Z3112 57) 62),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4132,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1383,(R Z2271 u106 106),Z3219⟩,⟨(R u70 Z670 70),Z1571,Z2460,Z3437⟩,⟨(R Z947 u67 67),(R Z1795 u67 67),Z2722,Z3757⟩,⟨(R u71 Z1144 71),(R u71 Z2002 71),Z2890,(R u2 Z3937 2)⟩⟩,⟨⟨Z503,Z1428,(R u62 Z2332 62),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z721 71),Z1601,(R u57 (R u50 Z2490 50) 57),Z3522⟩,⟨Z991,Z1839,Z2783,Z3791⟩,⟨Z1198,(R Z2060 u72 72),(R u57 Z2922 57),Z4036⟩⟩,⟨⟨Z537,(R (R Z1480 u89 89) u125 125),Z2394,Z3300⟩,⟨Z778,Z1629,Z2630,Z3593⟩,⟨Z1037,Z1889,Z2824,Z3840⟩,⟨(R (R u26 (R (R Z1293 u10 10) u18 18) 26) u58 58),Z2193,(R u124 (R u122 Z3090 122) 124),Z4073⟩⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z1543,Z2420,Z3339⟩,⟨Z903,(R (R (R Z1745 u66 66) u106 106) u114 114),(R u50 Z2663 50),Z3707⟩,⟨(R u70 Z1099 70),Z1952,Z2849,Z3882⟩,⟨Z1347,Z2230,(R u57 Z3122 57),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4105,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1370 u89 89) u123 123),Z2241,(R u62 Z3168 62)⟩,⟨Z616,Z1558,Z2427,Z3386⟩,⟨Z925,Z1773,(R u124 Z2682 124),Z3715⟩,⟨Z1110,(R u7 Z1974 7),Z2856,(R u2 Z3905 2)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4141,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1406,Z2304,Z3235⟩,⟨(R u70 Z679 70),Z1578,Z2470,Z3469⟩,⟨Z958,(R (R Z1823 u4 4) u34 34),(R (R Z2747 u113 113) u125 125),Z3762⟩,⟨(R u71 Z1153 71),Z2028,Z2904,Z4020⟩⟩,⟨⟨Z512,Z1445,(R (R Z2376 u106 106) u126 126),Z3272⟩,⟨(R u71 Z730 71),Z1611,(R (R u50 (R (R Z2565 u18 18) u34 34) 50) u58 58),Z3568⟩,⟨Z999,Z1847,Z2806,Z3823⟩,⟨(R Z1210 u72 72),(R u57 Z2076 57),(R u57 Z2927 57),Z4043⟩⟩,⟨⟨Z561,(R u62 (R u26 Z1494 26) 62),Z2406,(R Z3314 u126 126)⟩,⟨(R Z789 u72 72),Z1637,(R Z2645 u123 123),Z3615⟩,⟨Z1048,(R Z1904 u69 69),Z2836,Z3866⟩,⟨Z1330,Z2214,(R u124 Z3095 124),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4112,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R Z1374 u89 89) u123 123),(R u124 Z2257 124),(R u62 (R Z3179 u58 58) 62)⟩,⟨Z625,Z1563,Z2434,Z3424⟩,⟨Z931,Z1778,Z2692,Z3721⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),Z2862,(R u2 Z3915 2)⟩⟩,⟨⟨⟨Z448,Z4153,Z448,Z448⟩,(R u124 Z1410 124),(R (R Z2323 u105 105) u125 125),Z3246⟩,⟨(R u7 Z701 7),Z1583,Z2479,Z3503⟩,⟨(R Z976 u4 4),Z1829,(R (R Z2752 u113 113) u125 125),Z3778⟩,⟨Z1163,Z2043,Z2908,Z4026⟩⟩,⟨⟨(R Z521 u67 67),Z1457,Z2382,(R u62 Z3279 62)⟩,⟨Z758,Z1618,Z2601,Z3574⟩,⟨Z1003,Z1851,Z2812,Z3828⟩,⟨(R Z1215 u72 72),(R (R u42 (R (R Z2141 u10 10) u34 34) 42) u58 58),(R u57 Z3011 57),Z4064⟩⟩,⟨⟨Z575,(R (R Z1530 u90 90) u126 126),Z2412,Z3324⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),(R u50 Z2650 50),Z3645⟩,⟨(R Z1056 u69 69),(R u70 Z1941 70),Z2840,Z3875⟩,⟨Z1339,(R Z2221 u123 123),(R u62 (R u57 Z3106 57) 62),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4127,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u26 Z1378 26),Z2267,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u70 Z664 70),Z1567,Z2456,Z3432⟩,⟨Z939,Z1786,Z2704,Z3735⟩,⟨(R u7 Z1130 7),(R u71 Z1997 71),Z2880,(R u2 Z3927 2)⟩⟩,⟨⟨⟨Z484,Z4161,Z484,Z484⟩,(R u124 Z1420 124),(R (R Z2328 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z714 71),Z1589,Z2485,Z3512⟩,⟨Z982,Z1834,(R u62 (R u50 Z2758 50) 62),Z3786⟩,⟨Z1191,Z2051,(R u57 Z2919 57),Z4033⟩⟩,⟨⟨Z527,(R (R Z1477 u89 89) u125 125),Z2390,(R u124 Z3296 124)⟩,⟨Z771,Z1626,Z2619,Z3579⟩,⟨Z1032,Z1880,Z2818,Z3835⟩,⟨(R u26 (R (R Z1290 u10 10) u18 18) 26),Z2179,(R u57 Z3015 57),Z4069⟩⟩,⟨⟨Z579,Z1535,Z2416,Z3333⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R Z1742 u66 66) u114 114),Z2657,Z3656⟩,⟨(R u70 Z1093 70),(R u70 Z1949 70),Z2845,Z3879⟩,⟨Z1344,(R u42 Z2225 42),(R u57 Z3116 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z4134,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u26 Z1386 26),Z2276,Z3231⟩,⟨(R u70 Z673 70),Z1572,Z2461,Z3439⟩,⟨(R Z948 u67 67),(R Z1796 u67 67),Z2729,Z3758⟩,⟨(R u71 Z1146 71),(R u71 Z2003 71),Z2891,Z4015⟩⟩,⟨⟨Z504,Z1431,(R u62 (R u42 Z2335 42) 62),Z3264⟩,⟨(R u71 Z723 71),Z1603,(R u57 (R u50 Z2493 50) 57),Z3545⟩,⟨Z992,Z1841,(R (R Z2800 u114 114) u126 126),Z3801⟩,⟨Z1200,(R Z2061 u72 72),(R u57 Z2923 57),Z4038⟩⟩,⟨⟨(R Z550 u10 10),Z1481,Z2396,(R u124 Z3307 124)⟩,⟨Z781,Z1630,Z2639,Z3596⟩,⟨Z1039,Z1892,Z2829,Z3841⟩,⟨(R (R u26 (R (R Z1294 u10 10) u18 18) 26) u58 58),Z2194,(R u124 (R u122 Z3091 122) 124),Z4076⟩⟩,⟨⟨Z607,Z1547,Z2421,Z3341⟩,⟨Z905,Z1746,Z2666,Z3708⟩,⟨(R u70 Z1100 70),Z1958,Z2850,Z3883⟩,⟨Z1348,Z2232,(R u57 Z3123 57),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4107,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1371 u89 89) u123 123),Z2254,(R u62 Z3172 62)⟩,⟨Z618,Z1559,Z2430,Z3388⟩,⟨Z926,Z1774,Z2683,Z3716⟩,⟨(R u7 Z1113 7),(R u7 Z1976 7),Z2857,(R u2 Z3909 2)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4142,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1407,Z2306,Z3236⟩,⟨(R u7 Z691 7),Z1579,Z2472,Z3472⟩,⟨(R (R Z972 u4 4) u18 18),(R Z1824 u4 4),(R (R Z2748 u113 113) u125 125),Z3763⟩,⟨(R u71 Z1155 71),(R (R Z2033 u8 8) u38 38),Z2905,Z4022⟩⟩,⟨⟨Z513,Z1448,(R (R Z2378 u106 106) u126 126),Z3273⟩,⟨(R u71 Z732 71),Z1612,(R (R u50 (R (R Z2566 u18 18) u34 34) 50) u58 58),Z3569⟩,⟨Z1000,Z1848,Z2807,Z3824⟩,⟨(R Z1212 u72 72),(R u42 Z2118 42),(R u57 Z2928 57),Z4044⟩⟩,⟨⟨Z567,Z1509,Z2409,Z3318⟩,⟨(R u65 Z821 65),Z1638,(R (R Z2646 u113 113) u123 123),Z3616⟩,⟨(R Z1051 u69 69),(R u70 Z1935 70),Z2837,Z3868⟩,⟨Z1332,(R (R Z2217 u105 105) u123 123),(R u124 Z3096 124),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4123,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1375,Z2258,(R u62 (R Z3180 u58 58) 62)⟩,⟨(R Z627 u69 69),Z1564,Z2435,Z3425⟩,⟨Z933,Z1780,(R u124 Z2693 124),Z3722⟩,⟨(R u7 Z1122 7),(R u71 Z1991 71),Z2863,(R u2 Z3919 2)⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4154,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R u124 Z1411 124),(R Z2324 u105 105),Z3247⟩,⟨(R u7 Z703 7),Z1585,Z2482,Z3508⟩,⟨(R (R Z977 u4 4) u18 18),Z1830,Z2753,Z3780⟩,⟨Z1181,Z2045,Z2909,Z4027⟩⟩,⟨⟨(R Z522 u67 67),Z1462,Z2383,(R u62 Z3280 62)⟩,⟨(R (R Z760 u8 8) u14 14),Z1619,Z2615,Z3575⟩,⟨Z1004,Z1852,Z2813,Z3829⟩,⟨(R u57 (R u26 Z1220 26) 57),(R (R u42 (R (R Z2142 u10 10) u34 34) 42) u58 58),(R u57 Z3012 57),Z4065⟩⟩,⟨⟨Z576,(R (R Z1532 u90 90) u126 126),Z2413,Z3326⟩,⟨Z872,(R u65 Z1679 65),(R u50 Z2651 50),Z3652⟩,⟨(R u70 Z1086 70),(R u70 Z1944 70),Z2841,Z3876⟩,⟨Z1341,(R (R Z2222 u105 105) u123 123),(R u62 (R u57 Z3110 57) 62),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4128,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1380,(R u124 Z2268 124),(R u62 (R Z3184 u58 58) 62)⟩,⟨(R u70 Z667 70),Z1569,Z2458,Z3433⟩,⟨Z942,Z1789,Z2712,Z3737⟩,⟨(R u71 Z1139 71),(R u71 Z1999 71),Z2881,(R u2 Z3929 2)⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z4164,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,(R u124 Z1421 124),Z2329,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z717 71),Z1590,Z2486,Z3514⟩,⟨Z983,Z1835,(R u62 (R u50 Z2764 50) 62),Z3787⟩,⟨Z1194,Z2054,(R u57 Z2920 57),Z4034⟩⟩,⟨⟨Z533,(R Z1478 u125 125),Z2392,(R u124 Z3297 124)⟩,⟨Z772,Z1627,Z2620,Z3589⟩,⟨Z1034,Z1883,Z2820,Z3837⟩,⟨(R (R u26 (R Z1291 u18 18) 26) u58 58),Z2180,(R Z3024 u60 60),Z4071⟩⟩,⟨⟨Z580,Z1538,Z2418,Z3335⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z1743 u66 66) u106 106) u114 114),(R u50 Z2659 50),Z3658⟩,⟨(R u70 Z1095 70),(R u70 Z1950 70),Z2846,Z3880⟩,⟨Z1345,(R u42 Z2227 42),(R u57 Z3117 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),Z4135,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1387 26),Z2287,Z3232⟩,⟨(R u70 Z674 70),Z1573,Z2464,Z3441⟩,⟨(R Z949 u67 67),(R Z1797 u67 67),Z2730,Z3759⟩,⟨(R u71 Z1148 71),(R u71 Z2004 71),Z2894,Z4017⟩⟩,⟨⟨Z506,Z1433,(R u62 (R u42 Z2341 42) 62),(R u62 Z3266 62)⟩,⟨(R u71 Z726 71),Z1608,(R u57 Z2499 57),Z3563⟩,⟨Z994,Z1842,(R (R Z2801 u114 114) u126 126),Z3803⟩,⟨Z1202,(R Z2062 u72 72),(R u57 Z2924 57),Z4039⟩⟩,⟨⟨(R (R Z551 u4 4) u10 10),(R u26 Z1482 26),Z2399,(R u124 Z3308 124)⟩,⟨Z784,Z1634,(R (R Z2641 u113 113) u123 123),Z3609⟩,⟨Z1041,Z1895,Z2833,Z3854⟩,⟨(R (R u26 (R (R Z1295 u10 10) u18 18) 26) u58 58),Z2195,(R u124 (R u122 Z3092 122) 124),Z4077⟩⟩,⟨⟨Z609,Z1552,Z2422,Z3382⟩,⟨Z907,Z1754,(R u124 Z2678 124),Z3710⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),Z2853,Z3884⟩,⟨Z1353,(R u42 Z2234 42),(R u57 Z3124 57),Z4101⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650183 ok1650183)
