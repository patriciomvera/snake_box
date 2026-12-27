import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2477974 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16980484317) (lf 155655) (lf 155655)) (node (lf 7315365933) (lf 1187847) (lf 7315365933) (lf 7315365933)) (lf 5436448837) (lf 141302345441489)) (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 33539064487979) (lf 13423247432) (lf 33539064487979) (lf 33539064487979)) (lf 8855446076609906933904) (lf 7584161865)) (node (node (lf 10404224882845128286226) (lf 3260741) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691421857) (lf 123159530176596) (lf 106115691421857) (lf 106115691421857)) (lf 136904298930389) (lf 9298240007368016167116)) (node (node (lf 87650737709102135901454371) (lf 3375473) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 118210990497987) (lf 53332690034775) (lf 141303419347177))) (node (node (node (lf 1089541) (lf 14093884494345342271550) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 15301640199) (lf 4228259887) (lf 4228259887)) (lf 15906611405) (lf 7181459491)) (node (node (lf 5570224147) (lf 3522835) (lf 5570224147) (lf 5570224147)) (node (lf 1548349) (lf 14362787926) (lf 1548349) (lf 1548349)) (lf 102762974726246480931749908) (lf 1117024664621449416)) (node (node (lf 4093878293) (lf 3490127) (lf 4093878293) (lf 4093878293)) (node (lf 5570601027) (lf 139652339056726) (lf 5570601027) (lf 5570601027)) (lf 12765570287955624935450) (lf 61030076833871)) (node (node (lf 1026919682631049348) (lf 3187075) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 48933166964805) (lf 105785658228184424395685918) (lf 958515))) (node (node (node (lf 1630343) (lf 141304358969585) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 1491089) (lf 16040583343) (lf 16040583343)) (lf 14966989007) (lf 129757943210148)) (node (node (lf 117110136348821) (lf 3457315) (lf 117110136348821) (lf 117110136348821)) (node (lf 139101174472861) (lf 125356808634426) (lf 139101174472861) (lf 139101174472861)) (lf 103366625961301253300994070) (lf 62129722712165)) (node (node (lf 4228128799) (lf 3359067) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (lf 51133398294557) (lf 131407411994831)) (node (node (lf 401445) (lf 57349) (lf 401445) (lf 401445)) (lf 128107132035269) (lf 9371954918371161194702) (lf 140754200363224))) (node (node (node (lf 253969) (lf 9482770506747171700960) (lf 253969) (lf 253969)) (node (lf 1378133375235407890) (lf 15302008932) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 62128917192777) (lf 131407143297191)) (node (node (lf 963870386419851398) (lf 3440955) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140200686117051) (lf 2031808) (lf 140200686117051) (lf 140200686117051)) (lf 48934106603593) (lf 110016382146554406048989228)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 138554572243056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139103053766869) (lf 70926084186193)) (node (node (lf 129204361715875) (lf 14630821978) (lf 129204361715875) (lf 129204361715875)) (lf 120410416455883) (lf 106390194929471084095471648) (lf 2072701)))) (node (node (node (node (lf 548899) (lf 1153060608667254972) (lf 548899) (lf 548899)) (node (lf 12684992683) (lf 1490951) (lf 12684992683) (lf 12684992683)) (lf 7315497029) (lf 9445746397716005191840)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 34638576115739) (lf 15033860192) (lf 34638576115739) (lf 34638576115739)) (lf 5704933443) (lf 136905372803303)) (node (node (lf 102814874558611) (lf 3227975) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744801) (lf 131955623329876) (lf 141300197744801) (lf 141300197744801)) (lf 1117015867454570708) (lf 9298226494919463764140)) (node (node (lf 93469629776035) (lf 3482023) (lf 93469629776035) (lf 93469629776035)) (lf 127008023060679) (lf 69825498701911) (lf 141303419314385))) (node (node (node (lf 565253) (lf 141304358887647) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 15704342535) (lf 4228243495) (lf 4228243495)) (lf 5436465223) (lf 64328208785445)) (node (node (lf 10403094675) (lf 3375385) (lf 10403094675) (lf 10403094675)) (node (lf 1423205656064000028) (lf 15436529766) (lf 1423205656064000028) (lf 1423205656064000028)) (lf 119311307415701) (lf 59930565173323)) (node (node (lf 10805813403) (lf 3342673) (lf 10805813403) (lf 10805813403)) (node (lf 97322144410151951708749891) (lf 128657491050586) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 14832853195) (lf 69826438291535)) (node (node (lf 6912598055) (lf 3416479) (lf 6912598055) (lf 6912598055)) (lf 99135754527527676485877828) (lf 140202833862875) (lf 811091))) (node (node (node (lf 368657) (lf 141304358904001) (lf 368657) (lf 368657)) (node (lf 62125695688749) (lf 1573009) (lf 62125695688749) (lf 62125695688749)) (lf 16040714443) (lf 1892455)) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (node (lf 9298023808194401697948) (lf 16644522042) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 103367511432038389123694614) (lf 68726792478821)) (node (node (lf 4228112407) (lf 3342685) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 138553766936676) (lf 112713432342723) (lf 112713432342723)) (lf 68725987057749) (lf 9372026984762366017742)) (node (node (lf 32438747504683) (lf 1474565) (lf 32438747504683) (lf 32438747504683)) (lf 8560226109437932765320) (lf 9371954918370892693662) (lf 140754200363224))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (node (lf 12148048020) (lf 15704662122) (lf 12148048020) (lf 12148048020)) (lf 114912858317001) (lf 127558852591782)) (node (node (lf 729111) (lf 3277117) (lf 729111) (lf 729111)) (node (lf 140200686117039) (lf 117661166649416) (lf 140200686117039) (lf 140200686117039)) (lf 5973401673) (lf 132507057873101)) (node (node (lf 106113677910173) (lf 3408231) (lf 106113677910173) (lf 106113677910173)) (node (lf 47833655337027) (lf 139654889193596) (lf 47833655337027) (lf 47833655337027)) (lf 123709890928797) (lf 111225898279995991999184944)) (node (node (lf 1053944578930204834) (lf 15435874309) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129207314784459) (lf 141302345490653) (lf 70926889492573)))) (node (node (node (node (lf 1597573) (lf 69826975227999) (lf 1597573) (lf 1597573)) (node (lf 15906250925) (lf 13422362631) (lf 15906250925) (lf 15906250925)) (lf 13758980293) (lf 6913040483)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 11584834534455804051482) (lf 16107602032) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839151123) (lf 132506789388489)) (node (node (lf 981871590655615122) (lf 3424585) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1153027620231151792) (lf 119861129461846) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1794139) (lf 62129856929871)) (node (node (lf 6778363941) (lf 3424627) (lf 6778363941) (lf 6778363941)) (lf 127008023109831) (lf 52232909938767) (lf 9445818464107210014896))) (node (node (node (lf 1613957) (lf 1153061708313116862) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 2031751) (lf 11879702695) (lf 11879702695)) (lf 6375989323) (lf 107598678058756990325784612)) (node (node (lf 1946329107) (lf 3277083) (lf 1946329107) (lf 1946329107)) (node (lf 139101174472891) (lf 16912924796) (lf 139101174472891) (lf 139101174472891)) (lf 118761551593620) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 3473749) (lf 10805813397) (lf 10805813397)) (node (lf 111063963566275) (lf 139652607492186) (lf 111063963566275) (lf 111063963566275)) (lf 999920078253801626) (lf 132507192090831)) (node (node (lf 127005875298467) (lf 3539325) (lf 127005875298467) (lf 127005875298467)) (lf 99135754527527676485861384) (lf 123710025162911) (lf 8389566565))) (node (node (node (lf 9887797121271134814212) (lf 141304224751809) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 132504104607919) (lf 14228267092) (lf 132504104607919) (lf 132504104607919)) (lf 8781650092566125297862) (lf 108203214782563847118798886)) (node (node (lf 47830836371475) (lf 3195179) (lf 47830836371475) (lf 47830836371475)) (node (lf 69823216705583) (lf 14228652116) (lf 69823216705583) (lf 69823216705583)) (lf 122609976533143) (lf 68726792478765)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 16644882534) (lf 125907840311491) (lf 125907840311491)) (lf 68725718556749) (lf 9372026984762097385646)) (node (node (lf 58827831861283) (lf 12482723845) (lf 58827831861283) (lf 58827831861283)) (lf 1663051) (lf 53332690018337) (lf 2072763))) (node (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 12752183462) (lf 2031761) (lf 12752183462) (lf 12752183462)) (lf 132506252353743) (lf 57731273498697)) (node (node (lf 32437673631771) (lf 3309887) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200551866551) (lf 126457259802696) (lf 140200551866551) (lf 140200551866551)) (lf 6510288969) (lf 130307900350637)) (node (node (lf 1008894837821505680) (lf 3359083) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 56630687899719) (lf 139103053717661) (lf 111225898279994892218925104)) (node (node (lf 3020251173) (lf 16107217008) (lf 3020251173) (lf 3020251173)) (lf 129207314768067) (lf 123710025179297) (lf 14020102025498824900668)))) (node (node (node (node (lf 1335443) (lf 14093889002893308969022) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 14362402902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832771277) (lf 7181492323)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 12819341499) (lf 12483739706) (lf 12819341499) (lf 12819341499)) (lf 102762974726248130400632900) (lf 1117024664621465828)) (node (node (lf 4093878299) (lf 3195211) (lf 4093878299) (lf 4093878299)) (node (lf 1153027620096835744) (lf 128657222615126) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 52232909840411) (lf 62129856897071)) (node (node (lf 125906229502117) (lf 3195253) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489772093574) (lf 69825364451359) (lf 9445818463007429755056))) (node (node (node (lf 581639) (lf 70927023743073) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 17046757502) (lf 12819226795) (lf 12819226795)) (lf 7449862223) (lf 130307766132901)) (node (node (lf 10182981046450943836164) (lf 3490079) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115557138605) (lf 116560715481146) (lf 106115557138605) (lf 106115557138605)) (lf 48934106488855) (lf 16040960235)) (node (node (lf 14832345237) (lf 3424599) (lf 14832345237) (lf 14832345237)) (node (lf 46734412128323) (lf 131956428636256) (lf 46734412128323) (lf 46734412128323)) (lf 68725987057755) (lf 132507192058031)) (node (node (lf 1035927981061849222) (lf 3441023) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 119311039013063) (lf 140202699612375) (lf 8523800679))) (node (node (node (lf 1417373) (lf 141303956250849) (lf 1417373) (lf 1417373)) (node (lf 1080969475564880016) (lf 14630920282) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 62128917192783) (lf 108203214782563297027211302)) (node (node (lf 118209782145171) (lf 3457327) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432213954964602910) (lf 15302393956) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 999917878962077846) (lf 68727060930637)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 16644915306) (lf 125908377215173) (lf 125908377215173)) (lf 123709890977997) (lf 62129856946257)) (node (node (lf 102816082665643) (lf 14228168788) (lf 102816082665643) (lf 102816082665643)) (lf 12175256455500821782594) (lf 70925010313297) (lf 1925339))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 104465886920854) (lf 17046839422) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353737) (lf 7047274569)) (node (node (lf 50031738724379) (lf 3457347) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751548574) (lf 138551887888456) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 123709622509769) (lf 139104396091597)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 98530627489893313900199942) (lf 9298167940976811278492) (lf 132507192107185)) (node (node (lf 4094042157) (lf 16912523388) (lf 4094042157) (lf 4094042157)) (lf 1679437) (lf 141302345474265) (lf 114852675792886373586534460))))) (node (node (node (node (node (lf 286727) (lf 16980484285) (lf 286727) (lf 286727)) (node (lf 90673421238059478307651620) (lf 1187975) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6241787981) (lf 123709622460577)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 33539064487963) (lf 14228553812) (lf 33539064487963) (lf 33539064487963)) (lf 8855446076609772716176) (lf 132506789404901)) (node (node (lf 10404368998033204142098) (lf 3342661) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 141300197744829) (lf 125358553464916) (lf 141300197744829) (lf 141300197744829)) (lf 136903762026697) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 3408241) (lf 11208532131) (lf 11208532131)) (lf 127007083520195) (lf 53332690034767) (lf 132507057856721))) (node (node (node (lf 73733) (lf 17249067247) (lf 73733) (lf 73733)) (node (lf 7449485359) (lf 15301927012) (lf 7449485359) (lf 7449485359)) (lf 8707854109071898132676) (lf 1876069)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (node (lf 68723570860077) (lf 14631223386) (lf 68723570860077) (lf 68723570860077)) (lf 102762974726248130400518164) (lf 1925227)) (node (node (lf 6241361941) (lf 3178833) (lf 6241361941) (lf 6241361941)) (node (lf 6644342851) (lf 123159932829786) (lf 6644342851) (lf 6644342851)) (lf 12765561280206010400794) (lf 61030076833839)) (node (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 48933703852103) (lf 105785658223678075989245982) (lf 974947))) (node (node (node (lf 598025) (lf 141304358969569) (lf 598025) (lf 598025)) (node (lf 8781505959783715651750) (lf 12482723857) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040730831) (lf 1062977070777794724)) (node (node (lf 810733704834072708) (lf 3522851) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 139100905971885) (lf 126456320278586) (lf 139100905971885) (lf 139100905971885)) (lf 103367511432038939215151126) (lf 68727060930667)) (node (node (lf 6375612447) (lf 3391835) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 128658162139236) (lf 55531042086981) (lf 55531042086981)) (lf 68725718605901) (lf 131407411994799)) (node (node (lf 303113) (lf 1105925) (lf 303113) (lf 303113)) (lf 128107668906181) (lf 8265145767599913156766) (lf 17181909224))) (node (node (node (lf 385041) (lf 9482770506747171700928) (lf 385041) (lf 385041)) (node (lf 103915996881045) (lf 15435874321) (lf 103915996881045) (lf 103915996881045)) (lf 101553310987325458780586000) (lf 130857454854342)) (node (node (lf 2214780949) (lf 3473723) (lf 2214780949) (lf 2214780949)) (node (lf 106115691372719) (lf 16913006716) (lf 106115691372719) (lf 106115691372719)) (lf 5973401685) (lf 110016824881924623227781164)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 139654083887216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 121510733455517) (lf 62129722499121)) (node (node (lf 837765199746654370) (lf 15033171973) (lf 837765199746654370) (lf 837765199746654370)) (lf 129206509478091) (lf 106390194929471083827036192) (lf 70926889558125)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906218155) (lf 1491079) (lf 15906218155) (lf 15906218155)) (lf 7315628109) (lf 9445746397716005126304)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 34638576050203) (lf 15302295652) (lf 34638576050203) (lf 34638576050203)) (lf 5704933395) (lf 132506789404873)) (node (node (lf 102815008776339) (lf 3342663) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557105825) (lf 16644735060) (lf 106115557105825) (lf 106115557105825)) (lf 1117012018962530504) (lf 1957999)) (node (node (lf 1351717) (lf 3506545) (lf 1351717) (lf 1351717)) (lf 118211393151171) (lf 53332690001951) (lf 141303419314353))) (node (node (node (lf 1122437) (lf 17114718431) (lf 1122437) (lf 1122437)) (node (lf 7449600047) (lf 16107044871) (lf 7449600047) (lf 7449600047)) (lf 6376005711) (lf 107598678076773038304280644)) (node (node (lf 10403111059) (lf 3408153) (lf 10403111059) (lf 10403111059)) (node (lf 106115557187765) (lf 15704965226) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253) (lf 59930564976683)) (node (node (lf 10537361557) (lf 3375445) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 131956025983066) (lf 13356277955) (lf 13356277955)) (lf 14832853147) (lf 69826438291503)) (node (node (lf 10847144907794593103878) (lf 3441021) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 99135754491495030974873608) (lf 123710025195679) (lf 811059))) (node (node (node (lf 630801) (lf 141304358772929) (lf 630801) (lf 630801)) (node (lf 7583703087) (lf 13422362641) (lf 7583703087) (lf 7583703087)) (lf 14966972615) (lf 61029942616163)) (node (node (lf 2080563219) (lf 3408169) (lf 2080563219) (lf 2080563219)) (node (lf 9298023808194401632412) (lf 138550948364346) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122610110881991) (lf 59930565189709)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 139653278580836) (lf 117111478853827) (lf 117111478853827)) (lf 53332555767837) (lf 9372026984762366017710)) (node (node (lf 32438613270563) (lf 1474693) (lf 32438613270563) (lf 32438613270563)) (lf 8560262138234951729288) (lf 9371950412022486253726) (lf 2089213))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (node (lf 103366241058964) (lf 16107044881) (lf 103366241058964) (lf 103366241058964)) (lf 123709085573325) (lf 130857387475110)) (node (node (lf 270357) (lf 3309885) (lf 270357) (lf 270357)) (node (lf 140200686117023) (lf 119860189937736) (lf 140200686117023) (lf 140200686117023)) (lf 53332287332425) (lf 132507057873069)) (node (node (lf 123708011454623) (lf 3424615) (lf 123708011454623) (lf 123708011454623)) (lf 56629748359235) (lf 139103322218701) (lf 111225344864161882050265136)) (node (node (lf 1053944579064422562) (lf 15436128358) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410416439491) (lf 123710025212065) (lf 68727329235005)))) (node (node (node (node (lf 1204359) (lf 69826975096895) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 14227767303) (lf 12684992677) (lf 12684992677)) (lf 14832738507) (lf 7181475939)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 11584834534455803985946) (lf 2031796) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6107586627) (lf 136904835899593)) (node (node (lf 981886983952629915) (lf 3457353) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1153027620231151776) (lf 123159664394326) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 52233044189259) (lf 62129856929839)) (node (node (lf 99517413499043) (lf 3473779) (lf 99517413499043) (lf 99517413499043)) (lf 7896134315035445444742) (lf 69825364451415) (lf 8892402629997261095088))) (node (node (node (lf 73735) (lf 2105473) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 16912449543) (lf 12819243183) (lf 12819243183)) (lf 7449731147) (lf 107598678076771388835266596)) (node (node (lf 5704425491) (lf 3490077) (lf 5704425491) (lf 5704425491)) (node (lf 103916399665325) (lf 17047142526) (lf 103916399665325) (lf 103916399665325)) (lf 120960574849172) (lf 13355938164705535279146)) (node (node (lf 12684894365) (lf 3490133) (lf 12684894365) (lf 12684894365)) (node (lf 1613893) (lf 125359358771296) (lf 1613893) (lf 1613893)) (lf 1810525) (lf 132507192090799)) (node (node (lf 127005875364007) (lf 3359103) (lf 127005875364007) (lf 127005875364007)) (lf 114912455614661) (lf 140202833862863) (lf 8389566549))) (node (node (node (lf 1286289) (lf 141304224686305) (lf 1286289) (lf 1286289)) (node (lf 132504104607917) (lf 14362001425) (lf 132504104607917) (lf 132504104607917)) (lf 1712209) (lf 108202919607636519910162470)) (node (node (lf 10256777031044682629126) (lf 3244331) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823216705567) (lf 14362869846) (lf 69823216705567) (lf 69823216705567)) (lf 122060287959238) (lf 68727060930661)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 138553901154406) (lf 125908377182403) (lf 125908377182403)) (lf 68725718556701) (lf 9372022478413690945710)) (node (node (lf 10994520702001000833058) (lf 1572869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 58829979623499) (lf 70925010329681) (lf 2089195))) (node (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 12752183446) (lf 16912449553) (lf 12752183446) (lf 12752183446)) (lf 123709085556937) (lf 7047274597)) (node (node (lf 50029859676187) (lf 3326271) (lf 50029859676187) (lf 50029859676187)) (node (lf 140200551833775) (lf 128656283091016) (lf 140200551833775) (lf 140200551833775)) (lf 123709622509781) (lf 139104396091621)) (node (node (lf 1008911880453062800) (lf 3391851) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 56630151012419) (lf 9298167940976811344076) (lf 132507192107241)) (node (node (lf 4094009387) (lf 2031621) (lf 4094009387) (lf 4094009387)) (lf 981897982156300482) (lf 141302345490641) (lf 14020102025498824769596)))) (node (node (node (node (lf 1597587) (lf 14093889002893308837950) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 14630469639) (lf 1433647) (lf 1433647)) (lf 15906513101) (lf 6913024067)) (node (node (lf 3422724115) (lf 3358995) (lf 3422724115) (lf 3422724115)) (node (lf 12819325099) (lf 1573046) (lf 12819325099) (lf 12819325099)) (lf 102762089264516544363790356) (lf 1080992019110461640)) (node (node (lf 2214830101) (lf 3244363) (lf 2214830101) (lf 2214830101)) (node (lf 1597507) (lf 131955757547606) (lf 1597507) (lf 1597507)) (lf 50033349713947) (lf 69826572574799)) (node (node (lf 810742502000967812) (lf 3277173) (lf 810742502000967812) (lf 810742502000967812)) (lf 8486466157489704943750) (lf 69825364418639) (lf 974965))) (node (node (node (lf 1122439) (lf 70926889525345) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 1474577) (lf 16040452267) (lf 16040452267)) (lf 100949364644900102929465414) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3522847) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115557138589) (lf 117660227125306) (lf 106115557138589) (lf 106115557138589)) (lf 52232641372183) (lf 15906726091)) (node (node (lf 14832607389) (lf 3473751) (lf 14832607389) (lf 14832607389)) (node (lf 55531042021443) (lf 16644833376) (lf 55531042021443) (lf 55531042021443)) (lf 53332555816989) (lf 140203907735759)) (node (node (lf 3288653861) (lf 3473791) (lf 3288653861) (lf 3288653861)) (lf 128107132035271) (lf 122610245099679) (lf 8523800663))) (node (node (node (lf 1679517) (lf 141303956250817) (lf 1679517) (lf 1679517)) (node (lf 1080969475564863632) (lf 15033171985) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 53331750395977) (lf 131407277777095)) (node (node (lf 118209782210711) (lf 3277107) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691405495) (lf 15436611686) (lf 106115691405495) (lf 106115691405495)) (lf 122060220711062) (lf 68727060930605)) (node (node (lf 12819095703) (lf 3514795) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 138554169589866) (lf 125908377247941) (lf 125908377247941)) (lf 139103322218715) (lf 62129856913489)) (node (node (lf 102815948431523) (lf 14362001413) (lf 102815948431523) (lf 102815948431523)) (lf 12175328513094859710530) (lf 106390194929471084095537232) (lf 1925307))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 1491124) (lf 1531963) (lf 1531963)) (lf 8265082710607389065360) (lf 62129454227529)) (node (node (lf 32437673615379) (lf 3178821) (lf 32437673615379) (lf 32437673615379)) (node (lf 9371810785588751483038) (lf 139651399532616) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904298930391) (lf 139104396091565)) (node (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 98531217785703672605851654) (lf 9298154428528259072156) (lf 132507192074449)) (node (node (lf 7315267629) (lf 17046683653) (lf 7315267629) (lf 7315267629)) (lf 5436448843) (lf 123709890961569) (lf 17249050861))))) (node (node (node (node (node (lf 548871) (lf 16980353213) (lf 548871) (lf 548871)) (node (lf 11879686315) (lf 1474567) (lf 11879686315) (lf 11879686315)) (lf 7315529805) (lf 9445746397716005191888)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 33539064422427) (lf 14362771542) (lf 33539064422427) (lf 33539064422427)) (lf 5839167571) (lf 136904835916005)) (node (node (lf 87421711769747) (lf 3162439) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691323553) (lf 126458065109076) (lf 106115691323553) (lf 106115691323553)) (lf 136904298930377) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 3441009) (lf 11476967587) (lf 11476967587)) (lf 118211393167559) (lf 69825498701915) (lf 132507057856689))) (node (node (node (lf 172037) (lf 17249067231) (lf 172037) (lf 172037)) (node (lf 3154468903) (lf 15435874311) (lf 3154468903) (lf 3154468903)) (lf 1695823) (lf 59930162520133)) (node (node (lf 82814444134824463330082835) (lf 3227927) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723570860061) (lf 15033876576) (lf 68723570860061) (lf 68723570860061)) (lf 121510599237829) (lf 61030211084387)) (node (node (lf 6241624093) (lf 3211601) (lf 6241624093) (lf 6241624093)) (node (lf 5033746499) (lf 125358956118106) (lf 5033746499) (lf 5033746499)) (lf 12765570287405265141786) (lf 69826438324303)) (node (node (lf 3154436131) (lf 3375485) (lf 3154436131) (lf 3154436131)) (lf 48933703852101) (lf 123710025195735) (lf 974931))) (node (node (node (lf 79174032212100) (lf 141304358969537) (lf 79174032212100) (lf 79174032212100)) (node (lf 1450033) (lf 12483436602) (lf 1450033) (lf 1450033)) (lf 13893198023) (lf 127558718357668)) (node (node (lf 954848892909928580) (lf 3162407) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139100905971869) (lf 128655343566906) (lf 139100905971869) (lf 139100905971869)) (lf 103367511405016791359471638) (lf 62129722712141)) (node (node (lf 4228112411) (lf 3440987) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 131956697071716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68725718605853) (lf 140203773452495)) (node (node (lf 10920940892388130586632) (lf 1187845) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 128107668971721) (lf 9371954918371161194654) (lf 17181909208))) (node (node (node (lf 647185) (lf 9482770506747171569856) (lf 647185) (lf 647185)) (node (lf 12617949348) (lf 15436226662) (lf 12617949348) (lf 12617949348)) (lf 101553901283135817486237712) (lf 130857454854310)) (node (node (lf 2214780937) (lf 3506491) (lf 2214780937) (lf 2214780937)) (node (lf 106115691372703) (lf 17047224446) (lf 106115691372703) (lf 106115691372703)) (lf 53332287348809) (lf 132507057873125)) (node (node (lf 6509830175) (lf 3506533) (lf 6509830175) (lf 6509830175)) (node (lf 8412670172896167501956) (lf 16913465468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123709890928845) (lf 70926083956785)) (node (node (lf 1053937981860438178) (lf 15301640197) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410282221763) (lf 106390194929469984315408416) (lf 70926889558109)))) (node (node (node (node (lf 1204357) (lf 70927023792239) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 12482723847) (lf 11879686309) (lf 11879686309)) (lf 100344827939109294114947140) (lf 9445746397715736690848)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 32439015923739) (lf 15436513382) (lf 32439015923739) (lf 32439015923739)) (lf 6107619411) (lf 136904835915977)) (node (node (lf 120407194820755) (lf 3375433) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197728433) (lf 138552693194836) (lf 141300197728433) (lf 141300197728433)) (lf 1117015867454570696) (lf 62129856929895)) (node (node (lf 3020202019) (lf 3359091) (lf 3020202019) (lf 3020202019)) (lf 127007486173379) (lf 69825498701903) (lf 132506789224625))) (node (node (node (lf 1220741) (lf 17114718399) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 16107233392) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7449747535) (lf 107598678076773038304280612)) (node (node (lf 84672462880915) (lf 3424537) (lf 84672462880915) (lf 84672462880915)) (node (lf 106115557187757) (lf 16107618416) (lf 106115557187757) (lf 106115557187757)) (lf 120960776315076) (lf 61030076801099)) (node (node (lf 12684861595) (lf 3391829) (lf 12684861595) (lf 12684861595)) (node (lf 13624713411) (lf 16644784218) (lf 13624713411) (lf 13624713411)) (lf 14967070923) (lf 110620845065368920025317422)) (node (node (lf 100617059360931) (lf 3473789) (lf 100617059360931) (lf 100617059360931)) (lf 99135754527523827993837576) (lf 123710025162959) (lf 679987))) (node (node (node (lf 630789) (lf 141304224751857) (lf 630789) (lf 630789)) (node (lf 7583703085) (lf 13422960712) (lf 7583703085) (lf 7583703085)) (lf 16040714439) (lf 61029808365639)) (node (node (lf 5838659603) (lf 3424553) (lf 5838659603) (lf 5838659603)) (node (lf 9298010295745849426076) (lf 139650460008506) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122610110881943) (lf 59930565189677)) (node (node (lf 86441664369572614550798358) (lf 3318163) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125907571876035) (lf 128658296356966) (lf 125907571876035) (lf 125907571876035)) (lf 68725987057741) (lf 8855513644349823500462)) (node (node (lf 58827831877675) (lf 1490949) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443769480) (lf 1843297) (lf 2072811))) (node (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 103366241058964) (lf 16107315312) (lf 103366241058964) (lf 103366241058964)) (lf 132505178595533) (lf 1908841)) (node (node (lf 10330573015638220111880) (lf 3162431) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 105015911309487) (lf 123158724870216) (lf 105015911309487) (lf 105015911309487)) (lf 6510288981) (lf 139104127639781)) (node (node (lf 123708011454621) (lf 3457383) (lf 123708011454621) (lf 123708011454621)) (lf 47834058006599) (lf 139103322218653) (lf 111225898279995991998988336)) (node (node (lf 1417261) (lf 15704342533) (lf 1417261) (lf 1417261)) (lf 129206509461699) (lf 123710025179345) (lf 68726792364093)))) (node (node (node (node (lf 1335431) (lf 69826438225983) (lf 1335431) (lf 1335431)) (node (lf 15906218149) (lf 14228185172) (lf 15906218149) (lf 15906218149)) (lf 15906480331) (lf 6778806339)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 11584825526706189451290) (lf 16912908412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107586579) (lf 136905372803273)) (node (node (lf 1286173) (lf 3490121) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595480224) (lf 125358687682646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 51133398278219) (lf 69826572574823)) (node (node (lf 125905692565667) (lf 3506547) (lf 125905692565667) (lf 125905692565667)) (lf 8486430125394151096454) (lf 52232909938719) (lf 9445818464107209818288))) (node (node (node (lf 188423) (lf 70927023841393) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 16912539772) (lf 16040468655) (lf 16040468655)) (lf 6375989319) (lf 107598678076773038304034852)) (node (node (lf 46731190509587) (lf 3522845) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916399665309) (lf 12886425658) (lf 103916399665309) (lf 103916399665309)) (lf 990910679573102740) (lf 13355929156955920744490)) (node (node (lf 14832378013) (lf 3359063) (lf 14832378013) (lf 14832378013)) (node (lf 46734143692867) (lf 126458870415456) (lf 46734143692867) (lf 46734143692867)) (lf 53332555817045) (lf 140203907735783)) (node (node (lf 819750800901554310) (lf 3383707) (lf 819750800901554310) (lf 819750800901554310)) (lf 119310502125765) (lf 140202833862815) (lf 7852564565))) (node (node (node (lf 1417361) (lf 141304224686273) (lf 1417361) (lf 1417361)) (node (lf 864788446912544912) (lf 14362484822) (lf 864788446912544912) (lf 864788446912544912)) (lf 53331750412361) (lf 108203214755541699262988326)) (node (node (lf 100615985488019) (lf 3309867) (lf 100615985488019) (lf 100615985488019)) (node (lf 1432179320012783646) (lf 14631305306) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 122060287959190) (lf 62129722662989)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 139653412798566) (lf 117111747322053) (lf 117111747322053)) (lf 105181121531399715726917660) (lf 1974385)) (node (node (lf 10994736874783114616866) (lf 13422362629) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829979639883) (lf 53332689952801) (lf 2089179))) (node (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 12282282134) (lf 16912621692) (lf 12282282134) (lf 12282282134)) (lf 132505178579145) (lf 62129454243913)) (node (node (lf 32437539397651) (lf 3350935) (lf 32437539397651) (lf 32437539397651)) (node (lf 140200551833759) (lf 131954818023496) (lf 140200551833759) (lf 140200551833759)) (lf 119311441764553) (lf 132507057823949)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (lf 56630687883331) (lf 8265136760400524181660) (lf 141303419363565)) (node (node (lf 7315234859) (lf 2031749) (lf 7315234859) (lf 7315234859)) (lf 1053955576194228418) (lf 123710025113761) (lf 14020102025498287898684)))) (node (node (node (node (lf 1597603) (lf 14093889002892771967038) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 14630838362) (lf 3288719403) (lf 3288719403)) (lf 14832738501) (lf 6913024035)) (node (node (lf 1812127763) (lf 3424531) (lf 1812127763) (lf 1812127763)) (node (lf 12819325083) (lf 13423263816) (lf 12819325083) (lf 12819325083)) (lf 102762974726248130400632852) (lf 1117020816129425608)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (node (lf 4765294659) (lf 16644751446) (lf 4765294659) (lf 4765294659)) (lf 12765570287955625001034) (lf 69826572574767)) (node (node (lf 1026915284114751620) (lf 3252619) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1646665) (lf 69825364418591) (lf 958563))) (node (node (node (lf 1237127) (lf 141304359002361) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1474705) (lf 12819226791) (lf 12819226791)) (lf 14027448523) (lf 130307497435301)) (node (node (lf 117108525670547) (lf 3391779) (lf 117108525670547) (lf 117108525670547)) (node (lf 139101174472885) (lf 119859250413626) (lf 139101174472885) (lf 139101174472885)) (lf 65427317907479) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 3490135) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 138553498501216) (lf 46734412161093) (lf 46734412161093)) (lf 51133398294605) (lf 140203907735727)) (node (node (lf 401447) (lf 3506559) (lf 401447) (lf 401447)) (lf 128107668906183) (lf 140202699579599) (lf 7986798679))) (node (node (node (lf 1679533) (lf 141303956119745) (lf 1679533) (lf 1679533)) (node (lf 3959840803) (lf 15033573472) (lf 3959840803) (lf 3959840803)) (lf 62127843418185) (lf 131407277777063)) (node (node (lf 819742003734659206) (lf 3359035) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691405487) (lf 15705047146) (lf 106115691405487) (lf 106115691405487)) (lf 1777753) (lf 68726792429645)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 139653681234026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 123709890977949) (lf 70926084202577)) (node (node (lf 129204227498147) (lf 14362386518) (lf 129204227498147) (lf 129204227498147)) (lf 12175328519692063694914) (lf 106389051217826615441096736) (lf 1794235))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 34638710399019) (lf 12483723322) (lf 34638710399019) (lf 34638710399019)) (lf 8855378520966094717072) (lf 7584161893)) (node (node (lf 50031738740763) (lf 3195205) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 117661971955796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 136903762043081) (lf 139104127590605)) (node (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 98531217821735768159698950) (lf 9298167940976408625308) (lf 132507192074417)) (node (node (lf 4094009381) (lf 17046741118) (lf 4094009381) (lf 4094009381)) (lf 5167996997) (lf 141302345474257) (lf 17249050845))))) (node (node (node (node (node (lf 548883) (lf 141304224653533) (lf 548883) (lf 548883)) (node (lf 11611234469) (lf 1474695) (lf 11611234469) (lf 11611234469)) (lf 6241755205) (lf 8302034753247350751392)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 34638576115755) (lf 14631207002) (lf 34638576115755) (lf 34638576115755)) (lf 6107603027) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 3211591) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197744817) (lf 128657088397396) (lf 141300197744817) (lf 141300197744817)) (lf 1008925627905638600) (lf 9298240007368015970476)) (node (node (lf 11476983971) (lf 3457393) (lf 11476983971) (lf 11476983971)) (lf 127007486189767) (lf 53332690034719) (lf 132507057660081))) (node (node (node (lf 303109) (lf 17249067199) (lf 303109) (lf 303109)) (node (lf 4228243499) (lf 15436144742) (lf 4228243499) (lf 4228243499)) (lf 5436465227) (lf 59930162274341)) (node (node (lf 10134659219) (lf 3326231) (lf 10134659219) (lf 10134659219)) (node (lf 1423171021246398492) (lf 15302312036) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 121510599237781) (lf 61030211084363)) (node (node (lf 85837127663781805736280084) (lf 3244369) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 6644392003) (lf 126458467762266) (lf 6644392003) (lf 6644392003)) (lf 14967087323) (lf 69826438324271)) (node (node (lf 6912532515) (lf 3391869) (lf 6912532515) (lf 6912532515)) (lf 57729796874309) (lf 123710025195727) (lf 974899))) (node (node (node (lf 237585) (lf 141304358904033) (lf 237585) (lf 237585)) (node (lf 3288719405) (lf 1572881) (lf 3288719405) (lf 3288719405)) (lf 14966972619) (lf 129757741613220)) (node (node (lf 954862087519248516) (lf 3227943) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9298023808194401697964) (lf 131953878499386) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 103367511432038939215052822) (lf 62129722712109)) (node (node (lf 6375596059) (lf 3490139) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943859833552900) (lf 16644866148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 53332555767885) (lf 140203773452463)) (node (node (lf 1400875) (lf 1187973) (lf 1400875) (lf 1400875)) (lf 7969930299079227113608) (lf 9371954918371161129118) (lf 16712007896))) (node (node (node (lf 647175) (lf 9482770506746634698944) (lf 647175) (lf 647175)) (node (lf 12617949332) (lf 15704342545) (lf 12617949332) (lf 12617949332)) (lf 101553901350691461298487312) (lf 1071984270166769830)) (node (node (lf 270359) (lf 3522875) (lf 270359) (lf 270359)) (node (lf 140200686117047) (lf 116561655005256) (lf 140200686117047) (lf 140200686117047)) (lf 6510288983) (lf 139104396091627)) (node (node (lf 6509830173) (lf 3359079) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 17047683198) (lf 1630279) (lf 1630279)) (lf 139103322218709) (lf 111225898279995991999184976)) (node (node (lf 1053944579064430763) (lf 15301910628) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129206375243971) (lf 123710025212121) (lf 70926889558077)))) (node (node (node (node (lf 1335429) (lf 70927023726687) (lf 1335429) (lf 1335429)) (node (lf 12685025453) (lf 1572871) (lf 12685025453) (lf 12685025453)) (lf 14027432139) (lf 9445746396616225063072)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 11584834534455804051498) (lf 15704948842) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5839151171) (lf 136905372803301)) (node (node (lf 837756402579759250) (lf 3408201) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 869299194305052832) (lf 139652204838996) (lf 869299194305052832) (lf 869299194305052832)) (lf 1117015867454554312) (lf 69826572574827)) (node (node (lf 6778298403) (lf 3391859) (lf 6778298403) (lf 6778298403)) (lf 127008023044291) (lf 69825498701855) (lf 9445818464107210014928))) (node (node (node (lf 1351813) (lf 17114587327) (lf 1351813) (lf 1351813)) (node (lf 11879702699) (lf 2031623) (lf 11879702699) (lf 11879702699)) (lf 5302214727) (lf 107598382910851810972958756)) (node (node (lf 1220629) (lf 3162395) (lf 1220629) (lf 1220629)) (node (lf 106115557187741) (lf 2031798) (lf 106115557187741) (lf 106115557187741)) (lf 120960776315028) (lf 13355938164705535475786)) (node (node (lf 14832345243) (lf 3424597) (lf 14832345243) (lf 14832345243)) (node (lf 13624729795) (lf 138553095848026) (lf 13624729795) (lf 13624729795)) (lf 14967070875) (lf 132507192090855)) (node (node (lf 127005338427555) (lf 3506557) (lf 127005338427555) (lf 127005338427555)) (lf 99135754527527676485877768) (lf 140202833862871) (lf 13651122103079349665842))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 106114751783085) (lf 14227767313) (lf 106114751783085) (lf 106114751783085)) (lf 16040845519) (lf 108203214782563847118798918)) (node (node (lf 5838725143) (lf 3506473) (lf 5838725143) (lf 5838725143)) (node (lf 1564735) (lf 13423345736) (lf 1564735) (lf 1564735)) (lf 119311441649815) (lf 68726792478797)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 131956831289446) (lf 117111747289283) (lf 117111747289283)) (lf 68725987057693) (lf 9372026984762365821102)) (node (node (lf 58827831894059) (lf 1491077) (lf 58827831894059) (lf 58827831894059)) (lf 8560262142083443753096) (lf 53332690051153) (lf 2072795))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 2031633) (lf 105015642742935) (lf 105015642742935)) (lf 132505178595529) (lf 62129454243941)) (node (node (lf 1269787) (lf 3277119) (lf 1269787) (lf 1269787)) (node (lf 105015911309471) (lf 125357748158536) (lf 105015911309471) (lf 105015911309471)) (lf 5973385289) (lf 130307900350669)) (node (node (lf 864779649745649808) (lf 3506535) (lf 864779649745649808) (lf 864779649745649808)) (lf 56630151028807) (lf 139103053717709) (lf 111225898279995991730552880)) (node (node (lf 3288703019) (lf 16107044869) (lf 3288703019) (lf 3288703019)) (lf 129207314800843) (lf 141302345490649) (lf 14020102025498824900700)))) (node (node (node (node (lf 1597575) (lf 14093889002893308969054) (lf 1597575) (lf 1597575)) (node (lf 15906349229) (lf 14362001415) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 6778806307)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 11584834533905444192282) (lf 17047126142) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1744981) (lf 9150666052579048063176)) (node (node (lf 1946378261) (lf 3162443) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620231053472) (lf 126458199326806) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 51133398212635) (lf 62129856897103)) (node (node (lf 125906229436579) (lf 3539315) (lf 125906229436579) (lf 125906229436579)) (lf 8486466154191170060422) (lf 69825364451407) (lf 9445818464106941382832))) (node (node (node (lf 319495) (lf 70927023841377) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 17046683655) (lf 11745452199) (lf 11745452199)) (lf 7449731143) (lf 130307766132933)) (node (node (lf 5704491029) (lf 3440927) (lf 5704491029) (lf 5704491029)) (node (lf 139100906021045) (lf 109963645616186) (lf 139100906021045) (lf 139100906021045)) (lf 1761367) (lf 13355938164155175485482)) (node (node (lf 12684861589) (lf 3408215) (lf 12684861589) (lf 12684861589)) (node (lf 55530236715075) (lf 128657893703776) (lf 55530236715075) (lf 55530236715075)) (lf 53332555817037) (lf 132507192058063)) (node (node (lf 1035923583015338118) (lf 3408255) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 128106595147973) (lf 122610245099727) (lf 1675407238955302996))) (node (node (node (lf 1679505) (lf 141304224555201) (lf 1679505) (lf 1679505)) (node (lf 1080961229026328720) (lf 14630469649) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 62127843434569) (lf 108203214782563847118569510)) (node (node (lf 118208171532435) (lf 3457325) (lf 118208171532435) (lf 118208171532435)) (node (lf 1432213954964701230) (lf 15033958496) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 118761685827734) (lf 62129722662957)) (node (node (lf 10671579287) (lf 3473761) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 131957099724906) (lf 125907840344261) (lf 125907840344261)) (lf 123709890978005) (lf 62129856946281)) (node (node (lf 96218878664867) (lf 14227767301) (lf 96218878664867) (lf 96218878664867)) (lf 58829979607107) (lf 53332555800657) (lf 2089147))) (node (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 104465886920854) (lf 17046683665) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353741) (lf 7584161895)) (node (node (lf 50029725442067) (lf 3547567) (lf 50029725442067) (lf 50029725442067)) (node (lf 9371810785588751548590) (lf 16644636744) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136903762043093) (lf 132507057823917)) (node (node (lf 2885984291) (lf 3457387) (lf 2885984291) (lf 2885984291)) (lf 56630687948871) (lf 9298167940976811344028) (lf 132507192107217)) (node (node (lf 3288703013) (lf 16912449541) (lf 3288703013) (lf 3288703013)) (lf 1053962173398221003) (lf 141302345490593) (lf 14020088509751603462204)))) (node (node (node (node (lf 873787397950718084) (lf 115457138711701987074490430) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719399) (lf 15033171975) (lf 3288719399) (lf 3288719399)) (lf 15906480325) (lf 7181459523)) (node (node (lf 3422740499) (lf 3473683) (lf 3422740499) (lf 3422740499)) (node (lf 855787295844155546) (lf 14228570196) (lf 855787295844155546) (lf 855787295844155546)) (lf 102762974708232082422267924) (lf 1117024664621465800)) (node (node (lf 6241394717) (lf 3457357) (lf 6241394717) (lf 6241394717)) (node (lf 5033730115) (lf 138552827412566) (lf 5033730115) (lf 5033730115)) (lf 12765570287955625000986) (lf 69826438324327)) (node (node (lf 1026919682161262724) (lf 3449251) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 44535120453701) (lf 105784551419033653416149022) (lf 958547))) (node (node (node (lf 1368199) (lf 141304359002353) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1490961) (lf 16040452263) (lf 16040452263)) (lf 14027448519) (lf 129757943210180)) (node (node (lf 117110136283283) (lf 3424547) (lf 117110136283283) (lf 117110136283283)) (node (lf 139101174472877) (lf 123157785346106) (lf 139101174472877) (lf 139101174472877)) (lf 103367511432038939215151174) (lf 1941613)) (node (node (lf 2214846491) (lf 3539287) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 139653010145376) (lf 55530505183301) (lf 55530505183301)) (lf 68725718605909) (lf 140203773485287)) (node (node (lf 319497) (lf 3539327) (lf 319497) (lf 319497)) (lf 119311039013061) (lf 140202699579551) (lf 141303956185305))) (node (node (node (lf 918828892453732484) (lf 141303419248833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3959840787) (lf 15301640209) (lf 3959840787) (lf 3959840787)) (lf 62128917192781) (lf 128108608413863)) (node (node (lf 963857191810515078) (lf 3391803) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691405471) (lf 16107700336) (lf 106115691405471) (lf 106115691405471)) (lf 53332287348821) (lf 68726792429613)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 16644964464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 121510733455565) (lf 62129856716849)) (node (node (lf 102816082649251) (lf 14630469637) (lf 102816082649251) (lf 102816082649251)) (lf 113813212455107) (lf 106390194929471084095537184) (lf 1144052859522465978))) (node (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 34638710399003) (lf 1573044) (lf 34638710399003) (lf 34638710399003)) (lf 8855446076609906966672) (lf 7047258185)) (node (node (lf 50031738707987) (lf 3227973) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691421873) (lf 119860995244116) (lf 106115691421873) (lf 106115691421873)) (lf 123709622493385) (lf 139104127590573)) (node (node (lf 3422904355) (lf 3342703) (lf 3422904355) (lf 3422904355)) (lf 113812943986883) (lf 1826911) (lf 132507191877809)) (node (node (lf 7315234853) (lf 139271) (lf 7315234853) (lf 7315234853)) (lf 7315497035) (lf 123709890896033) (lf 17249050813))))))
set_option maxRecDepth 524288 in
private def p2477974 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb444b894d12f932560e681d10a3e147407c80ff07ae0f4c5c049179342245a164c32d08220d8a163c2c900b20b1a649c18304d130ee23b8c3a92670b044994c918836105c31f4c8f8e7206bc3324c8d968e1d5433d8b6d07122bda631c39118c5322e20e835c99130e3c644866309b61ce439b80db0101322600e838f0cc619a439c81b4990f2ccc27d8b14990b321457684fb15d1321627e85051625320e20e836298eb31d4340867d15dd320639c879698ff023c0498a5514ba13ec3064c7d80aa015c04987090f3131ee57d867f169531d663a8b4498f329b441c8a7898ef2c8427b8b0e98eb19fc57a4c738ce619fc5784c718f961f3c5b38585165931be41d883916ca1f2c5b34c6d857a099a635c3870cc531a639a866298cf16b43024c659312244a631c7370cc5318635f863e98bf16042ef4c5d8e6a19925e5cbcb0c9d316e4ae8715110226cc4104c598fde315e5ec89a491df19b4349868d11dd315644089670ca9312e2c48c2f18272f1425f4c03933e24e25f9cb87097d2efe4da893493872ecc4ae494f8cda1a2434788ef91de27a2010c02113e523be5ea89e4919301b416a889512f623ba44cc3710c9d10b6215842c90ef00a40128c4a8c6b0aac13240e9929e008e0368877113100864e480c917e6273407480e71386274c31a88810f8a26cc010827304ea1f0c1718c5513c6008c4fb82bd182609942fd8183101218e4464402381922fcc4e680e901ce270c4e9863511021f144d98c5513c614144ea850113ae09cc17389fb0f761f0c33682e3059e09d401480230f66300c4968879121e0eb45df84bb13d2206c344883513dd315613982e713f60b9417182cf138a1734617883713ee0af46098267026205c24e1c9c3106609cc16789d310ba2144422885b13c627dc4fd89ef0b1230bc4d9888112a2178c2ef84610a92275428189d69387270c4e44c479886205a4e1c7c70cda20cc4e18029004609cc13a82cf047a274c42e884510b60c0c4f189fb13de09946178183136606dc440868d121a311a629c967136a2432612c48d0b02147a5f9c9db01d203240738c2513921f0c33689d30f8a13f44ea84f713ae13ec4f18029004a008c629849b125a21e448783b108c227bc3448bf31399314e2a4853513ee1f3c4ef4c4f983a0ec2612cc4f09f613dc27e89e313ae27544e9883300520094428885b13ee27bc2a48461184a126a628c92d1352254a627c833005200944e9885d10a2216c4f189f713de313c4eb8549093624b443c89530bbe15fc26a4c4f93a600a40118ba709ae15fc3e383670cda313c4ea8461075a178c611cc231221313e34689cd17e62722626c32b0729312e2a4849a98931ee43948816988f275423083b0988b1bd402f48cd933e2332621cbd912b931065f18bb0903f163440f4bd58052009c5ea4c3f86b218fa61ec6f90f3130ee37a879898331be460c4c3985ce09ca5e5cbcb12dd30de5b7892e986b1c54619c6110c9d232610a819c8ec7184432a46359392257448688c90052009c011827504e61f140d182e30f8619b40e28bbf13d21a34342868913aa27944f783b10ec618be317879d0c692efe4e180290046008432481b70032060c1328269057603142818bbe98630b6c1394c2f8b121eec40d4c2d8712198a615c81718532f644a84c27847a0202612c92f0bca308e43d8954912322444d94c218d121f02216c42d102d307e2d284d4983b243c60dc9a912bd306637d805e982f1a543e04c158e3e1962457c3550959128e4d088ae8937126c3cf84a2982721443e189c500420af413a82650632060c10682570d1e0672608c353181f0f7c1984c0d897e10dc40b4c0b8e36205a604c2bd0625301e1318646980700a40128c02980b0d6c02f4c03890a127a600c34f09592ffe37f805e97fb06140f24bfb9352269a5fcc4fb17ef21743e04bf589ee1f1a5f9c9c3004209d4139823d036e00640c1826504d20aec18180c517e313dc3e24bef89fa1f025f6c58510352fae27985af09a92fa62dd84da92670afc02f487f90fe24ca5f3c8510f892f9642787c497c7127c5f0c963131224c25efc90f17bb26a44964bdb921a2f664da89b297af14e43f94bd58c2218c2463c99d118d2f4e42887c291bb220446e4bd187122eea5e7c359079d2f3634287c097970eb448ac87f12292f2628187c0978f0ddc25f84390c9d2f1649c899f13712f0e42d87c29783224c484c99d12112efe4ea837107592ef63de848d0b220ddc25f4bbb89ea135a5dcc7350f2d2ede15e8318976b21643e04bb3936a259a5d8c7b5068218c25d7c6110c592eb605f84ae97570ae402f4ba9890e1eba5d3c4f709a9074e10e81d2974b0c7c1fe83d9068a2e8e48b89a111f52e863228641083e1bdc02f4b9f8c8a190420f835c972711345c94b9d8e8e11340404b9b8c261b043584b998c261b243574b97934a2e564da8970972709040404b918e1a2cd25c7c98912d92dce5b9800a971b02bc24e4b8b867618aa5c4c87d12c52e1e49a8891910224aa442c89110df01444378884970b1c343284b8390d2002a5c0c00b00a221a44d0888296fb2df44474b7f922e2df64d0892296f70e242694b7986822bb25bbc7bd0c9d2dd61f5833096e701b443689a311212dc6448806c96df21ec4d54b6d968e2d443378b5e96d72c2c58e84df1675) (ReplayFast.packedGroup 6 0x18a63648629109a29d241fc0af0c46024c048805700aa20fc441897114ea1c245388a45196a19b465787990cfa29b2657ca690c260adc6598a5d195e15245288503149a19ec5368ce390b62922657ccaf14aa32cc52e87b109ba1fbc4d389ab10f221ec4a9892f12c218cc66d8a510a06293433d83a714da176c420858914f1336e242849c995f32cc52e87b109ba13dc6578a510c6615246734cb594d2184c15b8cb314ba29d43d8805700aa188c3848093012218b44ae895f12c2220443c887b12ce26cc4c189ab0fde152429c8a5114b2140c27b8a4d14aa33443df8ce314da1e4c65a88410e16336a671c4610ece1c3c53c8ce1908a2922668ca69194229b423087670e1e1f5453c4ca180ae0154311870914d2184c049809118fa1e5465a86890e1622645324a458122023c4198ca092e31f2c44180af056e29a430984dd140227140498091010601cc0378a0300ae29e46688ce319ca29743e78a5907ee16143e88a4519d2294425489710f361e7c5388a3d0a0613dc05f8a4d14aa037c670893b10fa25b43e18cdd8cda1a2466e8a6499c3280c4e384bf06ce0dc41988a651482007c0d8827492e3020c0488093138a280453484dd056e02bc4418a7919a2338c309883f19ca29743e78a590b0a33843e88a4519d22944254880900e6015c1fb8ced12ba220449a8971131a26cc6778ceb14a933be5348a791406271c3dd848d097e1ebc1b38a41066228f405f801f19e61dcc67a8a650e3e33bc3584cf5836219aa679c093012201cc03887970ea633c60d8866899db29a415b861319da18b2677c287104133b633687c314e133ae27b8a7099d3184c3da84870a6a12744958931110221f44a0897112c6325431686b10cda1c2c3cb4ce180ae014c6704ce797c2126a672c0af14e232ce27d850119662952671ccd114d229e4441883f015e0adc309862309ba28044e2808300ae01540298a6d0e0a1c3c40487d10f9e14cc2538a4514b229442ba87b5090e173424e892b1262220443e894112e2258c5cd862d192a19ec2c98c8514e13386253857499a3337c538488394d21b243608a7514da220c4268a70910720fc35f8a690d9229d43608a6d0f96024c048807300e2015c02989c70c521e5440487530f9e129c34586890cb615d4062850b0bce029c26d483f94e202bc15b8a690c26137441f8a5509f613dc6578a5d14a21ed4441863312c621f4498849f0936121c2a48a590f9e29d2441c88314d132ce66887b514a120fe150883f196628f266fc8511491334e3dd8cd299bb0dc466ac71f0c9d20fe05782b714d2184c31184dd0126024402b805514ea1c243d886c919a229746638a510a06293466a89a51356220443d89b312c218b4336867b0ce229b45328cb50f261e6441f870b1066336e53c8cd98b12205a66ac6c90f6232c43fb88370a7229e43ea8a58998f12142a48cc70939334626e85050a022934528848506822f8c31942b7856e2922663cc370fed0ade53882b70cda19f466a87c2856f29a415b887914e2331c4db898319a21f0c419885d108a297453c8cd319ab216c5364cd38d821c3c3b3881708c2162452684fd14a9334653482b710f229c46638a3d136e188c048808f00ae01543df8319062e0af453a870919a21a245368cd50e1e334c53c4cd788c220ec3b84cd5859e29041738a79106a2062668ca710f7e331c15b8879130625a45348093012201cc0388cd114da1e543a98cd385ce2902668ca650d92184c31187550e1a1a6c32885050376297441d8768998f29c40c58a69198e292451e879b0c26333452a84fb09ee32bc52e826514a20a8415e8a750d9215243158ccf8fee2dbe5b78960999b024404787bb148229e41738845062d332e1508264999311843b34cc794e2188c33e8a6d196a295427e867f149933161b8865499871c7c3284cc1867e18aa65fc33706d20eb265ec48f170532ee3e785ca856f0adc5384cb18d921fc264fc48909162e02435c6130d960d0c31542b7947a257c496818b14d2184c15b886b14aa13f427b8a4d14a219fc3da8c9e90d713744358a510a06293433f8cb10f6229d4659826499731a2465bc84d0f8532ce15e8a48996329a43098c9f8c56220e35f86c90d8229d46588a6c90d71ed4242849f10d302bc13446298126024435f86c1193d0ade51e818f032224b40c584dd140227140418053138e18a46578a55056e2934281850514a229741a1833b090a189c24e854b00a2220c43588690016025406282688c4f28044e28083016602dc5c042b7995e189c3148a3d134e062c1a08a51056e29b4311805700aa32cc384880304c932d63dd87bd14f22994344883e9967140452e806f140609a413280bf0542037c6588a750fe220dc5248a7918722902658c093012201cc038884d0f321e543e586890ea50ade1a08a51195e189c3148a3d134e062c520850114ba01bc501826904ca02fc15080df04e60adc53a883b0fe10ade038806f056e0af43e582fa995f13f427b8a4d06822942436c9a310d92216442806c907f024c048805700aa1cd441f87090f2532b635b86b107fe0f625dcc1a30ca120fe0498091107e2ee2655c88300a132a61a0862a994f2f8c3154b8390d62e0a652c371097d328e1508ca18632292264fc79914d93276173831699370d0464cc62b192f2f8424c497d80da)) (q (ReplayFast.packedGroup 6 0x35ae0e08cd69acf21e43e34ce18f6220ec33d8d6f0fdd21e64b58d6714ea33843428a610f6221e2670c7c319c61f0c6708d6a9adf2dbc3164d6d933e25826b5c05700aa359c3838a6d14ea25ac038805300e61d3c3318d6d0afa1294281863f149a29843d88d6a9adb25ac25b8807140601cc2ab850514a229341c987b3065618fc5308d6b8cf618a26b3c96b100e15845288d67196e25ac403856114a2359c242855b14ba1374534807100e629b46b58833107a29e43a785890e1e1eec331881706ce304a6b5c96b100e158452887c31acf1a1453087b510f125ae40387cf12d522b64cf88ac9aa335444dd496b94e2359c4b58d6990661f126b3ca7114aa014c02b84f709f615f24b5c96b1481358642287c49ab7216c6104c7f90b61f124b5ca710b7225ac2e68d3b18fd25ae53a8a5514e2201c2dc805300ae14cc52e857d09ee2e9c2698a4909ee0d9c2f38a790f8a1f1c42d8d0514da25ac3cd87b91ab629924b5c4f70f8a216c53685e714f21f1c6b0879d0f6229843428bcf12d5358627b87c510b629b468285e714f21f1c1b38d611ab7339c6ad84f114993586536836714ca35945308bcf1ac135963698c351ac7342c3f74d6194ca29b44b58d5f8c3235763ec8a689ab7339c3428a4d14c2118436980430fde35661d789ab1aaf267c4884d5589ea2dea6a9c63f14c135465c7864e9a9f18443698ca8900f201c5384d4d897e193c6a5cb8f12753526049808d140601cc1e683cf06960e6a373c09301221c2c38f87950dce29a2403c8071491337e048808f059e0c5a403ccdf100e351e5db8a3c99bf337c4034ca189ca328269fcc7d102d201e40385b90126023c02980571a7d351604980910d7e1b243c9872f14d1350e385881892d729341b3807100de280c0398a65072a1c5433a801b003a193c06e896b133e26e440c81b71a830b3c1384d3f8af2183469eca711a7721745244bcf8d262f3a69cc70f1a1232ba5e7c093011a2f3a69bc9bb0ede34d64c489869a671a3c3cc4d318d1e29c24afc4dd0e16257a697c7bd06e234b63398c329a571c541b88d299826205a403ca7100ae014c40385010af617e451e8bb71491345668a8a48976f02440478bb69a4f1a443cc4893912601b24acc6830c7d201e52c805300ae15d42bc8a5d09ba14cc538850309ee293452a848d0b021f2c4ac8cb9109a29e43dd84dd012602445328371097e24ec49e898912b625b44de8d27100e1e5434786e714c229a43088cdc9a4f213453c8091011e1c2c41082cf062e29224acca790f7616045368c7908c2176c4ac895b137a32bc3e68a68922724ec4c489131a4b010c1d74d2392b62562690c6c30fdd347e1e38a4c9a3b33845384d1b86a618fc32d83308b7316e45244d199a22177a2dcc5b91a2f29c468aca410bcf21142f34d1385421fca688cbbf12a1179e048808f193916e62dc85e700e601bc2e485570b95343e38a88169a03024c0488d009a1b205c63e86569a172ecc4d24d098ece26ce4d98d07936a2602682c66d0f8d16e62dc8a709a07315c3f94d018f321e5c35f870b0fde33fe62b88168b7316e42f3807300de13dc3e285e90a4e171a67ec6890f8d33ee2ef87f319f32fec4a94cf78d0a1f1a679c70d19df186432745b980a6015c2d785b90af2179c538883d17e133b605f826a8bcf015c02985e70a4e15d2675c6890f85201e04980910f2e201c3c941bb83761da2674c6bf0c552f065e0806c99cf024c0468ce587121a3427e83cc99a313f43e34cbb89d6328623085da8bcf179c2f487c514e131f64dc8bf3933e25aa5c3c9bd10fe1262522c2cf104125c602989c701b203124b1c6930a0d24d649b89a9131d21e6336887891031ef42428371068212fc5c3849890fb2fcc66d487b90f218a4311809110821f2c63e483f86821262314c879107e0adc534861309ba024c0478a790c5229742828501149a29442428341176228f44ae896112c6220443d887d126a26cc4d58931093214cc4b88a6d0e1e257c2bf860b1066213c1338a75054232c24afc7bb12bd25c63dd80930122023c42c87970c161c2c2bf895f9042130c16780c9110709cc520462994f21eec5348879056e184c3118589148a29b4314862d12ba22044d987c30126024402b80551066213440b87090e161e4a43cc2b714d2184c6688a790f7621e452e8589148a29b434a8883149a18b44e18cdc90f321e466887bf096e0adc534861309ba024c047807300de14142808a4d14a212141a08bb112c621f449884990a6632ec305487999a229e43dd8a690f7e0adc3098093011e29d4364862d12ba257c4b0888110f221ec4b389b3130626ac650897114da29743878835102e1fbc2bf85330c1533463df82b714d2184c3e58a750d9218b44ae8961110221ec4b389ab194229b46688a4d0a0614145288a5d0a92334e41d87ee99a329a430982b70f9629d4364862d12c621f449887bf09ba024c0478cd114a212141a084990a66152429f8a5d14b216a43054cd18f7e29a430982b714ea1b24316895d1102259c6508a6d12c221ec4d5895f10f2260c2808a5d10761fbc29c8cd114b1328634a8ca1149932d62428498996721043e14caf8e1e205a623c3670791291630986c10e1e20e4623862c92e329b453c8c7919a5220e5348093012201cc03886bf0c521efc34487530f29) (ReplayFast.packedGroup 6 0xd86018836088ff024c241447b812611ea23ec09308fd096e049847c818700b406140c5805a031212bc09104ad0956048825484b3024412c416f8122096a022c08f02dd00ee01d804482e7023c0b941d383de074a0b8c08f02e12e4e0208b9281bb00f406e40df807a037a070c03d01c106d601f81b486bb00c41ae40c7805a031a0d0c02f034106e601f81b8836f00fc0db436380620d8a1afc03106bd0d960188364833b00bc0ce419f805e067a0cdc02f033536260478dbe9a9310446a44d879b12361a164c0310591380e37786409c03142c3024dff82da0c626fec79108861e626fdc39f0ecd37e641b8b0092ef26244bb4df797b232ba6fac59315fd25ce4d489729be704a41894df1869a0cc26f7c4770c1537b637486eb00bd223e447806c9bd716cc4184cef86e233ba6f4c3af07620c741a34de78b1e206a445c051129a222a6f2c593091a12fa6f1c6c30fe1378629c8afe9bbf1e4420d87969bbb20d42308d0919b1261e4c3898912ad376e5fd89369223267c48883ae9b5f36bc3b34dd9995e375e62b8d209bab05b418a4dd38c222c0a436c86d001523fe4ce88fe9ba3249447ec9a311f9373e3608b069b9b33646e5c9b30ed1372629c87ee9b8f315c3f84dc5882a1c1a6e1c71f102d2df65be806c9b830e042694dbf829e04a40b84db59b6a193a6dec33308a60f1a683c76712cf341c4b34dbb8716134a6dcc3ed066136de2468afe9b6b1ea42624db390be11e43cb4db18ed236be3f88dad97f6260a6d5c3570c7d31160d180c904ed1c0e37b8c448e031c0402e8702920b26844824da98c221ee438a86509b4f2a843dd8ab29b4b2d543dd8b169b4706c413c4da1870e19a217cc15b02be2e9a17bc2f900f60bda6cfc9ab12aa153c3f9811d0bbd36762ce881a9b371eac6cccd511031365e1c9843f089a1e4a2b7c5710ade017a6cac56b0ada017a6c9c30304e136460af82fa9b1f118438686750d861d9a6c6c4df1969362e1348265026e03126c4c7d50fba2b326c3cb310fae2af25cfcb9f0062191264dc6111935326624384eb1931263e4c787ae9b030d0454e4d7f89322f7c1d64c27807e309a6bec4eb090e20fa6bcc4fd182d358e27b84ae97530d045d4862b1712264a6aec15b09b5353630886131699223e4d0888e9a930cb41fa4d47965a140c5754d018c9e270c31549358f5e24d425f4cdd80a629c24d3c49917c218c249cc7bd1a9921ee6a584be80a7156c029480781c6177a2adca4901cb21446a34053900e29d4029855714ba039441b8d8481cb0394536880700a6155c52e8a7512d6156c5328533134e13742818a4d127219b43478a610f621f6443d493986e229d46598a7919c616243de809301221e6468089390f6229824d3c0e514da201c029855b12d614cc66e868f134e29e468fc8410f81269e0728a6d0a66201c4b5855b00a6155c52e8cdd0d1e299425b8bcf149a0dc42728a750126024449c8ce30f3124e62c487bd0d7e1b94534871f19b226e44db899f135224e44d384bf0f3e1fba66ec4b7179e293453a8a650f7a024c048807100aa01cc02b8a610c221ec43ea87d914f229a438487530d921e4c6b18cdc979f1a546a4496d8d921fba072c8070ab629946c080e48c4f068c32a40e592d6156c029896d14ea201c2ab8a5d1076299429980e50c4e25a44d489a71a423572313c55b14ca25ac5e78a4d06e2014c403896d096e347c3de8626979f14cc4b5855b14ca29d402988070aae29744b680e5096e347c41d8d7114c218443698bcf011a0ccc6b2c62b12c325844cf8d5f93561fba68eca490bce29e25e7ca750ab62994299896b00a6201c2ab8a5d12da039425b8d1f10761ef46b28a791a3a2f3a68fca650cda19d46a48a4c811b024c046836706e2347a6a9c66f0c552f3e4b687c481cb20ec3de879d0f3e1ec45308bcf149a139423083710cea03943274ca3921a34924b6ca75100e014c2ab8a5d107625ac2ad8a650f7a02440478533094a140c526846106e219d44b6879f0f52354c6c0864f12d226a44d38ca30fe5354e33a84dd0f7e354c4d5899f122234926a9c7ef0d7e1b4c6a9496d8ab629940298503149a19d44b58371100e155c52e846109ba29d441d87bd0a66039433a83710f7a3604313cd5f0c9d03964b3896d136a26244a8890d12760ebc26280e50bc9014e53a896b0ab629943de88070b72024c047805300ae14cc528857d090a1ecc69d860d09ba141452683711af229846be8a6d0cea35fc6c086570c9e186c30e86271b0b345453c4d8385421fda496c5e71491189e0d18d810f7a1214049808f0c1a13742828a4d06e220d45208627135224dc4db84c51032032416782768c4f1ecc49689a7093212743f7833d0db6189a6c0c70d1ab935fe2428a650f7a01c4501896912da26a44c4892d1276127426280af019228f4520827504d2065c0db4d7d94ca12141b88d7914c235ee34787c29af31ecc1a08671093235de49689a9121e35d602183ac9ae706c41384d718a062f3a2adc55b0fb2201a6b3c7b30da60d04497c7ef186e126243cc99f125d156e4b588070a6629a443c8d670cda1a14344868d14c229b452686130d8235c42ad856114ba294427284850f6a326a6b8c6c10c2629d43e287b10cda201c29988330fde26ac4d6899f131225844c3862b0c5a0d04528855714ba))) (q (q (ReplayFast.packedGroup 6 0x26f460188bb11be348c25f84c304ba097c53d82470a3a176c28f83fb01f208b2123c53b0a6e08b60648a3b140a27243e68a8f0f8a09d428181a3019e2a041b4836d10e2224c44382470e4e073c1164e55891a2a5c54a8a7b0f9a1f0c5478e511372300c2618e53819209ca728c817195e1c7c54886891519393e3098e4d8f9a2a3a725c0ff1701392623083ae9c8b1a343e04e378116021c2f14e359c6a0b3c7228e3694b32ccc58a85811649020652c8017002600540404e47868a002c4814e3794fa2a0c7108a85150e2a2c71b84df151138de2428a97151227245028a3b103614d44dc89b7137a21e460188df1a46126466d84bf098614742ef834106860cec08d80971c6d38d671a8e458f962a52721c8d9172a32543584e3594fa38d4720ca971c7f1eec5424e3d961e1eec57e4e3b8f762c4271ccb4b0f762c5271ace21152e2a0c5448a8b1392281451d8a87150a14d424384df1c6a2f7446f84990a3e14741a08343067603f407c80ff1c6e12fc46089bd1036205c168828908662dc4473861710d938de60d842f1c6e239c12e887106f6246c443867307b61b344cb4e378c22185c1bd4e3595062a2454284df090e24dc26180c91c6709cc53d4e31885e0dec1ed867f067e0ffc317437b807210bc1bd800b121538be2a38e2d86861262715c3db10e2246a714ca870b022a12713cb0115fe160457e4e258c2a185c5b94e23891a130a710ce211c462c8c2c98b129c4716142c48b109c432cfc5908581166131c66388b3a9c3f2cec29c8b2c9c3b110422583cc9c3719f456f4e1988be11644424e178182385615d82669c272aac3648aa69c232cfc29c8b309c1f05540b84e0d8e06017c705c35b0c8d382611d823f0311381e0d7866a9c0b1a2c3314ddd8896111c1984dcd808200f426b4da988960e6a661c6190f72330a6a7cb370a722ca2663c7b9155128e651c8c9b96ba1b245a54c35955a32bc5554c1596ba2d8c5aa8b918e1a1aba51ccb5d145a2d2a51acd4d14631b243154a2d8c2618aa4fcc9f916ae1b245a24a2788c23492511c5c1089e171c03d815d0ea2196c26b45c580f617222e0c5c500fa170250ec07900ea172250cc15d01bd285659d84f115ed282e1aa83c6940f0d2c1e34a0397222cda4fec67d168d27e636186d3168527d65998539164927864f087ee93e327ac2bc84ac93d712c409c84ac93cf036413949e1951214e454349b5803226d24eec7ef0da62a2a4eccb3b09ce2c724e7c05b021d271e020803f0cd526660c28998936b02fc4d4c26904ce084c0ce49a386be12b24d0c503133f1a343e343f187e20cc24cec50313371a4c3e34999840e066a4cbc191175d26562f089870ee1264e3dd8dcc93231ed46ee498f8f6a326a4c6c4df198d26263d98d4e91031384440497b906e36a24adc66f186925363dc8c14803f27c400f494793ba256a4a1c9d9129925064e78946927b27e44a1492193ea250248fc9fd127924664e58920920327ac48f48f593ce2462040c9e1120100ee4e388f4805700ac01d4017802e020200ac0150101004e0098080803f28b400f495b9432007a4a6ca15003d251e505801e928728d400f49419462007a49eca39003d2486503801e923f289c00f49199446007a480ca1d003d23d6501801e80ef01dc00f407580ea007a020c041003d00fe01f801e80f301e400f403d807a007a028c8f500a1002e47a800a91e723d447948a791ea229a036c94d00d922264bd888890eb25ec43a487392f621ca47cc97b120121c64ce8870914b267445248a3933a228a45fc9a3117d23de4d1891891a3268c46848ed934223b2462c9a1118922ee4cf88ba9167267c45940a5933e0292473c9a9131d22d64d488b491bf26a44a148db9352237a45cc9b5117122564da889491b326d44a048a191ee22820a6c8f70299049e47b8126912f23dc44b48d791ee239a21dc95b0875227e4ad889e9137256c44d48c392b6251a460c95b127910364c4840c86532624194422d931208b2101c989040506064c481808f6f266c3db48bf93321eda3d7c9970f5d22f64ca87ae917726443d748b9931a1eba45bc9930f5d10ee490843a881b247c206432991f20ca2130c8db04c108b646c822c8407235c10141819182060245ac8bd030122ce45f81809143230c0c0414d9176053244fc8b90299227645b814c824f22d4093489b9166049a052c89d0149225e45080a4912b226c052488d913e0292036c89700d9222644a806c80a322340284887910e014243ac88900a1002e43a800a90e721cc005487190e2002a4afc48512bd373641b8dcc9bbb184c5d44dbf8f7637726dac7bd1b6933863698ce0934f1ed44d34d018c22340264dc6711935322600b8c88998f1ecc6634bc78f7a2f1a6cbc0411b2d366e3d38d9a9a9f19d46a748818f6a22026c7c83b1b1d36a63dd8cd8986b1ee461a4bcf8a062f3a658c7b11961305630c8c149b4319bc6d44c8b8d0e3682435c7b510d52e760208b9c8173009405c40d3806a034a0d5c03703550de601c837886fb00e41be437b80720dea1a2c02906892e960148ba4868f00a41a344638116118a233c08b08cd1196045846499071a4c6684bb790a22eda626c041189900c60188c8a890700c46414481812612021cdc04107350e4e0208392872f01041cb439980820e621cac0410729) (ReplayFast.packedGroup 6 0x206c40b82d305a23a8c54581bf13c21fcc1008f11054a09fc437851f09da2dc446c89511da106fe4d589a511b2147c28e80ff051210cc71288ba809f2a242a48a9309da29ec02789b9136e26f46b6887917f6348c3f987ef1e2a393c15082a3054a327a027ca93151213b42a48a3b140a272479289ab135a26bc4d88d6d10f2355c6918ed1037e30bc40c881b150a3a8c2bf858f1e462a2c76a8b71111e116c491804f016e059c24e849b0bca1ea47708341031e119433e86d30c5906fe2a484ed1da234d443c8a7f147628144e482cf05a60b445b881bf1e3a3aac2ef82a31516058c07581910dbe0c5c24e82451dc2070e0e58202837f28141698a3b05a2224c4528b71115a21e46b684ed0a9227242bf8589102a2a1478c8eed054a02dc0b3849d024e1ea43d68ee105163b7c07681c3037e22ca792ca8909da2a4c78a8e4f10353c7e207847a9d471f0c34786851de9116e544858f0a923c7c2768a3b140a27247918b711d4621bc5458c830f862a04336804308b60cf41d84f238e561c745468ceb1521327e4e48a3b0a92176c202886f124a177c0b18a7f140a0c4c17182e51e4210947558a8b13ba327c2324f21947a004c00b801512313c7e544858d0b1e28ec50289c91e3e2dc443786cf1e25393e5448589150a16342c785490fde1fcc15282a3147628144e48f1110de2dc478f8819137226ec6b688791a6a3c8464187c3150219b43478e4f15213c8651d8a0513922a2c4ee8c9f152235e45404f1f8e4e3c4a78ec54909da177c0b385db140a28ec7688b71139238644378a911d0a2a0478dc6950f853c662a48ed51516320c3e18a810cda1a3c54884611e2f09343b74ed583221b7c76a8a8109fa134c3e483890cda2ebc5464eed940a28ec5b88549139221bc7888ea315161f0c336868f1d7a2a42751cb7110de223c2768ea3068602cc7768ee9031e18ca78aca7f05a20b4c1678549147628144e487f30fde0a8415182a50626058c2768f1110de2dc42c685df12a22f6440b87251e271f645474f118dba1b645458d7b1521327e76a83410dba063c64f84989bc315246f04f0f98ae206a4ffc3db123a01444ff800a9e1b184433986309e1700544904f0991b60a42742c54d1d09025e04b849109853c1e12987989e0b1c7c5a84f0386b212b204ec491013a130a780c35309593bfe5c788b6981b166c6064efd886e12fa609c59b18263122768c58d1da13bae4478eeb16e108b611687cf15293bee0e087689df319b43e14ef78c262a3a77aca910e2a2a32779ca8f0e1e2a42778c34107593bbe3458c2c9ddb02dc0598eeb99563b4c4364ee98c2e18544364ee78b123ae2772c71f166d3b8e59c870f166d3b86244848b10d93b7e04e80d29dbb061c0f14edb890a2c8276cced70362136c2db8eb29daf06c41c88eb29dab0d0433f84990f522ec2191c32311cd3a8e4478b7119563a8c1a1849a9da7122419c84989da310b42ed4ecf868218ba766c4fd1c893b2e38a8ada9d932d143878b429d8f2b743878ade9d8b184c58c4ec38682126a760c6930f813afe0d18cc29d7b1da43b3824b1c313aee244861f11753ae624284c29d6f121445d4eb582aa0c52759c017002600fa758c6b107fe1ada757c6f10c8d3a6e02183b09c9b1a0c3204e2b8daa117c3b3422d845a3a6c54b8a95152638ac26e87c49c572a0c5448a870a6a16147158a8b1c9a26f46918eab9d561f0a726ca89150e16143e18e511c993aae349868f150232ec5484e2b8a6a121c2c28a3b140a38ac24e892b17ba23645ec89530a3e14743e18e511036205c2ed80fd08660b4414483fb004622e448e861507b538ae29a84870b0a28ec50289c91c563aac40d82890a3e25143e2887909fa1264756c34115013aae12f825d0a6a121c4dc89b7137626f443c88df1a46126428f851d0bb60cec1a18341051a03e414184271706248c655846503221b5c12682029c5714d42438585147628144e48e2b1036205c16982d10f8a13f454080b30682126449588d91172147430a861708662dca715c535090e26e44db89bd10f222ec46f8d230932185430b86130a3e14742ed834301fe109c7154ea98e5e198a753c6850d1e3a9659a871516713a8e2a5854710dd3a86244848b17053a7e56c868515b53a7623084f10bb53a6e1168bf115253a6624a88709d2f13c40218893075e0ec44848e95863a0df269cc6c108c234e2749c4610e1e1d9a748c4f70f813a3e5318a2511090e861d0839f0bb506960d2888e9d1b16145434e8b8926239a744c1a9034e2dca743c5371d0b116c2ed4e839aaa2f44616844f1d0305742e34e7f8c8a18fc10a819a9cfb324423d4e7b920a23ea73ccb5708c22bca73bc917195539d6342868f1cbe11845a74e7398a21262738cd230bb539be38a8c2b197539b66888ca09cd739ac58084e115d939ae26f84e515cd39a65e288169ccf14d424e422d845a2a4c54a8a971c422a245438a8509ce12343e68a8f0f8619b434786850d262a445468a810e1e399630c8e6386e224e2730c68f0c81397e342869315e1397630c871f11ce396e4db88169cb311341c94e578d0a198a72ac353066108b61168a8a9c9f118471ac24b0edd08b613d8e35045a2a4a123c2d305a22212116ce21150a2a1c11684e7151108b65448e55152a0b3c2468a97185e393c4dc89b71376)) (q (ReplayFast.packedGroup 6 0x3e6636987669f2f154c2a882469f2b269446c851c9f2701f406f4f9190fe22f27c7c4ef1de13e361db832b06bd167e2ab84ae81d303a42cf4f8b8c12183c220825a9a6f2fcc60184e91a6d3e2640b8caf0e2a2d327c3c85d1d8314147604f858b6216b47594f83988632ba7c0c27d10313dfe5c488b69efb022c044876e9ef70b447bcc71d10312ffe37e8bfe9eeb0cf41d445b99eea023c04985b90c1d3dde2b384ae9eeb023c049860c9ee700e401a84c49ee318644734f6f80a224a27b6c5250a3a03fc07c853d17013dae360862a9ed322245b8894b0b3e121c437833d0a7a12625bdc4ff0aae3c0a08fc4f916f5013e0278a93023e3d9e42d8a7e9ebb139469bc3710eaf193c3d484be823f2a4c7ae8a97147628144e48a89009e2a4408f857f0b1e16342c48a850eae2a0434084611ece34dc44780231eca242c4d589a51aae2f6440c8715114b13c44524d378e3a092c69b4f6788c21a042c48a850b1a163c2bf8a3b140a27241688815111e13c40218f65135626b46ab8d351d360ebc3b3833306ce1afc36984d315161efc31f4f6593963cd4655854d0db21fba79ac54f1c330a943f9475789fa134c26a836707120e141c08a8d0e2a1d5c40c89b917e6256c6418a8a8eaf0b3c53d80db01b23c8464f8918823f3d745488a93152e28ec4e48a890eae1a04230811f103626e44db89bb137a355c5fd8d351a46272c70c8a91103626dc5fd89cb137a348c5448757147628144e4871d0e363c8e23084f11d3a3a142f1854f1e45047e54b8a891eba2a4c548875708c21a0451d89c9023e205c4dc89b7137626f46ab8bfb1a6a348c4e58e198ece1b6436984610d0213c40218e9b1d3a0ebc18e854f0a92116e1a388ff110d047e54b82d105a62a247ae8a9315221d5c23086811476281438a871b0046242c08f84f10086386422d89aa9c33272c1688a0514760b4c38d888f139213c470c411f8e3611843408a3b140a27242728f35135a26bc69a8d23023e3a1412386db1ec709343b84f3589ca0b441698a0514761c6c44789c91396386651e8d5713961c54546871b0e1611843408a3b140a27240218e9b075e0d9c72b8a8b13ba0cfc2a78246947b25546cf8e851955272e15186db0fe11d5e54087571396206c4dc8c03147a26f469189bb1a6a26dc5fd8bf310f235b470c8a8d03762a2c4ce899b150613742a485df1e5e320c5424f2f980621e475c80e319b506ee6d086d303762eba70cc68d13422a0c2a487ef13ba1afc641863f150a0ccc6c64a3d8e161c54546868d1e62198c542836713423cd454149cb947628144e482cf05a60b4453d87571396205c4db89bb137a2fec69a8d231e8228f42a785491d7a2a0c369899d151528f63f989dd054a266c70c84dd0bb5272e51e89cb0e161c54546868d0cca198c0d881b307060e1c797803e8eaf19dc33e8a8d151626844cd8c831506137454285490eae205c403c9b9137a1d6e43c8c031a46336c4038eb88eaf1d6c3ab8f618bb63d7e67c87ee9ebb013c54a8a9310a229fa69bcd371031116e6ab845a9eb718740d386509eb30cb4208835e9eaf1a1c61f4f559a4617827a9c37107513d4622f84090ecd3d3e24384989e9b187c4384f4386d23d0a7a5c0af09653d2627a84ac9e8f1b643b34f458c82191c349835c9aa31ca41b78d5118913d0e24784be9e83093436d87689e7f1a041d74f1d974e358c0538f1c9e7b300c2644f3b99f2176a79cc08b1c313cde27b8cf69e6b137c799c485097d3cae0218f2a9e631a346164f2f9d663cb606a82729e573a6c1d7833506f93ca627e8b7a9e4f23644a84f258bc63a1c791c16511093c7627b8d63095a2784061832b0a62016c3ec844507e93c66372863e9e2b11847284e958a763a52788cb590c262d1a776c4e5023f1184650811f0bc53a8e22e86c50ecd3a5607c851e9ca31a0474d4e49836619aa712c3331d35327e0d6827093c304ac05480c2914b010c22dc3af1d2a0ec2116c0390066392450841bf8d0e30b2027c22d152e2a240278a8308b62a1c29c8a93037e26e44db89bd17e6348c71241bf95122a1c2c28539147628144e4881b102e1f0c16982d11d461f1454584f7150a12340df89e10fe63c4415288a488b708b454b804f15062a245498c9f137226dc4dd89bd137e22b46ab8c0317e62fec69a8d231c4a15342a7845b1ca13b5615187f103ea0a3a728ca83147628144e487c30f8a19b426e84f70a062a1454080431c9e3944437888711463aac76a8b71019e05940a680ed013a02e276ac66d1daa2a442308edf8e3a38d276ac66d0d1e1a245458a8d06e21cac6194eab85a60b445b84e5185461fc436f86db15161a3c5484e4f88aa0db41d74e2597f628ec4e487f30fde0a8c152845b17e22a1427385df0bb60594202886f147628143e1866d0f8a140c5408ca108aa2a445b8868f0d122a2c546861106e206a432a4c9f845a2a5c0278a8315262a2422d87c31ca23c4a452ca3b140a272436f86d3114922ce36f8996914b21bc5488b710d123124546445b8b122fc454241cb90360b4416987f30fde176c76882a3080a2212027ca3b13922a242a4804f150e16142438a93039626e44db89bd17f6237c69189e10fe6147c28e820107fe0a9414180511176247419386a907b6109c27685da83972a1c2438a890b0a152451d8a051392) (ReplayFast.packedGroup 6 0x206a85ac8710292224a859c7cf01013dfe1e68f7f079d42c653a81bb14d92ff616d805904ce04ac098829f061e1f6c1178bfd04c942be36086aea15b09d48078272a1571ee440c50a9827200c4853c01b0189427e1348265026e427a852c26521470acc15a805ea14309a413286410c8a04dc20f909f842e017a7bcc2211ef13f6e3f787f30db20a94655448f97662efc3ab84bf098e1ca43d4848f09223f6a3abcbb3177e1d5a84ec02b0791426e46189bca133090417e807d0e9d425e2748e6299531b04654509589ee12b2849c4210276017a74cc4931d3104a629887dd029e04a408750918e6e16b4228508f814e12ba846c8df0f6a14747d3881b0866051404c8117045622244498b71116221c477481012117097447350898f3a1b141e986aea10f2024842c4b30c7a09aa841c1cf0d6d420623c84ff0c0933063d886dd198122ce3d888b282d3216c83f831302d2017a83fc85b11db094c18842d585aa23b4655507d9d0a176c2ef8455023a221283dca41002a004c00b8940a0f3057406e507788f2217c30750758052009c31750738cca198c1c181b100811b8602889790dc141c622f854720a541be0ad80dea0db2a045488a850cea0dc449c906b8e1a2a3a5d5c3c3006100360068baa9f8300347e04f85801a3e127dcc00d1f712ffe0068bfe9fa300347e84c05801a301276bc00d1dad3ace0068eb29db3003476c4e0d801a383203bc00d00ed28760068a1c80eb003403a403d801a00f203cc00d00f100fe006803e9b9b00346e64041801a01024e3c00d138d15be006856e8e0700343814d95801a36526f6c00d1bd9362e0068d8a9833003460c4933801a24ca5d0c00d1741017e006805ea0d3107c1af50678b26205a832c41107e5418e096810ea0c31b4c5d7505f840e078a82ec26520b7083412b5059857a04c41335057826a05c282ac1390189414e2c485daa0a311e434583c8a09b2ebc4cb904ca09f0644826c18f1701412e34a90498a0a1f02823c68d0f8541162828e44a08714143e250418e7a06da81fc505182d40f606d8272a07721747d750398086402e74d900b075940de0ab80dea06b164c6575033819e165475c50318ce60dc41a08d74a03b010c80e502f81b609e2816c59b1891007e0dd801ea0570574139502984620c5a813c313061e1e2c4305021891a4082812c2e501bd408e0a88316a043164c261501f88e21e3a80ec36b0759406e0648919859e09ca016c8430f8900462c9881a801f12342c084c2801b0044007800d005a246280cc3711f9d3b9e2a48cb4805f1eec773402d805a00bc1345017890a131280ac1410286206a809cd4b098940463dc804ea01f08f40db500d847e06da805c42908cd402619a8b80a00f1ecc29f87f2a00b121c29f849ca007216461050018b360db425f4fff8e1e2062761c4ef1d85305e42d8c169ffb1c3c5cd4ffb836a19aa7fcc725111d3fde21684629feb15443f748e9863e0f62153c87511d20a9a7f9c23504ad379e1698de6903f1c6c40f4ff18b023282201c401080632d27f7c1250242336a694c59b1a513fb65fd87ef17ba239c31284989fd7063c3164fe989f63e725f2c4fb17c93f9e334873903693f9630a861717053f8e38a8db09fc3182c3df86069fbf0dc45bbc61916ed3f762428ca51a2232ea7afc83b1ebe32827edc655019e3a227ecc34306762e027ebc8b913493f5630c8938994b1ef46524b778e1a2dda7e9c4f3095d3f4637886ef00bd1c2602d80590e113f3e3de84c51f9b352c32a4fcb8f7a0dc433c80430caa3f1e62983ae9f8b0dd41bb8b729f830b0c162805e9eff0cac1cd4efb9836260a0aac15500892ea63da8ba89bf73dfc31549899032173e0d18d40837720d436987b10c2219bc3dc87150376193c4b48bf31836261477d8bae837720d438a87b9037620647e282cf102e19bc30886d30f62173c4c289831ada2fcc5fd8baf0c562f546d087ef0fe2068c203812503fa26241388a3e931300e47e045cf906a1c543dc81bb102e10d44c4803910323f140a5866f0c221b4c3d88f7d0ece223c0118923121637ec3158b89135a1fbc20185cf08c537ee21a831d08020de42c4846283771c5433788350f6226e44dd8d6d17e634d40dd49898e2a1ee43378611106a1b4c3d88989102e26e44dd8d6d1a6a37ec315498986e20d9c38a866f106a15fc7e38f7d14a626146b68989149e29bc7e4c4f709a53f1e2bf83710e2a19bc41a86d30f623f243b38fc708a611845ea89e313b62e244d687ef13e614cc4e984fb1f3d3f2601c87150f7219bc30888350da61ec44c28983130235b45fd8bd9175e18ac5ea87ef0fe220640fe833f024a3f147e0c86f1f813f1e01c87150f7219bc30888350da61ec43b3876908ba0e7c315895d17122f644d688190fde1fc47e28fc1024a07e44374fc58e2a19bc41a86d3045208846d089670ed13f0e0ab80dc9f8310d40a58b709f7f216c6bd4c05895e12c409d8c049757385c5d54b858c322e127dec6390c76108a7ddc3551e913ee600a801700793ede2cb8c489f6b1cbc3324c6788e2319a7d9c4d7089631327d8c4e916393ebe28087c49f5b0d6c4ac4fab811602141d88a4a9f53164c58a4fa7890e147a7d2c0a701853e8e12987949f4305dc0f881d49a531c6c1b68d289f3f21743024f9d90ba1f127cdc20f04ad)))) (q (q (q (ReplayFast.packedGroup 6 0x1614859408394e229240478a6101063efc536408da17625ea041c2b714ba20ec0468a4d0d02020a046c91114aa2924666808d14a20adc52e84df0f6615240478a610d261f0c4228a790fde16243adc9ab0eb626ba041c2b714ba20ec0468a510f6615246af82b714ba118441d8705122229545248ccd011a294426f84850f6615245008083138a21e4601849d1a2a02bc13382a10ff226b44d78d351a46335c3b38ca10bca09341118efd0b16046c442491194920adc52e808d14a215240478a611402020c5388c83149a13ac48889a3135626b44d78d571a6a348c7df8a6d0d02118466b8cbb0bca1d9c126822321ce050c5b88043056e29742758083138a0ec419e816710dd2f3e3408e929347023452887b3056e440c52e492d906e1fba488c08f14c20adc52e8833107635ec53648838b1a3122373cd63014e2e9a046ca71011a023c5308d71149a1a044d1408d94e202344418a6512220d9c520808f14c21a14331870b125a29e437389a3a1e229b2488c911134629b2488c08d110629940478a610d0a13dc52a82b714ba35c452684f1008601c40378073107611841d7890d1aae2f644c2876714921c2c72b86650726006c00e80df036a09cc2f382cf185e29e2441c4f714aa0adc52e808f14c235c452684f100860dc44d18a6d08c2244444149a3811e43c4530408d811e298467b8a65011a29b43478ce30f91023615b8a5d011e29846b88a4d09e2010c02984611106355c74d83af0666023484a8a5491070adc52e8461107626143b382b714ba363c38a8a690fa629e2373c2b714ba023c5308d71149a118441d84f100a61d9c6df898514aa355c71290948c5318448634627830a06722adc0190306362a0fcc01d06c503963d883410a923592047ca4114e234745388a49011e1ec40728a74811f18a43e286e7149a292442d8a6d0cf60adc52e84610c4e214453a8d4500ae188c029855b14a218a44d184f1011e295484a83331d36243c6ab8c1b130a35ac317408f90a229d442d8a6d10660adc52e8a010122023c041806f138a12dc2c48dbf01be1c6c38e8883061e0b3c61789b7137626f45fd8d351a461fc466b81f91e45220e18188828c53189c3738a4d0ab6294452484f714aa1c145db8a751a8a2f3c42d86290cf629b25e7c2b714ba20dc048808f062e0c6416782a11b8e30ba314c55b14a213dc52a880b0c52189c5248705176e29d46a282b714ba16243738a4d00e201bc039885b14da3d7c3ec85390101189e3738a4d0ab629440298a490c4601c4037807300ae29943088671179e189c00d835f21a212ca313ca6517e22954526837100e201bc03980df1e421ee440582b714ba0244047807100de2edc53a8317063220dc16782ab185e0bf44dc827517e6189a4d1c01b13452f3e524885110b642c2373c55b14a2292428186e714ca2f3c53681bb17ce29d25e7c85b1af22f3a373c55b134229422adc2b714ba1ed43738a650ab629d441b8d450a921fbc4d589af1ada21e469190bd149a339c52a85890f76137c883cf2f0bbd42f63da82b714ba13ac1a084990f5219fc31546e7949201c403780730dce42f453a46e78dce1ee43da8a49056e29740dd854914da216c882c2b714ba20dc048808f062e0c6416782a11a062062373c61114920adc52e809301221c2c38a86e714da29d442d88370f2a1e5c35f866d0d2a431c52651038a921fba880c2b700de01cc26987d90b8d43fe06f90aca1fb1eec2c484850a9212fc6ed87eea1f7184432850f98b0a205a6a2c6d314da1a246a2402f89be00ba87bc7b10d92184c658862d21eb0a84877c18b04c942fe0c1819c8dcf1c54536884d0dcd36d619783949a7b12342c98ca4856f34f415b4d8586e236d22dcc019021d0ade15b8a510b7214045384d3b903605242614d158f66154419e849899bb16bc30342b794e20adc41985b9217e29d4049808f00a6182c2bf8d1514f220d453690f50f850ade5388d851a7a16e469d80930122023c3dd90ef14da3374305857f056e205c385879714e243d63368d3b0f76138c5008083138a14143478689149a2984532903121e70dc4247890c856f34ec4058093011e34f466e860b0afe43bc53687bb0b72121427180911372300c25f836714e214145268ca514ca1a243cc8ea9056e43c67df8a48a1df29c485f8a751a761eec69e85b9090a138c3d980930122023c02985050c1629342bf8d2b14ca29243e18319062e1a1415082cf14c2206c3698dc6a1db033c2ce84c29dfb10e477e4c0d977e2f6460650eb866618fa85dc7b321d534ee52a8a711a7642ea875c9b9136e21e45fd849921d31fbc630c33318c1439e21584390ecd257e19e840c8e0b01c403780731e4118ce34287c2856f29841a087b514f21afc049809100aa015c5348705056e18a430986330cda25743cb8bd9177e257a872c6750c32425a871c269014e362a870c1650bbd437e364862ca1bb3dbc23250db924a11926b2c6d31ac924be36187b3125d43665f9864ea1af2e3c4dd897aa1ab121473150d3976e2922868c0bf1e41433e34a87c6a19b15246904ca98f6a19ec65450cb8f66363c2a4898317f63482864c46106821d9c77d862aa18f1524862c3410f623592861c485212d430660d8936a17f156c53850bd976e3c8285dc4fb0b7142e65ec8c0a84c321cc13050b7859e) (ReplayFast.packedGroup 6 0x175633e8ce683e320ec2a4896d135a25dc5cd8b99134a236469a89ab1ada26bc364861319ce21ac31687670ed20cec0bb81f108b2087479c8b7111a223dc770886d03a60f6407f80b51d2a0a942ea889aa09f112c039503790ba2a22819c85d14fd07560bf81d4a0631384540502186e21c7c680500584a20c42800c5a71e4125f65ec88d91036205c28e822b086625f27f6c1b304e13f8e1a084e1090a184465287e9126d28c63098a30901f0d0427087bb090a18441b886710fd224dc4b48ca5101e193a3f4cc1b17ba18ac3f484989faf19c46804fcb890a13844c74fc594fe0b9c53d4fc389be16042ed4fad890a3db67eb87ee9ecb0f3c015c03b00553d7e02c857c9ebb2b1c3698ac09e5f02ac0874f2b8ce219bc57a4edd8076004c7dc4d538c22354a759ca9120d62a326f0cde1160214fc5914e939356355c1d44e8f887a103c23e4e899dfe33ca739c03b002a005c009893c9cbb056c5c94e4f85ce2b4a718c333079538961388a7a9b6b08fc0384d3781b61352038c03b00e1334e6f08cd29a6719c469b4c278f6a34ca314c6710c51039641d80e494e31ee472e4a358d4628d2532c839184d1d2e3378a708e931ee453245778e9201fc3a545738ae6016c2bb4d71890e3db26b2c3251c61357e3da8fec9a8b13bc7954d378c224312699c67b2191345e41d8f6499cf1ec46b240e58cf60392013c027209d337e01c8fc499ab20d47f14ccd89c63cba654c0371d11328e38690e4981b1eec6064c7989c640c2635c7bd1a6d31262748fca946b1ec451a4c2993d23a3a613c7bb18912f6e30990ae976f1eec876481f9072207a53cc7bb200129d6271903294e31ec48304a6d8dea3eb2534c4e51c9d265e339899686f70c941bd4a658c323352459c673116525b63d8896c94c319d47ef4a5d8c2632a252ac71f215500463dd801094a31ecc8024a4d8f764082524c4f31eed290611b8edc938b11146da49a3830a417a488c0ab1f8524061e5843f079d0ade01d80150026005c480409198d60202047c0ab206d020601d8013002e00544e340738076309a038c0151d6501be5868b69005e2c7a01dc07300de01c401d8f2080ab066c323403b94e2023c530803b149a1a4c6418a5514922edc53a808112562efc02a808f14c200ec5268d7114a2320c52a84850d26024415b8a5d0f8620cc5248a41176e33344228a751d7229e42a480c921761d5e48c881a8e0b0b9c13846e7859e20622f3c2a1012702bc13340838a923632040c0830d7e00ec526808f14c218fc040835914a1024601d8a4d011e298415b8a5d14e235c42768a508103023c53082b714ba020c3d985490d7e43ac6c640578032065c6c54055856e29742c48ce714f100ee01d8a4880a702bc24d403b8bce0e740478a61056e2974038805500e6015c5388d1712220d7401d86bf0e0a271431b8a6d0e0e29a43a7846110a23a4452a83930eae395c33a8a64807729c40478a610126024401d868f10b61e6201dc5e71a2e29e45388333056e2974038806f00e629b463c8461007629a4387805314ea214466f87cf0102161434084f1103a2f6c74d40538d86020a01dc5e71a2e0e740398071007629e453287b914da1c5433a8c4d056e29742308c7900de1f643e6808114ea161440b89b9137a300c5f98d231eba347452a84dd220100ee2f38057073a24441ae808f14c229c4038805500e61a14320803b00321f6c02981e30fb21c2c1f986bc80a7014c3e68a748077023c530868500762fd46514053856e297453684611a2e31e42f38057073a24441ae8a7914e2014c038806f00e61f6404085c70a721b9c52a84e512f630a482949119346179c1958d1714e2023c53082b714ba01c402a807300ae1afc38289c514da1c1c534874f08c2395c53286751221268e15b8a5d011e29842f3835314a213ac68b8a7914e20ccc038806f00e6268c419885b10a229b453a846101061ecc2a486c314d21f6404084871ce634724d1cd17011e298453885e700e201cc69989a31a8a18cc3a84d45865a007403880550d7a1f6c0f149a3856e29745388d3314da11840478a610bce0d4c52884eb0656345c199807100e61d3c72b8a65134619d474d49a39a2e29e43dc8a69056e297463c8a6d121a355c5ec89851346363c53a4d33811e298404980911a6534c63f985df0402405483e4d1d8b0a14e42ed4ce3907a1f0a488ca6d0e1a0adc52e807100de01cc53c8c790f721d9c4c08bd91221328e039801d03060e4c334475794da0adc52e8a7918f21eec3878d091891179e038806f00e63c842f3808f14c218fc3828ca314e1179e0478a61056e2974038806f00e619b42f38a5509ca29c4347868514da29943de83710eae29e46738d1d097e12346714d1d86e20adc52e846109ca244a673c2b714ba01c403780730b02338e3ea80809947015402b89c521a61c1a3abc3710f7a0adc52e846109ca162438a8757194531262c48cae938b023c53086bf0dda27122f3c08f14c2179c6988a6c92e3060c856496b8032030a382c08f14c21afc37989c48bcf12dc4b58a71212a023c53086850e0a2944532808f14c20adc52e8071148228045248197176e179c0db90ad14ea29e44b885490f661ee438a82671b264412500cd8b21c6006485649c5810629d24d1c7cb14f20adc52e807100de01cc5348911995e)) (q (ReplayFast.packedGroup 6 0x2d5451c8efb1b1d48de4fc8b63169e2d5c5a28b1b2442487438f87b11a0148d65b48b1f0b122cf2900d201162948ce59a8589162d48c65b18b1b0b122ce2917c371163148b690f8b20a4572da458f8b5b167a2d4c88d8a60a4532c6c7eacb63169e2d5c910871f1fa9489e59f8afb161e2d542a48fdca44b2d8c5a7916116ad488e57c8b61163e2d6c6518b52a4432d3c1b88af4a43f2bec5b18b5d19462d5290ec7b91b49486e5b08b69163e2d6c5a48b0d167a1b043da862b188629926a6cd4d168618645a052198c5e2a9a90bd20f16c620dc59c520f906a483a90acb3f161e137c59052138c562a9a908ca9703762a2a907c83b167d020e0418b20a41b0aac549520ba3d62d948f8cb6b23e22d7a041cb3f01062c3a8f8cb59161647c459d52098f7a3692903cb1d0b122cea902cc430c55480e3878dbea403162459951ff8a922cca8fec485163947ee495893117b22e2440d8a38a3f320ec56b51f78f621ecc58151f5a3ea138c2738b00a3eb2c4c2768afca3e72c4c57e8b1b163247c62a4892ea3df2a843de8aa8a3db2a745568aab1552363c55251eba2622d928f4c41706b923d68868606803f007c47a51e796a614fc5934c698d1231a28f2c05b00ba0b328f1c691187d47864b989688e4706a43918650923f005448f51df882e10743074e898c323a228eec2e3062d329e3da8ca6a3b71cc43998edca3b332d424c84871621475e1a483c9081e0cc28eac41d22d5474e12f88b8a3870ccc8e148f181ae136a16cc06d11e20b62725c0f91c9547464d59136a39f0b241e451cd8b7e473241fc7a50f3620fa8e6c5bd00e1472e343911ca39320c48ded1bd04f2466c8c551c796c2289c59e51b3836609e48d984d11c0d444600981b3222143c627a90f0a38b12c44f580c2a38317bc8e051c38a6612b28d4d1a90d5d47062f484aca37f0e3c02051bd81b645d28d9d1bb04f244448ba91b3007946ee17a902ea37319ac39b8739002946de06d82e504f1468e1c882e505c6468a8dac0431bd146ce1c7866aa363183c2d6825aa35f355427a8441140d46b61198794a357395431d90e2a3530ccc1e88330923f004c00b891ea34f0b9403982e3234b3b7413a51a3802a464a8cfc26f233e19aa8d0c7430e823b728cfc7370e723b728cec7970f1e084412a519b8b7e036c33084daa3331c0c3c9519785422f5a8cac735109220c28c9c38f0722004c0205191826601128c7c2a104cd251e00b8013002a251a8c6c4db072202026f5c1b300e21d146f5518b83663b5c26d518987be114420b83309b833b7406c81ad1b8200f28c3d1870272449c0625187a30203148c2c05f06b612b28c0c05b026246028c1c2cb00b604cc09d918184b6181a8bfcd8b018a01640ce517d8cca06cc048517b887e0e4a8bcc50d095d45de0cb8268a2eb1d143a38edca2e709a413389a91f7a45aa8b8c199213e191a8b7cc2b0bc13fe611882569eeb1c9c7fc440388063dd28b6c53f0a4545ae15d82b900bd35e642d8d7882ab183c0aa8604a2d308240f3516785e63fb28b2c2970526097412f82a505462e028b1c68d17a5458638f8d3f198539663328e590cd1457e35f8cc8a2bb065c3234281937226dc4b988bb05021ac28adc02b078d07860f08014a2b306c434f51578f121822157c2af055a017a8aac6870121454e1e98884a2a30b6c138514f8b26425a8a6c7b1151505a659d8535165900ee01d8168a12700ec849509f8076427a852c03b2149428601d90a0801b00ec0064fc180763f027c2c03b1f093ee601d8fb897ff00ec5ff4fd180763f42602c03b18093b5e01d8ed69db300ec76c4e0d8076383200ac03b0029004e01d8012802f00ec00b456f807615ba381c03b0e05365601d8d949bdb00ec6f64c898076322260cc03b183124ce01d8932973b00ec5ce4ba180762e825c9c03b1725017e01d805ea29708041535149965e00445b445638076158c2af805ea28f12342c08ca4a1bf184c86f4f0b8076005c78551458896113c67a51438d9234ca8a0c03b0ade1c1a6ccc79d0f361c5433a8d98a27f1824306841904b5428e01d90a2a27b084c89dc13b059544e610b821504d944de2a4896ca13b00ec346909ca26b1ecc41b91029cbb00ec13a86691cba1992899cdad0ecd44c659d883b16bd44be26a912d814e037222ac36f08aa0eba895c23f036944a625784b309fe0d7a893c03b0aca15a402f5125803209d4891c0a7135144862728ca4a23f08e40f1511d80760d64781863f0c8a27ac210821500bd446e5c789bb0e2a1eec88cc83919b1445e2c48d2aa22b0dc427487bd14c2352e6a584c687e7111419783f2a22721bc43680b501ea225a888c0d904f1443e00d80de9e5f055c7975091872211c4848510d82620112885c6c3151d44263418664a20b14fc3f751018d0e1992878c38509a543b6141851ea1cb1c7c547500182be4002869c2530631434601d87910f1e094c23b8d9512662022864c0d700e9431e2a485891102137c24287b9137226dc4de887918062fec6918cb519b612fc3f787f320a60d0c09083770dbe437278fc43d1e3d431624284e11acd42f601d85f502da37b43ca50b3809e29f2858c11713fd42be3d188350cf6339a855c69510b24122835c4fb0f91418627d84d29faf0d047eb505f83661992468c8e7136e208244dccff12d9) (ReplayFast.packedGroup 6 0x19b43ca883324894ac651c8b68a55f0d841b2801b139d4ab61e0841706c94aae0948606a547016c02e82caa5330edc195836087df1f741f7529195c64a5454b528f93f2453454b881b137235b43158ad8a4b7064c10c43ef87de49d400a823900e6496c31d8188a50b132c1c9527582be05649478530a4b71f643ea8239047a01ec92d83ef00320ccc3368d49253249d41e183b7254606240c592850d2a1f3c6b4929b0afe353416792ab2412206c4dc8d6d25222a9c1718ad8a52318c431787b125214aae03d85a517760374954c2e3254f219c3e25285a4ea0f0494c87d5066608cc120866d250a1f3c952c2cf24894a8e298926b095d49d694c83ef1a921f54119824100f6007400c833306be016c20b810f0a6249d495188330f2a1a6a951c69d04660904167929b0afe062c3e7866d0d361e5442d8ae315b235343d8863125024a863dc8adaa5372b941718ab2a533090494c83b71c0d4a661f78d490faa08f4120807b003a0064199866d06be016c20b9275021e062c29887cf1c0e0e4c2d284d109964a6434482750f8a20cc90cd29b24324a7e4fc92911691486690c929d9836260c54e8aab154a2f3c556529b96962d7457d8b69167e2d8c86f84610086313e2788c4ea5331f3c350823304821e5443282e3155d437e3d890dea4b71f7492d529783be062294ac83515bd4a4e6a68ab3154e206c4dc8d6d0c5627e4948cb5b0d822d8292dc3ef24b618ec93a928f8fb23522946d27f25172c2c3d98b64a4ff013c564527d9036206491887152465496e1f7927d07820edc1e1801d06660d8c164927b00b649d402e8019021e14c43ec925b24fd4a0e6a682cf05c61f144199282a50b20cc3ca8698a4ff00541198241003249fc17b928503421f1418180c504cd4a266638ab2a50b00547038019250a172434c928790be1e52942c0dd09ad49fe1208e0704660b3c1718d4d0f9e47dc2bf818b0cda49fc34a87c51066219c2d2920925074a043188ad8a4ff35348fb857f0cda1a643ca883310ca1694904927f0c624a064ae8bd910362b9293fd20923ee48fc5a5525b802a496c1748a9aa3ef47dc5a487b5161949f600e836106ba18ec2089275a4ea49ee0af81590a6149d600a80730472062292dc2f505e600521f7c7dd07de1f5492d83c3076e0d641aa807d00fe0bf417d807d00321f3c257926b24ea49dc93e85b70b4e4824549869524f549f625792770f9e134c9048a930d2a40ec93dc7c510662a5493cd14d009e2b345608ac303762b1a93bd2670182064c02f527599ea45142248530a4d704ac087525b80fa1f7403f87d505fa0bec1f7925b0c760d6c933926924d616dc2d387d9152649b63479272a4d71f6403e807f05fa49a417d926d24d61a7c81d9273951a2a145448a971522446c926527188921e52937caf7163a139459d526d80fa01fc17e926924d61a7c78ecf1d1f9149ae3478a92a4d301fc03e80190fb206c40c4914503ce01640878531088a112467a525b80fa1f7403f87d505fa0bec1f7801d00320d7c02d8411082e043c29887d90f9e15fc2db85a7089e451434e869b0cda216c3ca87c505fe037c254827504ce068c92d9263152933169048b2116aa331457d5263951220dc54b525ba412494c5b48b5b22c22d4a929d209229a42ca926ca8d150a2a3c5308a8087df1f7403f807d003a0ccc926863b24a60f8422283ef087a111c7a2835d07861a1c348925b05f6499c26987cf24160c2630283090c0d496e269925b0c0a49864258ae0a4b71f2c8f852518c3219428fed251163947c68f58b6523e247f458552599612121458d5255960e18645825253a49a18ec3ee807f00fa00743ea82fd24b649543478f4500ba49842bf85b70b4e1f640f3818903461f3c90486930d1e19b49159217244a494c132920923ea489c92c87b3009e2adc55d8ac3158a49946515259960e45845825227a44e2c8292ac7dd249a01f403f87d505fa496c17d863b0666495493185b70b4e1f6492c835724ce1f3c905d20923d6482c3cf804f24c9499e8b58264a4cb2aec2428ab8a4b300741ae915924b1498e92d926180fa007400c87d90a6215dc087805b06ba0edc1e08450a4bf007400c8531021e016c1ae925d87860edc269525b8c7601fc00e87d90d0e06c41ae9259831201740f352558fba1f54926863b003a19b4348868306ba01f400c805b021e017403f87cf0fb214c40f3857f0b6e169c0c481a324aa495e91e8b66a4ab48243ec8b6716a245845ac525380ae4792928c7bd16a149363ee807f00fa007400c82cf066619b41b182c906c2016c1e1810f0faa0bec92686950d1a47ee3ea87d90f9e1f142988d4d106621742bf85b7243648244fc91f723f6020c40d89b9136e35b45fd924f8c561fbc8ffd1ff160549363ee807f00fa0b2400c801d06c6016c08787d505fa0b3c199866d0faa49348a28530a49b1f643e785310b4e490e5b3923d2485492e6a68d6d17e649243d88630a4932d0c58a8b4115de0dc43a45247946a2a3a860d20915f62da45908b55167e0dc48a68a3909ca43042635209a4124874590523da47a2d92922cb6724872d645a38b5116ca29546218a34a47f353491f8f059e0a2d62920cb430e3e2d0291fc819137235b43188b46a47b20dc59d523b96b228d45a3522b95f248ac5b0523996961ec459f8afb16ba))) (q (q (ReplayFast.packedGroup 6 0x4c1296ec30925ea15fc167833325ba12bc3e28303260e1a6c1a592fb14394c1e949929f059e19b434689f9189e206c4dc89bb1ada34d497f818b04ca4c1653e9303809e4c068a68a94a5ff18bc975caef16862ccc5e78b44989f2d2c5b487b125d527e63cd92eb0f762ba458a8b1f16362c64589804313f228b42308c4ea5d72c8459f8afb16c64ac423084e5183b307474d52dd8cda4baa184d2dd20764b9c93a92531a9210f418452dda4ea4b7497f83c30d354bfe92984af1a920cb403c92fb814e42b2976d29324894b76171927525da1a347ac853124d64b74038865f0cba114420b847ea5db4bb49739252a5db35241968079136a2a4a929d2fb0a6145e694087d524ea45e442f925305fa0904119923725b61f1497650e5a1ca2a32976d2750faa494c17e807f048208f491b917904661694940885f0f2a0f04976869ca5fb2d1c5ac8b6515ee2c745a890218d924082976d2ed0cd54bee93584aea4a745e494089cf24ea0b8c81d8f9f139e4a048bc903b05c6217c93a90811eb2494c34e52f986e23402929c85f24a6182c094830500261cdc94352538ef611c40405179a5021f5493a917905fa01fc120823321821e5442d8aaea33f0edc1a58bbb014e01da8bcd2810faa273c93a83ef059e0ccc33682e322f215fc8cf83c309524bd42e4844f08824bac344885b24121e5417f826724a6498c5ad8b69163e2d4c57c871f10424bde63589b8a4a7494c54a52eba4ae4baa97ac5b7234d467e8cf8c7f0cda490a979c5b7002e004c6e6519f8afe19b43449257233e4bae5b392bf103626e46b68b4716b22d943d88a30a33f16dc8c98edd09ad45e693a91790d2a1a2442d8f59201e1f1429884a925b945e616783330cda495c9229275233e1a2c7ac853124d645e28cfc2e3233e4a441e1869ca52313542698edd251f03641c58040a33f464c8cf84daa5031f544e7927507de0b3c199866d05f60bdc03f8241047a48dc2bf928125d616949768ae10a0219ac6a6920925e24a449478a94a5e312bc977c275017e037a976c3b725c54bae03f85c925d61a6c1db834b1776036403b52eb8cd6134413a5281a4ea1f5417d92370466090403f82cf25024b6c57092e990b21f12972cadd0e3e2b6a96dc5ed0bde1e5291cc68b24714a062bf83330cda43043ca883310ca1a245718ad925424a0451a8adca5434a84960527580fa49d291bc7d5139e0b3c03f807b048208f41198d490a6249ac25783c325b64b9417192370a0213cc34b9239a5c619aa91bcd490a6249ac25783c3066619b494992e71ac61efc6d38d89063204b4087801b06be0e4c8f2866b04d248ac0c59237247249f492589b8a5cf0f0c35052e5878649ac17b92dd0d414b8e1958392a5bb358c8fd52db939e01ec93584af078608cc11e824100fe4b6c17192e30a024a1c20b92dd06bd4b8e86087950f7e2aba96dc9cf00f649ac2578233047a090403f87d507de0bdc96d84f325c2006c06f8274a5c34b1c03b52df96b61c7c5a952dd865619ac34e52dba1821e543df8864a3f347e456f52d5935229fa860c3c1082e11ea4e7c7dd139d3e7e2d38df8833f067c10c4f0b89d62c4a6fcc0131e15273e3e78f9f255a4a6416483ef0faa37e40ac852f255e273c22890c10d2a1a342bb50c182b249ac86051fba50609d24e7c0170026273c1b150c18faa0bec8b98a929bf31f547cf82c907de0b3c199866d0a62057c17e82fb25aa37e41e186950d1a42b48fd8edc9bf33e7c3ea82c90a62057c17d82fd07de4b542bf91f7255a0b3c199866d06c20d9400b805d0b6e169c2278df925264b5c96c90c109ba47cc40d89b7033a2fec96582a104ca42ca860c66d0faa14c42db85a725b24b5c94991f70f8a0c0c0ce826523ea47cc860804f15714b665a48b5b0c26486a860d2d7252647dc8f9804f158a2b0455b8abf21822b1a8f9c7a50f7647ca96bcb4b161e2d7457d8b6916c62cfc860c61301c937e68fb866d10b61a243ca819d215a0bfc064826521824b5c96c8df916194b6654a883715da2cd45998fe316254b5e904804f24a62b2a96ac7d502be0b3c969801700262482969c57f0b6e169c95f8b67247a206c4db8bfb16162d1c5ac8b65226e2cea968c8550f294b3e3da8b46a57f4afc5b352cd96a21ee45b352c596ce20d45af526b815249aa95fc7bb16394ad61358a92a50702ac06f4f9f847a090403d9299059e1f543e7866b256a4afc94182e3258a3e7a949d21716d22d8441c8b3c9f3f4a248fb83330cda3e7c2bf92929f3f4a248fb92ad25320b24199866d0a624abc1e184d325262acc5538f9f2593353490d9231037648ca941d299047a09043359283258b20cc34d83c30f894a0e3ea82f7253208f4120866b1a9a1f3c8fb92ad05920b3c199866d25824b141e192c90afe4aa42d2921d2502206c4db8bfb1ed64a3c96590f525053dae5a48b5b1ed62d82965c9f90fe14b2629892a70c0e04a4963c0ab04e94b1694c823d048219ac34d52c380f601fc95484cd0b914b063ea8ae4a57f4ad43e791f7253208f4120866b0faa08cc95683ef0d2a1e541b2883310b6216402e92a3033a099495c92bb257b013c55a52bb8f722a3295ccb4b161e2bec5b48b55193618a459f52b5a53208f4120866b256a1a6295bc1bb16bd4ad63e792b3a53208f4120866b0faa08cc95682cf0666) (ReplayFast.packedGroup 6 0x129426992bf0ac2155c255835f003a43064d489cfa536495c93f4697861210747c68c5b094a1f5426985610ac6155c199807f00f6090411e823904664304952801b003a0d2c3358697139e1a6c42d8fa2939f43fc17b4697a4120b3c336925725362d9c34b89cf247e3e8c0c592e6a54b0c2462d8557083a3e3425287d509a6158c2b0853306660d7c95286950d1a4aa43e282f7046608e4181821925a2064c4da8076a5a34824949927915614a9611e8241256e19b492b82cf254a4916345924485fb01fc17e52b78cd63532952d1eb2485400694f9000a5372d1c3d88b64a4872d1c5b28ce716bd316e3e78c5aa46f094c968521b92ca21fc5858cb51639316e184841d06ca120c95692990a660b3c199866d23ee1f5490d815f18b6005c96985a70b6e1a54346929324124b6494f92b298b715fc8fb8533059e19b491b86950d1a4a6c6a69243254a2d847b58c5b16a54a9694f91f7059e4acc989883505c62ab2921d2890f720b8c56d523796ca08cc120807f02be15fc8fb8533059e48dc2e492bf0bd21e5494f92c50fde3c3c5b35237847a0904167866d0b4a19ac921521b86660c2420e82c925324ab4241836507861f548fb85330cda134c91b92a50d2a1a346a692090aee4adc228921b002e054c571885d0c194a9626987d50a662d9495f91f7003a0b3c33692a5253e4b143f792b3135626946b68bd92562206438584510cd6005c0da815305ca218c30691f0a54b007400d866d0d164a943a9807d21fe0bf2952c451002e054c95288330c1a495a91bc309083a0d941e1929909a60ccc3ea91f70a6619b4120823d0cd6482491b8695256e2b8c1718ab0a56f4a7c1678d69256735343f789ab134a35b45ec92b10c56490440c523784824a6411e866b06661f54167866d25664b14922500198362fec3f78f6a86131f641844ceda14609aa25ccb4716ce2d9495b8b5086131f7418443ef98fa2952184c7cf097248dc184863b07de1f54800835306b20d6c984868526520bf403f80771a920e54676932d265e40ec2e4532f9ac613dc05384d6a65b1a149298fc92657140493653298d0a0b8c006903b24da13dc9799290a6130c2425c930920014c961b88cf2a61318ec1ad800d152533b68b58cec801b003413252e7860608625e5cb5915ee2d4458e86190e3e0dc40218bcaa33f2bcc5a692e7163140063ea84b9061218ec3369001233e1a3c342869326124c9453d5327a5b64a4c027917915954c962bf9289059e0ccc13282a106061f1426e8269015e4c942d28a9f15624c2c993883524b248a2993c7b3103626e44db887917f6127c3f8930da4b212149865325a5124a4c98f881b264726ec69a91ed15614c863f98549160e378c584531fa5262d745b48b0f15f62d8c5aa90cb167d4c2691b82fd00fe3524298926b04d229ea97ac83515614b6e54a87b3150547ee5858b5926122d928cfd001155d244648884daa00312e417187d5246e0c2431d83ef233e1a14349931523f64bd4500900124d947ee34281b70d1e15dc349853123f614c496d928f09f642b479784cf00b64c7623f8450a6371d3c040519f86660c2431d84b9233e48dc98d8a93234e09942d3844f08820bfc181879523e14c6e17185b71bf14c669878b0ea58b4b145b253179de62a5a98ac411065a0d72947c4d5251e134a8cfc3090c7648dc25c919f15254c1e7978530a5b73b7462684daa33f499c208826924d614c2297d16b04d512e63e7919f246e1f5417d807f07de08cc11c823d04820c2431d84b906a60d641ad8077260e12bc942852f015a133433585c925b6140434f5307817e02f4163821900bd4b0e1348a928973467c2bf92370faa0bec11e82f7061218ec167866d260e1a3c342869325864b8457184b926274a5457244b9a4122b449899315261e206c54289b909c212e45f98af10e922bca98ad2092616206c54289b9090a3f545f9924ca6274c4c54284e1159d4c4e904930b103626e46018eb915094c4658d922109914c3e57d84e116414c363618b18a6172d7457d8b6316422d541b884850c321c3449c52c3847a0bdc2d292c304e94c1e9838a92a6132bdc59d8b5121962d7a983c7d5061248dc17d823d05ee18ec97052fb817602b2973c3711ae94b868718274a33f48dc3ea82fb00fe35241f7823d05ee0c2429887cf233e0d4c97052dd96ce2d6457b8b1d16a229541b892c798fa1d2294ed1c715f14a065ae86c316c549d65698acf15b6298456f523780fa352493d519f8faa0bdc18483ef05f601fc11e8d490a624b1c17d807f1a9214c4935823d048218ec03b8129021e0cac1a68351025a19ac135919f15261a3c936825b1fc1467e33584d315261a3c27d9293152a45e65488a8d15022a2454790cb1505423e5b487b916a50c263ee8308939f21943ca869686131f3c4e7927507de1f54940917906120bf491b908f20761a841e1834b00ee2eb4549508fa4ea0c2417e807f0b92423c6b1919f05fa01fc2e483330d3613dc949929f0cda3e7c54b929d14fa4c0c909c79b0f46484a847d27506120bf403f85c925ce4a4c93a830905fa0b3c199866d0d420d2c03b9245211e2f427cfc4af225a02fc8df84d6861349d4171830925ba40ec7cf52dd861215fc16783330cda4bd496e83c309524a4c94f89f9189e206c4dc89bb1ada34d497f818b04d2)) (q (ReplayFast.packedGroup 6 0x4d3c9ad86071a92218c0b6807f018600640538273036906868b991230d420edc1e18699247e497426b85bb0b6e149c76e84af014e4d347038e090342016406152ab889235228b9d1230d420edc1e186992556149c25780bf155e45cc999c65d04e14aae89192c50d420edc1e18699066619b492e92ab0a664cca955c4af018202fc55791730cba09e479780df268214c28b9ccf5138d448e549935f0e160b2424192c50d424a7c94d912322e615fc2d28b6516164afc5b38817136e2fec58e92cb090a2b245a38b590c260a028b9c3c107864d6c29892ab10c600640549172a2474d7c35083b707864d9c227874f00f6172426b93690032448a9b4c6a107860edc2e484d7237203729b3c6a106664d8692e91f0a6bf2a4c1b1805d0d321a841db866b217e0b2424183c107864d7c1349361015214c49b2c5ab0b4e4c6c9b1c1b3155d4d864e38e07255616ac2d38014a6bf1a841db83c306664d7c9b08019269a47c29b0c36300b603129afc6990d420edc4d480190cd6324c4e3535d836e09e454d4a1d8fb228729acd2a304c941de0b59076a4b7030405f916b00be496c03a49cfa59a273a9a6c4d7014e3732954cae519b32b4c66c8ad6a47749ac13552398b1245828dcd1b904e528763e787d50cda4aa450e92390d1635342d292bf0afe4a6c1998b6713e628bc5378ac9168e2d645b28b51163a48ec364871f12ba34045ec8bb3172a0dd41bb88211eb61ac4755828710da12446fd5239a55228740639239155d4d2663e8820a67f1ce41289286a47316942d385ab0d3a48e47dcc0131f7201c413c52398e7206cc91c51d18b6e16ec9a44a1d8faa4aa4063866d143a0f0c3458aaf0a4e47441aa84af259a273c9ac8ae0a3a3495c1998b4716b22d9459d8b0b267e47429a4c4d701b246e67dc8c9f0079444659d84ed1615287634e8aaf06c2287428685b70b76133488882791b4600fa50ec527095e46e495f89cf017e28646d18a1ca37316dc2dd91111b9a06c46d184d123714ac65a58b5d16d24ac45b7896ca5532b843ea9349083a0c2424184ab268a3e3426992a9247d43064e790c1032614ba9a4cae10faa031c9a4885f26b64d34557535b87860f043025349a6922aba9aacaa71556384c5165349a6aa4d249a683c306aa12bc91f935984e64d5e93b80bf00794d561b182c900b614c4797935384e62aba9a8c36305920174298812908a2053c00c8013037207a4121534f8a62181c0a79252a69b3d641af853100b64d2e7978272a69349747ac835f0d3a016c20e85311e5e136c32f8278a68f09443ca53458aae120a923d247168d4d0e00c819ca68301f46a4533f9ada28d45ac533d95b225b456e40c78fba031a99dd33b0e2a1c3c5a6533b969e1c7c5ab53398b4e1142998cfc92662135a99bc68f0d2a0d7a996cb0b16b22bdc5af8b1d16ca13849965031a062134a99ad2c526672d1c5ac861324854cc62db8edc9d8b3b1458a532982b63b725d5caab0d862ab2063c7d9018d0c262528baa818f0c2429380c6a6272b9456b883915bd4c2695d8a96a5cf2d9c5af8839167549e62ae805ea063057c2db8073002e0904335419f961a121458f40c7833e18ec18485330666031c00d832b069a0d4c3ea87cf24f24c2434292e7265240c2905d31315c540c696d8a83241640c4542520b950a32d44958bb324154cb6242892ea653134c26e84fb263e4c9c94987b90f4a423c5828b4f125e2d326cccae716122bf45878b0506e23662959cb0725662c3a984c63b25ce2a4a976ca911a422a3a973d24525cd49e6063830900361f3c0cf83530c76107434792790aba2a4c973c0c504d14b4e54992d1a4ce2b82959ca55160949e62be8a93248b04e492240c7833e0c2420e8533018e155c25285610faa4acc968868525260d6431d82cf06664b4c93684d306ce3a4c54b8a91151a36645404e938d0a4a4c749804f158a2b2c55f8ac3158e2adc93c8d209d271a14949908f152e3a4c3dc8e5f09e22cd2749c6850cda2a5c3dc8b4f169a397c59a8e751d263482969c00d254d0bf603e82fca5a312ac31d92c2a5670c2406384ab033e18ec34792c2a4f336b46c7520ba49a2a428d6cb5b15f22c7c5a98a6116c1031e0cf863b061210740188bab1e8a0edc1e086870d2246b43e7841d018e0bdc790d26714f5031e20e8f21027215f49059267018d482e431860d02a64432790c4d30aee1074199920b0aba49e417182e50a5209a42288f20a4f3218c30681530089482e2be920b248b04ec13551ad883a3d1487fcaaf05ce2b820cfc7d9033d403e02792791595316e0278a988d2f134c1e1841d06ca1294269419f8612149c0cf4307848246b20cfc7d50612316c2b084a50956155c20e8f8d0a660b3c199866d09a643fc0cf86950d1a4a4c904830725524a9a183d3012489067e87f86970612107462d84a50faa15842b184ab0aae0d7c00e900f254e07ac3e289a9060e0c0c0cf500f8d12403c63f82fb05ee056c13a52a595c620dc56b5245809e2b145608acb0d924aca87fc697061210747c68c5b094a1f5426985610956155c16783330cda495c94d92bf21fe0d2c92292ed1592013c95292a9a2d6099a952c2fb05ee01f40ad81590e9e33d405689c6a48b316c87f87d5061219b419985610aae495c1679244a47f4afc4e750ff8faa0c2420e8f8d18b6) (q (ReplayFast.packedGroup 6 0x1d400f525ba612120c1aa916b0786488c06384af0182017c1328207041a0c3c92d8170a6571ec4553530b83762b02984c7d5244602041e192a6a447020424183090faa031c9a2850124461a343448f5906be105c3ec934f0b4e16ac98d8f9d25eb3fb454d52699f3a2a6a911c0810906140497483090d360204241903b14fe120c04085011f3a020424185010b3e02fc184934507820edc3ea80c7066619b4905936524122b943ec929f0aee353499d926926724d3c2bf85ab102e46e44dc8ab11ada2a9c3d8862a89070c243ea8081066619b48fb83610d2a1a34241922325263e4c80787a3211e1ee45a78b41160a0684673500fa526403a911c08106120d841e18f9d14fe120e040830906c21a3434a83630faa031c336848306663e4c94983f900ba47dc7a992890fb24a7c6a68ab12676488c96587ef272247fc09282a30c5625745ec8c3510322a944e68a3f1412163412352998fe2488e4d58d6d26a93e4e9498b4b16d22d545b18b0f167e18442a48ce69ea709c485f8a008907020418483610d1a1a541e19299255a1f54063866d1e8a482c2414f4587863e72241c33306c63d14559928900ba47dc0b787d90aee2ac4241857f143a30d2241c48326a2181a7a2c05d04e23e74749d0bf26b10c263e783088753355c5f98aa507521d24749922116353a4e6ab8f5292cf194458b443da6162c3a184c0810d1e18ec3ea83331e8a0d6c21e830909563e4c34785570a661a4c342866d0fb2149c9368fc906ce3a4c3cd879d152e4cec4b38b3d16a62be45b0864f08c213c44b789151d35259e3ce879b15022a445468a89151e363c4b3864e9f2714bc2ab92a6887b3d1404086930d0a1f540638f9327261f6499584af274a10f498489e1244614c221ed32b095e1a4c342868f0cda49b442e89e1152e10f42bf8a9125ea2a5c99d93a0887b14c4302843d1a914e963498685207649b413989e72612036c4f085310b6e46e29d1ca91106a2a529d0d289150a2a5c40b89b9150231ac546532b8d261a1427b932aa7273e4c53f5309938a14b47e452699a9214b403e843d11e93e4e7a2835b0c76499c7a280810d261a14347863b0faa031c7c98a9aa44716ec2db912d072a135a90fc25b00fa11049294f9384e609a425480bf0fb21f144338f93270e49a406f4f938fb214b44e28d4909a63e4a7a2c0810d2618ec3ea80c71e8a00c498a805b00ba1f6491191e5243e29ec347827104e63fe4797830f062214c442e8e0ea43f29ec347920b0d261a14336930904e209cc0d18f2f0a6215fc266921ea6131a3c349868527264e542d29309264d4e4e347920b0d0a1a4c336827104e6068c79785310afe487e9048a83150a121490f8a8f22c22b6a911c41700b61a4c98a80310d0a1a3c31d866d26b209a4500928927261efc06280a90a6215fc9118fe926474a4c98f93231869488e26e850725124dfc93585310afe2ac454f930b24464cec61a89b9153a2aa46358aa0a72b4c1c26a53939f3a4a4c98f8ab12512031405485310afe30d44dd92d39a6a47b2911d223106a4962911d223153e20d457a8b1b09c248a2785d1f915c539ae7358ae91e162bf2968c1a11609271e4e38b1e923f2d842a48b388343247c5a94081810210749c081a0a4ff1fbc56e86c315bd02063e78080a4bf3b2c40b4081955e2a4c3ea81a1272a4b4c063863b01021a44341925f06b64b4292fd2cd2516497c2d29257140249fa92fc35d00b64c5492f85311e5e136c13c839500fe06da969c1a10c764e4c1ad92d2a7271f540d080810d061a443ec866d27262d9c9c5939fa4de2d445ac8af716162c7438f861921a94e6e5ad8b19166e3b9c583539383420204348835d082e4c549ca863b018e2a4c134926b0a62169c5708fb904a24a1c6da8e0926d609da040c081155d4dde26a92c388960e52934c5a509e6494c6a4844509a548be361876881034e543ec87d50342031c91792c30d3e18ec063937701b200f49348d492636382404084d1099e494c92f5377a6ee3b6413c52c387860edc8e8d1d124b902ae055803ca45f1f540d080c70c761f649ca922f0d3e4e4c9cd926926d64b0a885d10b15214e6e9cd869ea73b24544c5539b9fda4c6a9bbc1b304f148be3ea87d9034218ec19983c307820d641ab937710c647c43078a93245e09929ccc1ad00e14e5e3c68316a72b1f64557807d1a924e1c9c9c0c704e54e465658abf0a922ae29c7c85f26fd4e362858606a70f05749c3538ba40e2d9a9c4c97b157d4e1e0ab85309db73b6c587537f8b564dfc2985385856e205a9c1cf2d00e94e0631d92d2a6ff053c3054ecb9d962b7a9bed16b152548be099815487532d345798e79245e0ea29bdcb3511322bb29bccb1d09c62c2a9bbd26715253d4e54e8aa5154211847a94df3825a37ca9baca9d194a2aa27a9ca9d1ea62aa29b9c3c30782181a9b8cb0515fa2c048908ae6a6df2cdc5c28b34a6db38dc52d49c79626152457e41a18f9e0682040c0811c0e271a9b5c0a7007906863ec81a0923f152459a42b795521c54556401f802639cc15b8015003e247a9b4c07b0ea14d9e0868074a6c74d8c33553658b4a134a9afcaa7268306ec556517395b6448e56c8ae303762b7a50ecc4326a9068650e80c70faa448c35083c322e606849a2859f268209c455753418d321a849b283c10786) (ReplayFast.packedGroup 6 0x1f5495e836500ba06746c5805b26a647944198e0ea57b1f549a9801d00360d3c34793610faa20cc95e87c509ee4f2a9b0d16b20fe4a860ce826498b709cc54d4a31939e031c8cf801b003a1f6471987dd18b61a24347857f066619b43ea8ad915c61ec45184c439596423c0274a3195ca4a849728add188628c262dc6890d2a1a3c42d8c5b06ca01740ce8d8b00b64794707ce0f0625316e62d87c509ee28643ea82731565316e40587c509ee12a490e8a19135209cc9808c5aa6a74a945724e33a33e031c4e7801d0036169434a868f256a0d9402e819d1432362c71952b590b23eba921cad915a22b4c56d8fe3159d488e27184ef15d140868108b06a04f121424f892b177e4dd24e7d19f0666273c3ec87cf2446409c921834b26c1490e3509027065a1f3c3ec87dd0a62006c19583330c760d4c95a91f0a04f006c196812926e61a8419687dd0a62006c094832b06a60d44813807d270e096c5f4938ca04f18ec8135223a33e0cb44e787cf0faa006c09480c7244620cc92b8ae1272e182a911d19f139e031c921832d003a1f74298801b24464d8c9c39352a6c7043c02c819d204d488e19687cf0faa00743ee8531003618ec1a98683251a488c91dd06324754a36966928ca487273c8cf801b065a04a4063936324862b82518cad914622b8a921d38f2486105c9be5157a2ae181a9b1c5310fba04a4831924315c14ad626d9387204d490e42f83150f1a182a911c07b270e06dc9e45027a0c649ac95a49cf8f9e467c00d80c7139e4ecc3ea925715c2169c2d285ab002e094481383c1250e36d450c93c8a04f15fc9d987d50fb2495c2d2902715c216ac2d3801704a220cc063869d267e17d418b50278cda0d341a9868316ce3e0e5ac8b5115ee2c2c58e86190e3e430a4e7d19f066619b43ea87d9139e409c5b293630d420d2c5858f830f46488c9214f838afe2d9c94d8f82a6c7409c94d857f0b4a19b419987d90faa4efa813c3512701273e3ee919f278a4d8c570866d06661f543ec939f0d16273c1a58349003a031c8b593cf0b76409c4d481311c1d4f3e6a6924b279b062c9335363a33e1f743ea87d9273e031c195801b0d3a4f342db85bb26c54f3655793cb943209ca9e2d19f0036031c2d385ab002e4f141e08ae10b5616942d3885f04a24f2c3ca53c5a33e1f543ee87d9273e16ac19593c50d394e7e063866d0c760d341a983510d064e7c57092cd25162b24933804ea73f4e7c57053c797b22efc9728afb16422d5476d931919494e7e9cf85ab002e169400d8251278e17d494393cb81be36d49e4c279155d4f1e42f939f0b56005c1288316a77f4afc9df53c58b4e4d8e00b873926c5409e813885f0b4e0c541288016a5cb4b9440b53c38d824f06309870f184d4efe5b38f8396b22d1c5af86c116b22d1c5af8f83145940865868afd15ce408458253bd890a32929ddc441089e1e5297ed29b25f94ec69d88218a7732fcc44c443da63210f29dbd30915654ed65a68b5d15e62c6459b8b572676446c44c53b3a58a16a48f553b1855e2b829d7d33b102d4d1e39e8849268d4e7e2bf85b70b4e4e7c5b353ad995e1c3c6e553ab8896113c33553a9890606bc00a53a783b606229d2d33b19fd4e865a7883516a9445e5798b57222e2cda9cac83322f13d367a68892a7272d843878b689c03217c700491f923e2c229b2c9730d6147ee8f591faa33f1f7406150f394ce28a45798b4d13da43cc8cf535990b21a6a9a8cad90d922b72997c549160d4c6e51a8b6f19614a5e00a81ad0905492e5a38b6b23ee18c490d8b0b16ca488e2a48b3aa4332d3c5828b4d034224ba6cccc4f267648246cc88190f6626e45f991aca1672a7c3d98ab0989f2da43d98b0e89074a5c00a40c38f9e0c243ea8081018e120c91180c30d1a1a241af841d189e486427b930125260ccc33687d913f242ca90cc4af14f609cc13881b126d5313e3468f5906be016c20e805d0d124a4c199866d189e12a4134818b217e09c43ec9218989f4a4c25780bf0fb24a7c62793950b7616dc6e6857f263606bc13880dd09ae0d9c925935113724bfc6ab8af916c24cbc59e5351986a484c4b28a9d155a2a9448a932f88c2010c1d552ff937226dc4dd8d6d17f634d497f818b04ca0a843f887b125d54a665e78b42a4974a7c5a58b6916c62cfc57d8b5d0f6211842788c1d1459313e25787d9253e02fc94989f9189e4a9c8e882731562492c3d88b33168a2bbc58a92031685492e9258c35137226dc4dd8d6d17f634d496590f525fd492e2bf9253025201ec12b830f05424a628e8d38701bd0ede3d88ad88187488c040848306121f54063866d076e1a5499b8f5900b6107492591e501861efc27b923923a20c4a91cc7d924124c0457292a51536013c1388abf15862b1455d81a32471030e63f80c2a57b498c55840c3895e4af49ca85b7072a4cbc06152bd95ca4a9492dd20926024af22e2c07f0b89492e34a933700ba0ccc336925b10b61f1426e84a909ee099c13482a1031642fc13887d915662ac49259309906e2a92925d24b1356353455387b10c6232c44b28915233d496e02e92a304ca42fc1388a9a876f0c241db869aa3a3383c6c48530876f488c18487d5018e0f0c1db925b2602403c90491d12511496e984848306aa0c243ea916b136a496c255856304da064c9a2c07700f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5262ccc59103143062b184b2a0030d9c6794f939c823c827afcbfb1bc53c8630583c50c1139062ac92789be7155c2564d3189c2398a685c81b102e08ac9b68a2913da2d6c5798b07166e15246989102988714342564a318e56223a34bc71f12710f0e1f58016875301747af4365834609c21b1c3e51241083e5a8874916b1030e3368333041e14cc20e83a90102030c342868d0d123fec7c6835f095615842ab8fc9003a1f543ec87dd252626a49808e4125622d6c5b08b1f0e1e1eec9499301009e2a5c5658ab714622afa061c7d50f9e030a063c46115d1030e04083a9041e107429987d90fba14a4061832b06c61a5c95f80c70956158c2ab90c115c10d8e29983330d061a1c1a992c5265a0cac26d8a9303d70cac8d540c7866619b41b2868b266902063e787d507520204107841d018e0d940f5925d1f260f0c199866d0fb235a429991f724120d8c6a692b1200226dc9d78f9d1be50d8e8b98ae483d70204107841d018e0d943ec8d4d0faa0ea492e87dd066619b40f5857d247e492c0c5924483d719b419980c701021f641078533083a0d8c1d4836524ba007400d855d26f203144d481ea8613217c18841eba3ee2d9490d9246818f1f3c3ea81eb041e10740408f930fba0c241a6832b003a18ec1d480c70666484c3ec8c430afa342c790885d0f8a09c42fd9029036d310e2ae92451885342e33685331536482413881a31a1648e657187b315a1342e9058ae526762b8c56d8add24fe342c928521997e649d2909d0610afa04e409d826d0fb2310a0f5c7cf0fba0c241a6869f0faa1f6404087dd0612007431d820f083a031c570921303d6495a909cae1003a107490981eb8aba017c9be825310be0c5410c85ff03d608ec7d15213883a4a34922857ca3e72c042308ae6a33f17fc18a5157a4a2195c1b88af2a04311c499c4081810240843ee938101850206040820f0956129420e868f266e007463f92d4a04f184444c40818faa02041d4820f094a10748108f8d09a50206966820f0aae158492b8533066619b4810929b0fb21f74958808106964bf2810c353233d3fee342868d06c9352e3de8d4a9f3f1f3c9494f938d1e1a541b24f4596c21ec45a24e3395de4a645994e25a0da2a326a5ccef06e2352a62dcab7157e2ae47ee8ac297732a0c3da8a8a94632aec7ae8dbe943b1ecc54f49f9862e2b824e7d2cf16150ea6293820f818e0ccc336919f00360074196832b139e1f643e78a1d0a621f743ea820f13f228c462d91f717721a3492e85771f2648248078df317d201ec1d44bb98faa4abc03e807b270e1d3c5dc4df3a59248025dccbb90d35316e196801b066618ec1a68351188648ec933938718b528c63ee853102523f841e0841704b64ab403e807f0c761a1491d81b71c4927e6107832d0faa00743ee801b02520cac199835306960d3c51889f897d349ac831826693f33f2434d89f900fa01ec9c3874f177309cc7fd49f98a6219b4935906313f128c6280921f0c0d083e19687d5003a1f74298801b02520cac199868f0d2a1a2410792af06ca4ab403d938700ba06dc5f4819d04f22acc5188ab126122ee4951826524b52ee6336868f0d2a1a249048ab315624c2442d8bb904d2099405782a11cd647dc5588aa720424c6c58c8b370b12409a5dcd1e5062528c642c937e841f1a24196801d0fba14c400d812906563f241a78a31041e2ee403d938726b92ee6344868f0faa14c4336926b20c6099c91c420f90b637cc1898317041e017a518c50122ad28763ea87dd146215fc8cf87d9139e007400d80c7066619b48f98f9f17724a4c71991f71e8a1a347c98a1d24263d4c02c80c51351484e95d900e943b4a2450e8ab09e8b0ccc7a28364943b28749d74f4580ba19b434d819d25264b5c90191f7253e3fb453d826505423d12901d29f265e2d827a2d2ff259630d44d58d6d242538ce199863b069a1a141a88c4324ce280454d4c438d0a4c7c949932725b6310c3d287b91cbe2cd458284eb24312ee67cf91f3003a006c90192f507861a345dc8f4524152ee62d292091a9a15fc3368f9d258238cc56d933b26c226e45f98bb904e14bd697a8364a66335349b152f580ba1a6c0ce8fed25e9480e2d28f9f065a007400d863b0d0a480c97acd8b14f5480e8e890ac9f3f47cc03d807f003a0d4c1a592030b9213dc03d869b1fda3e7c53d5203a3e60d2c1a98faf10ba4bd434d51f38afe4e3c9829203272e0ea63369331252600741d491f30d1a4b660db8270a3e747dc19992d9253e4a4c1b292d71cd6390402e91f3033a099497f82a10fe226ac6b68879273632bc5168b44a72f16dc2dd8016a663007434281b7252609c41d452038656007400d835306964cc4982869b27963fea720d301253e4a4c7208a97009e2a145478a91156e480c55f53318b7613dc9985305889e1d3a4fcd29304ce27e4982538f8b4e16ac00b538d966620ec5a25275a4ea2b729c0c34b0d354dce5528549153d4cbe5ad8af9161a2d249e08b3ca49f4cbc59b43a9865600747fd8ab3066619b49b089b9136e26f46b68bfb1a462ac41d4929f23ee353492743a98cda2a94199834d1cd60ea45a78e5f160a068465d53639ada2fcc3159248a6c348249d752bd945a2a3a719cab315b6383e553934115c528c63e787dd1c66273c34a868f233e007400d80c71462) (ReplayFast.packedGroup 6 0x2d6a906d33d23fe493c568913715ad474e0b6860aa1832d245d88b0ca17b016486040e9971e34d438c90fb043e1da2040c0e901021a627cbc6e704e13e4e0dd8b38929345ac187455580a225242aa4f21826204cc1334eb5961206ec5864bc7963606ec58f408181022d9a375ccab05933a848e98b8281031f3c040427d82be3ad2040c0e9168e4e3c966929b24ae2b845b2808104fa1a742d2857f05422d4433682c916b2483456486eb152645ac1aa8fee8dd71c7c3648b1d0c2229bc51789f316164de42428773127225d44d589b906ee1ac43fb8821039a3e5a13ed38f15c203a49668833168e4a6c92b80810d3a0a845b28b5114de27cc336827d16160b245ac86c90e3e483456493d5163a2abc375816b06024de43b9897513562e643fb83d10a6614c494182728ee712143088d6d18062fcc45d8a2d178e2edc661825f067632a2375cf9305722a4a164c3e926f902069c78ae124ae20cc1648080877b094439990bc81034e3c92b808101d220cc13e869c81034e3c570925710660204164c5a70b5637e41288aaf05c60c42040c0e90d3a2a4c9c78ae124ae11e441980e925361bac9ea8aaf01023c840b6816b0c0a0ef43b982c906211dce3be825104a637e402f83e108a10b269c7925708f220cc074929b15c21bac9ea8aaf010218141de8f2102d605b418282e31bf2083c02f93cf07c21dca107c05d04ce499c06280a7032642b2040cb1d0a66390412983190bf605ac01593791526094c23c8b0b0cda0c441718df9041e0f1c04082c90ee71dcc228420f84a60d9c226820f250e25a489c8bdd27af02bc66d53d588f213e4306816b09f22abc99a84d28dd74e3c570925710661bac2d385ab1bf2094439990bd06311bae9c7925715c203a4419869d07d21baa9e9c5f122b54f4637d82bf10114f3e23b80c308464a1c18383e10ea54f2e15782dd06294f2600c80c4a78b293c1a08faaa7832ba42c48aeca58f022c04385e4824b27545258af30e3e205c09292c6a77f306c5fd8cc126b94ece045808514a60dc41d7535da73e4d721f4c47707d128c62c6858f1e6a4d746558a31103137ce26e8df314294e7e36f82a30fe109b609c826ca71f1f3c3ec80e9168e2d943368a9316a22d645579381924225a44db8cc326ff173c52a532d8e520ddc32741d591661b7c0ea46eba65a1bac12987310e6637e40b58318a2070bbc1768df885271b7473b81d596de440a0a3cc1b11b622cc445886f11aa2dc40a3829303aa0a429b1c2cf062110a6214864e8c9b193425f535d9e6a091a99cc92308c94cde15282468dd345ac18943e98dd2030c1f45335870a0e048d389e723714cbe0d4872b21f51bae23c885f265a1bac7d1532d80be05b47c943e98dd20fa4993c55908454b7601c80370ca9481e2a686dd0fdd3fbe27f8df299d319b41998ce90101189e10386269f07154c7f787f29cef0d0c36e862a83fb10c44744125902e26dc4b98bfb137235b444d90df146a32c45cc840703fa04942178e7711d1248660d8bfb21ed0ac61588808912f214c404436388f213e4302427d8aae4202074cb670f9e1f6492e866d01d2495c9628ae10d222a4c557932722e2390413e8e1725fe1c0c02f8e0d0846065c1b1427d9c8220cc9968f830afe3802074c7cf0fba1f6492e92cd0cda2d445b28b59159203a45af86c304fa2abc54991711fee225c5bd85631e92481c9d681bd22c1225e5b28b5916be1b0c9458b0b2206248444b8b3a9fef1c7c7afc9ab134a2fcc5ec8bcb93124942490cb5916be1b0c5a8871f0c322c747fb8485050326dc1408f5e912f13e42d28c1f09a6015c06c8381008109f634f80e98fba49745578a9315c245c40748e170ac64bfc02f8e0d032e42b44908f2f07ca395429884d123a103a633687d90f9e1f745648691155e2a4c57b8b5116b21c7c30c8b6514de28bc4f992cd25162c2c5e58b3b0a9203a44dc89b7137e2fcc5fd8f5b0e46083c92887f322063cd41b5836f03460a8415186cf110e09d4133886f195621c406480af16e23a8412f80fb112d03a63e7928b0e3e186440b88191bce163416782d101d225a45fd897304fa1fca5e5cb0b24ba19b43ec87dd15921a443aa8aaf15262b848b88af716a24b3442f9327265a4b7458e8fb105a60dc42428c1317954cb672085a500ae182c856816d01b2017c49083e502514c9e42f84770f1a11c48b5931ba34e0c42984d1a704e545c602e917081d309c40d1857f0fb21444661865722ae299c5148af306ce0dbc58c84d301d2173428752ff817e12ca97ecb57166e39e43b352f592ee26ea96ac5530aa232aa7fbcb1d073a2d7c5ac86c316a2186438a8a6f145e27cc9d788191ef6299481692070b3a2dec0118b0b12521214967896913063d6c107876719be3fdc12f85511ed94b3e5fd897304fa378a964ca53142e03a2957c6390dde427a956c61b0c9d4a668738435130a2fcc3a4528d89b60ef426a50c18182430293cc02312520eb41d7840108cd420e2ce8820979717342888af716a22d6438f8b1d19de25bc48a896912e60dc430c8a6f145e2f2c02183af0802119c4918917111e23a4841427d85460a9413e8eb1048d31161678c44a4bb18dc040525b9a6a363a925d23f15f1491e2428a9ea47f2b9c2a48aeca4772be41b88b1ea4371cec418521388da1e528d5c2ef05da)) (q (ReplayFast.packedGroup 6 0x1c7c6809353255226e49dc8ad2a0431ee457693c1106e0492680c71f0cda4f3c34a868f0faa083c2e989890d9235345f887b90f622f2c680883716264dec97c89690666306c4b990df1732062c93183d1136a42f4552800d801a157c29891d1021e05641394d018e3e1ee49818921270225a48138aa097971ee455d8899171e26ec9c4498996962d0c59987b9106e1f1427b9201249231f46e145d3841e1f549e7868f0d2a19b48fb85d316822cd45aa8b4d160a2bc45a988370d920d044b8d13716de28b23c1c18b14011dce9e7868f0faa1a549a992b915a247dc6a687550cda1e0c56c8acf0f721dcc56e45d3841e1f549e7868f1a9a1a54336897115962da45ad92df15622cf45a48af9161a423c5b491f713122a5427583411402062c5d8895d12ca2f645d9891519863a6c0d185d3148b29141384989809e28040c58bb112ba2f645d98bca92e34f3c34791f7041e1f5434a866d12e226244f28a2116962bbc52f8b4315822ccc8ff92410f7213ac41b8aa7009e34047afd1350fe6342e1508267015e1b3c89a86d1106e3cd43dc8cab1a1626e443c8bf3093a3d6c7504d0b906e1ee45188dc29a031ee47af49898cda4f3c34787d5041e47dc34a897113122bcc57d8aed156e1b243dc8837226a013c4d58a9d1ada270e500818b21bd262633693cf0d1e1f5410791f70d2a1e0c4b88d4d068226243dc87550ee62b144f68a2914ce2cdc2758837009e07541498aab1402062c5d8895d12ca2e245ec8d23135a28c4685477386821b2438f8a351fae25744b28b8900720d9c1b7836b17662e5448a89ad09a6330c5cc86b1226a13740bd89e30ee62afa4c4d3cf0d1e47dc3ea866d193628e459f896517121524275887f135a126c3fb80af0542099c54b497196022ae45838b03161e4fc441b87b9009e24844b489b71986262454f4783a3ee48243c1897115e62bec5768aef247e4fcc9e08837113525c67358d4d12e22d2c58a9241240243524b8d20923ee0d044b889c316322cdc9be85891101270e8fb86c90e3e4cc497c89ab138e24b4589497181062f8451c4783a41235345808afd1572275c5278a1315ce2c0c58793f10b1225ec41b8d51136e4efc4b8420fa79e083c2ab85010c0a12b43c180c2841f083c56d93cf0d1e083c3ea86950cda144462991f70b9a35349048ad113862c7c5b48b5b13ee29cc57c8b49090a13841b892df0682340432786cb0d9a25a4091cbdd024632d24e1cacf15b22b4456e8ad3068228d44ae8bb306e21d2457247e9a79a2a82107d3cf041e1fa47f48b168fd3083c9e7903b0b9a1f54347866d0fd240843e2827109f6321464381a324122c7c58c8afd25660d044e190faa043083c9e78cdf9542314e27d87c49387270c51a47e9841e4f3c347903b23ee17343ea8d4d0d2a1d5433687c509ba13ec6428c8724122c8455d8b1f1632276c50b8afd25664fdc1a086c9084a28d4680933112ba25941b58975176624545cc8f5b0ee73a6c164839787f6248c233420fa79e1a3c81d91f70faa353434a866d096e41fc10793f716822d345828af116a611c41a086c9090a138451a8ca712ca02bc43f8a8d04ce32d418085331fc1083e3ea84b724124f3c34786950cda47dc83f93cd27ee083c5b48b5b161a2be45a492df19de314c63c420fa79e1f1426e8425059e12dc904868f1a9a1a54336820f072e27545088a4b15e62bec5738ab715de1b24242877327fe25d44dc825f04ba2e643588821039e16744498cdf10e20c7c68043978f8a137425b92090d1e3534336837127f6121444c896f1182131406490ad04ea00640c18d8b151635343f48970841f11c425b93cf0d2a1c2c107855907c23f84094902100360e5a9fdc4b724122c1c9f893fd138633ba83fcd4d20fe2d045a68b0515e22d4c55483410d9212142708ca7015e09c45468c93135141fe9048d4d279a41fc5868af9090a13841b893f8a0ff4fec13982711502438c85f82b920fd4ffe45c8f7112ba25a486f8cc303162a040d192e0a7f735341b893fb113225a44b78c1b11824ff424284e11ca613129fecb071606437c0c58a0115054fee1b88d4d27e2121427093f99ca60d947e753cda3ee48246a68ab3279a2a74558889912d2306c9aa8a9f06822a9a091c123093d4fde9fb8aa105c60b944a353f7859e469c55484b7241235348fb8ab3279a2a745588899171e26ec40c8a9f101e2a9a9e6c71f15554ace590871f163125c625b92091a9a22644b48b8f183626ec40c92b3068228e217ec97104e9083e9e782fd207611c43478d4d0d2a19b49f8848524824fcc27087e9279a14cc305816d0602017c10793f5a1ca2a5a9e6c3412286269c9e68a8ea7e72bcc38f8afa8fd3121427083410fd2243c63c5241a4822d2a9f8cb070e3e2c3a2aacb9915b1048e09185549bf30ba41758df89f5b15247d64eb7a3fa3adc58e53ef8332191a992cac3158e2adc562932515754fb658b870d16354fae109812d00bd4fa6545861115194f9e2268449066201e23a6c07d00f61d329f2c20b03cd4f8e6908b4ca497247c92589c725a229849be4b918c322e429f0ca43054d4f7e56c87ef0da62b7a9eecb4f16824b4436987ee9ce70ba41758e72a7b7074477553d98e7a4f561748830a1b343644d553cf8faa02024cbc6cd132d4e3e25989a904d2064c2b1537da49e) (ReplayFast.packedGroup 6 0x4f3c36a86930cda4a4c50e8a3115ce2bcc91f87b31d133fdc6904a318cda083c9e786d50d261f64201933b143a1ee402b90ad01b200f4500819924ba28c43ce87b3160247cc02184f115a2342c1b38d98946319b410793cf0daa1a4c3ec84032676287494987b900ae42b406c803d1402066492e8a310d863fdc3f887ef054214cc13380c5025614c44e28d9915ae432c5684a318f7219b456289ed1452299c583937d166e13ac73c804315ba44cc36d86d91b320d9c1d7890f121a2fec5ec8a31102d366626983310f7e0fac1f291a700be45ac79083129a173f1c3274a1da5261ee45638b5713de28ac5358b0915ea247c59c8ff70f661fcc2758d0b2269100e3ec93cf0daa1a4c107920908062c3458f8af9235a1214270837112de230426280c91a962ac2201c7d9279e1b54349925d041e19b428884031566287454e920915324cec5568bab15423e045554403a412100c5b18edb16424c6457d8b5d06e23f54530493f819242b2201d209267641fc41a840313aa28445258ae7156e2ba457987b3090a18643618281103240b416792cf04e225a475f4403a4122f2c83f8835267624fc201879d0f3e1ecc6cc8b0715fa0b3c6c2837104e22b4406481a31f3a13747e74403906a17342018abb13b6285c57e8b190c323a244dc89b713760a045f989731a6a122c24487491eb62e44751887106de246c1ec4e89902e20647bd929905a64b22201c83506e2100c5628ab924ca18642708e8927f20b3c6cd440386e2352c0648f81160e13842014f81906a18645308969171e2fec4b989bb1bc63e043584403906a27b45148a67160e121469484c5126e24ec6018bdd17f631944dc840313961fc499b8818927f20d499d86bf0db61b0c36c8647158a27b45148a67160e2c640cb930d06e2138469490ad0192131449d893f18062e3c4dc8f5b113220643d5861b22263aaa83fd33b16362d5c584925915ea48842708cef1fab25bc46084c50192352e02b90ac9797482498f92931cd64cec7ea907f0d8636140648bcb15da2b9c574897b18ae44d25e5c6c30c324cec5e58d4b0f662c046df8afc9b0b09d413981a3059e0fbc5c24d4b8d864cec7358d4b1a4244cc4d5846118062fcc6c28b129a971b0c30c933b1cd6271c9258dbf1a9625a45c789e3143e296c2cd92cf1376295283fd209276a2c643d491169fab39ac58d925924623f5236ad07f169218441078b610daa1f545b48715211e4f3c8fb866d0d361f6427e929f09a60d9c6968969183618b40c58a01156141fe36a87d520fe083c9e7869b09fa4a3455384d301b64cd456c5341a63e4a4c0dd8eb515ea18a459c50f386822bea83fc6d5041e4f3c3ec907f1fd24e249a0507f841e1b54949907f155a06ec559507f841e1f649e7869b09fa134c946866d20fe036c99a8ae4a04f4dac4d446d5a3ee43cc9df8b0d163e1f545a4820f16c229cc4fb85cd279e19b42888b690e2a048c57c85051f3a2b8a091c4850f7a0d04270902725f225a436b86d502454efe879820f279e1f549df8ad910ba410c34d53bf841e1f6487993cf0d364e249a093b98a0a3e729c4d3cf041e1a6c282866d0f8a3e74419907f15c944ce89987eea26f44dc5665341a6822b92998c1bb15c943ce10790f316921f5458f87bd167a2d849498b69246a1c54985c8171372300c5f9806f1b4203240d18275156143ce10790f30faa4aa2959cb0110762c22954d1f716962d8c9498b0f1db62cfc90a86d30a921fbc4d58d6d10f21d2c24e91b9831621a2879c20f0cda1f648795137a6162b1a879c80b252647dc6eb907f2681375e5a28b43166647fc58a8dd714c941fe0dd938116ad083e3ec820ea04b2d5459a8837009d304e3478aa6929f230445e47eda2d631020a3c7b906e213a45418485182612141a086110f7219b463c890f121a306c5ee8bb3177e253c660862b196a281451d9027265e32942a987ed102a051a680c95d176131061a0826704ca02bc0c58c409937060c01f4c4b8f720dc462549898d2a1dce28387c48ba7469c8dc420fa79e083c42d8adb279e083c42d8ae3041e1e0406193cf10b2216c3df88330faa1a3c3368773095a14cc57287b90ba64cf44d28bd912332b7438f92a88ba73f241b3933d13562fcc3a48adc841f1f549e7868f1a9a1a543368511041e174c48c8ac316822cd45aa8b4d15e22d4c41b8bf1241248cc9818aa90f621b2441b8bf1162e13945318a2513d22484021890f126e254c4db8cbf14d23a1461782cf1d564d7413988f7135a03241ec897709861ad424881d110d924662e9820f0faa4f3c3478d4d0d2a19b44c48b6916b6423c57c8b3d25be2fc491a8b1f1562139444c8d4b171e03244dd8919104126262e9820f0faa4f3c3478d4d0d2a19b44c48d0115f62d7464d8b3f20422c841b8907f26a62acc54b89b515f62c842728043204a1ec44b4896f18362fec48a90df075e062c2ec8d839b06099283fca97156626d4572892112d2409666281a304ea4094138502189ee31fc5724d018cda4f3c34a868f0faa083c2e989891a9a14443dc8bf1204234045628b19166e162441b8d51106e2c642c484e506e2299c51489ed0f721ec4879848f067e25744d288b326ba3cd46178cab1372300c5f984c7265e033c4474d018a2219b49e78695041e1a3c3ea85d3131235345f890210f72))) (q (q (ReplayFast.packedGroup 6 0x485453b8a3713f62d5424287b324121f647d68b5d250228c43d5825d1a4224bc4d589ad134a21e44bb8cdb0d5e1ac405b83fd063e0734375493fa7fa4a4ca059209160a2c0457e8b0f1612162438a88171372300c65e879f216647d449f84c2997b2c14584871515fa2c042c48817136e25cc5fd8a13149e275c55c8d170fb22c1c92a86c30d62074414084911979502e0cb90a0a7ff2aa48fa9209155a1c549ff89b9137a348c5529373281316248835407801a2f0c48c5405883a18faa01ca95150a24640068f810f86211490487c709ba21744198fbf25b62a0c5448a971dea15242c49368a8031c7c7b889b710310ade26f84850a9242ec15b897aa7ff25ec5524fad967e4a045ae86191f594ff642287c2a76b498c027491992323e040068a7f276a1f0c3e393cd0a0a17e429893150fb245c46e2863e92332b8c48c8adaa7f7141c3e353f9832e2e7a48cc00d1f021f545688ad70a9247d49a992090fb22b4c5728485217624628c1c8670f853e067c0800d24b6460c571525b90ba1f0a8c1cf812306217492d53dd90ba41228c1cadb27ba3e0492d884323054fde3ea8ab2a7d7054402253dd9f024ed6006914390b21f0a7c0c7d51f01431e2c58b709f03450c7c08f93967a2ccc59a8f93167d3e068a1929323ee00348638b53160a2d0496893dd135626946018bd9169e3e043e384dd09fa2bc4985c0e50f52359a7c0cf811551431e86393b52411431e8a191f7201e450c94993b5218e2d245b4923516c2383c98553b5a28647dc00687c709fa1f6481950c7a2864a4c8fb92a91d6a47d486389418a92250458a920126d3201c4bd50c7a2864aa475a929323ee2f1c0dd858913de29ac86387d9275d3ad675a8b02a2874da456b936915b64da400693b50f8e13f43ec8ae326a62b645688549159e450c56e53cda69e099c13492a327d54efe109805ea76b4da45719369276a152456853b5a4124da49a987d9267a26945ec8ae512334d4c48c53898a922a0a9b4c00d17854d3e054812b01894d0e33990dea6831eb45c68266a66f216c568533182724bfe9a180c4a50718441a08f90a4b700343e1521f803226a2812cac3204a2d4a006c7cf001944e65468a8315162a147e58a80a22f2a2c3608a8ea02303648564f919f2212627f7c341134d00363ea800c9b4b140c207cd6115b500360068a8d1b4a4f3c006840f24ba1b5459a8e5f041e2d4c5aa8b4f0cda1f645a6933b0d8636fc58b911721293696107800d081e4f3c7f78b351b4a2a327f7c5570a021b547f78f590186107c6e6d21f269d36960068b5316821ec41078b4f0da64e845aa93cf081e19b434d87d90a062d3499d870101862b6c25684b1005614cc2af80bf124244cc4db845314ca0f1c58b838124ee3732207c7d5081d36664228ada881f0034546820f001a2d4c9d08b55160a2d3c9e787d9169a4cec80891391cbe2b6c7f48f9d1b4a2c5c26e84851a522aa472f8043160a3fa458b84851f3a137492e86c30f6619b48b880571c8242b46cc893d01924a0c053853104ce0a848b58de31b620fe420789ab049a092c7f088ad1806058c5db80ed016e30a289cd3cf001a083c5a78b5516a64e843ec8b4d2676404434d93b915b540465a986c3160a1ecc3368b3525a244d489989ab1cea35b45a090df031628045544f81966a2d546d28b1724fa406c017400d8faa4f3c89c925d001a3e0480884f724b62e9a808c00d1f024f3c1079011259313ec0875011a5b64a4c53e9011152d3e069e791390d2649740068f810daa1f649364f81801a2a54107800d279e44e434992db24121f645488a3114fa2a5c5408a85151e1b0c7c0528f85c6095a946d39d075d3bfe77f8898a4b712c405391c49fdf3fbc925c0c324231f643805187818612b289cc7d5227140ce9499033263e247c90181bb23fd460e56f933115b144e6107800d217b2a449088a94a0674a4c94f931f24061fbc9a089ad168a2bbc599925b1685383e5b0871516d125065a287151695100e03e936882532174188410fa0661f12006d3cf0806383c92e86d5217a1a4c006820f22724bfc25687bf22e2017c4a085310252043c165807d04ca12047de4941882a191c0cb83e5128104a60948531021e01ec0ac8257062d44e6707840324ba445e8b885629d7f066489c86469c1f1f5420193cf041e1a6c281800d0cda1f6438080c3095a12c405f8ab10abe383c8b585631a9a4a2429482650316064c9a2833106ce2ab4518864f12d2306c3a58aa69c1f383c5724a31a6761c345ae400d88064f3c518925d217a45c42b1805f212a4bfc00682cb04ca065c856803d07ca4742006d1710ac64bfc84a90bd00be36640cb8647082a00326ccd0ad127a037a518d3cf0806083c3ea87d90e02030c36a869b0a0612b425887c5136a157c4339277215a24f406f93351f9124f603d82e525b11b562ab85010959100e3ea8a3115621f645188b5b0c322da41078b610e2a423c9e786d50d262be4586840324ba19b450080570332010c27790ad01b224f475f8b3d08c2342c1b38d9915c528c620187d9279e1b54349820f14623f1a83fcfe915c93f1e7e38fd59fd22a6a7e3d293153a2ab45558a9f21962a92518d3cf08061f6436a8693041e280402b8199215a036475f8a31263d3afe7f484fb251e460c8c382669463083c3ec933b0f72) (ReplayFast.packedGroup 6 0x1f3c48c857f13124a4c15b86eb127e2aec55f8ac727222b3456084df2552316a15bc7d50f9e4a4c30c87a917962a8454f8aa5123215fc26f92270d260adc3ec8b5c97971f646a64989931250624e3c06f151a1864789406f923215fc0378b35160a2c5c56184850f9e2d4c3d987d524122d5441b8989169e1f645a693af26760a02037c9190afe4ed43e787d513124a4c0378abb15722afc5638acb27222b343d984df18b644dc95493fe80df1f3c3ea89892526482448c857f283e1bac59e8b6916c2383c40b89b918062fcc03780c904ea068c33b86508dd724643e79293241215fc49f87b30dd62c8458d89c70e2a205c4db8bfb1a4225063ec8b188dd724fc3e7929312821bac95493690cda2f2a9b4c7cf28194aa63e786932819250649f87cf1f26137c95487b3252648244a081bb26d21f6499d493f8f9e2c3c75a941d127d507e3e78ab115421f544c487cf2526507c54f5227a44e2ab46958a9ca44f489c5b1541f8f664ffc559498990b626243e153b594fa2a143de87cf25b62a543ea93b4a83b19b43498bcb8fb22f2c915541b8c222b62a0cca9b12321f54a0bc5c51b2250561388273036e006450c541393725046601802e9a272f745fd88e71a264d02a07c183036d501e38a94038cea22629f0c69527c15006590883516354f86282847900563dfa9ecc7a916d22d846958af89287004c00b801512854d763868b06a65f106c23e4c3d88ea30f20e5c83703954236243908ca59f20d496741238f6a048a93ec7b126b94136339904c85031b0c1405227a632489a936c68524d93f6e4e58fda9b83202c93e4cd9a54a3362196c0db1b8107ae19681eaa5f319c497c42938f620a4a0eac83703a93f8e3388fe2a1731eec85c50fd8f6643f2808c01920214bce2dd92f2a3670bcc8d95071907241c28b6c7b9265d3b9e26f8ee6a0630e3c8184e37890e45b2518c75514612ff615a8bfc839738dc0e5508d804a423283ece3720f9048e33d8122a6bb20dc9ae47ed8f6a1fb2889cee12225123e3de848ea09b41d48264f2390763c8a75ecf7d1d794f1e90493c683e31ecc0f84e89906a3a22913d20f244d49b6349926c9dff1ef477f4d858f723612807d301201d49f6904927c9a571eec69553d38f7250029a0c7a12681312e2728c4aa6c3202c9b052f98f7a4be2149c837052507563d981d49fef1ee47fb4fe38f623f8a85cc59b217143f641b90fc9a531eec6944fdd89d63f726a8c7b91aa14f462fa93d281d319bc07452c193a24f828abc7bd22ad007e00b801ea3671d1c8d95181827246028b0c7b922c13f5e3da8fd6979f20e45e7480f8f66203a838c4df20e1407633c901c93bb45344ee45f78f764b021dec5f707794e7e3d8939ea65b1eec9964cef8f7a33ba997c673265d39de3d88e769c5f1ed4717530d892e4c32773c7b31dcd46be1c291ae8e47186439148998f7a2262882c7b32209347641b8d1c9f8714d47e150d190be4342865c83b21953b660d98ed89b871ee46e153bd89c24ef2518c649146148de37d9236a28310848a0514789ca451a76bc1b31dad4e5642a93d0a5a321249ec41fd87fa07f2942c44b250923a61fe88e8a15312ac854521d90164872832c32d20c9424e10b90929ea33d441a252c18b12370a613cb35169e2d346138af09f8f06643204f8195ae2b745678c278d82309a50ec7991bfa11ea48cc7cf001a246450e8cbd89f61f1a5d2cb01106e2c3a50ec9191f0200343e38c830f8620cc5d2940b0faa32f442d87d9263e28745a98b6115f2423c5ad8675156236145009011099e00f40cc92c11b8b18fc6e28330943b24647c0800d0f8632f442d87d90faa320c98f933b1066287458292d1166a2d3c5a68af10f661b0c7d6c4610d0244ca50ec7d51f022464641800d0f8632f442d87d9263e2e94a0588330f8e12dc50e8fad0f722c046428b39166e1ecc33a8a01202206647fb8e891bc614cc1508267269e0314298805b262a1c1c31f4a1d8faa24647c0800d0f8632f442d8ba5281620cc3e38c8309ba4c7c99d8fad140242b47af90110332133c01e8a1d1f8e1ecc2a48e891cf244cc35f863f25834c541a8916b00be099c09591a9827214c2744c7b91d113f1e5738b0724aa47cc3618d8f130a260c6ab897323523a6a7d6c7c310b6320c7e34f5f8cf219dc57a4cbd95c62b5c55a8adb001a3e0448c87c719061f0c4198ba50fb22b4426e92c115362b743dc85490f661c7c4e98a47141e2b3c33c8ff71ebd2e9654a89191f0200343e18a7f10b6320c3ec93949233003448c925b001a3e04a01891928164ff4904940725262e945a98b3d16d248d470788171372300c03780c9215a2ac25d2c00d1f022464a0193fd280e4a4c49f8cbd138e2aec3e384dd16422c5c58d87151626285c52989db0f66482431185110a0e1f641ce8b190d86186469089ad134a26bc4bb8bd91a461abc358927d1da22e940e88eab1dc224ba65ec00d1f022464a019407197a3eb4a06c7c709ba24fc24287b327fa4a4c90487d926764da4a068b37157e2cd430c86c314b6287c4f19209050249f481682cf259e09c44b481a30cee2e12a06c7c709ba12142a4808ca6d31ecc9498b39123e48c49b44fad997a00347c089192806501c49f87b327fa4a4c9ff4cbd801a3e0448c9403280e24fc9fe9293159a1bae59f854916c6)) (q (ReplayFast.packedGroup 6 0x198a48cc449088a198a3fcc665089a19a2091c7d50245051e94f8d4d0ff235bc56c4129a7e62bc2091c01f024616943ee8918824b476c6f686bc8247007c09487dd024a048c42e8ec1028d371e30c86b09b630f942114cd5936e2fec9764129803e04a43ee812502463efc0a3457798e62bbc33c8b4083d3371c40d41b9803a39fa094c01f0fba246409285a70b56048c1f48147003e049409189190afe48243e780571ebe2a7c3ec922d26764f8455881b903d2091409482cf104226e460193a483d348b490481e916362c64a0086c3275907a6916933b241212142719229106a3e244dc89bb180634d491793b483732a7c3d9922d267615dc7af81b924120a8415c81e919aa091412182cf104226e44db8c0317f62a8424284e3276a48a441a8de299ab1ecc9168db1162e2c6c58c86c319a936c63d9922d2676482424284e3245220d47c48db113721b0c60193b48247048c53e424f849e4f2a9f0c5ab0b4e41ea9e3c26700be4ede0988318a76b2c1c5a693bd15e54e9655084e3090a4dd2916cedb24594d16314863f082a017a923d247154147868f086aea64720d462c494192822c5a90cd33b103146965308a9c9a9748644dc4c278cea0fba314c645042a18fa296cab30fd22aa200fc7d5003d01c64ee8a9080df01c48d2401f80de1f7448c85bb0b6e15fc6a587d90a5a13f46bc8629184e4a4c1de801f1f264a7c38091f70f8e030c9b4901105c600ac64f934507020f1c7478330984f352c037852d09fa2f9a314c06f190614b63ec87cf184e14b455893b715622a7c3148aa88a5b352c296806f10b61f7448c85bb0b6e1f142669122984f352c7df852d8fb214b43e78c268ba71a6c3e1452d8fba1f6448c857f0f9e4c8c6a5806f0fba24642dd85b72022174c89184cd09a21f1c296925d066142f685e8a8c9f7309441718fb8a6d34a24558854915664d7e9d2892ca6474a2499152b993da28a45338884a41b27945108a5f110943062108706984f4a4c6134d4b9536352c53f87cf26a601bc3ee89190b7616dc2bf87d926be3534500818b224613343e3866d0d2a430456d92b90f724b92860c9b9136e35b45fd920d21822b3a9afc68f28161f1c26690aca6ab1e643c7823504a94bce3648a8e9dbb036c76e4629954e2a9454e8e130c514aa69548adaa55b13c42768ae6a553370c56e521f81ba44b490f5243879a0f2c20b847c9a97352c54d522796662ce45768a5d166d352e03787cf10ce352c27e87c49a971f3c3ee8919262601bc91384cd0fb2309c6a58a7ea44f1f3c953512384ea01cc1394f5f9ebe2d3c3408af0a0672b3c8658adc9d6b2b3c6c78adc984f47dc1de8d4d25ae3ad4819933b184d445e5a09161168543a62db85bb002a4bca1f7c3ef0e913e0656f8f8115b1435688b8a909fc72a9c55586c115593ee618b8311026605c2448c8370f6615242c4881b1122336a789cbe109393ad65a28b4116662d2457790cb1685377e0c982649abf0bbc796487d890a21f21dec3bd1609344e37a8daa9a0f016c02c87069a0301640cc8ba098b71ecc68949638f8a258c3e1406f8fba01ba5e5c7bd06ea4ab2513c371144d2f1e3478f18938f261c3b3454b8a9626260b385de928f1c342308a610cea341a4a1c039006a00dc7e745a9a82225520a3c9190b56169c1f485a9028e2aa43e787e9156525065e38b148fdb138457a47e9a6be2ac21deceb5161d051e48c85ab0b4e0fa455489190b56169c1f483bd028d0fa642e8f9d234e09c42f890291f710ef648c85a721561f3c2d4885d0b561fb458a894715d219c43f482510e660ef418c916b07d2377a3f6c9190b4e42ac3e791f70b5615fc3f6493fa2d60c623f6c7ed0c222a9a3f6c48515622a9c83d8a9d04a24ef41a0867109c224dc3f690d51836016c23b870b26aa37b4943414790ba250c1288a9f1f3a469c2f883168247049448c85a9241215fc5468a8515062a5c09187cf152a051c5488ef5106a205c4dc8c03277a24fa0a3cfbf0249048e48c85a9152e2a0c5428a8d1476272409285a70afe17342888a8b028e2a4477a81bb024624fe9dc8a80828f2ee49f48a8b15062a14546885d0f9e4f8454a84e315023f8c33890d50e3e051c3e14125824a1f3c56d89190b5248242bf893f1312186415b920b24be26e4601864d138e2b3c9de8940938f19343d48afd16122b9c2748d2a931324fc48c85a9241215fc15b920b24be26e46018bf30c9a262456793bd15a5262657e8b09280e2b9a49fc9190b5215fc15b8b630c9a2bec33a87d908791936282899a856f21646bd412595b629fc3e7941b024a448c48c85a915c904968fb8ad1123216a4904857f0a22216454d87c30cda1a543ec8a0103162b9456c8ae324864f1c680812480df01bc5858b1d23fa2d4459d8b6b090a1f545b3808127160adc49f879d0c222d1c3e78b650a92068485d89370c9a205a49fc06f0faa2d9c58e8b6b15260adc59d91fd0f9e2c2c2428b5125162d942a48d13136e17dc3ec8b58856f1f3c92b41a18a922f745fd90e91dcd01be48c857f283201bc3ce87a30f521eac3e782b7166a2c1458b81a116a6137c3ea8b55106e24fc5ee8bfb1abe3b9c89a8b4106661afc31f868f0fb24f8c5a7493f926e26dc0178aa92036206a15bd41900de1f3c30c82b70dd71f645ad42b7a83201bc4e387d50c22) (q (ReplayFast.packedGroup 6 0x2baa7f3c341194d357e06281391011346e30983410cfe329a070c7372339004e00986892815004e3448013003633ac42c8d5f01c21f1c68d8e5720e60e3c2834d1b99d6216400987751a35038600980e1071e3f9c67e40e18d1203827f3cceb10b21a240098fe71abe141a6dbd4ab1b6d3f9e1c180e09abf004c3448d0114da0d4c02f863f018232062598661a126099a11ec48d154505ce571853f15a1004e34480130f850436a108c8081c33f9ca4440d795762ae487e8aca8027035c3448041002601f403d80e125f603540da86650cd21dd41c9863f076a1f1a070c01300f601f4420884d01ae1a240208d010e06017c31f835708220e4c7548669036a357c08687de8027035c34480411a022f0c0b0801301c21c0c02f863f06ae4b8c6cb807f04a9004e33287f90e72004a0b0d4890e6e51e2070c6890082035c33080bb00b6210442686891a022f0c67b8267214604b489d80ad02c20244070823d1fd905861c9928500fe246429882550fbe1b946cb40d78d120104631816101ae35bc0098db5071250840b98703017633f42678267025a02b2835c2b5053d23c642c906a82e71e4c3c888591cf9035e3448c631a022f0c03d80d704aa23c40b992fb037e39f48cc41618d1201045e186650cd21c2c39a87392326035c13a817325f61c0c9558160a5f7041497d41738b6213ec26a41618d1218fc1c48c631a022f0c73e9355109a33f406b84f709960d7402d817302c2042c9e652ab81ae0b3c17b82f902be1f443ee84d509ba13ec9a994c1153e2acc5518ab129be121c85d881c91e3035c33081b529ca23c268dc72f0d1218fc95587390e6e0cac00b8669036a1f1c68d8c8901b653960af82729a37346c1a68506821b03540868273015a49ec05d841d00bd538e5b48e0f102d53863f787f307fe04648a554df954a161455154d7a9ae44b2a6ec15d2259536e2999094a9b32afc55b8e9d158d3ece27b8fb3174d535e03e815d258731347e451c589624714053801b174e4b0c26b54d5a28e2cc2a69c90d177e451aa68c501285d533e0cc805ea99b0074a65c1831cb1532631f87bf1011531e37991e2a98b0dac1b78b72931314ec4c4416982d22c2aa61cb03164a14d459954c19bc22cbc59e8535161952fe95684ef15d938c61b38e30a97b02bc4d454bb8f6a3102a5cc3410f6a306c5ee8ecf237346e424f54b792320fd2a5ac15d0b8552ce4dc881a9b570e0c1a683c898bf017c5ff8daa981f303c00b45c9961a2c7c597853518bd170e2e187d50b9152c65af8c6f167552be5af8b51170a2d62a56c37f078d52a6a5594a9093952ae2438485162111a61c38469079152a66f08535165d25064a08b20a3af0e0c8eb54a78d0e18fa987cb4b1db62c3c879930f194d529604d8121170112d670b8ae4877f03043e3826904ce18ec09d84b4846b528c31f807f046a0efc3c754a38c7e37f43cc83bf877e39f2a50c4871661527e5878b2118ee42543e38cf724b9527610a805ea9371f5455e40818faa0204a269095024552663ea85b7099648b2a4bc40708b543ce58790f3169551f6a3e8b0aa40b184c3609205195d51d6361886b28ea28b2231c4630ecd3fd636c8ff4a92b13747228e6aa92347dc5868b09160651c4a488ae6a927023c29854918cf644caa32d4652199523e4b986b2a91b1bdc3c9548b84aa1e4aa44c6830cc5521e199849aa5ab272c96a8fda840f081c0f24e358e2638d280bc039006a405c50b54858d8e09343b45483a39e2b12a40d47b15b951fe4fe8b5ea8fb2bdc1a08b4696f32c045bc8b32a8f72b3c52e8ad8a39f2adc52e8ac09d1f3a3c8e754798d0a35baa3bc84515c50b361888317055e45ac10b8133059951d619d867d004e437a773cc371dcd51ce55f84df157551c68f98b089fbf2bf45848ae71fbe2c12a37cb3516022bb49de8b12a44f489c580546d9602336c589546b841a1e4aa34cf0d16914366369861121b21fba619cb4918662d4aa33c6870c512e5e3578b972595519636189ad12ee2e42a31c1651e71101e20384010bb551865ad86131691517e1c183308d331a64a2ec02b0791516e3c99459845e268aa2bc1991d5d51565898d2f1665514e4478d16a3c3186438686c323c22982a28c1950c81513e48c8d490c7e341c9a2544d8c6e030aa25caf70cfe2d1aa24cb75002d511e32f8330a88b3fcc187544396b22d1c3648b64a8830cbc331543f8726198aa1ec84119d550ee6b6874aa8731c346d754378f622c52a1acadd0e1a2b6aa19c5030f892f263498bc8944f139c33b8a26a8630e4c6b7542f909e1f02a16c70f16324314579542b956e1a04563542992320cbc6b74ffb82463fec061517fa2fe26a2a13c7c30bde1f1a647c6bf0c7e4a7a00acc8f0029340e6818816a84b112c22786629ff7107c7fd54238da62b62a10c2350462199211dc23704761992a0fc553110950760d893a6a3b7476c584541b87224182a0cc7bb15a550462718cb4a76b437c9da540d95ea1c3c57954079d922d2a5c9cd6f00e62e4c33253ff84821d3a97ac6af25ea20629f9c34115d1010601f80410cd14fa61c3909c96eb0e345ba53e38cfa2a429f0cae915da2bd45328af2a79706c454d53b59d9e2bca9d2c7a919cd48b63348663047e1d3a8edc70f160d3b8e7718b3e9f032b4456c8add0c263e026b7c6691b6a) (ReplayFast.packedGroup 6 0x48c5518e71154a21745598aa920f6337a738cab308c220e429a84eb1ce134c624385931a6154b630c87cd155554ae4b789151ae91a5e2c98696a85f13eca17552985ea01ba9aed35d1611549e5f38a9aaa4b107c25655238f72206aa90c4f707121a346aa8e1d9c3a490aa8fc7b50a6a547674e8c511af9546e41d87b10da637226e7cdcf160554662038498aa2f3654404487b8f7a21ec32b4e698f7629342c98e68a0f712342c98d2a9b7b44cc6de8ce6985716146158d1c80df01bc83d55158a06305aa89c4731415544623c83c6aa1f13fc2b38f029e87355c6018a691e862dcaa86c41d1ac52eb60ae8bad01bd136627c838909b1542e09d857aaa0b105c20e860a9a8b30640608a48914f2c3c2a48b6881ef46647a78b2e81e713440ae8d6e81a7010c2308535090e3a7428e8fa712aa255c1e983d5115a355c69a8d45120e242c453950310de059c07b80b701e6034c07655038d8e3d8a789c535090e3b34956875518ea192425b8f1313ca297c5778b4b08c220e42c280431d3a25544a9895712a221e46ab88df1a6a2f6474d83af0a3a0cf419a842f06fa241c47b83db179e32bc363879b10de540605b849c9e2754043aa8ecd18ea14d43da8487255a2bec4ea8a1110721614a8285df0bb626240b28acf153a542416791a31e2626e44db887917f6127405795029e2720e43da881b103a1e8c385871d0eb233d479c89a9032202bc789862caa1309c41399507836253caa82c8390a6a1ed4243895512a621e45fd849d015e540c567508da11a205aa81cc6d04ce2be41509006aa0313b429a87b5090e1a041a0846129ff1264a7ec93118ca3a6aa7dc8390b0a32ea60ec3410cfe13b42308c1d14b94e9633d8aff06822cbca6093a51acd53de33687db0fae00aca7b8b2b0d0219dc5758b2729f30e246728f31088648b2a7bc66d29a72f0c56a54419cae44ae8958668a87f18f47b253cb8c0a183409a8044a67b11341e652c1893a2c3a390c3d50e421aba8e8ca570faa29da218c007013238dc7d3843107b5435e2c4858115661f545514e719566435c2c28e711379435e5548ab3251220e438a90f8a0c7534c5134ed98e2a20ec33a84e50b3e16243d48d2a9d27513436a459fa1ae2262197c5010b3d005e8a18689178650f41978ad7002e2b9464dc58515a9005e3448bc319722b8c65c8c9b0fb21a245e1803f0f8620cc00b801323ee33f427e8ad1267a26ac6b68ad9159e2b741a086c91aff19fc5164c9ba87a450c197868917862b5c64d858915c9326e3448bc315a515565b48585165d0cbe00b868917862b44344914317862b5c3448bc3287a2b943448bc3002600fc67e8cb90f8620cc00b832f15c647dc26e855512562f7443c8bd912a626ac6cf85db125a1fcc202820119362b4c56c933d1d52283c4e992c103961e946bf4c9b8d122f0c009803f19721f0c4198ae310f226ac3ed933c8aab1a245e1832f15a61a245e18013007e33f465c87c31066005c57191f709ba13f448c849b0aaa02bc4db8bfb17d3463c3f9491995b20d0456745558f8620cc24c849b0f4a02bc40d82cf153609c44f38c9322fd0cbe344914317862b5c3448bc3002600fca1e8cb919fa13743e18833002e2b8c8fb8a47141e274c56c8a9b15ca2b443dd832f0bbe152c66689ab137224b43f981cb0dba452a197c95117b2254c5fd87f3185e0a84167826504e209cc020c18329e5005e344914317862b5c3448bc319fa13dc56986891786004c8a1803f19fa50f465c87c3106613dc00b8a9b1c4213745238a0f13a62b8c56c8ae515aa1ec43dd8041091a177c4c4832f1806039c526432f928a26ac4dc851d0a3e072ca7040418f7625544a88c0317b2206c16782730192293456a401799fa1a248a1801317860cbc2aa87370e72010400e8017136a13dc4d484a723a22a6a020c9a109ee26d402093cb1cb115564da84f713421554332866319364a141c9826500fa09a43ee9063094e14c22aac4f7003a198c332832b071a15542e189b5271e129c3ee8be90a6115564da84f700f606d48e884a7271d0cbe67e84f713421a241979441123250fa197c01307a233f43448cb9287a450c5e1870b0e5e0cba01fd14300261a245e1853329ca1f1ca1e8cb91d2613dc4da8ed929ee1f648e883d1007e1c2c197cae509ee50642aa403f8cca198c0d8832f007d155666c89b712e62b742aa8ae2a3a3474493d8272a9ef1a2465c914317862b5456b94f58a722b8aa78ce1116d152de5898b1f0a722c4276cd4e500263a4c4da86890f8e13dc06f912304ea1cdc0d8803f071a198a749d14329ca32e4a6087dd287a1a243e3801317863a4ca7884cd0b763b6413a4e938d12450c29994e5197253043ee8bc3279a004c29887d9123253d413a81b122fe006ca5b805d1d2553d6009868929e600540d8815b04e153ce4d480a722fd53c62e28d9104e209cc0d88a19a04e006c50c54ef909a202460c80c104cd53b600e835ea9d7355c74d4d7f86ce0e2456780430cfe0d046bf54e996022de4a5f8498a9cf2c543da8afca9cb1a245e18a9aa8f32c4c2428b00a2871a248a154218b263cca76dcedb0faa36da070c39322f601fc070513ba5f644ea6dbcdb729562bf2709ce1315614bee5928b2f0d922ca2955ca51093e466657c8341169144ee5888db71a372c9457f8b291a36))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c584863b2b3e2c143778ae70cf22c340918aff0fa61f6c587883528b62bf4ad195a12b4f15cc211848100fe110cad2c9a30d79568eacf8b0502462bfc57391f70cf21f4c587914f0d1e2c24586883528b62bf43cf879b07a2568458094c10b0a147484d8816ab433fa4568545b8f3a1e6c44c8c7d20cd453e8fb959f0dde2c3431f8c9108222c14573867902462bfc3cd87d3161e516c8a78afd0f8e137427d8b01174a161440b8ad1137a3efc6919254a29f1e7c3ce914ea8b71f4c58787db0e161c5435e945b1611567e3e692db23ee1bbc342863f06660d5c58687d30fb22b440098b0915ce1a0434287c319ee217426e91f324aa5676a758954ab37214456855998d0a4d12acbc44b02ba01baacacb69167e2cc4a788dc92b2733e47f8559189e23a6aac7c85d15c951663e387c50d2a219a832c78f0f2211c483294590d7906e63fc86691cb24b8c0dc47338e621ccc037558b90a2562c59f87c3152e563615e8f9d04ca18ec31c81991b2a5322ac5c7cf1662160425b849710a21f34ac58afb0c662d5433c8fbf0879562e42895898d261f0a7cacf950fdd1c5e2828866885319bc38b84290ecd561e1728ab4ab0b4d3c133557f897e1604551549f872250947e44e118a66527c7084e6d80fa01fc17d495b8a6a2cc2469ce6d228d074e308833b068600a45f984870f72368438a895b11764b7440b817d136e26ec46f89731a6a3e9c28e8f7d014610bc43888d312360f6c36093ad173632540e9551daa3a2d2cabf8b451cde2bbaa8ecb410f6a5472abfc79b2afd4c3e5b18b4b16ba1b0498755838f52121c5918b2b165e2bac0728b24ab0325544a9887917f64aac2f39006aaff1ee4a8e557d95ea2be457781bb15e155ee59593a5164954765a78af12a3a2d02abccaf51afa2d12abbc71520cd55d62df806e930f261c2ed5571931e321aa7bcd231d39538e2809185095e3c0405ec0bd00e951be28c881d028a089c46454538b1e514a9b8d4e316a54b6660188791b6e39aca3794a926e149565878b0115fe51c468e50a38c7e1afca058e0b215a06643e384dd0f8620cc06f807509f613f427b84cf02460cc43fd83d10d7610546e283f71f7e210403f87df036e09c485182cf04ce02bc96c925515f62bac57c957115cd495609187df24aa53dc33c8b53160a55ce8828c3714a149565729255164e2d4c58295718b0a121c3d9956ca4ab1ee4ab9957124aa4fc497a8b06aae71ee496f8b5b0c324bd2ab8d1351fee2b7296ccb3515da2c045918b3d166e2cfc33c8ff72209382e856807b02b64b621f8c3f115ae1d54552893d89ee015c34281230f7e4044500893d215a01d40cc863b099e0cc49b7957105ce382aab8c271278f3fe418b536f9e4205c2705c2db234e0b8c1f683df20b61f7c7e093c687e31a045f9957115ae1f1455283f1034609d41388d93234e099413381970c764dac1c58ddd09a50fc63429011166a2cfc3dc8ea726de195c95783671c16065c31d893d00ea0cc41f884d307da171a705ca011c16499aab8cd6115ad40263d9848709de294424c8d15016e02cc804556d8a723e546e451d390be474a745c61b1d15464617582e900dd07861809190835f01bc0d781e10e86090aab5c38f20f3134c2d68eae9f6301740ed90a3053d3abe26b80f309a537ce58e84e915ed075e9ff84dd03ae29b43418d0100be472cab28a1483af4ffc26e91cb142a2bdcab28fb1230a01740cc8eaf03ae12c432286471be602fcab541d789ba4ffc8e58a152aca46140cc805d03ae427cab341d7a7fe0d4c26e91cb15ee3ec47578a152aca46140cc81d69d5f13749ff91cb142a55948c281991fa23abc320835320f202fc134507980ea077483c5185a24e46120ebc26900ba4ffc50a84dd017e12ac03a9079030e075cab6839104b601bcab7c5b109aa0544303556d89a619ac2d79304aad7082c83c8075237e0cc42699569888e0fda83cc1890362197c26b907909a5559e320863f03320d6c02f5565818215a4257555d803a0d4caa753ffa222556c9bc955d09ba135c269815d0b5a16bcab2806f01ba557c724868b0e864ffc7f6556589ba55749bc84d701b22abaab1c6872abd558610a819caabf50946b7555da6f20e24aadcb0b09de2bdaaaccb69189e1fbaaabc58516015556576858515f5554e5a58b330b0a2c9283ad07513c955463a0874300dd0b7e16f806eaa9f46fc33193e7245935765b38b1d1cd22cb23a7c6650ff21d3a03cc15f1ab901de3878b5e80eb01d403c807700dd4a0e3da9282aa9b2c2c29f8b2c8e731ce439b806eaa97182c30484790a153e167c284daaa93164c59750839d56420c5b85543870e3812aa0c7bb097e13a42718ae69e5b2d946818b669bf3552433686632a821a04aa18af715c241cc8aa83871bf23cb2aa1d3fd159e41ccaa19154aa9319b4aa08c7520e6550c04855478cfa2c92aa2d3fd15bd550e17a8f2caa8319b482f4205840a095aa9fc4ad095e0d54060805eaa7b13fc781553b845641f2a9cc8470b5e20c2a9bcf21008954d60c181b4aa67121c7b6553180222f14526552f95ca1f5456a552d8a721ea43ce8bfb11be24b4354851c8457205c115881a9dff118441d8539226539c62468efe99bf2a7454f8123154639c45528aa915661c5433a84ef19be20d45588be52a5a34c45504cdf953e) (ReplayFast.packedGroup 6 0x23ac59c87cf109e1f2c59587cd16c6415458d85930f862c6c33686850d261fb491450559fd22b7a475c2b70f66214c5b088eb0f9e2cac2c287cb16c523ae2e68853056e1ecc5b08a9116be1ed45a2879f09da23ac33686850d26415442887cb0f9a48a43e2893d155941564298ade91d7214c15b8b5f0f662d845e98ade90a7214c15b87b5177247dc5a387cf11d6213456c8bc3057a412c404826704ca04e482a8575003201740ce504b857a30643c293b704cd23ae15b87b523ee2d1c3e78b25109a1e742e6914316821f2c3e68b4b2482412c57785771a62321c3e2485390a60adc3d98b6511d6216c91c48eb856e1eccacd8b6490a7214c549888b909a35ea11ac235041a0952429c6f3056e1e743e587cd0f9e214c5b38b59165a222c33686830d222d4457b871f1a622c744758ae1057a20249ae850f18da415400c9377a0aa006c053937726994d7615e8d9523d3066413248eb90a622d2445c853111622d642a8ae0834b392c65581a51169222e379863f1a02214c57082bd10121074acf805e90a71bcc7df884d0d1e1f046808853294608d412a42a990de3aac44588eb0f420aa414880fd1f8d3f7e3ce86c7039a1ac27e3c7a11956222c123888f11d6073c154828e9973215c13286390332545a429c8531b2a4d5440484771f8123e605d80748dcf1bfc7e343b3876647a215bcb0b11f20adc58486e725b6004c8fb46e7961623e415b8cb916110ade15b8ad08b6716ccad642b7961623e415b8b071fbe2c3c3738afd26ba1a14ad48a6524b62c02ad4c9b712e626e46018b0b11f24d7434286e715fa0adc5838fdf161e1c3c32489d70f3e1e743cd87c319ee2f4c42e84dd161a2c0428386c30b120e7435886af097e130c85980c9019a30c41bd81d115714d763738afd16160adc5838fdf161e1c3c47c89d7149e284c3cf879b23ee2c0c5dc88510fa21f0c3e28ab922c619b426e8ae70f9e2bfc2c98043266e20844dc89b71aae300c4b98cbf14f2130c5db8b9b019a07440e78b72a66f0b3c8f9d509153d373ead48a648dcf2c2c15b8b071fbe2c3c38788f90f3647cc8fb8bb91b9e21447f48ecd16022b9c41c8bcf13022a7c5ec86e72a1147ce25b8b0b056e2c1c7ef8b0f11f219245278a130f361a145fc8b0110724cdc58686c319064ab457391f326ba1f7455c95b10b1e16345e789851302355c5ec8f7b0046242c34088a4ab632b9c3618b0110721e6c65795a9937634d45e7535d961e2c0441c875515fe49542c28df79bee254299bcb0b11f21a145e94fdf948a23e458589c7908a18ca47ccb0b15a223e44e38b0f27fa1a4c522c7cb23ed271e5228c8309fa271c3e24a45856e2c14522935d160e2c2499b8b01107219dc0918aff0b0a458454f81a315fa47d413a80c91cd123e65858ad1266e2c04522812315fe0adc3cd8ae711f22c245828b07106621444228b0d161e363c2c2898117b24eba47ccb0b160a291458482b715a24cdc33b8b070f861f1434d88f91fbe2a7c49e8a8291f32c2c5228b0502462bfc58482b726ba2b4499b8b0123e61f0c34d86230f8a13745738677160e275c4b4896f17e625cc48a89852112363c0218de911f21eda99bc85d20864cdc587812315fe3fa457e8593148a2c2458282b7160e1e7c6518ae6a66f21745828a45161219dc15b8b070f3e1e6c3e591f71f3a3fa476084dd266e2bf4573896f06e2230485984c52b470b9c72953378a0a13ec7ef4a45a66e1f140918aff160a568c27d8b01153e566c3e58b0f0b0a56a45c789bb148a2b447df8bb9202228040c1917eab53568c27d8a9f2b361f2c5878f1b15ce2c1433c82b7160e330c0d18ad12b363efc3e18bb9202231b415e91b720aa20249b793f18f0a0c62522c2b727e22c3c3cd8a44ab471e7415b8b0702462bfc26e8afd160a3c6c57386790f3e0dc434b8b0f0f96566e6bd91f69c0726cc65749c7ab3647da15bce030f9a4b6c15b916b15a10ade4e387cd23ee193415b4ff38a0a1f1a15bd5a9138e0adc5848ae70f9a2c3441a91f71fe61a1492d8ad09fe71a040918b0515fe1c54ad142b78f9a0adc8fb49c78f9a47dc4e38fbf15a1271ead987cd23ee2c047f986930d0a4ab44e34ff38f9a4b6c70191f72b62066402f95b3032e2c041338f21017656e495689c719ee1f0c28391bf0fa6510472b88670e823fcc8d3830e938f2c24573868128e21f3458692b302462c143e98b0f24aa1c544e355b98f9a47dc96d819700ea00ac701834d2b6a428c54f55b59b560e0c23e84431cad56ce70187cd25b647dcad88b0d0d7e56d40cc805f032e18fcad995b780ea02ec13355b386662c2458087d9069a2b9ca3892ad0d0256cc74d55b58f9a2c3470192db23ee56c40cc805f0f6219b43498685024651c45738a4f16121b644eb81150db601444818b01255a010c6f495b398ca255c3e992549cc31b9473055b18f9a099496d55ab86260c641198256ab3f04e41334e038f9a380a8a7c69318bd380e8fb86ef1c060d5c349863e9c0747dc586959f02462bfc582879b15ce453c701868f161256ac58094c125661f4c58787150b0a56be40b94f7137956ae8fb959f229e380c3478b0915ce56acad455ad8b6a01baad5cb050cf22c340918aff0e2a20d4ad1d45b2b422bf28a7d1f72b3e2c148a7868f1612568c38a95a98fa62c3aad1d1f7229e)) (q (ReplayFast.packedGroup 6 0x2d9c4298b590e1e1e743cd8fff25ea26dc46d89731fbe029c15b885316b24a2c3e58b67145e27cc53787b30f9e2cb41ea83d30551235e053928b11ae365454989cf15c20af442b88090c7a09920d2c0fd0349235e0538a932516273c16191e890a7029c3e6928a814f029c15b87b515b20adc3da80a723ee1f345228b4b014e0adc3da91f710a62bbc8b18b4110a21fb45a18bd30f8a19b428284fd1666539c41c88eb154e03246c24853814e0adc3da8bb923ee1fb43aa839d11ae20cc56c82bd10a62d2c41c8b3317a61f1434d8aa718da542413282e320b60c6482c85fb018a202400c956091af029c15b87b511ae29145a548d797da0adc05388d729ce13843da8bb923ee1fb43aa82bd10a21f3c592907b16821f1465c87cd1d9239a455380c92a1209d413282e30362416cab083190bf6202265cc39d0a0d235e1ce80a7177247dc3f68755056e1ed44298b4b17da3fa44288b331072235c78987cf16492fb605382b70f6a2b6246bc5cd02462c94aa994c32a39214e52280a7814e4b6c3e58853014e4b6c3f6875511ae1f3498b48d78fda029c54b8cb9151220e44df92db0f362fb440b4853814e2a5c42987ed11ae20cc41c8c531511235e0538a9725b6235c65c8a8917db16145f64cb990a6029c5f292da91af029c96d8bed056e029c42992db11ae14d45f28a8891af235c0538a9725b61fb43aa879f0f361f345479317195e26dc46f89730a3a147c1ea8cb90fa229f265cc7ed21120adc4e48a3b140a1ecc7ef80fd01f23f1a429c0a725b61f3405388531512389496d8cb919c60adc05388531512389465c8a8f00562a1427192db0fda1e7c3cd8a971072299447589b9137a21e46018d23097e0d9c3e78a870a6a3f0c74e85df08a62a040719487079138965428e290b121f5454b4853814e4b6c3e5885299730adc0538a8509c61fb43aa879f0f3a3892429c0a725b61f345428a9719720adc053879f150a138c3f687550f3a214c712c6850d263892429c0a710a64b6a65cc59317db1f3c54348eba8262992053c8eb1906029c15b87b317da2b8a627c36719712fb647580571f0e029c475869327fa0adc3d98b1f0fda1d5459e9293246a029c475869327fa313c15b84e30f6628cc53989f70fda1e7c3cd90b317da26e44db89bd1806236c4b98d23097e3ae45db854b20e20d9c06490ad04e630c472b91a715961c2c212874116b63f7c7e34bed91d61a4c05387ed056e1ecc3cd8c2f102e0b3c385871504e209cc5a981b320e6035404848eb856e1ecc053909b11d62fb43e3850710ba2b8a84dcbed0f853f762c08fdc91d7029c15b87b311d62b8a4a4c7c70f8613ec43348eb856e029c3d98af917da13bc3f687550f363fa49fe8b3d2526313c4758b53129253042aa8e9d12aa25446ab8bd9102e1c2c72b83670d024a724a4c0a7056e1ecc57c87ed0d022fb49fe80a7056e1ecc57c8fe911d62d4c3f68b3d08c2313c3aa929309de337c3cd8ab121421f640cc8b5b0e1e426c40c82cf04e6279c13880db2a9e01d47fc936f06a2252284dc755137226ec6ab8d351d361d9c7c4c333191d23ae324812311d52fb605382b70f662be43f687550d0a2fb47c4909b1fd2358449e90b2a1370adc3d980a715c53e2615b87b302462d4c4758d5f9fd22b8a475cc4f0fda1d5415b87b30f362cf4a60929311d52fb615b80a70f662be4277868516a619b43f687550f3e1e743cd8b1f06e242cc02b90ad0192131449d8b8f235a22643e98e0e91d7155473740a791d62fb4091935d0f8620f441980a717a6426c15b942f297e1f34850901121460ccc3ff8267015e357c56b87ed15aa2b943cd85851f112fb69ae87c3107a20cc3e380a717a6426c15b942f297e1f343cd87cf0ffe1fec133863f015e0ccc6af8bed059e09cc26786630e162b5c56a90f915c92fb63f687550f362fb459f8ee310312fb63cd8ad517da2b926afc9b910f2126c6af8ad6a6bb2f4c54d509b9906029a70ece1d09a5426627e869319ca0e240df84432485357e29a8ad499bf00749fc48eb80ae029c5f288ea993732ec54e48eb91d61a4c34287cb1536337c3f648eb814e1a1409187ed0eaa40448568a0100ea18ec3e587cd11d61f1449e84cf26260cc41e88ae515ae0adc56a879f0f3614d42c292e5213614724b1c2631abd23ae3e5868502461a4c419885115ca23ac64d8ad691d71fb415b879b15ae2b5456d85351cde2b3a053c8eb12c6015c84c86850d26382c856850701be1f1405387ff04cd42664b1805711d61fb43aa87c70a0e42840158199229e016c1628267213202ec31e80752b6a428a84cc63f229e0d3447c496392c62a6a65cc70b1cad258e55088eb12c61f4415e88510f9e1f34552880b1c4247d43f68755056e1ecc3cf879b107230d44dc89b7137a300c46d88df12e6348c80b802f2afe2a64838936d00422a8c1b385351d2a3f0c2ef845902c60c4c84c8e5726762aac7ef82a892c732e4590883d11d6258a91cc7c317a648e265cc2b70f9632e291cc83d15c9404e1b89012a0ab24ec5c79274887b388421e48eb856e1f2c4758b211973562c57248eb91d6213c3e1958d15a523ae42787cd0f3e1e74429866d0d0a1a4c475958d0f8a137456d8acf15ba0dc434b48eb90a61f3c56a82bd1971214e42787c28fdb0adc3da87b30f3e214c5af8b4516c2) (ReplayFast.packedGroup 6 0x1ee45a793f11fda01ba8dfd1bf09a2368a9f8c15f00e601bc120866b09a2448a9e1cb5f0f722d3c3dd8b1b09ee2ab406c84d70cbe09d29ddcb630f762c6c5fa8b5ea76f057c5c9526da4da4d645b1526da4da2d3c3de8b1b16be13f49ae87c4a4db49b45af535d96be211456f535996be1ee43dd8b4f16364cc63468c08a4db1a34aa24c998a6a0d0433f8c98a363210c6295153892a3a5289fc1230f8e51343ea8e93133a44fc8e2926ca27f048c3e3944d095a158c3e787d50f8a44fc3478867057247a289fc1231d264d62892c50328b13b9659a8ee5167d43966a6859f1501435e59b8b4d15e6167c58c50b3a5be1ec49205057a86e2c7a808cb4b0f622da27e6cdc31f9a1d226c5cb5d1b162d8a7e6c57f06ce3f226d8c563018212a402f8b75090236c27e3caa521ae2a82604cc0918593ea618c831102a6415a77dc6850dcd3ab65748b1516262c649e18b1a983b2c3c5ae8b63167e2bec60e8b4a9d1b3a340274e97961220e45804e8d951220e45484dff871e198a6c5cafb128e2d5265bcefb0c592fb603e816b0b6244fa4b1ccf9200d256e5488bed1515222e4ad8b0e90a746c4304484d8b0a370a40fd1cd2609200e34089b7121e118440f8e96860f0f548a942bfa8322b92062ccb70d120afc54687cf109a1f1406284f70a021f2c7108cb70f9a222c15f8fa90d2a2a043448d4d0cda2a149fa9096818b0afc0628a82857f0c1c429884d0f8a1f3c65b888b10060af4825880904ca0afc6c590bf224a258a429c0c5109a214c3e284f715a126d62788abe90a703145688fc714fe21341838fa90f9e32dc344866d11161f144da84dd0a021f2c3e68853241238846a681a315b62b4c522c3711f9a3292183ca7b060e2a6c401c84d21650c1e54f80c5818a29ec65b8307092e1f3c445884d057a412c404826704ca1f1415f8d8b2661031618384970f9e222c5228d8b018a200c15e8c6d04ca3c8497f4803948a32dc344888b0f9a21343e284dd0f963ea43e78802818b1f3c1838a45196e222c06282bd0f9a213434487c509ba1f2c7d488038d2a19b440181a304e20b3c7468dfe90072a3454b92bb10063a365448535150d200e6a68497014e4394328896917ba3ab2062c84d196e0c1c4018a450f8a125c34a868910123a3409c850720220312746c307109a0c4c1678cb7100620242998a450f9a1f1426e87cb1f521f3c34a8689111631b46ffca9725764394746480390064fc2522c307196e21345228c1910061e146ff4a45909a0c1c3e282bf09f61f2c3e78cb70d122024499847726ba273c7f0941505ca29142e5535d86160c040b5928704e609c497ac0df047e00640db42bf8bf60afa96dc56b12653a3696d8e8d15114b6e24b80a7104226e443c8ead89323ab4545529d8a0e2f9a183c7cb060d3f1e65b8695159d0c1e65b8695159e125c53f8fc706821f440538fa9196e1a24336888b109a4a7454d87c51402404426e818b22fe060c13a827101b60bec3e68d4d188218c44018965060e24542298e9aa53b29fc7e38a9b092e029c7d48cb70d1219b4445884d0f8a280426e87cd1a9a310416190bf251f44944294fc791162b627d4c7cf1f523f1c2438aa29f8f3f1c54f8fa98f9e3f1c7d4928b95a2121c56a4fa98f9e3f1c4268db7196e1a2480889631f5147deaab8afea3bb2c9c2438b04a1f32bac2438ae6a1372c942438b029b17017402c85752729258e636904b12c6362a7e3c84d1f8e1f1484d87cf109a1f1427b90f915093f1e7e384f7109a1f127e3c7cf1f8d44ae58b9161163143e62468a86a1a7033c65450b38f8a426e15e8267094e53ba844c4f718fd41ce5f88b10a0e308f4550506f964212345984fc795a6123456a4fb98a6a3e427d4ca87090e2a0a794c07d00f61d4a056c0ad00e93bde77b8a8a9d930bac18a40d595862adc4c78ab8807b035401e4eb9a9422c3a714cb170b262c9a689cfa9164932e611f82310f2108d6a5182350c81302627e868d07123ca42278eae97db2a0452e8a8283d7036c06c826f036606c476b806f00ea2fb4331948903d645c41988ff907be45ac02f8f21061d2fb65f6807500de1ce48ba865d0e824f9c22790a12aba0d44269905b033245ac02f850f02da0c3a5f6c07500de45541a693e6975b01ec7dc45f58d22344a2f8c273181205449b7413385ce09c409985b31062465439d8db5036e05ac0c1831724ce28043bf85650c1504ce1738c3904a24b444e78c9f062216bc2fa85f1026617ac9a38bad0e0655848714bb98f260c343c742bf9b2a0afc8694a4590120bfc9dd49cf84a2477244bc61d11ce05f432a485384e241bc13a41a58ace225a053c0a725162a4c0d289cf0fdb0af413242a9a256198a0d2c0a725161f2c053928b0fda2d9c0d2870f05510696053928b034a0aa63e68b58834b1fb405382a916762d9c41c88531592062c51789f314de4a2c3d0879f0f3a1e6c3e78c71165a05a440b89b711be25cc74a851d192a147c7ef908907ae0f540d249cf814e2b8246bc5df28c6176a429c0a70fa24a2a154c0a725160aa43e88ac88553235c0538a932516273c15486470332365457086ff857a0ade42b88088553029c549928b139e1fb43aa86bf0dfa2ffc37f8fc1022a0adc154883315c205b45578c09251e0c6215bc2cf15c2215c0b68c0885531fb4053928b0f96))) (q (q (ReplayFast.packedGroup 6 0x2cb44bb8b0b13e628bc537859907461e8c35886af03de0874183955b016e55ca1d1cac90fae2d9c3ee8b2d0b321f445b2954d0fb62d640538d2113562c2c43c870f0d8644cc8008af708c2115c4d68d350ed226945ec8ff51ef20e8c1d2957313e628bc53780b7049a3da21d1c7d116ca1f74aa687db16b2029c69089ab16162cb424388792ab612621cfc39f07461262800cac90fb62d643ee8b2d0fae2d9c3e88b652a9a029c69089a517b23fd458e89ab17e651942bf8585167613e408f84d316a24b34800546595921f6c5ac87dd165a1f5c5b387d116ca55340538d21134a2f6446c89ad12ee2c2c24386c30e1e28bc5378fa70a3a32bc1ea942d8f4651bc35854218c2229129cdcb3d08c22d829c2c6851cea2cd25c0c0251701051e3f08146a59f1c3c967535f8f6251d29aec83726bd420e3dd90829e27125c7894b978d462e5a990c835285906863d981a0a237446c5b452d9814e4b62737c8391cdd24f67f4893ca5ab125ca544dd7a71a375a912cc37244929163de8a448853184421451fb804a529234bc6190d2d473605394e8a3171ecc96a49718f6225c28baccc7270943f60539320a19b029c9cd4c998f6a3262833c0a728d9020e053808299a7029c66950358f7255da390c6190e413fd63dd90349f3f1eeca104d7d8f6a35f275ac7b31fe936663d990cc96d752545b5454b89da152a4fcc4df21f904463dd9066817f1f547cf4075817e01d2084c10900e9041608280748217042c03a40d981b201d2054c0a900e9025604a80748037006c08840198032044206ec01901b9037e00c80de93cf00942428497014e00a424f43f79d3643e2196c32d0b5e16fc2de91cd26de01cc1188273099a20943e289f8865b45d48c5827301b601bc6da916710620cb41fb884910822b821fbc7cb07ee3ad43e989e71b322d4275ac7d52a9a46c46f049e7a6ba279c75a926123f53ad68d8884515ad279e41980a70b9a47ec422927f135a34d475a43f7a8ee2d92196d175231609cc06d8db5106220cc4f387d30f9601bc8b3805700ea1f546418381065a0d3427c833107a20fdc2fa80a716162d4459d8b5f16ca51945ac518b85ea01ca8bac07f00fa015c8c580d900ea0e2c0db91751cae07ac57054bf82e62b528c5c07d00ae462c856485393663322098c5691fa604c442954a396562cbc41a8b30a8332cbc59e8581163d4e8e57487bd15e14dc6847855526e1428ea7a8ff0a04b2cac5988b2715d63b645884f8b96c22da45a98b2f15f22c7c166c4e920f502eea0c86e50dda1bbc7e887d3059a3e2ca4380bb0fb21afc81d899d0fb6428c8128a94a06f516c58f50259ebe40dc81250a389ee428c4f550378f362a445438ef515022a242c28cc91366205a812d209009e4094a098a909f1720cc949920b17923e2a166d48701761bb437293a30dda02ec54a80a7290e1bb43ec80bb0dde1b9435f8a91150e2a3477a8a830a7e44143dc8c590cee26b44d282cf1a6a2f643b4881714fe09142c290370599528624387db1579521e3e980bb152d3b064198ec125253e2e42e85690a0205b47c55463a55a52fc5804ee795c62b4c7738dc8a86f3324567542f9992284475e541994fe02ee3e980baa58315a4a7143bf832e062205dcfd10176385c05d8fd10dda1b941df92af0a02460a851c6370f8d02ee05386ed0fb23f4437786e50d7e4abc3e3909f0f86137431e8833283245ac42e8267298202bc05d90a315621fbc4d58879285e3ae4960542fa982029c3f789a517b24a24a6f9384a8331f0c41987c709ba2524433864d28322d845b48b1f16a62cbc83d8af8a8331f0c43387c7129220cc26e940b014e2a6c85190ad0176032413382a10fe226ac6018ad52b1e500e5268ad2a3cf479c5824233863208cc18948a7914e2cfa9ecd1351505490e3a09242936b26d455b511b8e2a4a4c59e9235163e2be49ec911b2805504e5668ab7157e3b6455d4dcb9ef6092c6e54d9d9b3a223a9fcd40b2b6d4f9e03787410121417682e82b927873fe4138505d84e20c44118905ca4db12dc2e6858124da48c2119c23320b54eae1a78330a4db1f545954f3d9e7a26e25c0c51f0a3a045c18f8b809f732d5c3e786131f722caa8dfc01d071e510261bcc37152131065c987f9284a31028bfd1a305ca4eaa61bcb63155a45fc56f82e50f762c6c3dc8b4f23462d7c8df8b0924da2bd42778c370d0a4eae334955f188309bc8c54c3796be2d8c3dd8b1b1fd246fc584926d15ea1e943d1879b168a31d462082a1057a2d84949891f275630dc41f53aba37e2c243cd900725961f64595517fa37e2d8c55687bb16361ee45a78b5f27564f0c27d8a9104e609c44f390e31fda036c0d8807520b601bc9b7917f1cae06649f3835100be2b7c9f8c2bb061d4f0e8df8b63155a1eec58d87b9169e2d7c54887c70d0a279c6b9917ea7572d8c55687b9169e2d7c9d587c72777197c13853ab96c61eec58d8aad099e09ca8dfcb63155a1eec58d87b9169e2d7c9dd91bf1f92197c1388b630f722d3c5af87bb163646fc7e48aad23462b7a8dfcb630f722d3c9dd93c316be1eec58d84f7155a46fc03e807f089e4eac1c885ad088e33d426b807504de0cc41a78a9126de2b7c8b5926720b60c3a8dfcb6327764f0c5af87b9169e1eec58d84f7155a4fc48df84d701b62d8c55687bb1636) (ReplayFast.packedGroup 6 0x1f4c5ac86c30cda27cc5178a6f024e38dc07f80f90ba207340e783290b0610e42158b3b0d5e07ac30f8af712be392a194ceeb16e21374436886f09a6187c19c83670651174635986b50e261c447a641278afe12dc5b387cb16ca1f4c5ac87d5165a27cc5178b5f14de0f5c1e98519024e45941678aaf237a37e22d0c3d707a645941ea82d8824f14641ea83d7039a073c5b88889060e21b44a582a5016a168452885d1024d207e3908b5f00f22d9c3ea8b2d03b219b42c38b3b03d63da2390d00116bd07665af807916ce1f2c5b287d316b21b0c3ea8b2d038e27cc5178a6f163a12340ec80a72a9a1fbc4d589ad134a25dc40f8b5123fa1c3430c87211722371c45d8e4307ae07440e7825f0b2a2dca40fcb5f0d022bdc03c8b670f962d943e98b5903b21f54aa68b0b28fe2cb458e848d0cda4ffc4978333294e18a4860881f15c123ae1a6945e903f2d7c3408af700f22d9c3e58b650fa62d640ec87d52a9a2c2ca3f8b2d163a123433693ff005624bc19986290c8a1c1c20d943f07921424425881f10562e740b5860a903f2d7c6fc8aae849f01d425941d9849e07645a8424f8cee2d7a0ecd47f16be01e45b387cb0fa619b4a27868115ee0d6461f86290c8a517c86084b31526065c03a407996be27f43368b5f0cee1a045a88a9300f22bdc0ec8ae083d70e2427c907883b31b9c62f82c500b6499c636940b1e4223e4119834d0ff6529a03cc66d16be19dc5a8868115ee07645498b0b16ca07ac3ec8b2d2a9a2abc03c8b1d15c2502c127870b0d77198c82f8387070602441d1d1a72705093e243811127fe42ea0f5cb650cda202c5af867716a21a0457b81d915262c2c05381c704f61f7ca278aaf038e2d7c5ac870f1016093c3618ae104f607ac13a827303660b3c8d382e501222064991844f136e14cc2988bfb24d6463c6f141eba14206645ac8b5f019207ac58e88eb167639049c383a3070e1ae603783efa34e3fb21d1d3872ac6524a0f5c38903d619a2127d2bf155e0e24616866919e208fc0158079103e48b426d84431b56036203cc3890cd230b411f93e701b601e413941d996be3da40ec8b590cda2d7ca3f8aaf200230fc35c8fd10d760d64a2f910120be2a4c0d893e70182088601e8105015907665af86a30cda51fc1ac8c3f0c5219148a084b31526065c060802b00ea017c33b91d716a1071e5578ac90fb62d645af87dd165a1f5c5b381c7163a3fd44db897311be2fec2c9848d257e0e8c3e88b650d861c3c4f98a6f0442076457b824f285a472c7818b510a662e446e3851f0fea0f4c0f98119054d093e5af8ac90746071c11081d915ee19b488e89fc83b30e746f987db16b21f743eb8b670e1e07646ae422195921f6c5ac87dd0fae2d9c38784dd1aba2b240ecc0c918622b820e3c3a315921f7459687db16b21f5c5b387d116ca2d7c0ec81c709ea13cc57b825b167507665af94651ed1071e5578b5f15921f445b287db16b21b0c3eb8b670e1e1f745968a2f14de36f457b81c716a24b349d487690ece115c57082db28da15fc2cc84d306ce0fbc11088c8838f2d7c56487d116ca1f5c5b387db16b21f745968dbd15ee096c59d8aaf07461b0c38781d9049e4a6c5a387010fde184c67389ab135a0ccc6b68d3512ee12b486f87691ffa1594893818b048a071c9d8424f8fb61f741278a932aca461402e819919da507403a425b8d861c3c2c28eff19921e6c70141d99b7a2abc1d18ac90fa22d943ee87d716be14cc70f84ad22060d6c0ec8863026205540edc25b087e16b426941d98fb61f7412787d705b607640d88da303b645148db84d1245a18ec94b51038a6612b41998ac90fa22d943ee8b2d0a8615143ed8b590d861f5c5b3870f13e629bc94d8b47145a184c4ae8b8918362e544d689830d621fc43b481ef054d36f655783a316be2b243e88b650fb62d6436187d716ce1c3c3ee947525362d1c25c861317a235541c480db005636f42998e1f095a12bc2d6951306964d34881806f15c2077c93b82af13c20a7aa3ac7db16b21f5c5b391cb16a22b8416d946d0afe1354269946f81b64cd2a36c36522c150b65b2929b285a2d1aa32c4f50cda4474a3f542d8e1e48148e1889aa75326144c08bf317b233cc1d2ccaf06ce15fc269424f89e60e3c7808e5509a61594ab441d989e60e942d685b100de093c25684af06b602f405482af00be076414f424f8aca449c2f485eb049d0e9627984d309aa0e44055936b219212bc0378565224e0764157829e83b713cc269839109aa076c25684af06b6460402f825b032a55bc9d441db8aca449c157819503b60a7c0ab93a887472b243ee8b2d0fb62d643eb8b670fa22d945af80a72a9a34844d28bd91fea2c741d183a5195e15fc2c28b3b0d022bdc08f90018cee2d421d2c3a315921f6c5ac87dd165a1f5c5b387d116ca55340538d21134a2f647fa8b1d259a0e942bf85851676047c7b4c68115ed0e9656487dd165a1f6c5ac87d716ce1c3c3e88b650d8655340538d21135a25dc3d186af07aa1ac44d28bd911b22c2c5178a6f28de3e9a1d1cac90fb62d643ee8b2d0fae2d9c3e88b652a9a029c69089a517b223644d689771616121c361870f145e29bc899900115ee115c1d18fa70a3a50b465743a395921f445b280a70fb62d643eb8b670e1e1b0c3ee954d200234844d68d350ed2)) (q (ReplayFast.packedGroup 6 0x299436086c7137a348ca4b42d58e1e2af42c2883913a2290c4868c651aae2f644ab8985103a178ca428e3502ca0b5278dcf1b100e2ae44d080b89e372adc4038ab9157e14e455e87e10eaa14cc05c8f1b09ee425467b924b0f8d3c6e55f8539157a2aec77587d915893bae3618dce9817060c0cd4807892e201c2e6853512be4e42403c0b9157e201c561c68d1fe5201e53e80b9157e450c24b8ab7156a3e7442e8fe909ba4994319942b1582201c56587cd057a2b14451c6132975201e55f8ab510ba02e453e8633228650ac24b8fe924ca3e7426e8ac70a7e3d7455e87d5159a1f6441a8ac1156e125c0538ac529061ace3098b89297626b415087f08a33166c60540b98172228c55c8123157a14643598535157e3e1c55a46b3956a02e428c869327ba228c55c8abf09da1acc05c85190d26048c55e80a715864ff46418acd157638849048839100e40d2359cac70d6602e228cc5191569050639181409c83138483d412189d614d465d895512a621e45fd88df024137e629a8fdc8a3302e428c8fbf158d146654c8ac3156e146455d837111462ae427087bd02462af42438df91f3e1314ad18acc9bf32b0c28c8abb0f7a2adc33a87551146048c55e893b18062e3c4dc93250f9a1f4c5658acd1a3320d481a4519956e146456188a31572048c55e8c2b159a1f4c5628ac311462ae48658acb02462af461587cb159930ae29a87b90b0a39ba451c0b915862ad481d8fbf157e26745638ab7136a118445184f71ac21f145f38acd10662b2c3dc8715191a30ac55e48a391462ada12cc693187d08660ee8219031208c412c4bb58d1e2ed25cfd32f187d228e55d8b9f20c6526a0ecc53901ab160468c914681732b0c560867301721f5455e80d503b2137428084f70a062afc55d8ab7091a160455a942103461c1454c41d98172358455a414189d20dc424687bd121e24dc2628bbd019e49e205cca991bf22aec56081d9018a2b2c3d88ac3159a1ee406a84970c2227445218a0d156a40eca8a8abf0aee26d455b88370b12010c1b8859f1aa2123c395895d1152243466088b3197e02844dc8d9f147a30bc443888f059e0504451813d019e09cc076910f01be025405c40a198062fcc25f84c70ec602848694df983b2035427b8c7f1569076656191371596257c06a81d9157e36f681d8ab48813213c7d741d9959a2b0c89b8acb158e1c54560866f0f7203542c28839102e26ec69a8ab510a21f3456286c1199250cc55b40d5956a048c55e80d503b22afc55c85351bf22a645618487014e2b043088409156e19c41a089a70316280453e4409959a2b0420484fd157636f4701c5850a6a121c3378839206a26e443c81d3093110265f38c170811076606a8123157a2b0c55a93b9159a2ae45608ab703b23fa455d4df9957213742768abf1bc73e7455a40d581aa048c55e8ac315821f2c55a8d6109ba13f455d87bd1bc6141455f4de395762b2c55c80a70eb636f65638dab8d2a2f0a3adc5810a7e20ec3ad951a81ab048c55e8ab91b5636f406a8dd18f962b2a06acab9090e2b047ae853f01a936f62778ab69b572adc55c8ac109de048c55e8ab9018a2b2c29f8ab7090e2b0c4c786c919cb1f4c56241d98b2618443388881218614fc38a81d9159532363ec913e973f2b3441c8ab70b9a2aeca0984e5159641ec4afc7cf1579207e2c287b924bd1c863118ab7239e0d0421cc4e112ca21fc65a42238872088c44744658cf61b5c0c88ece886313f40158ecd19ca1a341c48e1d0be64182204d137159504864e88487092e029c29a849d0fe6048424c87ef0812290c1008cab122e128c28e831f086234845638ac914fa125c05384870a6a12642328ab706822b04359c68f0ba32f0c55a44658b9a121c0628acb0f660e7455f85390eaa274452185d108ca24ac5ee887911b2254c4d58d9f0a3a176c3f987ef07fe109c10090dc8ba31a542d0c8330f8511960628acb0f66121c55f853909320e743aa85a10ba226944d788d91a4614742ed8407063e109c1a28dd108c9174656587b3090e2afc29c849914a2274452187f30fde0484204914a8b43031456584970b422ad2218c4870a3e1474218810100d60f6a2d0cab9014e005c0918abd0a7e121c42d85a1135621e424c83411e362ada2d0c53f090e274452187f30fde25b436e8ac52296048408c849d125623647d387d3159a164c2c28abb0a333fa455f442b836200f219ccacd158e3d7441a87ee8653163c87042498192003a0ecc0c5158d071e7e8956683031904ab38199018212bc2b885630fbd01e65af866d03b201e44fe8f69024f13d488e407983b22d7c03c8b670f962d943e98b590d861f5459681c713e628bc53780a71616553424387ef135a26944bb88d9024e32540c08b510e1a371a0c0cb591616121c46c851d07aa0f4c1eb851f01fe03f45378a2f13e632544bb8b5f16ca1b0c336818110e2392c44981ed0546092438982031736062c5a386450c82107c383418194de28bc4f98b0b090e236464a866d04ba1884721870b0cc619946168dff191a068c5cf818b0301049e5af807916ce1f2c5b287d316b21b0c05387d52a9a1fbc4d288d911ba26b44bb89ab10f226c458581d9165a071c4f98a2f14de1c8440f81270c42074435886b50e2614642d041278afe25dc5b387d5165a121c5af87cb16ca) (q (ReplayFast.packedGroup 6 0x6842c490bb126e254c617822b176e3b4446440d38c9a025e072809709f6378a04bc5d1158e025c5668abf10722adc1af8ab90172039427784b705aa19244e88a432856048456587cd158a1f3c55e858501a63c9c65d41218ba250ac55b8ac7157e118404b8acd10720d7c05382d502422af43ec8ac50e1e1b0c89941218ba22b1c04b8acd10722adc1af8ab90b0a0482072c097159a2adc2e88ac706be2ae405382d501722aec3dd84e101ca2afc41c8589197625544a8887918062f646c68f3314ca0d041b38ac51582395c3e6870b12f62b2a072c0e50673217455a40e586be2ae455d85d1158e029c16a80b906722b2c3e68ac50e42039219cc35f15722adc55d84e124ca025c56685d1158e0b5405c88351ace03963198ac0812f1744563835f1572029c16a80b9012e1f4c56291b115761c8419c4097956e025c2e88ac706be2ae405c8abf0f962b2c072833986722b0204bc097159a29f4560861319c929f604b8acd01720ce634280d7a7fa2ad204bc0b9012e2b043428339157e29f455e80d7197a2aea53ec7d914f9035e05c809715821a142d080d7156e0d7c55c84ef0f521e8c2e88ac7014e0b544e88a43141a2a642c98ac50f9a2b2c85d88170e16395c1b39541126e2fec46f851d29c2147a54cc5930c3e188438787a91fea39a44dc89b7019e033443c88df10e6127428f88b1016e040253ecac501ae2adc1af8ab9012e2b0454c80b90d0a13bc3d487a30ba22b1c16a87cf1596513c41a90bb125e32bc7ff83330afe0b3c31f86292182341c9a585308673035c55b87a30ba22b1c1af80a705aa20e42308339159629f42c28abd0fb22b14361870f285644ca53ec5d1158e20e404b8ac10f52035c55b835f157213ac16a80b90d0a1e8c19c8acb217632bc0908ac50fb22af219cc5d1158e20e455b835f15720b543e68ac50f9e2af42c28df71975035e05c80971582174406b833914fa257e3428efb229e502c015805b058a56d4adb433986be2ae404b8ac101ae2afc27685d1158e20e405c86850f521e8c16a8a43141a2b2c85d8c831576162461781a112f608ac49b8efd176e232206bc0970c9a2b0204bc0b9012e2afc561880b06be2ae455b83410c46184c56287a90ba2029c16a84ef093221e44d583390f9a2b2a04bc5d1158e20e42e68613158a185430b87a90f460d7c55c80a705aa02e44e88a43141a3f7455b900315761624a399031093a035c4aa895118062f64606802f012e30bc11590b481af0d7c55c82d50f52173405c85d10c262b147ee8ab7200651cc0538a0d14862b1c41c8abb2062127483c86250666162430a87a320a6114c84e83671e66035c49b8c03137242344af50318b121ea43d1892b17b22efc6069030a0f316243d487a3093224ac5ee8bd9177e254c7689031805e30bc0a49078a0071a3427e83891e6200ac9214fdd8ba22b1c33e835f1572029c16a834108c213aca7f4c97890e325a7c3c4eb2615374642d863286bf0d7c53e4dbd8a02400a611c33307612fde2808bf6936b1904ab38199032e4b021afca9905aa02e400b89a1158e3e1c199835f09521f1467b942b10662b044da82650ffe2b2c2ea8613158a1f4c3ec8acd157a36f461149b581723e1c1af84a919ee2b043e288331342005ca1587c706662adc56382d50316374410a80c3157a36f455f89b51846118474d8acd121e1f4c3e58c1b158a437c5654dd19f0e0d7c25487c5106602e44d08017285633dc3e384ab01820ccc56382d500be42fc0ce841f069e09c47fe80c3104e2af45668c23109e37443ef4c23956e2afc4da84610b0a3a6c6118e9c86bf02e47c3826704d20d7c27b8ffd042606741ad916b15690d7e13482670426268467b819d003a3ff4a86835e9f0f02e44d08ab7002e2b1c16a8a43141a3e1c26e850109ee2afc55d8fdd1ffa12cc0608075200240c413980c9221e04f48698acd1b0e1f4c3e58581091a2b14565883b0d863a744aa895318062fec261879b0fdd434e41c85890f763a744a88bd9217230bc83cc22b119140c613795870172005c5639123071a0cc4acc83ed15822b143608ab51b9e0b9c566500184e209d40ad910e9ffb06c47a64fdd8172268455b8017158e140455f846109ee2aec26e82d5094e099c13482a10276084c2b1856f157a2b2c2c0883b0bb6254c5fd87f50d863d745628685038d3e1e05c89a1156e005c56382d50c92290c50687c519ee50ac4198ac1095a12c43fe8acb1eba1ec43f789ad135e2fec69a8d231f0e01d40d8827104ea0b3c413815b159a037c25b8f9f157e26d4a6c8cd719920ca4408824b10053e7e36a91270fbe064c0ee81889f0f02e43e284ad0f8e1ff44f58f690cbe0cc429484131b7a15e27b4c7c50f8e005c1388275104e056c887838f20623f2433585e914453d36138827502b6037a78dd0ef0c5d374628087c70d0a1a3484a8f591fa61f14421903b00ea0d7c83481b1082e09c413a956f05f608e4403d1a10d790b564038ab91b7a0b5456385d181721a242e842d5957e37445668f1b05aa1534565853712bd3c6e2a7853b12be2b2a6e8cabf0faa2af429c8dd085ab201c55c80b9156a3c6c565885105aa39162818e4485ab201c55c8f1b15962afc3e78abd0b0a14cc3e68ac510721d544e88a43156e50ac4da846100860b5474d83af06660c7484a8abb1b9e) (ReplayFast.packedGroup 6 0x2d6c5a68b2915e62c1c29f8d7b16862b047e540418bda14044218041151a2aa43e1827104e62adc50045ed90861cd41af88310d1217b408640418c920fbc2e6884309f6140428287d3107e03143ea8ab90d1e2dfc1388273008228025bfca95150e2a0c5408a8b158214fc7e54ab990861f0a55bc68f008120fe26e87d50f7a03140538ab1153a28fc5048aa3153e19e429f814117ba47641a08c130f850fbe2e6880b09f6140476d87d30a0a2ba457e8ab9156e2c5c3ea8b110a7e20fc54283ef154209c402b81b6957313ec55c4ab78fa613ec55b8ab98f962c7a55bc4fb1632140457e87d51622141457480a709ba173429f89dd190e0d048ec8931171229748a18b1a93bb210c319483f89ba2b04ab843ef89f6210c03d807f15a62a8413883e9047e20c2087c80b217a2a440878a9307de29ea087ca8b101626ac43c810f09ba2a4c27b84fd09f62a0c54093031512152441f410f9526043c4d78d23135a34d44d58d6d15162a4433e86d3101642f451d8a0513924c049818a89133e1e8c540862d1992064438e871b10223c8a1f7ca8b0da629fc4ee85331fd22a2429c93d9150e3c7427b85b707de43a24cbd3011522025c4058a9515161b4c4e48a0514762a1433e87bb2606265c9cf8a7f0fe227747ce903b054a13742828a83150212142a88341231634a41238a7913723dec6ce4a799ada21e4315849f01663f924cbc09715222a2c54287bb135626946b68c0317b23dec53f8a3b140a27247ce903b09ba14145418a81090a43142a8846514f22edca0f48ed9366044219fc23d20762f0c63f95150cda1a2427b85d9067e1e166a68b4124822bbc5a588ed16650cfe11e903b178631fc27b85d90d12353426e866d2a2a2b043d8833f1452299c4f68b4d15e62d7459b8b19106e16241b8848f12ba269431687f10316332c54745d98d12216c5d682e7187209c4a0a81b71062037c3be9022867f08f45e1868918fe13dc26e885b20762eb4a8a8755067e2a5c11e8bc30d121d5481d951510b62eb463f84dd09ee0cfc5aa8afb16420dc459f92091a9a19b456087e10bee0b6c55c82e50f0a2a649b78ab7063209a415085d903464bba2ecc3710f6231243b1896917f624842ec87f68bef2c845aa866d04e209cca0a81a3036e060c06486351f9e0034837433fa41219b419f8b35162e48cc41b8a8d124224dc4db881b059e09c41399415036e060c0648635001e0034593433fa412353456085f7067e2c4c41b938115090cfe38f87b106e24be42cf8cef067e0cdc4b4896f008625cc4608d0b0d5e34f421383d908cf2dfc23345f78e3e2bb4574883712f643942e8c921136d08f65608aa715562a6c11e850118fd08f642d8ceb155219cc5548aa52a2a2a7411e89370ba22acc41b85f68ba3216c3ea8aa3228e2fc4550423d954a2aa4a8a8a9d0c261ec450489cd147e306c46f8efb21be18ac4cb8cc1106e062c0c7833714f62acc84486350faa2a847e385d1154608f472585390a3d17de4db89691f9a17dc5504efb954a184c3d88a09147e306c5fd8e130c5633043f78dc915423f1c19b854f154641343ea849115661c7c84b414180860502764c57f1f91384e3d88c1b17f618ac3f78df78666536a0a0c9690281379642c85010f91378e99e87529b1b12342ca80cf098534ee2d690f09a6f16c469b4ce5889a1d4a65ec0c30da932762de9574959b0c1c28e4ac58f763792561c26f0cd5199e67a8dff01b2199c0d98f8495831f8401d4abf82160a7a55ec5bb0b6e01ba55dc7911bfa1d4a53ec85f0e72407c39c806f04a21e42521d16b05fe484a506c59d1a75274619c8c390fbd23b62cf8b14807723b49a88e1311da2aeca21929f0d7e216c3e18c7f19d619b434a84dd1a9a2ae413882730346032401d8a0d13a242fc5218bad0556280436484f7169a2c6453e8af28077017415c803b1531290e4769443253e384c42d87c30d2a2bbc6758b4115761afc55c8273019209c40d18d4d18fe13743368a0d13a242fc5d682ab140213dca0a8a4316292aee9798a8a95730b8c172806f05b60b9c42d8ceb157231fa476ce13253e1afc54a8ae32886005c42d87c511da0b9c8d382e505b62ae654c8ab704ca09a49338a0105fe11b425384a924e2108a55bc19d217e09d406f84f702461f7a54cc85b002e017415c825324ce0c640c9936f215a40eca7948ed95c64a7ca21885b152a2a6415c88ec9533384ca218a9504e6032413881a3253e2b8c42d87c30d2a2be43e284dd0cda005c5a99461141a274485f8bad0556438c27b8b1f14fb5054521c371041e3f3c24692fa941b40ec7a949d19c2609c485f82648e43217c8b58313062205b4129805e86bf16cc418433985562ff416d8c3104e2055c14f8237030e081c31a41578672055c00c43398156055c00d42d59096327209fc4f30722134a090c16b1d91035e09f810081a7397413840b99592025e05c80970d1a048406b80d2824302e404b83392089034e566835f014e04843908acb05aa034c2e88f5d0fde26bc69189ab0172025c55c8abf133e13b427e8abb0f765022069c0d30e431c844288ab48e43025c82380b8824302e404b868d0b41034e05c80970d1a168405c80970d1a034c06b8acc81cb06844a940d39596025c05c868d06be2ae416a8a43141a034c55f84ed133e13f455d92650f76))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c50789d3148e395c1b383af121e31946ab8bfb11be25cc4ab89851d3a17942c381670fa61f5c56e8ab524fe1b0ca818e350f3a1e7c3fa8307050b148c14286b485ef004c53f42438486077e2b782c303bd090e1218bff05e3030416290848487090c17884ad0c8e098ca648ae085e3090c060835b1f8247a402f424389660d6c7e0826683bf15bc0cc826b035f15bc0cc857117fe12ac323405580ba1bf402a416f80824b220abc4fb212a3f4c886860f23be076a020c4fb0f8a13ec0ab906109ae16b42d885e900de3f4c89687c70d3606cc7f680410cd5055e27d87c7109e13ecab2802d02de470425886d5095a2e9c0ab81df1a6e1a6c09f838f0cbe01bc0d7807505da3e7a0efc6d509f655945d38157225e0be434d81afa24e213c016838f0cbe01d47d88f9e82df19b4427883309f63e7401683331f1a0cac02e8565082e107c7e98cbd00ea0bc42bf85ad0b6213441ca806f2246196c32f816f035e1f6c0ef8483253e090c0c582cf15b218bc4ae8bd907de206c17b8c3687df00b4ac742f7903a1c3c56e41af85ee06bc3ef42f189f655947ce8ba727d63f82170d33b1039050602f91270c0a105c256404184824ca2016c02d0f96010428085ed05ce2a7c4218141008217b417485b305d601bc17882e705c21f4c8a1929f0a0a31d428080a707de02bc1338269054207848b5818b08d6182c2998ab10fee26ac6b6883e87df05048a1850505c231d43e9880b09f6140476d80a709ba1f5489d92ab12622e241f782e10a02029c40584fb1db613740a087d30a0a0bc43ea913b255621e44d58931171201042f682e722864a7c63a853f0fee0a84132818b107f4ed455345ed8282450c28282e118ea1f4c27d8501014e13743ea8acf15a22b6456e94bf15722b8a1f7d46107dd0bc67e2804085c327740a0c4fb02822a8427d81411c9e01020a0c7cb00820bc417982f500de16cc42187d305ce0b8404b880b09f6140476d850509ba1f542e6883f0eaa11c439d919d0cda1a3c6a689e70bda2c145838ae7149e284c57f8b030f7a050453f8c1b138517b65678ac11a9a029c2f683410c56259443f891523b231e48f345ed96822c9452f8a2113ca2d0c3de85ed0281279e5868af916922a54a5d95372546542c305483f812e202c76d87d515a22b8c053883f17ba279c56d87bd159e2b545078add148e17b241fc96924e90fbe8cc8f6a87d3306ca408ad085e3202c27d85011db6141426e91ef05e2243c49b896926ea1f5454f8a9d154628fc4e68aa906e216542c884c5019a19e402183ad066a32a432a861907d10bc627d91ef05c2025c40585011db6029c2828a9f153a2aa417883e98fa62aaa178c7d5154628244e68a3f0bda1f2c55842e180820bc41708a9a80831f5c020435f96fe2a32020c3ef0fa6202c27d85011db614143ea8097008220fc1f4835f151a029c3de8a87140a2a3c92689c914762a0c54085ed12d10d7e1f48a7b10860d7a1f4c7d30a0213ec4218ab707d22d346658aaa87d320fc280850509f6137442187d518260fa2665c7c304e63ff434294f29827029c3e186330cda54245538a9f1df62a721f4cc13156e140427d884323de09c413990e30306382c0db807f047e20c41f48ada98272adc41f8041012e0fbc3e9880b09f6140476d80a70a0a137442187d5182624dc5ee8bfb1b3a1b0c78e8af1144a332c310908a9e3b14040538041107e304c49b8bfb0faa210c26e85050fa60fbc55b8d9d0d862f747a98ae71e3a2baa7a9cbfb17ba306c7a9862314ba47ca7a9cf530c662c0a7a9c0a70d8618cc5928f1d8a7e294477ec5e70fed367649b8bdd014e2d345948af3160e14fc65a83410c662d0a665c7e1014e27a45318b27160a479c62482a30fed304e42184dd0a02202c27d8edb07de332c3e98aab1826210c26e8501101613ec76d83ef19962adc5548d9d0f853bee55c853f1545367642184dd0a02202c27d8edb07de332c41f80a70faa19b43428aa3153e2a9c29f8ab884af05ac18983170572095a665c27104e6032487184c3030615fca7988310c664032609cab70a0a210c5788a9d06bf459c13887c30cba0d7a55bc83f0082025c1f787d3101613ec2808edb0a0a137442187d50c921ef455b8c131ee64dd42bf88310e162aac66589692349332e4b98bdd014e18643618f710d6209740e68aa3153a28fc4e68a9f189314fc8044c1392762e3c8d2893b171e24dc5fd8bdd0f7a029c5148a6713da2ca45798b070a7e0dc433a889720120a8c36d87f6956f0fbc3de864900821d543e9880b09f6140476d850509ba210c13882730192438c0c18e0b036e01fc11f88310afe0fa482a84c2907f01043aa83ef0fa6202c27d85011db6141426e883f156e1ef43e591ad15f225bc1b888c1098a394c5584b7f951e18648364ab7907e1f2c5a9483f90861f2c41f883115624ccc3e1483f8f9616cc7f68ab08083025c3e984fb0a02141426e88430faa010441f8b4f156e2c240538633165614fc57a8b57168a31d455cc3410d9247645f08a2c907f1f4c5ab861907de1ef42828af514d627bc51587d516561404584880b09f63b6c05384dd108620fc2f68ab78f962d8241fcaf50c9224dc4b48ca50afe20c43858f5f113117b629f8bdd17f63dc412e900905461b443fb404187de1f4c282850110861f5406285ed0082) (ReplayFast.packedGroup 6 0x2b047199075045a23ec1948ba323b652425d1c34115e61c3c0f84b9f803e1f840538b0915ea2a445ab8adf13ba0ea48608ab718ea2b045a2834114592ade342863e93871f7404b87e1066623ec5848a9109362b7c05789dd120b475413348fba58e029c47d8f151422275457d8ae706521c3c24c849b0f521e9424580b70d623b447bd81cd27b523ee73c8e5115e50fde3f086bf0d864a7c73c8af30d0a010c3408c230c7d070e27b84fb0fc2029c27e87f30fde0a8435f87d924fe4bb494f89dd04ce24f4854863e800f00fc27b80a7000e2bfc59588fb1a42070c594895507ed23ee27e800715d62cc459584f715fe15f44d689af1a6a348c1fb8b2908b71b0c5e741c389ba001c59584fd15d61a042be84610086355c1d8833309f61f8427b957b1436295c5988aff007e029c3f78d210d7e2ca41fb863f12ae25443428d3517b22c9c76f8ad50f721c5444181c31cde013c40c858f1191001e26e84f709fa13ec01f857d000e029c22d8b6316121614244887914a22a4405782670542401c4d78d2301d6177a244c955135626e43f987ef0402122222dc4dd09ee13f427d803f0afa001c40f8333014e12dc230845b161e43cc75c833d0682101c2bf88fb12aa26ac2f28ae50fe61fbc0b182a10d7e191c31f87bf046523ee340804309ee2c3c23084dd10f2355c52883af152e02bc1b3805704ce136c06c8ae5066224f415d9344880f029c74e895512a621e46ab8bfb11be1fcc3f78d210402101a22dc461014e161468e895512a6254443c8d5717f6237c5ec87f30fde3484a8d82010db2101c3d28493090e205c34083470e2a1c6c47d89051149101e15080290a3e147408c831f080e293c22d440788c229440578267147601440218681123a0ebc21783da800f1f842b980a715ea555457d90f915ce001c203895512a621e45fd8a510fe6179c540400795ce43e457a892f000d101e56785db08b2117c2298a4b13aa284419989c310f2294454080af0166099c13482a1055645ac0c59007012e26945ec88d90a3a0f4421186bf080e1c3c65787a31c85101e18f89c31ada101c1ed867d0c5a247430b800a938725144d58d212a36101a003c0a7103e284457a955513aa292c57d90f915ce12644958bdd10f22f6446c89531356367c7d3851d0bb60ca43f987ef1d6a109c3ac8201195620742518917048e0f6c0038100903f029c40f947116124954340959c903f121c24c892b12622f7443c8bd918ca254c4d587f30fde08042448f1516c5122619485851d3a28ac4f78c372a750fde01f84fd09ba15f496384f7014e2cac59889df14362bac3408461197616341fb8e9b121e355c5ee8bfb130a126476f945329410fde27d84fd09ba2bac56a87e109ee55ec1998a87038700fc27b80a7127a18fc3ed86bf0fde025c2be803f09ee13ec27e84dd135626b44d289af10f2355c5ec8d23258e495443b8ab7103e1e94244848b1d72121c87c8de71da22cac50d846115aa3dec34083f70bca24f44478b7106660cf40b386450c7e32ac436818b0d7e093415181c2903f137427e84fb09ee029c01f857d135621e44d78d2324aa2adc4d28bd90fc2127424c80af0666099c4e1886715aa18cc56d881f15c9270e49e89c2880f161428e8d1d1d3a101c18f8427068a2dfe5d183da956f2a4454b8a871502118468e4807ab0612722bec4fb167215f43618b3716fe13ec54484f709f62c042438b390afa1b0c59b84b70da6321c36c86db0d7e287c4f18a5b167e00fc3f084fd09ba015c3ed8097156e201c59a90ad14021ee406c819915ae24f431f90bb06a23edc40c805f022a091a403c7db0d0a428431f894903324c548bf827104e6290406d8806956f2ce459f870b0e2a3a9c59a8dff0cc6252406c8391261115f627d8b39167e13dc58084b7190a00fc3f080a709fa13743f789ab10f215f477187d91646121c55b91cd10ce3a9c3e1457d89f613dc01f8b39096e321427e84dd15ae15f455b8b7f8fb22c8a55bc0a70fde26ac43c8b01090e55cc24c91cd015e2a24199826707e2270e31f82bb1fa115f627d8b3909ee029c01f87ef135a34d425b8c850d021da41228ad7135635b43f084fd244e15f4544884386721f7a2bec4fb09ee007c3428a89281645fc85089dd04e6066486080db01b218fc9b7835127e215f201fc7e109ee13ec2998de1007e270c9b9884315ae2a244eec9dd156b01f44f3c0db2611277600f936f0d721f7403f85b70722136c871905b13ba2b0c2248531269e385479749dd8fba54249f88685289e4c1a4e1c4fb09ee1f646f0403f89ee13ec6f0801f007e2a24421c5490fc213ec27b88a7106e378400f84fd247e4e2400b8b090d02210c8ff86d30fb2493c4908983179d210e2a484f709f6378400f84fd247e005c584868128e220dc29987e1014e1f643429499249e513c8ed86c30a6236bc9a7918e907f1c3c5ed4829857a08cc132473f8b222b8235ac2690332301413345ed8b021624a9745918fc2482c01691f88ae316442ca88928a4740d463e8da087970d643498503079e0f2c21f8b9e89071f1c646869a87df062c78642f795c20bdc4198ad709e2010c571839d15be219c23087d515aa14e417c870b0e7e20a456e86c3286e44cc4c2898b014e355c69183af21460d9c7e48ad285f32b8c56b87d515aa14e456f846109e2)) (q (ReplayFast.packedGroup 6 0x2fec69184f11d3a0ca482988151022200a244c11b0d0a4a7c2078bc109122d6c5a18b5714621ec45948af31a9e2d746ce8b371fd23e7428091db0a7e4c826cec539125a1614a7b89ae9a9f28c43d88b29005a35846a78b370fde26ac4d788791a4635f47f88b0709ee2c62518c83b106a2cdc0168b5c89132f0408d8685253e103c3858489165e2d24a308af9272600b459e8c9912c22c3250cc4f10b023bb47924961952a358427b896115611226244802d02361a1494f8649081e19b450c879d0f52184c3568b2515de2d1452f8a21271a2cccab687110e26372423085870b0226ac0118d571216229250cc70b17821224016811b0d0a103c3368a1914222bd45758a4b15da2bbca8d89ab1ada21e45408d6109ba28c457384f712c22a72518ca51016602dc9af4a199782122408d8685253e103c3858845005a1a146ce87110e2628c450c8b23164a20ec9d28a8720e612dc5518961908a258250cc685146200b450c879b014e1ec49c68b331ac214e427b8b1514b232844aa8c03001e568c9954a3189ba358250cc02d0d0a1924336837d166628c45448d6114322c4c27b8c9d09962c045bc8e072b063696a5e8ca6943300b425b8aa518723ff450c4a31805a211441882e715490df6021883b08c214e469089ab135e355c69183af1d3608b47f88e9d258e0c74518837c9b3b1c2c0168b4516562ce464c8b09152221146b084f7155a25861738c391ffa286441844899782046c342929f081e19b4a0386131b3a1c3c393872515ea2cac2448da3171224c46d2853f12c1369657a87b12076476c24383411ad5368e3d88a2d068225867ce85011611122653589ef1456501c3d8929f25263b8c29c8dc90b0a13c42448961135e35b40c88d2319820ca44c488849b3b03ec5594d6b89de12625e0cbc119c300b47638ae497832b745e08ade982753d456a4bc182361a14207866d0e221c4c56b8acd9e162b8c566853915a92b363248ad915aa2b3c5238a0f2a3611844d589af1aae348c7f88e9d114a28c62c38bc082374cec6708a030faa046ca1a4a0394622d5208dcd9d081e33846b58c13267619b46d18b55169a27a45318a25164e00b43eb86c30e221c4c5019385012e20ec29c811b008613c46d28d210fea1e6c3cf8d61054a0a8c27b93ed0b0232844aa89531806237c6c68acc9b4b26ac4d78d571a460ebc7f885db06ce3b2458b411b964e14e441d86c323ba2c1466984eb135626b44d7892f10f234d4691833d14a2540c65d85e50b0e046c6144da39ad61c345188b29005a280c41d8da3160e37e458c8a8f1ac224f45554da3946200b4501870d1ad6418c58c84f71ac13676207869a9ad72bc43868af299c34cec5568b63005a1c2c56f8d6105ce2114418827302ba13342e1807f2829103e2078aad081e1a3499d8b630e162b7c4c6c02d1ac20b9c42284fd10625054139807f2969103e349929f0d1a304c6a6933b0cda103c5ae8b430faa00b43d88b291406546c4d58d6d0c5a062c5478aab15ba358461c850321c5103e349929f0d1a304c99d866d0e1a2d545a087d5005a2c9c501951b135635b486f8eb303161a344c68b1709fa103a4c6c269015e0994150898d1b4a2c12609cb5316c21c345ad40fb98262d8c5188b550d0a1a3496b80fb262e332e4218ae498272d8c5188b550d0a1a34336907f1825308e5ae861315f62d8c5878edb26322974a5d8b89054226b49654c1396ba501c3098b6314622d5419b8a97173f4c3c44acffd29790cde81d8ae481f72e7c3ea8b6314622d543468afb280e2d7430987cf16d21c04061866d253e32f484a84b325263b8c59080af01f625b467089ad1a6a35aa07dc7d516c62d743898711280e184c3e7901116d229dc4fd8a37253e14442a7854d182618ac3168ba3066e064401382a110de033424892cb16e2361c4d2825f01f62252609c54d0a9e11844b28c1b1a46260ca81886f218e3c8a5d1c6130c5a062c1329316973f14cc3ea8b6314622d543468afb16ba1f3c8088b690cda501c3808b9f161e43cc96b8a5d256225942c8887f1fd25044a004b9f8a661f545b18a3116aa1a3457d8b5d0c261f3c5b48cbd0abe3b8c670818b262e499c57245298faa501c3e7870113ba4a4c3e387c50cda030c43384ad271e14cc2af927724ce01d40c58961146214a499d8b548a5312b43e38529288e3da24b0d29f16ae3d145b0896121bd27762808cbd0f8d270e7078b5292231a148df49058e164cec1c78e5687ef15f43ea803f02461a14a4c84dd26621f3ca279293014e0fdc55b8c8f0c5243043f78531135626b44888d571a6a2ab41b38aa5120a2bec23080431e7d24165558bcf15390fde09186850afa46fc3ea803f29324cc43e7944f2526029c19980310a624d3c55688fb07ee2a9247dc7f30542099c97643f78faa00fc26e812326621f7404b89ab135a26944d788791aae25dc5ec8d2307ee23ea2bec7d5007e137409193310f9e4a4c2be85b903860ccc4d589ad134a26bc43c8d5712ee2f6469189c307ee2c24548849b13ba2b7c05789048b7300fc00384f70fba070c4d78d23134a2f644d689771a6a26ac6ab88791ada025c27d801f0afa1f8427e84dd173e2e8c3429499003e1a143ee8ab7289e18a468390c113ba14c473f8f2f1b4649ec2dc49dd803e1a144ee894897474b1c3f092d718ea) (ReplayFast.packedGroup 6 0xb2c94f87250bde13f41b085b88bdf02fc99d870b0cc6070c99d8ffd0d96496458d82cb0fc24a7c5ab880b280e184c05f87c709ba476c1b389f9167214142f7472583862d5c40594070c2602fc3e384dd23b64cec385801d0cc637fc1c192590bdf503463a89a90a7b02bc7f342cb817e1f1c26e87c310661b2c05387e103864cec405870b1cae42840cc83670e4a252458d85ef0656323c31f8d07214e099c15082cb0fe21f744d5853d18062b122f7c1c30d96202c05f87e10e4a252492c8b1b0f8e1f0c43385050bf217bc99d870b1cae0d9ca05944f09ba20cc8ed8c3707261d5c139936b231e1c9a3abc6cb23b6202c05f82cf1cda1f7429e853f21760042393c0c90156131429889370a7a2fec8034725a6761c2c05f905f28161f1c26e87c30d96476c0e1880b24b63b8c392872704ce0c0c13980d9007a02442834727901630dc057936b04e60b3c8bf889116351c9699d870b1cae24141c185068d971f8440581c3186e4cec05f870b1d8e2fdc77186cb163648c42738ef30e4a300c5568ffd1c2e1c9c72b90a12ace06641b3863d2182131c25980c900ea0e34984472783863bcc99d86cb017e3b1c5fb8725155a3ff44d08d6d0f8e1f845ab880b0e024a7ca038f45135231d45d180750eae0ae46d887de8e4b02fc76381c310162fdc36592310fc24a4c61b89b9186a202c0e18c370fc202fc99d8ec717ee4a4c36592311372206c1678ee31636139c77989a1281a255474289ab16ae1c943938a6b13de28ac1398ffd011e3fb43af9407204e49f4887813d11911d7e70b933b017e202c3858e57289e4284ab395970332430429888428d9702fc5fa41c3817e1c3c0e18b3724b63b1a0e1c1c3017e1f1c26e85cd0e1e12245ad8a3109fa140c58c80a723b64df42f8895512a621e45fd90cd1f1244d22f8c5890f76414c2ef8759199a26ac89a41c3817e1f1c26e870f09122d6c53389ed14521c6c38e940d1cf21a0402185f1121e31946ab8bfb130a0fdc4ab8f231a3a16245948b1917ea070a1fbc681049a1b6c66b41c3a81a1734387848916b628c48ed937d0a0e3e1c0e183f7154d17c63878e79281a02fc99d87c709ba1c2c1d783670cc512267638bd3017f046c2f88489017e3b1c428880b0ebe1c3c555903b0d951d7e08d880b017e17c42448ec72076214455686cb81ea4c5a2f8c0bf0f9e046c29e8487091a476c36585f116311b2e08d870f023602fc3e7853d090e476c2468b1b0be313dc5f38ec68a7b2cac3878b288913046c8ed853d091202fc40593170f564cec34294070d1a503433684ef0be118c660d8bdd237218c22f8d4bb057a3b1a29ec11b10164cec34294070d1a02fc3e78c3710221eec406870f16322ca4579951f17ca2cda244c11b23b6029c405933b0d0a501c34680bf0f9e4c5c2448b57145227b45338b2915e60d0427785f118362f744738465093e185430b80b310e2126405b853d110d17c608d933b0d1a2bcc02184ef10161a14a038341017e1f3c5948b570cda1c2c465890f07620eb43af875906ce2ea495b81a3038a3b1c294c18b0fd9122608d91db014e202c99d8685280e1a3405f87cf0cda1c3c30989ef14d62cac57a88e7175213bc0218341121e1b343658fb91f22402c2a08f6e881f50d456f43e98a6a55e208dc11b0f9602fa08dc0bf0f9e19b45b18b5d14061a14346940715f61b043098ab30236213c2048b0f1d7243cc54b84ef0f8a329c27d889482372acc05f80fb95ca214454b80f58be220a4172936e817f12243ea80bf01f64fda05fc11b0d0a12243ea940707d24e4c3d8929f081e19b43878af5017e2c6c07a8a2d15220d0458484f70a522ab207ac3e90e1e02fc58d811b0d0a12243ea940727261ec438080c3253e25945c48915135a03d494987ef0a66425448f40f589120fa438780bf1636046c2078af500861a143ea94070e0219b465e85a520c2476c1b38f8e817f046c1f4870f081e2bd40218a6b14561c9439384890faa4e4c3429407253e1c0433684b709d203d494a8837017e368c65e895d12ca476c92c8bbf10fe24541a08bb71a2a2df480540f587d21c3c24480f50fba2b1a3abd0df1522062c31a40f587d21c3c2078af509d212dc08d804309121f5461b8a6b13de28ac39287270d0a501c9c98613253e1c043368a91100632f477192311a9e437c660818f032243dc4d589a517b230bc6f38c350eae091c7a180c9092202c412f80f50149353e4ae896517122f6469189ad185e3a1493e4803896e1c3c5358a2b0f62184c8ed92590682329c5168dfb12ca2e2412e887f122a26b468a8cbf0fe24e7c8fd43e982361a1424487d5280e4a7c380840f0cda2d5c5ad8b5d0e3a1c6c4018b37197a476c3ee809715e60d0451887d516ba299c4f68a29008613bc53c8b1909f616948308367075a243c7ce83e894f313bc1a087b1218a12142a885531a9e26ac6b68a7908ca32aa6a7c4850f761ec48c589cb111e29e4123859d2965200e5ab84890faa2d7438d871d02361a14a038b5b0f6228c42078af314ce27b4514870101864a7c324866d0b9a39e44018533249e425458c84ad0b1213943df8ec717821fc41508d4f12ae254469a8bd919ae30bc12293629a9f178c791816303da56aa5e0c9ad135e34d46918cd7049a3c8a401cb570faa2d7438e87b11462299c51487ef135e))) (q (q (ReplayFast.packedGroup 6 0x2acc7fe94b9135253cc3ec88cb121e02bc13a8b311d3629440d1853f0eca21e40e289ab0316360a4f6c3610eaa2bec07d8337161e41fc59090c50a7e24163ec8b3091db0ccc36a47519066217402747259c121d42127c8ed0edd05fe17782ed00dd03ee0bf89ad1a6a26ac6b68b5d16c602fc1278b4b0cfa03ec5b4901115ca437c51c843d25261b2e0e0922e887b40ec7ce850521e503ee5ae824f16962d8c0bf89ab1ada03ec21e8afb14ba1024587443d81f60d8628289ec849f05fc4d68d3513562fcc5ae80bf049e2bec365890506c210f439243618d9602fc5ae817f13562fcc4d68d35049e2bec1b0890596c61a045b486c315ca280c92d89050d0a2d52501ca0316c51b2e5b1824f15f61a040bf89ad1a6a2d7405f8b0f0d962da43618ae52076280e59f929319911b2e587840901f5093e4ce869302fe26bc69189ab014e2c3c12781230f8e1f0c26e84fd0a0a20cc5909209167e03ec4538e21220d093e587802b0d2605fc4d78d231356300c43c824f1d7253e459084e30d96458c92d8b6929e22cfc9498e2101062acc199880c8d971f1c3e185050c9b03ec433424fa6621b2c3e7869302fe26ac43c864d0f86020c4338333156e18a4383841b08562aca0bfc17f161e0cdc12749ed9f3a2b92127c17f161e2cfc07d929313da267454b8afb16c61a04230804309e202fc5ae8b690d8633244c28d57075e0d9c1d88333161e093c3428d8b18ee2acc2418cca849f2d745b18b690d86093c6c58bf51641093ea278645156e18a472a81972182093a4f6cb5d16c605fc07d8b6925262cfc58780bf16961c04a8d896d166214cc4f68afb0a0612b406187c693db19f43618cc91306248454b4803819e03345b9475f90a20af4188831902a641640b8417f96ba05fc3af87251005252e24c8333156d224619983670bdd200e59f8b6316d24a4c6cc475f82fe125c21e875f0f9e048c34692d68ebf2d740bf843d16962d8c3608b3f092e334c5b480fb81f62aca393c85101e910f624b8a970cda1a143498123087a4c7c5598ae5127a2f9a0bfc17f16d20d865728bd3109e125c336836118a62d745a586131f3a14149878a97015e31b21b0d58b112105fe24b80a714ee28dc5ae8b63017e1b0c1b088330b221d7c3fb872716623ae440187c30cda1a143498b5515f61864482896917ba25cc60a8dc707ae0f4c0f98fe916424c64738849d02fe47ea482ccef11233fa45904803892e20cc2c887271d721d7c5ae8b63014e2d2c44890491005224641985910ebe125c3938eb920862d8c5ae869b1696125c053868d10072bec8798a5d12ca21fc6b5472782462a5c822925b0d0a1c9c559475f8b2220cc24b853f1662048c31984970a7e2cc40919045092e048c9fb8a970e4f2d8c5a5867d16ba184c7f48b9e86c32d745b186c3092e029c3f7853f1662048c5728a9710ba496c7f490450cda1a146118b4a817f0be405f925b19c20be617c814303862c8405f93fd15a50be639382f9017e0d843af8ee3081f4ff456b43618fc2103c1b081c3017e1c2c35f92810d864a7c56e8e57294e21141da87c08ebf02fc0e18361081e050c17c872710061d7c5ae8811a7fa2b723afc83b0fc21c2c4d080a71db61d7c57288a72ab22c3c90a89ab125e21e41998cdb015e10ac54b8ffd0f8e26a41dc8e56885742749f48383234e3fb41388273085601ba406c5db08a642749f48367234e394c260475f9db6029c41d87e10faa4ff43af8c1319a617b456889ab135e47d477388791806348c1998cdb1f86177c22980e3100f42741b384c09007070c05f8ab327fa2a6a3afcb310eaf4ff456a4727817e1c9c9fe8ce315c51c9e0e180bf16d21c965e98ae48d971f543e78b688bdf3ccc49b8bdd196916e628191ca8b172ba458f8afd1ace2c5217cc2f7159e0bdc56b80bf0b16338c17b8f0b06c20bdc3408add0e221c4c2c587d5081e1c2c17c8acc8b1717bc17bc143081e0d840e180bf0e16162c73593fd1dc62c3c59082f715f61184340958b1cae4a4c5b481a106ce243c69245a38c8a060c73f458b817e103c38582f70cca395c1b3814306c2070c5e9863319ee4ff49498b6909ba2d7451b89fb14ee2bec7718b210e261c44230868100860ebc487890d18ca355c5fd8bbf12ae2614a818a191e46162c4478ab30362168c3cd879f098a38940648273234e0c0c1c6807504cd168e68b8d8685ef0bdc0e180bf27fa2bea17bcc75081e0d840e180bf0e16010c17b93fd16ba3b8c54b846109e22f4c9498b690cc60d9c1d78921121d0bde9fe8b4a82870bdc20780bf0e1630b45fc80bf17ea0bdc5e984b706c2070c053946327fa2d7451b89fb14ee4a4c57d8ee316d2229c58787130e22118469089ab135a26bc43c8d351a4632ec2f2814302ce223c444894b0b46121c68a83f719550bde0e182f70f962b9217bc40f0e1616e43198cf709f606fc17b83608b7302fc3e385b914fd17be0e18ae48b73103c05f870b0cc6133c7988dff09f613743328bf50ab617bc3e587d7279a02b405785b88bdf13ec05f8bf5038630722dcc0a70faa1f2ca60929f0b72201c56845b99e1621e44d587ef15c50bde567868105ed12264338bcc881f0d840e18a03017e4ff4207436183862d8c05f95448387070c165848916c10b2e405931703862ab436587e1101602fc3e187c71066) (ReplayFast.packedGroup 6 0xfbe349940b19ee207ca208383076a0fbca53481f8d2642840cc925b19ee1d44a53842b07724cbc3a08e568ea31a4ca05874b86ae0d348b595b700bd1bb63268693014e020c37687c3181221743ed80971c7e013a38cc7db012d1c5e027875120891bb63ed80970d261f0c3a88c8324111b9e62b91048c9b03ec34982d68bef1a4ca7c459186ae0f3a1b0cdf515f90b5e3e187170f8d03ee3498bd301f506be3498bee81f729fc34986e7229e0b14132869301f60d3431f86930ff61f0a07dc6930dce065c8a782c52b6d020e2c880fb0f9a2a5c2c880fb0fb20d840d782d70b2226745878b3f09da1a4c041863f069a0d5c320819900be065c47c8b69114e4a4c19980a71d72126443c89ab17d1020e1b081af05ae164407d899d161e2d8c3498b3f0d7e521c37687d916d24a4c4538eb90056334c84c84ed135626bc5908e2110f2300c691808315660ccc3e1880d10cd164616b8fbf15c90b5e16b8a96863b0c74a8d42d7969606bc1b08b3f14ee27ec51b82d70d1a17dc590859109ce458c5e18b6920224a4c4d08b630da62c3c453867d0fde26ac4d688791a6a336c04180af016e02cc4d481750ab63f64332870b1e8117de00b84308b2306bc16b868d06c2005c32687c285af2b945a58b550c2206bc1b08b3f0bee13f46bc8be70f8a2d8c5b492930e320b5c9448591166253c4a8d85d513560ccc6b6874b03160994933830304e6280406d802b095a4cd43b2c419078d0b5e16b8361035e2d2c2fb84fd17ce40446bc929300562d8c07d8b550fb22da436986110ce62cfc59894f12a3617547b689ab06663ae45f984ad13d619542bc83670ec3106450542d786c22cfc0d78b4b0bee13f45f390111af24a4c5b18b690da603ec5aa86110ce60e7438c82d712d22fec70987ef0246222a38cc1af0bee13f45f38b691af22d8c3e28b5516960d8459f81a3156616446c98b3104ca546c0c5831da87626aa16bc4b716961844339865521f610dc38c87d916d2184459f8a7713f628dc59894f12a3617544d589af063a35b41bc874b120e242c0c7886d11e6008c12f80a3013e0b5c0b28587113d17de5598b2106c22cfc2739209169606bc25a827104e603242c88b31001e24dc6018bfb137217dc398c55b29e517de5988b3f0a0654545f38b632526546c9b84591835e048ca8a87d901f512d617284b5221e17da25ac275215a156c0c1850304ca0c0c3e241af86c206bc54b8ae5096a2d2c63d876116aa18445598591121a2ecc66281a304ea09c480082e50bef037c8134591952e2bec1b081af15ca12d463d876116aa2acc59f85911c2e2d2c3088b2106e2010c2728a27075e0eb45b184530666031442d8c7f17862da45d685f7067e469c1728ded0e62290c54c826700be129c1f184228b232d2c5aa861115f62c8427280a7161e3b6c87985910c6224da3b0c01701f62bec5b18b4b16421f345b4929320221b4c3ec9594896b2bec59f876100261a1467b80fb096a141a3b0cb2116aa3efc5b180fb20c6241225ac4b5038d174e3ec8e208b232d5409194d4880f101c9a944478b4606e2203c0c5262506be0d780c50f9a03ea0d7c1af15650fbe3778fd122d656da0d7c1af06c2229c5b48ae5161e2cfc57d84f107de0ccc8798341067a3efc5b180fb25262a5c223805716623ae400384070f8e33dc3ed857f255e280470590ad09a64dbc06c89c50716569c03791a722d613461388231061d0fbe57281af06c2229c5b48b3f15f613c41f78833242e3efc5a58c7b161e2a5c675844716aa280475c859087df2a5c57281af06c2229c5b48b0f014e2cfc57d84f1088e2cc475c881f09323efc42d8ceb12622d2c5aa8a0117120fba223c1230fb2005c07d443da00e179c52841af956606bc5728fc90afe13dc26b80db092e0d8459f8afb09e21f1463f885110662fd45b180fb16d2118421e91a119ee33d47248b4b202203649cb86d329e23d8221ec361167e2bec5b184610cda03ec2bf84f1096e1a6ca438e110fb6176c4aa8d571d36120c19985c71446191c03f84472b4906be27b81af087a2b9463f8bf50d360d6c31d9267152d10f61b384f706c210f46ad8ae4887b2bec0218b3f09e22d8c07d86810fb22cc43e68b69087a33dc5a541af86ce13dc57d804306c22cfc278909513d606bc8108b6301f61f6459887cd16d21a042bc843d08422adc5a541af89ee2acc5fa91c5035e408434d41af89ee1f144198afb16aa19e45fa90950a6627ac258836700860d8459f84f114ee27ec51b868f035e45c45b180fb09062da402f8461290e2cc41fc83af0c8e31946ab819712ae261470590ad1d3a17941fb84d10b0e160c0b3886f2522086c5b8443d88c23564a8d4361866e2d8c42c8faf066e2d8c9748b0f066e2d8c0628b6910b20d8457d84dd09f63b6c21e8b55024619e45598b310a7e2a5c3e1868f14022d2c8798591831618444d3443d866e2d8c00b8a96866f563c19b8c531db62c841b08afb161e13bc02180a70eaa03ec21e8b4b0f9a2da43408ab30f861a145aa920902460dc4598853f152e015c70590ad221e03249b584c504ce24dc49d82a117f631943fb87f30ec20eba21ec75501f610f43e68b68887b1d544f685911fd22a5c4f688330c461d541b085d30eaa27b42c88b2106c22bec27480430d021b4c3d8862301f640ec21e8b0f1db6)) (q (ReplayFast.packedGroup 6 0x22c9fe801724b61f1c53584dd164225544ab8d571a6a1dc435f86d314be0fbc55b8b3186663eaa590c4dd14b629dc9b692c70b1200fc5294b0f948e2a64537925b15f629cc51d8a990822005c5358a5b0cfa1a0452f8a4b0056426452984e7133a293c2a480e5258d104641987c314dd0fce3728f190e5e1f6435e841107e63aa257dca9914de2f4c5234a998f9a0124025806100c601940238a99241a19b40448a7315f6296c53786890d1a29ac52586d319ae260c5fd951b0fb2295a57dca7314de0124025806100c601940238a99241a19b4044808b0d121a340168a6b01061b4c41a8771130a355c5728a4b09ba14049e24ae59f3a291a566c4f114b52b1e06d91a095331a1453743e383c60f8c35e4a679032205c0a58a67152e2dc452b811114a52a5e50d8111142d299e2cd85971621298e5958ac51635290e5978ac5163d22be02f9127115d28e65ec8de68ecb19e430c876494630dc46854a23807a01ba501cb030a7e2c924fdc6111629048639e85b30e7601bc32081210c8d27b651789f316e50486423816b2a0a1f543be877b0242182c30684a52a15247e591883b165523eea1293b6914f2c6c41d8b12913f1ef456d488b966a20ec5a748859f7e2b5240fc80b0f7230dc5a08fbf15b5203641d883514ee00b452d476586e21c7c68543238faa286a190c32106451d7e3ea8083279d1d4635f87ee8e2f020c5b347078956129435a458388b2160c2ed46ed8696036225ac4f51e9212c44f5802b00ea017c1c08764886b18fc3148706876b1a1c9e742d79012421c0608bfe85270de421784350a39070e0e18dd711362aaa0eac1d501361a3416b41d5813603ec8b9808281374ee407d80a701060ed4336868d02460ee494983bd1f26530420d84b50d46026c3768a2b13de29ac61b8b4516562d3c0ea84ed090e18441498c5b12a625a44db8329131245b444188848ddb048c05386ed14be2c945a08a2113ca426c3dc87151a06205c15089b9136e26ec133887917e62fec46f8d35015e3d6c75a851f0a3a3d0425094e1063e392a376c123014e06ec36991dd164e27a45318a250fde3e544d589a51ada236428f85f70f460a4c673862d0676062c0c781910c6a392c04b45f78da61fbc4d28bd9135621e440b881b04561c6c0a28b7111ee17dc1fe833b07b517de2ea84a101323ba204dc9f716922d84597908f16a6270c9b884870c2226e44db89bb1ada21e45f988bb03a6237c69a946918663d6c250851f0a3a38ac0c88325085e026c85844b5810603ec1da868d02460ee420d94c11f260ef4949866d014e070c94f84b50672025c2fb8b4916c22d6c597908f16a64dc490281d3137117de053935d0fde1e943dc9359135a26945a68b2713d2298c5128b4112ee236464a8b9a88373e4caa9841b113d12d694f8f9325262ab49b49553083716142aa81bb164d0ee6428875f057a20a4132936f00f6416a1dac0fb17a633441da852d096a09c43988272876b334420d80fb17a64a4c2fb89b910f2300c1da870b0e8210ac7e387c709ba1f641dc442ba34e54221dcd4c12526029c0418da7155a0ee405782670542340c55843b9a98236dc4db8bfb137221e4053849d20ce2c3457f951b16050ed63e384dd19a22f4c05386630cca0d9c1da83b90ab610ac4d487d91b4e02bc6db8e21298212fc24e8afc8bef1f1c26e8bd319a2029c04185f70e16198c3328367076a0ee42ad842b13521f646d380af1c42530440d933710fa2a822fbc5d30dd9106e04180fb17a6106c3e1802b0bee1c5c2bf8fc71ffa54244d494f3234e0c0c9a78275070e099485f8e8f075214c238bd1f50106106c94f81c325261bb44dc89b7137626f46018d351a461c5c4fb8a3316922d845868b5b163e067c59e867d176e152ca428ebc8e2f2fec94f80a71bae1fbc9be891f0cfa2482376c083102e20746d3864d859e54222fbc08301f6106c8fa929f03864a4c0538db71c4253042fb89050fde26ac4d2887917b2127440b80af1b4e3ff44d445f7a98236dc8fa80a716922d845ad8b2f163e2cf433e8ff50f7648144dc89bd0666300c691880d1561106e0918e21243a029c94f83bd1f262504a6084df26ba2d245b08b2f1c062d4a07dc0a701061a4c07d864d0dda17dc641940b0e2e36dc20d921d1d824f74a6091f51c424d844dc89b718062fec3a88e0b215a443c064936b098623ec58f47519c42530455880a726c226dc5fd8aad0e973484555441b8c9a17dc64187171b6e1a4ca0580fb0dda020c0e180a711e633dc20d9293298247d47108da72882205c1b383b5137226dc6478c0317f612fc3f78b1e8e2f1a4c2fb864d2816320c07d86ed0106048c4798cf7083651041b383b5191e2ac45508aa513f22a7a20dc693214206643a894a70856106c38345f781f61bb4015864d014e020c3a581230fba17dc479809725261c5a3a5c0fb0dda00ac32680830e96207c2fb8a9511e63884a608905114e222c71d4905814e2c245838e3d1bb1222e07d86ed0056207c2fb80830e962a540e1853f1116044454248f390ba4112453c1c31c42222c40b481f81f62a5407d864d2b122174a60874b0dda020c641881e913f2cac2c28b389117029c66a481f814e388466a93608e971a4c2d047179c7e1c5a376c64d07de1a4c2d086ec87df1a4ca0583ef0176190431f81990e95) (q (ReplayFast.packedGroup 6 0x1c543fc476f8faa28dc50f85890f7a00d401c84e7098d0cde3de8649006e00d401c866d145e0cdc51086110ec625a44b78c1b1182203451580c50d2a28cc50887b10ede284c4658a1b0faa33a451b86d5143e13942c484c6919728bc4068a2b0d2a284401c80370cda1ef419b8a210ec625bc4608035091a451c2648a1f0b2600b4041480d807200dc33687bd066e28843b1896f118228bc01a88cb143e00b451b81bb14661f3c40648cb807200dc33687bd066e28843b18b8f1376184446584e71285232e3de848d14361f5451b871522311fe641c8816866f28bc33687bd006e00e434786931456284419b8a1f09ca1fe44868bb3177e19543d48f72866f28bc3498a110d1e28ac33687bd006e00d401c802d066e1c5432b896f11821dbc5098e93101b286c246859309911fe650884e504591dbe25b84e1202d1d9628f827f10350436345810c8dfb38945444665965603145964411aa362a9a0ecd549163d02367e38816811724741ed40899f0e2a72043c6d31b390216a1187ee80cb546c57740638f62154471640618de624cc0d2404b8dfa1bfa024c6c32871011e5378a470092011c53b4049810e1f2c539404788221374030806300920194023804b011a30a43dc81d90246295c52780891496021c53980c514d602140458c2b14b61f347f492b90eca294a208c08717ce29ca0ecc1d914b6140457241d9810e29cc0ec87cf14ad07660448a4b010e29cc0628a6b00c2018c0248065008e012c0468c2920c6294c52384f717cd02260438a7301121f2c53b40898112296c0438a73018a29ac405883903b2297c107c99d01f50766030806300920194023804b011a30a40438a73018a29ac38a86771efa26045ec898517e61ee46d081a31f2e28fa044c50515c9021e030806300920194023804b011a30a43f0820f14d619dc51d841114a60764043802d14ee02240ea408794d60184031804900ca011c0258c2914b6021c52b91d1024602260dd899d14bd021e4068089010e022c29c8581132a178435f86d312a6297c34982590342293a0ecc41114a6083c535880d00c2018c0248065008e012c0468c290cee021c525876f14b6199476c81d923a11dbe030806300920194023804b18520dc40448085011600b453b87151efa093c4c28a571aae048c36a8333075510462088fe9148d10462088d57041e29ac406806100c601240328047009602346148677010a022c52d876f14ee1ee438a81bb1efa297c4c0898b19062f646918a4b0cca205c68e83af0afe295c1b38fc902451dbe52d820f14d62034030806300920194023804b011a30a433b80890116202c8e885390ff2199496389571a6a1dbc456c7d3017d1fe627e8d61148d19965668a4a8823083c535880d00c2018c0248065008e012c0468c290cee022404589850ede02fc38a87d314ed083e51d8a3f148e216c3f0806100c6012403280470096023461487c31f7e31fc3368695241a137452586110cca0b6c1738a770f721fe452993b308220dc448681a3177e09d456280c914ae131c2bf820e8ff329dc024804b00c2018c0328047241a1ec426e87e11fd2422401f8a5b149e048c41b92c714ae1db624395808ccb0184031804900ca011c025808d18523efc906861110b61f0c34a8a4b18fe1374336827104e6068c20890890e61104652993b30f7a0dc462a890c87df0994133827104e6060c0db8e0b26d608dc14f87dd0256006a0e2c85b19d503d61a584ac811b29bc02480650096018c023806107de4ae4046920d0c2610440c580890116071433686890d1a29ac05f8a4b0d821dac51d89851ada437c5d8862d14e6293c3cd87cf14ae19943e28501148e03d451f4665811220cc41e884f14ee296c2c293ac838b0124025806100c60194023808d241a10440c583ef25721f0c3e388331532137452d81c51196233c60d8d2326da199486f8a730f9e20f452b858514ed199633e8a6b002e3d9a0e2c049009601840318065008e023490681c50cfa1db453541c58822062c0448085038a068c3e384dd0f8620cc024804b00c2018c0328047011a4834208818b07de4ae4042808b0cd219943fc83670e1622b41d78a4b134228ec51f842b148d22b6044808b121e355c60d898521be1dbc53980c514d50236208818b07de0224042808b011a292c5378685115a29ac05f8681119a07140d186330f8e19a441984dd06ce4a347be4a9990ba291a466c6850112022c46788cd122a26143b7876b10661afc5e6863f09ba2cc2456ca6f002628ea046c8ad153229bc34390ab018a16e472b8a5b14e6293c0468c0914a522b64568a99953229bc34380fb27fa291a54cc9a114dd22b61c48a5307061a1c2088a6f215603140098a5b14e616e4527808d0cca168c0c1863d076651ac0cd408d8a92137c242870b0e6a29dc41b808c8823104451d4771907a03ea208c26914de1dc420884dd148e3e743e38acd0d1a292a3b8c76d14d6203453987ed148d1db63448bc3148d104653783ef0eda104400b8a6a88230124032804b00c6011c03092b90eaa02fc208476d815e29bc02480650096018c023806107de4ae40428087130a260c4568bfb01da03241328a3f148e09cc15082bd060629cc3198cb124191046044808b0eda3df435f86c10cda190452f43ef95322bec5398a3b0822291c5878a6f0112) (ReplayFast.packedGroup 6 0x466427789a68983449c7e943ab83062b8420383ab0b7a3c2c2608ada8b7b2b84271c7cb080d13063448c5c87572a6c023800115c2101c3e58f0b0fae025c3e986490faa20cc0c18197031605d43e187c50d2a0cdc27b80a729822b44571822f07562594151887f13a62b546248ace87572b04667822e866f09d413882f501bd0c8e5518aa7154a326454e427d8f861f1427e869a845f2b6c56c934315b908b69e490a726d507e60fc819c840b08bc10241af965614fc5844143808e000429f84870da63e543f789a517b2236465785f70a3d046e2d685b100dd00060008a2e810309f4306403983321c1c3234037943a2024129856e806b094c6ca4005871206fc34387450cd2466c6b740038b5e047a000c0350072000c50b8037177e046c50f80011426121426f80808003001450880011342289208dc001144a001450889a10006285c0168a370f7600dc5df8a1309c6405a01bc001144a0014508868d141e4f745078001144a0014508868d27fa287c0008a25000a28443468a370f8626845098003142e16243dd803909be3ccc60189b9141e2544419885b10a228ac519854913f225ec3ac9052800b000c50b84e9028628dc08d8755000a000c50b8001144a00dc2c985891436287c28089dd19ee1f3c90840378006285c0a18a370f76046c1ce80350072131c49d8c65140a06bc50f822d0cf600dc51041af800a40ec507414382360e740018a17006a00e43ea802d1436287c24688cf09ca130449d8c650d0208b208dc001144a28ac00b8a048103130401788cf064628da019c9530bb500161ce8003000228940028cf70c660cdc28340059442281450983410006285c2708485014e000451280330072005c515867b075a243c4868bbf1ee61e8c3184003800228940028ecd1422000c5108033007219fc04084dd09f613dc50f8a1306820eb4502890f002e306c5158a5d14521f4c3ec8f13143502063e2800581020cdc50f80031442046c27b84fd142228cc509854910663e1c002411b800a000c5108001144a19f45078845146e267c5088a330006288436987550f620cdc50f88331b3a13c450d822d1aae261466487d90285000e5048001144a2814009868517ea000c50d8cf709f61f642be87cf1465000e6418a110236000a01bc001006e289208dc001144a281401bc0130d0228aa001ca090002289467b84fb143e13746418a110c661a14019803900060eb4116833314562adc00b87750b464422001c001144a1a145fa8a1319ee13ec50f8535090e14440538633106613744878bdd093a28140578a0f00264ff463680071465000601b80390002285c0018a2f07561e8c3dc8a37005a287c2de81af142213c433c87c30d1e28ac116890d17661f4c08d86528b7b28843398a2f07561ee451b802d143e1f5450d8001142e000c5f887c5142613f429a8a111afa2f7c32543ab945e000c77c85bd0c220eac510465593321af2325c001142e28bc001803300722fc43e28a1309ba3bc22deca2f140a4b741d58a2112d2306c0018001142e192450487c509922fc427e818b14262ec450843ab87562812264cbf114010eae0018001142e28bc3e187c5141e2824347893c84b32fc405340678b7a486a001ca2f000a000c51b8067144206ec12c4067940a019c12cca3301032144507406780ce0eac2998001142e192429c85491436284c040825880cf019c3dc84c880cf019c264c003146d019e03383ab943e0cde42e8a0e80cf000450b864900ce286c09184f704b20204a26856328ae44fa12cc00117ea285a033c8330002285c2c2806714262fd401b80390cda1a3c51587151a19019e2c28001142e320c5088e6f000b28ac42d8a0e800721145074001945e000451b833727fa283a000ca2f007200dc3b78a1b091a1ef401a8593099224ec5c7894d180626e449b88df17f6019c0028003000227043258a1f101a28ac0628a33106e14e428e851f04b21ec46e487f30dbe1b7408c89fe84b31ef43b78a1b091a00d401c85930992300c4dc893b171e192c50f880d145603145198037129a28a449b88df17f60eac32489c11442250c05d80a704b219e4508464b807200dc3b78a1b091a1ef401a8593099224ec5c7894d1452195432c864b1195195601c80370ede286c24687bd006a164c264893b171e253451483ab066e19243858715145619543398a208cab216405d8bc71cc21f6c832464b80721dbc50d848d0f7a00d42c984c9180626e41d584b70c22192c5108a97106a28ac7df8a0e87571dbc50d848d066e1ef43248037006600d44e08039145e233451988cf099224dc49d8bfb11be31945c787630caa195c510879d0c321c2c51480bb0c7e0ccc3e98a370e2a28ac4a18a1f10b21e3c2298479075628424a1c047106e14e46e487f30a3a147c10083ff02321b82467c5930b02020c0168a1e919b28bc3b78a1b091a0cdc01b80350072233c3e68a290c322332467c0c514561dbc50d848d0f7a12dc01a80391066213c41e8a371c423cf481a48cd9f9e13743e048cb8f9a28ca3b7ca2f0faa28dc19b87bd0c9200dc019803902461dbc28086d50aae0ccc4658a2b0e2a233432b896f122a1f3c51981bb14423c0c50884e907592336337867514423c0c50848cb9bca048a3b7c7d5146e0cdc3de8a1f0b121dbc60189b9101a28ac5e18a0e901b))))) (q (q (q (ReplayFast.packedGroup 6 0xde63118a93171e26ec4b7891512d22fec5af8715163a1ee4405864913e60de459693cf0f9e2d949628817103240b47bd859d133e223c47e8a3d1616502c2ab8b7b1be63d7c57b8371008635d41d78333080212cc1a3831b00e90de65af87150f72202c2c99035104220cc96282cf057a2abc3f68271062206647fc429d84e609c47f680db1dae06c455e84d301b20f0ca24826724d612a48d490a685372124173883085271fbc79a81ab8da21b3c467416996762c749c585810faa2cb208ec5cd0d861d5403c89f3119e223c0e7816913062702089c1ab0f962d9c3e88ac90b9a31c459689f311b6237c4b981130d623ac435b8af70d8e0f5c1ea811d052609744de8d231d3a14ec28b8247052d06ae3e58b670b9a31c43d1861f0c4232bc4db88df0226047457b416992e62fec3618e1f0fde1e743584113965a25cc5cd8b4717ba17343aa807913e61f443e58c7115922d9c0058b510356116422f81690d7e2ffc35881150f46187c3108113049a4eb2089ca2f022505a659685cd1eae529c0538b0b02d20ccc2439111093106ae2e68c710f962d9c0058b510fa22b24596897317362d1c3aa807913e606ac14989bb137a34d469187670d7e3d5c0b491110bb50a4e4b988df102e20743d187a505a60b4435b817d9d2a0c1a08ecb2d0eaa2cec637807908c205f45b287cb16ce06ac08e8ea30d8a0f4ca47898283571b1c78b8983130225cc5ec86b10f46205a0bec6c31c3e44cc3b3879d02b34d944c1411d98de27cc3e887cb15922d9c517810507aa044c29d8e950f4a1eb424a8caf22de21b44db811d133e3c22089c8cf048e262c40e825f136e236c14b41058a4a148450f853b110d002e3dc8755167631bc03c8dc313722fcc6798367137634d44db897311be4584324870f10162cb41ce8113168e12e4360883f173638ac21493ad07ae05ec0f7810502b212dc26984f500150566405875502262cec637807922c2370c4db89730e1e2d1c5cd817b165a20fc1eb86c10f7226e45f989bb1a6a10a4074815882271ee43aa8b3b18de01e46e189b917e633cc8b08113167631bc6e189b917e61c3c3aa8079163a2f2c30c932d0f72202c7ad872302b32c744f989d910063572089c39d06ce202c25b800b06b213d45dd84d302ba171c220915a8017370c4db88df165a27cc0538b0b02d23e9c243851d14e20f5c051817d0526002c48540f18346118457b8b65101631bc3aa86a301e21e743d187a90c323c446578b5119160ed44dc89b7245a300c5fd8367071224b458e85d7097d03c6637870f0eaa01e40d181131a6a1da44bb80f10d61044e4dd881d1a822aba078c21f0fba2b2422f845916ca1c3c3aa8c6f00f227cc0bd81cd022626e44db89bd17e62fec4b98d2315261abc07883250e922d440ac854f119e23140d5415993e625b43fa8b47054a075c46b4113903a370c16981ab118e224a078c7dd1592144422f845916ca1c3c4f98bfb12e61abc1ec891d122e23dc0288023001628444cf80cb0162059c078889d04be1e7c05241058afe2cec4f987cf0fa22cb42e08ac9096e0de4483886d22a621ba039c391071e041403a80c11642065c03986450c8e01ec32f8fd1077e0a6c9f24105820a133c35a4105871e45dc0ac80ad053a0414259812f0a56044a082d17707220e3c1ad8105161d0566864815901592c8603a84a900e6056c0af84d480e701bc0398239077d2c3e02f819904d10416056812d020a09ac31d8b9295f71c54ad747c990664a4c34787c88117237c5fd80a7298234843f787f30a3e147436d86d902320c94217805101152b964388892959b374c58249fb93f62c5a54cd03f03a92a5e4c588ce94f32d140628b4894ef223c46749eda69243ea370cb5303b2270c91d8d3f1865011e02389ec8ae3011c37040018002011c2b848038002011c4014a73808e00046a74a6f808e000453c4a6b8002011c5e04a198002011c50c4307808e00041834223808e000411140a1808e0282464c001008e232252fc001008e2e0246bc00111ad296e02380012105295e000804728a5294e00080472989293e00080471891292e00080472119291e00080471fb128fe02394e0947b011c8c54a3b8002391a164c001059128de023800124f90a9e02382a69467011c00092ce85b3011c00082d8945f00040238e4a945700040238f7483e3011c00081f0945300040239112944b011c8a5497d8002011c4be4a218002011c7214a1f80023a62247c0470002123a50ec0471fb5286e000907c804f00040238026942f011c000904c9427011c51e4a11808e345a507c001008e35c2504c001008e3c8a502c0011dc127e60008ea093bb000477449c180023af24cfc001008e3aaa123c0470002091a4cac0011e71072e00081ca801700040054873800221ca436c00110d921c60008870931700045c1494d8002011c5b848938002011c449488f808e000444740238002011c01148898002011c444406d8002011c0364875808e21d2028c04700a1221e023888690df011c43748cf808e32aa466c0471951232e0008047192917b656b85ed15a5203633c859e8eeb1a3c3b7c7032acd19661b884e110f9194e33c889884c30004130422f95821fbc4d58d6d045d192e89384ff2a7d17de57083ab030617dc7a68a9a8bef20cc62945bd965e2d2457c8b0d090e) (ReplayFast.packedGroup 6 0x65605384f700822fe47ce8d37032a358c84a8f01221a0d6c0ed86070b5a01bc53f80751642327a0cac04102ae09640538bf909ee3e7401691270ad217a42ab8565174e06543ef8a7f043306648524195814e13dc37880390de21f6c0538fa5058e12c41a980d9032a08620abc0a709ee03145f3890b0ace213c69b815692171f2c04187d1012e03143e680bf014e13dc5f387cf0082188c989890b03ce029c24b879f0f36274c5678add15aa2b5c02184f10b0a0f4c2308caf137226dc6ab88df12e637a474a8fdf199f0144481490b818a2b7a020c0a709ee079c02080c50f9a1f2c5f3816f01061f1c3e2869b0ffa192484a8333074b2b7c5678ad708c23a7c56e84f11d361b049ce8bce8083029c27b93010f8e333c0208cd515f21a6c05384f7167a13c47a287c51066079c3cd8ae31ac2020c485929f017e2d6c66489851302355c5ec83a5238d242e05384f703ce13543e288331e8a2b8c6b08b3d09e24e6c25b86a30fb61f6404b8b2f0aaa242c4dc89bd1aae348c74d91c31d39242e041864909e23d1498081e70f362f7c7bd8de7103610cc4a68023059e23dc4858271114a06c4632902712ae0c6c74383da99ab4c040538ccf00823d1427b87c51066079c3cf879b0f622bbc59984f108c20edc0218d61010633543ed87d9012e2c94aa98d1d12aa254c4ab89511aae237c69a8bd917463a6c74a8edf07ee379c1fe920c99ab11845608b43017e33244c289811aae2f641d283ae999f029c8448ccb876e2b8a26ac4d504ea09cc26b815f209d331652281a3251d32f634d8bf498971e7c3ce88370b9f162462585cf148932c67df8a9a995726144c08bf317b23f32654c7d5005a2a8c5529063154213dc653cd61153532563cf879d16a62be458f94191489322e03a8e0b221d31ee84480a698ef2d043d88b52861b40dc5a942258afe3f24918417b861a0f6a026c1e70f421e743cd89b9136e2fcc46d86510c9e0a3c148842f064a08940bd80ff01fa253447b886d009a0f6a62ec40305f5315e575858115d9315646f8e9490a7214c6574c498f3a1e6c9bd8b129867171c9614b81814e54f45c0869f0c7d30b692285790842191a615c0d9215930a603f873b2915308e3cf879d1cc50dee3cf879b098612fc066837a983b01d42574c15a41600b47854c13a6562ac2604c07f00f650c25efc79b01064a4c40b4bb1897e2b4a4fec6c115b9261e9368b1a916b11844c38cc8877728bc28f42f1814e45ac1ad864504ab098c25941e785e22a4c178825503ce0f4405383bb06b63f0455e8833116a01e2178c25503ce19b41e880a713fa0bc41dd835b06a63f049fc956693fb029c0f3866d29a2031412a802b07962ec212ac1e704aa2a4c54580c527c509560f3825515c2079c0538255289627f45af8ba98ede159c9ca864a8edf029c330c855057a31b40608c190c7b20242b7c56f04a63ea2260c67d0ce62d3a12ac0a7018a34142818c7483cf079c12a430d91ee253212ad29b260219b405387c70a0615dc00b8c7483cf2f7c5498c090cda0f44053866115ee1a0433c8b5f16a229b4680805f0182079c260912709660d4c72c81b103660884a18873908e25094a4491d304aa365c31e826883cf029c5368d0100be03043b7835303ce39340cb8221161e50c439c807f291245ec6cb878f04aa0c3413341e7814e0d4c5368d0100be030431e86e5248a33b4257850d161e01ec11081e7036206223b7c0a714da340402f80c10ede19140cb850d161e08845b1c38f1ca919865ef8ba9152619b40538b6309fe19840608c3f0e0644c403c466197be029c3368359096618fc3308a9298132f7c5574bf98a022ed25efcba90cda0f440538d0509ba140c28084f717be2f0c5e08f5f17622fe45f493fd0106502c3e180a70f3e1e6c2c4897b1372300c25f84c306ce032472a944100ea09cc181826697f3029c17c8bef9c2e071a5f4cae90d022c6a5efc0a71a0a140c5ef8be5959e29fc33c801315b52f7e0538503179b2b3c3408ade97832bb43408b388edf029c4f5876e97632a043408a9097532ea45a98bb10cf219dc5b08af916ca305c5714bb196ca2ea45a980a70a0619e457c4ba996ca029c5d48b491a0a140c33f8af897532d945d48a9497430164a46820d17412ea633680a700262d843408af90a062d8a5d1c42f084e0eba5cfd4cf24cd2e060538b8109652e4e179952897072be458f923b2a56194a5bec6f50aca2df25c0c0a701821c0c3238199224e017c5bec47708452dce72a807496e30d9c6ba4b63a23a029a5aec0c127de017a1ddc3bb05e3029c0ef82f096ab029c02e805b23092d2e1c08e5496630d647a44abd814e077c55e4b0f98c61ce482f806e957b0bc4404490787a61e7c7ef88cb01a3145c06842f197fe0bc405348c786b6108a240c1d1100503463d088cf048e0a5c0e781d1111e03444c543bb814e077c25684b30182559c3238199032e098c02f80751012108c72a87890776180421f8480918b18f4259434787fa0d1a113c6190e2a1ee494c8817137226dc5f989730c9e10bc5c8421f8c321c543dc821f13763ffc7bc822702b30564917421f8e2a34d45c78769043e330a44ec2150a57085c13244598aae373203bc0bf00ed10a656087ee80ef01dc5ac43c396ca32c45a34379971e26ec5af87150f720de459d81690ff1)) (q (ReplayFast.packedGroup 6 0x25444c085df13123d040b2942e82af2a740ab80d101062a6c9fe820909ba1f4c3e5802d0082079c7e38c131f7e1a1405f8c23155117163d8883b14b227d445a43a5874a2d3a268c79f0f3a1e6c8098898874b2cd45938b4d111614e42c082f18d8622d2104c0d10106329c06880830f8a209c13980c904e2068c3e98841017e20cc3e38d610f9600b402082090d0a2b3c56981e70f3e1e7417884e520322b6a178c79f0f3a2cd427490188533443c03a420983ce0f4434d82c720ae3d14378929f0362197c23084e5286e409c198898503f70ccca7540d18082079c1e880a701a207ec1048649002e0a6434282f10f9a3ff44d480752002197c198833309521f145f3884f07490bc606881fb014e010410482990d0a1bc417885011f3a332a178c68520ae202c16385890d0a415c16384e5002e134494981e707a2029c3cf879b1ffa26a403a90010cbe0cc41998e9b121a31945df89570986039c2f1429981a208240fd80171016010405387c70f863ff4280829910ce385c221830304e6032404785c51352559c84982f08b8b13740f383d1014e1e7c3cd84a7095201d417885c50662415c37883670986134448944439ffa005c1e880a704ce09942548075066240041c681b32612469c037905b02a20c3a14cc0d103f61f0c41980a70f8e140426e804104123ff400b880b07a21e7c3cd87cd0f9e2f4c3ff80bf1c42099c40b84a900ea26e41988c0306ce2ec2104c80b0082029c3cd82090f8e1f0c2808833053203143e687cf17a63884197429981a207ec10487c31066029c3e3850109ba202c02081e70532502c2218e0b215a219c887936b1c2e2e7c133956708420bc2221c0d103f608240f380410f8e137405385010f8620cc14c940b10160f445e18775018242b413380c9011e04ec2e28adb08862b3a2e2c57f0a623882221cad30f8620cc3e384dd0f3e1e743cd84c3148a300c0d189b9216e09c214cc79f0f3a415c1638c770b9e1bc2104c0d103f601040f3879f0f3a195410482990d1e415c1638c770b121bc42728cc48533082432a80d103f6202c02081e7014e1e7c3ce929305321f643ee800d017e1a6c91590d70afe17142938bdf289a44fca0a84b3137226ec26e815f1b22469c5f98d352452377462486c300ea332406f8d8515e10a66104880b0caa4a4c068804103ce029c24b84430c463e2c14c8433017e3a9c351902509061b8457a871515e11b86405929309e217a49c2846118962c6a241c31f07fa2dfc1a342999016010410486552526079c2218f8b1c422f7c4dc89bd17e6348c62490250a720a6458b8af11cea13948294299936e2fec4dc8bf3180603440fd804103ce1e7c3ce879b0ca2068c138827520023d3416780c926d64c4413382a105321fd404b86c30099110e40592930f3a1e6c82b82c71e8a31dcabe86e10e2a167a104c0a70a0207ecab280d1256a3e7432a880b00820f4434d84830d6a461402e8219033245c43ef8265213e0d4c383820900ea1af470484030e4a110c62e941511e9195605384090082202c3e78e21018a1f3406881fb0f360c34203832f9a96497a186c0c50e4d07ee540830d0f9a1f3c19780c50082202c71080bf03ce1e6c5448a91150a2a3c54384e50ff220e42308dcf07aa39a44de824f03f6008422ccd2304962862186c04103ce0f44053879f0f362a04980830d0d0a06e42d1833308b21c2c72b836725c601f4a128a8509d235d44868bbf097e2b142c48a8715121f742ab850124a5116654a83332602079c54284e9065e2a244bd89b91aae3a6c2308a911f7e29fa197c459014d0c36540880b0082079c0538655061a0cbc9318459a07629fa197c80b014e1e7c3ce8b1f16a613a484b8b8303b223b491a430d8caa2a04405804103ce0f44053879f0f3a116458f8b53061a425c543857f246a0cbc2ab89e10a61116632a9301150201040f383d1014e1e7c3ce8a85151a167ca2d909715122a1c2bf850117f21f745aa84588cab0f44385930110163bd49fa86e50caa3982068c0d1154a029c280926881a3055c54e84e701a22ac46098a7b12162c866588aac9217029c76c8eeb15522aac34281c71c2e2a6a068c9cd0b121e7c06287cd0f9e1f445568aab017e2a8c04b88391a520f4c1eb8a651cd226dc4de88db11be25cc6918e951fbe034465041579542010605384f71ad2010405384f702ae0966653808282af055c12c8041014e13dc54e804324d22ab405384f703ce1e743cd8aa508c213c479b8aa90e2a342c1b384d709a615fc0ae8afb225a14cc6b14909a9ae3eca3e4c9091125055e02080a709ee055c5f38c128de32be43d88aee858f0b1c59e44d19e8a4e6c23082c78f622cca12ccc7b02af2a6c020c0a70082055c0cac68f17e9055e0ca8157014e13dc02081e704b2358404187c91e6e2fd416384d115024714199925d150e17a42308a908bd313c474d890d18ca2f644ab8d1d26e1134605384f707a2135435a80c101b605c45cf835b095a1084323819704c6036472a838b234e134403742c7814e2fd479b84f71ac21f24041879b15da2a2459c8ea507e2135435a80c11372036c0b88b9f103201741ad82cf095a09c42108ff90c8e098c1874259832a2b5c05384f70f8a06540ab8867104a3f241b387d3017e010479b8adf159e079c3ce879b08c2010c2788d0b15b5) (ReplayFast.packedGroup 6 0x13cc2b384ad15c21bfc834801d2ac21fb2093c7cb16ce1c3c3aa8b3b296231c4429407380c20104039800b0eaa1a82039c04100160184053812716a2082c3ea87cb0fae2cb45b28a9315920f541e986c3056e13cc2d784d300e6196c9308830856f01045b28b2d0c4612dc3aa91eb1c3e088e0208af7167611844f981e7014e125c50a82b7121e31946ab8bfb12ae26143fa8e9d07ee1d9c66b82a50b0e088c46742b78086229473d8de884170104093800b15ee12dc030875503ce029c3cd8b670e1e082c26e84f3167652c4230844316ca1f3c63882b68887010c23086c304b62f3c596898513021f746ab8bd915922e8c4528de71ef61f22105c041014e082c596944d152627ac256855f076b2e7c570420b80822d9c05383d1024e2d445b1800b15ee01843aa86a303ce14441058b6515261f7c962825b167655948c2805d033233b403a93a70cbe456426b94dd09a5082e288806100822d9c387800b15ee1d540f3879b04162cec63894b108c20ade65789b71376044c69a86ab0ecd082e02080a70ace12b41ad863715c207ae49982b6824f010400580610eaa192434f40b1936e1aac089400b80c21d54351804107a2029c27a812701620d645a591cb1e060ed42588b5100162a4c03a81970c8e2abc860820b185a062469d8d372731002e3e5950f00162d9a058c0a709ea018402081e70f364a6c5a38a9301621f3c3e586c116a22d9c6aa8bd107121c3c0ae8ae1005607ac32585670dfe08543f641eb8afe2d9c5708b3b0b8e1fe422089b9078e35b419985290c5d049e02080a7024e4a6c3e787cb01622d446aa8bd103d6509474040b180824a6c3e58b670f9e018405380b10ace002e638800a8163010494d8a93014e13d47a4953f095e0d2c03a81930fda2b82030c041014e2d7c0308443016201040538b5f00c2110c27a8ae125362a4c42a82bd0ade1bb431e40f39dde35545e8868b0e6e03ca2b7c6fb100254fa221c06100822b845af80a708862a4c15e856f0ddb35140d2456f80822b843768a93014e110c15e8b5f10aa15bc15e8855014e4e5440486f91832030429784b329da0672376c44300822d7c57088550b8a2a4a221c04100c22b845af86a307a2029c549929b0412110c02d805d0dea0d6c706956716fa065c9e78aaf13a20ce461580db0fbe39541c581711092273c037444380824a6c5498ae10e4a029a104c04125362a4c39380a680c301045708b5f0d46029c0a682090886018454986ed16a21c9e53686831a02385c02f46ed80822a4c05386ed0e4b385c5cf46ed80822a4c3248af7163a079c1e880a70f3e1e7402d86f506b6559c5be93cf24de05a43ef8a4503461c14557406180822b84104844315ee2c745af81e7014e1e7c3e787cb0cca2d9c01b8b511be6173a01bc6f310aa29b4341893300c200da2e7c3710d2d171615e8abc888701045af80411526029c94d82bd0ede0f062b381a5272a1be41339277033a1fb2104c04115c22d7c053820925362ea4549420980822b845af80a70d2230fc5498e170e0505360208ae10d461f745498339155d02c63488126814b02c405240d1808227cc3d08291051e03e407e81cf039a0c1a065c1d11315010602080d1018a082456f804101a21f341048add01a21f2c02080a7133a1f343e88097010608240a68407018a1f3c05f81e70f3e1e6c56a89d315b22b5c1eb83d30d8216140658dcb102e4eb416989b7049a3154183414d814e140c10484430ace53442e283c10959032e36089d301061e7c3cd840715ae20646e58585136e26ec4df93ad11be25cc69a824d1d2a2e6c3b38887132a0744438816501fa032c0a645c5909e159cab28154888729fc104c0a702af140c5f340d1814e01044ce850301a21a3434a81571ac208242218c1284131f643ee82088887029c020899d01a21a547a2868d18ee140c98081571ac2020c38a8e1720761f140f3879d0f36106c5ef89b917e6194432781a306ce364c132802b08861d842bc444384ea09c40ad80a70a0654fc25692f103261bb2104c0a70fbe1c040068527230d055e0538041133a332a068c041014e140c3e3404183ce010406880830faa00b43e587d302ae2a1c5448a812602082427884430a7238947df8a91017e442c32a444381a2020c3e581571529082653f815781a2020c3e987cb005a01040f3879d0f36055c1048ae916262c7c82b8b19074a02fc4538b1b08c21b0c3b38ad3130a1c142218bf30346259a1d2c8411af508260ab80a70412137406880830f9600b43ea804103ce0e9400b88410f86176434783b7192a068c13a8337191626a21d2c0d1010600b402085c50bda034404187cb00821f5401685c528321f4c3eb8097041202fc2e7815709ba079c61c8443019213441d246e18d86195641d88b48b8b079c06880830fa602fc3ea802d0f961f5c04b82090b9e137461185c516a62b8c221c041014e08240ab8ffd01a2020c1e893fd18721c1422186850cbe45ac9d590268b8b079c06880830fa602fc3ea802d0f961f5c04b82090b9e137461183a50b8a0b1c342840e8b8b1ec410484dd01a2020c2e28b450d0a55122e2c0d101061f4c05f87cb005a1f5402081e7107619542e288b50d0a14e43ab4655a53e1b0c34288108b9f13740f380a70f3e1e744ea8aed18ae2be45798d4715ea14e441d86c31442))) (q (q (ReplayFast.packedGroup 6 0x99c636893718060aac8b58b2f29462f745fd89b9012e0fe47c189cb1ef621bc533411d8f7203463198b26816301fc03d85c2814b04e4162826680e749448ab8b18806f531c01b404da9961902020c68307e5002e0208ae100e60134053804100162d643e68a9325360f4470b8fd1173e0d6c2b28b8080e70134053804100162d643e68a9325360f441048e17038e3f445cf805d06b615948c2864709663ef413180698c02180c119404d80822abc020800b16b21f4c5b387d9165a2cec2c287cd24ae1f6c564929b15260f44053879b1c2e071c7e88b9f00ba0d6c323819700c209c413a82cf05ca447c40d8171024a1af4430870b234208cc5a882a10099018652086bd0cba4032005c041014a029c034856700162bdc27f84ad095e2a4c1a5835500ea49dc570405586b601544b584b2801701045498041014a1f2c5b3807300162c743e88ac90f9e2cb4030870f07a60f5c1ea87e113e6029c24b87a101623fd473489b7019a236c4b98fdf01a21edc45f887310ea267c0e880f9052d03460308041014a1f3c59687cb16ce002c58e8ff5136e25cc039870f1cd20f5c1ea87d1159227cc0f3879b0d822e6c6e58480816301043cf81e700162c743e78b2d0f962d9c03985cf16a20e7405380690ace01843aa883315c21bfc2e287ed0d420854a66819c814b01040058b1d00c21e7c5b28a930f621b0c0588af7029a2b2408e87d5165a049c4198ae10fca1f9c05285950446328c5a840a580821f5459683d5101601cc034800b163a01843aa81e70f3e1e7405280d1155e0b640aa8c3904522d440649018814b010c1e983d500e6018402089f303ce029c24b879f0f3a238447188e51aae25dc4618159129a23f46f4875d1fbe1ac418388cb01f202920acc79d0e26073c35840a591c625dc4708d5700860f4c1eb83d500e601040058b1d00c227cc0f380a7092e1e843cf879d129a23f41a38de91aea1d7425d8fdf0d620c1c0e880a5008d049e02087d5165a0f5c1ea80610d8601cc034800b163a27cc0f387a10f3e1e6c0938b5115c2212c0ac81ef0a2615143f5851704460c1c0e6824d052a23844718c030406130c0c68802844701043ea8b2d00e601a40058b1d0f3604f46c6893711b603441678aaf1bd609c20f7c0410faa2cb4039800b163a1e7c3cd81ef0b2a03f46c6851f0417237c49b41ef83ce018402081590faa2cb41e983d513e607bc4a682a5054621ba0acc6c30f3a1c4c12581cf02b107be02087d5165a0f5403086c300d21d543fa89a511ba03440aac2cf15c2212c4058aaf05b21c1410d82571bd5049e020806100e6002c58e81e70e1a13440648aaf18722b8208ec041029a2b240588af72536002c58e80610eaa2d9c08e8b5114c20de4570411d814e01a43518041029a1f7c2ab851100c21d5496280b115ee01cc0058b1d0f3e2d9c694870f15922d943618a9303ce0f443cd8ae11b962abc08e916b07f2049c4dc8fff195e0b3c2bf949304e5049e6ab8c03176e253447b88e907b20c946ba411d80824a6c54983d1014e0994133819700ea39541c69309270e443a058c04125362a4c03480a709fe049a039c0690082002c58e80610eaa079c1e880a709ba01cc5a8870d01622b243e887d70fba2a4c94d92c516ce2cb4ab281111be6164c8c289b906b245840cc8bf30962068c5bb93a706ce2dca058c04109ba01a400580a71be6047459680b10f962a4c94d8127aaca192c02e83b4823b010405387cf16f64a6a058c041001637cc13d84dd00d21a8c05385110fbe159c7bb84ad01622a4a039c4dd00d2010400580a700e6159c7bb84ad152637cc058c64b06960b0c6ef807480e7010454981d7253501a600580610082029c039929b00d21c345a880b109ba472c93740b180821a8c030875500d201dc5b387d7159201cc5b287d51c3e2cb438984330d862cec637800b02d22c744f9879f0f3603c405882a30fea26ac4d28c0311ba363416c80d081e33a54793898881630c1c46b8d111b1901a6030804100e62d943618b3b18de002c0b489f30f3e1e7405887d50fae2cb470f8ac907aa0f4c51089a512a21fd415282a3023a276403488d681630184020807316ca1b0c59d8c6f001605a458e89f303ce1e743cd8b6714ca36fc4dc89b71376300c5f989731a6a1ac43b380b10fba03c456489d9170a07441bd40b180c201040398b650d862cec63781e700162c745b38a65137634d43b383fb13261e744db89730d6207bc46f8bfb02d21a8c4f9879f165a1f7c70f827b0fea147c08c82a680e701840208b3b18de002c0b48b1d13e6079c3cf87cf0fa21f2c5968ac916ce0f541eb83d30e1e3fd44db89bb11b6237c4b981131a6a3a547ef86ab1196091c48387670bae54c2005c0610082079c3cd800b15ee055459d8c6f00e61f3c3e58c71024e2d9c65786a7016101ce020800b15ee01840aa8b3b08c2082c03987550d46079c1e880a70f3a1e6c54982230c8a18fc314819721822854259804300ea2d8c72a8b5106ce1c34685422384160ccc030804116ca1b0c0058af702aa2cec2308c6f0c4612dc0f38a151d36355c4c28d8f19922f3c2198b670faa1f5c5968e1f15920f4c1114155841601cc02080a709e62a4cab291852ace0664295404582aa011466e8862841701040058af700c2079c053879b25362d1c54986c1024e) (ReplayFast.packedGroup 6 0x355c4b988cf145a29a4357891711d1084e543818d15aa4ff401682130bb22a8a109c18d15aa4ff434a8aeb01a22c940628b2f0f62055401690890fa62bfca608b2925f60d045168965171221fc4d68efd1d8505560688b252a8e19cc0aa8b2a831b03440b88b23031a551c1098b2a831b2b540c6866516560b0c0b88b2301a22c941148aff150e3fa47ce9143153236dc26e8b2715d61844a5d422982e240ec591418d858605c459180d1164a1d54114818d29462b543e68b290c262a1c7f48f9d207613742828aff1b6e52ec575422981061eec1a38b10831b05c4591818d045240ec56a418d81a22c9436986c1031a2cba114c22901062a1c1bc809705b20d1c16243798eaa026c56a42c5962236dc162434782e22c8c7f48ad4858b03445928aff15d613bc11480970106277c6948a6f165e1f3468d80af18da2b52161c229012e05c4591808301a22c944ef8ad505862cbc543925b20763fa47ce866d15fe2a645888db709ba2bac3dd82c51656528c3698d2914de0b6638e8dca858b0344592817116462b54543903b15fe0b0c54c8aeb06823e7426e8fe91b6e2c4492d866d165e1ec48a18b270c2231e4318890e85872b5415e8a86856f450c95a8a0084531f6c3e881711646034497d8a8715aa0aac81d8fe91f3a099c54c8db709ba02bc68d421381a22c9433f90ab15d505c6543817115a908262a6854f14ed05c604180d1164a05c43328b2f0f622cac41b8017164e1ee433986110412025c0178aff0b9a277ca8a885b21121f145758b111c42137402183711aa2123c53989a5121a22cc6608f35197e091c05094b2841305c45958ad5150e005c1558aa305b60fba0f3c8370f62481a0b8c08301a22c940b88b2f03762c9c0178aff13422bac0f387db15d6118404180d1164a05c459786d30f6220e4aa3802f15fe17344ef809704122c4471087bb1b7e058438d821314d6282450889511472223a111c839130626045fd8bd91422379c447421390720fdc6d6939e841311840688b250da61ec441c954713be13dc02184f104062fec709892d13963cd43d185330a9a21bc0b084ad06660ec44868d5717b226146f38cc90e362532101c4f10086118441c890f12a6260c1d78cc907ee3b7c1b384371d9228220f3c0d1164a1b4c41c95470eaa173459481271dd6184c4c18e13162105c60178aff010603445928ad510a21f3459486c10f8a13dc6a38dcf162100be55185cd092e00bc0b88b2f09da020c41b94c101a22c943da8ad503ce35e40e28aeb164e0d045438a0103163c344b28b8910fe26b424d81ef8bce1fca0f3cb2f010603445928b2b000e55ec0dd87c715d61a34593419b800e4a9a0b8ca870b9a0c3456a402f81a22c943da85cd01062c4471087bb005e2bac1a0867f02e2199441c9205031b1f34594417181a22c9426f84970b9a020c59794c1106e2204abd815582e22c9a017c08301a22c940178b2702aa2cbc0dd8b2b0d2a534a0aac5cd018a2b541dc8a86805f1a342e684970f8620cc01780c902aa03440ac886702e3005c54341599066020c42d8c310136265a017c08316221eec26f85cd1c42125c6db80d1164a1ed44ef802f126e300c5ee8bfb12aa26e4717854b02aa2cbca609135039628943f9415597a62b520a6d0951212358a072c4f7212a27ac2bc40d19546034456a884510b6053407d80e515d6055457f885d16462cac4288b2f1066001c67b8b2721961f6c594415581a22b544288b2f108a020c42d8833150e05540ac87b9164e2a8c0038cf682b3034456a885d1646211404181590b1e16340a68aff150e05546418aeb09d6216c5958461012e2144a6080a7165e20cc4ef868102c2295c447894d135626b44d788f710f234d469185e502e20fdc0b388ce82e334d427584610db23b4c19e840d179e0f720b0cedf13663dea0acc14d15fe034456a885d16462a1c0aa8c8315d613ac42894c1014e216c5958b2f108a020c4198cbb12aa254c43c8bfb0fe60a845518267015e001c24e8cf70f4a39bc593415581a22b540a6884510b6026c072c0d115aa211442e8e21162221440a694c115fe2c8c42d8b2b165e20cc575902519761a14072414d829a1f6c0aa8a86829b034456a885d1646216c4288845133a2cbc0a68685204a2c9c3368aeb010620cc5948cab024d05560688ad510ba2c8c42d8851108a2674597814d0d0a40943df86b50182020c59387b915d62cac4198aa3173e13543ef805d0dde0d6c06d8647212a065c299841315f601842bf827105c64a420a6c0d115aa214442d884510ba26745758b2316562cbc04187c709ee2c445438eeb17de2ca2020c68f0b72004c726899900821f7c0a6804d0362527c58791ab205d05360098e4d1332066c109820d029a0bbc55f414d8d1e05845878d9681a3034456a4125931606aa068c633164e049457580d1005a2c8c3e98b29110a1f2c3e28b2b165e20ec86586c315fe251c27b8b10824f2ca45918b2b123e02fc34086c319910496068811d8d264ff2068c0d1110a2caa068c633164e020c4ef87550cee047457580d10f8a40ec5f884dd16462c447108371144e123c486411d979203ea068cb2d01a22bac5968083023a2a1c3e187c51f7e049449e8aa2824b020c7df8b2b0e2a015c57f84ef0c92029c4ef8db716220dc45518e0b215a443c064936b098a)) (q (ReplayFast.packedGroup 6 0x14c46c48273099e3cbc72b8059025a511224dc4ef1aee127a0b8cae31fd22d841628af90d0203dc5b48b3d25264e6c79b908f16a62fd40b890950a662bec2aa857f086d05c61998637018617a40b8444382e21a042f48df715f5103627b9565230a30ac1a99170858b03dc16284fd041e2b8a162c0f7058a2b8c7df89a101f50b1607b8b69163e1eec3498ae30f863efc9ee820f106626744e18b3d246a13740538123161a205c16289b9137a333469185c8841f305c10742c5933a530207bd4770f862ac407b868d0d2a1a4c571884504fa092e4c687d305ce00b416240f7805a2cf43ea80d115f203dc1259419163e1234272840d0cda1a3c3448b4916a650840d18ab10e0a2b8a070c38d01c1103665980f68497092c571438b84e62fc464f94f2860f210439a8c211062132c634424b81ee21041258b530d1230846318c690e6a39cc2658830849703dc84480f71f7e1f5401694c115f203dc42086790fa62d6c30c86490b7a2a540c584c9156103de57c802d167a1f54068838b09e22d2407b8ae3108a092c3e9929f17e253045868487131d092e1c58b4901ee18445b08af90cf600b43ea80d128322c7c24688ad212d03de2068b5301ee2be41c58ae304961f4c5ad424b808621140168b3d0faa034429b853b16c22d2433d939b13ee1a8c36080bf060e2e6c4ba89731aae25844c187450e8e110c3b5806f163e0934125849a860f2d243608043108a00b459e87d501a214dc29d867b13ee0c1c5ed897512e6355c4b089830e8a1d1c221876b00de2c7c126821d093704f45348a76860f126c3608845005a2cf43ea80d10a6e14ec299867b13ee002c1eb83d50a2e14542548c1b13060c1c3b544a98d82184c4fb8a2d0c5a2a54199818b02ee009c3eb9095012e2c7c0e7825f100621a4446449b8d8221140168b3d0faa034429d867b13ee34d44bb876b17362f6c183ca95048a093410e8307027a2ac4173936f062d10365a980f716c22be41c58b490cf600b459e87d3017e4a7c2068d3519923c2c9fe896115621974382440d96a603dc0168b3d15f213c41c5939b0faa255c5718845081a1d143a38e73088650642ee816308df0c5c7cd831288871d1c7488c9d0cb63f22206c96116a503de5b08af907162d2433d802d167a13c49cd87d5014e530458680f7233253f21f9c6bf156d0e2e5718b6115f200b459e87d501a22a549fe838b1ac22d4c8318b1f127a2ac21c5c68527fa2b8a0a5c6f52809031e02f916b2b3d02361f9814b011a031c710801f06f71a143e380fb0a0d0b0e00f868527f5031e2f688450faa02340a587c30c6619b434980c6811b11bc1bd814b081a1b0c05f83f3014e17b416187e10e02023404187d5108a03446f085731c4e29646908613135626b46b6887912ee1abc1e886fd0f8a1f0c26e866d23b22944899862d066602bc229818b084614ba0a5c3f30716202c710814b003d0e2e2f68fbf07e6020c3ea8e270bda0b0c237837b038a0e2c6f080d11db6029c3f08a59085226ac6b6887926861bf40c58bc318fe09a434a84dd015e4aaa1f9c46f0bda0fcc7df833e87e71bf423785ed0fc215fc1f98e21010602344ce83998fba10dc3e3940b1c2e559c2218075094e12a431493451b8a14c4047926b00fa01ec9848399036a1d3a221c26704d2424c46244378d0a1f74006408d88de02321f9c46f06f6103436180bf0bda0b0c3ea8d6127fa0344281866d018e1a1452c87b108860fcc4ba89ab086d0fce6b681c121bd031e068846f06f6103436180bf05860e2c30c83f300161abc4ba897317e6260c624876706f2031a1f9c6c305860fcc5f9849b14c2315a24dcb131dfe2ba2046c08d240111be3e985d28297005c37e408d9016388404687dd012d023620681bb2466202c33e837b0c2602fc36987b105861f8413d84b12606052c2378921048a260c4db90e71f3202347ff899f059e23dc13882730362409c24d81d528e2121475644b1881a06ec919880b0cfa02fc1bd86d305861f843dd89db1626265c2c7892103e2260c71e8bcf13424f020a5c40d037648cc405867d06f6184c05f86d30f620b0c3f0930305b20a0423789211f8e3ffc1228983059e052c8738f9904e209cc01181b1123a26a481380af09360754a3893c11cd63f9a24dc31b0586103487385ed1016388428889a1221e4f040a88ea3061e0f641508b9689030d045f18ece88df1034161837b017e1da4490898288871ec40688755115a1da44c18bfb12e610de3f78513173110364c38b3887e71b0c4ba89ab1722144c3f743dd96260c7458d43b5a21e4daa1c5cb3506f22c5a1bdcb3716320de62c4858101061f5406842c38bda05a441987c302d20b0c3f092931c421a243478123068f1f6419f42c382d220cc2bf82c310620d1c7e3933327f90d1e0b488330afe0b0c41887d31f8e0b169fe85d904e209cc3a692f485870b9c7e3422995da515459a4213871636e20aacd55071216ecaaf4127870e11bc1e6410d8d161cd4086919c81a3063406887cb165d034606887d30319034656a8213017e2ca459580d1164a1b4c0c6802d123e0554591812719a626ac4d68d6d1a6a1b2c86f4127831a1f5c04b8d61108a03445928b290c26084c05f8b2b0da600b448f87b102aa2c8c4ef8d4717e211840938043162236bc899898513060a94151854d1ada) (q (ReplayFast.packedGroup 6 0x1f3c5678097005a213c062818d14fe1f3456e840915b2090c5e6928b15a213bc01680830f8a1f0c27d8e9f0b9e2b4a1e9c6af0d620f541eb83d3039e07440e68443117224ac223886f0a825402223c99f129a1664468444384be0a1c43688210b322532216cb9511721abc358825d06cb0f5c1e9836488131f3456e80c5017e00b40c689d315be2b3c04186230cf61b04309840925162b44a3d84ef1fce257405980b7172a20fc5cd83d707a607441b2c1cd152d04de061884f2085030e09b80c30d2a10b20ecc7dd03aa265a07bc7bb126e300c5ee89b9196a127419d8a4a818703dc09b80c303aa2a520cfc70b0cc505c64db88df137221e42a0849d022e147a09bca9515f2030c07b819f031a05c45a48443002e0d946af813703162ac4223844302e2005c63a864915f2030c58684ef0d4603dc0cf818d090e46640538b4916d227dc58f81d91ffa26a40ce87db015e098c0f68059012e127c24d94bb214e24ac49883690c2e025446c8b8910e2283c48d8d64826f2ac42218171002e31d407b8b4901862be40cf818d06ca2d8458684ef090e46640538b6904ca09a497090e3015e04dc9e481b304e6127c24d82cf125624c41b38bd918ca3e1474d8b1f03b21eec8a4875d1041110e07b819f031a2da457c80c3161a13bc5a98ab1014e05c45a486712332121c3088631126e34f458f8a010316110c2de4447952a111c565819f15620ce4571444781ee067c13d87de8887357ca60419f952a110c6af80c302462ac400b8b6102e22c348cc8af9014e2d2458f819f09c23ff44d480af093e24c45c48a5d0dd5110e0618123002e03dc0b88b6925261f64901436596c24a4c5868b3d298212c46288d7c81872ac40618365256a2cf21b2c0c306ca137427890cf15f10d962e6844316a603dc84780c302e22d245b489f706ca4d4c63f8bc32a2a13dc3368af924762c7c91a8043091e243465f8455088e24ec5c7876303463d3454a827508b34004813444781ee2da44fb8b1f08862d4c8478171169212fc52184c7092203240678273119a0b3c4f687d925bd0d960618365163e13dc223436582e22d242218b530c2203dc8478b6913ee12dc2c484590a062be491d86711aa2010c247890d197e02844dc8c2f059e09cc06484c712762e3c1b2876288b3030c223cc7f15c5110e0618689085b2f0c571424f885a223c99c40c381ee030c4198faf2525030e57180f702e2030c1278ab1152a0a76015829d02de13dc26a80db26de110c269844705c62b0c8d387412609111e27b80db0886134c70b8fed1ae601bc06c8ddd069e499c8b5805f041a0c3a221d1a31dae09c214ec8f32a41093e127903b15c5093e57180f7246a2c7c5b4824f00ee1f6406180f716d22c7c91a824f00ee2d8438d871d0e162cf427387bb02e22d244fb818d0b822ac44d08af927360a74521800f06ce032467a8c31132e26a49848075058b0fb48c4931c853b19f449d8c031a6a255450c86d71ec5093e5b08171169219f459e80f716d21eec06189f713422be49cd81fb102e2d845a4867d167a26ec69a8cc90fb24a7a0fdc4e7031a0444246824f1a5226f4126845881872d840b88b4901ee2da44fb8b531386184433780c3031a2b8c0fd8b1f206a148c4dc81a9034e2fcc9968bcb2076200c59e84e71cd107ee571903b01ee2da40b881fb2afa140c571802b01862d245b08b531386423c59e937113722fcc6968da106ce2ac40d18bbb09a61f148a880db201e171c2208d93140e282c133927701b107ee07b80c316a6423c5b0817116d20e747c5816f167a4e6c20d844281871f6407b8b6902e207ecabe87010a061f1c06187dd095a149c00641fb82e22d245b08b530cde184407b89c3073a07ec7c9816f0daa2c7c19984e9170507ee1ce8b5302e203dc2e68cbd097505c65718171058a03dc0fd8b5309960a7481d8b0c853b07ec07b925b0d1e270c1628af916a619e40b8923b053a2da40ec8b1f0f764ef449d8c03171e26e44108657059e068c1388ab083f707ec55843b192aa25446018bd9158a313c08841fb8d0a0a743e18fbf1066217407b818d16c20b1457c8681167a1a143e384dd273603dc5b48171163e1eec283804303f612942238333076224345ec8bbf0022406c00744478d0a2adc2598fd10182111a252c685094a129c55b909304ce111a14ec171163e0b1457c80f716d20a741618b3d095213449cd87d903f72d8434084e516b629946e789b903f6323a268c4d11ba22d4a268c29d058605c416280f709973efc25dcb1f15f22cf4272911b16c112a60b88b1f058a2be459e84e501ee1a3c3428b6122362d4a161ce9317ed0a76091868524b60b14161817182e23efc5714171858a2be45b081711abe0a7459e80f7161a2da48478b53024653042aa8e6e853b2d841628af90d0205c45868d5f167a13ac9cd80f72526010c14e8d3518ca471c1d883670666395c55b870b22bd0a765b081711abe2b8c34280f725260b1457c895709621f74558917f0fb20a74a27853309510a764ab80f7058a2be45b081711abe4a4c258829d0fba26ec4988ae30d0a2c3459e84eb014e2da48bf87d916b6513c7ff84a90f4a0ea4860894a89632cf458694c10aaa32ea14ec2cf02e2357c57186850fba2ac43ec944f09520ea48608ab7083a2a548b5829c89531a143e387d92932) (ReplayFast.packedGroup 6 0x6d401787dd012e048c04188370f66014c00b804e80a7125c0e18089023a06d401787d902461a1404188370a921ecc3f08053156e323c3a889ad1a6a2a745568bcf1555014e08e81b5005e1ecc3ee8097010620dc027811d0106014c2c6808d0afe125c0e18089036a00bc3ec81230d0a1f84a2787b30fba025c66f8911288200c41c8853126ce01bc10d8aad139a2a745558bab04462f3a029c4970386022408e81b5005e1f6405f87b302461a149568083106e1f842a48c351a0626e44db82a110f22fec976892d191e099c1998052836b02240e1811d010620dc24b8549090e06d41d38685255a42ea1d3c11d0a92020c3d981b5136e2fec4968585090e237c28e83ff106e1fcc100851f023226f469189b917e6022431183e9096200a418f805112060d142758cbb074234745a78943074e1d22258c1b5137221e408e84870386125c2a487b309610fa60da89b910f226dc2438089038604742a487b3092e12c4347854901061ecc5fd8c61125906d608e80830b0a121c04481c3106e15243d983e9036a131c24c833309962f1c7df92a8899745d404144c7892e4ab20dac11d038602241f48487092e15243d981b50d7e2adc19984b1a55a12620dac083106e15243d98dc9135e348c041858503690fa60418585090e20dc2a487b312562f7443c88d912a626ac49687f3031a331c0daca9d197612c20c6c2010a3e046428e83ff1036205c1158765028a1a9c21980970fb64ae2044c1c3023a020c41b85490f66022406884870b0a063494489cd153a2a9c55483e909d618446998671125621e46cf8d510dba1b7c5ec88d910de206c115851f028a25320c6c11d010602240688a9b038615243d9818d036a26ac43c83e9953a35f455341b590b61a2441b892d08521afc3978fb50f1e32e478f81b5030e1af20c6c18d0106161441b87b30a9226ac4d788791a46326c1f440658a921ecc4dc89b7137a21e45fd8d2307d232ec03244bb817e33fc2144089838604740418837092e15240918aa714f6005c0448aac89635394556449195de279465d857083872a6c0e18dab092e1f8407d852c83874cc4248811d010620dc3f08497011a369ca7281c303aa12963ed899689232a6c24b84119f7e03ea207c1d514fd070e08e88370a921ecc24b81c2831b1044556411d951204740c684970fc2075408e84910d26103a248c18d023a125c3f084910d1a3e4c5448aa515ae126e61c87310e0912460c687e10922103c7c944919512063459c8b330da6125c2488de1023a1f1c27e8aa509ba1ecc7fe85a10fde26ac43c94bd20cd124608e9331031a1f843ea92930106125c0ec811c831b2b5c6d5811d892e124459c849b28f20634248811d01a2125c24d94790fc21f645e08b370f4a1ea43ea929301062ce4a318aed0f662ccc5bc922719ce48144b2803f0afe24545b884d28937047406887d909222ce424d8b330da62bb433d8497023a03443f087d525262a24a3187b3166e1acc913449b892e047406884910246126c59c411d89222ce456b8497090e14fc08e8b3f1ac2141c3e9818d244e2f848e6449195ae2a2424b946315da278c3d987551f7e216c63f801716662de42bb850702462cd40688de10c22010c24391cd134e263c49589310316063c36e8ac118ca18d4264900b0fa6407404b892325120b2208ecad7106a14fc2438497151204744d588790922473424dccf70a0e06362528aa4823b20d429f87b30fde1b4c59986bf0fe60a8440584870a221d5457684971782047402b868519ee2adc2838007066651041338367015e126a08ec4b1167e04740c68a888963125c3aa880b01f61246576849702460344a318490894b125c3aa84a515ae12a634285a127fa33dc00387d90af912963aa8ad7094a20cc3e287c3127a2a22252c49702462c8c576946309222cfc2528a88831b125c3ea8de1108a35840c68506894b0cb43828ad68923121c29f8d6716662cd4288875510160b34589849115120fc455280070f8d124659a87b90eaa3a9429f89e3092e029c4d589b9220a401c6908eb51f6e206436d8b3709031c64223c2a5048d10b64dc89bb10f22fcc69a84099eb63d04527408b8a7e10243aa8f5f092e518c24385110fc216142168af108c232ec021895512a6355c04583ae885b161429f8487092e029c38a87b9102e26e44db89bb10f22fcc5fd88df1a6a126424e8f5b1d6a3d040598a5e8813278c4f489d50b0a1ee457d418d8f861d543e2893d0c661f4c3aa8693031a0d7e96989ac831b125c053874a826f030c3e880c3109e314c0618137081210b4223802d0f9e06341af848d15090d7e0618137081210b4223802d0f9e1f3442780c517ce1f0c26e8481150a1a140c680830b260d7a240c0c3026e2a2c223c02d0f9e06343e68083109e031481d8f9d24b63fa426e866d1b6e12045778b1516862a9c2e787ed088e2d02240cf9d109e031441485fb02da2ffc37f442d8f9e1f340628623085a40ec7ce925b1fd2029c26e866d1b6e12443f68c6d153e2a747f1818b015e1202248cfe924b63e74311884f018a1fb434d844790523ff42fd95610dfd110e3118ae91d8a52ec57e442d909e3ebc04b8a83150200b43e7818d018a1f3405f80831fd2188c63a8a850f7613bc24380a70c4627245478ef721aa256c4c88fe712ba097c05b842c8813)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1524027808d0112358439f9007135e348c075cadf1976266c56740d58112001c6b08adf01aa1f4c6a640d5800e1f54068804f011a121c08e85490112358439f9007134a236428f87b31172028c28e89ab1ada29fc3e3866d01aa137c58b89db162a0f743698d531cee06440c7831f145e098206ac4870a921cfc80389ab10f21ecc24e80af011609a2044c0d5000d013e0038089009e035642087c4809f001c0448d61009e1f54068811d092e29fc500808b83162b7c56c831d15b502260278007023a13f40448833108221142a48adf15b23e1c5674089809e09f40038089099a20bc1394089800e013c04492d105e60e2c53f4089809e13f400387d3023a15243d98497010a1cec14d8a7f0992062ca07827529e617dc1174085972601bc81780db036e136c00e8394809f320c00387d3005e02fc00387d501a204743d98f5f009e2d3c5788b4d00a71b0c77f404f823a125c0178007009e4ff46b0893d152220ec8bc404fa0662b7a017c3a5000f021408e85490106014c003802f009e29fa042c11d0a92020c0298007005e013c3dc801715b5013e3dc87a50f46125c63f8bc31f7e137433686950d122d045788341134e1e0c546402f800e04740418837092e15243d9802f17863efc344812301a2121c2c28085009e025c03289a50fb610a2042c11d0106125c0038053005e2f0c344812301a21614243869518fe137442d8fbf106e1f842a487b30eda177c0b189cf010a503c13882cf103626e44db817110f22fec46f8c5b093224b43f9851d2a5a0ff431282010921021608e8083092e001c0298bc30d12048c06885850d2a216c41b87e104ca09a426482a1015e401c96c89aa805f001c08e8083106e1ecc24b8089005e048c3ee8017010902264e980070eaa047404188370a921ecc2438585011602245ec88d91036205c1158de70a3a147c21980ff0512253445c86ad064e25f430e886c8113047404188370fc215243d98088811704740418585090e20dc3f085490f660194044c92b134a1fcc1508a7f04ce02bc24e84dd09d65164567406597b2236440d88170456147428f814508662322003c11d010620dc0448007136e022c5fd8a911b321f6c5474007823a001c046808900ca020c90e88371dea205a048c7e12179022e003806501064874044811d106e1ecc042c04f012d0196003849706f60194167811d0a92020c41b8053000e02243f087b3132e0b6c56f8085134a2f646178ad280cb125c08e8083106e014c00380890fc2022c342868d132e39ac3ee80d100ca30c40648091017e39a4756409181161f84003811d010620dc04486850949019608e8083106e1a343428007011a125c3f085490112265c3ee80d100ca36dc73587b315be03ac042858b102e26bc69185f08117125c08e8549010620dc003808d0fc21ecc04588670f822dac28380fb15be02144d589af1a46177c56987bb1999022e02987e1092e04740418837000e022413881b103661f1c26e87c3011603ec0ec815901a20324048803d070603543314091812203563858e691509022e24b800727f50226003811d010620dc3f084970a921ecc0ea8e6b011226e44db887917f624b43f982a104ce02bc24e92d50fb24c32044c007092e1f840ea808900a6023408e8083106e152406a808a81d7020c41b87e1092e15243d987a50f76162c5748cbb12aa254c43c8bfb093224b419983f281ab39ac7fe850719ee53cc13982cf185e206c3d2858a8117020c61b881b1ffa141c1678cf729e609ca044c053000e023408e8083106e1f8424b85490f66048c90e80d103aa39ac045808915ea2d3c58d80d501d61962045c4970246023408e8083106e1f842a487b3137226dc96c8bfb03dd022690e8dc1102e0b3c38a827315e22c5c06485a91975001e029811d010620dc24b80890116048c3f081d5000e1f1c3e2869b10ce015c50081990c7218ec42181c99856382c3e387db0426469c2e3827109a6070e4e280608117014c044811d010620dc3f084970a921ecc99894630116070c068800704461f14032876d10ce176ca8482cf0606206c40e8267186e1d6405795728387014c24b933128c6047404188370a921ecc3ec80bf020610a425d8c75158226b44d78c370caa34d46918e3313aa2bcc19481f08117014c24b933128c6022408e8083106e15243d98585005e1f6408184291356070c43c87a50115070e56080bf00a6047404188370a921ecc24b864d18b1040e2be8222811721dc24b87d9017e1f7404b858f0b1a161441b85490f66126424e8333015e099c15090fd134a2f6446e808b10320b3c13982711fda036c649944901b1022e3d38813051e0a4408b8099020622c42518889039e07245798d15119d0226029811d010620dc2a484970fc2022c4d78d2303864cc404487dd012e043c2548a7e8113022404141c3811626945ec811d010620dc24b812301a22a442c28a8d0f72343a045c08b00a604740418837092e15240e1800700e2088e3f084a90911070e3d987d925d9022e3f08497011603ec85e408b892e048c068811d010620dc0458af5023a020c24b812301a216142a48a91036b2a343dc8e6e81130344548858519762a02029c11d010620dc2a487b3038606d401787d900a62a740448c37017e2eac7d64089892e04740da802f29ca048a029c497023a) (ReplayFast.packedGroup 6 0x4f22183cac1023a013c24b8d6d276a062c87142eb83862b6429f848704d2013c5678adf0522359a13ecad304d22b7c242811d1536070c134804f092e09f4167827104e6032417580d1024606c456c87d9159e31d456e89a90da61384309853c85d7001c01680830f76013c3d9859305d613844ea814315dd0bae003802d01062934183893684fb070c56c8007005a020c3dd86d305d603440e1804f04d231d43ec827c85d71b9c008427d823a09a4003802d01060b2c40c89b712422b720e1ca9b023a0bac3f0849704d2001c01681c30d0a33dca1389490bf20c740688db715a6001c01680830f7609f218ec6850fba1f649e6944f0a6109f667b84dd0d0a001c01680830a7e0c1c2c990bb126e206c80d8a4c838709a456f84970246034429f811d009e09a450081991ebe015c003802d01061ecc5678adb13a63b2c13e87b909f61f1c21686391032205c74482cf0afe2b7413884d30fb6070a183c11d17ba2fec21e42eb823a125c003802d01061f0c342812301a22a6c3e2805709ba13ec70590ad221e03249b582670542401c174c9ab1806500a148c4ef159d09a600388591af6125c08e80072286048c068853f090e2164027802d01060ba418387c318fe3fa426e9209063a09a435f8ac1052225144d589b9200e0a841758267063e4a82175c05d04a61c8417582cf1a864a1a18fc2a110b200b404187db2792025c0b681390eca0c642bf878d1fc10c768a1831c860f0ba4003811d2286125c18384fb15360c7615b940f04ea3d34a794307a5d2001a174c00710b2450c24b812301a214fc01680830f6601ec174870b0e6608fc120842904e226949448bd9102e04442bf8aa109f623c47f4877b27950ba603d807f092e047400391430246034442c804f05d231fc7f4825109ba0bac3ca86bf04d20adc98480df2ac10bae3018477127d0ba6003885918a601ec03f811d092e2a6c89180df29e50a46068853f090e013c3d988790932360455342698a7e121c3d991052ae626ac6b6887909322a9c19d8343068202cc05b8a1715e107be09c860e823b07bc068853f090e09a40038755023a013c2e687b313922a2c54083410cfe13bc0218499126221e463289ab1d3610a48829007080a1b7c805892510de0a9438c41ef84d2001c42c849703dd0a3e1a08d7e84d30474003802d01061f8413487dd012e043c4cb4269809e2a0427780d1023a14fc2438a8b1ace2a420f7cceb0245063629f8487000e00b404187b3128a26ac4dc818d0fdd047608e80d1009e001c016808303de1a14347826915022a145488e41151909f65678ad31c822b6a134d2c9000d07be003925b14fd04760038497024629fc071c68524b5013e00385051336001c01684970fc242ac0ea804f10ba00b482290bc809f001c01687e1092e42ac207402f8b26050a003c04f005e2ab400387d3009e2aac01781ef023a20ec071804f06be36620f7c1ef009e001c27e8ca6804b00a401284a084c3109c219913283df07bc0038d6109ba4ff408e87d501a2013c071802f155a47bc24b85070d262a843d9875b154d076624b91f50bb62b4c2298c471e6500be003802f0d2a0982017c0070fa6001c071804f0faa00bc6a68ac10645038e0ec8007092e038c0f74261a7fa07ba0ecc261000e013c0f7827d108a125c13487c303b21d143a3865b193a01bc17584db21c6054482d831683b33584422802b03b20a3c1488c9d0b7e0ba4335936f20510a46422883109b60bac90f428f87220e3c9429191106109f639a830705d60ba44178c69232603748c64269809e29ea130c007138e07ba117cacf179a014c56e41ef809e2a6a0ecc68d1d9a13f41c488411c39035634280bf085236b441d866d0d0a03520a3c9a50c26288206acac1286d013e027800701aa088c0ec81ef028e21144184223a36632720f7c497000e013c06a817114fd07663a2874700de466c8dd4171a2ce32740b88b930e8a051a0b8c27304e20cb4a834147972604361c880fb9586136a06ac04f000e04742a487b3092e038c06a8147021a03ea0a3c0e30fc250f460a40d5892e001c02780e30fc2035460a810d802e29fa06ac497000e013c06a80e39ac2141c34693fc81ab04742a4849723ea02344d78d230bb6114c027800701aa2b7c42086891a3e043428340d5823a15244d78d23092e47d40468ad30bb6114c2ef80070faa034424387b3135621e424e84990666300c027846101c6201c5674089804e18b2027c007023a15243d98497009e023404484dd01aa141c1258147106607640b88089028e001c4208833009e125c283824b023a15243d993de82e3051c419804f000e1f54068849702e2015c0f790070542099c8568e0b076907be0448147000e20cc02784970a0e092c06a84dd011a04742a487b303b326ac4d78d230bbe333456941718112001c02784970a0e092c53f4159a1d612620a3c007009e125c0448507049604742a487b30f8619b4349869514fe1cfc500808b03161f4c0a340eb97f603aa0a2c5491076258c65d40eb8fee1f4c56040d5800e022402784970a0e092c0754089809e001c6b0808901aa03ae44f8ad28113001c0278d61011204740758a7f01170a843ea80d101160992075c0071ac21cfc046811d0a921ecc0a2895301d5051639f8bfb01f71f4c93f40d581aa001c3ea80d1023a)) (q (ReplayFast.packedGroup 6 0x80c54f8007156204dc42887cf154a2a8c1758ecd0f962a7455994df2a3e18cc55342eb84062a7c003813715622a6c8b1929c8407268454e8a7b15365394556903b154a080c55082eb15622f4c3e6868515563f8c3e58dcf15650baea728aad1536080c550903b1f8e2a9423084f10d02010c4e682eb0d0a502c9fe82a91566369c1b383af121a31946ab8bd92172255c4c2822b07ee2822175c7e129ca2ab454d8203154240ec5528aa718261b4c17587d3156636743ec80d085d72ab455386d30fc2304c3408aab017e3bac77f82ea840740ec5528681139a13dc79b8d6117ce2a9c6098ab315621b4c6ce820301a224843ec8aaa85d74fdc06841cb92aa26ac4dc8d9f0bb61fbc3f981cb080a2892165c2cb0a8614fc4eb886e8597277c57f855110dd0ade047829e84fb13e41c4868b19e255ac06c84d684d31e7400586ae835f1374602418d8d220d6427f84791ec9047623b8471234e1c82049d2371b29018e4b489b71f99013e5e28ac4804b00b404184dd09f634f457e4007835e001c08e8a7e800f09a40d78007005a020c0128835009e173424b827d00c6121492c8ae9190e2a148a1818c80c7001c13e84dd04d2024c0d78ac1005a020c01288351066013c3d982b701a214fc16582eb24b619b40318a9d15722a9a031c1af0126001c0168083004a20d45ab801700c50bae3d98a8115162a3c33f8ab88597034429f8269012606bc5608007005a020c0128835009e125c92d82cb15221a2489c42cb800e024c01687e110850ade24b8123056e496c675866d15ea2d145488b570682184c7fe8da4856f125c0919143155909f67ce800684d33fa400341af800e00944198c53000e00b40418025106606bc6bd9294835f09a47df8497024652ac003802d004a013ca009223035d09a60718006835f001c0168083004a20d40498b57009e125c09193a11ebe488434b80d08127001c0168083004a20d402787b30d46024c31187d901a2121c29f81af103e09a4911827d1f7e2bd44f793a11ebe500402192210b2634f4247887d0bde24dc49d890d01660cf419a88df171e147444b8ba307b60a46438891a84fb013c003802504d2488c0498623005a020c41a81af103e1f64068853f0f664a545678ad315b62f1c2c98371066617ba134c093004a001c016808309f63fa45da9294835f024c01288330c65024e3518007005a020c0128835009e125c2e687b3012604747ce8fe924b61374336806322862bd461b8b450fb2500492c834101a206bc2c991d90bde24ac498836906da2364632851d1d360fec23383da80c7001c08e8fe91f3a013c01680830b9a1ecc24b81232412034429f806315de2d046438d130cb22a9c05789a90387156c7a64063892e048c068853f000e04747f494ab005a496c027869b0cda3e7426e80830b9a06344ea8af1190a070c4ae896502f621fc03141c38c2214fc3d987e1116639dc0bd892b2556126405780b3016e291c0ba89a882f7164c3088bb3177e2364247916d265a2edc28e837502f5063624b812301a214fc0038fe929563e7426e804f0f660d048ec892b12622efc5c4818d01a200b40418b171c5229349ba80c905fa0ada0c6c341000e3fa4012802d01061ecc4078f0d03160adc550411d800e00940168083009e1f8424b9295159e2b641489143068219fc0918adb251652fc30889a703160adc54d4093800e00b4041804f004a20d45488093151a2a0453f8a8b101e3fa45424093804a20cc675402584d2013c003802d01061ecc24b81c310ba3fa492d92230cda09f43198123241203446db853f012626ac4d689a510f2300c5f98d3517b2009408e8593149a004480d9374823b2c6c58b8ae90e2a1022049c497023a070c003885d04fa18cc09180d10a7e00b40418fe904d2013c904925b0cda1ecc8039105054208041328199046605b402f83f901262c6c58b8ae913b6348438a842d1f6e2c64240881881270a8424b811d000e070c7f4885d04fa18cc09180d1005a482402792230106164c0c688790126294213ec007023a070c92d8fe904d2125c01680830f6609f44f28b45162a38e424282eb02461f747fd87d9012e0b2c5a18aa708563ff4a848b75012a0b3c40c89b705022fec310861f131628f2175c11d000e3fa458a848504d22d140278aef13ca1f8424b802d01061ecc0688d1314060b345a082eb128a26ac4dc8fa70a3a401c008827f147d0bae0688b15090a488c43c92ab112a2a9a13ec007023a070c92d866d009e3fa49118269092e00b404187b304fa03446db853f05d602fc3518307135621e401291d906822bd457487bb005d0c1e29f92230f66401c88282a10da62bd461b8b1b068252ec2c984990c2203dc4958a7512f90bae29f84971b6e1ecc17591050da62bd458d8341170e0442175c9ab134a21e45ec91d902224fca13ec1c304d2001c01680830fb20b2c24b811d000e048c92d8ffb0cda09a402787e115821c0413e8d6d276a062c132916b05d610ac1f0846b264d0bae5568aab14ba2a7213ec497023a001c091925b0cda013c7f4922304d200b404187b3135626e496582a104fa2aac54e9247114509f6a8482cf10321e943dd8442838709a408e804f092e001c3d981c304fa13ec17580d10246307c2d284d3283631d43ec838f15b20c1c4d592cb05422a6c06c82672302) (ReplayFast.packedGroup 6 0x20c952804101a201943ed81290452161404182b30f722d0411d8b4c8567034404187e1254a2b040dc89b7102e490411d8adc83732fec46f81b88477034429c87e101064a944b689a517b2370c56d42299a9a2b045998b37166a19cc176412995821f8404192a501a217b409489b9136e2fcc5fd88df03723b948928228837314e46e481498f3e002c28e41298bda482456087e101064a94068881710363b9485982cf0a7224b413989ab0192300c892812909e2500a056c7db0fc2086404192a50082034403280ad133a3d7c56b80bd169e2d3412d8af0817b1f8404192a502e61f8404192a501a22b5c2c287b9065d02b6032868f17ea0194347804114fe502c8568c8b04ce0ad43ba404184321f84068808300ca0acc0a686850fb60bdc9528339002e0efc0dc81b10b460d4c02086bf0dee1c0c05e8109151202b429c8cfd0192052426e823b05420ba43fa43398fc2460a17bc065029a1f6c04181c518620bdc79b8cf7242e032426e8e6916262c6c58c8ae917d2096a159c21901a2019419c82b3077207144d087db05ee2a2463a9217229a020c29c8585097630dc77f8a80877f1a245fa8064877329fc159c33904321f840418065002e268490b831d10ce1f145f88ef909ba17b43ed82f90566032413982cf103a26dc4dd8d3525fa248497542b38772034210cc06520760acc53f80650a02086489394e322ee03048c2421980ba0862159c06520762b6403280d1256a0aca176ce1300c50ace032903b0fb60efc31185010fc2020c60a84c1217a0f2c3e389410d3634dc3258d3b056601bc17683ee877f188c81d85010fc2020c6de8c151c360efc56983cb817e188c56087b10b261eec08884bb137226dc2998d6d17f612b43f8833305423c6c95e43bf9b7a4cc40b743398fb62b02032c7db00c9066e4d287f282e7066c06140658fae1f440618173077e020c0038b070fba0344053827b15a23fa48a88339298247dc0d183cb00ca1e946ec8b0917860714336916116090f2e06180072662320c6bc83bc80cb001c5808b07014e2b9c0328b090d863672032c00715a201940e292ba877f001cad08ba482e7020c3e880c3000e2c1c3ee80d104f636dc57e83cb02e620d45688b0917863e749dc866d0d12137457385cf160905ce13d87dd0fa2030c003808306c236dc06883bf15060ce40b943bf800e38f41df80828797030c0038e3d01060d846db80d129822e941dfc90500cb001c053806515a226947df842883b3076456943b99cd22b4a0cfc367033d013e0278010876b068c8b041d98a6a125c8fa80a70f7604444dc89bd10f2300c6918cb5066607621d7c0c515210e9e13a855b21590e2e43790da86f7117c7a3436d832e0efc132863522d10d7e139830f01b64dba120cbad193903460688b2c81eb03d460e415f8eee1de442f86f9183224cc2b6816d062a182c120815f089e01ba1a0c85f1bde07aa19ec4790d221e3a193c85f064e24cc2b584770df2182c1858794864f217c16f832718321e1c6ea432788ee217c86881eb0f1a467a16fc85f012620248e98c1885bb0b7416f432385ca1c8218fc6dd10dd012e02f8d9500950c763ed8338860f0dfc60842fda34e0c3c9b7815126110bae6008c1c84df3dec12cc88f147908f61c484da84770a7c101c23b03c905360a6899d155d069ea0580751901053634380d306b2519c3438645187e06c4605802b1902030403a91d700bd05261378e5c82631a1c1c480db01b20d34a1483308147016c2798130814327341018aa9063a053455386110ce6028455987d5005a2a8c55281491562304c29c825909ba13dc2818aa123de3f1c8388a9d06e2451ca108043067a24d449b893b034e08f460d88df18ca1a8c660851d0a3e32fc53483db01460a4212cc0a104b105260508ab3063a20f4a1983228143053418e80a1156204dc0628aad029213dc28182ea82930c1c050c14d063a080c55487e10fd24ad40a6831d04062aa43f087e901422a7428190ce81432a940a6831d04062aa43f087e9154e331c4e680a11542422454d40a189e2010c41b87b10ce618441b883790b3e123c6a8872b12ba2544454890d116632fc6ba80a1066626e45098c2f111e0ca480a81490a663d2c076414d94f60d04559832715620c740a68a9b106e40ec552414d9642080c18e83270682267454e814d154213a45598ab1155241ec76c80d1154a14047499565136a22748c2414d95360c74101836d01760d7c53d832715621a3c55682fd068226740a68533153a4a245598aa9207600e45528563063d0db61a08ab304062aa41af868f155a0c9c55882fd063a267454e8679155632ac7ea91ec86bf2fd418e4341863a0d044ce8a9c86830e9419ec20315520c746548aac864f0c74015832706471f2c19143278fc204dc06283ca86470314556820315522acc38a92890cee1f8409b8aa5063a2a7402184f108c20c8c193814d0f5228c455043278fc204dc5528a9d09e203145568ab310720c741018aa9064605345508fc71a550c8e3f08137154a03145568ab31072080c944831d155214cc2b0831fa9be2bea18eca9b153e001c55880c5026e0ee453d4307aa4e2ac2175c755154a2a8454e87cd15563f8c6e74203a9ca2ab410182eb05fb20d441d8ab3005a2a92175cab1026e1f2c55288391565080ea728aad1536))) (q (q (ReplayFast.packedGroup 6 0x23bc7d3851d01fa0c942178ae482e7004c0c487d5003e1f3c892408b802604bc6a681dd0312010428880a115a2140c3e287c7106619b434a8171107a030c94f853901161fd44d58d6d15b21ec4316862b03160ccc13292a313e105c609780bf0a22004c6a681dd0312010404185850f72497c4dc8bf30ca2193c0d1836704ea09c4736815b0b8e3f2406f81c0825f04bc3e682b2825f04bc0c487d30f9a4492097c7cd031204bc3e98406825f1f4c0978bf1002606243e9886700c620cc3e9812f8186062404680132412020c0ee8adb15361f64068853913a62b4c567867909ce451c06acc4b1806072a027c1dd01a2004c56d89b9180600fe5699147159d004e009803f018a1f3405f403f809e004c06281dd031200fc3428cd10f9e034406a92ad0f96020c2038585020a1e9461b87c30ffe1fec1338ab7015e0ccc0b88955025e06ba0b8d2ad014e21e424f8ad0820b07740688585255a205c4de8d2315a214d40d78ade81ef041429b852081ab1a1402087cd09ee3a443e587fb030100fe00980c515be00fc0278013018a10c407b87cf01a205cc06a871702e2028206ac04f03ba202c06a4173818a06244198f8081ef013c00980c5086200fc0ee87d901a203dc419883d010616145688acf2a3e2b6207bc04f0fb203440ee87d301ab3c4c568403f80261f34009803f1066013c062843118ea077406a89851aae2b3c3fe8461212a0cccac840d598ea50dc4fe8ad8807f2fc4027401380262b4c0cf8a9b007e05c411184f717e2134c41393ba807f03dc00b819f0d0a062454d81d9182a030c00381dd02e6219c3e28bf1007e2c243ec80d483b30edc061419f9536005c0c487c317ea05c443340f78d1a3344027cad30027004c159818909c612dc0098189018a013c34287c712be141a027c0c515be004c568821915b200ac02780d10d1a12dc009818923ea36dc053923903ba14d43468379096e06243dd80f703b2067c25f4219896e004c0c491f5009e034405381dd06f22b4429a81af12aa21e448c91d8809f1f543e78013002e12dc0c481d510ce1dca009c0170026013c3ea80830f7612dc3ec81890faa101c04181dd0f9e4a7c05f886719b239144dd8c751a6a50dc56f4013809e1f540c480130d0a1f3c8c1404f809e03440ee8189002e26843e987cd0106101c06188670c662b643d88adf010e2b3a027c1dd09ce0344027801713422b6405f81dd03122b7456f8acf0d8208646e78228809f034402780a08453030c3e58716809f004c05f814d0d0a07741bc87c31066013c13980c91cd21c5c3e580c30a7208a2027c83300820b3c41380831cda013c1b3922c845f1a148008e58838326a464590ac835b09d419b8458832b018c56f8adb00c63d7c567846109e2010c0ca87d501a21f2c06182b317e21f4c41280bf15ba08bc7e486190f360d9c6854195959e2b6c0318189010606545fa8bf10d36090c43341958f722b4409180d10b0a14d4737406380c6031406181950559018e06280c3000e2b4456d80c5031206b42bb80c317e2210404181c112a626dc0318add0fb2034456c8ad70f62020c7db87b90082025c29c858513a62b3c40d84f11d0a26240e582471ada22ca0e0c0830aee010404b80c30312306c5fd81c115b22b3c3d8861117aa2b5c6608a37059b16346a841c197f6306c04187b90aee010404b80c303821f640688ad90f622f549cf81dd0a7216145eb881b159e13c44dc89bd17e6348c8b682bf8652286a0eec18915ad07065608d4d1c262b620d6c83317e1062609b8007031220cc7d78ad0831304dc0038ad10a024ba456f81ad031203420d6c1c10a023a4c3e34189835a2b3c0e08501005a020c28881dd15a6028453f8501026e1f8401680412aca461402e81db03121f7a0eec623059a3a7c3e341c195be06b428087c70d3631d40b78041012e04dc016808315a6274c5678ad9057e1ec43698a7f15363ff427489a900ea0c6c0e082cf04e60324047910f02ba0774068848d149a34a449b8bfb27be1fc44e582f98a86111a0eec5570daa3d6429841c18082025c0168083026e1b4c16c87b10a02077440c9323137226ec2998d6d1a6a12b43b48333038218ba0eec1370f62010404b802d010601dc38d87d901a254c42468011100626e412e8617117506b609b87e1005a020c4ce89a122e5062627d9565230a066469b87c719ee4abca9b840d007207740c48607035a046a17bc70d0dc1010602080a085e32b4c2f68add15b62b7c567848d1945081e0c2820685db19e452242e981821dd215ad29f2982001c58492b328e244ca159c0c3055b001c568423b8b0a06e472d42378d7e2b04342956684532f345678add15be13c4178421995b22b3c56b8adf0f6219ec77f41af8bb61184567412f95a214d456b412988425492056c48d129e130a048c42108261af2020c7dd0fae01043e880c280cb030c06284c114f219dc5a0404180ca086402080ad05b64544618831d01223efc4ce87db0252061c93984f701b647141ad82af053e0064095812f1ac504a60568065012226740208fbf043230c48a887db05f23d7c90b81a3063a0b6c09481b700fe01ec04180d1035e13dc61991c4835f0324046808f2256443c14f8e6926d60ab40d74129846e06da048c0ad00ca02443ed833e812302b418e8041012102b605687e10432) (ReplayFast.packedGroup 6 0x1c1d780c2813720e465d408b81362a040a380130116026c573800701861f3c06880c515ea04dc576885117a61f140ab8af11cbe3c4c28341578026022c04d8ae7000e030c42887c509ba2f4c33682bd026e2bb40628af5028e020c41c87cf01a2555429a90f9014e1ee438a8817137226dc4dd89bd10f2237c69a8d2309324d0428e858303a60c841fe8f5114e22dfa0a3c08b01362b9c00380df8f96030a04dc09b0142004c9fe8d610d1a13f4125409b8116026c20880128137022c04d814702f648240098041012e037c5e98ff30186055c98140df828e05ec904809b0106029c02080970d2a037c3f081371d19026e0098dab013505ee009916302f6005c0ea417b8026458c0bac0c302e7001c5414157800e2e920a3c4fd00262f9c9988c1701bf030c00383bc8117004c04580df2a2a140c0a3808302ea4cc40ab903b17ce26749498f9317ea00ac33680a102f60604138827302e6068c06d93351f9208940c392248303004c01585030f8a469c18190f1070a11041338bbb1416281c9ab41738026140c5f380c30376279438a87b917ea19b413882730346036c99a8fc90afe205c88b89b9136e26ec3ec8bf31a6a03447ad865106f61e740b9417b82ae0284009802b0a062f9ca8a903b133a4cc47c99293010627a45a78b4118ee05ec167827104e6036c99a8fc9030235340c3c7d90b8e01fc220940f1416499a0c0c041012e0b4c009850317ce030c3698bf50cda384c0c08983171226b40f389cb1e6a28dc38d89c082f7004ca8a9331169e140c0ab8be7018640ec4ce8b410da631dc0508bf50cda3e4c9498083008205ec70989b703022e244d6951b01a200343ec857f05c106060098bf50cda00ac28187c50c5a18ac0c5833324ce09947a4841906060f1ca37827282f72d045a780c31f264a4c04187a31a9a1f64068841b1e1e546a0abc0132a2a4cc428181570026083c85e415782ae004a0bac9a1028e140c009951517ce004c1078940828f140c075cd610025037e045801315d213dc6b0808b15d213dc4ea80130106037c576908917ce2bd45fa80c3252619b4075814715e255f438a815b102e26e44db89bb17e6237c69a8f5b06f605c40688539029205ce29c88df17f6010404b89cb1e6a221c5eb8a1f0a3e0a0c7458a2e82e313dc646415b8afe161421b80d0828f022c5748013150204be8448f37020b0a7405040eb81162ba4009808315022fd484487b901422bc472f829c81bf40ec009408b8026022c06f903b15d9037e4d080132a2a140c009899b1ac21f145f3885d1f25022e050808b096e173407580d10026140c5f3899b0082025c4d08d6124121f144199303010654540e084e71e9a060c0c3926704ca017418182730192037c7348403017e0244a9f40eb8026140c5f3899b0082025c4d08d6124121f1441993030f8e00340e080b1282a3d340c1830304c9022e00980a10b9a022c1868a808117030c045810501061eec07541058026071457a89d506f2010404b87d501a24ff424685390d0a22b43e98aef15e62b040a3951a81d7022c27380c3002602840e28af510760de42e684b7150203a45778c750da603ac49b89b7185e4f8416787d904e6092406840eb8372248406887d915e503a60098e17038a1a141178b9f2142559c0d9835b20b6320420a81a704c639541c682fc811712dc9d18af10186275400980a10b9a010404b84e701d22bbc378857701162f0c2ec833f01061a8c41b930303821f647a6818301a2499c132848d0a720fe4150817b033503a627384b72746030c00980a106f23efc57a883b01d21f5406882e70fa62bcc36181b904e624dc12440e98186004c0508fbf15ea20ec7af84b727462bc44ea85cd01061c544bd8a81137226dc4dd8bf311be34d470b8bcb1eb60dec7a08b9f00ba0d6c05e80d10ac61f64259839915e601cc0588d8503460db464540bd86f2010404b848d0a720eea045c0c315ea20ec25b93a315e227541bc8041012e2bbcabe86f10da63cac30887170faa034424685390372546cab688ad1eda436449b89ad04c20c9412e800f01d2200a032c371091a24d2031ca2f01ed013e510895c807f139c01f4013802629fa01fc4f115d1007e3ea80d0802702840098065017a018c04580c303ba007c3ea80d10a720ab41d281c1035a060c1db8265054203ac49b803f15b5007e0098065017a007c5f28576803f004c09780650116030c05e8063010606242038a9b2412010404692e5136e26e45f98add020a2b6c38f804f003e01cc49081a30f0a09d4138900105d242840478e6d04ce52d489e92a307ea14c2082c66d0d1e248492440bd8116030c003818915a204144338bf102b60624045810510ce004c02080c3025e019454d80bd0f86505c006415b80262b6a082c7d501a207740328013025e06240ca82f0811702840098adb0f9e0344082883d1066022c0328013018a3d7c1218170820b022c09787cf01a2019400980c503122fc4178408b825e031405f87cf00ca004c0c487cb15b6020c20387b90209019603286930f86267415980c50ee101960098adb002604bc6a681dd0312010404b817301a2022c24b80070a6a121c05380c3018a02fc0508a01074e0194a7981750756156c1388f4d059e056c3e58cd105f6020c10d85850f72497c46889b9136e097c6cd8d6d11be)) (q (ReplayFast.packedGroup 6 0x22c00b839d0c9203ac34d81610186048c76c8013000e40ec25b808d06e213a433c810281ab022c274804306e219e40098071000e40ec25b8017073a1924075869b02c2030c04681231db227bc247890d075a0ccc40592930f7a3afc25985330ac6298c06a80a082c3001c038801310a20af409bc1df05ad048e3248013000e40ec00b8ea51672202c3de84b7011619e4907808d026d03ae04586790c92005c009800720764ff43e18bd317ea020c41980c32412023407581231d4a04de97b88168247022c07583710026001c81d8bd301862fd404693fd0c9248243e384dd0f8620cc04180430cf2005c02080971db227bc24789a5121a115409189b9275e379c8ba822b111e1f646258a1301a20a8c5eb4123811603ac1b88013000e40ec5e980c317ea02343e384dd27fa020c33c80170207300c6358a630fb202fa075c013000e40ec5e980c317ea02349fe864924121f1c26e87c31066020c04580430cf2005c02080971636276c589871508c2038e40b8161137226ec4de8d571a6a348c22a8f4114110316020809717f6237c87687f2805b004c038800720760c32012c7cf0185005e00b80c50186004c7df8347000d005e009807118fe13745e1866d000e40ec06280c32112023400b8fbf0116010404b80d1004a020c904802d0f3e1ea424689db162e2c5458994b7106e03aa016c013000e01c48448017004a482404180d118fe137481d80c5018602347df8755005a2cd44f48b1718ee14e441b80a1067e072c0e086a318063d346c6818312fa09944d29196805b004c00380712112005c01292090106034463f84dd178619b481d80c5018602340458fbf0082025c01689db162a2c4ca5b89fb20ae20dc0e580f1014235b45f988bb038222cc660825d04be3d3446781a313160dac3b1402d804a020c068801300e231fc26e8bc30cda001c81d80c501864224046801701163efc3aa8d3d0b9e24dc5fd88df014207047a681a3284229144f28b330f3a250a012c013000e2f0c844903b0bb20282003c071004a004c016800701860c34050402d81160e740129463014e004c0388041012e275c580802d018a3efc5e1801701862b34581866d02462c146f080d101c6020c5d291f70f7203ae6a881cb1ada2fcc66088b322da03ac4d289af17b2348c40d8989048d03ae02080971e6a28dc437881b129a26f4691832881c700b4050801300e23efc24d402d804a2c04053808b00262c2401687170faa03449fe866d0fa602fc583805301bd00b60128071002600b4061830d153d00b60128e971016022c1ce947116122c044eb9463014e010404b802d01a249546ce895512a61b4c36d86d91aae2fec79a888711fe1a048da402d961200b44dd8d35004a2c0404587d908b62c1a016c123004a3a5c405808b073a51c45848b01014e01c401687d9017e2c1c361868101422f3c8998103130624848ff402d90160094038808b073a023471e8507103633dc32680a0804b028409b800700e2004c7ce84dd24b619b40168fe91c7a020c42e8041012e009400b863316122c0ca84842b106a1b4c167842505b2038c3ec80bf160e174440c40e3906a275c57e80a701a20d84a98801103d2033c4db82a50546223c4a68bfb05962872012c0e300e204dc00380131fd22bf401680831f3a496c0458123160a0e9c0688025180626e4a79868f1a322c22071c07100263fa40e1407180e2038c0b9813681c7038c03880eb0116004c0b7808302ea1f3c42880d1152218cc5448a830b0a14d404d895510f235f4545417580e205d20b7c013108a1f5407180eb0f8618cc33687d3115a037c0718071014e022c1ce87e10569038e03880c502e901c60758013038a004c81d8a9100e2038c544410f8f9a1f4c94940e3907620e4114407181d601c40e2801280e32a44009903b1512038c045839d18ea043c075801308c201c43e787cd10a200fc53d87cb1c4205ec2f1816302de0b3c7f6846e82df022c3e6808301c602fc40e816f137505ee05f80e30116255c0b7cd3521aa3322038c10f01c6022c1ce80410186265c04687170faa034429c803f1e7601c20abcfa91011051e65b8cc8821f004c27b810f17ce030a087c01309ee358407187e101160e7400980eb09ee356c0b78041012e020c90b810e81c703ac79b801301d6038c5448a8501d6004c0458147106621440618845010633dc26e885b15223bac2308a8f0fb203441d88d1c828f18cc075c013028e3efc009814718fe03ac09181470f9e1f540ab92090186010404b850124c64c0a0abc1232112004a0a3c0eb0fb203ac0a3812301160e7400982c30d362fda0a3ca8901d61f54045839d0b9a49cc075812301160e7427b8147227e1a6a0a3c0eb17ea048a075c1471506060438b87cb03021c5c07581570b9a030c0bd8189030e02820c4c15710762a420bdc0d102ae030c29c80eb0b9a023404581810e2e02840bd8187802617649fe41818302022c1ce81570b9a202c06280eb0f9a49ca0c0c01301d6487440581570b9a010404b80c3106e06047df93028303055c0458a8d15223b64542417b951a2a144698a9081d72a340688157002613dc5f380c30a721f144198c7f01d6020c2c2808b0f722bec54840eb89ee03aa0abc14700262a2481d8a82828f001c09b8a89000e030c3e580d10a6a022c0418585036a) (q (ReplayFast.packedGroup 6 0x1c0388073004a3ff4009802d2076022c1ce80e9135201d418d87d301060234068801713c62ce45898b330e361c7427480bd180602ec5268617100502f600b801300e2001c81d8b39005a1f34061807301160e74020802501d22ccc36987d30106024438d82c71626278c087808d01a2025c4d589b90fde4e7c3f882f9002102ee0168073000e01c402080251ffa1f4c041801320762c4c3dd808d01a2123404584e90122005c59c871d0e360e7407487cd058e278c4d480750636025c60188bb149a09744014091800e01c40398041004a3ff4009802d2076022c1ce80e9135201d418d87d30106005c63a810f0f9a030c04680d1012e02444f18b3916260b1c59984e9091a39a408887bb0da634a406680cf13720b644a68d6d100627747f54091805a01cc0038071004a1f4c041801701160e74009903b01d231d408787cd0186023404880bb08c21b4c58a89e503f502ee048808d01a2004c003802d0f9a030c29c807100e600947fe903b01160e7407489a900ea0c6c3e98083002e043c00689ef186e2c6c5a28f45102e123436f86dd136e237c06288e70c2e02f2048c08d01a2004c003802d0f9a030c29c807100e60094045839d007e1f4c0418017207603a463a810f001a08ec32a8c36805b01c40038073004a004c81d808b073a0354050808d00e2001c0208073004a005c0098ffd005a26a43ef8075108a30e41739167221e0544237408d80e2001c0398025001a005c009903b01160e743ea87cf01064a4c061808d16722c4c3dd87d9017e2cdc40b89b7137634d45e080a101d22484048408d8fb200940468071000e01cc045839d002640ec05d80d581d2028205dc00d0faa001c045839d0106005c61b80130f9e01c481d9293017e205c4db8b57018631d44908b44811b004c3e780c30faa001c045839d010601c40398025002e40ec04680a10fb2385c05f823701d22c5463a8dbe8123004c3e780c3002e001c81d87d52526022c1ce8083158238ca046c7d9011a1f3c06186d3011619ec3ea8083004a005c05f8dbf1631023600987cf01861ec4369808b0cf6118400b8071000e40ec3ea929301061c3c3098daf21ea051a039c073011a0342039c073018600b4050407380e602445a08025162e005c5a78013000e40ec59a808b111614e4ac9951a812301cc0128b17091a004c003903b166a022c2728017169e11840068497073a188c0b08f5f0186010c44585391fe225544a98d5711be06e474d8a690a3a1b0c241408d80e6009458b8017169e004c003903b166a022c3ea87cf0106030c77587d91699009600b800701160e745fa8025011a05c434d408d80e6005c0128b4f002601c4003903b166a13dc5f380c31ac2020c5fa866d17e220cc006808b073a034429c825b169a024404680e502523a744a98bfb2a362aa45a08647032e0722048c025002601c40038bf5002e022c1ce805d00b22e7c34d408d804a01c4003801701162fd41ce808d0e0e1a6a046c01300e2001c27b8be7018640ec0398025166a14e400b8b4f17e220cc006808b1ac6030474e805f12a60d6c5fd951b168100960098071000e13dc6b0812e801b005c003801300e201042bf8091004a13dc5fa8d61010616140ad80d1020a0032012c013000e40ec04680df004902460098007207602ec38b88450f962fc404840bb800e202c0128071002640ec0398b350176005c08240258026001c81d808d004a388205dc013000e40ec79b8161012302340614073802e004c03880072076022c1ce80410c9203ac34d81610186035440587b9252601cc2bf808d02b63f2400684f716723a941f889c50d6a26e4060881901420b3c5cf82710fbe01741ad86ef22ba0182039c0170026001c81d808b01c62ce42788071000e005c045839d0c9203ac34d804101aa0584009903b10164a4c03984f70d6a0304081870b017e02ec4a88bd92a4645d41678b9f04e201741ad8a410122425205dc01701160e7432480eb0d36001c08180bf01760354394872b0e160584061807100e605c406880132076038c59c853913de0104405929309ee1ad40608e851312177c1948163111e233c0f6805f06b64254323809104c608144d18239061d040e00b808b073a1924075869b02c2030c003807302e20344009903b01c62ce429c89ef01aa202c94987b90c46010c33c8041012e205c11d89b9136e26f46ab8bf317f6236c46f8d2308aa3d6c74289890652040c0d482d10e4619442b8879d0f563b52081c5391126223c50f81ab0a3a002c4a140e3800e005c045839d0c9203ac34d807100e605c40688161002640ec06a880b25261ee40618715102e26e41f8853915f501ce00b808b073a1924075869b02c2004c003903b01aa202c94987b900e6030c02186790082025c58d89db16261c5423084f101c50356039801701160e7432480eb0d36058406186790026001c81d87170ebe21146b08bf109ba023458d8b13296e1f4c17b8b1880e7005c045839d0c9203ac34d8161018619e40098007207612dc27487bd011a035438b875f01a2123465280a112761c143e98b8f034622b403940d5802601c4003903b096e005c045839d0c9203ac34d8161018602343de837109d2010c33c880b2526048c76c89ef091e24341d6833301aa040c4dc8dc1275e45d416780bb04e6191c0cb8c8a8207) (ReplayFast.packedGroup 6 0xe605d80b702ae005c19c82f3013e040c07286bf024a00e470b9567018e0cc4336868305ee1c5c0ba8083064216141da9150824b14cc00b87a70f5a1eac08180e501d60bec05e81bb0752007c0f980c70e2e05d405c85f50296316c12f825d019a19b4341895312d2020c00383290c9e1c8c52940b782ae005c19c87ad0f420bcc04f810301ca03ac05d828d05420aac15c916b057602e42fa825f04ba0334097833102ea095405e85490fe626ac43c849d093202dc19a812484ab0d6c12a8e0c866321240708705175a06dca078e0d00ad0a360ab801706720bcc04f80e504ce09940cb828d175a0cc41a3936b06c22ff4790832105ce0c4a1b0cb9f0bea0d448538f01034e036c2678c0e868f30c461c832086631afc07581f30172097c12e8347173e0cac9b5807526120e9c23687370d061e3a195c5f506a2429c1788f01034e29b419884cf21590a36179809f04ca065c1338157002e0ce407280eb0d7e212414683210172097c12e832b068f045447c81ab0636262a195c8490e2e20cc132819704ce1e9c3d0810301d62e7c2fa812f065602f4853854926824dac43c8273074e072c1728683188205a2195c19700ea559c17887891f790a3613382db18622ff49b58b9f06a2429c2fa863f034e1e2c1af41578f4e1eb4179809f0206039435f87d1017202ec3e582bd0e2e043c10480a5101220cc42a80e300ee32bc4db88df020a1aac1468524814b1fb40cc819718da0af43fe81df014a031c0ab90a7083a4dac31f83a704ea1a0c7fc42b190aa0ac2181c2e9056a01ba179c62300760bcc35f830306f105f62438535117623444a282d105a605f428e43038c4601cc05d84970273215415e82670fda202410481390606017497f42f38c4600ec1bc80bd00e61afc17982f5857a02ea179c8550c7903e607c8a7684930384020420f91be083c1eb851c84430dd419d85ee841f237c4738fa704ba28ba0d9c29b109204cc12040e181761f4c3e580e1021a0924411803b021a088c35f81bf068e54e4107868305e646540d98d011cfa522a070c7cb0fa602ec070822085e71d14179948884431afc00b803b06721cd410794890d06417c0d8863f1a020cac179839300de17d402f88f904410bce225843f232a0d82070c7cb0fa60b9c5c982f3104e20b417a801700760ce48aa94890d060382086cb930e8a088c086437981ca038c360809e86c31a0c6808c28868f0ce400b433f8d0600ea19cc0e50d86038a156c73b0535034e0d880d2822713c4156408b8f62022a082c105022508ee41b823a827f16b409f43378a22172a197c5110af10c8628887de863b14442e3430d8a2215ea181c5110ae9006628880188037144400d42fb8a2215ca068d36701a10be61f580d085ef157c06842f187ca0342174c5bb01a10b862d580d085af169c06842cb8b4a0342163c55d01a10b162ac80d08587155c06842b58b6e034210fc3e101a108263e780d083e71f7406840538fb20342024c6750d8620ec38684610ece260c4b98b910016014c00f8717043e19240c3898117b2205c2c7888301d6371c02481f3041244ca159c01d071e0aa2156c68106f9022e2a6808a82271f3c08942a38f02412a026c01d009904863e5812084af01ec12b429d8f762832147c1e7146d0986151844682ab0554741425b891a173a0edc1db08fd092e36489708493088c8e4424389fe22ba11cc7b5051d08de3dd85188043008440140298052291a117c0291475049e34581268267211c09942298e6e550a112c4ff2a25086e29a8d7c843320ec6cc420f8e6a44220f0c32b0765054e0a981e0840b14c406841fb81c6020c33b81b483db1e4c3c7825101a9001e0038f0483d3001c87f41dd800e51fa0b4c00702d1076600383c28227001c0894045800e0112023c007008d075e0038f1080f3001c03c41d5800e552a0e9c0071e5907260038df2838b001c9ff41c3800e556a0e0c00703ad06ee0039110836b001ca5741af800e51f20d6c0070d3106a60038eb6834f001c621419f800e38020cdc00723e10656003929a8313001c9624187800e4b320c0c007097105ee00392be82eb001c92b4173800e4b9a0b8c00726f105be00391fc82c7001c91e4161800e47aa0adc00724dd04be0038a148247001c4ec410f800e31c2082c00718dd040e0038b3a81d7001c4f940e9800e1422072c00716b1038e0038b5e81bf001c43040d5800e2192066c00715ed0316003850c8187001c58e40bf800e143a05ec007161502ee0038a928143001c34f409f800e2d1a04bc0070d410246003869c811b001c5b6408b8dba06e4ab6895307f6176a043ce23091a027c04e88bd1186147a041c00716a101ce0038ae080e3001c2854041800e2aba01fc0070faa034458e848d02d22d9470f851c805b11cc1e44025804625fa00bc00716c9004e6f6878e801b54e4033873d00dd001e0508013000e00b43e680c300e602340688071004a005c81d808b073a043c07487d3010602ec0068b1b162a415c043400d811a03440098007005a1f3406180bb0a7201043e98083002e40ec087800d012e12343dd803f126e300c5fd88df13721d9428e800b17ad00fe038800700e60094045839d017600fc048870b1ffa004c016903b01d226a403a808d0fa6170404180d1002e2b14526836701920b1498440bb8122))))) (q (q (q (ReplayFast.packedGroup 6 0x121c28e8fa707ae0d1408b8cce802b002438b87cb00121c5c02a807301ca0bcc01c8015007e027c04186190d7e1a44081801f017a14d424380a7037600ac05d8063018605a40b7803101d238c449a40638c82065c031403f81ca002438b801f00aa029c0398849007200540418619019a00fc35386791ce2010403280c2807f0334041803f10920104032c2410109015603980e505e6002438b80150106007c04f810301d61afc3e580170a7201943cd879f00161f8c8f180cd0cf200fc3eb80b9025e010c06a89451aae2fcc22a872301a203c404d805481ab007c0a480d18afe034201fc01f0206030c01f820b228d0196004871703d201cc179809f0f96039400a80830c32007c01c86bf00821f5c8f180d502de05a403240d59092019c0428c9d10564d1c12881b308f6479498d4065819a030c0ad806481a30104042d2d1055a021204dc1ab02ca223a031c0410366410438240558a3a3c9c2ef403182de47d47c840158012092438b400985e6027c35f8015017600240cb8e4d0672005c3f6807280130bcc0728009017a005405d80d7017203bc35f809f020600c402e81991c9a191c320833901c601dc3438017019a0d74087809b0636254c02a820880630bcc0728009017a005406b80b901de027c0dd880b020603ac018833901c605cc03b80170d8e1b140878209090e01344a989b71976160c40e80cd048e1a1c08a8c5e809b082407588df11960412018c2f30072039400480bd002a035c07786bf013e06ec053880b0d0618fc19980f7006205a402640318d0618fc6318d49064204dc06a810707120784018806305d2034410241078552279c6b740d58d06318c31f80d526aa08d40f08eae81ef027c35f86830c7e0ccc077810f009a318c0208b0f01b64c24039404d9016030c0bd8485196a3e4449586a911b2042c28e804c81df040c2a485350412005a06bc009017a040c07b80d70a9205f206bc2f3013e005435f81850d0618fc1998009037602f4053849912560bcc04f80bb002a1afc0c28e4d032e1a0c680863f1016041c13d8009017a029c072803902061f440f980170b0a1b4407780d700bd03be24380e5101623640858fa702f60104077820318c605fc83540d78a6a121c19980eb06a20d5c04a80cd09d612644958bdd10f223644a98d9f14263e9c2ef84a301ad061619c817d8fa2005a09bc2b319120ba4587410b97b222e43528816821320741ea8246809b08240ba4015802a02e4405804d020f1f440ba404d802a02e40728083001202f405380390206013407bc48703e50136538858503e5005602080e5020600e400480a7017a020c4058187000e01341048014809b186407584870b0a14d445d87af11a205f44a282d305a207fc0fa8fa70a3a03fc1eb83d5119a22840234015800e002405e80a700720bcc04f810301ca1afc00b816301760ce43678073009a18fc00a80cd06ae0d3403dd16b27f22e7a00ac0830c32202c0c380eb0cf20052026c0830c32202c0c380eb0cda1a440668015859a3fdc2a482930fe6098452a93d3137227e45f98f5a8013202c179809f0206039435f80730012005c19c8015009a001c8f180cd00f602ec06180410642385c065cb9f06b60bdc8ae84b3065630aa03dc0830c322032028c1970175013634180bb1c2e559a00ac009002e0ce403982f3013e202c35f8051029a29b43418e4d055e00dc0268c6305ba39f400a80cb00f62c3a00ace4d0d0651440c2801500be041c14f40cb8552018c03dc07b0216081c14f40638e7207b48c9404d8d0600dc536814d00820abc726868305b630240268207053e042c08487392862017ca44843f17410146004801706720bcc01c80e5000e07cc041880b030e058c00b809f020603ac35f85850a7221344dc89b7137a2fcc46f8d2302923dc4745849523c6033433c8f5b131606ac0978988806f0d4c31f40098fa201cc072880b05e6027c08186bf0172077c0288083006e0534071817300ee033436386c508c208242c2807900c60ccc0048055121e032a02ac6c50d8e0414355805480130bcc04f86bf01ca01cc0ef8051010600dc03b80e30d8e1b140318333101605cc05c820900f2040c0048103029a033423080cb816e3a6a004c3d700121614075890f121a237c0828bd901ee0a2c40e4063813e202c01b8173020608242c280b90176027c25684dd096600dc03c80e3020605340668461092e03ac8ae81a700ea010c18d8b6307a2015448789531bd22624667405581d6237c198810480a3082403181df017201cc179809f0072040c07286bf016e01444198137101224cc160805480a3161438f86190fc2027c075884d14e226dc4de848d0926125446d89731a46030c4c48b31019a3a1c0658051040207d435b851b0529032e075810501960a321a3c0c30cda096a031c0e503be02e43f082f3013e040c07586bf068e082403189b710990d1e41981370175018e2c2800b0f3e1c7c30c87b911be25cc0a485251d2a1adc20580fd039e07d40e8828b00a221bc4ca8063104225344de83730875077e179809f03be02ea198c1d100c504de09b8fc106b6301c259432f89ea0d647a4915d13d6077c25a805d065d00e601c807285f70d5ca53428d8d8e1b14467405180a225e43714039807201020abc5850395049623a8590816f13740dd8f03025d) (ReplayFast.packedGroup 6 0x66155829f003207ca0acc687071219a40c181bf047e125c0538879008204c426d930506061bcc243853502b107a602f826700e207ba0f3c53f2a6507860f38b6f1981077e41c8d388357115c38d8d09046d00ce00b80cd01c6040c0b0816902b6118429c81b90065069614888e8830b13d47a483891aaa00ac1e38419088211f20bfc2c32a7904de088867518fa33ba02ac871124d002602a80090672005c09b80550672005c1bc80090ad615b40778072826f1afc05d86ff00e504ce0cc80ba825f015c05d410b9fda042a090c0e30cee51b438b410b9dba09ca080c36706de134c27c80cc81ef121c075820f0fa202e206bc5932779035602e80590619021e33f8d7480cb503c3234055801a01ca00ac683161d003600680bd001200542b3803b0ad215940774015801a02f4085800900821afc00a805505c6469c180830508e20694943803b0892231c06b4055801200540b5816d10be003405e810b2102033407286bf00aa1f2c0f5939510120c9c38b820908ee0c2c39c81410f32020c26e84f3068d0156004801502d6217c00680bd0216420435f803b010a015427984d30c0a3c04238839480ab0154004801502d6217c032900500dd019602a86bf001200ec00a816b010a003405e804100fe02ec1328267281e065c14c827680ab002401d801502da003405e80bb22d60ae412a4015801a02f4085800910be010435f860b0c120d0423884f30076005442f860b08e2469c23b831504a2035a006c10b0012217c020800d00aa04f4305405580ca1afc004885f001a202401d804102da05ac042812105ce0b8c8d38305157611c49438449017609947de8b9e801b0194085800910be01040068d950ad615b412980550bfe0b7c188816b0e72125c17180bb18da1fb45cf93c9281e53cc13a4055801200346ca825300ca217c18c400d80ca002442f80410d7e00ec00681370d0629f48d380d4801b00ec032810b0012010435f8087019a03dc006810104a6045405d80550641040624b885f01760c64132819704ce17ec9bb40f781ca020c06184e1020203dc336812f0efa0c24173871704b60b1416380ee825f217c14d8fa30e2e096c08ac2c5058e017a080c85f08ee11c42ff91a7062a094c3bf867900be0a6c163825b0e2d03de04180c306e21384242816f01ca18642998497014e217c3cc878f04a21c2c33c865312d225bc5ee88c1196a131419980c90c86503c07b82ad0e2e061412d82c681ef469c13c4087810600ec03284970216002442f804101ca1afc23c8691067a00ac07b80c302de05c409785fb010e469c18940878e161afc23c8619002e1b3c3688533092e029c0758425055a113438b945d030a0ccc08a82c7196a06ac43785931256128c5ec8bbf11b220846c680871f4e267c080412f879a11347bf40f78d22217c23c879904a200ac19e800d09f2378a032c10b0012010435f812f00ca4b6c01d80f7026604ee15c80ba826704ec96d805f058a003409082db064103de00492db00761afc07b4065808204bc032813302a72ad4587413380ca04cc097810b0012217c02086bf001a054c17182ff1575054e35f80090082048624b817e801b217c1738831001a4b44090940f205d019609984970216002402086bf0d0601940a991a702ff217c05d811d140209c404d940e82a7217c156847123a6182c0a9830b04e64a1c7978449040a02ec15e832082670bd401d412f892e042c004885f0d7e00542388133025e067c305803b02a60c2c4998c3d064e4d6c224842282671afc004810b002a01f40998041055a1c5c061813b026e020c003818502fe4b6c01d418588e2217c6fe878f04a6113402f82c5083a164ca2e80cd0cf2430a0bfc66d0d22033469882c502fb45ac05d4137801211c442f86bf0e6e024c19f878e826703940eb8619010a020a07bc13b0d0639340a593be802b030c07b8485002903de00480bd01760af48b582bb057200ec2b28254802b01040048117092e030c085804100121afc38b80bb057a04748b5803b002e0054097817101ed04be42f860b033e0c2c69340f78e2e217c07282c5083a164c4ac80f718761e3c12887528217002402086bf021600ec42f812f0f96082409991a720560cda099c471089e024c37f80ba825f046c1718251025e07ac23b809b04e104be2f58805062900d642f84790d2217d43cc803503d5045e09980ba82170024085866d0d221a0c04181170082217c35f812f027a026a097c041021619b434886830106045c1718270822f039406680090b66046c38b80c3025e01bc08b82d6825f045c170410b80821afc004885f026e042c097806f04a21e6409ec11d017504de238844f0f1d04be072808310be16d417085b11e521c5c061833d0155045e0e4825a821729f447d902a81ef19b434186910106399406640d781ae03dc8d340d781ae01bc07bc47123a603be5cf80ba81af217c06ac16b0625034606180ab819a0724054c67904b5026e128823f0f2902163418a7c80cb002402086bf056200ec02a80ba80c7006c055405585b6217c1558bfd0c6a0c4c18882670332065c0b5825103ca0a7c0f9801b015100fe23882d70c1500e623c8d26802b0ce4004885f1582039407586bf0e16001c3418a7d0f221e3c09e825308ee28ac02f8115035500260048717002a0ce43e580168063)) (q (ReplayFast.packedGroup 6 0x13c399863b250e084c025415981760b2c107805704d2016c15d82c704ce4d3c47c80a1040a014c0ac82f91a9109a605d805705962e7c162805324320b3c139826901b1066605d82cb023a0e9c50080571856066408a91d3173e09a6797825b85e2081212ac0bb00b20aec79095aa848b1e1c17e423d817613ccab2918500ba2e7a01bc0bb1c2e2e7c381805d06b64574615803702c608261f3821300c20822118c0bb1c2e502c5cf8c2b215a0bdc78082f1099e3952065c0bb1c2e1c0c065421780ea14ba10ac57f033d03d605d84ff01e908462a98e1880ab063c80e80552071083e27c8d37266a083a104d1a704e1026e42f80bb09e6559469b809b234e0b8c2d68c67252205042b2819324cd026e05d811d09e65594138872100ba04a40a0809b023507ae17b8fba82af14e40ab41d98db2117489941d3909616bc279813f09a62fb40378b9d27a9035616980d482a3076c30340dd82a203720e6c59d05a6206a0cdc53f0fde269446c851e832f0a942a287f2832b1c7c30c8ebb195a07444384189870237c209ac73922f901c6341873922fa417ca44807100de0e34225917b0c0a18343c781350e0506066ed8a4c82eb0bbc81e41738dce205a0b2c16b10be11e42d884f90c19013e372804e81ab166440d406b80d605941c585e0801b003406a4033801a00ca0b1c00d06410586006830c82bf00340ec4045801a01120acc00d0869055600681d282970034a27403b801a00ea0a3c00d033504e60068194824300340c4411f801a0602087c00d02e904260068162820b00340b040f7801a1c2206fc00d01bd005e0068016816f1b7c18f408189e6083a027c85f0e661e3c3c884710095013627f868b08f201340279127042e08443cb873902d60202052c5af1aa900965df8bd9091a164c0888c0d053a08ac012404f90be1a2c02684791e0e449a026c68b09fe41dc0158739024e36cc025c25100dd00d6165811e801b00343d187a501d600d407180bb0f96061c38b80a50096082408181730b0a1f343e8800901ca01dc02780b9019a2f3c4c1898111be25cc082804d17b23a5435781cd0a6e0422052c0bb00e6003401a87cb00821fb40c5871702f6061c07187a30f36027c0ee80b7014a040c0b987cd0412043c004807701ee051c16780cd04e2055432e8200816f02dc006803501761f2c02081870c9a05cc08787cd01ef00d40ee800d013e02ec03987cb0fda062c38b80e30f4600240728077051a207205bc00d006a02ec3e5818702f601cc15e81dd013e1e8c05e87a5038a52ec066838910ae09e427c88290bd6134a049c53529f5013e006817b008200d40df83890d0e48b4678844f026208f201ac07310aa00d405d82bd0fda013c3798683033220240a580c6809f00340398041017600d43e5817b02720b9439c8093024203da01ac00d0f96061a006c04f001a02ec025807301760af4006804f0de600d437f8d95033207aa027c00d0176013c02080a580e6159c37f82550fda085405b404f8082003405d8209017a121c02787cb0fa202e4053807310ae1f3438b807703ba038c0eb80e50012027c0758c6d0fda062c414862d051a05b44ae93c9172a53cc1e981c5074d013e00680bb014a010402780730dfe057c9ca87ed012602deab090bf1e99029603982bd0781024e03982bd02720474171811b05bd013e2b68073027231b408e91a72792429c81380930e6e42b2006c04100e602dc42a80bb057a048405387cb0fa202f40878717020602e400686f3014a2022006c0730412121c29a87cd01ca003407587ed0316075c09c809f234e326406682290106001c339804f175d04e603987ed057a2154138831104a642fa090c66100e503de03987ed02720a8c12d40b780e6038c081823101760af43f687cb02e61c5c3e68077001203941048585195e26e44db89bb12e634d41348bcf019a04843e8810500f202e40e693ad0ece091422f82fd00fa4dbc18c87fb0ffa0cbc05b80bd02b2020c29a861901ed048608180bb0f961c5c3e680e501c600240b982090b0a32bc4dd8d35179e033403b89b712e609a44dc8879046201cc3f6819718da02bc1498e1700ea05345cf83070106469c09042938186123408180bd23ea399a148c0ff01fa011a118c7cb013e077408180e300e605cc38b80bb057a1fb40c587cd00ee002407281d7051a299440c80c3059e0d7c1188270851b26e44db8d6d12e618b4005883e815b164c056428b82d60b9418b4289a14e30aa062c14d018a2d8c1ef827ba34e042a118c23120b509e6039885718da1fb441486ff2ac205b49e442778b26293480d8820809701cc42b82bd0fda0664119816d0095096e069956084ab13cc524856700e61bfc3f680c102525272018c535090e12742e680eb018605a47f880310493151ca8c40298c261b340c8862c80030cec0148871145e15040008fa684830bc421142358b2e10bc28e420f8596134a105c20b041e1d0c08d420f84162b1c26c420b8712392408d811e840f02f4061848502e22eda101c2e100dd0096012872c84032f446aa838901b633d418e80d9005646ba0efcc75019a038c04f80e5020605a40ef41db882e076a0ffc2f100e907d60038d2f010507be3d682890a3d07b6351800901d61abc1b286b083d7191c854826a8307002407280cd013e02f40d784390471) (ReplayFast.packedGroup 6 0x7cc02080eb002e02e404080bd029e020c04f861102721c5c0c3875500a6039400480070ce604040618171090a04742ce859b00e225a44db916d19862f2c52d88cd11ee097c0d48dfb12ea07f45cc4101802e03ac04f8673017a17343088139041e0b2c06681af03863f5c11c810106d625744b28bb3172a24547ad8b991d360b241cb408183e6053c38b801701720204061809f0272020c0b081c9019a31cc021805301ca002400381f525f225a44b78b8f12e624546e38b99039e2e8c47488f71376296a0a7c041002e020c04f8673021e1c5c0c3805301ca001c14c8969136e4dfc87d40c180a60392028c0c10e060aba00dc21f05b6094c133826502ea30c47f6805120b64dac0f2830f053e053c00d428984ce04bc14441e389e60ac40f1417580ba04cc15c4063831e287c45c4019843e094c13282db186205d4313829f0032018a05dc299136d02de05b894c8033006405d42dfa2ba02ea16ec32f017506ce0d980ba85af307405d42d586da02ea166d4570175031e06380ba85831c8405d41c7838e02ea15ec8f901750aee9f880ba80eb01d405d42b9a14a02ea159d05d01750ac6ab280ba855f559c05d42ad99be02ea133c26701750aaea7980ba85533c8405d42a3a97602ea14cc92101750a3681380ba84f345c405d426da55e02ea132c265017509ae93380ba84c7438c05d425397fa02ea128d40b0175090e70b80ba846726a405d40c1818202ea112c26b0175087e15580ba83b70a340ed406581761c1470b8b9f0e0629b41ad80648407014c343814b11d601ec10191a726123fb4511407b80f602ea0b6c0bb173e05b413c420388d61a1c1c3835728b9025e05d827b0b5a00d404b827501a653ca0fcc0bb1ffa385c5cf835b096601d41788e55071a469c9848fed011e565c10241e389e6461207ac0bb1c2e13fc07a82430aca0ae49338383140e17f42ff823283ab04fc13d41a580fe1d041f14197a73e1fbc0cb854310dd03de05d829501ee01f417293090e4200f41a4838320a1064e6f681e2802b02ec04d827b00fa1cdc1c885ad002a33d4a79827482cb1ccc6f6879480e3306c5c58070823b184449c837706ea01c449b8969136e130c87d8c45104101c660d897311ce18ac357825f04ba069200ec0bb023a13fc00e91270aca0ae4390926704ce469c0c984ab295a01d200ec0bb10be420407a801d1b5208948b5927704cd017e05d803f10be0944129811b022a017c0ea8071061601bc10f95850409058605d82c309fe03d425684af06aa49da08dc2d70405003605d802b013613e40b293352a22046c006841d22d605840fc826c823702ec27c8165266a00aca88885f06c6319c08d91a7193e1c841a48c2a81030b2c42f84f3058602041b18c67189a12b2114c2b51b75083676e9308826b025c14c40f381761a2c079820d1ffa00ac8b581350452475c1d142578176212c12b40698176457431f864728ae449c25984ad00ea2d7413183e700d23ef2062c0bb003e037c12a8b9f05ee0bac25980c500e9067e15182e5062503ee07d819e854702ec341863f22d632441a88bb90e6e0e8c39c41c1838202ea12bc2e70e0a095c6f542698a8a09a213ac27504e6136c1728ed6833f02ec08e819f05c20b5c35c40fb81760b2c42f811d0c1605ac39c80fb02161c8410f909081f7468c07d429981a645fc139810b01b21d046ff427d8fa604820f1c0bb1c2e1cbc42f811d1ffa4cfc7d189a903c6017c03a83e70d7908065e8820b01b6554410040f78d161ce453e8db301ee0944129805f00de107c234407190be05ac17081d4809b02ec42f804d04fa01c42fa8322824f1cd461c829b22ce0574acb955e81d302ec08380e90d16034c015812729e64c2214ac68b01a63aa4114813507060e8a083c68b01a60e246318106841b02ec34580d3029a0994114819d041a0bf2149c0bb065a1c120edc0bb10960b9c3828c3904aa417419690e3173e0b54145940f06ae443c03f823f07364f444184045817613cc5f580db095a55940ed8044851b02ec4258255173e091602e8242824b019c122812480cf02ec42482e70e0a30e40d980db00ce36d2134c2a50fed090605d884905ce1c140d18bad24a21c2c14d81b3282908c6050823083ff02ec70b8241173d032e0ff80cb04d1090602e86ef0486090213cc0530176016490c82cf27864fc2120c0bb0142559a0f4c0bb06b60bdc25984ad187e45741e2824100e9016e05d805b00b205b415d81e8807302ec08e8691005600e402d82bb27f21c841a691a706fe0f2201cc0bb00561a4408e885f0e062e7c19e803906ae09441e48f1919c9012e05d885f023a385c3818b9f06b615948ae84b3084601d41ef8647234e098c189831102d6012a122c0bb1c2e1c0c8f1402d807e00b210bc0bb06b60d4c31d8216807f02ec42f805b02da0b1c390803f234d00b605d802b00a61a4408e885f0e062e7c01c833d058a0d5c128802d084611143a941ff8176047470b82c30e062e7c1ad915d084607fc25941258d2203a40158125017600ac348916b173e4fe41a683cf1202091431f42698176385c3818b9f06b60bdc8f181a6831302ec27c8d37005630ac99a834d0312134c1e3821307ce4f442f991a70dd1015e05d8255173e0174138827301b64dbc9e3404f8176047402b83a7140230ac06d81630dca))) (q (q (ReplayFast.packedGroup 6 0x5ec3c78fa30b26138465a85ef12560d9c5df88d919ea19ac526851d01920f446188060804b005c009800700760a540d780cd01c21c5c04f86c9017a008429f80a70c921d5401680c302f6138465a8025125500b600b80eb0026001c01d8295035e03340708717013e1b7436f86c9017a008429f8487014e005413d8103084a086c2c284eb125624c443c8a1311b2319448b851d07b60c94043402180e6010400980a7000e008442f803f002a04f40618ffd00be00ac145816501ee060c29980fa8043005c00f809f002602f4081810f004203340d7867f04960302010c01301d2001a009c073000e004c536868300a205f413340138082004c03980070e6a0a6c0d98c390e0a05740d8910f0519007603a809f027212cc894833300ba28b40ce8b89044a26b4150815e802701040098073043e0b6c618826503e600663138019056d004e03980410026001c00a82431ffa08cc03a801d0326058a00ec13d000e0b0c00e82e3234e046c39b838d05f2114200ec007002a09cc160808f221e057412d401380e6010400b80eb021e040c05c87170272001c32487550026030c7fe816902f6048c11980f3015e033400e86a300a614e4012815712a2300c2ef80e71c45007600b80eb013e19fc021813901ca075c14c81e11156243c4db8a69185e0b3c1478273135603246b680ed0052059c1234013800e090c13d807d0e6e0e4467a823324d601d400981631bda084c1f6834f0d7a189c1354013856a08a417c84a70409003600b853f192e28d2003c073000e0074020800d004247d4003801f018612340b4801301061f4c0728619024a1c1406681a305d90086003800d0042004c0328040804302c49684013800e004c00ec1170081004e0208083013e19cc0068169018605bc00387d301ca007c61c82410192048c4b788c11c45003600380670081001e0398037017a004c38b80830042039400e80c3005a005c0098717004200240c380070476040c025800c803b003401b801d0082013e10f8253051100e60ba81e2806f01cc00b800d00261c5c0c380830042039400480070476040c0c6823d01a100863ed801d80e6005c00e80bd0026003438b8187010600dc061802101ca0024003823b0082040c01c802d819a1384054402180261c5c01b80c30b26003400e80bd090e029c05c818701061b94010885f005a013c06684e101ae19e41b88c0310f626e40d188211a820102027c083030e0034009801d006e0084025c039008100b600b85930a7e121c38587290e560cf406684e101ae19e41b88937127617bc46f8b8f066a3e9c44b829080431c5c087802d004100de00b8013003a003438b8187006e0024003823b0096040a01bc00d0026007401b804b809e010201bc0eb002e1c5c00686e50026007405e853f090e029c0c38103021e00b406684eb02ae21e45288499015e0ccc1668f1905be01041338c2b041205f2016c01701d6040c05e853f014e1a4478c8333037601ac7a7401d80e6005c01b8013001a1c5c0c38083003a00b406180e5001208ec081818d015500de38b800700e600b600686e523c6004c38b818701060074016810f004100b602580408043005c07580c30b261234066810302b614e489089371806237c0a48156803b004c00680370081004e0f980730e2e020c02980e5000e1864009801d0042042200ec0130106014c07286190e2e001c00480b9030e007408180218082008406180bd090a0034041803f005a04f407780cd058a19e410a9096804301cc0f9800d0e2e01540848013004101560f98013001a1c5c0c380830172014c0728009000e007408180218332010200ec0eb002e186405e80a70a9244d462c89ad134a25dc5ec86b111060744143899f140a3db2009c00d01960102006c073001a004c020821f04a6099c1168c30801b01c405c8013001a005c38b80c30b26020c04f8673017a121c29f86110272061c0b8822100aa24e41bb8063003a22dc0568b8f1eb60082031c2d1269245b202ac01701d6020c06187170b26061c04f81390a7e088424386110e521cac00e81a9117202b47c8894512ba033c1a18fa7116603e200ec0170b2614fc12f825d0042011c52680fd126e237c7d3400d80e2004c05c8063030e010400b80eb0106027c33980bd090e14fc2e6861102721d5400680cd035e070c00e8fef1e9e263c12f89310dba319402a401d817a03340e192828027018c03887170102030c24685930082020c04f86730056030c42f8611027a090c00e80cd0122425c3858013000d0206031809b0081018e00b8071013e1c5c081810f0a72161404087db00c501ae43c815680c701c43aa87170206043c0418187002e03ac04f86730172161429c86110272018c11d88171a061b7c36e89b9136e26f415082a51ada2fcc46f8d2304ca221c8b68f5b0c9e062c50f82351e1a0e84035406381d6005c05c85850a72027c09c87290e56018c36f86dd00d613c405b881b136e26f45fd8d23057e2f5a05bc0eb002e091c130816719f5018e00b80eb0e561ca404f86730b0a14e430881391b9206e44d589a5136e35b446c8de710362ebc0f78063112501ae00b80eb013e04e436f86dd020226dc4de8bfb1a463cd403580b68203005c07586dd0dbe379c40d824f051e091c4d781671ea9020600b8717030e0394003889a80e3) (ReplayFast.packedGroup 6 0x4e413e86a30172004405e8027019a06bc02984870a7e441400a90af135626943d586150c2e050c16c8d6d10f223742cb859908ca3b3c250888f00da011c04c80b5119e23540ec8fa1102a0a5a013c007002603ac00b8011017a1c5c04f813904fa014c01380c302f600ba013c7170022014c05c8041000e003400980eb002e02f404f86d304fa44144d588791ada14fc24381dd0272082c08181bb0b0a55cc7a7808b01e2050c059833b0f460222008c0730026001c00b8053004e033405c8717013e1b4c0ee827d0056030c0bd81ab05b20104009801701d6027c36980c301721c5c09c81c9005a0044a9889b7019e2fec0cb894c805b004c00b80eb01721c5c04f86d302720b3c4cf8273032e03240c0402b800e003401381350081009e03980530172010400680070e2e09f410080c302f6009c0818ffd005608cc07a8074804f004c00b80eb091a164c04f86d30272546c29c823b0372269438d89b711b2004428f899f03de03fc4ee8f6c804b1924006c00d00e5005600b8013013e02f40d7853f19cd00360208017000e004c006802501ca00540418c3905ce1c140648027019a0124081884b014209440db823f106215fc2d791150185009e0038015001a076c0098007002e020c00680150cee1c140d180250672007c0818105004e05bc0b481b5037225a2013c01f05260b741ac84f51e0604a413c80c6801b01040098007002e005400f800d018612340b7808d0272020c01280e50e1a186419c87d70e0a02e40d181b512d22fec4b98f7104d2097c12e81ec801b005c0098007011a04e4041802501ca1c3419c8015003e009c0668eff0206212c2d7800d09e6028c0a0813b0082001c42582e705660c42013c041002a30e406d9335004e13e42d784d2804f004c00b8007011a027c09c8083004a039438686190672005400f8103020a14e489985d508a60ccc0d6400d800e023404f8139004a039400a801f017a06bc0e1800c804b1f4c00a402181b2084c10640158082001c0098021002a033404187170e2a048401280e5004e04dc0614027802e004c003811f0106008401281870e2e1c5419c823b0206058c01c804e804b001c0098021002a033408f81210e2e061c04180a1004602f40128e41018500960038013002e03ac05380830e2a033433a80bd0a7e076424380a104a21a8c61587db063602e40e190bb1f6e206406a899f04de23dc4d589ad134a0f6c5f98d3511b238dc7ad8f41145d008e12181c6804301040038053002a033404187170242008c061802103e602e2011c007002e004c075811f002a020c066805301ca01240818717067219d409082270c321c540c38231009e029c05e815901723fdc140848b042228f44dc89b71d6a272c3d6891712e606544434021800e005c00980eb067219d407282270c320dc453091e1184e25a40058a32802b01040098017000e008c00a80830e2e1c5408f8121030e008419c8025014e02f429f910518b226ac1678bf304e2068c0fd4025848609140774021800e005c0098023002a020c38b8715023e04840c381ff014e02f433b853f004a030c2c9811102e6340c4dc89b70db61b645f988df1eb60082012c00703fe04bc0c44023808207cc003801701d6004c08f801502fe1c5c013805301ca04840418677044e186405e8187004a030c24280a70b9a0e7438a80b905020b6490c816d039a008c51983f91252260c2314027800e005c0298338804b083c0204015800e004c00b80eb01061c5c38a811f0242061c08180150b0a14e411d88170d7e1b0c36d86d9137226dc4de8c0317e6237c69181490cee340c7ad8021017a0b740618123091a2ef45e58c251312147404e89fe8043004c07581490e2a121c7d38119054e09fc51782830c36234200ac0410026001c00b80eb01be040c08f80830e2e1c54090818704aa03bc00a80a7017a152401080c302d247d40aa81cb054221e49eb82668043001c0098017020602f42a480a700ae014c16783392645005600b80070026047c08180830e2e1c5409081e903d619dc35f86ef018605a44c980e5037a4582009c0e3000f01cc0208021004a217c00380150d06004c026813d055a016c381808502d6067a012c007002a1a0c0128127008100960758017002602f40818549000e005434180a70eaa1c5c0878021018605ec0b491f5090a06840e590bb126e254c43c822b053a3ccc8298249073e093a010c007002a1a0c0a98040802b01040398017002602f4010853f090e027c0538007004a00ec066802d13561fdc15080150e2e1cd43e98127022e06cc0eb866d02b60a8a00ac0170026029c01280bd004214fc01d80cd005a26ac3fb8945035e00dc243809f000e202c0848015018605ec2c984e10bde147c28e8f4f0cfe0da408c892b12622efc5c48c65013a18bc01383fb1d3500ee01b80070d16049c069810f005603da01bc017004a004c05e80210a7e029c00387ef135600b4066868b006e049c38b402d90f200b40728d6d004a027c0098239017900de00b880b002602f429f80a70fde26945ec89ab1806001c0e28037018605ec562827706ce1c2c7024037820e001a016c017002602f4010853f014e001c14a81af038a3d3a012c017000e004c05e80210a7e121c05386bf0076038439782950e2e03340d780251066042400a813d0186)) (q (ReplayFast.packedGroup 6 0x1c00180010a6614fc29c80bd020613cc0e985af17d6011478084ad05ae03740a84003800e01e4020801700220064003800d003600840098003000a00040a680a7017a14fc69089af1a46269446c89ad1a6a26ac43c86231e8201cc12b8103028e06ec0184005803600640108013002e0034000814d017a14fc2438687000a06fc1c481c10e8e19a449783332a6a1912001c041001a0004343870b220206c401680728003010400380190012003400d8001000600cc12b80728003001c0ee80190fae004400980210012005c00d80eb001e027c09c8015017a14fc21489ad12ee2f6c1ea89ab1ada437c69a922f03ee2e6c10e8177134a23640eb8ce7067644cc20089b10006030c24680b90002288401581e6802b01cc02080070032003400480170036000c061848d02720b9c13982571ffa0a3408181690696517c1e8956c8007002400b8013003600440068019000e003c0eb81390006033463a8eff002a007e08181d300e5000e00381dd00321f5c0088017003600240108019001a03ac04f8139003e02f429f8429001e075c4d284870172288401180030205008e010801701d6004c00d858703e1003e00381dd0026004400c80210012005c00d80eb001e02f404f81390a7e10a44d58d6d1362121c389871103ae21ac67390df0676008c3d3802701861f5c05c8029031e28bc0cd802b897a1654514894c804f006c00b80110042004c00780bd013e04e429f8429135635b452e80cd0e16010400680190712088c67a82ab09b5008e01080130012005c00880190036027c00780bd03ae14fc6738139085226ac6b690df10d6269446c871303ce008c06187d7000303ac00d81790172097c0c880008047006c00b80210022006400480130272003c05e853f085226ac6b6809f21be075c0f3817919ce0cec52e80cd135e348c38987110fae005c00c800d003602f429f80b904be000c0238103038a161c870400f801e01ca00fc0110032003400980170036075c04f8023014a0ccc081853919cd003e0068019000e008401280170026002400d87130e22027c09c801f135626bc6b68d23005628b40078333004e0064003800d0042005c00d801301d61e9404f813900821f5c12b80b9020605a409180f1005214e446b402b800e0772007c00d0032001c0108025002e004c004801b003e26ac6b687130e22027c09c8a2d0666003c013c023019a074c0898102801f300c0208019000e003400d80c305ce09cc12b80c90206048c00740238032003400380a50309007e00980170036027ca8d8103001a0064003801d84ae010200dc01f003301040398011000e003401180190036007200cc073003a008c61882db043e0064132402383e60076008816300e6001c00880170012008400980b9003a008c05e80a70e2e01dc090802b018605ec013861f0c4200bc06686811b7e06ac16c8103007204bc7ff8037006900e6003801301d6005c05e81210e2e26e44db8c0317f6081c12c4037801a0b1416782d304e63fb4023808f0236096c04a403581de05f416382a904ce0af4095803505c6469c08d82f9040900d6003805904e23fe415d402f801a001c0088623073a1a1c128814b11d6080c03d8095028e0fe4117402b801a09ec15a839104ea134c09782630262036409980bf05f204541028f2f025604b4133402380e6001c008800d048603bc02e82f706b607e40f1827b018a01fc0d882d4803b004405c813903ae007405e8027004601ca013c0070022004c00b80eb0042002438b80770242030c0bd8485050208dc0e68fff04de26ac4d688bb12ee0a1c3584023800e003405e827b056a0e442698023012e02fa011c011001a001c07580130042005c13d82b50722134c26e809f0e2e01dc0908035020607740f882190a9233e4194401d817201cc008801301d6003400b8007004200240eb809f02721c5c03b81210046030c0bd8027019a31d40ef81ab05320b0c4c189b71ffa3a8c7ff899f04c223dc5cb801d06360f62013c0070026008400b80230186027c090871702c2040c0ee80bb14c9008e008800d000e004c0108017013e1c5c03b812103aa09ec08182b51aaa033463a84611f320a644c1402180220392004c00900231f6c3e9804100e6001c009800d004e00bc066871704fa008c05e8021018605ec24284e11a52014c008870b0e8239a406493088023005c00680210186014c2c980bd0a7e029c05c8011006e09b401582df112233d2015c00d000e0044136802b234e4c241388fed04c601bc099905b02d600f4030830f07ce05f2015c01100fe00ac077826b02fa268c13386bd07da0af201bc007001a004c00b80eb0a7e1214008827d2176198c06a836704de376c5624021801a004413d812f00fe1d042d6839104ea199c010863b04c5008e00680070022008c0ea8ffd04da085c034402f800e005c0068717002209f4343814d00a6082c05e84870a7e030c0398251005a1c2c08881c1217500b635d800c804f001c38b80df004e01cc003801700260334081825500a614e42c2802d014e02f40dd8487012605144aa82a110f22e34133402d801a0044077805d1fa2071c1ad82df005609ec8d381a704e2104c030402b801a01740d24027800e037c0398007001a004412a80ef1fa20bea008c7d30fb6001c075801700261c5c04f86d303ba) (q (ReplayFast.packedGroup 3 0x1ca000c00d0032001c00980090006033400280010f3a1e7c053800b001e243c4a9898300e6074c0088cc902050046010800d0032001c009802500361c4c3888003000a12dc06681d30206118474e88a50b0e1f22007c017003600840048bfb11be25cc14287f48003004c0108017000a34844d589ad10f234d44bb8001245e003c05e8011002e006c0758013000603341268a4e80230084004862103a21ac2007c01b001a00640038009002e004c00180cd00023bfc00f4001801e010400c8001052601ca007c0410042006c0098017004a003400c80030e261c44066810d0226040c09f810a800b005c00d800d0032) (ReplayFast.packedGroup 1 0x104039800d000e000412b80188003000400381048003006400187d70001000e00980030d020332000c019000e0034004801b000602e40008033003a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477974 : (runProg 6 (evenMask 217) (s2477974,get4 s2477974 0) p2477974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h12 h20 h28 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u84 := (R u20 Z951 20)
  have u92 := (R u28 Z1375 28)
  have u27 := (R u28 (R u20 (R u12 Z1383 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1389 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1392 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1395 12) 20) 28)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477974 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u125 Z3192 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u6 Z1077 6),Z3940,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1918 6),Z2478⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3341,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1433,(R Z4051 u26 26),Z1433,Z1433⟩,Z2062,(R u20 Z2666 20)⟩,⟨⟨(R Z601 u5 5),Z3637,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1616,Z4115,Z1616,Z1616⟩,Z2261,Z2800⟩,⟨⟨Z814,Z3826,Z814,Z814⟩,Z1774,Z2383,Z2896⟩⟩,⟨⟨⟨Z35,(R Z3237 u61 61),Z35,Z35⟩,⟨(R u7 Z1118 7),Z3965,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1951 70),(R u57 Z2506 57)⟩,⟨⟨(R u1 Z383 1),Z3410,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1481,(R Z4067 u27 27),Z1481,Z1481⟩,Z2142,(R Z2699 u84 84)⟩,⟨⟨(R u6 Z650 6),Z3686,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u1 Z1649 1),Z4131,(R u1 Z1649 1),(R u1 Z1649 1)⟩,(R Z2300 u61 61),Z2818⟩,⟨⟨(R Z897 u84 84),Z3866,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1801,Z2407,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3295,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1156 71),(R Z3986 u27 27),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1993 71),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z466,Z3483,Z466,Z466⟩,⟨Z1523,Z4083,Z1523,Z1523⟩,Z2192,Z2754⟩,⟨⟨(R u7 Z694 7),Z3733,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1707,Z4147,Z1707,Z1707⟩,Z2336,Z2844⟩,⟨⟨(R u28 (R u20 Z962 20) 28),Z3895,(R u28 (R u20 Z962 20) 28),(R u28 (R u20 Z962 20) 28)⟩,Z1837,Z2429,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3311,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1237 u26 26) u27 27),Z4002,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,Z2028,Z2639⟩,⟨⟨(R Z525 u76 76),Z3593,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1564,(R (R Z4099 u32 32) u60 60),Z1564,Z1564⟩,Z2225,Z2776⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,⟨Z1743,Z4163,Z1743,Z1743⟩,Z2361,Z2873⟩,⟨⟨Z1043,Z3922,Z1043,Z1043⟩,Z1880,Z2459,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3210 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1091 70),(R Z3949 u27 27),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1924 6),Z2484⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1440,(R Z4055 u26 26),Z1440,Z1440⟩,(R u57 Z2072 57),Z2678⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,⟨Z1623,Z4119,Z1623,Z1623⟩,(R Z2272 u76 76),Z2804⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3830,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1780,Z2388,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3245,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1127 7),Z3969,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1965 7),Z2561⟩,⟨⟨(R u65 Z399 65),Z3432,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1507 u26 26) u32 32),(R Z4071 u27 27),(R (R Z1507 u26 26) u32 32),(R (R Z1507 u26 26) u32 32)⟩,Z2158,Z2706⟩,⟨⟨(R u70 Z661 70),Z3696,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1661,Z4135,Z1661,Z1661⟩,(R u125 Z2310 125),Z2823⟩,⟨⟨(R u20 Z905 20),Z3875,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1820,Z2411,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3299,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1167,(R Z3990 u32 32),Z1167,Z1167⟩,(R u71 Z2000 71),Z2594⟩,⟨⟨Z474,Z3508,Z474,Z474⟩,⟨Z1530,(R Z4087 u60 60),Z1530,Z1530⟩,Z2196,Z2758⟩,⟨⟨(R u7 Z703 7),Z3749,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1720,Z4151,Z1720,Z1720⟩,Z2341,Z2853⟩,⟨⟨Z1006,(R Z3907 u26 26),Z1006,Z1006⟩,Z1848,Z2433,(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4006,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z2038,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u28 (R u12 Z537 12) 28),Z3602,(R u28 (R u12 Z537 12) 28),(R u28 (R u12 Z537 12) 28)⟩,⟨Z1569,Z4103,Z1569,Z1569⟩,(R u12 Z2232 12),Z2782⟩,⟨⟨Z768,Z3786,Z768,Z768⟩,⟨Z1748,Z4167,Z1748,Z1748⟩,Z2368,Z2881⟩,⟨⟨(R Z1055 u69 69),Z3927,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1886,Z2464,Z3172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3228,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1099 70),Z3955,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1938 70),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1451 u61 61),(R Z4059 u26 26),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2080 57),Z2685⟩,⟨⟨(R Z628 u69 69),Z3654,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1635 u92 92),Z4123,(R Z1635 u92 92),(R Z1635 u92 92)⟩,Z2276,Z2809⟩,⟨⟨(R u20 Z858 20),Z3837,(R u20 Z858 20),(R u20 Z858 20)⟩,Z1789,Z2393,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1142 71),(R Z3974 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1973 7),Z2565⟩,⟨⟨(R u12 Z422 12),Z3446,(R u12 Z422 12),(R u12 Z422 12)⟩,⟨Z1511,(R Z4075 u27 27),Z1511,Z1511⟩,(R (R Z2167 u105 105) u122 122),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3712,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4139,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,(R Z2324 u105 105),Z2835⟩,⟨⟨Z939,Z3879,Z939,Z939⟩,Z1825,Z2415,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3303,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1198,Z3994,Z1198,Z1198⟩,Z2005,Z2616⟩,⟨⟨Z487,Z3519,Z487,Z487⟩,⟨Z1549,(R Z4091 u32 32),Z1549,Z1549⟩,Z2214,Z2762⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1725,(R Z4155 u60 60),Z1725,Z1725⟩,Z2346,Z2857⟩,⟨⟨Z1022,Z3911,Z1022,Z1022⟩,Z1852,Z2442,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z4010 u60 60),(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,Z2045,Z2650⟩,⟨⟨Z583,Z3611,Z583,Z583⟩,⟨Z1573,Z4107,Z1573,Z1573⟩,(R u12 Z2241 12),Z2786⟩,⟨⟨(R Z787 u76 76),Z3801,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1754,Z2374,Z2885⟩,⟨⟨(R u6 Z1063 6),Z3932,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1895,Z2468,(R Z3180 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3233 u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z3960,Z1105,Z1105⟩,(R u70 Z1946 70),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u125 Z1458 125),(R Z4063 u27 27),(R u125 Z1458 125),(R u125 Z1458 125)⟩,Z2138,(R Z2695 u84 84)⟩,⟨⟨(R u6 Z641 6),Z3663,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1639 u92 92),Z4127,(R Z1639 u92 92),(R Z1639 u92 92)⟩,Z2291,Z2813⟩,⟨⟨Z889,Z3843,Z889,Z889⟩,Z1797,Z2398,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3272,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1150 71),Z3978,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1978 7),Z2580⟩,⟨⟨(R Z446 u26 26),Z3465,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨Z1518,Z4079,Z1518,Z1518⟩,Z2179,(R u125 Z2728 125)⟩,⟨⟨(R u70 Z677 70),Z3719,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1698,Z4143,Z1698,Z1698⟩,Z2332,Z2839⟩,⟨⟨(R Z948 u84 84),Z3883,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1830,Z2420,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3307,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1214 u84 84),Z3998,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z2019,Z2620⟩,⟨⟨Z516,Z3540,Z516,Z516⟩,⟨(R (R Z1559 u27 27) u32 32),(R Z4095 u32 32),(R (R Z1559 u27 27) u32 32),(R (R Z1559 u27 27) u32 32)⟩,(R Z2221 u123 123),Z2767⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1733,(R Z4159 u60 60),Z1733,Z1733⟩,Z2357,Z2862⟩,⟨⟨Z1032,Z3918,Z1032,Z1032⟩,(R Z1874 u5 5),Z2449,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4014,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2054,(R u20 Z2657 20)⟩,⟨⟨Z590,Z3627,Z590,Z590⟩,⟨Z1583,Z4111,Z1583,Z1583⟩,Z2254,Z2793⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1768,Z2379,Z2889⟩,⟨⟨(R u6 Z1071 6),Z3936,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1905,Z2473,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u125 Z3193 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1079,Z3942,Z1079,Z1079⟩,(R u6 Z1920 6),Z2479⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨Z1434,(R Z4052 u26 26),Z1434,Z1434⟩,Z2063,Z2674⟩,⟨⟨(R Z602 u5 5),Z3641,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1617,Z4116,Z1617,Z1617⟩,Z2263,Z2801⟩,⟨⟨(R u65 Z821 65),Z3827,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1775,Z2384,Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z3239 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1120 7),Z3966,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1952,Z2541⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1490,(R Z4068 u27 27),Z1490,Z1490⟩,Z2143,Z2700⟩,⟨⟨(R u6 Z651 6),Z3689,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u1 Z1650 1),Z4132,(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R Z2301 u61 61),Z2819⟩,⟨⟨Z898,Z3868,Z898,Z898⟩,Z1804,Z2408,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3296,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1158,Z3987,Z1158,Z1158⟩,(R u71 Z1994 71),(R Z2590 u113 113)⟩,⟨⟨(R Z468 u76 76),Z3486,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1525,Z4084,Z1525,Z1525⟩,Z2193,Z2755⟩,⟨⟨(R u7 Z695 7),Z3735,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1710,Z4148,Z1710,Z1710⟩,Z2337,Z2845⟩,⟨⟨(R u28 (R u20 Z965 20) 28),Z3896,(R u28 (R u20 Z965 20) 28),(R u28 (R u20 Z965 20) 28)⟩,Z1839,Z2430,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3312,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1312,Z4003,Z1312,Z1312⟩,Z2033,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u12 Z528 12),Z3594,(R u12 Z528 12),(R u12 Z528 12)⟩,⟨Z1565,(R Z4100 u32 32),Z1565,Z1565⟩,(R u12 Z2227 12),Z2779⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,⟨Z1744,Z4164,Z1744,Z1744⟩,Z2362,Z2875⟩,⟨⟨(R Z1051 u69 69),Z3923,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1881,Z2460,Z3169⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1093 70),(R Z3950 u27 27),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1925 6),Z2485⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1442,(R Z4056 u26 26),Z1442,Z1442⟩,(R u57 Z2074 57),Z2679⟩,⟨⟨Z618,Z3651,Z618,Z618⟩,⟨Z1627,(R Z4120 u60 60),Z1627,Z1627⟩,(R Z2273 u76 76),Z2806⟩,⟨⟨Z845,Z3831,Z845,Z845⟩,Z1783,Z2389,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u125 Z3251 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1130 7),Z3971,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1967 7),Z2562⟩,⟨⟨(R u65 Z405 65),Z3433,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1508,(R Z4072 u27 27),Z1508,Z1508⟩,Z2161,Z2710⟩,⟨⟨(R u70 Z664 70),Z3707,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u65 Z1670 65),Z4136,(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R u125 Z2312 125),Z2824⟩,⟨⟨(R Z924 u27 27),Z3876,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1822,Z2412,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3300,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u20 Z1170 20),Z3991,(R u20 Z1170 20),(R u20 Z1170 20)⟩,(R u71 Z2002 71),Z2595⟩,⟨⟨(R u12 Z475 12),Z3509,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1531,Z4088,Z1531,Z1531⟩,Z2201,Z2759⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1721,Z4152,Z1721,Z1721⟩,Z2342,Z2854⟩,⟨⟨Z1009,(R Z3908 u26 26),Z1009,Z1009⟩,Z1849,Z2434,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3318,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4007,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2039,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u28 (R u12 Z539 12) 28),Z3603,(R u28 (R u12 Z539 12) 28),(R u28 (R u12 Z539 12) 28)⟩,⟨Z1570,Z4104,Z1570,Z1570⟩,Z2234,Z2783⟩,⟨⟨Z775,Z3787,Z775,Z775⟩,Z1749,Z2369,Z2882⟩,⟨⟨(R Z1056 u69 69),Z3928,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1889,Z2465,Z3177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3230,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1100 70),Z3957,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1940 70),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1452 u61 61),(R (R Z4060 u26 26) u60 60),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2081 57),Z2687⟩,⟨⟨(R Z630 u69 69),Z3656,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1636 u92 92),Z4124,(R Z1636 u92 92),(R Z1636 u92 92)⟩,Z2278,Z2810⟩,⟨⟨Z876,Z3839,Z876,Z876⟩,Z1794,Z2394,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3264,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1144 71),Z3975,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1974 7),Z2566⟩,⟨⟨(R u12 Z425 12),Z3456,(R u12 Z425 12),(R u12 Z425 12)⟩,⟨Z1512,(R Z4076 u27 27),Z1512,Z1512⟩,(R (R Z2168 u105 105) u122 122),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3713,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1693,Z4140,Z1693,Z1693⟩,Z2329,Z2836⟩,⟨⟨Z942,Z3880,Z942,Z942⟩,Z1826,Z2416,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3304,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1204,Z3995,Z1204,Z1204⟩,Z2011,Z2617⟩,⟨⟨(R Z500 u27 27),Z3521,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1550,(R Z4092 u32 32),Z1550,Z1550⟩,(R (R Z2217 u105 105) u123 123),Z2764⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1727,Z4156,Z1727,Z1727⟩,Z2348,Z2858⟩,⟨⟨(R Z1025 u5 5),(R Z3913 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1860,Z2443,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4011,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,Z2048,(R u20 Z2651 20)⟩,⟨⟨Z584,Z3612,Z584,Z584⟩,⟨Z1578,Z4108,Z1578,Z1578⟩,Z2250,Z2790⟩,⟨⟨(R Z791 u76 76),Z3803,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1758,Z2376,Z2886⟩,⟨⟨(R u6 Z1065 6),(R Z3933 u60 60),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1900 u69 69),Z2469,(R Z3181 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3234 u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z3961,Z1110,Z1110⟩,(R u70 Z1947 70),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z376 1),Z3401,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u125 Z1469 125),(R (R Z4064 u27 27) u32 32),(R u125 Z1469 125),(R u125 Z1469 125)⟩,Z2139,(R Z2696 u84 84)⟩,⟨⟨(R u6 Z644 6),Z3665,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1640,Z4128,Z1640,Z1640⟩,Z2294,Z2814⟩,⟨⟨(R Z892 u84 84),Z3847,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1798,Z2399,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3278,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1152 71),(R Z3983 u26 26),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1979,Z2583⟩,⟨⟨Z453,Z3467,Z453,Z453⟩,⟨Z1519,Z4080,Z1519,Z1519⟩,Z2188,(R u125 Z2734 125)⟩,⟨⟨(R u70 Z679 70),Z3721,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1701,(R Z4144 u60 60),Z1701,Z1701⟩,Z2333,Z2840⟩,⟨⟨(R u20 Z952 20),Z3884,(R u20 Z952 20),(R u20 Z952 20)⟩,Z1831,Z2421,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3308,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1215 u84 84),Z3999,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z2022,Z2626⟩,⟨⟨Z519,Z3559,Z519,Z519⟩,⟨Z1561,(R Z4096 u32 32),Z1561,Z1561⟩,(R (R Z2222 u105 105) u123 123),Z2768⟩,⟨⟨(R u71 Z729 71),Z3763,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1736,Z4160,Z1736,Z1736⟩,Z2358,Z2865⟩,⟨⟨Z1035,Z3919,Z1035,Z1035⟩,(R Z1875 u5 5),Z2456,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1428,(R (R Z4048 u26 26) u27 27),Z1428,Z1428⟩,Z2059,Z2659⟩,⟨⟨Z592,Z3632,Z592,Z592⟩,⟨Z1584,Z4112,Z1584,Z1584⟩,Z2255,Z2794⟩,⟨⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1769,Z2380,Z2891⟩,⟨⟨(R u6 Z1073 6),Z3937,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1909 6),Z2474,(R u125 Z3186 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u125 Z3194 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u70 Z1086 70),(R Z3947 u26 26),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1921 6),Z2482⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1436,(R Z4053 u26 26),Z1436,Z1436⟩,(R u57 Z2067 57),Z2675⟩,⟨⟨Z607,Z3642,Z607,Z607⟩,⟨Z1621,Z4117,Z1621,Z1621⟩,Z2266,Z2802⟩,⟨⟨(R u65 Z824 65),Z3828,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1777,Z2385,Z2898⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z3240 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1122 7),Z3967,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1958,Z2547⟩,⟨⟨Z391,Z3425,Z391,Z391⟩,⟨Z1491,(R Z4069 u27 27),Z1491,Z1491⟩,Z2154,Z2701⟩,⟨⟨(R u6 Z653 6),Z3690,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u1 Z1653 1),Z4133,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R Z2302 u61 61),Z2820⟩,⟨⟨(R u20 Z899 20),Z3873,(R u20 Z899 20),(R u20 Z899 20)⟩,Z1810,Z2409,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3297,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1163,Z3988,Z1163,Z1163⟩,(R u71 Z1997 71),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z469 u76 76),Z3498,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1526,Z4085,Z1526,Z1526⟩,Z2194,Z2756⟩,⟨⟨(R u7 Z700 7),Z3737,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1716,Z4149,Z1716,Z1716⟩,Z2339,Z2849⟩,⟨⟨(R u20 Z974 20),Z3900,(R u20 Z974 20),(R u20 Z974 20)⟩,Z1842,Z2431,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3313,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4004,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,Z2034,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u12 Z532 12),Z3595,(R u12 Z532 12),(R u12 Z532 12)⟩,⟨Z1566,(R Z4101 u32 32),Z1566,Z1566⟩,Z2228,Z2780⟩,⟨⟨(R u12 Z746 12),Z3782,(R u12 Z746 12),(R u12 Z746 12)⟩,⟨Z1745,(R Z4165 u60 60),Z1745,Z1745⟩,Z2366,Z2879⟩,⟨⟨(R Z1053 u69 69),Z3925,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1883,Z2461,Z3170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1095 70),Z3951,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1926,Z2486⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1445,(R Z4057 u26 26),Z1445,Z1445⟩,(R u57 Z2076 57),Z2681⟩,⟨⟨Z619,Z3652,Z619,Z619⟩,⟨Z1628,Z4121,Z1628,Z1628⟩,(R Z2274 u76 76),Z2807⟩,⟨⟨(R u20 Z846 20),Z3833,(R u20 Z846 20),(R u20 Z846 20)⟩,Z1784,Z2390,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u125 Z3252 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1132,Z3972,Z1132,Z1132⟩,(R u7 Z1968 7),Z2563⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3434,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1509,(R Z4073 u27 27),Z1509,Z1509⟩,(R (R Z2164 u105 105) u122 122),Z2712⟩,⟨⟨(R u70 Z667 70),Z3708,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u65 Z1673 65),(R Z4137 u60 60),(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R u125 Z2316 125),Z2829⟩,⟨⟨Z935,Z3877,Z935,Z935⟩,Z1823,Z2413,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3301,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u20 Z1176 20),Z3992,(R u20 Z1176 20),(R u20 Z1176 20)⟩,(R u71 Z2003 71),Z2606⟩,⟨⟨(R u12 Z478 12),Z3510,(R u12 Z478 12),(R u12 Z478 12)⟩,⟨Z1532,Z4089,Z1532,Z1532⟩,Z2203,Z2760⟩,⟨⟨Z709,Z3756,Z709,Z709⟩,⟨Z1722,Z4153,Z1722,Z1722⟩,Z2343,Z2855⟩,⟨⟨Z1013,(R Z3909 u27 27),Z1013,Z1013⟩,Z1850,Z2435,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4008,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2040,Z2647⟩,⟨⟨(R u12 Z549 12),Z3606,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1571,Z4105,Z1571,Z1571⟩,(R u12 Z2236 12),Z2784⟩,⟨⟨Z781,Z3789,Z781,Z781⟩,Z1751,Z2371,Z2883⟩,⟨⟨Z1057,Z3929,Z1057,Z1057⟩,Z1890,Z2466,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1102 70),Z3958,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1941 70),(R u57 Z2496 57)⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨(R Z1453 u61 61),(R Z4061 u26 26),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2083 57),Z2690⟩,⟨⟨Z633,Z3658,Z633,Z633⟩,⟨Z1637,Z4125,Z1637,Z1637⟩,Z2281,Z2811⟩,⟨⟨Z878,Z3840,Z878,Z878⟩,Z1795,Z2395,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3266,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1146 71),Z3976,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1976 7),Z2567⟩,⟨⟨Z428,Z3458,Z428,Z428⟩,⟨Z1513,(R Z4077 u32 32),Z1513,Z1513⟩,(R Z2169 u122 122),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3716,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1695,Z4141,Z1695,Z1695⟩,Z2330,Z2837⟩,⟨⟨(R Z945 u84 84),Z3881,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1827,Z2418,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3305,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1210 u84 84),Z3996,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z2016,Z2618⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨(R (R Z1555 u27 27) u32 32),(R Z4093 u32 32),(R (R Z1555 u27 27) u32 32),(R (R Z1555 u27 27) u32 32)⟩,(R (R Z2219 u105 105) u123 123),Z2765⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1730,Z4157,Z1730,Z1730⟩,Z2353,Z2859⟩,⟨⟨(R Z1027 u5 5),Z3915,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1866,Z2444,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z4012,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,Z2049,Z2653⟩,⟨⟨Z586,Z3613,Z586,Z586⟩,⟨Z1579,Z4109,Z1579,Z1579⟩,Z2251,Z2791⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,Z1760,Z2377,Z2887⟩,⟨⟨(R u6 Z1067 6),(R Z3934 u60 60),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1901 u69 69),Z2470,(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3235 u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1113 7),Z3962,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1949 70),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z379 1),Z3405,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u125 Z1470 125),(R Z4065 u27 27),(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2140,(R Z2697 u84 84)⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u1 Z1644 1),(R Z4129 u60 60),(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R Z2297 u61 61),Z2815⟩,⟨⟨(R Z894 u84 84),Z3854,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1799,Z2401,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3291,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1153 71),(R Z3984 u26 26),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1988 71),Z2586⟩,⟨⟨Z454,Z3479,Z454,Z454⟩,⟨Z1520,Z4081,Z1520,Z1520⟩,Z2189,(R Z2749 u113 113)⟩,⟨⟨Z686,Z3722,Z686,Z686⟩,⟨Z1704,Z4145,Z1704,Z1704⟩,Z2334,Z2841⟩,⟨⟨(R u28 (R u20 Z956 20) 28),Z3885,(R u28 (R u20 Z956 20) 28),(R u28 (R u20 Z956 20) 28)⟩,Z1833,Z2425,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3309,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u57 Z1234 57),Z4000,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2023,Z2627⟩,⟨⟨(R Z521 u76 76),Z3589,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1562,(R Z4097 u32 32),Z1562,Z1562⟩,Z2223,Z2770⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1741,Z4161,Z1741,Z1741⟩,Z2359,Z2867⟩,⟨⟨Z1037,Z3920,Z1037,Z1037⟩,(R Z1878 u5 5),Z2457,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1430,(R Z4049 u26 26),Z1430,Z1430⟩,Z2060,(R u20 Z2660 20)⟩,⟨⟨Z596,Z3633,Z596,Z596⟩,⟨Z1586,Z4113,Z1586,Z1586⟩,Z2257,Z2796⟩,⟨⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1772,Z2381,Z2892⟩,⟨⟨(R u6 Z1074 6),Z3938,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1912 6),Z2475,(R u125 Z3187 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3198,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1089 70),(R Z3948 u26 26),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1923 6),Z2483⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1439,(R Z4054 u26 26),Z1439,Z1439⟩,(R u57 Z2070 57),Z2676⟩,⟨⟨Z609,Z3644,Z609,Z609⟩,⟨Z1622,Z4118,Z1622,Z1622⟩,(R Z2271 u76 76),Z2803⟩,⟨⟨(R u65 Z830 65),Z3829,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1778,Z2386,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z3241 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1124 7),Z3968,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1962 7),Z2560⟩,⟨⟨(R u65 Z396 65),Z3430,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1502 u26 26) u32 32),(R Z4070 u27 27),(R (R Z1502 u26 26) u32 32),(R (R Z1502 u26 26) u32 32)⟩,Z2156,Z2703⟩,⟨⟨Z656,Z3691,Z656,Z656⟩,⟨(R u1 Z1659 1),Z4134,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R u125 Z2305 125),Z2821⟩,⟨⟨(R u20 Z902 20),Z3874,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1811,Z2410,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3298,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u20 Z1164 20),(R Z3989 u32 32),(R u20 Z1164 20),(R u20 Z1164 20)⟩,(R u71 Z1999 71),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z473 u76 76),Z3501,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1529,Z4086,Z1529,Z1529⟩,Z2195,Z2757⟩,⟨⟨(R u7 Z701 7),Z3739,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1718,(R Z4150 u60 60),Z1718,Z1718⟩,Z2340,Z2850⟩,⟨⟨Z1004,Z3902,Z1004,Z1004⟩,Z1847,Z2432,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3314,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4005,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,Z2035,(R Z2643 u113 113)⟩,⟨⟨(R u28 (R u12 Z533 12) 28),Z3596,(R u28 (R u12 Z533 12) 28),(R u28 (R u12 Z533 12) 28)⟩,⟨Z1567,Z4102,Z1567,Z1567⟩,(R u12 Z2230 12),Z2781⟩,⟨⟨(R u12 Z752 12),Z3784,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨Z1746,(R Z4166 u60 60),Z1746,Z1746⟩,Z2367,Z2880⟩,⟨⟨(R Z1054 u69 69),Z3926,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1884,Z2462,Z3171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3219,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1097 70),(R Z3953 u32 32),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1935 70),Z2487⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1450 u61 61),(R Z4058 u26 26),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2078 57),Z2684⟩,⟨⟨(R Z627 u69 69),Z3653,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1634 u92 92),Z4122,(R Z1634 u92 92),(R Z1634 u92 92)⟩,(R Z2275 u76 76),Z2808⟩,⟨⟨(R u20 Z849 20),Z3835,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1786,Z2392,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3253 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1139 71),(R Z3973 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1971 7),Z2564⟩,⟨⟨Z421,Z3441,Z421,Z421⟩,⟨Z1510,(R (R Z4074 u27 27) u60 60),Z1510,Z1510⟩,(R (R Z2166 u105 105) u122 122),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3710,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u65 Z1679 65),Z4138,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R u125 Z2318 125),Z2833⟩,⟨⟨Z937,Z3878,Z937,Z937⟩,Z1824,Z2414,(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1191,Z3993,Z1191,Z1191⟩,(R u71 Z2004 71),Z2615⟩,⟨⟨(R u12 Z481 12),Z3514,(R u12 Z481 12),(R u12 Z481 12)⟩,⟨Z1534,(R Z4090 u32 32),Z1534,Z1534⟩,Z2205,Z2761⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1724,Z4154,Z1724,Z1724⟩,Z2345,Z2856⟩,⟨⟨Z1019,(R Z3910 u27 27),Z1019,Z1019⟩,Z1851,Z2437,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1365,(R Z4009 u60 60),Z1365,Z1365⟩,Z2043,Z2648⟩,⟨⟨Z580,Z3610,Z580,Z580⟩,⟨Z1572,Z4106,Z1572,Z1572⟩,(R u12 Z2238 12),Z2785⟩,⟨⟨(R Z786 u76 76),Z3791,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1752,Z2372,Z2884⟩,⟨⟨(R u6 Z1060 6),Z3931,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1892,Z2467,(R Z3179 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3232 u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1103 70),Z3959,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1944 70),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1454 u61 61),(R Z4062 u26 26),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2117,Z2694⟩,⟨⟨(R u6 Z638 6),Z3661,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1638 u92 92),Z4126,(R Z1638 u92 92),(R Z1638 u92 92)⟩,Z2285,Z2812⟩,⟨⟨Z880,Z3841,Z880,Z880⟩,Z1796,Z2396,Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3267,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1148 71),Z3977,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1977 7),Z2579⟩,⟨⟨(R u12 Z434 12),Z3463,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1514,Z4078,Z1514,Z1514⟩,Z2170,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3718,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1696,Z4142,Z1696,Z1696⟩,Z2331,Z2838⟩,⟨⟨(R Z947 u84 84),Z3882,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1828,Z2419,(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3306,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1212 u84 84),Z3997,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z2017,Z2619⟩,⟨⟨Z513,Z3531,Z513,Z513⟩,⟨(R (R Z1556 u27 27) u32 32),(R Z4094 u32 32),(R (R Z1556 u27 27) u32 32),(R (R Z1556 u27 27) u32 32)⟩,(R (R Z2220 u105 105) u123 123),Z2766⟩,⟨⟨(R u71 Z723 71),Z3761,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1731,Z4158,Z1731,Z1731⟩,Z2356,Z2860⟩,⟨⟨Z1031,Z3917,Z1031,Z1031⟩,Z1869,Z2446,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1373 u92 92) u123 123),Z4013,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,Z2051,(R u20 Z2654 20)⟩,⟨⟨Z587,Z3620,Z587,Z587⟩,⟨Z1582,(R Z4110 u60 60),Z1582,Z1582⟩,Z2252,Z2792⟩,⟨⟨(R u1 Z798 1),Z3806,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1763,Z2378,Z2888⟩,⟨⟨(R u6 Z1069 6),Z3935,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1902 u69 69),Z2471,(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3236,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1116 7),Z3963,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1950 70),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z382 1),Z3407,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1475 u89 89),(R Z4066 u27 27),(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2141,(R Z2698 u84 84)⟩,⟨⟨(R u6 Z648 6),Z3675,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u1 Z1647 1),Z4130,(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R Z2299 u61 61),Z2817⟩,⟨⟨(R Z895 u84 84),Z3861,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1800,Z2404,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3292,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1155 71),(R Z3985 u27 27),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1991 71),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z457,Z3481,Z457,Z457⟩,⟨Z1522,Z4082,Z1522,Z1522⟩,Z2191,Z2753⟩,⟨⟨(R u7 Z688 7),Z3724,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1705,Z4146,Z1705,Z1705⟩,Z2335,Z2843⟩,⟨⟨(R u28 (R u20 Z959 20) 28),Z3886,(R u28 (R u20 Z959 20) 28),(R u28 (R u20 Z959 20) 28)⟩,Z1836,Z2427,Z3095⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3310,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u57 Z1235 57),Z4001,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2025,Z2630⟩,⟨⟨(R Z522 u76 76),Z3591,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1563,(R Z4098 u32 32),Z1563,Z1563⟩,Z2224,Z2771⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1742,(R Z4162 u60 60),Z1742,Z1742⟩,Z2360,Z2869⟩,⟨⟨Z1041,Z3921,Z1041,Z1041⟩,Z1879,Z2458,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1431,(R (R Z4050 u26 26) u32 32),Z1431,Z1431⟩,Z2061,(R u20 Z2663 20)⟩,⟨⟨Z599,Z3635,Z599,Z599⟩,⟨Z1615,Z4114,Z1615,Z1615⟩,Z2260,Z2797⟩,⟨⟨(R u1 Z809 1),Z3825,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1773,Z2382,Z2895⟩,⟨⟨(R u6 Z1076 6),Z3939,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1915 6),Z2476,(R u125 Z3188 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477974 ok2477974)
