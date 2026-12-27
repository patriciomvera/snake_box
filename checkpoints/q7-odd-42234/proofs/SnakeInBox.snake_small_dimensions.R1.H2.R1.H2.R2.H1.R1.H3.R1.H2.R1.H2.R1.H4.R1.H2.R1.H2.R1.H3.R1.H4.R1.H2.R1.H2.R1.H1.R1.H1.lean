import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9224444023324234301610) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 3178833) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026805) (lf 128656283091016) (lf 35738222026805) (lf 35738222026805)) (lf 8043744303020015894674)) (node (node (lf 1433759) (lf 9372026984762365821102) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 12885426181) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1581121) (lf 136903762043081)) (node (node (lf 118208171532435) (lf 16980590780) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 10201735192) (lf 106114751783081) (lf 106114751783081)) (lf 56630687899719) (lf 140202699579551)) (node (node (lf 12684861595) (lf 3522841) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 131952670539816) (lf 35737953558553) (lf 35737953558553)) (lf 1053962173398212802) (lf 1044962122311188646))) (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 3359079) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557138605) (lf 123159664394326) (lf 106115557138605) (lf 106115557138605)) (lf 12617996333166656798742)) (node (node (lf 10134659219) (lf 132507057856689) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 15704342533) (lf 102816082649251) (lf 102816082649251)) (lf 106115288670369) (lf 9150593986187843141784)) (node (node (lf 84628054252200188107210760) (lf 8523817057) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12282388643) (lf 14362484822) (lf 12282388643) (lf 12282388643)) (lf 8486430125394151096454) (lf 1013431976446263456)) (node (node (lf 10671579287) (lf 3424553) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 136351522422836) (lf 101717107974313) (lf 101717107974313)) (lf 5302214727) (lf 62129454227497))) (node (node (node (lf 110512261243017) (lf 62129856929895) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 3506545) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244511) (lf 125359358771296) (lf 35738356244511) (lf 35738356244511)) (lf 999917878962176150)) (node (node (lf 83418980840616371454885892) (lf 991333) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 12080021511) (lf 12685025453) (lf 12685025453)) (lf 14161600707) (lf 9224371956382669815962)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 2064529) (lf 101716973625493) (lf 101716973625493)) (lf 128107132035271) (lf 6778560549)) (node (node (lf 106113677910169) (lf 3424567) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184553) (lf 139650191573046) (lf 136902151184553) (lf 136902151184553)) (lf 8781650092566125297862) (lf 136904835915945))) (node (node (node (lf 1679493) (lf 132507192090799) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678565896) (lf 1089543) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200686117047) (lf 16913317990) (lf 140200686117047) (lf 140200686117047)) (lf 66526963769429)) (node (node (lf 17044108140563) (lf 136904768684216) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040468655) (lf 15033491552) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 69825364418591)) (node (node (lf 102814874558611) (lf 3244303) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957927) (lf 131951596797976) (lf 101717107957927) (lf 101717107957927)) (lf 58829979607107) (lf 1892455)) (node (node (lf 12013838499) (lf 3178821) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559987) (lf 117660629778496) (lf 105016045559987) (lf 105016045559987)) (lf 132506252353741) (lf 9150666052579047833768)))) (node (node (node (node (lf 1204357) (lf 62129722712165) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3424599) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504349) (lf 139651399532616) (lf 33539064504349) (lf 33539064504349)) (lf 119311307530437)) (node (node (lf 139273) (lf 62129856946257) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 14227767301) (lf 1400875) (lf 1400875)) (lf 4362575905) (lf 136904298930389)) (node (node (lf 7895918115861830975622) (lf 8523604031) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 12080783412) (lf 132503030833321) (lf 132503030833321)) (lf 98531217821735768159698950) (lf 9371950412022486253726)) (node (node (lf 846764701413228692) (lf 3408159) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 66524279136281) (lf 100067638165556) (lf 66524279136281) (lf 66524279136281)) (lf 5436448837) (lf 62129454243941))) (node (node (node (lf 1220741) (lf 132507057823917) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 3506535) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472861) (lf 131955757547606) (lf 139101174472861) (lf 139101174472861)) (lf 1540282755446259734)) (node (node (lf 10403111059) (lf 1085498367919587504) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 16643981317) (lf 837765199746654370) (lf 837765199746654370)) (lf 869299194305052832) (lf 1558297154224209946)) (node (node (lf 101715094462613) (lf 8523620417) (lf 101715094462613) (lf 101715094462613)) (node (lf 6863008549520194945170) (lf 15033573472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1646665) (lf 123709555343520)) (node (node (lf 14966579351) (lf 3195179) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (lf 7449862223) (lf 66528037642313))) (node (node (node (lf 237585) (lf 69826572574823) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 3187075) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 34638576148527) (lf 136354475212896) (lf 34638576148527) (lf 34638576148527)) (lf 1777753)) (node (node (lf 117108525670547) (lf 827445) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 12483354682) (lf 15906349229) (lf 15906349229)) (lf 8338874188302428700867) (lf 1567305452520833052)) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 828761849185206420) (lf 98966247473176) (lf 828761849185206420) (lf 828761849185206420)) (lf 128107668906181) (lf 128108474425509)) (node (node (lf 123705863938201) (lf 3359035) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150449853405433594024) (lf 117660227125306) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62128917192783) (lf 132506789388457))) (node (node (node (lf 918828892453732484) (lf 140203907735759) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 1089553) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911309471) (lf 16913350762) (lf 105015911309471) (lf 105015911309471)) (lf 66526426865689)) (node (node (lf 47830836387863) (lf 16980599003) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 15436144742) (lf 12819226791) (lf 12819226791)) (lf 125908377247941) (lf 123710025195679)) (node (node (lf 120407194820755) (lf 3391763) (lf 120407194820755) (lf 120407194820755)) (node (lf 7010591510958326464662) (lf 98967321215016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 129206509478091) (lf 1612345848116068390)) (node (node (lf 15235080355) (lf 3227975) (lf 15235080355) (lf 15235080355)) (node (lf 103916399648923) (lf 126456722931776) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609906966672) (lf 1630363545496281162)))) (node (node (node (node (lf 1335431) (lf 13429734148748914294828) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3391835) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187757) (lf 125358553464916) (lf 106115557187757) (lf 106115557187757)) (lf 118761551708356)) (node (node (lf 1187977) (lf 111225344864161882050265136) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 14630469637) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 136903762026649)) (node (node (lf 1253401) (lf 140204578693311) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 12483436602) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393167559) (lf 794705)) (node (node (lf 2080595991) (lf 3277089) (lf 2080595991) (lf 2080595991)) (node (lf 31339638497305) (lf 116560312827956) (lf 31339638497305) (lf 31339638497305)) (lf 15906480331) (lf 66528037642343))) (node (node (node (lf 188423) (lf 139104127590573) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3441003) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298023808194401697964) (lf 123159932829786) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122610110881991)) (node (node (lf 14161240211) (lf 1085497268139327664) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 17046683653) (lf 7315234859) (lf 7315234859)) (lf 4765294659) (lf 122610245001371)) (node (node (lf 119307280507017) (lf 7584096321) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447603) (lf 15436226662) (lf 103916265447603) (lf 103916265447603)) (lf 99135754491495030974873608) (lf 15369789603)) (node (node (lf 35736342749209) (lf 3522863) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297241) (lf 119858981978166) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 132506789404901))) (node (node (node (lf 368645) (lf 61030076833839) (lf 368645) (lf 368645)) (node (lf 57727649128487) (lf 3383707) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 128658162139236) (lf 69823216705567) (lf 69823216705567)) (lf 48934106603545)) (node (node (lf 117110136316053) (lf 991337) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 13422878792) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 53332690034719)) (node (node (lf 50029859659795) (lf 3383707) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638441930775) (lf 109961363914776) (lf 34638441930775) (lf 34638441930775)) (lf 7969930299079227113608) (lf 130307766132901)) (node (node (lf 8264866511433774596240) (lf 3522875) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405299277976) (lf 126456320278586) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 101553901350691461298487312) (lf 136905372803273))) (node (node (node (lf 647215) (lf 131407411994799) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 11274616837) (lf 101716705222821) (lf 101716705222821)) (node (lf 140200551833775) (lf 139654083887216) (lf 140200551833775) (lf 140200551833775)) (lf 66526426767385)) (node (node (lf 84023517546408279781031942) (lf 17114816699) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 16107233392) (lf 1450033) (lf 1450033)) (lf 8412670172895966150788) (lf 140202833862863)) (node (node (lf 981871590655615122) (lf 3211543) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855785096552431766) (lf 109962437656616) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 24741763391523) (lf 3424585) (lf 24741763391523) (lf 24741763391523)) (node (lf 102816351084699) (lf 16913006656) (lf 102816351084699) (lf 102816351084699)) (lf 14698586323) (lf 131407546245347)))) (node (node (node (node (lf 1597603) (lf 132507057873069) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3375461) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665309) (lf 136353669906516) (lf 103916399665309) (lf 103916399665309)) (lf 117112082825364)) (node (node (lf 1204243) (lf 132507192074449) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 15301640197) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 136903761928345)) (node (node (lf 48930482233353) (lf 140204511576254) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550840499) (lf 13422960712) (lf 12550840499) (lf 12550840499)) (lf 127007486173379) (lf 123710025179297)) (node (node (lf 10805829787) (lf 3227943) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023593) (lf 125356405981236) (lf 66524816023593) (lf 66524816023593)) (lf 1062963875027697860) (lf 66527500754985))) (node (node (node (lf 1237127) (lf 9298240007368015970476) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 3408241) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808193998979228) (lf 131956025983066) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122609976631447)) (node (node (lf 29138736029715) (lf 1859795) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 10200743943) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 999919527894007962)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 103915996995733) (lf 16107315312) (lf 103915996995733) (lf 103915996995733)) (lf 114912455614661) (lf 15772442819)) (node (node (lf 53330676293657) (lf 3424565) (lf 53330676293657) (lf 53330676293657)) (node (lf 101716973658265) (lf 128655075131446) (lf 101716973658265) (lf 101716973658265)) (lf 16040714443) (lf 136905372803303))) (node (node (node (lf 1417361) (lf 69826438291503) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582308) (lf 3506559) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405471) (lf 139653278580836) (lf 106115691405471) (lf 106115691405471)) (lf 66526426882121)) (node (node (lf 7822230218758660702340) (lf 16712007896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122169894) (lf 14362402902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111478853827) (lf 52232909938719)) (node (node (lf 10404368998033204142098) (lf 3293453) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861782) (lf 123155503644696) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8560262142083443753096) (lf 1062977070778040484)) (node (node (lf 2617548835) (lf 3408193) (lf 2617548835) (lf 2617548835)) (node (lf 34638576050203) (lf 16912957498) (lf 34638576050203) (lf 34638576050203)) (lf 132505178595529) (lf 9150666052579048063176))) (node (node (node (lf 1695889) (lf 140203773452463) (lf 1695889) (lf 1695889)) (node (lf 101716705222793) (lf 12214255621) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588751548574) (lf 119311441764505)) (node (node (lf 100615985504407) (lf 9372081034554964132026) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672361) (lf 2064519) (lf 62125695672361) (lf 62125695672361)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 237595) (lf 3408153) (lf 237595) (lf 237595)) (node (lf 31339772813353) (lf 123156577386536) (lf 31339772813353) (lf 31339772813353)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 55528357437477) (lf 3342667) (lf 55528357437477) (lf 55528357437477)) (node (lf 9224227824150619963546) (lf 119860189937736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14430134467) (lf 129207851638955))))) (node (node (node (node (node (lf 286725) (lf 9224435015574619766954) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 3342673) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222026797) (lf 131954818023496) (lf 35738222026797) (lf 35738222026797)) (lf 1744981)) (node (node (lf 1695903) (lf 9372026984762097385646) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 12885991488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356162593) (lf 119311441666201)) (node (node (lf 118209782145171) (lf 139105000063164) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 11274616849) (lf 132503030849705) (lf 132503030849705)) (lf 56630151012419) (lf 8265145767599913156766)) (node (node (lf 10805813397) (lf 3162395) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023607) (lf 136350717116456) (lf 66524816023607) (lf 66524816023607)) (lf 1679437) (lf 1071984270166769830))) (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3408231) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557138589) (lf 125358687682646) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755513507862)) (node (node (lf 10403094675) (lf 132507057660081) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 15704563818) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 1794139)) (node (node (lf 84628054252200188107194376) (lf 8523817025) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388627) (lf 14630469649) (lf 12282388627) (lf 12282388627)) (lf 8486466154191170060422) (lf 123709958062240)) (node (node (lf 12819095707) (lf 3457321) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 16912908340) (lf 101717107974297) (lf 101717107974297)) (lf 7449731147) (lf 66527500738633))) (node (node (node (lf 6198790635083801870468) (lf 69826572574827) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 3277173) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 126458870415456) (lf 69823350956091) (lf 69823350956091)) (lf 972895731106496662)) (node (node (lf 99516071190675) (lf 991317) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 12080701492) (lf 15906250925) (lf 15906250925)) (lf 15235342531) (lf 6510305365)) (node (node (lf 7969714099905612644488) (lf 3326211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 17046683665) (lf 103915996881045) (lf 103915996881045)) (lf 128107668906183) (lf 13134568226422339960868)) (node (node (lf 123705863954585) (lf 3473719) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (lf 1712209) (lf 128108608430249))) (node (node (node (lf 1417373) (lf 140203907735783) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 1106053) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117039) (lf 139653412798566) (lf 140200686117039) (lf 140200686117039)) (lf 53332287332377)) (node (node (lf 30238247673875) (lf 136904768684216) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 120407060603027) (lf 3260687) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 136349643374616) (lf 105015777091751) (lf 105015777091751)) (lf 12175328513094859710530) (lf 61029942616103)) (node (node (lf 15235063971) (lf 3195205) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559979) (lf 119859653066816) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353737) (lf 9150666052578913616040)))) (node (node (node (node (lf 1335429) (lf 62129722712141) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3473751) (lf 125905692598437) (lf 125905692598437)) (node (lf 11658630518499585654812) (lf 117661971955796) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 119311307530389)) (node (node (lf 270353) (lf 7584210993) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 14228168788) (lf 58827831877675) (lf 58827831877675)) (lf 4362477601) (lf 123709622493337)) (node (node (lf 7896026202252887867526) (lf 1720444884026638398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 12214255633) (lf 132504104607917) (lf 132504104607917)) (lf 113812943986883) (lf 1843297)) (node (node (lf 1302559) (lf 3440927) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 102266661453876) (lf 35737953542185) (lf 35737953542185)) (lf 893005) (lf 66527500755045))) (node (node (node (lf 1351813) (lf 139104396091597) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 3539303) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100905971885) (lf 136353804124246) (lf 139100905971885) (lf 139100905971885)) (lf 122610110882003)) (node (node (lf 12013723795) (lf 8892402629997261095088) (lf 12013723795) (lf 12013723795)) (node (lf 1053937981860438178) (lf 16644087928) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 869299194036617376) (lf 122610245066955)) (node (node (lf 119307280507029) (lf 8121098337) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 15301640209) (lf 1482805) (lf 1482805)) (lf 57729796874249) (lf 15504023779)) (node (node (lf 14966841503) (lf 3260715) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (lf 100949364644900102929465414) (lf 66528037642281))) (node (node (node (lf 368657) (lf 62129856897103) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 3219847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576148511) (lf 16913268832) (lf 34638576148511) (lf 34638576148511)) (lf 53332287348821)) (node (node (lf 117110136283283) (lf 696373) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 12885426183) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846776247694688404) (lf 100065759117336) (lf 846776247694688404) (lf 846776247694688404)) (lf 119310502109321) (lf 130307497681093)) (node (node (lf 123708011454621) (lf 3391803) (lf 123708011454621) (lf 123708011454621)) (node (lf 9150449853405433594008) (lf 119859250413626) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 53331750395977) (lf 136904835899593))) (node (node (node (lf 253969) (lf 140203907735727) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 1187973) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551866551) (lf 139653681234026) (lf 140200551866551) (lf 140200551866551)) (lf 66526963769417)) (node (node (lf 47832447000599) (lf 16980598971) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 120409073901723) (lf 3227925) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552530086) (lf 100066832859176) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410282221763) (lf 13208364209916567142438)) (node (node (lf 12013887651) (lf 3260743) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276699) (lf 128655746220096) (lf 105015911276699) (lf 105015911276699)) (lf 8855446076609906933904) (lf 1630363545496281130)))) (node (node (node (node (lf 1597575) (lf 132507057873125) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3178845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187741) (lf 126458065109076) (lf 106115557187741) (lf 106115557187741)) (lf 972894631594852500)) (node (node (lf 1319057) (lf 132507192107241) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 14630821978) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 136904298930377)) (node (node (lf 31338296188951) (lf 140203773386943) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497320592) (lf 12885426193) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127007486189767) (lf 794657)) (node (node (lf 4228112411) (lf 3391779) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 117659824472116) (lf 66524279119913) (lf 66524279119913)) (lf 14027432133) (lf 62129454243913))) (node (node (node (lf 319495) (lf 9298240007368016167116) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3457387) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298023808194401697948) (lf 125358956118106) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122610110881943)) (node (node (lf 7748434236364146507923) (lf 2056419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 17046741118) (lf 3288703013) (lf 3288703013)) (lf 5033730115) (lf 138003676356763)) (node (node (lf 119309428007063) (lf 3162371) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973740197) (lf 15704342545) (lf 101716973740197) (lf 101716973740197)) (lf 99135754527523827993837576) (lf 15772475619)) (node (node (lf 53328528793625) (lf 3178801) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703145) (lf 123157516910646) (lf 106115288703145) (lf 106115288703145)) (lf 16040730831) (lf 136904835916005))) (node (node (node (lf 630789) (lf 69826438324303) (lf 630789) (lf 630789)) (node (lf 31339370061833) (lf 3408255) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216672799) (lf 131956697071716) (lf 69823216672799) (lf 69823216672799)) (lf 53332287348809)) (node (node (lf 117110136348821) (lf 991321) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 14227767303) (lf 4228259887) (lf 4228259887)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 50031738740763) (lf 3178765) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 116558433779736) (lf 31339772698647) (lf 31339772698647)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 8265006124671624773776) (lf 3178813) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (lf 114912858317001) (lf 136905372803241))) (node (node (node (lf 9961593105864873607174) (lf 140203773485263) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 11275378728) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551833759) (lf 16913465464) (lf 140200551833759) (lf 140200551833759)) (lf 123709622509781)) (node (node (lf 87421443301523) (lf 16846250203) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 16643981319) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172896167501956) (lf 140202833862815)) (node (node (lf 981886983952629915) (lf 3227927) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855784546461073558) (lf 116559507521576) (lf 855784546461073558) (lf 855784546461073558)) (lf 129206509461699) (lf 128108608643239)) (node (node (lf 29139809902627) (lf 3457353) (lf 29139809902627) (lf 29139809902627)) (node (lf 7010609527555859234970) (lf 139650862661696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14295916739) (lf 138004750246123)))) (node (node (node (node (lf 873787397950718084) (lf 139104127639781) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3391845) (lf 1368103) (lf 1368103)) (node (lf 139100906021045) (lf 16913170516) (lf 139100906021045) (lf 139100906021045)) (lf 118761551593620)) (node (node (lf 1543675923) (lf 132507192074417) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 15301910628) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 8265118743802991411352)) (node (node (lf 84626873552489231146975240) (lf 140203706269886) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12148170915) (lf 14227767313) (lf 12148170915) (lf 12148170915)) (lf 127008023044291) (lf 123710025113761)) (node (node (lf 10805829783) (lf 3260711) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023577) (lf 126455917625396) (lf 66524816023577) (lf 66524816023577)) (lf 1695823) (lf 57731273269289))) (node (node (node (lf 1368199) (lf 9298226494919463764140) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3441009) (lf 100617059360931) (lf 100617059360931)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (lf 118211661586583)) (node (node (lf 46730922074131) (lf 1859763) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 10201653272) (lf 12684992683) (lf 12684992683)) (lf 14161584323) (lf 1126021967331868826)) (node (node (lf 101715094446217) (lf 3227907) (lf 101715094446217) (lf 101715094446217)) (node (lf 99517816152213) (lf 16643981329) (lf 99517816152213) (lf 99517816152213)) (lf 119310502125765) (lf 15772442787)) (node (node (lf 87046201075363972919820304) (lf 3473717) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136901614280873) (lf 131953610063926) (lf 136901614280873) (lf 136901614280873)) (lf 14966972615) (lf 132506789404873))) (node (node (node (lf 1679505) (lf 132507192090855) (lf 1679505) (lf 1679505)) (node (lf 89464347790445215167578120) (lf 3539327) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200686117051) (lf 128658296356966) (lf 140200686117051) (lf 140200686117051)) (lf 48934106505241)) (node (node (lf 7822230220957683957892) (lf 16712007864) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 14630469639) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 69825364451407)) (node (node (lf 87421711769747) (lf 3326221) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396146674501730326) (lf 125354526933016) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 1306066984232058915) (lf 3440961) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 11584834534455803985946) (lf 139650460008506) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353743) (lf 9150666052579048063144))) (node (node (node (lf 1302663) (lf 9372026984762366017742) (lf 1302663) (lf 1302663)) (node (lf 128105521225897) (lf 12214902838) (lf 128105521225897) (lf 128105521225897)) (lf 9371810785588751483038) (lf 123709622509769)) (node (node (lf 118208171548823) (lf 139105067180221) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 17046683655) (lf 62126769446953) (lf 62126769446953)) (lf 56629748359235) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3424537) (lf 2214830101) (lf 2214830101)) (node (lf 31339772813337) (lf 125355600674856) (lf 31339772813337) (lf 31339772813337)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 55528894308389) (lf 3440975) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224218816401005428890) (lf 123158724870216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14430134419) (lf 9224444023324234498250))))) (node (node (node (node (node (lf 548869) (lf 9224444022773874507946) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 3359063) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222026781) (lf 136352864600136) (lf 35738222026781) (lf 35738222026781)) (lf 696341)) (node (node (lf 1695919) (lf 9372022478413690945710) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 13422362629) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738221944865) (lf 136903762043033)) (node (node (lf 118209782210711) (lf 16980476092) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607919) (lf 11275477032) (lf 132504104607919) (lf 132504104607919)) (lf 56630687948871) (lf 9371954918371161129118)) (node (node (lf 12684894365) (lf 3195163) (lf 12684894365) (lf 12684894365)) (node (lf 31339772715033) (lf 16912810024) (lf 31339772715033) (lf 31339772715033)) (lf 5167996997) (lf 1071983720075411622))) (node (node (node (lf 565253) (lf 139104396091621) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3424615) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472885) (lf 126458199326806) (lf 139101174472885) (lf 139101174472885)) (lf 1540279456911376406)) (node (node (lf 12013707411) (lf 132506789224625) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 16107044869) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305118384) (lf 6107521051)) (node (node (lf 88520954929301) (lf 8523751521) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 14630920282) (lf 12550824099) (lf 12550824099)) (lf 8486466157489772093574) (lf 123709957996704)) (node (node (lf 14966579355) (lf 3506473) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (lf 6375989319) (lf 66527500738601))) (node (node (node (lf 7379382255801213173892) (lf 62129856929871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 3252619) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356211743) (lf 128657893703776) (lf 35738356211743) (lf 35738356211743)) (lf 999917878962077846)) (node (node (lf 117108257235091) (lf 991285) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 12214255623) (lf 12684992677) (lf 12684992677)) (lf 14161633475) (lf 6510305357)) (node (node (lf 7969822190145161576596) (lf 3350935) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163571364) (lf 17046839422) (lf 846777897163571364) (lf 846777897163571364)) (lf 119311039013061) (lf 130307766132963)) (node (node (lf 123708011454623) (lf 3506487) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614182553) (lf 109963645616186) (lf 136901614182553) (lf 136901614182553)) (lf 53331750412361) (lf 136905372803301))) (node (node (node (lf 1679517) (lf 132507192058063) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 139269) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200686117023) (lf 131957099724906) (lf 140200686117023) (lf 140200686117023)) (lf 66526426865737)) (node (node (lf 47830433718291) (lf 17114833147) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 15301927012) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 120409073885339) (lf 3326223) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 16912678936) (lf 105015777091735) (lf 105015777091735)) (lf 113813212455107) (lf 1612349146718330950)) (node (node (lf 11476983971) (lf 3260741) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559963) (lf 123158187999296) (lf 105016045559963) (lf 105016045559963)) (lf 8265082710607389065360) (lf 1925227)))) (node (node (node (node (lf 1597573) (lf 62129722712109) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3490135) (lf 125906229469349) (lf 125906229469349)) (node (lf 11658630518499183001628) (lf 119860995244116) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 117112149942421)) (node (node (lf 401425) (lf 7584194641) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 14362001413) (lf 58827831894059) (lf 58827831894059)) (lf 96716463925156082222497824) (lf 136903762026697)) (node (node (lf 7896026205551489900678) (lf 140204578824415) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607913) (lf 12215001142) (lf 132504104607913) (lf 132504104607913)) (lf 118210990497987) (lf 794719)) (node (node (lf 2214846487) (lf 3522847) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542169) (lf 105565196386356) (lf 35737953542169) (lf 35737953542169)) (lf 14027432139) (lf 57731273498697))) (node (node (node (lf 1613957) (lf 139104396091565) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3359083) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100905971869) (lf 16913186902) (lf 139100905971869) (lf 139100905971869)) (lf 119311441748167)) (node (node (lf 14161207443) (lf 1085498367919390896) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064430763) (lf 2064389) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 869298094524989600) (lf 122610245066907)) (node (node (lf 101715631349911) (lf 8121098305) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557072917) (lf 15302008932) (lf 3557072917) (lf 3557072917)) (lf 99135754527527676485877828) (lf 15772459235)) (node (node (lf 8191210140627843104918) (lf 3457325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107875993) (lf 116560447045686) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 62129453998121))) (node (node (node (lf 630801) (lf 69826438324327) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (node (lf 69823216705591) (lf 139653010145376) (lf 69823216705591) (lf 69823216705591)) (lf 48934106603593)) (node (node (lf 99516339658901) (lf 1675405038791065652) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 12886007872) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 102264782405656) (lf 846777897163456660) (lf 846777897163456660)) (lf 128106595131529) (lf 125909316706469)) (node (node (lf 123708011454617) (lf 3440955) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150418326558640242840) (lf 123157785346106) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 62128917192781) (lf 136904835899561))) (node (node (node (lf 385041) (lf 140203773485287) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 10200743941) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551866543) (lf 136355548954736) (lf 140200551866543) (lf 140200551866543)) (lf 53332287234073)) (node (node (lf 47832446984211) (lf 17114816747) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 15704580202) (lf 16040583343) (lf 16040583343)) (lf 8412634141899923931268) (lf 140202833862871)) (node (node (lf 120409073868947) (lf 3277077) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530070) (lf 102265856147496) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206375243971) (lf 1612349146650951718)) (node (node (lf 8338730055520019054755) (lf 3375433) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911211163) (lf 131954281152576) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176) (lf 1630362445917274154)))) (node (node (node (node (lf 1335443) (lf 139104396091627) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3318163) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472891) (lf 128657088397396) (lf 139101174472891) (lf 139101174472891)) (lf 118761551708308)) (node (node (lf 1450129) (lf 132507192107217) (lf 1450129) (lf 1450129)) (node (lf 96218878664867) (lf 15033171973) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389105) (lf 123709622395033)) (node (node (lf 48930482233367) (lf 140204511707358) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855301943827497287824) (lf 12886089792) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127008023060679) (lf 6510223393)) (node (node (lf 4228112407) (lf 3162407) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 119858847760436) (lf 66524279119897) (lf 66524279119897)) (lf 15906513101) (lf 62129454243881))) (node (node (node (lf 581639) (lf 9298240007368016167084) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3342701) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808194401632412) (lf 126458467762266) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 119311441649815)) (node (node (lf 1220629) (lf 2056403) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 139271) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033746499) (lf 120410684874907)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973740181) (lf 15704662122) (lf 101716973740181) (lf 101716973740181)) (lf 99135754527527676485877768) (lf 15504007363)) (node (node (lf 35736342732825) (lf 3375413) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 125356540198966) (lf 106115288703129) (lf 106115288703129)) (lf 13893198023) (lf 128108608659657))) (node (node (node (lf 9887797121271134814212) (lf 69826438324271) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128457) (lf 3441023) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691405495) (lf 136354743648356) (lf 106115691405495) (lf 106115691405495)) (lf 66526963769431)) (node (node (lf 6641530511650192507012) (lf 991289) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 14228185172) (lf 3154468903) (lf 3154468903)) (lf 97926681115943859833552900) (lf 52232909938767)) (node (node (lf 50031738707987) (lf 3195149) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 117657945423896) (lf 34638307581975) (lf 34638307581975)) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 8265006124671490523280) (lf 3309885) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 34638710399003) (lf 131953878499386) (lf 34638710399003) (lf 34638710399003)) (lf 123709085573325) (lf 132506789159081))) (node (node (node (lf 1302673) (lf 140203773485231) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 12080021509) (lf 128104984289445) (lf 128104984289445)) (node (lf 7084410014100092207262) (lf 139654620758136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 119311441764553)) (node (node (lf 100615582834835) (lf 16846250171) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695688745) (lf 16644104312) (lf 62125695688745) (lf 62125695688745)) (lf 1630279) (lf 122610245099727)) (node (node (lf 981886983952621714) (lf 3277079) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 117659019165736) (lf 1515577) (lf 1515577)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 55528088969251) (lf 3490121) (lf 55528088969251) (lf 55528088969251)) (node (lf 9224227824150620029098) (lf 116561655005256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14295916691) (lf 131407546245323)))) (node (node (node (node (lf 1089541) (lf 130307900350669) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 3424613) (lf 30239321546787) (lf 30239321546787)) (node (lf 139100906021037) (lf 139652204838996) (lf 139100906021037) (lf 139100906021037)) (lf 1761367)) (node (node (lf 1812127763) (lf 132507191877809) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 15435874309) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 9150593986187843240088)) (node (node (lf 84628054252200188107210772) (lf 1148555359906676926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12148170899) (lf 14228267092) (lf 12148170899) (lf 12148170899)) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 12819112095) (lf 3375401) (lf 12819112095) (lf 12819112095)) (node (lf 66524279021593) (lf 128654940913716) (lf 66524279021593) (lf 66524279021593)) (lf 5436465223) (lf 66528037642341))) (node (node (node (lf 1630343) (lf 9298240007367613317292) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3457393) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244535) (lf 16913219674) (lf 35738356244535) (lf 35738356244535)) (lf 122609976533143)) (node (node (lf 46731190542357) (lf 1728691) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 11274616839) (lf 15906218155) (lf 15906218155)) (lf 15235326147) (lf 1126021967331803290)) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447589) (lf 16644186232) (lf 103916265447589) (lf 103916265447589)) (lf 128106595147973) (lf 8634112179769926238370)) (node (node (lf 106113677910173) (lf 3359031) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614280857) (lf 136351656640566) (lf 136901614280857) (lf 136901614280857)) (lf 16040714439) (lf 132506789404841))) (node (node (node (lf 1286277) (lf 140203907735787) (lf 1286277) (lf 1286277)) (node (lf 89464347826474012186542088) (lf 57349) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691372719) (lf 131956831289446) (lf 106115691372719) (lf 106115691372719)) (lf 66526426882073)) (node (node (lf 7822230220957885309060) (lf 16711876792) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 14630838362) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 69825364451359)) (node (node (lf 102815008792731) (lf 3162383) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 126454038577176) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 11208532131) (lf 3522881) (lf 11208532131) (lf 11208532131)) (node (lf 1414164371881812010) (lf 109964048269376) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085556937) (lf 8855486620552901755048))) (node (node (node (lf 1433735) (lf 9372026984762366017710) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 12482723845) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588483047582) (lf 136904298930391)) (node (node (lf 118209782161559) (lf 16980590828) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494649641645491191824) (lf 17046757502) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 10805813403) (lf 3473689) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 126455112319016) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173398221003) (lf 1071984270166999238)) (node (node (lf 95119098552483) (lf 3490127) (lf 95119098552483) (lf 95119098552483)) (node (lf 9224227823600260169882) (lf 125357748158536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14698569923) (lf 9224444023324234498218))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1941613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3408215) (lf 125906229436579) (lf 125906229436579)) (node (lf 33539064504365) (lf 16913072200) (lf 33539064504365) (lf 33539064504365)) (lf 5704818709)) (node (node (lf 927837191354318982) (lf 1974385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 13422862408) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4362575921) (lf 123709622493385)) (node (node (lf 6715326495144419672198) (lf 2089087) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 12080021521) (lf 106114751766697) (lf 106114751766697)) (lf 98530627489893313900199942) (lf 9371954918370892693662)) (node (node (lf 12684861589) (lf 3277083) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136297) (lf 139649252048936) (lf 66524279136297) (lf 66524279136297)) (lf 630859) (lf 1908841))) (node (node (node (lf 1122437) (lf 132507057823949) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 3457383) (lf 56628540137507) (lf 56628540137507)) (node (lf 139101174472877) (lf 128657222615126) (lf 139101174472877) (lf 139101174472877)) (lf 12617996333166656798742)) (node (node (lf 14161191059) (lf 1085498367919587536) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 16107217008) (lf 129205167022243) (lf 129205167022243)) (lf 869299194305118368) (lf 52232909840411)) (node (node (lf 84122774184073) (lf 8523751489) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 15033171985) (lf 12550824083) (lf 12550824083)) (lf 8486466157489704943750) (lf 1013431976446263456)) (node (node (lf 12819095703) (lf 3522857) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719529) (lf 102266795671606) (lf 106115288719529) (lf 106115288719529)) (lf 7449731143) (lf 57731139051561))) (node (node (node (lf 7379454313395251101828) (lf 62129856929839) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 3449251) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956087) (lf 131956428636256) (lf 69823350956087) (lf 69823350956087)) (lf 999917328870719638)) (node (node (lf 99516339626131) (lf 827477) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 12214919222) (lf 15906218149) (lf 15906218149)) (lf 15235375299) (lf 6510305309)) (node (node (lf 7969822186296669536392) (lf 3416479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571348) (lf 92369177608216) (lf 846777897163571348) (lf 846777897163571348)) (lf 128107132035269) (lf 128108474425541)) (node (node (lf 106113677893785) (lf 3522871) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084382990303170461848) (lf 116560715481146) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 62127843434569) (lf 132506789388489))) (node (node (node (lf 1679533) (lf 132507192058031) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 1187845) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309487) (lf 136355146301546) (lf 105015911309487) (lf 105015911309487)) (lf 48933972287513)) (node (node (lf 30238650343447) (lf 16980599019) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 15435874311) (lf 16040452267) (lf 16040452267)) (lf 125908377215173) (lf 140202833862875)) (node (node (lf 102815008776339) (lf 3358995) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 139648178307096) (lf 105015642742935) (lf 105015642742935)) (lf 120410416455883) (lf 1612349146718330918)) (node (node (lf 12013854883) (lf 3342661) (lf 12013854883) (lf 12013854883)) (node (lf 103916399648939) (lf 125357211287616) (lf 103916399648939) (lf 103916399648939)) (lf 8855378520966094717072) (lf 61030211084331)))) (node (node (node (node (lf 1204359) (lf 59930565189677) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3539287) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187765) (lf 123159530176596) (lf 106115557187765) (lf 106115557187765)) (lf 119311307415701)) (node (node (lf 663569) (lf 62129722499121) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 14362386518) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 119311307448473)) (node (node (lf 7896026205551422750854) (lf 140204578824383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084346957107568115856) (lf 12482723857) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007083520195) (lf 6510338081)) (node (node (lf 4228128799) (lf 3178785) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 109963242962996) (lf 66524816023605) (lf 66524816023605)) (lf 13758980293) (lf 57731273498665))) (node (node (node (lf 73735) (lf 139104127590605) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3391851) (lf 96218610196643) (lf 96218610196643)) (node (lf 7084401006900703232156) (lf 139652339056726) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311441748119)) (node (node (lf 12013756563) (lf 1085498367650955440) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064422562) (lf 2064517) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 138003676356811)) (node (node (lf 119307817394327) (lf 8120967233) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608667668) (lf 15435874321) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135164195684672269221896) (lf 15369789635)) (node (node (lf 1318945) (lf 3440943) (lf 1318945) (lf 1318945)) (node (lf 136901614297257) (lf 117659958689846) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 66527500509225))) (node (node (node (lf 237573) (lf 61030076833871) (lf 237573) (lf 237573)) (node (lf 26940786663433) (lf 3359103) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 126459138850916) (lf 69823216705583) (lf 69823216705583)) (lf 66526426882133)) (node (node (lf 117108525703317) (lf 2039929) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 13422362631) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 69825498701915)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (lf 128107668971721) (lf 130307766132933)) (node (node (lf 7084274890716363292816) (lf 3473723) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405433495704) (lf 125356808634426) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62128917192777) (lf 128108474212521))) (node (node (node (lf 647185) (lf 131407411994831) (lf 647185) (lf 647185)) (node (lf 101716168335497) (lf 10201636888) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551866527) (lf 16913399920) (lf 140200551866527) (lf 140200551866527)) (lf 66526963769369)) (node (node (lf 47832447049751) (lf 17114816731) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 16107044871) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670170696942895236) (lf 123710025162911)) (node (node (lf 837756402579759250) (lf 3162391) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828762948696850582) (lf 105564391079976) (lf 828762948696850582) (lf 828762948696850582)) (lf 129207314784459) (lf 131407277777123)) (node (node (lf 1351717) (lf 3408201) (lf 1351717) (lf 1351717)) (node (lf 138001528610987) (lf 136352327729216) (lf 138001528610987) (lf 138001528610987)) (lf 14430150867) (lf 1630363545428901930)))) (node (node (node (node (lf 1597587) (lf 132507057873101) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3514795) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 131955623329876) (lf 103916399665325) (lf 103916399665325)) (lf 972894631594852500)) (node (node (lf 1712273) (lf 132507192107185) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 15033475168) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 136904298930329)) (node (node (lf 48932092846103) (lf 140204511707326) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282405043) (lf 13422362641) (lf 12282405043) (lf 12282405043)) (lf 118211393151171) (lf 123710025179345)) (node (node (lf 86441664369572614550798358) (lf 3211559) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953443865) (lf 123157382692916) (lf 35737953443865) (lf 35737953443865)) (lf 15906480325) (lf 66527500755017))) (node (node (node (lf 1122439) (lf 8855504637150434525356) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3285391) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298010295745849426076) (lf 128657491050586) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122609976631495)) (node (node (lf 15944596496403) (lf 2056371) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879686315) (lf 1187975) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 1126021967331868874)) (node (node (lf 101715631349909) (lf 3195139) (lf 101715631349909) (lf 101715631349909)) (node (lf 103915996995749) (lf 16107044881) (lf 103915996995749) (lf 103915996995749)) (lf 99135754527527676485861384) (lf 15504007331)) (node (node (lf 53328528777241) (lf 3391797) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184565) (lf 126456051843126) (lf 136902151184565) (lf 136902151184565)) (lf 14966972619) (lf 128108608659625))) (node (node (node (lf 1286289) (lf 69826438291535) (lf 1286289) (lf 1286289)) (node (lf 89462576903014139050622984) (lf 3473791) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691405487) (lf 16913301604) (lf 106115691405487) (lf 106115691405487)) (lf 53332287348761)) (node (node (lf 7822122132367603810436) (lf 136904835801273) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 14362001415) (lf 4228243495) (lf 4228243495)) (lf 112713432342723) (lf 69825364451415)) (node (node (lf 10404224882845128286226) (lf 3244301) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973103861798) (lf 119856968712216) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 8560262142083443769480) (lf 1062977070778040516)) (node (node (lf 1335331) (lf 3350935) (lf 1335331) (lf 1335331)) (node (lf 33539064422427) (lf 136351925076026) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573321) (lf 136904835670185))) (node (node (node (lf 1433745) (lf 140203773452495) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 12080685108) (lf 128105521160357) (lf 128105521160357)) (node (lf 9371810785588751548590) (lf 17047715966) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 136903762043093)) (node (node (lf 118207768879251) (lf 16846119099) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416605737) (lf 2064391) (lf 35737416605737) (lf 35737416605737)) (lf 43435608825923) (lf 140202699612375)) (node (node (lf 1286173) (lf 3375385) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 119858042454056) (lf 35737953558581) (lf 35737953558581)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 29140078370853) (lf 3539273) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227824150620029082) (lf 117661166649416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14698602707) (lf 131407546245291)))) (node (node (node (node (lf 73733) (lf 130307900350637) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 3506533) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021021) (lf 119861129461846) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755513507910)) (node (node (lf 1234000593027235859) (lf 132507057856721) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 129205167038635) (lf 15436128358) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 9150562459341049888920)) (node (node (lf 84628054252196339615170568) (lf 8523817073) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550856883) (lf 14362001425) (lf 12550856883) (lf 12550856883)) (lf 7896134315035445444742) (lf 123709958062288)) (node (node (lf 14966595743) (lf 3408169) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 131953475846196) (lf 106115288719541) (lf 106115288719541)) (lf 6376005711) (lf 62129454227529))) (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 3482023) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356244527) (lf 139652607492186) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962176198)) (node (node (lf 46732801155093) (lf 137454121795762) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 11275395112) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 1126020317460381850)) (node (node (lf 119309428007061) (lf 3260675) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916265447573) (lf 2064401) (lf 103916265447573) (lf 103916265447573)) (lf 119311039013063) (lf 1876069)) (node (node (lf 123705863954589) (lf 3408183) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288604825) (lf 16912924726) (lf 106115288604825) (lf 106115288604825)) (lf 16040845519) (lf 136904835915977))) (node (node (node (lf 1417349) (lf 132507192090831) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582280) (lf 1105925) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691372703) (lf 136354877866086) (lf 106115691372703) (lf 106115691372703)) (lf 53332287332425)) (node (node (lf 1237015) (lf 136904768684216) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 15033171975) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 69825364418639)) (node (node (lf 120407194837147) (lf 3211535) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973036613654) (lf 128653061865496) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 11476967587) (lf 3547567) (lf 11476967587) (lf 11476967587)) (node (lf 1414164371881811994) (lf 116561118134336) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132505178579145) (lf 9150634525732254580904))) (node (node (node (lf 1695879) (lf 8855513644349823500462) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 12483338298) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371806279240076607646) (lf 123709622509721)) (node (node (lf 100615985488019) (lf 139105000063164) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 10200743953) (lf 106114751783085) (lf 106114751783085)) (lf 56630151028807) (lf 140202699579599)) (node (node (lf 10537361557) (lf 3490073) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 128654135607336) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173263995074) (lf 1071984270166999206)) (node (node (lf 99517145063587) (lf 3539279) (lf 99517145063587) (lf 99517145063587)) (node (lf 1548349) (lf 126457259802696) (lf 1548349) (lf 1548349)) (lf 14698569875) (lf 8781713157805590528170))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27244db8d2f07ba0cbc53e8a751a1e2a0420783b7095934be17881af1a5b0ffc2428a81095a0edc53a88cb11922a2454c8d098cee341e3d988d88d93037c0c88113022a086c110822519fa1b2468449958a66261e4a689f48d9323146838a748a0b206c47388fe85231454689898684a3086c06f82d504a226541128a7905221e1c3cd8799150a2aa46888a7511962a241ebc68d11b10da634088d8852329e40c8829107ae045408980df009e29940118021003e2974130899d133e25444a38a05144226dc1978a75062e344455488c111862a6455686c90a0a01cc4ae8935131e347454081bb073e24841b4846115613476491892d15622a94509c8e50b53209447e45058a0a187c2d487648d9329e418b819101be014c027800114ba03c44b7836f126a0e7c5098a8103721b224cac25103220b5414883d707b2086c08a811301be013c53280230042000c0008a5d153a34b453c822d132a265c4cc899b126a24e449e8941142626144b0897502b201cc07886d51a5e1e1c6998aa91a2229d419789b512a2281468e4d338f0e1eac3d28aa515321cac3bf8781107e218c27a8ab10c3e34c64858a09148e2952697c053009e008c010801f04c2267c4a389b7065e29d46888aa90e26230c3644d2d953a086c08a8113035e037c5338a5f00a6299401280230042007c52e80eb151a33f43c38cff155233ec54287a70f5a2a64552872b0efe1e0441f886310ce13d4558870f10ca021c5278951136a27b4197852f14ea345c039895d126a28042e881b91a572a04694c3b711b51c3e485870f1a4f236433e8a949a2f170c2e28a950cfa1bbc3934cff8f0e1e943d78a99150a1cac28a878099fb2a3454e8a65004a008c00f800514ba09844d2894d13ea33f45428cf90a6601cc2848961148a27a267ec51519f6344c554898791862a22128c19105aa0a441eb821b022a044c06f804f004a008c010801f000209444c3815919fa29e468b8a8d19fe34644a88a051a3e34245548d1114ea0cbc46588c9136e2a2454c894713de348c692ca850a0214ca691c68d1a431f2c46c4d0994ca29746844d1f8daa141430f4d1985e206bc0118021136a0cbc53a848b15022ab41cf89aa99ff29e416a821b14ca008c010800314ba2a741168995133224d449e896100e61b5467f8aa91a2229d419789b5136e25444a38a0513de34643df8d1d8c3e13d43c0872b1a37232454c4d1794f20b5410d80df00a2299401180210006000452e861d01e225bc4b8897312ea24d449c893d128226a44b0899b052601cc116884f19fe2aa46888a75065e26d44db8951128e28844f78d171a3333e45424d179a2e13d43b24d179a2634564658a8899fb064416a82510436045408980df14ca2974075822519fa2aa44628a751a0e34260398d0912b9344e2f786750c85342649a8cfe9a0f166c0758a8d044a086c0d78a6709162a0468388c111862a645448aad084a1c4c4828a95104a20bc33985e70e51341e5468a9d0a2a230454c872b0f6a1e02681c863115d33f65468a9d05e20a441eb81af14ca00940118021003e001452e8cfb150a340c0398961127a27a42848cfd0a65340e17881af0046008467c8cfd93de251c4db832f14ea343c6834cf9804a007c67e49ab884a12b24c3c25105aa086c06f805114ca000c52e8983130a261c49a89391282257c4b88997135601cc1498cf914ea342453c8d031a230c5c1d2836e9a1303ac1128a8d153a340c6848d0f83720bec54a8aa51a1b19f4685c7b911b1342617881af1a0f2a041db84ad1a0b10945564d0399fe2aa2680c42511fd33fe4d9898f00a2013c532848b037624ac17e4cf98436045408980df004a008c010801f065e26d44db8951128e28844f78cf901d608945468a9d118a2aa467d8a8519fb14cc2ce853699f714543df86810f0222e43214cf98006000452e80f1045a141442787648523014402780030002055c1488987146e26aa67bca51144133d634b88dc99e7032c30a4cf189d2183c1a5842319df10840344ced8bde19dc3204ceb8eb61d642cb882900d133a63ad87590b2e13aa66ec5bd19b9339e43c85bd010d3396153880499c720243f54ce184661f043c04cdf85da21940434a2d94a228b266ec2ed010d336e15083fc99b321046214cd78b221afa66ac25919a72884528899c99a3164447e4ccf88de11b40434ccd8e6222fa665c869122933261ab8cc78ece33164e18cc3947e289a113c2270452330664b8006997f11bc380891c997b05b435d4cbb81d60d6265cc22506ad32de39988be996b1d743ab87cd042132ce20f8ca299631ff440282c90b2201a2657c6830c8532b64af895580aa24e44aa4cab90821d9a499c933000d32a60038055126629244a94ca794a226f2652ca210ec9328e411882100d132862ba86fb0d6d327e18c840f07ed327645d8c8a9937145431f4c998ae2132264bc073126e292c4af4c9592be01ca649c4bd09721fea648c5f90bf6006a647c2330f01323607e8642991708e43c04c8983fe0d22643c0d10c2d0e3e1c78ba8990b2ea4641c39916d532066408c210cd62fda640c6550cb22fea63fcc7d17520e3c5c44c7d86fa0e0c5c64c7b98f6315462f878918d931ee63d8c4f0f22314a63dc78b0f3a317263ccc7918f6302c32a8c0e98f719843278c2098f33064615864b1891) (ReplayFast.packedGroup 6 0x1cac2f78317117e23945588923124206ea2d3c317073e0db2283c5ef0ce60a463768640800b2a340128023003e001452e87611af229c4148879912a209744608a21134a2a6446187670ed2253454484f50b4e27d468985071ab614dc38a8a949af3299c52f801d1182230c4628a99151229d455683170742359c1068231068a0d24215842d019601a400d84e9105e1cbc3ae4d7784ba34d44ce4485890a29c41488d3592a226f41ab42918046007c4ce825d0f321ebc54e82911509347e18684ac933320fc3bf49978ce61902242c1af14ce00744628a751182230c54c8a89155a083468e8a81084a0ecc1a284ad069a22dc18380d311fe0b564178068845717c435d407181be0644089811500e21214075822b0f0e29e453882d515521c3e1d788da85ab01c424280eb14f229c410d80df1a6908ae53c8a710436008c0108d7715520ebc688836f06e229d445b831f087629f416a832f136e251c4f7870f04562a72387c70f004a007c3e08c9d09ea143c2998a8485ab0ffc4808aac8457013c53280230042000c0008a5d065e26d44a889c9140a0f7416a822b132e266449c893d130a25840ac8d1f00e535de53c8a71043634d26bac8c514e934d64628d6714e912162428a8d00e229c406f8d351ae22aa26b9c3c1061a0a126b8c7871abd35be37b89189adb218c48a4d558e0221ac0434d358f0e29c410d81111aaa34d454e81b9152a35b445c872b15321e8c54285150cf6190a6b6ca9d0f0e086c3c0877f0a2a2a143d48aa510c632926aac787043604443c5879715322a146aa8d359a6a2a026b5c42700d1266e2f18728890b2a340388a710436044c0c880df009e2994001800114ba121453c80f112de25c44ba8935127225044c789851336055c11582d705aa359c53a88c515520ebc6a08371136a25444e483dd08022a040dd8d1708c21f4c5588d69924a2a926b3c31707420dba242ca8d00e229c408a819101be12145548d5f0f9a2a646b38d611529359e0dc8a810782231c6b2ca891ac719dc46e4d618cfa232453a83bb11b9357e6938a811abb0f0446d4d578776237a693c1b91a4d352e33e88d8994b248c558448594e22a340888ca503722a546a5821b090a230454c8d571ab7297c4618a890bde19cc32086430dd614846acc4e10c21355e54688c1153235560dc8d511529354e47288fe9aa319ec4618a890bde35362738610890b12143bf8923125a2ac44318aa49a97230454c87c9125a2a926a2ca51149d32965408a710436329469aca6714be007446088c3118a34d454c8a8914ea2ab4022820d07663532242c72b090934d646088c5153229d410683b305053296538804f14ca29746528d35153a08a4039895d126a263c0dd88c11a8a2a62652cd35153a352c4608a85153213fc67c87c913da2a944a8884b194935163e48d449a9f291c51d4d4d89ce10943ad88bb0689352e3e784849a930d1445b89009a8b24ac5524d358f6e12164608a9880e3037c242878700e203ac53c8d351552086c6a24d4791d624026a2cd17150206e454a8d1114ea236469cc6891a2934d653c87870436299c52f87ab0f321e943d78aa5153a2a64542872b0f021dfc287851310c6219c0438ab10e1e0dcc22f8923150134b634387288e1f297c00e83230642006a284ca6500062974039822d12c20946522899880e312143c382510436044c0c880df009e29940008a5d151a1424554870f14f203c4688897112e625d453a8939127a25044c289611336055c6a089b512a22724038807305ae0f742008a811a2f0eac46d407184361424554878700062974038822d06d31e6c1b48a848e1f086c2848aa90f0e04540d780df14ce297c0298a65004a007c52e8355044a088454e8cfb150a1e9c3d68a99154a1cac3c0877f09ea147441f886310ce2ac4043870f149e25444f6852f1a2e01cc4ae8935140217440dc8a811a33236c46c83b719ff19dc68a8a748a131e6467f8a9c890b0944126821b022606bc0c880df0046008400f850901d629e46968aa91a2229d42428261133e251c4db895f14fa0c7c1b783ab15021224197495f9a2229d4533802300420cbc1ff840111922a045568a990756350c1b788db010a12b445b87c511fe20c41884485843629e469c82d1009e29940008a5d090a01cc4af8939130a055c69a8d1907ba25444e444858b3634dc2428a7c9a6f0c7c69d8372890b166c6a18a81090a120c68c8a511a6d350e5338a5f07560dc422f845d010d34b628480eb14f2086c06f8d2c9a77299c52f846908ce021a697c39f06dd1426128821b0226064406f804f0046007c0008a5d151a142453c80f112e224e44c281571a5e2aa46888a751a8226dc4a3899f1a7609826a0c02300420cbc465840115122a0469fc6771a7b0eac46e4d3b843634d468c89511a6e34e621d848306e20eac5404d3585e206bc69a4d3785e206bc4e483dd1a6b0ffc2428a81075612b2699c5151a2534be53c821b1a5b231453a88c1062e2a64556836f1a3a0e7c5404cfd89ce15624f4c5330d93261c4d24509951a094410d81150226064406f8355044a088454e8cfd0d922aa467d8a8505e22a3454e81af009e2994012801f000a000452e8d2f00e6257c4b08939127a26144f481570a1214cc4f68951139234b41ee4d2f85e206bc011802119f227b44f78951128e)) (q (ReplayFast.packedGroup 6 0x23626d9ca5f19da17bc46c86430b7636c64938aa50fa21ee46d7c521096e18426d6c5150c8936ae426876c9b53138c30841158c92045267dccfb11b136963368a84822b236467d8a850cda199c08a4cfb843633ec6d24da7924e2a926d1c7b90fa6368c54e4da5953a1f5c6d1c22514e1365e3eb8d569b2b19a433781159512141c54a411394f20e040028021003e048c4bb8951137a044c08a843b06ae29e208acaad029a365447282d51552045433e8677152a2a243618a910bee1bdc35d411392ee25444de8d97155a044c5588da1888e0d5a6cbcd971559367e48c8d9d916a19026cbc1131b2b2ac44918aa9022a19f44948a949ac3292c4c2411592fa252c4d188dd11b2045453883bb1ac126ee68d8a74822b1e1c011801f044a098454e82fb0f722a92089ca6714be239448b89190dda1c0437f8a95010e21ac038c9311549001606f8113022a01c400280eb13762a0453c81af1b2e2a546ca846108ba2ac44908aa9155a0eac0128023003e236c46e87871b3629d446588c915122a6434687cd0f8a2a145388aa50b9e097436485369b370eac46d8a67003a109418b8d11068a12b40ee8269057e0c443e282129b3315942644d95950229e46ca8aa907560db41b88321155a299c52f84a70956236c21382dd04da0c443dc82449b2f2a0453c81af1b3236745548aad0756366c6cb4d9d955a06bc4628a751b37299c52f845d08be021c00e8425062e0e7c256834506de0afc0ee826304260c4412288250bb61ec466f88a69b332a0453c8d9515520eac69b8d9794ea34e446e4d95955a2a0453c8d751b2710941cf84a69b230c342554d3b863e0db24ddc1b9152a120400280eb14f206bc08880df137634745548aad14ce363c53a88c911962a64544868911b21c8c39487cb0f8a16c42f38d3b00ca019c417842f1209363e52f801d062e34441d282e911ba236c3448a89118e2a643d987cd048a00540ee8345069210b406b4d1d91822a6468e8aac9b1b0d0c3ae4d8b84ba29c26bfc53314e2140411c8a9c937706e454a800501d629e40388113035e037c53389bb155234dc53a88c911962a645568a890d12236439187290f961f142d885e709d220bc6b2c611194b22d447e49bb835e06e454a89bb194934de18b83a506d926ee16a8aa91376239455649bb94ce297c011801f1232245c37886f3010e21e4175886b153a0dc469b8aa5075e29f4538895f0f2a26ec12e8d439296268a16aca67003a23044628a9914ea2ab4472890111fa10ac21682d4911315d43604005951a06bc06f80050876350c5548889150235fc5588d8b14fa113453c83ab0b4e29d44658d649b172ab46c1c8eb082a24026bfca6714be00746bf8a751192232c54c8aad151235c467686770bde10a421386ff11b2190c03487cb0f6614846c0c4dd0c2135fe1db8d05094d350e002843b029a037c46188c5151229d45568d43150210946b88ab11af629f422685a714f135ee4758c9e9ae323944804d5f906201a26a1ca8d01be06e442b8a950a0e2ac2695c7c11ab933fe0ef82aa91132a340d781b9152a215c6bf8ab090af0644027800114ba110c223815701e226145258970890b218c48b4005951a01c4089819101be013c0008a5d000a2aa42428a9d10ae29c4444835714f203c44b88939130a055c67f8a81075634ac53a88c9119635ea695ca6714be007468885a7048208fc22f8c91010e147432186470cee16fc54488c71532343e39587b30ef933fe1e981af0046007c24081b91a1e2a5412b8d7f1b02267c53a8947136e3502444c9bd12a2267442b8a710046007c12e87871a5633fc46c48578f82357a242c00515522a3403881150226064408880df009e000452e8761111229e4078848512de25c44b98ab1126a24e449e898f130a25840ab81591a8629c46b88a9503721b3c54083ab1b16360c53a88571a82242c6a289b49ae3008c00f867d1b1229d46a089b7128e267c46c878704b9350e1e98a8d0ec212145588a6714be013c53283af1ae22a040dd86cf1b06166c42b8d43121608d4527808712a2117c4da85a71a8229d26c1ca6514ba01cc42c890b14aa252451287670f0e236a6b8c3af090206e454a867d1b06237c6b0ca751a4f1f3468d48898046007c1ab89bd12a226744448a7106d20972444c3571386252c51389bd12a228644f680250046007c6b887671a4e2a041e088db0fae1f343e98a8515322a9429b88890e85349e0dc8d27152a1f346b08a989b0f19dc46f4485890a361a6c0c67d14be007418b8d11074a0db4120823f1b01362e1d58a5f003a0c5c68885a705d2091400a81dd068a0d242118d6301ad36261d288dc9b0f06bc52f8d85152a06e454083ab08c20db41b884ab06420b741224d858cfa1bb439386410c8a17e42d788d90a8214826c1c67d075e297c00e83171a220db411a82311b0311ec64886ef0c8112161d781af14be121454a81b9150211841b884ab04da236a6bfc67d1afb1bb43914d7b95122a6433b8d5b8f66237a695c023003e095c12e8d0f0f0e34aa4f5c67712eb17bc32143698f0e0da24a0c8f108b6327a38ac8e90d75121633e86ed0e4e190432285af0bf223643eb8520800b2a3403881150226064406f804f14ca000452e848514f203c44b78975126a25044c789eb000a2a7446088c3118a2a645448a75155a) (ReplayFast.packedGroup 6 0x291c4d0405380a62a543248a5f00062a143338a890bde33b432186eb1b5d014e324866d00a50016546864901be056455881151b3e01c454e8a890cc6199c54a8a8511b21bb43e887d70c8a2a9453884f50009056632480df1b650016011801f06d20bec12d8cd30ed1000600280df000203ac53c811302b2095c554443f89ce1d5a12bc43f04ad272641588b0936b209c45842579a3a2a04010801f024625f44a589a31af229c46ba839f062e299c52f8023003e169c1b7845d08c2117c10d8ab1010e097412b89210f0e1e643d582f1152a2a7455285db19be22ba4c1c82b1b6d215e23085a682b300040758a79000a044c06f815906ea215c55889a9150211844b98d3706e2254453a8a210722236c4c18a7093530dd4012801f071a0e5c53a8a711a2208e446d8a9d0f0e1f5c54289830a0226564ca8a2890af037c002800101d629e4089815906ea215c540897312a228844d48a75072229c446d8d2b0f0e1f5c3e98a9d150a2a9428088490ec926a606f8985803a0c5c6888d3708ba236c4c18985153a1ecc11f8aad084a0d1448282c70425261652f8761048a0774682834493071e1c10d82390fae2a7454285010ed125ce1ba811113da260c53a839114e225cc46d4983943227b44ce80250046007c18b8d111a6e362410d845d11b61e1c4b98a7104b6260c54e87bf0f661ee45428a99154a14dc44787429307297c012801f003a1d84122801503ba0d141a4842301ae1a3469249738f0e009400f8d2b0fae349454e485786ea0e5c53888db0fa6369a0acc021003e048c4be894b134627cc49c8a750526056442b8ab082b3007c010812312fa252c4d189f3127229d40ac8a810756236c46e88cb11922a2454c86890f8a35a454a497188aa34ea49ec2390efd24e60128023003e34441d2821b11b61e1c6d1825d1afe2a1242bc3ff1ae22ab20acc11112522ab454a815914fa1c3453a840105251c366c78d3682b3351c1ff841b052629d2089c0eb14f2192432e865b1552014e54280039b12236453a87cb1a350006002819101be000452e8a8d02260d3c078896f126a2804001815900a610fe1ce8d7914e1102e2de88ae80a7008400f812312fa252c4f988c514ea347454085a708c22ac4490891f00a62ab21eac6ff06a721dc48a4053952a299c52f805314ca009400f801d062e169c1cf842506de117422f8345010e07742cd86eb1922174432384f50a2214bc54243518a2a1df20acc003009f35445464003809e06440008a5d02260d3c0788971127226140ab8a8d000a037c554800308760f5469b8a7502b20a4c1ba83911b7629c2149c0230042007c091832f0e1a25e20acc0df02262aa4001843b1a6e29d4000804f032229741a780f112e224e44c2815707aa25cc49e8961151a299c52f8a650046008400f8649022e0cbc4db8947133e23741d783ab14e22a0421f885700e62ac42cd8d9f153a0da412e826104360bec1b98aa5116e014648b8d551231000e554804f0322000452e8113069e03c44b88939130a05640ab8a8d000a000c149837500a2237216ac2e9010d0a4e010801f024625e44a389b71a8229d46c480518cfa19dc54a86c31511000e554804f0322000452e8113069e03c44b88939130a05640ab8973127a25844d4800501be192408b8d3d0c922aa4546805114ca000c52e8a811b1229d46a08401136a26dc4a889471392293c4ec83dd091a0b3c039829305aa2ac4465807115110b5636d88531215044e54680050322053453c811315020d4c1a8835508162aa44c182d51561260e21d844d14fa231453a8d7b1559102e54080250046008400f840b024625f44a589a313e634643c38da304ba2a14538853707821f4c46e8aa50cfa173c54a440b9502008c01086491a6a29d46c5899f128e26dc19783d500a2013c0008157130624d44e9840a9b171924011801f1b8a2a143368a951a9623743c383c11b15371646c8da38046007c3c387d71b1534d61db88dc9377236446e87cb076e26ea386ca4d136d0d4e00280df0042007c69a83531b72048c4bb897d12a2252c52789f30e1a2ac46d18aa9155a231453a8dc3884a35c26d1c025003e33ec5428d190f0e368c2998a9509ea1bb433e86449b47009400f87871b46370629b85cf15491c363868aa9123e2ab455288c1118a2a6453a88251b7f109448247638dc61902386c21b004a007c67d8a851b4a19f454a8925154a1c443868da30a6e14bc485876309ea20fc3c18a9c9b7b232c53a4cfb8d0233ea6dccdb9155235463378671152a2a144608d51153136e63248da591ba23641db83c114ea29c41128a9d0f66346a6cfc6491b3e19242f785070c862a5428a8da49a6b00146dc8d3506ea0e141c48a71155236ee46d88dd0f9a19dc54c88c71511286e5268a1a9a6b008400f81231a6a25da6dcc1170c9235dc4698aa89b6f20b40344d778046007c46e88d907821e1c6bb8a709b2b329c4ce497f942e25fa089ca8d01be044c6ca8a8c9b3f2a243318667152a2a143768dac9b2b19245338a5f1b3e36dc5588d9500e22aa454486630cce236454a8a850f7e1bb46c286410c8a067445a8cdd1229367e3248db7156201c45448663152a1bb46cf40719b2a2aa4324850711b22a543368a850fa201c26dbcdb712462aa26dbc6491b6736cc5448667150a249c5528db58fa2))) (q (q (ReplayFast.packedGroup 6 0x32b665680729b9f03ac1ad4dc9966a372459c88410f1207bc32480950122230446488c70e822cf45848b1d07761a3433b868904fa2c645908b29043614042e787671b9b007c2964dcb8176047a6e4c1ef1b8f025404888c111922cf458487d31b8b0eec1434dc1944e03ac4a589c306b5340e04b80951a05254e4a980549b7b1b2c392493588b612a2499c935126536ee280861e9b73118425544338972163c27844318866018c21849b58bc226d26dbc0ab020d36ce11c82849ad710a46b54db18b2a164c3ab4daf90ce08f43bf4da7874e0daa6d2cc55110e1e7c63d85151809367e6cf8da3905e23f26cfcd5f11f9366e66885789b1f245448c846519b927a628e89e89b17057c35c4d858032146c3be878110ce090a6bfcc410cfa308a69dcd3b1afe2dc43d08bfc9aff1eb43cf8b7a9af7219c4574a9195222afc5c08b71010e1e4c43b8b7c952335ec3d6879b15e22a4462e4d7b95a2300c043879510ee2ffa69dcd3b18a535a647e882f106235a26bccb39124a2d126bbc787005600b4543879b0f4e2a7c54d8d758e561d6a6b7c8fd105a20ac6b4c0691aab10a44804d51872200fc0914d41985e19dc60e4d3b98061e9c5c04d399a4e2ffc3d38b7c9a4f1e343c78b709a4b23944748c750d9e30ea68fc19b034e12a268ec9251a3731cc4728c749a3316e42d688ae9a2b21a42ec88ae9a0b118467dc8e5123133e61df81cd0291337e21283469563144c3be4a9190ee021a542c8630ef925d633c897494fb1bac38f4a798f761dfa538c0d10d160512533c30d0949297e26d875a94bb0b844534a4f860e0a1a117c22f0505282651f89f293d321943be49d9847e0dba4e9c8630efd26ee1de88dc93730ef446d49b799a61d9a4d4c95114421da24d3c85d122926165238a0892e7334c12e496594a228124afc68511b9253617d8260928b170c3924939841a1f243ac4001927203ac53c80011552037c4a28a81129a2ac423085a71ae925365408a6714be007446088c3118a2a645448a75155a0c5c2d3839f084a117422f836f068e0d1404380d3019607741078921003601a454a84df105e15944a4c5d50b311426216842b0a11251e28087649273000455488c5127125160008d1d155124e653a8a8d00022aa4533801d1a3a2a0446088c315322a2455685ef084a2414418882f00d2034c48086150c3222dc3aa8cf08ec70ecc6c8470d8766347a284c82b00d10a4e18c840f068900161d9830d0945000e039894512c900060018375000229d41c88a711a4e236a000c0df000203ac53c800306ea00144d48a8112e625445108984803f288452889ec8007007c010800501be00040758a7901d2000c1498a8107561424091870d14ea1d8c69c8a948ec70eac46d8787035e25c453e8025003e232c4648a8915321a343e287cd0f662a145528a9d0b9e140429b89ed13de25444a38a21136e1da410d895e8e1b00040758a7901be0014074800305262a041d5801f0042142409181af0b4e11746cd8aac8a13009400f897d1296268c4f9893914ea236c46588c90f0e2a2454c868d0d121f145428dc115290a4e088829303722a543448a891b7a1c3455642938042007c091897d1296268c4f9893914ea0a4c1ff8401155a351c53e400394f214243b181b9152a06bc6c48a75004a008c00f88dd11b2000c1d78787150a29c44a48261134a25344fa89a10a6d252617d8aa50f8a346a284ca790a121d8e69e8a808a13007c010812312fa252c4f989a314f2009401188dd11b2000c1d78787150a29c467c853304ba098417985010a110da64ce825c865f17dc3b14001951a00040ac8677151236f41978a8102b219dc544867d152a1b0c5568a9106ab23a4027432f82b219dc5448375072e29c446d87cd134d05661ba88dc80032a34002800101be0d5433e8677152a2a240ac843b06d22a0419789d315610da63618aad152223a448084251b790cbe21d844714f234dc6de41598cfa2a5433b8a890d022a140ac8a81004600843618aad152223a448083ff084a105453a8a7d065e26e41ef8949139905660128021003e06e4091892912fa2ac44a589f30d861c44548852f0bee1bdc0ac4355951a001406f8369150234d469e8a7514f227641aa8d15004a008c00f85ef1376190c46e88d9150a13d41e0878714e227a412e49d99a7a29e46d28d7693a71b0c5568a9111ca35ba1b4c0df000a2a340128021003e0da455889d3152a06e4091893112fa2a944a589f311b21e1c3e887110a6e2a124e9ca6714be1bb43208645116a236448c891519ba1dd40ce8d8486d30da45448927154a23643e289a7918e2a624d0c5c30e510da6010801f0bde33b432185bb1342252c4be812303722a5428383691561268646c87870bde190c27a8025003e268c4f98533150a000c6d18cfb14f10da646c8a5f1b61096e25b852084af23cc45f415989ea191a089c3a511bd00160898004822f05b41fe4115904e01a2027c42512010016002804f1551014e4a789a6800b2a3408b864901be008c0108005150234d453a8d3d14f2014c1aa8d8b133a267c4a88947144226dc68c832f07fe232c4648aad15122a642f787b30f8a35c43218a9d154a2ac427a88490ed9014e32481171b7235da002ca8d01be001453c8053022a2ac2029cd9f00a504563248927154a23643dc805280e3) (ReplayFast.packedGroup 6 0x376e4498ddb11b13a7e47289011c9e2cb420d8dd09d3b11cc38089189d372bd40434e99834e191a734ce690c8d3a5e00b80191ccd3a5635d86bd098a15ea748c1810d7d2576524895c9d1b12e42bd4e8b98761a345fc4dd58052061c4c1499590c620fc4ca88e513ba2404449882b1baa232c4648c551536313c7458c1111b2236c4c18d6b0d221a34344864906ea107c0c08be716b62ff46208bcf0a023a3430f8e6f141a1e6c50b8b7b138a0ebc6f38bb49d1b1b2c366822b18653756472890113ba3a4428488c71d1e37547464509953614245cc4e91955614245d04dd593ba224c472890110c620fc46c88db0c921a343448dd514ee2e6c5cc8b8f172e260c280878d030239bc36586cd04562e526eac33f085a0eec4c18a73005a2a6c54f8a87152e1e3c30c85010be239bc3668a92932b21ac4348863107e2be46398c6118ae021c46388c918363a445d18e95116a17c461e89950c921a343448c07189614043c686cd1cdd265646e88d91b1226ec4ca837507761e1c3e88bbf16ca132c5c28c0701d6196c30d8225007e02d44de8dd5023d3a564648ba3118e306c74a86110996265274ac8c7183619243468689180e312c280878d1cde1b2c3668c3d11de1aec0d18918932b237446c8d8913760eec3c387d1177e2d945c28c070cb6089401f8501132a1d9a748c86b10d2218c7478af9185a306c63980870bde19dc380863f0c22236429e825a9d1f23944ee89011d1a3a3c2f78e9113063a4e014802d0c313a462f78187085a185433b8ba09d1f2a3c2848b929d1b2e4454585089d17308c62b8c55153623944ee89011126260c46c842d0cee2e644658c109d1311ac1b94e87998a0d5a742c9ab161139ae3e88e6a9d07385c45f4d0394d62adc6814cfd8d1a33f2740c86d1229384e18f88be948f09943c04a1d948e28724bdca4712f527d670989f493e3291c4f84e3f8cea38fa73fc0cb068d271e4ef89c68ff31fe41fe4e7d841a09f273dc0af02dd39e63958e77862e22fa73ac3bf094539ce05483f69ce3218c72c4e6f8c3e1d94736ccc3141539ae04b8091156e01e42ab855909b2149a734c521002e00642618e67865222fa732c41b08e9398e04b8095107e22b471188151662213459a4e619c7a2c2272fc83f0ff5397639688f5117d396e3d9877e99fb1f2c04b809119f939664728914947b28fc51e4e578ca6395628085cf0a59394e03b80790e5a1cac43f4e51863a22fa727c8251c9b025c04a87c51161392e2f7863e9c931cac10687b70eb5391e07583811c16111c722ce1506b126ae04a8093076e26aa300c015003218024b0c96100e5390e28086249c831ec43ab4c97800e088464b4e3f8bde326a71ec09301220ef43488e309c77025404984611c730eac2554e37844a0d6a71ac8830ff538ce18c83f69c6303440a54e2f87620522716c8410ec937f621d8916944313d46fe49bd937a28841ab87671c5710ec41f89169c53032c1a543c9879203441e74e279c2222fa712c6851375388e04b80950f7222ba710c68111bd387e11287669c3b29544e0ca471381386e52a8a25948e289270cc44d1215385e02c8a6b03c2084270aca0d1c27285c4e24e11802a005c39e4e0f898612f42a94e0d85f6097a705c0eb0c45382646e848f00ee01d420d8d8908e9381e04b809510ba20544564e0583c622fa6fec83f0ec9371e2ff816e940b0ebc1b7494b92962c0458886911bd9252e4a58b4092a30eec46d494b92a235c44a88111166a192403c8075156e016c5a28a051b8e2ca46fe8b250afa1b3c48088b3116a231c58e860f1182232459e8b090d1a19dc0658b19164204247028a0b1296289c6fd88db076e24a458a4dfb8f0e1ee46fd8b309c0b2adc535861f0c4613d428080eb09922cc4586801b047e3442701c8b31c0308fc3c24dff847e1e026fec9511bbf23a44804dc7934637b2502c9510e7e016c02c8837120925464a88dec93bb239447e49519bbe254459489a38d122c424a8c1111682187405a8075156e015c46488c716122c741a180cb083610940b78109162a254447289291689253e4a789dc92a306e44638b1d0d1a2c644648b0913e619244d18b0512a21b2c366822b1649268e39f805b00b2371c41b88fc92a31e9c01f8397024625dc4be8951129628144d1862304ba03ac10d8d11161937ee2808df9909a1d926fbc8f1122d37d61d28317068937ce42687669be30e7c2564def907e1d9a4f9c9f31bdb230459e4deb9bc214ca6f4c4cf09f214ca6f3c0eb1bcb10f41ac4de391d21c226f0c4cb0c31372611287689a070c6c18e801a93e7372458281fb161207bc3a08d0313e6377e5908ddb8cee2c464638b1c93e719244638b1d0d1a1a243488b1916522c043d3803f16822c4405a8ddb068a109458a83970372048c4be894b13e614cc29b85010b9e2cc459c8ddd8f72236a6edc8b71bb30ce44804b11869a0d24212841b062e2c545888b0d072e06e421e80eb06b204846ebc9bd1bab29444bb4d03918e340c58e86771641340e1de8b01076e2c541d28b0d11ae0dd432480eb118e2c74346868916322ca43d3803f037204844bb897d12a2252c50289f30c46189429b86d30a02173c5a28b311a062ce26e9c1e90489353e6a7897a9b9307bc04a80911b922cc44608b3d0f820a1c1dd8dd191922c2249bca4b126d)) (q (ReplayFast.packedGroup 6 0x65e4c6819692c726240cb495b9316065a04fc969013d255e4b3809e80e7258c039405592b601524a1c95700a9001e4a18006927f24fc003493b9276001a672c73b11ea3392678c02d19e120d647a88349b0b004c6c242278066089a713c0af1c4d363e01e8d8e9e1b1cb47864509904a1422735c68d1cd53b263c48ec89d4f1ed47534ec18f9a35726edc3211d8136be1d48dda99cf1cdc6d742fd807a339a0ddc08d05f9030604581ba8043008406040f1806203c2116c0330459135601284d49e6323946654ca191e63282670c73719c1174604785d09e5f23b465b4f2d876e0a4a767c3b31d9d265604b89949e5723b44d3425b807a096a68ec92b1a3936de01c8db68bd7025c2f54527807a149a28fc03d0a3d148e01e85228a4b00f42924521807a1482277c02d09dd011e01b8046997f23c465f45ed812e17b22f2c0970bc917a604b85e88bcf025c2f340d58052035206cc02901b1035e01480d681b700a406d4311812a0c42187c095061d0c5604a8314839f024c0e74043806e010a0eac09303a9011601b804483a3024c0e84cdd807a3372083c039020d042601c8108821b00e4086410b8072042a124c03b0491090e01d8242821f00e408744eb805a13aa06ec02901b90c4e04a8312843300ac10c41d38126074a123c03b048d092e01d824a848b00ec12244f1805a13c2276c02d09d913ce01684f2842f00ac10b42138056084a10ac02b0429084601582109dbb024c76e4ef180523bc2746c58f1d1910ce01684329e531f3446f4f278cba382a792c04102913c8e2ba86b69e4330444608c189e3f1c9438f81cd0d3d3b661e08ed89e3b16fc2d888ae9e3722a42d988b09e3315d4399886f0ff53c5e4318df6946728fc5194f158082052a789c21b09ea1e02517ca4d145d3c460be84a69e1f0a5c1774f0d903a1fec2c787569e1706941fb4f098bc21c92783c817103201a24aec95d00e53c16378891a9e071bb448c4f018a6a14dc25884d4942b077c1fa495980aa28544ac4eff8dae187a77ec8bd07ed3bee4548595115d3be6075837b06b638543134ef789ea18fa77ac1cb095124de49b80069497249460749e39496278a779c7d711b53bc6051817f01b53bbe02081409ddb079c0f283f49dd722cc45d872d0e620aac1fa4ee981d62d4a773c21b06b53b9615383f49ce70c9c7394ee38a1a18fa770c6f712393b7e2fb88be9dbb06640be81d09db707140b581ac9db31f4c46d4ed78f9a236a76acea317213b4e4928c169c431f5c71048e18fae2382768c5e3115d3b3e10682929d9b13943ab483587fa0fd40c08cb0822b20a408a48339066019c41a4e278162389a765c8f30ff93b2642487669d8f08e41b54ec5889a0f7a760c23f06e53afe0328063106d3aee2f8890104563ad635b82c9030233440344ea78e56144c3c04e4581d639147474479834e06ac676447788f2020423b4dff8e6e37fa747c0eb0cb61892734c2e7055539960328067085d38261a48345030e035a6edc45f01f20db2674cce913d700b43ad49958b2a1792028c8e513d6014401c803b00f601f45618d11132a374e4808a27884a39924cacebb00a22ba401c803b13d62b0c6888ac706d22afc1128ead15a21e6c4728917107e1d9c5138a3f138626544498d53084a106c5668ac9199f0dfc4dec43d06ad2656472891700a227ac56183691ba6376c03e88db11b20edc33b8ebf15aa20944638ae486d31f4c4a840519d6a374c472805111ca374c7568eb513d60da443582df122a1bb475389bd132932462168900937b374c4f588cf0c3a231c74749958f8a3824456850912010da66e98eb5199e10ec4f58ebb1d5a2394043870108ca11cc0d38e59107e376c73485f90a42191434289951d8a0da43c387c517ce2ed46278b5b1d822dea1b4cebb13d63b1412488bd1172239475a8dd3010e1c044d38ead11b60dd41e38ebf104a20b454d8bb5189e2ff45ad8b7b055a3244112803f0f3607b44de81ef14a20da2762c8b90fa6236c1dd8a77173232444128ec384021d62760c397044a33224cacdd31d6a021c38089951cb13afe6a988b108560c3a4cac73f119e2652734c7011cb2069c67688e508e6374c75a8ccf08763aec7568e690c8e13d447e883f104a224c46d837507763afc69c8ec11d863a1c4638c129d87231c5d64ec1918e2dca75fcbb5189e2ff45bd879b1d0f089474387649d7b068c35d49eb91ca23244f585a915c927ae75a8dd311ca014475a8dd3199e27aa75dceb51ba623944318e711a161ee448b87010c621e0c16ac03b05a93ae64358eb788da245a75ac8e51d671bfc6654eb1860621ac45749eb93d635c2757c029005a185a756c6811b693aae3e2875e93d7374c4f588cf13ba20944ca4ea988e62462752c2c1085d376e44a88fc93d7374c4728915122e1bb437f87011bb627ac46d88d90cee1a143408ea5075e11d416f8ea7915222bc41585e49d4b0cac1e38471010e232c56a49eb9ba6239448b89150dfe1c046ed87c51c123a942388087007200f457288c713d62b52752c47505be22b46ea8e9f1d47232c750c8c918213a7e2f786770c29382644f88fc9bb723942318429010e298c4c188fc9ba7239404a80971c9e27745968e9f1bb6245448b8e23115e1f4c6e8890100ee01d455b89ab1c1211d446b86330c560c5c1b78dd3117d) (q (ReplayFast.packedGroup 6 0x35d2823c5ef0c2d41161d4904381fa0db2820c03f024140fe0ca818f024140f600889d6a077004450b503993260f7a81bc7c51a2d40d64268c5e995307cc654503391ba1f2c34d4ff391d223f448085f11fe63ad2818cb9f10922e6a817cb9d10862e7a05ec0bd024540b63dd8350a0571f1c45440f1988e210c622409d813a03c2814c72d0eb1409e0f282a8a04b13ac3ae5023a012328c80950218d32348280fcbf3087a2f0280ec6851f5d406e07e90198d0614543215017847e1474800501581120234130501391d223f2808c4d30e85403e3408fa4a01b314c4218c50a0172fac4218beca01323a46aa495f8786257a803c6991f49401639d829d1d95400e0cf84a8a003004c007803a9fff00fc12f4ffd8e5a207c3ae4ffb807e14da7fcc72b0f621d627f9c4291ad633442cb86bf1fe618627fbc0eb16c93ad6474890111fa3ad435d4ebb994623fa748c8e9120223f416485f11d263aec748881b105e01a40c081870d7e18647fac5b71d1926364c683de9d2323a448088fd059217c47498ebb1d22061c0348cd10d7e3fce0518f649d230b242f88e9311d2185430c868d0b2e13b403484b91d213fc647f82c50421296e42d877c931b263452d4fef941225f27f6c7b31ae93fae5f387b317d13fa633b88d89fcf2cbc5738cac9fcb1ebc5fe4fe3837204827f0c5ef0cf23f7e07e86409fbb088c10f8cc09fb719e43084fd98eb61d5c1638210845b36c42f241d984c2097c0ec822c9faf08946f94fd597ba0eac5d54fd3899607bc6ba4fd191ce3f3e40d88fc9f9b090c7e5c01903ba33a27e4cfc9181e19345fd4fc98c96194c5fa4fc78a0239ba7e2c7c50eb13f0e2268cb89f830f0c4714fbf889a0d627dec5bd0a3d3eee41287569f7317cc27084c89f6f16bc2f24fb588a2113c6564fb391760db24b6caab167a3e7c633493f927e25b215ac1f908060bdc14582b49f631a447d7c3b111b93eb60aa8ca89f571a444074fa9835e12aa7d3c5cf0a693e963df88d89f47310461186cd18652c965928013001e00444e54007800e279a6b0c9c706ad203e1e188dc82af35840ab42b5901e0ad27d0c3b111b53e7e47388fd120210a46514f9d864209127cdc59711f93e665ca86cd172535866b08c949f2f3e5c1c3839317113e5e5b4837d16d53e567ca8f9718621b5c6104f978d9e1b4c60f4f95989a30bc3668c3e9a4b34946244f93853220027c8c6ff0e02004a7c7c5b10b76155a41acf730986190a2e6c2a7106917262e685c919593e360698423068d3e2e07586269f1306940b84f87873a00fc1304f85833e07427c1c11500d23e06274875c9eff0b9c17581ec9efb08f43c24f7b9e0e1fea7bcc0850b6e3dde4028aaf05513dd62dd85b709913dce01e80390c853dc60d4810c9edf16c42f54f6d8b76149a7b5c0830b76041c3214f69888611345d44f6790821fa27b2c1a502dd3d8e4a58b2c93d700ac4f54f618b9e00fc29a4dc9970e318c6e48bc09ebf02043834f5d805600a41a44f5b8e763d6618d88be9eaf01fc03d87069eab17cc39c88be9ea706a40844f519c2a0d6a337cf510cde19ac3388b588cdf2fec3378b509ea331245b1866d18093d3e27185509e6713642a84af99e662be27a6c1a9021d3d2e39a877c99b333646224f498f421eac62a4f47868e0d3418d8212808f02440234f459e862dac1c08b469e870e5c1bf8b4a9e832aac59e80689e7f002400583289e7b2d5c0758bb09e673ccc610865d16b13cee00c81eb0af2201279cc31d0bea22fa79bc10306d93cd618882c3056e1ff2799c6550cde2d526c2ca370caa293257ec4b909ba2b9256ac015063a2b5257ccc491856195c5b14af5972e2e4c32a8ba095e301940b74aed805600a41a64ae9807a00ec3c24ae58ff62abc41e4ae18eba2a4e0ef8a9295bb1e245be4ad9976a0ec45ad4ad581962b461a48347058a084a566c5f10aee15bc564c4ed0c212b1e3468ac38f7e237a55fc57709912aee3468ab78f96237a557c7fb057a2012549c2b90421298e39a8d8494a323a46b7401b954e006a526ca8f149929265458a48948b2a0c5224a4394f6290a51fcaaf147d28de54b8a36942f2aac50b4a1195662842506caa3141927fe54389fe93fb29dc4fe49fb94de27ea4f2ca9f13c9277e54d89de93af29cc4eb49d194fe27424e5ca931395021e5358086936329ac4d84037804e00da023c027008d010e0138042808b009c022408794c6021a009c013010d00460088086801f003c043401b95e2006a526cad90035292656a801a948b2b3400d4a43958e006a51fcaf9003528de570801a942f2bd400d4a1195fa006a506caed003527fe568801a93fb2b0c00d49fb9576006a4f2cae90035277e572801a93af2afc00d49d19592006a4e5cadd003526c655b801a80fb01f400d407b80f6006a01ec03d003500ee01d801a806f00dc00d407f80fe006a01cc039003501564eb8054800f275c0034073946e01ca49fca37127d26be51b89e49277291449d496b948a25aa4b7ca4912dd076e52681da813f293404f49ad949a28424c9ca4d1395255e528895685b3277c16c419793be065a4c6c9df13a126064ef89809313285c4c4498b942e283215aca3f0569233652188cc8b5727fc2d5498993fa16aa4b4c9fb0b550b664d882d892cf26bc16c42b5935a0ad20edc99303b5) (ReplayFast.packedGroup 6 0x21ac43491118de6021a79fc30d050d2bb64358869010d27ae57689eb2222446c545911711b52bb68a08a7713d62bb4006800b00123cfc5228425147d453633e8d34a29719f446e4f3fa28229dc18b89eb15da0c6402e805f090210d479f8ab3001a002c0049149924e006a7b5c931003527ae8888f6b22362a2c45d88d713d644528a3c77d228b1e0443382429ed7444488d8a8b11b23dac88b8aa69ed7450453b8f6b152e0edc4988a829ed723648a08a77001a002c00483bd2222446c5458f6b0036451454f8d07222945168a08a77076e2a0c006800b00120eec4eb82fb11b21e1c18b8a7b063229fc21e83bd13f60dd4888911b151608941ab89c31a86097c01f89ff0f9644527b5d14114ee0c5c88888bd001a3ab43dc8f6aa2870a0c14382dd06254506888911b227544fe342913d878a2372895c2fb04b13dae7b586410c7e36dc04185209ed722f400680091ed61bbc2908db70c85438e45b88bd0dda438a892c9170e021bfc2318086a22300340058009222228fa859d0b3023d445e3e29114a223449454788bd001a002c0048e931516444446e869713f6445c8958a42a2431404716511791ba192445b890107fe22f4006800b00120d3c075912115060e0489e8a77063229fc88b843d1566447c1ac86d70d9626fc4e589930d760534762513d917a3a4c89dc8cb1515444645b8901117a3a4c545800d001600241989110a2731b5c72351378296051c0cd81d2a26b1ecc899c8c9153544c63bf8785225f1efc28f512d88b62462892c00d0016002451f88b7225a44948908900a24b44945598a9712522a0a896c8bd1d262a2c006800b001244ae18b9110a25321bc7bb51278b6e1afa892c8bd1d2622dc02f805d11fa24048928317063e10bc68283ab08c2345c69e8917112616fc893912901f204bc04382e1095544a6014802706e2050417581c1010d449e1d5805f00ba00247a98f850d360dc425587d705d60c42892c8b7120222f47498a8b001a002c0048f3f0632444646589fc9e7f448402e800d0016002479f83312222445c4fd5123834611d2890c00b0012109420a8328a23722f433b8eaea22f3cfc53f8a7b001a002c0048aed11ba10943248a83087a0e0488b86cb223e2934376911b152d447e0758359223b27144c58e0aa237003400580090dee19dc4e586c31515445e53d8f3f15da1094541838114fe10f446d88dd117a2394006800b0012396448c82ed222e11d454b8083034e446452686810c8e1dd429051199cb220fc1c08787001a002c00480eb06b2270c6618931154e39c43e890a913c9445e33e86890d262a3c5458a8701d60d644e2898b1d1e140454f87b3222b231c54d511383aa073c38c819d1231444646e88e50052009c0048cf522221a147a68141033e074a888ce5912320bb423a81a7033a0502887c42b1202241445b82c70689425e3399096a21b207c40e8068a21703441a3510980ca018c41d51078c4a44167368768a20714043cd803f0ed2440600f85348907089407585010f3600fc7478a0b141e350c4c089c704be0484241835ca1ff13042d78526a1fb10ac2168068a1f73a4448090f991fa107420f859700d143de2f18556a1eb12dc29350f387ee0aec1fe50f1841a1d62566c8f30be241e48298acd0d7d42be47e8901059242bc03485950e3e1ca424e90ef833e073a857c185030e42ba876c8f108d60fd2875c20d103e20741a28349030e01a2874cb290022003c51b50e78c3a1da410d836b06de11cc0844a5b8e66296a872c3a506d5438e6c7863e85270ed414950e18342041a86fc35905ae0d6a86ec4f90c49436e11c83af050533be7c68ceea1b31d443a985989eef22dc45d8f76a1af00440098038a1ab00a4016861aa1a7176c53e50d18c8616ec12d50cf8ce2196c61550cd8d1234f2865c89f0e5143262748e40a18f023c0448537162d431636b8c22a187178439450c1861612a285fc0a101a942f618588aca177209461950b9916a240285bc79d16f542d609090b39302283a858c1cd0e4542be30d87290e4616c42c988d90a8e179a856c2c9085d42ae29e84b709d93fbe7f78ffaa153251c54350a78e461ca42d885e6a14b28944a34d218d263482851c5c30e4d4286017803315c607ec12e509f8126025c3924d5f905e357a551cd9f186e2a8c84a4d9f9b3e4276396881b005600b43ae509b805200b430d8a8aa133024c04b8728a12f17bc30a4ebb91ce3aea84ac8e91ad1367e47385050852367a849c3ff094d42466b58900a11f22d430a50518e564142846c6870be2353264dc67b193541561909054a1171ecc3ac5089843e1d9a843c4b9210b163c2765083a0a61862838d0710a59420627c861ea0ff17bc33a8610a0fb19e430a507b85a6097a83cc5f10c2941de34c8ab6a0eb163c35f50738eb21d743e584ea8b93023c2e4507192ca27b2561c699158538be07e86851c5d41be3408c9aa0db3d9435f506b8d1a353282cd0590d6d41a64098756a0cf2a4c40150658bfe0c8c45f50638f621cac4128758a0c30c8482fc73b117d161e2c386a8a0bb00fc299505b834a02ca82cc1a50d7d415e1208784a0ab08ec1b5505382fe028c06a4fa7806a00bc7d38acea0a31ed41a8445199861daa227c451089e3252827c5c509fa14d2826c58d0bc9412e584800f002600444fe504989ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c757867d12522a5a02fc9eb004e2a0c53d805f001a002c0048255087610f44e888f11bee3ae448c8aed10ba0aac0d283fc84ab0034004800b04aa44645264255801a00240058a8b13ca29bc53b89eb005200ac1a483bd13f60eec4eb8eaf0c923d740138a8314f6095454b869309062a1a12ac00d0012002c54589e514f629bc53b89eb005200ac1a483bb13ae08947ae83bd13f603ac1ae89c113b627144bf834b07fe3abc3248027150606e4246812104aa28fc8b486cb1cb220fc6644a8b94de29dc4f5802900560d2475788d7005a35d454d8f17152e1a244638a8a9e2f29ec7ae89eb005200ac5378a7706924614547800d0012002c1de89fb1e2e28fc8b98e709e2f009c5418a7b001a002c004843b087a3c5c4e85185801a0024005911980a228fa88ac41b06953abe5378a77004e2a0c53d89eb00520034005800900563abc21e89d10696106c51f405d801200340058a7b004e2a0c21e89d1088e2acc478805c9d5f003400580091d5e28fa888c6f122213abe0068009001627ac014802b14de29dc7ae83491d5e2aac1de89fb004e2a0c53d9115152e24a44988ab3154e014446c8a8f223245ce3659168a22b29bc53b89eb005200ac7ae800d0012002c1a48eaf15560ef44fd8027150629ec8b091150036249c55991731cb21b2c3768a8f0ca2447a8b9cf5d1d5e2aac0138a83001a002c004801b11b21e1c5378a7713d600a401583490776275c17d83bd13f629ec8b98a87007e231c54d8d0713ca08941ab8d9504bd45ce41f88d90f0e003400580091f4a33244f251159d5e2aac8b0909b222943563288e0a9ebb29bc53b89eb06ea3d7284dc7c511b13abe461909a94df3abc537800d001600244658a4921aa1a448b950d58012003400588cb21aa2922823c679208d460e3de877ea3031dc445f517f85c61ff27c4c2ed08f901760138a8314f627ac02e800d0016002421d843d1232245c4e886f10de61b9c7c4517d854a11b41fe4ca983ee32a236fc6df09fa187a8bdc6cb122945e60cd810ea2771f0446f4eaf801a002c0049173001a002c0048a3f001a002c004913b1d5d3e267c4808705ce0ff289dc0271506458c54b8a7b06ee27ac02f805d001a002c004861d0cae03ac4658a492276272c3668e470c462acc50788e5138e0d6421d843d1232245c4e885bf1f121c0c1fe808105561fdc47e517591ba23643e683c6804f00340058009004e360c51f4dd7823e375c1ad516d844a140477c516b8fa2238a8b3c2430f09214e429895c88a7114c0738358a27700b401480618be21862013c00d0016002451f91670012002c0068a3f00c22acc53d917113fa45ac54b802706f629fc757ca4d1196292433b85ef1d5d009e004800b001a28fc8b889fd14de009c348913a94ff29fc22686d322d1009e014802700120f0c4af814b028e0704087516b80160024006917113fa458e4659161801a002c004916314910186006800b0012018451f51558692123c1a5512584363d42539c9c706b5018603088e5122e45540048061224a3d3453d917522d62aac005800d22e227f41bd8a6f22c245b45398d2b06ea009c01584630496126413e517594f601848aa912500123d34006800b22ea459e8b38a16a2eb449454788e50d96245c21d846308ca021c3788a9722d229bc8b08493120145a632b911ea24b23948925167801600240069168a2ab0184006800b0012454672c8a3ea26b125c3915133878633d254fc8b5122901860308a77001a002c0049171147d018653d800d001600240309155153e45ca854c6f312312a7e232800d0016002448c86cb0de61c040d4819f152e2a3c8b089fb0cae382c5058a0f1986271c075883f004e00340058009005645444fe837b06b6086c54f8a731a560f0414189e50f0e1f5c8544a9f80160024006915113fa00b40158225153e44d46ba9132a2c300a401383c3028145464f580290056459a030ca7b22a221ac43a887922aa458400680090016017c016802900c245d445c9179107245c44fe88cb0c3229228bcc00d0012002c8bbc8fd147d45d600680090016279441f8a3f13d600b4006800b001200ac8b888bf0eb627f43c388c515563b044eb822522da1d9c4658a2b1492271c2f78fab06b62a3c07589faa2d345c446289fca2c3454443a886b22c145964608a16a2c71a2484d515194f6017c016800b00c200ac04388690b7e16f42d9887710e6092c8b19151116623948b25151801a002c004801b13ca454441f805f00c245a441c917122ea27f28a8c02d004e003400580090f0e1e4c8a85175801a002400589e5123220fc006800b001210ec6648a731d8245ce4628a16999308948b68cc8a2e327ac014802b22df10941a5516b93d60dd41be916aa2db27ac1ba837922d73d7453b5169805a009c006800b001200ac3af8787147e23fc212891913fa10ec248848f04fa275c11283791991459e1db8348a2cb20e43ae5163810e21cc434916180be018454d8837001a002c0049155119228fc6808a76a2ab0034005800911ca28fa749c40f07e927ae006800b001227ac50b8e9322a9457e17083109d2722f4749515d801a002c0048a3ea2b722dc22d91598dce24628abc23508ba0dc28aac8c31515454e15287fc87c30f8421751518aa627fa8a7c1ab034a0fe28a0c6f11e61446e0d38140a22f) (ReplayFast.packedGroup 6 0x21e42318916a35f2c34008800f0026290a8d6c1a9020d46ae18688b0a3532fc44918c76a34f2fc45ec89bd177d469618e873306362ba418b83191eee164425c84bf0efa1e141218e49004b1ef441e4023804a008c3a151a38196034c0b851278be2449c11551a1815a3d4a8cfcb010022004c00789faa33b0ddc1ab519b917a0dac1b79199834e042287fc55921fe15528cbc18701a946565c78b9f17261e4c2808e6f232321045ce5189a2ca0d5c1ac822501d62d728b2ccb9184943ee03b807500f217c430f86cd1649002600490faa1f3002487c4cef801233ba87ec00921f9435e00490d69abf00246af510d8012443275dc0091d7543ae00490eaa15f00248574eb580123ad2811c0092045405e0049016a00300248004ff380123fca7c1c0091f05173600485cc80fb002403e4f5780123d5a7bdc0091ef501ee004807a8073002401c407f801201fa01dc00900753dce0048f72807b002401e4ae980122ba241ac009106904560048114a12b002484a4f0780123c1a704c0091c11260e00489829adf00246b74d69801235a26b5c0091ad529460048a5099d700246754cb5801232d2034c00900d132c60048cb0994700246514cb3801232ca7a0c05b00b2015c4628f40805700ac4ef918923221a348b25191916e240445e8d490056464c30c9189136246440c38339003603543458691146e24ac50b51938b2e13b28c8c8bd105637548c7c4ed0c314636495801aa31300240158d49116e22f44d886110b2e13b48c6898319464624480402b8056463a6e6c8411f8d00ae00488bd0056285c83589ff22fe29346a4881b141a209400d89b11abe22ec01d803d0c921a2451b85cf23221864265874f0f0227943c985011b9a38b28c8c8b72315463e0048d491362357c8c6c8b7117a18548c5c187120100ae6a4882f104a00ac00d5189859222f441b8ebf09c6184430c868f067203528bfc009117a45fa8c3c58f0af146161608312a2ff19dc7b9510f830205ba6a4c8b711f934be15c82a893d700246a4842500fa27ac69783b306220b0c4824d2f801227ac6a4842500fa240488788b706220d1413a8d5d041a458c50b49eb8012109403d803b007201f44f58901116e34bc88bc8e5222d45ce2128497030645c64809169916e0d1a4f5cd490036109425283b713d6285a8b1c8c113bd35262128d49212320b44824d49801235241cf83b32122109403d807d136224144808983104a22dc47288eb042611fc1a5915d830612a26a9cd5311fe445e475847ea12300246a489b114a21094250909111d6013a848c00900f626c40ba8905130620944ef818901a63e7e4638a489a9300244d8842500f600ec01c807d1f3e0c341858905104a084c6a44f9f801210946c184a5095a3e7c4808983116e060c1a34f9f9aa623fc45b836f08fd39f61d98e7c95671ccc3c24aab868e0d2c1dd8212953700244d88a9b19452a9e4938a44953710b454bc8e712012a0e0048f9e93fb073c39249eb923e24b45088a3f1b8629122d2c6250b4a188a015c0091362247c4968a11147e29144729090805303ac08e401d8fa2003634988d880171a4c7d2400980562a6c006800b001227ac541801d155600a44fe49eb80120034005915d00562a6c8b889fc803b45744f58aa7124624bc5598a9711ca450400e8cfb222e245a8b0c7d311c5454e47a873310e2454a88cc86d122d44460d08108a1cf225439250db8f7a24f284ec5210c8d3fb606f83729ebb054c22081969e2f0bdc0fc82589d5f04141b94cc9999209126bbc2dd09553326175917e95db117c08449fd919227f2043c19b09550076043801c951f1b5c3114a8b83720472543c46b1bed29fe34488dc94f71b343114a779986439a537c501220d29ae3e090da8b3b1adc2df87fa805b03f433f832e805700340058009147e003400580090b3a285c016802b13d62a9c412875d14d322cc47e408788e211cc04349eb803a27ac006800b001224b448f892b148a2acc54b88e51a0a118488886f30dda245c175836b06e60ea4084459d803a00340058009005227f4534801b0b3a0eac537459d801a002c0048a69003616748ae909d005227f45358a6f950624c48b18a9694d700340058009003600744f59163152e249455988e51a0a118448b836b05d616fc43f4945824614d40d7894494d300b4006800b001200ac7558825147d29867368624911f0ba4122459d805a00ac7f64029803a27ac014802b074a0d2202fc1c50e41009e2308916803b00340058009003a285c2ce8a9b00be2a9c0138a83124628fc5098ab28b3b00340058009003a4592284ce150c4909562ce85d080bf00340058009003a285c013892d150501764478536803b009c541800d0016002402f801b003a017412a401d801a002c004805f00363abc0138a83003a293433e825592622a5a00ec02715060034005800914de29dc4f5802900560d241dd89d700be006c17d83bd13f60d2c1ff8eaf0c923d7453d8a6914c200740758359138627144e08d4312fe262c4ed848d037206c454b869322c2447c5438d77007e4374747825f023e169410e82210176330202fc00d0012002c5378a7713d600a40158349077a27ec757834b0c923d740138a8314f629ac02f8ab3088e28fc20d8255151e29fc88f8a970dae45844e588e911fa231c2844255804e)) (q (ReplayFast.packedGroup 6 0x254049805900ae47ec2564a1f84620daa4f9c3b90d1e034478a494b92962c044608e611679252e7428b4506622ca47118b3113e6286450f8965130e231c46088c916822c7459e8b0911ca24046e18b1524a22ce470380511cd60da45908b1924a62c1469386570a0200fc4a590fb1bd527ce4f98b409623116c48b49f39622374459c8e85168a239470389011bda3d8c4f992538e7e016c46088c9167a2c2491f833f11b93d8e7118b311ba22ce45888ded16321e347428b4511ca1cfc47e88071c0e0cc4594807700ea01e43a188c109962cf47b180510be22c8459287030d9a245441f91ce9bdb494c3468deca4a7494c46c8deca4a71f446f64dd196823a145a28dd11b862c54928c33112622ca2927c01503ba3822926c5fb0bf226c2903c3a511b5388e1988b291c462ce490392429ec718447b18618a40f2d049268b3d00ee01d403c9206a49b0cc45948e23249724ac59c4e239d0a2d147118deca1f70cc459485ef21f62c82924c9dd1681491e4988b38a48b11846d3524392622c52920c92b167948ce198892b165129e64318a789d0b37b49198b1511923a145a0523f8c3618542f984eca47b0d6c91dcd9504b948e67d58d3501a948de00b80d4a46b34f44af8106a4670cc44948b28a463040c059522f862e4392916c1dd0425398646388c91cc22c72915c4bf0a4148a640a88fc9f171b4c32b8cbb1c2a3e2a198c3311681489e36b8dba95fb138457e522591063b2a7cec36d1f3a0dc2911c461123148863d988daa43f037c69b521d88fa07941fe521b8bfa22fa90cc0e90dc2188a908c3a71d8d47f62ff816d11ee1aea84cc207069537ee3d6894d807e0e5c4a64de38aee1ada198c331167a47f41988b3d1bf62d146f18825123e2ce26fdc8e512020cc459e91fd1bc601d403b807906622cf44128b39125a4842645c7b71915268e4618b1c8663378c04b80930e4a1b2c84c86490cfa1a243498b21163237ec472890106622cc46dd8a0b198648644d18b2ca4331404727881b16722cd43c98e2c866323943f8921916222cb43d9833111b5486658e921780ee01d403c92159196412a198c33d06621d6c6749213897622fa6fdd0990d122c7433e869716021a4c6f1809701261c94365807500f21c246ef8dfb11d22d1458c8b210fe201dc03c8e4f10362ce44408b351086484c71e8b311a1e1dfc28f88db0bfa12dc45f875b0662099470b52138f0e1ecc8e78b309bc7025c0498725213201d403c9213167a19f447e89dd1bc5484e03c807700ea24144ee8b451246484658a84252401483e1a480a11c1148362618520a413130c293520382da0fea8ffc13f01b9463e06286a0a13f19647e34e63897a13c2729c16d0d7d289e25e84ec926b025404989348fe322cc5a091ff167a240447e8a27102a1fc459c8e5311ba42645948d791262245c2478b149ca7289c3968b2d168222cc8ff8b3d11fa205459c807700ea01e44d18b2912624822513cb41116647fc59e88fd012e024c02c805b166a289c59c88370e561d1459888d91082394c6bc8b290cfa1a4c34b872516422c6458086cb1c79394e59a8a271672016402d8b41116647fc59e88fd106e1cac59888410e8a236446d8e531202245448b86cb091e2c544988b290d261a5c84f8b19160238f63c991ce944f2d0445991ff167a23f445c8e4f144e224c46c8f631c7a2c743468a770c3138f67278dfb918e2cb2513cb4123fe2cf47278b2d116623f445c8097012a22bc3e88a2714ee18445884a77897a464a513d1ff167a2d046fd8b4500a22c847118b31012a025c45787d1163214043c388b3122a1b2c48b8e4f1c222cb448088bb00ee01d432488d7118e232430f8b1d1612282c71e8a77144d388e4318e229bf72d048ff8b3d1c9e2cb402d8dfb0e6a342c7b18b1111721a348c74dfb968247fc59e8e63166a241c7278b2d116623f440389011172025c04a807700ea015c03c8b311c22221445787870fa22c649018b211bf6288c51788c90fd2231c584855b163a106c71e816f16021afc8e7920b8dae2c92901c07700ea01e49018b291252482658a920793564816464904aa40719f484c51ffa3fe2ce44968b15168222cc03b807500f2013c900c8c5209547fe5a088b30b5247f64608b2ca13f2c84376909ea3f712ac22d8436a3f3052c0a480a1021d47de0688614a3eb08cc14050f58aae43d42ac4cff88aa0e7c03191f302fe060c64f83f3094623d416d8cff068947ce1cf8346a3e30c3445440258f6e00928f7c429194547b63e9870ea3d7106c18c83f4a23323b488c51e990121fa2842cc932109479e1b7888f06d9479600b80d6a3c723d41538802a3bb0d241a2818723b9478618c8345082f105c20c8068a3bf0c6c3988349068a1d643ad81870b2e47761648068a3b70c941938a42a3b31f046ab51d792ca187a8eac3bb077a010a8e9c69b0086154a8e8c2ed08fe020c44051cf8cb63f1a8e5c5ef23954736398875ca39719dc30851c98bfe17f452141938d6e1ae447b819902fa05ba0bcc8650dd617020abc6a9032605e40ab51c791d6240447e841f130532464738c9119454716405855d0fd1470e4808905116a22dc30c8755069547062f186870e3d46fe11b877ea37b46ec25381bd00d146ee18584a4a37323941ea91b3235e46de38091b588ca24628d9c8e52363) (ReplayFast.packedGroup 6 0x1c7a881c1a708e943b6054816ea1c3015c48c8f371229435e02b800f21ad43265cf91911735427e2d6858d0bd1413e21986b6a04f08d41b54a8b817e0e345455001875e0ff40f282449fcf11c47c34fdd8dfe3ee643989149f0f21d448b4f7d85da21fa7bcc0570022004c0078a3e9e83149c79dc5550aae164c2784f37834e337278cc041050d3ae602082849d0b0bac03c4e83820a190203cc05700f1120e32d84829af322dc6bc4e6b86f632ea727c3231e6d21f602b817f00d121ee43d808510f9120e1bf84829c9b00cc7ee4e3b8f2e427a70bc8411c7937be32d910295fb12f457e4d7991763cea54eca9d1fcd34be41390c89a07194c8274cfd8b7e3de25a2c7af1f0d20d645c883496831e4c8904b3d91ea45f259cc7371ef92cc64788eb8965b23ac8f54b298e76478a590c8f31e312ace4368ab296330e9c8ab4191863e43b204ec19101392c563978fb8961b0b8c8134b098b6a48aa53bc74b14ed2c160ef8d2e960302a48704ab18aaa16bc2ac49b180ae0044007801313c926ae02b8011001e004c52249a3956224d24a5c0a9222124d602b800f0026004457442d5970608e462f409180ae0b5203cc011200101de108875c80eb0ec483b405780f201dc03a80912096252c5968057163237bc59e8cfd24a11fc627386188663220c3fe409181222c548fa83308c570e7c230836a86632cf41988b2924aa024458a8dc316810256226835681230cc459480911682252c59683311652393c923409391d23b7a02cc015040e382202bcb4100b2015c58a894b165a0cc45948e4f012324bc59e405b864a22fa02cc3311652015c9238b1480af016402b91fb24bd016604a805900ae497a02cc94b1c9a2cb202bc09501221fc402b8017003212ec4d58e3b00b2016c92491fb24ae20e46e189350651015e04a894b165a3b045828e3b161a0244294807700ae016c2758fab160218ac4d188bd1c0e385c4d8874f13ba024c46b8615014a48e24d8c331165219b4048805b0a5213ac4a58b2d0fe201e47f487591642147c8fd878116722cc42e782252205268e048805b0a5213ac04a87f11346236430489ab917e23945a049a38122252c596874f249118ae4a58b2d076e34d468188db0c1e1d4c1a44095812a2d021f0c5ef117d025604a8f411b862c2204acb3d13462d12048c09512962cb41988b290fe21d5c8fd8b3924820cc459487f112962cb404a875723f6016402d925710721d6c7358b2100ee01e44d5887f012235e43f888e51cb2236448088db0c560cf474140919642252c59687f100b2015c0488201249a497c47288bf12023b041f08916935739ac590805900b61fc44a58b2d012a1d5c8fd925710721d6c1988b29135649747429263249a146c4d88d790fe2016402b88e51a5622fc4808327085d497602c805b0fe2252c596875723f6495c41c875b00ee01e47ec8e1703ba1e043bf888111ca22fc92cc62d11b126ae02c805b0fe2252c59680950eae47ec92b883916720cc44d58b28a48700fc1cb82609cd70254294894b165a0cc43f8861d24862cc43ab91fb24ba39ac92f925924c323644dc869a9cd714a404a861d24862cc43f8894b165a1d6c92e926100ee01d403c904b1fb2498c28f8017098239ac928526392962cb43f8878104ca3b5a930c7f100f200640ee851f0f01496602c805b0fe2252c596875723f6495c41c88e512021d6c92c86110c321a4445f80a50676465a92fc3311af22ca292ec33116521fc44a58b2d012a1d5c8fd9241167149663f880790bea17cc28f89b1249707743c052438ec202544a58b2d06622ca43f8807700b201e402d875723f6495c59c883910fe24ac4988d79167a2c5447288db122e2cd62478900935726ac92140959bde2cf43c380951642252c59687c516721ecc598924b168a14041988b290ca61fc403b805900f2016c92c875d24ae2cd441c887f1082396492dc6cb1cdd49664a58b2d0f8a2ce49258b450ea24922925c331124a2ca2262c4c50af137be1988b291bde492a92bc94b165a206c5a05233863e11ac1b54defa3f6268c9248b44963b194c6dd49a386622484594409592962cb43f88b1d16721f143e487b1167a2c148fd809506ea0e4c1ce838716122c04586831701fa025c3ae81dd23cd025658e8b3923f6252c59687c5167a1ec459887c9160a1e1c3f8807724662c243ae8207048a02544a58b2d0fe247ec3ae8207249a37bc30c89a29bdf03444d14097862e03f41d1836e812b252c59687f123f61d740f78b01007e02541129257161902568fd8097012a09744ce8cf71bde22b292bcb3d06622ca492b892f1629495e18b833116520e7c1b5846124ab24845a25233963a2ce44a58b2d0f8a3d0290bc01501a947ee4a58b2d104a2d0258ed233167a472c58e91fb242d49464658b1ca3f749448fd5253862e3824907801523cd47ee58a91f593562d0249ac415126943ee3e28d289b8b138430c409192962cb43e68095012237127b1c0d107720d22742c94b165a1edc04a8091040247d26e2c20d1b8939ae4a58b2d00f239ac30c84e11362147c6704e6b92962cb402b8e6b0d22183c72480d49cd7252c59687b700ae356c6ab83c501a9398647888be9c47111c8ce4e0783ce090a4ccc21b133129ce5398a2a9bdb077c1094deb8836240a6e8c68f0c29349e15387fc8127))) (q (q (ReplayFast.packedGroup 6 0x3abe2398eaea6f74ddc9bd538f9d0a1e02645c72b19154e363db8780a717041422f8372a6e3147422f845d26e14e2628d8784a70f1ca437585e6a70b0e9c992538388aa0fda9c0c5e70e514dfe6b58904a6fb040c9a252f9a5f224029bdc1ab0b7e0bb49bcc00f002628429bbc5bf03560bb400840bd836a02f29bac30705594dce22f8091062e0e7c22e90d706dd4dc6008935ca6df06bc090536d90ca219c86b536b97e624b46385369915e229c161830ea6cf350c504825f0a6a0bc42e188aea6cb1c0408284730102376c3bd8f910c8e17ec03d5363822a22aa9b0c86312354d7e18b83a11d8d4d7628d851d001e00f29adc185039d4d66009800f002229329abc31707424c929aad2d1126a1dc445c8646a6a724bc4d5535197c224bc6104f05848201e443b8f04a02f090480b8646a69f21a4742534d88460742770c8ef1dc1095629982550a6d4d2e0218556a04f0c5c1d09026a68f4d1c06b934980d213a4308534780ca060c2f38720a68b1cdc39a8038a687382406b806304254d0615f8310a67f16bc28f533d8d16185299dc20706914ce6120933788e20daa99ac87710f2435a999c20f23ba1d727c8cf910bf2191a998cc63170e2e947248c58a65f11ac478891ca5071ba4941532d85ba0c42429c85510a54cae3de91aaa653119448b4e3b909a38ea993c0cd068d4c9611c836ea647108c2108068a6433a7c8e58187263f165c034531d819e01a298cd3190d754c6e2f8822b26331adc0b2856f00d14c5e45a88b9100a2abc58649e58bfa17fc4f25315937226ec34c87dca6271b3c32b8e46a6230ec41d78042a61f19dc725530d91ca3c0a985d30b169e0e0c5a5530b87360e245d4530998da2fbc4988c48a1df1ca4877871ea60f357c3a781870c354c163468db4a60723ac45f530185760ab297fc7bf11b54bf6100875aa5f7240447e92f9905643f27dec77f1f7a1e0297bc2070eb94ba62f792e9185942a623290a885470a8c00852f5902a2772979c8b5153e245c0d586f108c60042978c70312394bbe3c2877f0f6a147a976c879122d4bae11f82310fc14ba62f785f50be6293446088c518462e4c10392d9a5d210ac21692d8a5d322d49728d5f12054b9e1fd81a302e14b9645e80d306954b8e209841100d14b8648192df883e107403452dd920223f420f8d5ea5b7157465652d9917201a47c0cd5f1f014b5e45a88b919ca1ff465982c90b2220f296ac34507920d2a6e8c0c51ba147be62486c31875015e02b91eea37b015c8de51d580ae47528eec05723b9478602b91e0a3a7015c8e94c9180ae32428e3c057238d477e02b91de8013015c00450f980ae43e2677c05719dd43f602b90fc9abf015c6af4aa380ae2a8a886c05722193aee02b8eba9b3f015c6cf50e380ae438a875c05721d542be02b90ae9d6b015c75a4e9180ae3a42811c0572045405e02b90169fe7015c7f94f8380ae3e0a541c0571505173602b85cc9ef7015c7bd401180ae0042007c057001d004e02b80129f23015c7c8411580ae045284ac05721293c1e02b8f069bab015c6ea498380ae260a548c057152135be02b8d6e9ad3015c6b44d8f80ae363a6b5c0571ad5294602b8a5099e3015c67842fd80ae0bf2675c05719d5010e02b8042808b015c0224cdd80ae3372034c05700d132c602b8cb09947015c6514cb380ae32ca969c5130f054b4602b8079001e004c008803d0f054b3e4318a790efa144c04852cd8d9a36ea965c8bd0be617d41a481ff00714b260688185221622f430a4e438cb2390a963c8e511d230fa962c72f0e62285a961c05721fa23fc163834aa077015c009903a9c0716ec2df8e02a58323cc3fd4e9b80ae1bec37e8e9aa57f245c7428372a57b22e495dc5970c314ae602b820d21e21d6c2cb91dca56f31c42238beca56b38b46628358a2071bb4781891505da11d4881819d0c8a150439352b380ae1bb44788f03122a11bc66e863f0c8a17ec083441780ae105a958c2c9058e0d3281ec057002640f279bc05706de1e0479b877ea55f16e42fb86b6a55b02840834f0b83563c2a2e2c4ff0b8a14d2955c8bb0f023d2c954c2eb048541c68388624852319f414852a78c2a186434384eca54b31dc951c92518952a6e02b800f00262a6a950c8030ff60b9c154529f821606b294ec0570022003c00989d0a5331fec94c8800a537015c42e8f7b1002245c94cc73b252f0b94154529580ae324447e5293a35231ca948cbc312462f5a947c3c111b94a36112879b0ed145861e09160a517140432d8b41251339b431352878b6a12fc2bc5285803215cc155528380ae15bc034815f0d754a063e0877ea4ff040c1b9527d84023dfa93dc081010a147c93cc017021149de43c891ca4eb1c8c392867b0bcd43b60d090ec82f314742ed8178a4e7060c0e752718f621dfa937c7b50efd49b60b283faa4d7144431f5269909a2e72933c7d51d7149961c48b88a4c711cc238904aa4bf1bc4665525d8faa22c292bc46508c6412a92ac1ab0e49494602b88a70bc235ac482524d820201ea924c05704f2010a923c5ad209949062f3871ea3230f045b487a1232148ae0d481ab06d9369e11a8da6a3f708cc14151f58cfa18fa8f5c2410efd478e1d5836aa3230eac1e183c117122d245b482250ca2382c7368766a2fb03ac88351578aee147a888c5e30d26) (ReplayFast.packedGroup 6 0x4c8ca23c39f0689500e190801909d64baca015421a84e020c00c8015288a1af40b78065030205f427585490a8e1c84a1054458106006400a88b511e61ae443d816f00ca13ac29e85470b81509e19087530e62021400c8b210f6a08fc275940383da019c15643c981060a4c0428e0508f60c5400c80150f8e2944275806502de0f24a2186bc8793020c00a806502de021423d8a51116a0f22702c3150ea61cc414980830032005447786fb1e9a05bc032818102fa240c83984eb0a92151c3e3872128090c5614980850106006400a84f1086613bc032854902de3d3423f847b1a7a0a4c0418433002a0064278806502de0c5470294270d7938167028f4d91de1bec35e431588660214041831508f6381435e86e514a25102702c8b511d20f26a2186b8862b23bca01429391ee0c9414985f1199a23dc14985f1062a0c9400c83c90fa213b4033858f0b2638147a652e18a020e147224f4d91ee17c435b85bf224e0f944818f4d1e5a50e27a6c7d3010a3d321e4c8f70526449c1f28903062a0f2497094438dca5102a1fc8c118ad503624a88aca8130ed488552e1862a0a4c47b912707ca0f240b283ed0be21adc2b3806912060c94949830b1c0a0b2a81ad03518cd3b7e628884d189d0f2647b912702ca17c404180190df6500c2b385b50b5a13b42a4854d0faa18fc38f846b00d2116c0e98615079247e4829820323c10a4e18a801905261f443e284ee85270c5447b801905261f1c3d884eb0b1e2ca476f92e10d961bd447e8c7718c231cc6038c2d1c7631a2970c31505263b7c00c87c709d6163c0328753064a23dc00a92e10d7a0f94a1f4edf8f8e1bec4348edf28110a4e18a832511ee021400c84f1086613bc03280670b261eec3ea940d1172500ca2185bf0d5a0a4c10c81df07f6103c7a642938b7e0c940428015288a240c1499438a88b0c941f181ed049211547a65443803223dc18a8433280613c42c984ef0a924b8438f9441a87631daa1fc293287b31cc4628ba2a8071bec4349402a81b23dc35f86b707ca1beca06543b98e62484625540d864a005448194391c0a0a4a7a6c30f11590a4e0428083068a0d2c06b8293074611f218ac32511ee3d342f88ccd11ee3d3489383e51206503418a86e5254b4a94637541d87760d1218ac8f7283a3d342f8912707ca240c0b283ed0032005435b85670b6a13b4034930f0a9215343eb8615062a080ca1ccc57286f23245d1543198ee30b43698c4aa85731c461486d3188d0c56042808305960c5424a849908aa3cb48fc80d4a8471cdc45f4f4da83a503447b801928561f2c3a984eb284601942c786f50dca2ca447e86cb0f961f3402387b3002a1e1ca188f4d0c924a94a1acc2918e23174632942f286721347375431980e31bc6168c6918c2385c5b2542f98ba1404601542d849207b2a15c8f7285323f4a0a4f4d810a020c7d7847d1e9a3cb41e180db028d509e372942591fa5012a11cedf0ea61cc4a06832511ee006427594090b1e2ca435e887b07da1ddc0f64edf8e620c9447b8edea843240ca02541f98561b4c624541da81a23dc47e9416a8370d141a583b901ad505e6378c77123e31caa06c32511ee021400c846b0df64b84a0694170e621f2c3a987b30f9a22fc12485f103da13ac1f6858f0d79505e37d88f7282e17c4a0cc6b70b722452a0bc6fb25c2505662b88c71835504ea09941516a6195c60754158c9619445ac54139842302c3318b54a5c323dca08856725c1504647b86bd281f0f94481540d88b6502e6378bf1125a31caa04c7530e620c9447b801909d6163c2c986bd0b820fb4291877903d9501e38f940598de31cc4958c4aa8071adc2f884f109de164c29e85c0a8031ba49ffc19d0e414ff62a2859309d54fee9748d4ca7f3089c1ab4f7b80d215bc7bd526d882e49b29fbc1a703420ff2542c1a10152043a400c8b30f722a123ffc80111661ffa9fac14b1e52011a9f9c7c7087d378e47985fd1bc532f62ff8cbca7e311242258c94a7df08341d9834ca7db22e439586430c8216ec90653eb844621443b353e98dde1bac9bcc01126f14f9e2c98728a7cb0c049f1c45d09554f8618687bd0509445618c9114a7bf17c48938e8d0d7d4f762f88ddf11fa206c6af8181030e449c35f8e8d0c314f6e4968bf3212a31da9ecc8ad114e0b6c15b87c9061d4c9e0349323264d47ee0ff91faa7af1a1c6a653c590da4f129eac8bf06360c7401e53d391760d229c6c72b04664e329e8c5fb0202191a9e7c4cb1c914f3618e831b27294f2e97493c98cf247da9e3c20906994f16476891ca787034482353c18f0a1e0c39587e2a77f1cac3db877e9f5b053c7d653bd85d2090a9dbc701276d4eee09292aca773239497d53b78dfe01e29dac6ed1ce14ece191832100554ec60d2831f07fa3c2c15d82aaa75f2d946378f6118954e4e38086ff275e09049c988bb06424e543c2539384820dcc9c9863d16714ebe191800f048249fa9d6c03b06e54eae190807aa75327749d3c9010852357a9d2c8e5274721ac48b526b8cea49aa9d0c1d109554e7e238847300254e7611a8370993b1f0c2878c9ca7371bc472c539991ca22fa9cbceaf272611c4487935d0f093e4600985171f214b4e43b92d2a307218c8c153958a3600f299ac10526694e4e757837324fe4cd49a2938900714e46334866516a1)) (q (ReplayFast.packedGroup 6 0x50a42f88081289618542a488b305be0ba41768085292a523c34488ad0b261c742768017096e05bc3c281810fbe1c34a1e5495a85217c4040944b0c2a0b7c176808520da523c3449292a92731a44268c60a91f522c456506da85217c406d88ef27be068c83686cb0df6244c37386f70122522c7bc81a328960b7c23888ad291e12dc26c84dd097a1e143ec923f0d22519aa48cbfd176a31446278c2328d22d6aa47c07d015e501430a8e2711ae1f045689438a91b0ee41a3548b8a8e164c2f2506da85223bc9ef81a3289617c435b858f097241b2a44c8f711f9459e3e09166a90f003c00d54858cbe3082a41c03923cd52069bc8013001e40ec48f801a98fb0894655438f871e2ef41bb8bee871f31f41c7547f9242311aa3ec31719bd51ee6388c4d125631d2a3cc6fb28ef1adca3ac5fd0bfe01fa578c013001e2bc4278547389261ca2a38c8c711863152a25c0a3289551be6378bf128bb24c4625544d8bfa17fc03e5401892e1ca2951d2a318dd2c862a3859309e50a4e16f82ed2646164c45641fd80ca019c21a40db8526036c13b801103fa23dca00944d16415006398875328012c860fe829301b609dc008846d11ee4f7c1f2890308ae0b7c176801916425174a36cc7718de249c5f8546184060b2aa2ec7d1115a164c2764b2183fa23dc06d93df07ca240c1498277002211b422b929283fb0a4c06d827700220b9417680910be200640fe87310ea6139c2748ecb03da380ca308e8d06424f7c35b8b2103021b2c4819463167251743e286910cee519e6038c6918c230b46378b6528d22efaa2fcc5d1702300c5dd8b6122da30a2a2ec09100220b9439881ed05da0064a318b390d960c8476582df28be5174371868b0e2e22b4a33946b98da317c6028c67177a30ac5b1946981d64a2aa33cc7728cb247c63754638c62147aa2fc2df05da1b9ca2ec5e5284b22b4a0242778356068c11586b911e63a320fec1fd0e7623cca2c41fda84a0b94174808101b617c400a82770a9251840fe87d70c2a23741a0821900c648e406a83b108ed07f606d808105d20b9413b854928c20054271854728ba50942f8945f05be0bb44749293115a1f6ca0281fd0e52072c03454618be20054a2f8e039166380a13bd45d05263a34a1282df05da020406d8019002a13b4032859302de4f7c35c88b31642518445687dd04ee237433b86890e0d518616f82ed115a1f62a2ec2ed28ba14f459c545f8c2a512c9ef545d8e6e0a4c74682ed0102036c2f88019002a13b403280670b262c840b793df0d722ce428f86e30c621854a2e87c104320d0446e545d91d25014a2dc2df05da22b2a12c8ef284a513639d9458a84b23bc04080db0be2006400a93df02de512c032906da88a13b206dc293003241b447b80db0e621d4c2a69401002205ac0d586b91d1a15bc15384eb0ffa1ed43e38882a8030c941749377854207b22a6c46d08de004206dd06d05260064278843309de019403385930a9215349bb81ab0022119c23684570542024419288f7002a50546f580db282207b410c827728021c1c087814721dd500647b85f72801504647b88b92803240c1f286bea6ef5044a0a4e1b9c363f5a836c019002a4ddc45988b90e8e13c4219806520da1ada9bbc29326ee151c2a494290ea61f2c3e3944d1d1a23cca2c8011280223cca12545985da0b943fe544d964251340d5801101220b940f688bd116e1afc0c0817d12061ca4a0254558dce5012a26c6b902be004404882e503da22f445b86b6a85350a44749414a6ef006427784eb0e621d4c032858f16432c849bac1ab03461ae635c88b50d792c86008809116420b94701c8b703d92c8600a8011012205bc17286bf117a07b218ac47308e20042149c293062a17c4a268b210a92153429e84e709c6380c39d88f30aea1fec9bb86b69c07020c042847f08f617c400a8e03224e512c30a4e038be2021404180150c2a512c70193750dca34f4a2a53758be218544598e4b26ea34f4a2c87daa6eb0c8400a8231074e0dbc9ba81fd263a0422a2cd1c128ab23a4a20544f86425124069820300d1380e4598e011c0616e435c544b82fe05ba590c08305260214a26847b062a513c3a984e928962c8437294212881514603182ac964317c459088f31e452c862f88083010a11fc3988b2108f60054a2a945128af4334952545186421f849759451074e0dbc022812702621852a2ac085010611ec3e294410bb61c940c984990b7222b2a29cc81180a30ac3298c48a8a30c843f092eb074e4dd60f6937504f92c86190808501060054590823f117e07b470182ad00c605bc35c85b50b723802a27c08305260214a26847f064211ec18a85f10032005427680650b1e164c0b791270d7223a437285bf28824a94a0688ad11ba124430783472871513618a85f111de506637d9418a88b152430a542791de2452a03cb9b17262e745a08b8e87931e140f388be862b0a4c042808300320c5439887530792159c2d685b720e613ac2a487c7284e11eca259406a84f1c7c4779424a807051c0a4818301b538162fb863e87930c543a98731052602140418019002a381423f942707921f14839806502de500c372901328431f149525403a88a1af21e4c293062a020c0428e0508fe11ec3a987310792508437285bf2582500c2729405289723a46b58902a893) (q (ReplayFast.packedGroup 6 0x38a22f6c317073e33bc1a24293a9021acc83687530e8e036c2f682930f8a1ecc3e5942929961b2ca5e847f010a3a34a2683b7295e4c8c26f807d063a455406192a50dc6519aa4bcc69177e31847eb8b84a85352f423f80851d1a5134a1486b9116e512c8aa94caa81b191c31f868516010a4e149943c9cfb5364634429381b641b435994810bda525ca5e847f010a3a34a26875329520a4c73e85490a8e1394a0693230e0e5004a574e7da89a0b7c17487530fc20ecc73e94af008a4c8c26f807d063a030c8aa540d8ea6152429e84db1ee6190c18e80a122a90a4e3659481297a17b423f80851d1a036ca2682ed0d6641b43a987c70f920a4ca5783b5281a170ca4586e329a231a463b94d9985a318471d8c06a9a3301462f8b83177a30ac6f78b62a95f0d141a688b728961afaa54c7b1282d525ea5e847f010a3a34a2687530e8e50a435c88b728964554a1e45ed8d661174a4094bd20da036ca6787cb29aa17b4a5794208bdb1ecc3e682450f8a21ec1d587cb0e8e1ae42f694211a7a1a5ca4b836f117a22dca1445ed8d7217dca689429295222dc33e91e721da18d403285ed0b81533e3599481299e5364a1e54db910224d2a6cd44326e5535e3719440a99f036ca5f86b3297a41b43a9874701b650a445b94cf2879531ea638c1ca05f40bc5d254d58b1e12e427554a98c8252a470254d3a1da1ae2a68d0d704b6191aa67d449073e163ca55944b0d715206359906d01b6118c3a394bf290145965d7916516e953166238c43188a2ecc63e8b78a93f4c8c1a5548191de52f4a1494258df63de2359d013290252f4a12847b010a036ca2682df05ca0ba4176847720da1d4c3a394c509c2139c274807d299a1854a318323117e1acc05983650c6603d43c28707008a527c13e86890fc1533606580c9086253261658068a98b52f4a12847b05d211dc8368753298a5324a65cc1b11962e8aa64cd11074a52aca4c812b1b11531e604864d185d37366358c0918e230bc6e68c62a98b509494954b19186306aa53c0c70165526618b920f06dd5206a5e942508f6021474680db289a0ba423b86b70d7222dc474944b29621854a4c9292a84b41b43a380db11de509427085f127be4f7445f80af147d509647794bd20da1d4c3a380db29021b2c37d89130dee23f47468091294e1e14a1287c50f9652fc45f86bf015e512c7b28065030241cc9cf8329069a0ef4a3354c3982a302c5d68bf518262d4ca348c16a84b52048368747122652f437d86e729163a3447788fd01b652fc45f86bf015e509419494c188e23de2a12c7471cee11d416f9424a97f17f42ff8a3ea97b020c7469374a96322dca40847720da1d4c3a380db08f602141748e8d0d7252c400b80a906de4a4c839942111ae164c38f54bb88020f7aa58c47b010a3a3403e819309b6137c94987c52842179c392548181b623bca4094b10bfa17fca26807b08e952c635d86b703463a34a51c08508e95206477906d0ea61d1c06d8473285222f42fe85ff007600dc01c938506de1ae4a25816f00ca06040be84eb20e60d2c2a487cf02860f42a14c8bf0d761adc0579384a0db036ca1485f104ee41b447b93df02da0f940b28903270a1adca40845708b652c4a5787071eae16fc2d884dd00d242f49525495a95e5102a40d4290be241b447b80db27be05b49c286b707ca240c1f582772902525423e807d097a528a6f7c2251bdd52ce426890aa94717c445f549591ee11b4a47d4791ef1520647b846708d652bc2f89293117e12f47ab86771ee54e1674684b900fd41b6809942904ee17c406d906d2946523c9c2847f23a202141749495254a1b8ca5394170d121854a2593df11661e1446e83c12802151c3ee538584ee11749c292a5219a1b94a4054ab862e0d229c2c45d04ee17c495290cd295652cc2a4868b0fc6421c35b86b9116e525c9c287d8a96709dca4e94ad9d1a16b438f54ab8ce652aaa4ec5f129661ae2a47d4a320da50a413b843b291e52b423f808505da0ba416f9495293e1b2c371949d29763eac69a94b918ed49a69348b9aa97750a413b906d295a11fc04282ed05d25254a4782df293e1b8ca5188ad0a8e527438d87df297612b4149943ca9770ecca1e54b998d22efc5d18c2d18c22d9442694b79cd6387670e890aa96b2f041be8ba4a93b17c4a4e93df2967512c30a54ada91e528ca14827708ba52b4a57c6e51ef152b6a1494a3291e433422e82770be2470484386b70d7222dca2594ad0fbe0e9ca57872509260d1ca1e54af8b26176c00984eca95b1adca568725032612640078865115952b645988990bb624d2a47d06d285209dca56847f010a0bb416f948ea95b528c836942904ee036c21d8787295a1b2ca578549296651043dc8c6918ee30b46308c07214b213448590a514a952ce22e94b18dea3de2a57cd3d288152b613b85f128821f443e987b9210e223c69e86b70d72183c45b9498a957190472590d72953040c28b803ca94741b4a51946ca94f14f4a4d54a3a85209dc836847b292a0b7c176808508ee523ca4f94a3294b3624a1c54a3a0da4a4aa50d44b20f1527e38b88aca93b22cc3dd949c84ef020c13b5495a0da50a42f8808501020bb41748e8d0d6e1ae4459944b0c2a1524a4a92a50d1219cc3ec949d8f0a526e25b851ea9333a7c34888d706de525e0548108a92b) (ReplayFast.packedGroup 6 0x1bf447780db12310a6647795170e8e036cab085f109d255bc373822b2aea3284aa5800f02c60a64034557591de1b9caaf86b6aae71b9caaf957190ba246aaa5d54b1ef155bea0295610be255bc650948b2a2e1d1c42e95311d9622b49ec830b060a0aa2ab7d56f28093c460c08f10aadf558447793df0be2545c3a380db29d255b645f89171cf6226c0c0817d095155ae5e48baf17c210f48b25569975636ec5db5567917a08ec1b95565917a3dfca26515d830e4572ab1cc13175a38dc5b95561a96231caaafce8d2a7e1bec48d555d93822732aadcbed087a2eeaaaad5551759556649a8b3915d1555e0508038aaab10f45ef5553879e2b42aa8c3b30691553e479816f054616fc35e554d8ff60b9c401439586fa0e545a5554b90ea54c403e55498102220c80255478102220a14cc87505323b2a9d5c3232755551643c82370f09550e1048344aa830c0425254fba9f64f7ca8d8614aa7f16e4746553d916e22cc10181ed05760d2aa9dc8ef29f64f7c30a86fd289554e662a953791922e82a9acbc3088e2e9aa99c1c5133554c639d82a31d9554be39d829d100540160af8169200a01a2a96c6b72a361afa802d00500f554aea25834aaa5330b46308dbb180d549e21e8bbeaa4b23f41495523917a0dcc1b583a3234154861b6836b007208ec86b551f889a2eb2a8ec8e927be41e4a8dc1a52895546662c88c118e9545e8098292aa2b2d5432c8b50aa03219ca8050eda1da1afaa89cbd9089a2efa8bcc14b15aa45e40a3551197b2301c6308c73177e30b45b2844d128e0e246628cbaaa1f15242a3871eaa1b1ae4390819929390cbe339832eaa17421c35b550997b2110c5f8550797a6110c5f5550583f62e8aa81c86b2a030c1445654ff801e05baa7ec6e70e3d53ee35b929901063a32a7cc73d27460042a7bd4f71092210c62d54f798ba213463254f5876e0d1aa79c6e50b8153b62f8930f29da190aa78c7c50fa213b2a77cc6f125a2fc2a76c6f521ad09de0d58276a9d722fc19383251ee553a66258c73125e2fc2a73cc2d17462efc7358b649c0b1bdc7024dd186323742a72cecb100615d444154e3834e435aa70cd6929b1537e45f8f5b063a01eaa6cd4d929ba311c4938be4a9bb24944948beca9b33134638893117e5534663694cd924a3122a64c923123e2fb2a5ec31b063a3dca1f6c08307d9523e1d094aaa8e72f240758b4ca893501c5cf544598d2301c6168c61168231baa08d32327dd4ad607592b4a2ef0bb448a5127918a230c5c85085892e1c9a83ac317289119a6334864f16a941b64778d689f27305c607893117bd2bc61d194aa8a0b069c0d1807b064602ca219d323068d1076625892917e10fb6042847e852750fc63942778106068c74686c081b7036c14988f315e210cc3a39459083a0fb427082770a0a50a451f45058be223cc11583eb1cb91076282841d083e0f8c034858f10050fb614988f308661d1ca2c8af101b63e4c0d5942907da136c51f43ed9f2606ac578829311e610cc3a3945929aa0fb27c9caf1052623cc06d8f239bc632f451f4dd1882e0d2a219caf1052623cc21985f11ba2240c20e841f07ca41d40344dd1886609dc5788f231ba250a414980db28e609dc84383ed87da16fc7bc4dd19e4610cc13b85f115e20a4c47980db010a0bb422b846d08ce3e4c1f690870a9214f42a38dd10c2a4ab40648d1321de1c1a791c43304ee2bc414988f301b6378c65e822b00fa01fc1f289031ef110ce578829311e6036c21993751ca63c8c7c983ed0b7e004c51f941110060f8c48143ed91e64b043ff88b907da1afa7c9c2ed192601f2791c8f30d6e1ae445c83ed10052bc614988f315e21d1ca2c80db1e4606ac67e88fd1ef13c8e14988f315e21d1ca2c80db1bc63e4c8bb88f30bfe3c8c0074f93834601ec2ff86ba9cc753547c984ea95e30a4c47988fd1cc6036c1498af104ee17c44799299210a005c00791270b7e512ca22906ca10b036c1498af104ee17c4842947389b228fa842c8f3210e1afc0b7806500c6289c950506da10a41b427652998be21adc35d908728965112731c0db05262bc413b85f111e6021417682e505be1acc64990850ade01f42a4853d0a8e374430a944b01960284064822b1a2601a4731870725321f5c10a82cb28e643ba94cc8fd2531520646288c117314a6616f82ed115a505a731c0cb05be0b9423188fd299a08543eb943c95e323cc21993750d662bc4a3a86b719fa16fc731906d80ce4a62578c43311e62bc400986bf09e222e47c9c06725411ace1768f9325310a4e14988f711fa036c836829311ee1acc27093df02da28fa359c0db20da1d4c1499481297a1d1c35987cb29aa394ca4794c908fa3cb4a6554c991ee0c7ca6488bea91f23dca4746b381b641b43a98293290252f4359949511ee32f49c294c98bfa28fa9c2c8f7197a4e1435b548191ee021417282df289a3a3472986bf00fa0f940b284df299150a600785b71ca723dc2ff8e528d6752f4236942508da23dca5e8cbd270a523a149d0130d6652f483680db29020a4c27085f109ce13a4a1487c50f6652a423f808500fa3a342f3852129a25364383868928022372a6cce9f0cee028432154d1a93a533e3449420a9534334a105429a0da0a4c27484e129021acca5e875301b6533c23f807d287a38a69918cef863a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x381437d88bf200a28fc6f58b2929f2519aa48d49118a556f606580d32b79572ea118a3eab9352a4adf868920f2032c06980db0be256840b488f72b8e37acade908709da542c82c85930dca28fc18c801105420fd420790eeab7b0c6427195bcab8f0c64ae2c747117d570e18c840f281156fea54816911ee56fc30795c31bd60a4aae1c7532b8313a46e855bf81b605a4a5488f71bd617c430a82930196034c18c88f709d256f620b806907ea0a6c51f55bb91ae1a5c70455b5869604fc1a254a982d223dc6f594a9282956ae35683fcaa9305ac37486b8a95305a406d875329521f14aa48f2d11ee37aca3755838a0241c2aa4cf2d11ee37ac72a946ca00b34dc1d290052a415436a2682aaa95305a447b8deb2ac14dde9bb80109dc323dc594807f0d5f4b04aa6888282d3404c770816929521abc3dc92a4a8af00fc2984e63a00a0422357d4a902d2515c3578ee101b6543473194389ebf02147af4e638fa2421ca7880651cc6019c3e99517076e237430786910cee0d2491690e518ee31846038b85177e544c6168b65189614047c55517883a31da731c8b71cc5543677094a9254952e6a5c9438a99f09041b554b98d1234d4a3654a982d2515c34490790d5e52a4a7880650b261ca446e81372b5643baa54c6af295250e2a56d55723cd52a6a2b81690d1234d4ac154578d5e50529d9d513297141ce0fe83448d5f404c83984e90be205a43e587cd0f661f143a38ee12a2e4ecca2b94cf0c2a553ca5494ad0d5e527495286e32a1952b62f894cf0c2a1f2c3d987c528423eac82995b1295a1ae2a2bd4570d124a92a2bc5f111e6515c2ce85e70c2a02d4aa4822b254a1ca437181cd18c2301c5c28c2d17462efcada8b64a8bf300c6148b9f16c2196ca2f55b7ab6e30baadccb691c3e2e22adbcc63170e30245d28bc116ce56d6112803f06f203ac32d8dd6ab073b84a36554f8be254b49ef8e8d0106512a357cb090d5e4c3aa8bd07309d205a43a9951727653e2e1c28f8aa93b179c04185b1293938d6479954d0b3a38d29d9c1691dc24eca839c1690f961ecc3e287530e8e3b8406d90732a9e560ca6555b391ba1c7c1e195b0ab5f0ec48775583ab5e22dc2c980670f9653543e687b30f8a1d4ca3683b70692560c69a95b52b66453495255b3ab661a6aadac0c3027212ac18882db05ba380c03e55b3ab52362ca2586b92b631b2ca335583876e560c92955af80ce01949d994cb0f96535473187cd0f8a1d4c3a383b7069254b42ff80d7137604e4255831105b60b740f6944cab531a5c69a5583876e0d2469b812b1a694ece3e2946c9dc305a406d88ef27663b843d987bf210e13b427780650be2398c45f876f122d4ece47788fc9dc3036c0b48ee1276656a42a495832b5b2374ad5c3b7287156a62f888ef210e13b4a8580650d7e1bf437d8f6529fe3e1c7135583a766036c0b48ee12b065212ad3cc4f2b3723245cd55838be223bc3e894f11232421c03286bf122e1bf437d886b29fd544618b83a5295622fc0f18ad0a76705a477085f101b623bc3a3875309d222fca888919122e1bf437d9517276634f4ac153b391de235c9d98e631e221afaac1c5f111de1854a9680a52abe0ca443a8010aa2f34d41db93230c1e0d32a88c1690f8a036ca42ce5528dd4ece47788d71232245caaf86fd0df621d4acf800f00220ca2770d41501b605a43e287cb11de1d1ca6a875320e6019473188bf0f9a17fc77094ca9f933f245fb948518153b8603380651cf607f41db8d35122e0d24704813922be12aa73dc34b068a0ef406b4e63917a1afc82c8e7a9cab23bc8ac4ccf844a333a702ce051dc216f429045ed98c230b46378c4b1caa301a0b4d01302d10a669d988be82d30a64a8b87871cc605a4ac187c70f6217b4ab085f12b3631dca1d8c77287a56846308c69109a5442acdd59b288117b614c95170bda5582ad2c36b02520dcaa8ad515219e19745fb55a3978a110c5ee55a18d1647daacfc07921ae0dc2acec5bb0a41566e3718673293a3a342da8e4aab3349cc39155978bfe55baac9c0a9007129064c38a4082d3398c14c95170ea61d1c06d808301023a34ac187b10f92558427485ed0492564ca2085f10dd207146c581690e462294991868b079a12aa80fd01f17b517b62748753252617b4a1e559597a2110c5f4500583524012ac7ca091ff5507ea0f8c74ab170684323500583421ae26c5c6e92b161ae20b4d059116e1ae46c58169033201a403d84a9056e07b2731d5170ea61d1cac18e630be213a42ce90052b265654a98958f287956564308f78ab270a6494955918e3612a2802d5171cc613a414c9583200a5102ac6d3d91d95401647986e9045640140cc88990e49398ea8b95830f8e23cc14c874729aa13ac73187fb1006164c42f82a32b1a5102ac7ce29147d563637486bd2b170664392459d91e61672ac4c0cf0c2916762ba859cab0f0bfc1655549aa92512aac2c31707420d12ac1c299282d56061608436aa9f23cca6a84eb1cc61fec401954d00ca0054aa78083110555fe0c08e7aaafb23cc2ba86e50d6d55ee7428370853323bc47e8298aaf323bc35d86bf0df63a32abbcc43128e2fea1e5c045079609f2abacc251c162d72ab7c8bd06e601e4ab3803aaa97311c4968be48cd319a46158c190ca22d8a334c669181619745a942998532) (ReplayFast.packedGroup 6 0x2eb2702cdd106320ae47025527aa4e2f62a9dc03d00721912a95cc4512622faaa4ec2bb100551fe6318b8718d62fcc5e08bdb18fa33146675471a32a2e6a944c9470a024a228ddcea31722231c5cc4ff5978a2dc45ff8bab199e2f72790c6fb0dfa4bb40094c85923e51fa590d3092a9624bc2f6c92b17d905a6a388f2081b7036c0b48017003217f425c84bd1fea579c80985ed0d6e23bc64291bb254a1adc45b93850d72064c39285470b26179c59080830ea654aca6551bb990a12e42fe86b711de00649c280170326136426e92a50d1252743904c858f8a505425c85fd0d6e23bc00c93850d72005c0c984dd0df2545c3e987c51f5646ec829861511ae3c4425384ab058201a237cc6890e4517b637c8169097212f4af38ff50bfa005c06d8c852ada1bec37e80132b6617b426c94149ecb12a48af89168bdb55e47b280650dee395447784cb0f0e13cca9d864925da17b2ad9ce550dee132c3c384db09c21ecc7e485ecaadb321437c8169097212f4af38ff501b64a94af294150dc65794ab68085097217f400c80170ea6136c3d987cd09be179ca3695e90d7e22dcaf694cb2b7656caaf6c3ab1a7a479c34b8e62abd70edc1a255e99eca57a40be88d70e515796952956d010a136426e85e701021a24af28728aadb3c3c95254ed8cee53b2a57c5bf11013c3e37286e90025321637c816909723fd42fe80db11ee1afc82c81651e1e4a94a3786fb0026321491c9438a767232c60d4f0f82d212e42fe88f70d7e059482c86f91fea036c72a86e5002651b47878c85282948e618c840f076e42961fa82db094932163a984df25c632140344f0f802e1a2491c86148df3404c8528f0f1fea1f140b484b9097a579c06d86f9282946f618284a88df346f4a8b84bd096e12e42fe8019002e137437c51bd91de57aa37cc7d30f8a46ec37c88ef2af21bf4ab646f9a37a1be463b51bd9a7a0eac7d886772bd23d4c35f88b706d946ee99183b7237646f410994ae8df31ee436586f90d2219dc9d946f98f721b2c30a88dd0786578418293b30df253b2af5c6fb0dfa245c4358012abd33c447b250a591ee23f485255e791e60f9a852cff50f8a50540b48ff50bfa12e447b9059214a1afc0b28f0f09ba01a4af3867718ee1c1caea830b0839579e0b484b90bfa23dc35f81651fea41648528f0f002e185491c9516a14b1bec59880129e1f404c0b484b9097a1ba437280132bba036c7fa86e30f8a1b2c78794151caa1ee43e885fd002e1e1c34486152bca1ca445295e118ee31a46038c61185a542485255e58bfa005c30a88dd030648e409b81ceabc3457491c4f0f82d212e437480db1fea1f142fe88f70d7e059478787192bc25052af1c64d0ca22d42af0c0170c2a48e40e795a128713c3e25c85fd11ee1afc0b286e90dca004c3e294150f721f4c25e80190d121374709872900d2091c45288991e1d5776479954c9feb05a47fa95dd097217f435b88e911de505aaeec169097217f47fa86b711d223bc00b819301b6510494987252bba164c991943cabbf22dc1d08346aa57443ca9555dd895222943924ff582d212e42fe80171fea577447486bf20b2443c48255dd82d20a4c27095609cfb39f46338c5f180a3064615884d2449576645b8da6abaf2eb46e78b529feb23dc47e8ff4aba74dacae3cc752b0f31b4a64c92717dd4daea64936aa953522c63a8bef292b24a4624548ba916248c4908be4a91731344978bf2a44b14043268e6e9feb05a425c88f70bfa1afc0b29059052648943a984df1fea01a2912d4550df61b9c00994e92916540a7fad293292a4b8c6424e05882e0fd2208c411190b0a5cac347f9990a0e0c1c38b6e87cf17f482c859d2a9a004a0b4c0db02d223dcae394a911fa0f9c65e86b72ba6163ca788919254a3814a8793851d1a421c1929423053602143a987f89c0b05a42c794f111ee036ca368a3f08223b921f3c16911ee571c47e83e71fea394c7028a3f064a5714a1c4dcda98e37321f3c0db02d248941f395d7147d0f9e06d8169244a52a4aef83e72bba5762aefc7c50fa2421caec47f98e8e1f343fc542d924a31023fcce1328590f9e06d8169244a5764aef80db02d24894a5495c711ee16dc3fc90870f7e0f9c45f55df81b605a491294a92b8e1d1c3d9859d07ce3972aeec8f70d620fdc1938a3eabb721746fb5455a8aa505aaecce53147d489647b8b290d6240123fcc8bb11ee1ac43fc4ee5864a3b921f3c32707ce01f49125005864a4012aebc6fd064e05b459e9428abab16c42df88acaba723dc35b86bb0b1e059403455d182d60ff2ae7c5bb0b7e1e129bbc3250e6e4ddcae6c23d0021572e46489deab8f05a447b88fd1c0a571a2f6c5ed2b93007ca2255c78be2532aa82d505170945668ac9404ab7f01f403f807b29b556f6637884318ed4ade95b8bbaa9533814a1e948902d1401615383fc9c0b52a42f88169063223dc6f595bf2b8e38142a4860f11ae421c1a488bf1ca6078c51f4e0582d223dca5485f11bd60c6430a80cb2b9652a42f88615019647dcae4816911ee56fcae38deb0632036cade90872a161afc70290052b9a3d5a802c6f50a4240145808642ab9b56fc0b494a911ee37ac2f895c72b92036c30a95bd2a16421c7028c7729f2078c796841ca9f30c6445f4e058d9617c447b90590c2a032c8fb8deb0632)) (q (ReplayFast.packedGroup 6 0x2eb2b48cc132a96575ab45c85d10265a2ab47c22b00c2068ca25568d8456512c030568b8e5a51643fe9689960a1d7298dc57526355a1e6678bbcac6f58fcb364b2f965e58dc58b567d8022004c4ef45438dee150cb3e5685ad0a2ff2014cbf118962efc616802916c9150e47785f72c82150c665891910d6538ab42cc4f1b76308ab41cc131816251c5fa5681810602144348475123559fe72c889313b959f647785f70dee5904665891910d659dc84e567b88e2245ab3cc4731ef159de37b88ef034e068cb3b86c0805306e401456778a864b12b3ac1cb0e4959ce2f8802d2c82457403086150a921a843ef81c72ce30efc255566f88da173403e566d8be223bc35d944b0c3159aeb3486fb0bc94a6e0328067253559a642e942687cf1ce42bb83e6ac8323bc37b8914a53723bc94d8068ac7f119437e891a957f17f455f553781ee00e294dc56f253500b601695192c7e00b4a9b8c53123e3152a9bd64111d258fc4608c6d124e2fbc0279536accf360c7f956658be223a448088fd083643f42cb85912cc754b4030566191d232ce6598900acbf0b8c0f2824aacbb05b403f565b8aee01f2b2cc0cf20f1595e51791e8acab159c2b58526aca723a494a531b955e4c6ab28c5f12c95593e15381eca97b060c0c283469dc73b8ca5e4dd59baa23f2826c8ad209a1ffab26c905095a071c4c1564b8d1e47dab15c89f2c56260a801c1ab2005592617283f69b8f1adc6e386bcac8f271c1ae563fac7e5904b22c8e9120248a447e89831baa0604b21d3df00c159060168292ac7f00b40b4563d905a109c482563b802643a2b1cc3b3041209f250fc321143d58de0478089163e140429a561ba5c6586ab1ac5f10c2158ce03f857aac630efcb17c1cd095958b60e2870cac57061439256298ade2ca298dc8f32635580647987390aee217cb0095eea4db0c649368068ac4f43f4480562582d608aab11c8f32c45173639d83250b99588e5948ee50ade4b8aa30c29d28c158862ef84e30b3140f6007903cac3f43f4481561b91e60fdc1fa81652c35047606f811cac3b0e7c18b85110a1a4dcc7279520957f1ce455f4859844621643b3561b853e01a2affc03500661da273ec5f10d0e18426f6c2b91bd929c647492fa914b06642e8c17d039d0d7e030868f20a5064e5bd8e1f176900b62e888e918ee174447488f711e622dc45a88b32c221e1ca20941725261f243e3943d03260d7c452839f266600b47c69619022a01a47c18599040e57fa016c02d1cfa1b2c78f41938f9258443c38a71073e229499995611f1a586408a80691f061664103856b147d00b61cf802d0dc6016439291e70396040c0348a170ad6064a9c8d39116a619c45fa48a5873e178445285db26464dcc2525587a6e60db2999c06726654f6e5e8884d17a517462e8958718ea4f6c2d48c70ac33032c03055878ba242542d4936b2b0d585e04186e91d2917462e89416a9cb1a3c64350eb841a1cb4875875ca95b03d401c5083862e1d741a4872f0e6252b283dc751103a4772664c0cd0699321e2f88c868477332483d823b29c9150e32385430c812516841822a8ba35844a1e85d110261cb43ae820f128a081c950856f00d25584b09c5f11407034c30c45898006280c2c450938172393283dc1e519912426111907a8ba32514a1e9293121231da2c4c5330a6a16242e849098f8e1f24b08878718c231cc5ec8c69180e2134538839f2c2630b432c8947144628a44c9898b296254a42f886cb12121aec30c814d28960f7c0d18199212529c65c28c61292e2efca898a2b070e08946b0435f97ae2e0c6338c5f177a3f5c112844d1456271c1ab835f06ea0e1406f8b63039a29c4ab056158be25682b09c3170bee39dc39787310e9252b49e956118e9e036a4a2c945282d510e51787e89e17330c6554945928a204c4148827022a059494992e32c2250f418c8c9f2bee3c2c22b944300214e0e18f9382ac2305941159560abfb57f4a3c4ccb8df6332ab07cc070a0230b2b06c8691159582e434891a928b23f44a25609844a3f5c6628da0a4070c9c90152c18bfa15dc26492c10b7a1aba4a2c945282d581e2fe86bb0d6e05942b58068abe731a47168c6e9ef71c942a787229e472a4caf98210928b3c8c4a2872d01b650f418c875d041e581c7858419082e3dec2b788990b31581e396960110be3de2b02c3b5264d40ee007903a9e47251439680db287a1d741038f22ac070044009800f26b219644ff51db863e476ab00c861054a3b2a962cb090c8d427600990d72139217e2ba885f2581251663b89450f8e036c3c392c5287a1b2ca2092931cfa1b94374840f0be218447bc8719237b115c8de54d78be2192430852c5a9ae25164a294409367184430c80d10d4106ee4ae89b303752516ab085f101b608ac65e86b70c221864324868b0ce6414c9628c77016a1f1c3e4878718c231a45c28c07185a2d944268501073a00fc4a38a2912fe261c4a252c5a58a1d74107820710fa57fe2b58a16992f087464b55fd8ae201faafdc571002557e65bc8c451fae2ecaafbce3307f60b9415555f5858a10e2af9c2c507f157c63978731007157be2fe801302d61b02af6c86b123557a60cd8722abcf3da480f55e59b5e567a860d0c100d156ee5ba8c251c3e2ebaad9cc0f0b9e2fd2ab6c417063239eaaa5cb73044a) (ReplayFast.packedGroup 6 0x1f3483988ef2c3201641298c07170a30b462585010ca651bc7d5889f2b924eba8b2d5bb198a459295ac50125695bf61bc839116955b6e86b800f280541ce30995472c221be4839805980b2532ab62c697216159de22e8310ac3317dc4779676aa8f0164a1c4f5985d2092a55fcc6f109231da17fc0832a8d0bbe17f82ee80b3016455f96111eb223bc880548791ae18427acc6f9157e0164b0890730c2533be3988f58957f01643098cef0fae2afc7adc8ef1eb64406b4789189eb717c4a854abf8c2633bc02c86f92202184c3eb85f111e6542c30987d711e65bf42f89613157e58647ad4abf91e62afcb628524a897246448a94a31ef933be02c86130df21f7434685f119de20cc06d8610a10753dc4208c6a99df1be43ee85f111e6420c06d84e309b220f416482c719de3d6e7ad8a3ea1071be430987dd0d1a58d23a4c7490e8a420a960c68d0c21439618b808108be091487251019066036c839d2a504a717c4344861080b3184c37c8787282a58443e587cd00b223bc5ec8c6f1836301c5c291012db631a46169445108219342808a29145628944c589c71476189406f9073177e59a41128e8f076e58fc69a8b651232245434b843b2d4a16e462583570b9e08ec1298891100e4b0445c87490d82512c9e952c18b7223bc3ae820728f141ce1d283172446479c10391cd20e64772880c7cd170a1f2c60388ef2c221e1c44f872d17e20bec8808bbf044a333c1bf89c31a86096412f81ef007e1d745b2910d12624b02880c7cd074a4402a41c011290d440618b88ef2c221cb483d8e77210617fc2fe82072905016630986f900b24a94728d14d28d908ee880876480b308ec30994150f9a1f2c37c8c1b185a301ca2292a50c9a1404514898b0c4a037c02c8bbf2cd23a3cad48b6480b30e9418b91e72df2016211dc613282a1f343e596110df208ecb818e5118de30b46038b8518ee2efc8868501044a544cb23892516ca4b069608c4aae071cb447985f71612378ca6f88bf0d0a4f546db8646ad5b0edc9fac31b00b14b061de8697019a07249fa4e518e5a23cc3ae92c1041e081c95085752d5a5134728807cad5b220cb56423b8e5a23cc3e69611074a0c5c73b907b0bfe17f43ae823b040e00e4688567792325b6c48a96771fba0bb484e5701a1c218fab7fd55715a15bee2698c08ad630afc160834aacfb1a4c6c4508d88e63a1486b8d109f1723cc03280670ade5ac46e3489f9232245443996a49127003cb3e46f998c2224c7958c77112623cc30987d30f8a1f44603908d0df25bf46258c2d0a0250e42f88b8511e6227cb7d8bbf2a263e2c5b2517981a20ef43489178adfb19dc58456fb8be21a448fb56479d1e03ac1c29647141d5be634b8faeadef193432d8b528293073434b814923f2069c25356f383ba00ea44fc3a51eb60c5ca8888bf23ce1ce4aab489398c2423444f88930c261f443c38bd918ee31a46038c4b29265bcca188c2d2deb14043298e6eade731dc33b8ced261e237406f84f506ea37e451589c71f7e2efc1d59516913f184c84685f10d121c7c308889f01b55bc629081a72d2f005c08346f98be208ac34486f92d2e1852a8fd51f178d2c262fb863f16121adab73cc2f109a309ab60d26917493b7e76f8c58ad3330544268c1c912723bc48c89151126036cb47908cacd32f646038b8517e254c45df508d8c261f14a0a4613805a23bcb4c861325ea17b4b608fcf0fb117b697a85ed18da3124498902317dd17b697a96e7204617b2309d699005a23bcb3494052ac2423430987d8addf0afc16284a8addb21cc2ba8a9f0d6d59a6b4c966900595b8648d96a529d15a6601696992d925a64b7596e10f8e05a2b70c02d2d325bacb708a130fbd5bae2f88eb4add31f3c0b456e7925a24bc62345ed8bda2f92b70d699005a5b84b6456db91de2454b6d8918adc31f240b456dd925e2fa2b4ccc732dba5a643e3943ead33558401696dd2dc2150c3ef96112d3250f4b72c5f113655a6647796e311325a62b71c8ef2d1e246ab70cc732dba1f24a1f56dda80a5b74ab0563fad6a58fab6fc37917415b7601688ef0c261f64b08968f2d1a5ad448d56dba55e3df2b6cc0eb070a0d6ab6bc20f0eb95b564658b8cada716e42bd56d198ba5b3e5f68bbb199e2e0262dcc5b17d62ee46678b7ead9b309c65d8b5ead970834a4756c991de5af4b5a8eb50bfe377c48c910f1efa16e435c56c79d7e240aa51c08329455b1604180170ae205bc36056c3908247a2b60cf7b2d7a21cc43a969b0d725afe3fa89dcad7b2a7c75a435f86be58d2b5dc9ab087a46bab5cc2092b095ade2de85b9099201fab5ac083010221fab59c2bd05595abe88687f52d5d5ac694186b6ad5f057c35c508dac2200b4477908d2d5e1f82957c8ef255d5abe2f896af0456018435b856f10f95abe1058ffcad5b1cb4b448ecaad570ecc87546138456543c7bd81990c255aa648c82ed2cf15a9e1d981ff069910ce1d98432ad4b118c2328f78ad470c1c2515299a5325a32309c5f104561a1ca258612ad4301946e35687ad0e317ab4fc86b2cd7118c48d55318a024a6e6678cc5251942f64778cbd00f5217e396885e855323bc396885d10264a6cb3587fd2a62563485e950305515a7635d87252d3706640be94fead3308ac03087252d2f0664a255695833a11d2b49d54b06ae))) (q (q (ReplayFast.packedGroup 6 0x5c7ab04c0152c111d263a38748a72711c49c953b183564ec2bb1c78d128d581e47b960698fb1e5463e5083910e420a7f3c8ed1fcd4a564739294a4ff0c8c93f4cff883233faa7dc86d2c821ccc476911907aa245438094fa9b47368c6b557618fae1a64ae4575590da23b448a86e70e661bc448b81ab29f702443c2893505ca2014a2c8591250d4fe61ac80ef01da4fe28c8d4fb0c21440e33d910290bf0edc8c842a990be0aa244fce79113d56be1d595ae8d5f23cc357558d8e5a5632b8cc8f1122942be34490aeac130c8cb8c47498e561d220ddc08d03750e2e1c59608a14b115c85255f7863257da8acd159282d5476a8e9634a72721e49c943c98e6e0f229aad0d726a94b5e15392d6a76302049d852c380ce4b0ab57c6e92d5d4236176908cae835a94a77523988ae48e242cc78f10b157be47b95ee9c0b019c7024f2191de3c82acbc5fd2b2d4c6647a9318a79317bc9e4528391e64a0a545c66315154aae00c92aa9537004454d52cf8f764b3a004c8e900113b8e45e8ee2acb31a2cb2c56bd8bde592ab37c64d1b7558e643a966eabfb0c1cb1c50838ec2420a936c8f724d9332e4778ccaabcf23bcafe547991de51e2a14d42923f94c861649320a453239c9144e018e6e3802937c72b24dd4f961d393e4a79718749e5527d8e6249f2966c65325993f764768fdcabb317c435f4cff862e33faabfc8e51b1d43e647590f8aacb0f4caf3554789025d02a8ac6e72d7951f64748da2a8c71174aec520391ee480a772c8f51dc9401647a9004871f0cac1c75451917255929f4c39f28f94f764679514a6f716eca31533b91d24f72942c6ed27d1468618d933aa30f02149424deb91d637aa697c72b1a5d0fa61f4957ea053244c9bd46398c72468225cc4b9230d3c661df8f189b8f206c814485f9026217a59ac05928a22cd4baa8dc72046536481188e92a8e377c47e8e65194606040c288d90d721c9434985750bcd5d7e45c85fd19d15d76631947f0f2a2e1aabad575176d5d6e6058bdf16a6379c5d6575998b25cae4638c1ca9c3164441b51d38256479a75ac68511bd371ea288dc70d7b23a4aa38ddf11fa0b24b888e650d7a10ba6e3cb352eaa514447494e128a2016475a88d911b623a447e8901059217f42fb97551d7e20dc66885970b2a371c04185272e5639941de83bb23a55cae1e183c123a55ca64588f1b0bc9594e5f0892918414ebe5cb8b8d12522e9259ad4511cb223a448c82ed166a11cc9d788731bbe003c8879728a75f514447489191cb25d547be9653275e396259ad4511cb223a448c82ed166a408cb95544bae4a2e7a59ad45100b25d5446d88e912322cd4a25575791962922baad4512ea329c48dd973f91d216a2774cee91815514602c94511a965d44b9f83b729955d4e6628fd6a58b23bc48a8919199621ac962575180b2236aba7d74f0f361e4c5c0574f98061e545b8574da3be083414382830602092aba5cc612e865d265df8ccf17095d1e2c88756ae370834ac251df840e477aa28d4512e36532a8b2cc2518522dd43ca9164a8a3505402c973f29965144a368bf1185a318488892072e72301c0228bbf16ca5d0c2418b84ae8b1a5cae45743841a0eec8ef828705060c0c12557398d2e0ef4471545180b223bc72a8915240e0bb4b9c945108e9174639285d10d715ce602c88d90d263954477891505da512c23a872d2d5e1d5c3ac94d52e71419e479872d10261d5c3ac94d520cd5d06b97838116915cfea8b94cb282a51bc477891510d621a4b5494511ef15cf61038ce8ae775534b9ccb0510055cde1e288daae6b528c48e545191de246402c891510d63cac1b482491d7a22e445e85ff0bfa01ec1038ceb28a207b2b99c6971f81379e1c08de6ae6303ac11291068e3b0c34142828703ba092c17582e9115e1c74255572f86ee0dec5a752c591de17dc340909d0346069c96286c0ae5b0b14034571f862e17fc2fe919b2de63822b8dc0591a5158ae051817f01ad57261e288de9de33bc40a046138f362dea02cc61300b23a4402c86132b9258ac3e2965391d2368c6ef89191cb23ad447e85fd1036357cb698f7d03023d32b15c0592b92594cb8d8ddf13ba0b24b159711085e5b240c09728ae3b2f9c4988c40ae370164ae48e5911d22464176971d2e3e5c6ca25972b88ea068cb94ce5911d223f43fa86b8ae4723245cf571bae3e572402c8e592e3a23a448c97232e355c9e621893117d15c965c68931172d5c8e48c847305da21cc9cf831521d343a400797219ed626aab8fd71d2b92016447489191cb2408cb8d571d80b259fcae45653ab92016447489191cb229c4b29971b9efa4ebe2dc88e9123223f475f93aeab93016447495c92e36377c6d188fd1036357c35ec181030a3a5435e85ad0e495c6e02c88e90c2657246b487c529b15c6608191e6ae2f2fd44658b8eae2b23a46ef97139b4643f2b88cddf11d240246b58cd10b2a362c6e3570f91962e92b86cc63188624a45f4570b8d323ebab84cd3d29b15726ae491baae0f24a45e15705983a5c0e607892917bd5a8646488c71721586660988c7189d572602c954714e20d54a6c554791d2377c47e90fd0b2216546c596a0a75f4dd46e346f9858e4ac437c8344a0e7231c629405980b2318244fc7cd074a1d2473b46f9814a035a02cc6f90c261e1caa396110f96) (ReplayFast.packedGroup 6 0x19b45a94eb5878a3ad2bfec5570aaa164c2f456d1ada22f52bfdcbe7176a333c5bd57f9877a3ad2bfbcbdf16a60e045d657f58f9a0eec97c57f39a22024469b574fae9e31745be87ad17fd5fc61d78ed696032c0435d44bd8aaa12f479d57ef86ee0dfc5b457ed86ee0d62bf5c03f2fd302fc6eb40dd830e037210cc2c504315f8e164843899af0b2466b44f38b2e13cab30d66129115f2e048836eaf9300e401d836ea17b12ac2529033830a07427b2d7cb217a5ed485e97c921f642f4be483b7119e109c18c840f068e3cb41078ecf11ee5f8c69a845b1eca04e481957e787861a6abf1d0bd2c47425495246afac461aba71ac16522191abe396881d0ade38d4a3a86aeac530f0c83b5623903a58a290dc72d11ee115418f83ab243641944b8836b00723bb4b11841322195f4e7bc97c791ee5f1a85ed0bd2fa65f8c5389414afc7233c21397d328de5f4647b95f788362402ac6ca712a2d49866f68213058a480a66bccd7107942f646784272fa60c6447b97152fa25f8c3e28b3124c2332cac695f70e5e1cc47bc86fd217957de18c88f7117e5f7c2fe97e52bee01a42bd801102ca1bf435c57e5904e3b32ac6c7c511b2486cbe6885d27fa5632bf1d7d32e2a51babf0c0652fc155b63ac875b0b2e55b4bf0c06310715f7e031820f19d557de20b88f700d20594afb57dd8bbe154a819d03311b55f661de97d89c6b1cb440e856f1c695f6e3e683bb25715f6618c841723c20d1c10780cd00d15f5e3ae80db0eb1476e37d8fb89d1301e400990d7235e476c74457d5a1e60aaabe9d1bb119e109c47b97c328fa51bc6658b312f8e3de2be8d5172e7e5362be7c31f06d53d862808f60af9b1f1483457c3a75e232cbe157cba3765f26467842728fa532abe3c6fd2f8b11bc48c57c3a376303c5ef89312f8551f66ef947d25bd5f0e60b973f29955f0618f8a04af7f24c462957bd806a00c40199106ac7311bcbde4b3dac720c9c0b68b3caf7b05ac80280810dfa42f4af7c5772bdd58e647b8875054a58e439c85771009400618f836d20020dca90dc73924355eee37e8f78af7323dc0b586baaf6f15dc153807a956f1a4c55b57b586aa5052bd9c64d180535de1db8d3d062e4dcc1b587191aee567abd7c69723f13f3e71391bb212a2e8a713ce2717163f3c5e1561986fe36827e7cb350dce2f6c5ec8a71124e2f52713cfcf1c4e5c546308b350dce5864a36578b8f9a43c2b0ccb350dca1f14b9c92072c320114ba19770ac331a4c2f188e323aa43d2713d6191f9e2cd437386cb2f1650544748a7111fa240494a8ebf21fa1654bac94f71c4e5ebcbd8cbe12e3f249c6144e2791d2240487e8cd1252a2cd437483a52df25c7c71357afaaca242c52a89852cde231c5fe8693137643babc5cb350dce2f7c60e941514e25e5a7e7cb8d166a1b9c5d284430d9646eca65973f1f9e5e2c4858a55144a3484a24578b974a5b049149030a5f308348ef939c884f109c7508ba118e65c5497c539d850e0a0c16e824aa5f3109c0b4511d91de4be44ee50698e5a41a2213cea1084e4472228c0eb1ea1109e2138b9b06aa3182213c42706aa1144952900986aa43eca0a445186aa2cd436588ef0df61bf480483b711b634d461687870c92505476b87cb2d4a2efc5c29529180e245c1128a0b0a0220fc2285009876e1184917939d2b3d109e5cb978b173e109c42fc9251749109e59a8b932f162e7c5c88b970c961b2c47786fb0dfa495c8258917107e21d48ca94cb212a40242138b9903a2217cbb2c69911b94476750911d2eca5e96b938c5caecb2e6c5388c60a23b3a8488e8b8b179a2f0cbb2893117a95d965388bd8a23b3a8488e9764aea32dbc63e8ba8a23b4474bd29750af5b11c481357ab81ca3932bd2d44b2e2a5e92bd4cc2117c25e9e4988c28af4b5e8483989312f47231c5f357a1918e3102779c3bb1de55e7e5ad8bb52f3b382c70a8de6aea34474a37574b8646042288ed11d2a2e29c49d7511daea22cd437e86fb11de1b2c5d183692f3a231cbcf976f0fa2504c0219415177e30b45f88b65223a5d2abcfc36924c21f145f38c2316f62ed4a988bfcaf3b5e6c86b80791a215e6e23893a2aee359a461657659d422e4460d8a711f254e761758916a05721d4182881320560aa21d6c3ad27393f3e4798fceab930f0447053b38fa65722751c8c7179d3a86bb28ea10dce4ecc751977111965e665ef8c1d2f2f249c60b57958d26178c8b0804321e95da61819768af2738547355791915e26564ca88a8af1b201ca214ea1af1a3a82bc7cc2128a32494614510f924a30727c3c4631f0d109e8099023212a23bc231891705c212ac25483c11ad6109c10c859128a2389e35f8e27221d5e369d98ea3a12a3a8abc5ca5129955e261e197878d3245aabc2cb671c162f02bc1c3ab08c2567abc0c46327455dee00780132ef53a8675088cb1f255dfe0078013002227fabbec3c51dad5dee0088a48aef3210460a57778fae1c3abbac8cb178d3a864658ea0aca7594c61757738e5a204ca2c4ea198365cfc7505771ae7e3a8ab9bc7d32e6d5dbe3e8869911b15db600b801906515dae2ca85e8aacf004419083152ace22fabb4c7d311515c46b889012aecf1a540e18722aecb2cd44658c189393177c4e451918be24642ad7c8d72b5d5636409958ca72f22cc9cb571f8bee)) (q (ReplayFast.packedGroup 6 0x58ac1fd8ded0fa61c720a4d73302921f4c0234e63881e327c25381cd2c5534e612391c729952cce2ed86e5115e126439246139a72184c5fe44a18e4a128446d471d87821c748b04303848e471c18194148c27184c6274a5d92960ff24fed20511251b8616088b0856f0c3c15b82c107e9120e163821687e31784b0b43038a86091c3e283f106061b9437489fd0dc2120c5998a5d1f120b7c17289b5115220a49364a5d91ee398c0b2962b022a381403485e114ba26d2731c3191c660ff420b82db13691b862a186e1048d35de00c8fd893fb091c2a191c707e21f14ba280452fea532a23fd70f18390c0e1f882470a8611fc18180850bb611f437088f70e4a22940e786bb030a3bf2181c543048e11fc1f891c706061b846bb848323fa27f473d8207041e398a14bd1fd05420a5c731d60700f927f620b84190bc227f2241c9ab26b25dfc4d891af233e120c81e4d778dc22cce3e28839878e236a370c7c50d5f1a5c46c43038a861abc3e288f72e8a01147bc8303136a1b840b28e948dc30c0c3e2811500d25da41058e8505011abebe6881329aa580427585e10e3e1a5c2e8447f8f8a150c96297cd2a9253549ba43f1848e1f142a191c711ee5be4bf8920711b2236c833864908fe1b2c37286e90d5e119c37093ad07e239cc59946e18c72565a1f8c31f11ee384c9d6872f02da0fc472946af8b3e4de223fc543048e5fc4b7c87c5238e398c23f80850bb64da42dc85d088ff150c12391c71cc61f1446c86492fe2481c83396f9110e1c2c357846708fe4de2357c8f723fa4eb408495968b3f004c007801126b25dfc4d8903d141a14043cd943288ff30b46308b3f15ee301c63494931ef22e145b28501059a1e6c01f8df9047639bc514859f0dc2261c2c442478a86233c1238ea1166a389c37286e91f9e35dcbda8543119e3a847138fcf076e2cd437486e50d9642548e4804527ea5fd4a3388f30e5a1abc23f883905be516425681cb221920e639684a7094a072c17082db221a1ff2357c72d11e64c8c210856f103a4a82123c8391b0650542a188391b06091c37286e913ca23dc35791c923f248e4a65521b878255028fcc6e90dca1b2c787800f00224d64bbf89b1235e467c00d946914194726b9983c3039a1a5c8fc87cd008d3b861e181cd2f5d1abe41c88f70d5e4b8c77083191e5a0edc7679239041e4d04800c34700d23d960c184ac9dc3602c41c4149878605224f2cd3d08aa0eac38c84ab2f9e0b74acf4839848e1b2c4f2883910f6150c71a94c3118e524276dc92718b938d634b913d13f71f7446c4839a8da279412386cb107253dc43d85430dd21b9447b890111fa5be420f841b25be16442ca8e5321de3d4c32489fb2e9e27fcbd88fc72b4d32d64938be093ff300c4938bdc93f70c7c1d797c101220db24f2d66128d921eea3e946c9073318c6048c710f2637321f8c57b21e63d92123c5431106091ca0a4331808a0a1a177d6230eae164403442478a865434760974f110647f4123845908aa115cb62833105de5ab4a654331a3fa23dc02d86b72bf628fa123d1fd0a865434760833110f6220c47b8e3507e2016c123872f147d0fc62a191fd2d8a042c76d974f117a0bbc41c962b29960edc8d042ef8bfa27948e48a4913fe29344eb89fb0a021934b984247a3fa23dc02d88bf0d761adc9c28247063205ac0b283f1196a01a4b1982ef2bf532d60338591196938d68fe88f7063e0eac9d690012f9e25c42fe807b03ca4fda198c543110650542a1950d1c6a15d4357921b1d825b1419888bd2c3610ec22c845726b246bcbbf89b1207a4b848cf4e359bc647f43968ee11c6a1ae2a86c54329e7220ca36483991ee1ae487983fd29aa0a840ef8011239a159c41c50018bfa148c45e91fd11ee150c80081650d6a5434a9094f30baa01a4275829b040a0fd416491ccaa4322f4a90956f0762252aa86c5fd28ea5eda800c8bd23fa23dc2a186b921e60ff4a8682a103ca004480097cf0b5a04240968724a75b016c18f8e130e5e57c49d657b7807255ba198cde323fa1cb447b957d0d764c6402d8e5d07e2207c03e8330ac471d6c1638756ab1b30b46308c0716ca2e142418bbeaa9352240b591fd200a01eaa44c081010657baa06c20f06954b160b588f72a921aecb0b94d511725d1a8ffc3c51e51398e0b5808111ee0c7c234900107fa43cc8fe83f701f2581c731807b2f6e0794b0b922f1ecb019421c488391ee377ca448d83083e4b7c2ca8cd10e4a1c7caa48697039d150e7b288830dee23bc59a912d23fe150c96288d8a3ff3d9444186f7166a51bc47786f71cb2598448c97c708d63df466e85b92819220eac6888314a25054ac6888314a243eca654883ab1a220c95283552375220eb11958c88ff11fc44150bd860a117485e4cada06e4a92599c8f7064e05b400780b32c92061c8ff4aa195422bac5998cacb01b2a645718b2b19593cd601e80390c8d220e4418f350949602e6c194ca8ae315c435b57cb81fa0ec4be59042b01311ecacf5807846a0a12be1cbcd17ca2ecc6678b78ae932f64ba48bf0ab1b5364ac697c29d6b1f4c75a4e7b863223dc73d81652c91016e398805aac9359241fd58059162229c170830eb0071cbc3988a48b003041486b540d8bee5034360505f864a417a580c5f716021902bffd7ff17ea198c5a857ff8cbe) (q (ReplayFast.packedGroup 6 0x2040d59005110247e489791c887d3052466b8eed253e335c0ea83e90dd253621f4d66102923bb498195bf11ee377c96f83e90ad61afa66bc21503aa23dc0a48cbd117a17f42fb86ad19ae0a8404081ab07fa40140f2888122610a8600882a107fa55bc17687bf0a3e2ce266bd4bf19791ac647b915310e20a9440286b10aee335c7314ef185c60b9c3c24e098e0e4e548884cbd91ee550243dd7d507f9128647b8871054a201408b85770079123e3748f0f001e00ea23ec2e105ba1dfa1f8c71711b1086617182e70efd08560ea88f702920214ae785bb0b7e1df43e0821528da4c0c7098e06842b021404188f7117a51d4356823f243907560ea8883029211f40ea8149042a08643dc88650bb6402445787250e3e1ae434b84a1114908660a481d5042a086444183f110f63824572848e92932e646118bb51cd62d6a247c325003223dc0a48fcf11b623640ee81e50d265d7c2778833197a123c24a82cb07f605944a48068997b402447b94909293159c4a4487b9de20fc229cc8c918a510469018c1687e305240ea82150432220c47b947507e21ecc41980db193232f4adf43f1a8ea23dc0a490090d6d091eaeb8c0a843323dcb56857528ed08560ea88f7029208543dc8219048e00641928ce7002205ac35d85f711b21a4c1f8851f0f0207941fe819d0e49091e0a482150f724b5a10cc7b911ee216c52d82192632581c2fb8f8884330a7c40c87fc842b075447b814910f6085400c84110bee091c69590670f661efc28f948900224ddc91c82190a7152261928019002a020422c88812391419e9628f8991b21a4c28f4539864a07740ef85390f09091e0a482471f120752123c215064a21ec47b8149048e419c9bb808102d622041fd81e50efd419e19281dd03be1dfc29cd56d07e9091e208814903aa17dc10a801910f64b1428f8883282a07543498019002a220c0a49067048e1d643ab95f50a72061439044119de2085643d81492b3e0754441887b029252243d988330f8223dca7c91fd042a56fc704960708225ee4a6d548982924b5eacb91fd2ab14a866018843180140368068c5890f705240ea887b1f131ecc441941490f705240ea888310f64a8496b941502925224ab7819d0bee006400a8f892d5e1a4c3ac875703ba1c8429c8780a5af0a9c19288f7291255bc0b583fb033a17dc00c877d0efe4b5c28f81dd1aea1a4ca79c5390e415226aa492aaa54321ec778c32511ee508c0a4487b83aa220c0a4887b15cb1ecca0a487b83aa220c0a4959710f64c64572948923fa01ea572c8f72ade47f4950803b103e15dc009887115c93826a7981d5829254848e381d508fb47f470441d5829254843dc81d511ee5cc400a8019064a339cb87808310ca27a47e789a30efa08cc11f81dd03ca4cfc023847d021e3cb44578499092a124447183fb1de21a6aba2c77b11555cc60a495210f7223dcacb970f10ca40243be86c10a325972b87d521238e07540a487b92ade1164a8b56c587862b0ab56c57510de3392b00c5b90b6a3802ae8c8f70d6d567e2fe85ff2b7d565e2fe85ff007555be888809119ba1dfaab6c2ed11014a7e2fe96612b7d3bb62ff83272605075647b81492a421ee48fe81d50bee4fdc4f4956d1d2b0c94a1141d5aa42471c8fe81490f7223dc70481d510ca3f3c3be85190b5e01fc7769517115e126c46d4e098e6a1cdc51f41d5a3fa05243dc88f703aa55b41928ce7002205ac1fb8d1711b60f0c24e929e83ab471c8fe81490f7223dcab68019064a339c8fc801110b605ac87983f707fa077c0f287810a3e07540328e9483ab10e49178e09077a042c0ea81ac9c135e1c704556da3fa05243dc803b0bfa556201dc03b007a1e02aacc8f70d6e1aec0b59111097e00f2aa0d4f92995326628c8c98aa4353646c192a4aa1b2feca6ac925180552467e78eed25c616642d985af0ef951a600980111e694fde39a87371e694eb65d2938f91923162950d1fd2a92454c0098011007a4a82962c7810efa0bac44052ab8b9a21c400852a1a71e5562936c50f2555480e4218c1481e303c462651f991ee1dfc11e81e52ba24b428e4c8f70f0a55640f295d0a2231e04742877c966b1f0428f8ce11669419e3d9872b2ada081cadf4f898e56147c7c48ce8a01316e42da877c9f9f1dfc2de87809f135bcc3c04efd8d723a542c79746966b147c01d87808ba339cc7504543877a33d20a4c54302921b9c59a88831caa11bc477912d122a3bf434b8ea10b7216cc2e84efd8dce220c72a88ef122a3a8475cc5b30e3d3a862378e7b88da3de2713c7d7078a3ae26dac7d32e8921ee03393188293150c0a486e30cfa2cd447b887b12be34f4580487b8a8605243718b35110651b447b86e30cfa3ab458441498a86233c0a4887b1d42389c7e783b7156e5ed243dc543029221ec6da97890fa25e5437291109b6b150c43d81490d26572447b8db506323cb420783b724724d0455b84ad068e37b40e6962b07f539ce2eb871e9b6b602c43d411791ee045a43dc54302921a4c6da887b2fa251b2731c8f72c92480c192807c90f721ec8dd4d399752249c5dd471d8bba43ba06ec0dd2c910c0e5f08ba921aa2d3a123d7e12fc5045e19381168293150c467824702923a8471390091f9d05262a1824711ee0c0c69c83191e5a103c1db83471cc6115487d8149008a) (ReplayFast.packedGroup 6 0x51ba750c8731d41419e83386890dce016446c50679d220aa4833504da10e480c3ff42a9822e3cac37e8ccb2c8a0aa45988f78855323bc08b885d122e3cac37e8ccb2c8a530408b8f2b0dce1bf498282a911de217448b8ccb2c8a15c48fc82e505be413478392032c2650e2901d08714ee201208bc5f111de506408b51bf8d2244f208bc8ef237e045c901887f122a1bf4009800f002258ec00d8571126226aa901d645022e480c47796792411480eb2281172fa6591408b85710be223bc8fc920324135eec48c520391de11d44898ebca3f323bc48a89170dfa11d208bd1bf0ae223bc08b9645260a2cc4435979b2746590416f97910fa6476a2c6d7910be222b406d85e50c321634a9651e397d22d3c5f08bdd16de37045d451dbaee231828e4ca7701b546fe2f888ef04a61b9c74686b6822f15c44778117122e11b444441178ae2045c348946f226b0024b1a513189c2521c7ec411791de0bb41738117209e419e2b8946ea09f17c4b3289010012465c30c41178ae2045c44450238d1a3e163eb88d89c2317c4abc80609ac315c4444ce9128dd15c62b88889149b23bc37d8352911323bc2b891b12cce3e247bc457191de222400a85710df624542dc94788ae322242b888bb2cce29347c48fab11de003c2318f871232245c70886cb0dee3a1469191e328cd22262f888ef2832419c2b89667111229347c48fab11de408c6b084631f0a246448b80430d961bdc170920928ce1a34bfe95e1209d358600880130e7a3b046b050678ae22a0c39d8739147d222634486e71caa44d453f45719f1217c447785711112506400848899f1215c444488ef0be222fc1928e9106360c8400a8a4d1f56118c48c89170d961bdc1709067225f457406a488991de3e1c8ed80108ae317c47c4857111de22fc0578889064e3a440529065149a3eac35d86cb0dee419e82788d90d1a519a827c5f10c325844802c83301b522264778f87001e1bec44445718be223bc80286fb0ae201fa802c8ef1f123eac811900515063e1c7bc4f618cae1e547b050239f1223bc911846107561bdc48b8f532af540165268f891f5623bc80283c111ba29fc33b868d1f0a004c8cf89b110fe46bc9ac977f0036283448a80eb0d964a2a7c2c3c108c6486c1808919095606147c2500591de17c445f8a4d1f123eac6b0846300fa395448c89170d961bdc1709005204634a41948d8328cd408e2f887dd2c221864308915d11ae4e82802c4d92581358681e8013233e26c443f91af0036283463e8917044a0e14515843b1ac129367c48fab11de332c98297811db2004481e90d70026003cbbf919f007a53b452684a113623e746e08a429f3b11841d58f9c9b8314046e044a18f7212826e0d28d044a0e146e04f8991de1bf48da4f5f91b21a4c7964f5790e246fa796c51f22213bb66748fd90422019c2754e7b84720ebc79b8ec69cc7402425f91108e1f1f043874cd7a6862b42181c30317bd2916438880483ab0374be380dd029207543dc8b311996128643192d083ab075406e88f70292116c6c1912d25da50920eac0dd11ee052425086f70df629143df81d5197b0064008851f10f22ce2522c0dd09421bec47b814913ca07560ea8a378dea003a508c3bd1585279639b83250022153443c91f883ab037425086fb03aa23dc0a489e50deb11b497644a181ba23dc0a486b123fa128437a835300211bd60a487b303aa47f435681d523fa052447b80dd0d621bd44f2c01311075c84b1d46f591ee0524a3a807f209e3262358c46d24ed128625080110292037447b83528943075406e88f702921284356c735003629144988a36894300ec150956f24ee004a150c8770a321df20eac0dd11ee05243738e5506a6220c73d40dd91ee05240ea82a10e6a1cdc39980dd02d606ac24740dd81ba0524150872b238e505206ec0dd0d620524150872b0e6e12843e086ad24c23cb48dd46ad8e6e1cd451b801b124a2842250c14905421ccc39b873503aa1ab437a84a10c622362356c0dd02920a8439b873503aa3d7ca148f5681bb1ac40a482a10e561cdc45d88b903aa23dc37186e513ca34ac35687bf008e3b840868cbd02da498400780b31e5a037265ec72b0e6e1cd45248c9f918e277a358d4d903aa1b940a482a1117623dc358816d001e59240a482a10e56505447b92df154f334472946b18e6e1cd400d8aa714211ab60a482a10e661cdc39a81d50dc61b94006851f09431284048956d0f05128625092d10f0601f41718116894352bc173811700f90a860a4809305421ee48e38d292995123e040807b064e21ea1f4d7e711b50a860ea82a111ee06ac0b580931b06327ca6542a1812607540a483e9094217f42ff85f705423d5cb56870685431ab42fb85fd117a23dc0a486e5091e0a8469587b3289a27f4796840f1bda0fea250c1d501260fa481192a5029223dca7c90230dca123c3d986b113f9123e372956f22224aac37284a1091d0fa60498d8302922b940ea88f702920854a6d956f043232f445e95aa812707540a480930f72471c10a83e919ce335c0084e0997e2111c5df43e98292075404983e9238e335e374951687d31ee410a956f07d200ec0078219022d0fa63dc8215002e004c704886708fa0fc445742158b7616fc3be409383aa23dc0a4821519ae3bb41f48019064a508c04986ad0542))))) (q (q (q (ReplayFast.packedGroup 6 0x23bc39585f1117e1bdc02d832706324e5479a864709c2004c07d894487d7590408b43298652045c37b8f5a8653045c19486f70be20fac43b91fd27ee23bc35d955902d627921f5c6f72e310ca608b86f70be223bc35b86bb210e0ca41f587752b164a621f5c6f72dc50ca62f888ef0dee1aec35b86b123fa05acafd8f35002221dcb8c4117822e21b44778915022e21b439986fb0dfa0f2447783290aee147c559809122310ca63998a4505ca446208bc5f111de0ca408b83eb1c225bac65e4e1191de35b265ec6b70e56402474687572fc20bba3d4c7a917f932663cf8c54966b31bc3ce8c56946f1cd439b807a822f0facb0888ef0652045c880493580320784b6985910eb9220e4778ebc8ae321e448a43eb80120a4cb758329865215c43d883ea8ae30ca4b2285708edf28dc3c143eb8df61bf465e872b1106138472943298df61bf465e876f0e6a0ca437e86fb001e0fac00d43298df61dbc39a851f06521bf447788790f06024448b491d976626f45f2476f86521bf437d88ef222255bc17e89168653002437386fb0dfa32f41948e9b247258ec007918c87d7002474d86e70df61bf4495963a86531bec37e8cbd0dce045c00488ef06521cd439591c9232201f48c7806086530ca40049454865321e437d86fd197a1b9c08b80090be223bca8e939907d6551482b87e3065200ac05280af1c210ca600b84e113660ca21f5c5f126f612dc25f9662822f23bc08b873310da2cf41e4931b278a11bc49a43c98df61bf449a4117822e0f2439588ef0be222fc35d83eb12310f2608b85f111de542c59a800911de045c1e485f10d6e1aec8fe82931932398439b876f2c6624742c8940e99330c940154b3591de045c35885f10e6a3264be38012822f17c447786fb0dfa32f408b872b117e0c9c59a923900563de208bc0090dfa1bec08b8b3591de1bd21e4c5f111de0f246b08b35253d358639584e100b6358445f4b358792002447786fb0dfa526c888872b14ee5492150c73505410f261e488ef1cea23bc35880090be208ac35b91fd02d657ec59a857b19a20a4a73ac5f10e56016cb1188bf2c0e3586193803a966b402439b95e69113070473a43c98df61bf44f2888307911e963d187a516e1220e37386fd0df6002439596230eb6394c88896e5042248e417e86ad846e4efa2b8c00905250f2600486fb0dfa23bc4418879022f3a6c4608892801300243468fa5022d002647780090dee035667690e1261d002608b85710be223bc44480090e6621b406a83c90df61bf4356893529363bc468792030ff90f26436873311de4f149308de30a3e2acc3be83c905d2459a356c00901aa045c2f88f2f10da1ccc47786fb0dfa32f449a86192a5a0294b2d40d5822e17c4797886d0e6623bc82f8b3d064e487457492392bdd002644481170ae217c447786ad00121cac3d988bf01aa35842708e5324c21aeca4d8f2d015e1e040408b351c0d394e37d86fd1e5935862f8875b0666078430c8a27814a0ca206ac8ef0be2045c39588bf0f663a54a3e94f9064e00ec270875b0eae3f6413291ff0c32460cbf080d48013222408b85711ca640146b085f111de542c6b080091ca6421c44481170ae223bc37d86fd2936444451393df1d420194a7f88791d11394e08b8e531a1635840048e5311b1002606d80091065394e47781171ac21ab446b8a4d2f8e002444188791ef1358644481170ae2394c6b090058f72218c74488d89d6f08dc3c14d619ca6094c6b04e89949a23bc48a89170dfa11d41748e892add394e08b88ef1ca6332c3dc88632f8e220a729c253255617c435686110dfa1bec47785f1022e3a54129857111ae220c43c90e891073adc96846ad822e17c447786ad11061cac3d984e1117e4f7c057803b03ce3f3ca4d878091071ab408b8ddd1106236c7489004910717c435688ef022e377453f8e95270a23bc2f881171d2a421c2b88e53110611b4790807ca58312fc7a546ad822e3774356529d8a3e1df2930c8772e6928de39a851e8d5b1ab453f8d608d5b045c91081170d5a1bec37e8a371662128251bc6ad14fe1bf437d811711de28dc47785f1022e3a542b886f511071bf437d923911053dae7b5963a9d131e0c39a937a8d5b045c4778d6d1d124a7447785f1022e3a5453f857124c253e456a86aca55715c4b75946ea53b045c832c7c111b53a262f886910c21222608b85f111de49dc444873310da3cbc8328e1315d215dc7f38f76911323bc2f8811724ee22241d783a51d121cac3d99065226200ea744c889022e17c4477929d210e3a2494f86fb0dfa526c95580652bb24a2ca7f52ab89da289c91c887920ad4a7e477950a9d13421c47785f1022e49dc1a78e130e6a542c37d86fd1ca601f4744529d874a0ec447785f1022e49dc2b88253149a4a2c93086fd2472003c4d5963b09423daa930c8ef1289222647785f1022e3ec49308888a1d348e4874528b88e24bb2444ca7f1112236a93bc3212845222608b85710f722222930c46b1c260c7c39b836d2672252c43d49458be22512666c321199948e637d86fd002547fe34891fea43b17c447786fb10e615d498d86c10e7259720e9c1d30306185290dd6bb2539482600b801906523d52750c5f11d41419e06286169d4354b430a42a98d1a365a08bc11720ce59841548571290a23bc75089150dce) (ReplayFast.packedGroup 6 0x455c358483b8012109c0a4915d0dfa3c8423a883b1f265e8c7c997a1126241ca790c6fd149a23bc9768f211356003c0088f6a8df741b40048168884f0024213906d02d1109e004915d1642447437d8e71084d1bee590911d0012457437d8427a24e109a37dcb210df61bf48ad886b001223bc97682e91d7a05a28aecd8322b94636460903aa2bb00240ea91c71641456e81d93532c7545660098f2c8af71f044a8416f8d761adc007816f0af5455e3d98efd8e563bf2358c8fd12021ac49ba450998162f1c5d68ee90a125d6a897c9932975448641488aaa2031cac3d8877ca1d308cc8c150c1af86310a441c5f7110542de0079468a163079412150ad844a097a84ecf19210f0774125505f97760df45cf502b81865b2a802c73715a13e2e1a98f8b12313fce60b8cfb1e623e2e239977a9eb7030c9e942b985720aaa14bc317052d3d2611c93be852f03e414b4f25806a00c43128ad69de3257449980ed0b4932667a490b717051e8e3d48c6d18a61e8c60147a98f5232646024ebd8e5649c2641cbcd176610f45f247a98f3a1ea2105cceb041601a21c1c38319053ade6628c7c9d37100c4aa4e8d8e564bba73ec51f0f0939d63d9872b2221398600481490e6621d437e86fb0dee23bc17482e52ade2acc40287bf22ad10de25284ab25c64c8c1648185086d394e68587832f2214fc6bd4d198f46313a599cb472f3a2daa580cbb5126b23245c4483b8012052437e86fb11de1ecc395956f25d915be48e8bcc898f1f0c75b435f988223245cb413f920224d447e41179816305c5fa912118250166bd08c0e8013045c1af80090dce4702004c35f2c8a00242f8805910ba131c73a813e898f0d7c02c9645001253a44778f8680b30d7cb2280090be223bca748b01166601642b786b680b30d7cb228b0116660024a7488ef2446394c08b94e51cc2131c431805929ca584c2f8968d0d6e1aecb47819910752c0668c8b009ceb1bf437d835f2c8a3de2729c35f2c8a0024a1e456f822e138c273835f2c8a3a34729856e9a331bf437d835f2c8a3462730cb3306be5914004963729d1394e52680589a3321ac7bc4d15895204dc2524b018dfa1bec1af9645001253a4477891708c63de241dc83b2646430241dc5df0b2259544588553061a010a2b7d53f1d1a176468a88a7061620ea263c11711de19d4580435f822e00242f888ef06be131c373868704565bac35b856f28161c8c0e294a108b6456cb0d44c7898e0d7a63fc38f18fe2e8265ec7cf25f90e561ca926516910d7e08b80090be223bc1af9455280a1a1c35b871f0bae3a3473e435fa6760d7a650c7b50e56588a59ec3bf1e4905be032856b00f605ba584c2072399269e6168b651e4e2efa4a2c72b1cc10d7eb3288fd12020d7c16488368b1b143c26443eb8e6a1cdc03e435f8be2138c2c8835f0d7d04fe65096e0822f04fc1f5885d022e509a16dc2db16090fae1f58117027e00242f888ef0b1a3e2cb758ca10bce502cb4e88a588c621d448d458d827e131e00485ed28090fae263813f00122cf41f596392075131e08b813f11de269c08b96eb027e00242f888ef19425d048ac43eb90e615d4672921c822f04fc37d86fd07d62a0c7bc813f00120fac541945510ba1b9c37e86fb022e23bc59e8463205632f4182858d2ce63c1a1f5c6e7027e0024a74922916410a5e1d1836c827f045c00485f111de0facb75813f2c8224641768297280a3464a7442978ce62c2209fc3eb022e2514263829711de17c435b822b2d3e229402c813e914b5a7c74d88ef0be21adc115845b22b605ac48d95732bf621a4b69801100c2019c1558e9320a50a5e1f58945098e23bc2f886b7022e58fc14b8e74898f23bc2f883eb128a1adcb7581170012502c4528e530bc2176c02c857b1d1a131cb7188950eae0a4a4a2c3eb1666045c1f5805911de5bac00494e924465014b4f85f10d6e251435d4b33add60024a7494052d3e23bc22d891b10d258947bc413f966621a4a9f969b2d3a5a342f0889d02be119403484a9084204fa599c8ef0be21adcb71891b16663a3274dc68b216139d6b46953f12290a5e47785f10d6e08ac22d816d22b6246caaf85b910fe184430c829705c21a2c1fa840f225d394e477822b02d617c435b88a50bc2176c2bd95fb08da57b2452c8ef045653f4392868b11493466665846521392a161848209050d251654289452a9e3a34aaf8d190c2a125418684990d42011c0a049458be223bc1f586bb001226cc09f81a32cd904feb2285f111de1aec48d88692d365a34030861102be414c09f8944840b1cc410287589c231e2c3cb8bfc997f357c0348903058a1d621f5c3eb2c8a1bf437d8f7907d65914373800929d232fc37d86f7022e23bc4358cbd060a118c2c68e112c2204548ae80609c2317c43ef967323221a841df84ab094a04e4164931f0c3132fe1f596450dfa1bec7bc8b3107d532f643583052f2127961dc92b8928b129cac084aa87d70024a2a933b07d6002447794551fe623f44809665126b3afc85646b1859253821f5c0090dce51546c18b20865343e44804117822e0fac35886f706524f1439985f111de328435d968f03465844ab746b190da1ccc37b88ef0d624c6c65f935487d70ca408b86f711de0fac43b8879128a1cac2f888bf0d6e1aeca9f8935015e5a349ca958a928b)) (q (ReplayFast.packedGroup 6 0x109438380f90d1e1a5434c83bf0082092c183830100d203cc061813901ea27ac68e84d71c1e142c2a984c11b2e345423284a69b2f0c5c19d939c81e7109407983bf0082337c77796a7063a070428589ea84971c0c21283bf00820a1412593e90a1a0ba4252424b8e0e3c64104806903fe0efc02082850e06109407c80c302725bcc891824b0a15347621286950a8a14fc84f8595120622cc45a9169099233e606189ea911310941df830d2c991c0e07c86990d1e5582285c4d70026142c8c8424b84c61c0c125470781e60efc06681c71ddd1c0e22f88888a1b0efc020909d0509130e10483071e3103e6bb080f901e601041df814701a2558225ec70300121c1a07cc041077e03cc0a380c301a212f407a89eb084a2cf40e080f90a16004c18084c324ce0ba453344c381e601041df81470186034425e80f513d62cf40e0850b00260c0426184c119f2143423180911c4e09f419d8d15917e18ee0c78c6d0ba73474624450d81e62cf402083bf028e030c06884bd01ea27ac0e0850b00260c042128d1481f301041df80f3028e030c06884bd01ea27ac2128cf901f201a410495fd060e41d478c87c304960ba468a40f989ae15542a887d50ba6427cbb580f8897b0efc06681c71e2908be6368c5f1956319a079c3bf01e60344965964a805b002401640f381e61f5cb7440f9920622cc45a84c881eb07fc18d8425283503ce079915d077e010407a808301f603e40e0974d13e608bc00c8f40845f45741df80f503823c5407980f90082069c9ce8343094d03d6079915d077e01041178f15223a07346cb84bd21ae14447c7850b0b7a41cc00a831d01ea337c12582850932246ca2044bda2ba447407983bf00820c0478c828503fe08d483680f70a1a18ec31e8f34845f03cc8ae83bf0082034406180cd024a08bcaab84bd0aaa142c28690d7021e0c04c03422f803207fc8ef822f002241cc2888f3a897b555c26b932300d20c1c8ab40f3a2ba0efc02087c323f6473407990d70a2644742ab855501a2030caab85b309b612f449e8351021d03ce3e183bf008247ec8ae80f3034e070403d8f150a1e03342ab85550b264c8cb518068a39b08dc1808284a393098c3c051918ba6154a8aed15d0f8604ac34a8699077e46441a68f19084a0c34a0251918d321a3c8c7c20d02d14576347869900820efc09581692d961f3cba6515b85d6092a8abd123050a128c1b3824aa24702140408301050a0244251511d877e010478a85570aaa071c2c990b7a6464f1c034506d84960214040906ca0e700e408781ff04620a0a836c5271f5f005c0874ec7916e22cc76382391e6d3e2639587b50ead3dde34b83bd18e2356c7d7975c9ed723f42ca87289e9b16cc2df87269e4346a497d936a9dfb0edc7c64ea981a60ef434892c9029539567448757010a0b8472a88a69d131d5c78d88b11cab15141164cd586fe089466a8e1e88ff238c1dd847e9af33a4423f4ccb8e1629c4a6c4c8586320d1c8f080d315cb0b1c0344a4d8e561ecc7e78e8c93fb22f46ac48ef80122f2a37ec9650f0213d474746f783ce22dc45e88bb1f9e1dfc43887f520b200420f5c8ed001220140f58f77252e021404092f0815718fc32186ff0e0202ac01c90d710ea35e2373cd7113ba061c6af43e58e5622fa1e4c009282e0f9463a8c6d124e0f245f743e58012505c9b583c9a12a599c0b4418f990a51ea0c6c18f031a0d620b7cc1d2df63162004c8ef00120f2437383e502920754baa86bd149a2454b5483c907ca395447786e7001205242b8816f03aa448cbaa86bd149a2b9477e800907ca07541e486e702925d5435e941482df23bc1f283c90dce00240a48a4d0ae25d540ea8f891b1e05bc00780111cea22f4695913313fa0edc66b43e5879200241f286fd10e61bda37ec6fd11de0f2437383e5122a246443a903b199631ca730c38116c51bf61f283c90dce23bcb7683e500121bf4ab04cd1841e1d6237ec3c90dce23bc97a86fd1232332c441892d150626aa665c3c92a2a5afc9ba48838026520a37dc7b721e10f9644186fb07ca332c63643e58df6220c4438c73149a0f2437383e52d91220e37d888320763344639416f87921b9c4778013002205ba729c46b12312836009800f0022283237dc6fb11060f2437380091ca63984b64973f02d139861e4951507ca471c43f4e5399a20f243738a4d1ce2003c0098011003624b44d58d832e210f961e486e711de2464a8a85b91e9a0f946ef4cd187921b9c477891903464dd4668961691070024ab086fd87921b9c477951505da246237bd5152ac117b68bb8f02884f1cac9ea43c9801223bc21385ed029244644368733122a39841e445ed801255842f6842791de109c2fb86f7122a24641768883255e42da213c00911de109c7448149149a394c7bc86fd1f1235b4a374e53a3624bb443c82e905be51bc3dc8e529d13109c37dc0092ac11ac60e09670884f002447784270d621bec0a48a4d251612840078013002258ec00d89312f0626aa37dc4270df61ac44778b2119965e6c8ad46b191de1bf475444278012109c0a48a4d0d623e2484a91b31077224c0078013002227ac90246b18012109c0a48a4d22ba23bc35887b91a1635b44318e890dfa47e448b809105be35ec29f87828d6300242138149149a4574477883b1232396443c84752246) (ReplayFast.packedGroup 6 0x343c954d2a90f0149fe0218558a033406481680fb26d949f6645851b04721edc3958fcf1e9249fc01d83211bb649f4c005377978624b45ea92fb17b14dd6b8f937726ea1944bcb53779c8e4dd64938b60a6c72f046178c1d16ce2fcc5ed90f58ca25e727c7d0f51f1e1c7a9aad2e90c29465e84b919712094d4e34995c8a68717cc6e253318da61b345e08009176144b6478912c93fb17bc79c8cef117e27f47b945878eca1d9c27f84fb1c9a32540aa858712a94c6e4928bc0a5a33d047b052c1ac22094a83cc68920f117962f28067061d4a768398b5a9d370a341ee4405880a3a6a51bcbe517662d646f38bcc87d74b041f5900925390fae39b8a3707d601fc96844bf8f72481c25f52f5834e48ba964cad10142335a25fc36919ce1ee469492c925ea12fc0048ddd11b24c141ba83bd1fd2192498ccb65170a312c5f88bbf187a301c61681b920e600fc07590b4a5fb260409044bfa5924bd467387b9097d4bd604987b91a523774685868d25f622d4978842b067e23ec87e98050b261862978d2fb116e22d4482882d130620ac069861915564bbe00c84eca593339c3dc8d2925924b5c9258a7125de1b0c61f892917c54bbe5ef892918394b5e00493b90e0d4b26673809300b14ade5f28bb32f3a2f32957cbe72557231c5ef52999846231c605515992522f026c5cb6716b224a45a74ce781261ee469497391a96481c4a888d911b61924349868906ea339c00c8735228e13d48ac8d8b238e29c480f8509228a4aac94c8c09178239145b35299a28e13d436b8eff130a2954485883f0efe086c12192990b8635ea955c8c718454a665058a0f1412271c1ab8bb516d62eac5a587a709a6515a925c093282945663dc88630efe090c1748d7b07e2246a6c5c0930f722364344941499cf1ee446c869312a2352c694810119ce362c39b924a9b171ee4049920712a234a46a588d90d2604043448d8a8203147c99f80850201339e3dc88d90d122544903809319ce362e8a388b325f65052673c7b911b623643448951012634a418d87370efa1e044328e850436339c6c59414a03f407cab295349e7b3cf460f514598663fde4638c0c9b17362c1a5842b21fa3a8e2f098049b170cfc4824ce790c620fc3dc88db06ea23643448649240e352cb9c80931a522254a0a91c7130606fc39286cb19ce2fcc5e08c2f16ce5e745ed4ce799ce2f7c5d68c0b1c8e2d4a673cea32aca242c52a89c11f760d764638bb481271ee439580930032081c46c835d0d261a24674435d86ba440443187b90126081c7fc8825097f34a4a8b435d8e561ee404982070eb60c6cbed8ce7003234a446c853b19d23fa499f851f020321949b4409382021ee4903895111b6451425b84c11aea0d0430c872b02021ee44a89207228a130446d84b71aea0ccc45f8757022a209419e83412f9a146425f850f11b2298c4dc869b01261dfc4318867112a45640df8d8b11f205740c4409382021ee44a89207228a143c4dc88d914c61a6c39588db096e1d5c41284f506ea192439f8d2906561d8410d82430ef60ba46bd83f112364a640498c77185a0d745d88b7717c62fe45ab84472c8d0d7636b861f141e271c5f88bbf088e3fdc1ae5299a53230249988bc1185e2d9c80f9646a53330b45df8c0716ca2e14a8496469f7755941ab41018e561ee401d831d2fb6040490388d9228a4aac34686930a763eec94c52aba67e147c6bd82431f9d4a663dc872b00760c74bed9207228a23644dc81011a521a6c29f8d7b048629e4a8b4d7b88fa35ea8a2c72b228a440294bd10110ca39d2080c7b90e5600ec4f49297020244440078e850a2a11f46a59790a4e310641f941018bf61ee439589e9063a5f6cbef8d2901020404187927125324a7c828822d26c54a5e3dc872b007617ec3bf878110ce4d740809299253e045494b529f863a056ca5352998dde19f432052978e561ee428a89e9063a5f6cbef8d29045a6012938c1010ef6090c9e881ab1a6d1416304860f0a09416e2fd810120b619026abc7d31aad4996376871ea4c308d4922432991d60ca291cc8f7045548760d4863ea24717bc321863f0352448a8abd157255947f64948ba8a3f719dc8aed09f22ba43428fcd2b717da2e7cbf68bbaa3df550c03450d18cee17bc86851918cee17bc8118fe911ba46fc3e083af213e4574868d0d119d9457633b85ef2246455e04181a904b64c3a891d2ad0c2944763e98fe8a13f17bc308509d99da5674321507381d6195c53d50678d2217d4833506d978238dc6314f4193da25949664f3b8d12236279ac20f00d13c664598e552e52241446d82bf04e2126c1874f15af3a2f02777c8b300323b360ee8fbc9c4f20949f94e0f89f613fc6604d97a3de306268ecc11186634563618c408e0f30f462587038d86306a285c8eb11f9135e29d84eb0a3e183c84b44c3835212f20e0c72b127a322c22f8cdc8283143c26d855281f301a46af8ecc81eb01041df91cd061a4f8478c8079038203d416284ac81eb0104079830d077e4f8478c823301ea070403486b1095a069c0c3814081eb019403385df042e139408a97450aa503ce07c868f0d32558438384c300d203d41df80410f8647ec8e680f91112347407980c313d6143c26b8552898703d43e184c281eb03e434786992dd203d2125c8bb117a132207ac7031112))) (q (q (ReplayFast.packedGroup 6 0x44009800f0f3a2924250801b124a275a382c3ab0cc711841b846618026003c0088f730bee2c943ce8a49007a435c32286610dda3612330c013001e00447b985f7007a435c32288b50e0a19844d5914d209628fc6b495ca8cc3004c007801126f24524250c0110026003c4ba8a49007a00dc330977f0cc658ec25089ab1252275e9bc80090d862c924bac661260a5dfa330c0130022003c66a8975112643dc8cf866123fe275a330ccd521ee467c348800f0022004c3ce9359007a25d444992971362140433091af094226ac6b99379088e192c112929b251a27445148a2b1316271c913919d1396412c64384e92fb143de0088013001e33543ce90f726b125d60078011002633543ce935912ea467c87bcd7326f2335425089ab0cc246bc32580130022003c51f9645164a1b5cbce91c713a125d600780110026335434889750e7e198401b93b322f248126b9c0130022003c51f88e525f6412c50995ca99ab004c008800f1492327c0088013001e14a42508661007a00dc94b87c519aa412cba18f790f8a20946b984eb0b26019cc024d738eae1d7c45988db067a23fa66ac0110026003c3e284a1065628fc41291c7120a23f473288b309d61d5a32fc6972c75128666a84a121ee4d62250ccd500122c940088013001e00f401b84a12efe198c982865e894333548a38661235e12844d880790026004400780371ae640f46e0919f22a30f0c46d514780f2004c008800f006e35cc81e8661235e335425089b1044a0024592864b0f0e1f44bbf914726b214043b49107145203ac4c5919f259a3b84b1d514799aa43de0288f7899ab01e40098011001e00dc6b98cd51ef7412c4f58f789ae71f4c6b94cd5a6f233543324d858d8658ea66ad03d0cc246bc0098011001e1e747d59359233e4c14bbf8cd52c761a246858dc113613356982977f1f56467c007801100261e749ac903d0cc246bc325803d0da645b44d887b9228e22cc6b78f788ccb004c00780112ead198686b8013002201e40078d112096198481b95ca8cc3435c03c8d1120960044009800f0cca198434488d90f8a572a330c00f0022004c332879d26b219848cf963b097a335400484a1260a2c944d891ed2efe1b3481e879b239e20fc8a84cd5935658ec49493788f3b19dc4ba46658022004c00786651491198e34986628ccb435c03c8d11242919860098011001e0ec4332800919ea2c947d8865fac761b0c524464b8c96467c32f8883001e004400986490cc223644dd87c52b96412a325c65f1106003c00880130c921984325897526b200f401b865b0cae5dfc331963a8ccb004c008800f2f920c7cc04465f8cbe1994bbf88870cc2192c32480130022003c01b90d712ea4d64329865b2c76467c0a183bd209628fc3ce88b511fa285e6af95ca8f3b1854308813727ce4e02332cf790cbe221c330864b0c920044009800f007a00dc86b866511ca1e747a78d71240242bc96f90fd1ad6050c217479d8cca1924330864b1f4a26c40098011001e197c69189df204640f486b803d1a264d643ce963b097a195c72c919f107e3eacb8583bd135646bc82582fb03f63352332c6490c96198489a88870cbe004c008800f11b2435c01e8d1326f21c2433289252c7519967bd950f0c22186c45a8137215d197e330864911b9192e33086490022004c00780371492197c9ac864b0ca258ec8cf86650a865b6a332c011001e004c3308a490cbe4d64328919f077a4852331c7d121ed197e33086490026004400788dd0cca58ec32f86630036467c49883c31355199633080130c92003c00888d92a764a14332977f0fa2006c49389ab1a6a4852332c00f00221924009953b250a198446e88d90cce467c1e189ab124e220c3e28c9e8cbf1984b1d865f1d5a5dfa330c0130022003c81d8a170cc217bc33246618022003c0098661003640ec6c2891f26f1050e06781c902853616324903b0022003c00986610036285c45a8d8526b219748b1919ea40335c416489dc9e9f17747a7516380260044007892d147e26ac6b881cd1ed635aa50bc011001e004c330801b2076192448f892b125a4de451f963b13563dcc9ac864f0cba29248cf8d71039a35ac9f386108cc340ec0088013001e1984332c8c3149119863308665207525d62f78f728ccb19240088013001e19948cf865d26b24ba47b946658026004400786650bde580c3e391628ccb19248fb92008cc340ec0088013001e00f486b86612efe580c3328671149225d48cf4661a07619240088013001e00f401b90d70aae178cb1d8d850cc2344c524479d8c920044009800f007a00dc3c3879d1362285c81d878b0f2e1e449f04a178c9220d63c388d88f3b1e1c32480110026003c3ce88d9142d1e7600780790022435c009803d0c921e1c41a9359006e580c9ea864f0aaa006c524879d09ce224a41ac8350f014f8644188932efe15542ab84e70bc62924330963aa7ab0044009800f007a00dcb018d850bc61eec2ab53d180f601fc03e892326f2284c51f5087a10e0a1a679c1a9021218e46794dad8cf636b29e2c5930e490fe63458d5887e70fe445b83f2a747260c0699096a7430c5c95c45e5af2217949b449959af611f44338994a70b18f40d49110a6f70c5c1db922f0b4e08fc964521d862e0c6c6db9395243939ee3e0831726ae4df473d536d8e56) (ReplayFast.packedGroup 6 0x1ca445b94bd039d3bde85188b326d63bdc8d44997a1ae22cc5ee90a317e64daca4591a9123e24844cb8ef7a0962d164128938932f239c5f591c7203e2f0c5f98b4f175222dc4678b6f079e1ebc0098be921ea265c1a288fb1ff2412a4cbd1c7178620fc4cb8a09228e2ea44738beb0f5e004c5f4886510ce003c0c5803f14e22f8c33888d5116a07bc5a2825d05e20b4477b8fbf1976452406f8be1040e1bbc5f386410ce64aaa77bc7af0ce222d45898acb1382295448588c30d961b6c36b8bdf0b3e2f843398ef6a2932194433800f238e2f0c45a8fbf1976037c5f086ef0c8e13d49ca87750a6a4a7c2e189831161265e5d488d5116a270c52b8996a28f2ea446a88b5133a3514653899792163efc65d88c30d96037c5f0899717bd43de0ee8242a1eb2ea45f98b6f11ce2fac8e38bc30f5e004c5f48b4f007e233c1e788d521ea07bc87b821b24763eea87bcebd209543d653888b711660d241a2842b030e43f447d85e121de22b4187808501020b749ad87850e4a18c438450d7a14622d4a4595a111862f7a851c8e517e1004e7eb8cc50025412e4608be6a07b239447e8a771ced40ee5f9800917c5404658688049f733d2493e8239191633740d3836f0a364eaa7cfc7010dfe003a7bdc03100660d6c5624f79876a10942534d91877e36427b9d0a91f0e373e00786f11f710d765e08bb71b0a29c497d8bb5176222d4473836917722dac3c78dcf0fa20d745d686890c2a2374789c33f25e10d766c2835c9dc31b5c9124dcf91b2352c3248693175e32cc2808baa9b0b36143e2882525f622cc3ac88db067a24126c2d71517622f045db8bbb1ae6212469083b7229a2eac46e8baf0f26192436b8fc69ae734e45e045ed99aa239498686ed0bda35a46a3d6950e45335647592dc99671b5ca194c878f5a350c5048e0d1e2614ca596c8ed122d2a6e239800e949323246194a43aef2305a51fcc2317ce5e7c5e74a17a946245c2df8918941b34d4a6c49ebaeba31c24efc5970c21274618c841b11d64b9c59649b18836351a02ec3b717ba2d3c5ef866707762dbc01f83a517520dd41818be1140e282c50780eb1436350c5048981023e02d44d88319222a07bc02e91c717d901765ee87ad04c2097410d822517d227445f384d300ba40424e8c7b30e564c0c4e5cfbd09821e024d8c303141e271c5a78ba917c203ac5ef8bc31f7e32ec1ad936308760894472891712322fa443b887924365e8c379869b1a0d26ae4638b5291272f145fb8b5117ea43d45d548839abe1d44664483b9f0e3f748db879c8ccb1bb42f6465f885623fa2cfc03f0b11004e1c38fc2801f006c81d80110026003c03c89ab0b3e224c49693d11105192e3db872b0f01167e00d918c894332cc285437791ca35ba03cc01b2076004c008800f118a3dea01bc30d0faa3b4200dc64b0026004400784a1003619849ac803d136201e49bc8925124e2124b1d89ab147e00dc9a9977f0f26251c514898b244e272cb338148806f0044009800f0942006c03c9379147e2494b1d892713562a0c01e866126b2192c81e80371486433469e81490d26482c2cf40378022003c00984a1003600f44d8879500f24de451f89252c76249c4d58a83141a27ac825866126b200dc1a78fd7044a0de47708a2b233e271c6e740798022003c00984a10036435c03c83770f3a412c32f8a430e0a26ac498963b11b21a5c52488da8cbf0d3c1bb832b1076236446d86650cbe3de44bac8e51ad1197e008800f0026128400d89ab078e24c432f466586ee23640098011001e128400d8ec1135624c4332963a9077004c008800f2b950dde008800f00261e7482583772efe1f2cae543779ef200f44d8866126b214043c38011001e004c250801b0c9623941bb8a0d10fe210492d891486ef2a0c0098011001e1e74825803d0942006c4d589312c7628fc47283772df2467c41d977f12ea27443ee8cd50ccb1a2433249d1903627724bac66126b200f44d88011001e004c250801b141a21fc8bd8e169077004c00780110942006c4d589312c761e748258d212b950dde0088013001e28fc472879d209620ec4d591af06ee0044009800f0942006c51f88e5007a24c4b1d866126b226c432589d108ea2464365979d233e1a5c89e903d05f6321c667483b8022003c009850b1202107c50b479d807a004400780130942435cbf98a3f11ca23f454d887f1ba6245a01ec0130022003c01e89ab0f3a3dea01ec97510764de40088013001e128400d8a3f11ca24c4b1d803d1cea277c3ce904b0a8642bc7cf49758022004c00784a1003624c4b1d8a7f12e920ee0088013001e00f473a84a10036249c4d5883b147d33560098011001e00dc86b832b19aa467c1e291bf280533560098011001e26ac33093590942006c1c688dd11b233541d787870fae1f0447888ed235e5dfc4d8921b256a283266ac66126b2192c46e88d9075e1e1c3eb87c1235e5dfc4d880eb0a0218945058a0f1986271c4a38e2b2fd9327e47689149493232c5248a3f11ca42ba4b1c1530362110436c80e9225e258a643c66126b20894008800f0026128400d87951386350c661825903f6224c690977f0a024a32592c1af2145275e0758de72f3a2714365897f26de1c8a4bac0110026003c524803d1cea327a3cec0130022003c01e8e752b951986330867d2c76)) (q (ReplayFast.packedGroup 6 0xa7603d829d1cf93cfe79f86490cd2398c3da93dd0bde1dec33787b70e56083c3ae84e11eaf425c03388b70cd217bc3378649019601ec73e81e5052a3d5c28e85e7001e1c863778d9d03361c827abc63f27821bb4a574f3f8c9219a473187b527ba17bc797c74f0c213a6615e8e7d00f64e54264863f0b6e15f273ec1ed047e1de432191ad0c7d398e39586690c92293c6a6866f27ba2bf4648910d0c2a032c02f86ed0c7e14749a38067248132463ac8757041e13a40344afd81a6185202fc6490cd21dec45b8d4d0cde1cac57e807b040e477c6ba84e919221df43bf851d047e08cc11e800f0bce0f3c377805e99233dfca5788810b7a18fa57ec72b003213844d9477b8e560f9479c877a949f17d42f985ef00f64f7410390488cd319a4527888915fa22d42fc85fb00f632440b44cf996ce210c5af4c918f6a4fd49c68dff079e013cab04c858e3e4a5447e8595106d2c160278bee95fb22243348a4f0c92190c31f81a902d21cac3da8ae895db0b1c1094ae9842a444201dc7b700751dee90e877a950b1ccc43690111565293e334851511134e445b18c190cce3012011c023153120f611981ec8fef09d48e4427388b2003a03fc3b3084a1fdc444883d1042328c41181c7019a58141a696a706320c7403d84ad094e0c0413a8273223601fa4d9d3950efa5adc9624871a72a1e1411b8090907b0ecc3fb8871084a370c41e831704724d5c9af93e92b0a049479b8275095920f6012807d107a1edc0b4487191761cd439b8cf919bd20f6438883d1166013a438c42507660f241a2483d884a0ecc6c1883d10e21294180826312db1dfc7e7888090e306741f6956e907b12b4253826323a21dfa3fbc425004a0ecc3fb883d0f7a1edc54b8ebf01ae45a4027483d804a10941d98c91009e22cc45b91692572035c75f94bd0e191fde212802507660c741a2807d231d1dee45e831b272a190a248c0a115d90cee2ff85fd00f50cc65d886c3176508de0d58e9880ff1ccc0078e63225100ee39592b8804b0ecc012802b0b2e16442ca8e4900fe00ec4158dc3104210941a2910b03fe01ec39a85f30b1a132430880450a324e5411b91cd001e09f469489b284fb071492a84a6846f192427a83b3084a0d143e082751bbe129421d9519046e30ac48f8c28846f08dc61d891f187108de36b861f130a2954485900d118225b402bc84318d900ee012802b0b2e01fc72483b30076015c11981ff0e6e3d8c0f6823710661fdc940877f0f86011413e84912232505a11bc7bd061a09fa03fc0cb0bea186202bc03b004a00ac2cb8e490b220ecc03d87350be6163457480d10686011403e80570f7a3cfa03ec7c11a5100ee012802b0b2e39241d98347068a032c0ff807b00761f04149407b80f601f201dcd29004a17cc01585971c920ecc88585910e6a1634308834701960d140ff84c9272a01148e68519001e00ec02bc8331e5e505a01dc4bf2c5a1a82015c3b31f1a4c8c8f74025876622ec18d831d004a00ec11b83c9005613842cb9109216e034419d877a80570f240128237063a0c6c45d803b117a0ecc7248833061a00ac2c8858d0c32034419d833080570f2401282371c9220cc1869109063a0c6c45d803b117a0ecc99190b700d2034454280450b1a20f47314025916e00ac02787c30f6e165c27687bd1066009457e80570eee034402295fc80571edc3e187bd063a0c6c45b88bd117600ac03385910c32034419d8045079220cc438824b29be01f603f807d001d21c63db87bd10660ecc3bc877504fa0c048d243c9916e013a015c7b70f821f0c3de831d062e0c6418d83b3264621c44198ebf106e00ac85b830701a20114afe87790eee092c5278b05079215f2582c3ed0949293e45e88bb001215f47ba8e5890e31edc3e0805701a6328c149483d895a067421b423780ae0cec18d88bd01a6328c06880cb0e660ecc01d877b046e01a41838287008a143c2c687f50ef91dee2cb84d900d2011452742378e663d5c45e80670b224694264858d0ef6011414140578e6608dc4388f5700ae4aec41e4ae9a57610ca438c8bd0bea17ccaa881ff007520f61d992b1282210cc41e885b2349015e11b83b30e66239c40d8ca300ae208466f834d2d4e321445e831d00562c1430c84d9096e480c3c0886f04c63a140de81890346128a11bca83046e1edc3de83b325621ccc41e8ae90b2e21bc3f98619001e3ce445e85f32aa207fc03d42378f6e1f0c3de83b325621ccc0428871046e496c41e85970c3217cc2f78e7ca4b71ccc4108cdf117a1e14855861895d31edc3de83b325621ccc41e91a50b2e554430c81ff0bea17cc574523b8c3618642f786a0a44b55741ee5087a5c611642544b3d839a1a5459e42858fa61a448f68045210e0a1290dc6971a1548564338865001d482e36b8c3ca40b19cc31f51af9ad6129a8d4ca3f16b61944611519f9192308a8cec3a5076e28fa8c6c3a3208545eea7488e5295145b645a86110c2a138c8b1c0d300d145266998e3f0f7605e49c250d78ce6141c376872303364eea851c8632059412e376891a932f265c4628b8c9def178c932499791aa2ea446790d7169e265c77b83cf21462fcc9b5948b235229c48e38be3203e412c5f0865d228f03ac65d90f59c2a2a3a825c5e3116a19ec8258a7d0dde1c9c0cd864094fb29f4007504b8102) (q (ReplayFast.packedGroup 6 0x6562a5800d16e6304c2488bf50f364dbc60a8bad032a3f5c60e8051183506560068b730a961a145a98bad070a304caa5849117ea00fc33e8c0f0f3619244438ad3145228ac4c38053138e171412f825d19720d6c16982b3087606540dd843d1b422f1c60e8b3111e23fce7cf89188a9712445fa800d16e605246068c13181614042a58bad1b824a345a98a290d2e4b9a2a5d36f182a05246068649181600345b98c1309222fd43cd8501196630747ad854b0d363e843e292d723753d6ea6594151cfb1f14903454b910e23948a0979b001e1bcc7f94491801a05246068c130d261a6434087d1181e04f49038d172376532c41297031eb504f65a993b316e5003600691bb06d204f400691bb282a4dbc2488c1d182e249c4928bdf181e34d4349854a89230eec77988dd0922152e73e867d181504f60069415237647b49038d89027a30743ce84919b863e4a09ec00d237650548f68ef31b12481c60b8927124a2f7c6078e350cfa1242006d7f1001a3b642a5813d29960034bb08ead104a2eb43e68149181a2f7c97c82798d26178c55b88b104f23e3a97ccb531816303c9898f5b93ba3072006c54b1d823e4c3e6800c8a9704f43e68c132efa152c6058f5b1a963b047c94f5b982604f4bbe94cb0a96302c3e68d4b1db20144b82454b96a62fd4a658bad26de305430e85012dee3a3c5058cc31682305c4128ed90a16142209ec7cd07764be41068f290a9601147ad813d0699152e1dd8f29041a1f3497c80410a964e443af88bb23ba20bc60d4f5b841a0eec0228c1b21fa20bcbc58f5b30054f463e68950a7773cd41a2536fa6de306a9d9d54b175a0e145d68b531816091c9d5ce1520e53f1639688131f894e463e692f91e521d6c2a58044a71b129c9bcc4ad05be0c429b7cfd1252a46ea9b5c6cd2f394d663e580f8a68f1bcc00752e793164b3460752dd88760dd47434327864e01ea205c51f267e102a962c5bb0352003a95ac0190e6e3ef2958cd611fb1008609081230136008216dc8a71152176c25c82db0ffd35de7e787811f7a526c6bb51a580320054b7987770eb11bf68d28c4d1ad2348445b8ec10dfa232c5d292ab876e4a7e2129285868a4a063a889048dfb2e1c30e8603298e302445988db1a52345cb998375174a2f045b3803f017e03acadb811f1bae25dc10d86fca34b42548d243e98f660fa4683527da43a0f9292fc19d03360dca92dc681243a1902268c93709a2255292ac31907f548c66628e1ea43b17ec2fc807aa407245448b8b3123df06ac00751d191720cfc30a51c98d220ef406881469af3020c042847a999726c4385936319963e5206ec7d701ba0f5c60e40dd8c063bcc8e480dd1af147263eb800d228946963618c3ea28b30fc3618c4c82df1f043e987cd02de4a5473ec6970c9239f453046f98df2197a530cc5317fa313c5ad8c51176a14045a080eb14c139f630e868902921a5c73e88e513ba370c4808ebf21fa444c2ca87250d96231ca614e7d918e187460e9145298505be34486970e161f341dd8649069e0c5c3ce8e7d241e09a40b791a49cfb1f0430e87cd0d121e740a487d30f0e192469b843b252a5d64a7b9145121629544c28a252d0a231cb41416f8c3a124418b87c102921f4c3e6878713620eec9178d110876037c0d3847b02124a5404280a10e120d1c73e87250b8646b40b791458dae45120b7cc6302de560a8d6c61d1b9a188ca7b8d30a34b1f4c30e8bfb1756302434b89ff09230c5c1dd842527d20d1413a8269094a1244688479d8fa6463c37886f32f5a1e728c7c8e511fa1a5c9118e591232423443985b31d7e45ae8898724a253300c4988bdca2371804a11510987aa433c872c46f08da003a867c3d512324bb4380800ea16f2e3cb378b92a1671a249a486151ab20326064807aa0b719448598622a09345aca36501198c62fcc5e08b87199e2f6a7fec317074a479c04081a7048a48ba095d1df062e52ac7fe91e702560284aab920f2be213843ad4ffd8e5635d43ac859723b920ee476883a913f1a1446b867727ea1ecc0a483170e92582492990e523ce01ec10787530c5e18d4264889f200240442308ffca02348bc99684aaa00352f40e84ffd862e11549b9845d0ae615949a088f921fa40027abcecb250e1ffa79fc46508c601e274cc8b524bd39f6249935a9cc717d42f9807b117232f62738cbc9c53066c0c44d1f8e6e08f47bf877e949f1cd428d877b8c7e1bac334c643270a18fa14ed3dd18562d8c32d8c0480bf19a4324872b00be34bc3d897df00d22bf402f87b10cd217d42f985ef149e01ec6158b63040e196c6ba84e71809017e3348e2916c6017c2fa85f30bde01ec8678207180a1ed4824405f9c522d8c39586690c9235346028afd219e4d243bd8067041e22dc14e805f0c2e1d6c3ae94d701963a6202fce2916c619243348d4d180a433c14e877b116e19bc57e9349041e019c39584e11cc6324430a82bd05860b248ee80cb00be01ec28381ed047e08cc1e78d1f020d398e33484e11c522d8c3248d4d180a433c14e877b0cde2bf49a4820f0e561edc7ab429d8c9219a43bd88b715fa4d2410780670e5623cc47a910d1ffa1bec14e87589c531cac33486491cc61ed43db93dd0bde1dec57e88b72692019c1078f3f11e623d47fe829d89c20a740658e2920b60d241e781732461) (ReplayFast.packedGroup 6 0x305c08b924b2995045e60c800701c2305c3dc8d0b1bba045c69491bb0e562094258c4b11d12142624d890489631cac3dc88250eb2345c6948ed924a2352c005886721ee35da08bcc19000e038460b91c71a1619246ee87b9022e339c6a5921b23761cac4128759036a47b4132850909ea192a0dac72b0f7220943ac921b0016352c6738ddd078e35dc11f8211058a241208bc00701c2305c60c8ddd1a161ee408b91bb0e5620947448e550eb20afc138830e822f306400380e1097e305a070c007110e038408b8c1d1f26306c47284b1036a26c466a91ba89634a2c7c584098de24d1a0dac88701c23e4c60c8bc708121a5c5a98649000e045c60e8bdf18360b4c605800b17ea0024606936f182a2a2458d8ad3175a1424bad95552fee5e7427c89bf138a1b2c4c98a2f12fe262c72c883f238a06d45c8840129760f74147828b1f5906d660c936f182a045c60e8009181a03845ef8c1b081219244438f930d2e2d4c00382d318165e743658e59107e471436c8ee900162fd44728a8916362b4c2bd88fd16e6201c01f87eb02420a3c146828b036a3bc44a944099832001c44380e1022e30747c98bdf18360b4c605800b17ea236446e8d070f820dd48dd8b730a8636245a996f7175a00fc4eb42d391ca4c3433e86ed0cca442497c8d46848f1cac7ec88db078e401c9b68eed0a32526a0cac21b1aed0546395921d0bf25cf434090510a2a21dcbfe413d874a526208bc0e1124e2f7a070cc19000e4dbc60a80e1183a210c08b8c0b027a1ecc0a88d291a2e532c84a8cd5181a547c24841519832001c09e87b322a229544c28c19000e04f43d981171816038460e8151299642546838d17181a19245d68ee9151d054660c8007027a1ecc694413d822e302c60c936f182a038460e8843000e2a2458d8ad3282a30448dd89b1076e109403e8d291a6a2f1c97f8b730f0e19245fa8925181e377c34b8c0d16a61b5c01f813d1216295452989f1130a28bc6f486df0c46486467180e5051e0a34660413d88764deca8f41179832038460e81172376453452541179832038460e80070f66352c52540e1813a001c0068c18813b50546e191ba801b1ecc69489752995001e60c936f0292304c606800d032a091c1698c0f000e027460e80e10d021a6409e8d1708c21f2c9d9941481c334d446c87cb237502761698c0f032a3b4a003cc1918260524606800d032a305c9b78a43048e0b4c60795b3000e2fd45b98795182a2a2458d8ad311b623743ee86490e7e02747168cab27d6422408b84ff09f6086caa5895f113e2d4c5c8803f072203844f08151080e037c382910e880f0e44090811f0366424a0a8c97912fa28bc50491c51e0103864ae89330366038405c81510242255c4bb409d983206540068c130292303460b936f1486091c1698c0f2b66001c46d87dd0e7e23743248bf516e61e5460a8a8916362b4c5118a291456264c517897f130e262c02989c7238a4b34605895f16a600fc7fd823b0b8a3c0425889e113ce26bc4b788cd0722152c7dd809d023e048405c832d0366393412e409d869e2a2458d80df013a25c45e383df0812101c02a4fbb921240fc001454b96e6304c58d8ad3175a558c65c80e712122572003cbf516e61e549b78c1515122b4c1ba83c3076e0eac5a997ff2d422e445d6954b007e08ec63e84fb144628a45158a2f130e014c4e391c504ba0d6c78081f301c6001a169cc13001a2dcc0ca8c170f2a4dbc0a48c0d182a0b4c60e8c1b0a9646ec66a8d2117ea3eec46e8d3d06ea2eb4a8f8c7d198a5a4a7ddcc130c923eec33e8a291816262c913454b876e152c34988dc8a970b4c60e8149181a453460586d7032a305c609936f182a2fd470b95a916a50b4e609800d16e6065460b879526de30548998b5305a6532ca0a83b71a6a453455b86491f76302c5fa8a291b8214044c58bbf0c4a118490f42d391ca370c6b491ba848f30640ca8c17001a2dcc609936f182a2f7c2a58bad2a9631f41bf8a2b138e0b4c1ab8ccf183a10ec5e388f11f263c0c123854323763354a65454b983206545ef92d70a963e4a9d9c8e52723246448b96b5262716fc25e454b832a0034b7c8c1b11ca4be49c591bb2626152a9c5d6f9074a481c47e967d24a61d443ee5313981600345b98b53072e304c0ca8c170f2a4dbc5218149181a30545448b1b23762e446908bf5007e045c2808e172dee258c36a8a23145228ac11d8a2f130e262c02985330c4a3834072888d1ece12cc72652f991ca3c0c33e86ed08e6237472c836525cf337432252d7832a5e627ddc6930cfa045a2a5ccd5178d0b4e5b98bad2a9658620cacc1b032a335c1698d35032a152a66bcd890a950b4e0ca82d30a97426c8dd42d397be00345b98bad06fe304caa582d318160524606936f13622f1caaa89bd138229549dc8c1d2d32124636b890a85a706540068b7318264dbc60a88dd11b20dd43c387c5282a46ec02883a513620edc60e8bad2a962f1c7eb8cc51f7506560068149181a304c2a586850cfa303c0ca8f5b00a2307436784911986295c1699705206e0eac8dd9609062e494c0ee8cd68923152c33e81951eb6014460e800d16e612445fa868518261e6c9b78c151be6086cb828f5b206e345c1d591bb062e10949c589052002228425642d3a6de5a6460e890b08765c1491790372375))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x26e469481171f2a4d8a08bc72b0f66045c683805d13721a6c9ac842d1ae118165b68b6f16ee1b3459945a980ba26c40c9888701c216a494a860511ca4ecc6e18a171efa396437ec1ab097918164d88c4d0dfa27acbbe8cca8b5301740a48193110e4a5490387870f9623347ca8dcc80bb26c40c9888701c2233494a82d9116622dcbed805d170e30bc63586fd1eee2fcc5b382fb072e16a4631975d0f2a0e94b3e9253181207bc5a0803f19a609822d4cbf3072e038432881930f66002c9038c091782407c01f80eb1976270c4e28c8712fe161e303811e80bb064c443805d0b0e1ecc69497b08b0f064c94a805d184e210c4d88bc905b222cc45b97db110e161c5d7844d22ca0dd4bd8929f11b5161e02e8193240e16a465a405d85b222cc45b97db252a23344d88193110e01743c387b30f96161c36b85a90fee2374324869727ea18148f380df235a5654ad1950711431404659460585b21fdc46e869700ba16a42c386d70f961ecc45988b72fb623340c988870c091fde02e85a90b0e1b5c3e587b305b222cc45b97db119a064c44383a5077a18166c2937523c516a616c88b72555161e94a819300ba1ecc3e582d9116e5c540708bf9186e30d43268501168228a44c58625124e2f8c21295a90a963cf202ed71503265ce446c8d2911b61a4c02e86d7124e2f8a02ec193124e017216cc8fd120210b46af419381c2231c46188cb032631b45cf8c5318de26c45ea82d9188e5c544668c39252a31c42c38c290dae16a4b9c920716c22eec328979d1a522fb22d4cc290f0e1ecc3e597b32869161e4668c71252a26c46a5914d0cfa1e1c3d987cd1b123174b6894f7170248c45dd45458e9239da16cc0e11196064c5cf8c6f118e314cb8a81b58d8630e20c9c1b501c2231c8dd941514e2064c68e4279884a260c41688a11eca3d1a0c9c0e1118e50548dd88c318aa26c45e78a7118661c2c67392fb189e2394473836918b23b7c00e8bfd0c263b846118d7f19ae064c661914d13865fea0dac0e1118606d463994cb01261f1413c82d91d5a2adc2f1869323aa3e3a16cc0e12996230c63987c51a520b62275c0eb20e60e141128f5085b30b645df80e1189609e4a6588c318e6024c0a48c3d18c22fc4bb783691d5a2d947a28b85185a0894258c0eb1ea241ca16cc0e12996230c73e8c7284f3038460394cb118631cc0498c610f8a3d6c5df89b916ca0114bfa8b85007e1e6c6e08385185a352c87d951704f2270cba48cb9166223c421d8ff284f308946a18cc304be387c178883f2f221bfc48a88f12d0106d607088c31196209416c8ba10f8a06d42d488b30eb2236446d97370d2e3a2472a83c30c0906d607088c311962e84b9f87c5104a2d240da8ead096213ac8f68b8904f203844658b49172619444618ba1172e23f47cc88e51aba45147238b8c89d7209407088c311962e845a481b509623ab43e280430a8a13ac755875711661cc47f845458f8a178c3498f8e89d706d407088cb11862e847568b930ca25cfc3e28825172e3e6447e88b30eb21f1441288d90a8a22c446d837516d212c45cd8ead17260afc2d4980511ca23ac68b8ba517162e242268e0b1c2a32e2258c7c50e563fe47c48d0b0016151429d8e89114e1e043fb82bf234a08420dac0e11196230c5d0973f172a5c5c2d485870b5212c43e288db11b2209445987570eb223ac4828e651e3213ac0da84b704ca192a258c7c511b6236441288b30961290e39882108b0f232c5cd866711862e843e28fd1104a22cc47288eb0eb2236446d96c1174a2e2c2c38b8d14862da48f6827117123a246a591391725290e46188cb17421f1446c88250eb209343cd8ee11726352c74488899caa181615f830e8b0f236c1ba8d171db22e245b4844d044a32e43cd8cc685b3209407088c325f622cc5a289e11706290c3c387b10f8e36fc16c43db998a32e216cc0e11186239c63388e518ea317c42688e9187630147708c2b11d62f5c45a8bef088645ec38583db12161b2c16c867f1fbe18fc5de840389ea4a6a16cc6dd0db61b2c22180e1118621346028ee118562bcc5548b3b16c622241cb803f05b24fac6fc90890b0e13d470789790806191a16cca291456261c302859f051a088c17982d88c0b28ac0298a2912fe00fc1cb84f509f6191c06f811f024202ec2458e4d04bd161e36e86cb109a4fac6fc908909ea383c32381550176037c04f43db888603844618c5f109a30147708c2b15e62aa459d8a5514a625ec4e08a25132626b4b438df31bf2086c27a84fb09fe025c5b18889072e00fc1ed86cb0dba191c726840381be372a1edc397007e02f49f586051c9a161c0aa840305160f6a302c1b10c0a048a521c82525f622ccbef89e1168a36fc4d7917a93c32d1441290fb0f8a2364bef89af1d12395418749d58e5639024acc15507bd113e18d831d00f510364aa844f12b2275420683df02a627824f3c80d05161faa4f0c95312b23ed44ae89d5051a10341ee48cd9ae210b46af89dc8a970e7c94240e1800e233c0b494b10a962f7c466882501c125be066896e935f601448285e121f923362a588cd183a001c4ee94b092df0e8c1a348cd800e248c5ef454b800e52c48938dbf000e52c44678169104a305c6b488e50a951b7e063807a8a97247c60e411790623342070c92d182d001e60c800701c2) (ReplayFast.packedGroup 6 0x347202ec00d01c2231c0c994152376017416984ff001230cc47289b1110e0d3c50b85ed18824c343768f7d1cb117b636180e085a7002461982d31a2913fe00691bb252a505205dcfdd1fce3a74007405d813a003607088cb00ba532c00684ff0b0e02ec5cb45878cfa4be42f640bb80ba038446580bb09ff13fc0c980e1119601745d28587124a2e5a2c3ca2b001a01740c9888701c2232c6a5867d0f0e1ecc3e688dd173640c4adc892707562e3227fc0e1119601745d2800d2996064c4e38927124a2e345cb8ec119aa352c33e8b6917161ecc46e8d3d17360dd47e18b88801b0384465805d001a2e5c05d80e1119601740068b9710be064a006c0e1119601742c38b69172600345a4865114ea2c1ca658193110e3f4427f800911ca2e546b48b8d072e1af436586d90daa396448c883b0f0e1ecc3e58b9b28925c5c2808a29145600fc3fb483b85da03844658b6916922e341cb8b930ca229d45838193110e236c46c83c70d26498c239971710ee2a4401f8b9b289214045148a2b0fef261c4c580530a66189470684cd2f551af602e80e11196532c27f88e51ad22e342c38fd119aa2e2c5c9800d169219440c988872f3a2e2435e88db11b21a4c8ca8b9b0e5635dc11f83611dda484c7ec46bd81c2232c02e8b93001a2d243288193110e1fda27fc05d29963f4466a80e111962e4c5d286bd01c2232c02e8b93001a2d24328858716d2532c66a8b8b174a181c5c48193110e13fc3fbc7b30f9651c227fc0e1119601745d281931a2e13fa303c0eb070a382c70a8fbe8b0f0384465805d172600345a486512996064c44397f11fa22e242c38cd51716181c5d2902f089a292c35ec6cb0dae1af45ca460780ba038446594cb0b0e33545c597f117121f347e88b93001a2d243288193110e239446c8ed71d821a4c1ba8b8d142e5c5cbce843d0d96391472c891909ea3df43258ce10e560994674875b002e12ec733458781c2232c02e8193172e24945d280bb80121b0c5ca400d80ba0384465800d2efa2da2006c0e1119601740c9800d17125be45cb885f01c2232c02e800d171201d4a6596f91f922e5c0c9888700123e647d087b317363f448ca400d849a0384465805d2996064c1a790212e2e1eb405d8ba5001223942c38b9b0e561ecc6bb800d048e079c88d4587919600245ca88e5172614049468a29131642dc96686cb172e396448c8cf5107e4b7205dc19300ba03844658b9320425c5c3d6888701762e6c0a490311dc22e5205dc0e1119601740c987b3017513fe4938b8c82732e344948b968177249c4928b8d2e662e5a02ec05d0326221c09c946f1a4202ea09cc0bb0f9634a205dc4ff0af6038402e8b8509fe1cac6038139185a193405d83370326481c46d89b91a522efc9b6837516ca2fc427a80eb1d1e00fc5058a0f190e26042c344ff80ba04e461680bb180e31849038bbf13722d940228dc12fea2e1209ec72b0776083437d828705861fda09cc05d027202ec0c988871a9651ba09ccd29017701740708c070326221c3c387b30f9a31845c2813916ca220c54480bb076e453446e8c4b113e173c5df8225027a31f441d8c68827b0e1401f8667145228ac4bf898700a6271c7fd825f06ae181c178843b1f52048a05dc05d0f9a2e143d98c610f0e2fc409e899d19ee01743c380e10f6631843e68b8517e204f44d2897f133a329c5b28397151200fc3338b3f155a064c4438ab7074a0c5c3a4960927ea01ec90e91e7095e22fc06f88ed023e048463495f3017606c465584ff1c992ade02e8b8503262efcba48c7d044a387c1ab831918d220fc21d8e5d0b9a487209ecb65072e00fc0c9894d1c1a07bc10d8225027a2efa544c1490326221c72887069107038402e8c0702722d9433387cd170a1ecc63087870326221c6168dc10a022efc1d283170e924fd48f38ffd01be042431280ad141622fc6619445128e23b455f413980ba1ecc0a481178a861c1a02ec05d022e389409c4117a40e017469497f9022e236a3fbc20d2285109e28d8426822f0eec1ba805d0272352c4d88193110e5c5494a88d90c921a0408b872b2e9e16a4a959727126244a44208b4f17522a045658b1317862dbc5f197510b9e00fc1128a23145608ec51789c709fe1b1c4f391c506ae25549f8411780ba04e446c8681066e48746a58193110e045c1998745117d045e02e81391a961d6441790fd022e24023a2c8e529b10cde00c87312e7904e64d88193110e1e1c3d987cd02724fd41ba83b7074a4a5419b45a9a1823314a6241398f661f3409c83a5252a0edc1ba87871362064c4438337919a35cc80f947f124e064c07088c717d63fac5b783db2ea104e602e914b027222cc3a288fc8273017490e8139117e0cdc6ec971306990cde3a8833711fd04e645b929f022f23943fb405d8272045c483805d0326221ca6c8317074a109468b93e91a7a3b041a287b30f96081c8e9869a8273064c44385a9077a2a242128d290f9a237444188ff116e45a4ada8139041e4de47bc4a89822e241c02e87f78326221ca6c45a9822e241c02e8193110e53642d4805d2826045c48389b10326221c84a92951f2a1fdc0788b5917662f342268a4b9a62382a3fbc925032516a608b805d03262494610411780ba038408b8c2f184200243618c1e822f16a43d992070b521ecc02e89b12e2a)) (q (ReplayFast.packedGroup 6 0x6142148271001201441f88b0106aa30665c58c1591922f3a1aacb5311920d525a9cb93172e3e645c6979d16910fc61f890e712290fc620483f11d612d169d2840919f52c4635394ba956f245c0d58e589523003c25e886b12292a2678e8f3081ff06ac48b403981fe00e2530c9291885292e22694b293c3309436b8c348a1343146194271904a29a43e288d913c2292c3e288250eb2236c13885091105278652587c5104a1d6415f87570d1224144f088db04e2126c108980500324ff2525c8250f8a227446c8e8913a31a2400649b3974a2d245c68b9517162e4c5c4889f8dae5e7244ec82514d1222617582dd1151220e74488890eb119a634087bf0a2a41bc2df866887f723c4588417f8632106c475911507f6028c0bf89d090bf0a443768a9f0eea191241dc06524811fde4648b688f3b2464232800e84af17dc12b46db810242f235ec7c72fc917b618b836d1b26066c800454b862e11841b5854b0812246c4348e85038a12ac44e87248a97118442b8317060a5a7c2669055094a1bb438d8719030a540c679811515da483a296d79b081913fe1828463095513de9898916899b0c149f1440da44642a427f419388c2239468290a9122e1bc4170800e82d3073434a872881af48bc8cc8d10818f22d4481409d862e511a02fd2a90ef901761dc8cc8801b003407088c300ba017c0048d9680bf003407088c300ba31240c9892518e9017600680e1118655844658ba100ba26c45eb405d83260384461800d11962e84ab08169119a31d402e8c671086027402f89cd1462279c4938bef084a35a445980c7100e357c3f481770819031e3ab92810eb9017e0c980e1118600344658ba12ac205a44668c750ca2035c512800d01c2230c02e8c6711962e84ab08169119a31d40c98887105e357c41890fd00be08345c184cd018e249c62f8bef18fa072c5de8d932cee37c2266c43b088611345f78bbd0396364a063c0e1118600344658ba102d2083410387512ac2357c41790fd013a064c4668c7500ba319c4218887124e5c544808bef187622d40e584cd14a6242c36586d7185626cc93a80c7010a3f3c9f490f6899b0034ab081691abe05dc403819301c2230c4658ba1119a31d402e8c671086264c51789e70fd2103600680e11186017463388cb174255840b488cd18ea2bcc5548b3b17de425461d855f0aba103202fc00d01c2230c0b480d7013a1d6c4e085ed0f6a30144658ba11c922e0cab0854b0f0e357c0bb882f21fa20c44f8897b119a31d43858af315522cec0c9892712022fbc45b949f20ea58148ee80b5177a2d8c02f83751f7e0d5c2298221043a00fc07181230182263c4ae893309ee171c266852c8bdb0384461800d02d255844658ba10a9620bc87e88cd18ea064c62f892712022fbc45b907523ba2ef41ba83b319722e0a06bc0e1118600344658ba12ac205a44668c75116635a45f7892703250276006956102d20274459874b11f9027607088c3001a05a4ab088cb174217b40c988cd18ea0174633884315e62aa459d80d7187602744e68a3114aa279c8e289271216194436d8d5f02ee10322f6c8cd18ea110c2268bef177a36fc2128317073e1d541a2409d8bda270400680e11186558404e819311962e840b488cd18ea01746338843110e1af45f784251ad2241445b8807105e357c3a78755068a58143f4907503960dd41d98b6314662ef45c18a5706ae32ec65c890b043630ac62f86cb1f9e49d235ec19301c2230c00688cb174255840b488cd124e31d22f6c00d01c2230c06b8c3b138217b4ab0819311962e840b488cd18ea19464938dbf17dd152e4668c75088611345f78bbd084a0c5c2a545ed801a0384461805d18ce157c2b0809d0326232c5d0956102d2233463a8af315522cec417875521fa249c5f78d6920ea22dc5de83452c0a11341ba83b316c63efc1ab8b8308a6038c64b40d7801a558407088c311962e84b8a8168813b038446188cb001a2e84ab0842b02d220c4482405d81c2230c00688cb17424a54ab0400d801a50548dd9295001a0384463809d17ce064c02e892718b1017600680e1118e314404e8be700ba2ff48dd94150326002406b8d1c86ab3e8c51f40d79de62dec4d88bcf2cfa002c5da8c4f1d6e333a05ec42d2d8d027607088c7001a027462c800d01c2231c8dd805d17fa064c69a86932859017600680e1118e46eca0a89b1179e064c443852900ba4a6432680bd17ce0edc21285ed18b224941aa8c4118661b5c6948d352b5205bc5ad8b7b0fba181c5da831727d24dec1a2845d268212b48b980d7120a005457645ed801a038446380bd013a2f9a05ec00d2376505494a800d237603844638193124e31644988c410a865054472805d25321934294888718a202f453092071b121e749c540bd801a03844638193124e3164a0a8931188217b43658e59107e239448c80091866017494c86d50db246ec47e88070a862d6c32689b1179e15ec1a98b7b211a00fc1cb8bb51bce26fc4e28a2f12fe279c3f591c5017a0a34c0645ed801a46ec2a1941511ca038402e92990c9a14a44d88193110e231c8ce88dd11b605bc3ee809d23524a2c204918e89ff1bc4007405d801a46ec0c980e1118e017462c84ff229a50b227fc00d01c2231c02e8c5903260b4e4938be680bb003407088c7282a002402e8bb525f2) (ReplayFast.packedGroup 6 0x9e44648b5b18463b7c8e7427996922e4cb6091ce81af0d5402883ab02721f4c138842504f22412028c3551b96035c028835d1b1219dc33e970486bb0d5406b901d00a2372c09c87d10f7209c476a8677213e434408181051b1633cc5f38c411252316217bc97b0241035e8e3827106ba035c5e78a8906aa372c5e38fb1169a04e43dc8bd1179226ac3c38d8925f61a2447288e71f2a2f6c9ed91ce81af00341ae89ab04e2035c524835d01ae04e43dc82712b4e09c409c87d30f720d7406b8cd106aa3ec43e887870a022ccc472979b12020ffc5a28bf51522166c4348f31122e1b2c21d8c131b76282c5078a09198626044a78b2f15aa325c5cc8b7b17ce310401f839112c606e43638535091a172c17982f73019325e280876911922da453a8b8d172e00fc1cb81b91bd2048c090809b1b09304e32d8ad497eb2394bcd8b450a022adc239883f19f61b2c73791cf0ca62d625a2d14115362d12599c27102721ee41ae80d719a20d547d88787275a1b5c9148ad5239e3b7c46496c095ab2d6c4f0c8c91691035e1aa8fb1135604e43dc87d30f0e09c41d28d8925f62b54324868911ca035c7ca821b2e1a594c4d9c501220a36ea1aec3551b9604e43e8827117ea2f7466b8d8925f61a244728bfb125230221aacb33136604e43e9827106ba1ee48e3878706aa33d2302cb770dae2e1a1aac9b302721f4c13887d1008e0d54599835d22f226ac5248b33136604e43e982710fa2011c1aa835d22f2181436586d72cfe4eb24d9cb3313c20d546e581390fa21f4c1388c1117ea2dcc5d68bdf1826302c71289b29827140494d91c7178d2cce1aa8a619f5600324f0c3551b9604e43dc8c131f56372c09c87b918261f441388c4f06aa1f4c023835d22f2566a1aec3550bde35fa1aacdcb135604e43e887b916660d545ff8bb718262d7497d8cc511ca2fa4631835d184a278432d8e4686bb0d5409c87b91666372c60992fb11ca318c6628be90cee23746b98a6086ab2ccc09c87b9001a4bec4728cc5192e2ea41ae8354992f2ccc0068cc502721ee497d88e511ce26c43e887d30f0e325c7fa8b7118125d4c6004c979666003497d88e51362331480f81390f7209c43e887d30f0e325c8f18cf51e8a14047228b4725362d32662c1390fa209c421292f0992f04e43dc8b33001a4bec47388e513621f4c3c38677198a2374891901f06ea35cc27a8d1d20225f0c65c8c969667373409c87b92b3600346e68935027237343e987f702721f446e68b3302721f443dc91fb1baa2d246e08b929bab23246e6cdcb02721f443dc87d304e22dec5fe8c4f18222ed45ad91fb1b82308a6e5c6030019365e1b6836b1b2e3d4a6e4c10905d6365e00a82449b17425c8cb9273219536160748e4c9aff1a4471288dd0c0a1b2c67681290c2935ce09c87d104e23c4c84b4d1d9386330c9468dc9192e57e267acbe118462ebc5ba8c251792333c4e188c919862e4c70f92fb11ca239cb734cc59f5604e43e887b923f5181609c87b90fa61e1c138860500a233145cc8b7b176a2f9c6278c59071648a46284cc582721ee4acd860500a2331446481390fa62e945b48b89171a111cbf78cb8998b04e43dc860500a21f4c3c389c3198623245d295b9245249a2302c1390fa209c466b91c702721ee43e982710c0a2dec5e78c23176a2f9ca988c4e8c0b331409c87b904e2569c49a827102721f4c3dc87d1008e26ac302800d0d22471c67a8501251a1fda524ca49172933d66618a571456271c514898b0a022c7431490c101be050c914898313ba407c9d688c924d2242a66bcbfd166723245c749b391922e424d5c1390f7259140a4460582721f4c1e3860511b9224e4808dd50c29181609c87d10f721f4c13886490c0a471c4d5889317b926ae51f893519a226acad38dc123c62ccc5b646058c9209c434491c7147e24d451f8c1911922d4a1aad159176504e6138835511ca23a447588d90c92003433b86890d2218146ae91ed06d2335c7ca8a3f119204e2302c35511d2239446c800d0cee1a247ca86910c92236c47589b3074a0edcb298605256e2d62302cd1519ea181268acbdb16ce3c545f94cf5a3fa5c1c3038d8a93670d5447488e511b2003433b86891f2a1a4432488db11d609c44d983ab19ae33d44648b7b179e308c5da860716b533d65b48b9317122e2c3038b4899af23949d649b386aa2364006868911ca09c44d98cd718b126ce4d98cf391924eba66bc8e519a723245d24cd1a33e2e4a665c44d197533265dc8bd316fe181c5af435586aa0032663c08301022212655d141168a5e6c54d435591b223f44c1890108524bec138868919560d52662c8c917252b664648b8c951323245c5435586aa4bec46d88fd1306240421488d90d220f1c1a786890d1a19dcb22882d04e233147d18c2318b22b645fe979b061e2a242f2883f10c6184c8e78c4e998b59146628b4716ee2de45c38b7116ea1b34bcd830f1512179441f88630c26473c5be4cc5ac8a4bec4648ba517262e5c7cc8b49171e5e6c3d3830f1512179441f8863239e2e6a655c139119226ca64bc92916dd26ce620892917cd02ce059807a86ab23644e8835487e31a340064355801a23f44c189010852471c8f6835511b21924b9b92fb04e2591488e89b31f2a232451f435591b21924b9b92fb238e47b447e89831202))) (q (q (ReplayFast.packedGroup 6 0x7ae476887510e60c540f585739a2e51ba0f5c8d71b2e246203ac1d500ea0044476881f0e5a3b7c45f9061064601ec0f588730fea149458a41eb91da07ac48b8573273d293640980111036075469e946e948b11cc48b407580ea1f2c34684e7008643fc835431dab1a2fc20eac1d51a46206c18e89a398c223ce5df887d970a1d466168b651b82301a37bd5752ad2188c6dd80eb16a10c7688680cf0d2223643a7861a802323b4008910d103a204c7b985fd0546003453f86891a460f1c0e48ef0854723b47f384731b9d004640f82a3117a0c6c00890b300190046151831b063a01ec45e910d0022034c6e240119036004438346df9e8a2d3c5b7838517511aee5e68bb317ca2d64bce8c208d6b23b42fe846f08da373a151c2a3221a207440986b50f961d4483d88d7076e1aec778818503060d2a35dc81b102651ba35ac81b1026236c1db85ff28dd1aae10381ec8bff274446c45fd91da246448b8875081111de5f48be1169e2dbc5d492e117b90d3679c8f5500f50a8e886881d001a034c1518efd076e4c8c45e834d07d71d5430c42a39036095e409946c83ab19dc2f78f2f1fd106fe32d979c835b31dc5ec8bbf185a2e143038b6482c712b478a84a68023002440d881300224a920afc83f04364efa008c81b0012204c00894168217058c03d40d9a3be1b7c1a3403d8ea207b2008c81f11e644343968011002a005c2ff81630d7655f485986e30dd205243d98f5e8023207c479872d002201ec2fe8de30aee3c3c85981490f660864522401182ca0024886881d007a004418d820723ba0ef41db83a508ee03640a480d320f10366103831b11e61cb445f87b31a3e095c2f882a32ebe042c4d181bf035900f640f816511e6443440e872d10fa057c83c81490f661bdc45f86b5007a21bc98b8fce8023443439680d90be217dc0a487b305461ae42ba87f507d6396c68781d50d2607740088d75037e53ca151c8f30dd21b94355803d807a0a8c52240d9903e23cc88686bf0d7655f494187f50dc6003c0ea81492cb2036483c41d5803208f452640d9a21a060cabe881d10260364835868927010596776816503a93bb6004881b1026505a0b2d10d02ca23cc2f886bf0aee397672e8327864a0c9a4d1c00f10de268a050ceed264610841b58857093e0b749968409081a4d7c50f826312364f1445988b511da5ad474296b701420d22776c36b094a0b741a2826326812abe30e870b0d9a3bb4a154a858e662abc54248ff884a01fc47f4f4791760dbc0f491e69e3303349f44f1585be4d02789c4dd09913c0639587b700fe43c24ecc0250df5203ebb693988253003409486998d222362094c80f18e204a44ec8699237e1f743a789dd18dd3bc639187290de2179a407cfab17da3ba45cf8fb117761a4434c89d9120e51b489e878718ba2e043ee838b1fa23192094c691101e1a4446e8c6f237e2e047d88bbb0d221a6460189d918ba3bc44e18cc3251a13d4a178c290bde411c09486429de35b4466a89fa9ddb002461c4ee9877a3372087c0d1077a1a440238ea91c6247240cd8ee91c4a043c8bc831d09d2442cb9683489dd347241de86911c62066c83393c3021d2bc60688af09dbf23d47094ed587865d92769c8f1246611ac48c8df70de61bc47424eb1aca2052234cceb1173e1a644dd4eb1a04214e2250c8eb094127664ec8e4f9f6200324ecc9d914c2091c6298e4f077a5c8a727ccdd001926e63d98fa1048f341cbbe87b30e56408434889b9048e3f2c6bb4cdd8d22237207bc0f72689276634289bb173e1a14683853890e3006428d936c8c7b0ec407e863d117a276490e463d87621a147ef8c8d0a3a18f40d5887111765f2a31ece4f0c7921c63428c8d0a3a3f7c0d597cb19ba0c8419188708c7b4e5431e8dda9d5b06acab74eab81a244da74ec68d11b93a263e983c122c20c343468285010a5e4273fc00d1baa20cc00492a528da1a2412983c101b6238a6f8c8bb1cfe37c23b7cdd50012545a23ed2150f050c4e189808505c21dbc23e4e2195aa2d2c5c4838d175136ce5d99331175d29ae3488669878a44ea1a8c66906a1085e3e083af1d8e388493b804514d636cc15f82169cfb1dfc13588ae9ccf067c2534e559baa002495246f98856235c37c45cb8636172a728c95f1c830144a6c4e2d97e624c46264df9875e44ea6eacdd5001937c639a873700f532261dd8c889bbf146c7a54dd59baa3a426ecc187058a0d0c2174dd591d22a9e0ea913512021a4496f8aa7209d37361e290649b17309c5af93ab2d9915c648c83530ae211bc007441f92622f8a054c31f08d6394c48b85bf2d6a21fc95f82e703220ff420f80a902e1092617482489b0b1bb448a4d7f838a1bbc3914d73971a249c5cf4d1d9d7233ca67eccf319eb06743914cf38e4620ec0e74ce18a4233162d7871e992f24c40da4c13862a14747004bf5a43a1f0492c8ce08bf717ec90e88b521523c0c33e86ed25e648d49734b458bde0032599d3870e452b56aa3972f171926ae8c8800c929f19dc00645cb862e0c749ca805e86bb157c96d4355985224c461042718e6644644368e81035612f450b8cfd0b76380209cc0510d1242bc46e40d7a9b22a0c63289251889014613881390f72035cad389ab06aa014469e800d0cee1a241bb8f9502722a0c1388fab01ae1f4466b87b90f0e) (ReplayFast.packedGroup 6 0x30662658c190be613b4032859321dd306601f8afd0c2a43bc05a85c31fde047a60ac6891a6a17bc8e58afd21de2f6e2c98f9097a7161c6e58bc7179a1a246838c18979b405c5e690af179a2f6447288fd1202419c5e18dc308522e2c6af8c1497a31a347d24bcb83ba0842544c44f117d23be1cb803f0e56350c6438fd31bf5161e0068a8917a243045b6858717a643341d59037179a2aec5ea8bcb169a34fc4778bc497a7161c5e98fb1204a42cc5ed50c5854617f2812cbd315121a2484d8bd5124e2f0a521c10321a117a6273976b0bd210fc3af806714852f4e5e190671799161e8128bd521822db48658bc3174e0dfc2c38bd10f2a08945448d23178a043c5a6803f1c1a267467b8c7d218a2f4a865c587076e29fc5448587076e2aec5e28fab169a40945ea90c116da2f445e690cb0cee23be5e490af25a223ba865cd350b0f40945ea858717b6432c4928bcca1972f448608b6d174e40945ea858717b6249c5e18fab169a2a243448d23178a37045e4909f1afe434495690968b0f43045b68ba717160de45e8902517aa1e545448d23178a161c5e48501218a2f4c4208e8717b210ec8188f52a18b3f445ec4587a18a3eac8128bc317aa2a244988bd90b0e2f32862ca891a462f148608b6d174e2e2c1bc902517aa2f441128b4d1b822f2433b909f22ea43440f580df17a63adc1ad4fc18d223f02860d0c107822f0c54487cd20ce3cec5e650c19dae2a2285ed3a12d96477c85bc72f00f542ce5ec909591ca04e2833c931202d2a2684a8bcd204a2a225e7c4cb213d2a265e78a8917aa24c45ec9067178542565448bcf21662f62544d0251511408630a8611120223f40c382c9263d2a265ed800d212a2f348108689179e34d45445095a12a2f6a810d021178542ce81888c9252a2e2a80bd01717b12f2e7d58bc702921b0c5e550af924a2f6a84ac92517a9424e34888dea11b40845ed5089920a061cad7906f8bce020c2d89598a0cf370c5445065839a0ea4255503191ca40c46b4906520ce2f5a832c8e51ad22f3c8999064a0cf23045e75031a0ce2f5c8379030a0f7179c6de506fa0ce2f5c4729376a0cf23940289067179e233469089dd1202357c41781851de21a24bba8b8aa0cf014439f88e5027e150c832c139118e2f1a830c44f0695400e186846110ae01e43b1819b269901e623083a7094900de18685e30faa00dc45889832cea072c2df900309520bb403c5051936a413e412937ea093568481fd2d9040e05c26d6c6ef01f636b2818c8c5171532ae4728caaa057102448c502580a22f62810c48117b24a44493901780a22f52808d11911da528c7568e80a00f1cd439b95569feb44346484fc39166033c6af875709d213847e180689fe722d44598afd192120f645b88b3040220f27f8c8b50cea353274dc93b126e25849f88e9a8ef722d445985150cf61dea7e5c96d2ada49ec1b94fc98c2a033c2fa8d5f26923f0e10280c49f7700e47d4c15b01653e661d38ec69f23179c2d786eb1c953e2e68f896c9f1319fc7ef4f7994fe19dc25e4f7791ca245a3b9c773047e3d960b888be9ebf312c2e78c6e84f309e45cd4f5b8dbe4c62054c009015102ae00480aa8def187437b4f5380a24eca7a8c44f2dfd3b7e76f9404949b2934a024a8590da2a12009c79900253d16824929288ff002423f448f82ce123a79cc051215d1aae18d86aa99130c6c644496f862e25ba527c5f9149d3c5618c92709e1f17bc9354c9d862e46322fac5f31ab1063e467818e8647327406541718be60c8a065c32102e101ee065807a82c3058403d415b82b601ea0b3c16700f5040e081807a818b031403d40c3818601ea0b6c16d00f502be057807a814b029403d40b1816201ea053c0a700f50c8e2fa807a8147028c03d4171864601ea056c0ad00f5026604c807a802f005c0b84175802e05d200ac01502e13bb600a8174820f00540834109802a0422288cc6f0a222e124a6c397225514464a68c06819b0c5c5a2918d01fa025c230847308e211ac7c88091276e190428890170d0a0334122902b00f5033618b873119de081c8d091df25d623941a280cd022a07f481245118a221a0c3224e5b9d723962599d09703062cca6f7cdef1036373c6398813282e50147ee88ed2e823c0a6f7c81b1026373c6398c61185a396c5b28f0f29de505c76f8bbf001a23b4409881b29de443440e8def1f0e10226f7d4ef03961c8c39286870b86301c6f788c5170a3bb45d14f0f9036373c40994049ddb034ca084e5b9036204c6e794051036373c63988131cb653ba76fd4171fce23b42064e5b9cb61a2c0064e5ba21a204c40e87f5001a382606784e70c35378e61e8c4b0d9a30b26e7c01100192936760946e802300443e68f3b1036204ca378ec10021291630488d884af04a45b04011801a095c00887cb0d1a139c83596290bde010c87f401184ae004440d910d103a204c95286890feb072c85342579036004412b45739c1231da008c0110019006e7cf97c5003507ae4768f8703aa3f74380801a83ab23b47c38915123221cc232801a80eb312c5f881b916c90046476872d03aa00441f085ef0cee0c84191861109c245fa008c1d5002223b440d88130e5a29343488075117a17d42f9807b03d615cc46b8a45122a245c8cd81092ace16dc23593168ae7004440d88130ae5)) (q (ReplayFast.packedGroup 6 0x44cc8dd89d12b5911d64a689d108ea34d40ea88dd003a3e948ce90850bae3df223ac94d0bf60bb44e888dd003a3e947c285d11046199442f90c508ea5d9c1e3485f93a2396c7be46658ba2463c00645d193a217ec2e889d11f4a00744a685fb05da19948628d468ccb3df4a1c8d89294517ee4a6883f13a2246447888e511b23e947c285870f0e50e46c4854d97e22efc6308b852462333a2a0c2ed29c50c564e886ed10be39cc42f86ed1a9627442a08d9d0522496c48c85fb0a9a0c54881454190be352c3df89d1129a2a5c3768a9f001e199445a8540953f5ad40d385fc90bf27444a68d4b0dda2a7c43c887710be57a40074a9f93a225346a58a970dda2d1414891f50b7a43848a188ed2d692a5e376886b10d222640078727033a066c6ce8f02929b27448cd8a971a6a150c6c4894d21aa1bb448d8915153e47d48d696811b3a339cb7851b7ad2e148286aca9713a2362486a8bbf152e150c8dd50d5952e27442a18d3521aa003484a8bf0a1ab2a5c2a190d5233f46ec61650d5952e150c8cd858713a236244a68d3511b223741dd90d5233e339c8d686cb237606fe60381bf16c943563b087dd00a2476a4a6ca9713a223741dd837511b236242a18d352336161c00e87bf236e25342fe8f7717e231845c28c6f177e10f48e4494d93a22a5c6c48543129a46ec5df494d93a22a5c46c87bf0a862534799d1bb18c125362a1801d129a3c2e8dd8c6e929b466c4e88d351b1223643c388dd077600743df8543236e0dd4785840905ca244412494a308761b2c8ea800923ba478c1129189138627144e08d431986262c4ed876909ea4a545f88c2d16ca0bec4a68e0d21aa03ac0f78c1b0c46046424683ff23fa154479984b9089e20141a5873b00f547f62a3861b0c220cd445c81ed02e1478e4e888dd07764a545c251dda392474e8dd8b84a39346244e18cc318fa471663491bba12a0032785ce59122a31845c28c6f177e23b4ba4822518d23c2c4e151b793a21bb454f8541a3ea150438f519f8fba30460288c60952f2a5c4e888dd11b230448cf83c1236e1f728cfca73233e46de0289438a33f2e3454b8b8f233e2e24608919b0b0e274471a8b49235a1b2c37681bf172546b648d94a319f92a5e4e888d923361f44a1c88e51eee4e6c55b800f08c604fc4e888dd1f0a467ca1c8f7711ca2adc9cd800f08c60f1c46c8a9711fa328c0e481870e52151c30d800ca33f3b4ca1c519b91e237dc48a846d0811465e48a967b08113b4e472939b156e59ec0074c1198221bd4baa89d114e6342ca1c88e52736495c09f4c119eee2e8c539c8c91822467c8cd883f233e465c4e888d911ba44cc69e878706ea0f045ad8bb516f63b4c78191451846313c075822514e6387a769cc111da546a60e2800ea33f465c4e8846308ca003c8cf8f4d092e23728cfd19708c610246088e59287146767698918a3373ddca1c4ed391ca50e252ec8f108d63b4c7298df71e060ec437984090de20b9c52e5197a32e46660288c56a32f30444e88c5711b223940069095120248048c7813f085e5d540e480cf1c6a1ca42a3861aa31f2394480909513a22374194918da5be186c09b8f6a9823315c4e88d890a8634d44729095136230448c7930d231a24628c7c543212a30444d888e513a2362469a882305da199472c918d8d9646a2411c9b113a234d46c488e5142e23f402885430812396467e8c850016208c43f5183a94611d404888790f09446e18d911aa2ff1cac3d988632306343c132949b1ae92976478831f14ba4afa8b4d6fd16920e145c44e759aee3f340428081047a3cb473a84b71fb13f367e68d76a2b347ac8125151838a129c2558421062130365ab80bf18194516976902aa287237446c87dd1c6a20ec39183c1039d1bd647885718ae21bd42044f858d263e128a0c67d1a79226e3e0893c810f1ee41d586db08c23e748a088b706d6365c122891b0212226c0435141a446009c2df84c29f1f49247c7513b8db203a43114e838dde3a0a885c3a32215006e59888f11d66006a89cc0650bc243ba06dc0db04a544de33b8d34a2570c342f1925ca24f0ecc18684610a5a518c18b8db9204a0dac0e2934e8cc35e0475991b70cc1447647885710b62480a887c8f11662102448a43679c02040c1b387350f09442616f800ea20b485487dc0910f0534667088d18a1cf0c5c0159463116a22cc1d385a7143e0414081800f0a2e13746cc40fb91523c6c44240f7991e190c31f80fb01ee2ba2647c8b9191e4872865c51b0195430634a899aa167043c00650af88ba117c007508d862e561a833d323094e12940e5830b00d14096204891aa02f218c1fd488990c61ec47fc8ebd111243da0d0d0170342005280bd5930342005a7f7c6730a3a18fa7e9c8e71add3ee679b836a9cf71edc0164d918cfe323269fc1cd1b21085e73d8216990f0ebc7dc4bd3a9f644642308270979b1a246854bc99cc635325e3c7b30d1a139c2aa85590a2617a25e2c3a5062e0dac68881a724f12db61d28317047e2db25e1c3971c192e9e18b9277117e1cd403d4b6d86d634445a6c1a70211161e5ec8b4d1b962f1c5e68587219a2f0c84a908c969b2f34b7c8587974e161c6e58bc7179a1a24685800b11b2341c46e8bc50f0e1f041ba8b6d17a6043c69a8b4d182a2f24a39865b1832184445a813917b1) (q (ReplayFast.packedGroup 6 0x1d041304c19801a33f45e08c711a8e1ecc80687bf18121f045c387870d120bb473888dd02b230bc464902f021e2d9c79c865b01d622d460c86109c5b334c33b8d351c5933f667e80092b7a31a267ecc691c6a33cc3d987c119fa1e1c41f8c3d18ae31bc5c28c072b7a02c46258f5f118e306c7d58b65007e19b44458eab185a50dc7438bbf070a41cc5058d43141209843a08ffa9d5719dc69a94369d533eac5b280b11896315c4c288c9174634d433b8c2d1d0e41cc5df4e87876e118442b8b6d123606a493c8f509ce31a2469a8cd29cb71a2469a4e35a8de02c4a364d97877a1a447548eaa9a8f420c6314d1d97fe21046004cfd8f7e33ca67ac0b11a7a0eac2308681122e246c45b8d9706da02142614cf398c231bc4208c68998b00246ea8c7681b71a2406d88de974f2e9ca884abf957e31822fcc67d0bf247d432186ef2d2d21c63d9887097b7173c3d689251ff62d9a592d0af299e003a10bcc87042d2a7e42191e8862311841d481cd20ca129c160932d0622457c1b588b72cf5058e212816306892a5e8d8902a93a327441a44a73918223145f88be7121a2e3252ec6cd0da640ea2f4c6d50db225822aac4e70f961a342ac85550b5e17a20a8c7b30bde05424ebc327128927469a1844e921b40fc42f8d5f01a610b430c875509c2418242fc90d10be268e489894d8eba0d0c48249138e6242da486d03f0c32217e27486f5a1fa241235ac4e10eb901de033882f00ed17f647883fc8ba3357c48245ab922a245c2368f9e8ae32e8c2fe85ab17422d245c68b890d6a2e4c6f38b8b0ba223ac37a8571172d208e20497c5001d1bd64978b8c8d6b16ac5d08b8d0cca16ac5d08b8d0d6a10645d246b5a76a24bc5cb45fd8bfa16ac5d08b49171a2e2435a8b93125a24bc5cf8ba3172e4ed42e846b5938a262c5c68f270d961b5c5d18ba51ce219964968b9e8bfb16ac5d08b8d172a00242e8c923174916ae1e385ab0ba202c46ee944a8ba32e345d289271bba2e7a2d5c00d078e3a745c48b69078e2e6c5a48b8f1b82358c5c9441992462e32176c5ef028619f417691f50c861bbc20c8475a55a3a7a20cc5ef05da47d43779141062b050c33e91cb212e49cc39493e71f210bb633e88dd1fd20bb40a18315096e42ac8c9806527ce164c877849d120a50e218ac67d213d0bb60a18c1485234ab4b4b84ed0c2d050e33e88dd001a19f484b81370e522f6c8e5412d857a0fca058c9d111ba0c540588b45052204b46be40b185da0c54b7c89d111ba0f0c46c87cb0f9a341c20c80b108ea31840a1800c892f171c42284fd0abe1b542d54475801a59a40a1c9dd260e35c2058c2ed19aa27446838c6105da33544e888d90f9a2e144e882ed2136341c23a919b2d6a20fc66a88f108320c54b7c88d90f961f3402388dd06ea1e1c0048c07288a2efc2808a2b044a3a1c4e3800d08760d6c48c80df0812050c17385f5064e0ff400a80a30162185220cc4750832309a23ac2ed062a5be44e888dd0786341c35a85fd11da373c3968a1728b211d220cc2ed062a5be45d789d111b21f345ba8d07184a23741e1909b02520dd463e8c2d145633544e3956a862b274417688d90f96341c84d831512ea34f420c84971afa56c44e88723092f199445a831513a20bb469e897511b21f343e588dd1a0e125c0e285d11236268c31f8d9d0b7a46da332c3150ba210644e882ed11ba341c84d891512323df424b8f4c8ba3274417683151a7a10644ba88d90f96341c84d86cb0dda519a288c0eb216a382a20cc8ed1ee50c5617689d111b21f2c683909b062a1ad42fe90c511da373c39694a328b2102467e431585da274446c87cb1a0e426c18a86ed083214448d696b51a39144637682ed13a223643e5909b168a3a0c8fa8cc519e510664e88a5d25650c5618a82ed13a2341c799431585da274446c87cd0f961e1c84d831517da2f745f08beb169e2dbc4208501007e196c737823b0d96170c38f431585da274446c87cd23a6467c17689d111b21f2c18a91bb180d0c568e282ed13a223643e687cb1a0e0c5420c85111b12233418e451193a20bb4683909b22ea2d245d18e1711ca3b4c365885f123110668e2850113a20bb484d88d90f0e1f2c3e68315168228ac0298a2912fe2104006909516ca144470b803f0cb60cb4365823b164a354218ac9d105da426c78542ed929a174443c840905da150c20c89d11a6a21dc6738cfd1232239437a858711ba0eec1ba8d89062a301c5c28bf1185a2efc5b2803f0cb6275a2fdc0690e3e164c30845d185da274446e83bb11b210644a687dd10d62264204871e85db25344e882ed121a23642e888990e3d17462e889d105da253448688ed08325ad475c91428ba3274417688dd11b2253448688b710f221dc3bb87c10e46003c92f81c3038a0f1a176c94d13a20bb443c8877228a11d62048cf5001d0bb64a689d111b211d448c82ed0ba221a444c93ff001d17464e888dd11b210644a68e350fba0f0475c8cfc88eb106418a894d0d96102443a886b1c6a29cc5c78b9b17262d2432d91948833253423a8409121a21d443585d1083217ec20c858713a223643c38f850ba2253423a840910f220fc2a18d892376153220cc00d14e617444a6847508120b9c175890d1226463c5d189d111ba23642a1831907ea0cf420c91fd21dd17ee09f94388ba3) (ReplayFast.packedGroup 6 0x10446a385ab19e620fc46d80b119b25c9c5ae8009186a0dd47bb843b1cb2345c23183c1176e3e7c5be8c25275646225c8c8b9243a1df43bf851d2b9910460da85ab107e31c463780b111ca396455b84111a5226c49038a17097a1c467f4800c882323643248f770876396446d88e5156e02c462380091872095c5cf8411185212f46e985bb06c60ebc3c18b8118ba2e443468c03285e5d3c966803f0e2110467bb8e590162311c0048f9f1fd2118c60b8c9717d906d62d589071802095c6378dd517b63c2c5dd8f731f0a30a407586d70c46283c4e381b508223cec07889292016236c1ba8fbf1e4d06d67b98c011f0a30a46378dd517b61b5c48382571e162eec0758623141e271ca7b85ab036a311c00592a111b640ec1ba8b811f7e00fc5ea905b136202fc817503b92a234ac8fc41b5980231bc6ea81b49f0b30046378dd517b6241c2d58d4b01e23e1436184109f0b16ac7f44f738b563d7632488d89e17241c2d592071a2e40bca6c8f3b11961042600c843180231a267ecd951c19332639a873700f530066008927201530066ea8bdb108653dc48385ab11b6345c46c8d2b0786192460084111992309c6a58cf98d8603c2664c6d7199130062d58d17120e53dc46c864911b60f0c6958dd51e763fa47ca8cc9184d16ae2d58907001a30048058fab19fa33e412b4cfd8b5653dc0068cfd1802402c6ea8bdb0f7e4a8448387c11e16210c7ae8c270dae196c7b990cd01ad3dce6138fab1993360c6644f5d99fa16ac006890729ee1ecc3df82ed01ad3c2e2d594f7001a300480589070f66403478586771a6a3dca785c5ab29ee1efc950890719fa1ecc6ea8bdb001a300480587c117023c2c8068fab1eba0eac2f68f73919240ba7aecc290b5653dc3df92a1120e33f43d98dd517b60034600900b0f822e0478580f10cda1b3c5dd86071e4f360c5ea4f0ba19a0bb45f98bbb1852161c75cc6d70cb6181a600c00d19fa37542d58bdb29ee1efc95089070f6640343e08c011086095c5c08eb90d120bb45f98c290b0e1b5c32d8607177623246c4902e9d7316ac483848129b130062d5892718c92fce34488dd11d60ca4480918d02712f6e61c8843186d16ae2d586f919fa20fc5ed8f770162239455b8e591e1612f460094a31362432466a88c917e530062d58f0b1802309467e86f9176e2f6c0588c43107e3ddc21d8dc321923c9c50789c71cd63ae2793cdd5186a41cc75cca6116b9300678585ab0df233f441f8bdb1eee10ec72c86cb0162375475c8f271b8643246e98f5d19b221044e28c271772262c6ea8c37163a41cc6008ed516bd3d765ed8cfd0b563ae479386f910822ee47858c27107e3ddc21d8e6b14c22d7a75cc5ab19fa20fc5ed8f770df202c44728ab71cb23c2c25e8481294626c48648dd508763ae46e9c2571872311c6e98c289e6702c4bd24f2797da2fac4208be89e172f6c67e88e5001a3c0e47e932112013ae64988cd89ce344a45fd4b918d86305a31bc931186116ae67e883f17b63ddc72c8a051f3e46cc47285ab0df22adc5c8863723061cd445d87b316721f04738900500f60032755c93100b139c667e883f17b6396450288e50df22e4431b8e2511ae448c058883f1cb23e7c8d98dcb1f2518de28d86370ee22a225c8ccfd107e2f6c72c8a051f3e46cc47285ab1ce1281637c8cfd107e2f6c7bb843b11ca2adc72c80b11baa12f45028b911c2b095c61c8c4718522e7c6e9cbbb2f2641ca5c8cbdb016220fc67e88e5156e396425e86f9172226c46e18a1697232f6c3d980b106be374c5c88a611c0324c45f34b9197b6374c05888c711922e447d597249ba733f45ed883f1eee239455b8e590df21f043d980b1097a0d54502835f1b1720fc7bb843b1baa374c6198b5b176a4eac4a44b7f973a2dfc61b8bb906f2362a6e9c7f71baa45a441f8f770876232468ecb9516922e2460cd0731c2a32ea502c08511ca374a1aac0b118460d545f088c91b862e4a37ccbdb1c9e1be239ec8412a551be641f8cfd11ca2adcb3d8f771cb23e7c23086cb01621e1c37c97f12eee1f041d788dd0c92306439e821b140a347470097269d0f03a47ae4e01908226cc6134a05980631744d98c288e7b0c5c5028bc50c72042439e8e76983320fc7bb846108d6239409f46f999fa20fc7bb846b1cb22394b3d8f9f08c202c46ea87870df230647008e711d0e095c6018c5d170230e46238c29285e00fc32d92cd0e23282c50487110a693a1e68e8cd92e4e21045bf8c37184e4b445af4e718f6604fa700ce5911ca2adcb3d800f0b763e7c05883a51b121a6c71687dd174e38040b84e2d8e9240fc73b4c198f7e1f2c5f9cc4f18a2210462946f999fa20fc72c88e52cf63e7c55b873f17e61efc60c83a51b1202f434686f924a6084c91681091a21306646490c897e71cfc72c88e5156e59ec00785bb1eee11ac7cf84610fba38045f98171174e04fa5f9c8e501621a6c6c4813e97b731c46a387b3201a2f6c5f9972b0d1236246694bf397b631c46a387b3201a1efc3e0804719fa03c44638c1d18322fcc5b34c198d2234f46cb8cd297e731c4088893117e60eac66985ed862e17b40b1845f20012f6e6388d470f6640343df8c090f822e1c67e8dd5187e1e1c5e0888b183203c4a6c88c7183a38b47d58c2f16ce194c01f838520e6282c6a18a0917b6))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c8f9506f889e00aa183c30700d136a66d4806888ff05243e0847e9d231284748506d8a0225947474ed58f363b52823c72d2fad229637688a5208d4126476886d205d411e4768fdd207742a4007502f922e24542318408a01b23b4396885d0ff9402e3e491f0a00b16dc25c875c9fab0ea4230969f2446246c45b88692bc937f647687ff051237f41ee4fa981921862756c4e92e51085610a8eac9f3b13843048cc09f37245c7ce887309853ca61e08f289f0b0cac8b48b6b06f62d1a7b9cbe3206e2ec2793cb4301622c9a76ac501109a08ea447c317012e223c8214e598f6200b2728c7b5005938f681f80d10c31362e48291c301a6357a6a0d03f09ce253630c891301a6357c4a64d15851a259a062c0c50c2d33e6474890299a70b140c380689983032c45f4c6b91d2042c064964298c7482c6164c4d884a058c1a2900101024d0260ec3510a2a37fc90e4c0b96c22fb45dd8de718513006272855897b72e045b08bbb0c0e30a25c3d24d1f512d9e18b926d089d28360848f5093d73904a8b488b9ca2257ca8b45cd83720e5c0904475a61e190c0d48474852317bc33b930f0c8606a414844f181ba31c40288c7681bb221c06e84f118b23f4463b45b3818a1852278c88701ba31dc94a8cd284930c647aa84f1069a0a9c2e6824903d913c618c873b23a201ec1a54469a26a0522233c3f508d2119c00742f1810a0204384426f9a46003206ecc7704de316466980dd1b96307434489bb1b96307406e86891b1209bc69a89b118e2236446e8139077622cc45a975d15fa184400590ef0b26179c85584ed010a16cc00c916684df372c60e80dd0d1231dc66a8d231a0e09bc8248d89008a5fd469a89ea84df372c60e80dd18ee348c34488d904de5be469e8139116a1854308874f09d224140c3906f21dd09be6e58c1d01ba1a2463b88d90f9a2e1c66a8d0718c6348c6048c6b18e22f044f58fab16ce370417840dd9b9631dc6268c1d18e206d46ea826f18c613c44458b8701ba46446048c2f1f2a1e4cb7a488b98c637546268c71036a1e544458c2f1f2a2834b7a8c08941b3b54a6c488b92be536239ec7cb09ce361c09d904689e330741378c63036a31c46ea8c6b16ce1cf45c384f11a82283417894d889e306d46388dd516ce1cf40218b87187e31349688c090d1a13c45068ba489e30cac278473d81ba46446048c2f1f2a38f2278c555271d0bc65b38ba50722318c60e8c2f1a8234f45e08c7d145623244e38c5920da348c8e580df21a109be6ea8c3f189a30746358c71036a09bc3c387c10f7e1ecc6048c590b9e2024a6c8fab09e228ec44882f10b56334a2ffc0e901ca33022d5c3b7084a1294256819d22e60742278cc1d1f562d9c626898511922e941db8d350bda35048398bc084df09bca6c44119422043a137cdd51a2e3f046958d2917a23fa446c8b67170e30bc7ca86492f0a4eb4507872b138e35dc10d8cf8836b03c42d585fe81e330040da85ab082203c46178c210012307c46c868d0d86302a078c73d036a16ac41f8cc501e209bc68b8d8a84df06d466280f10b56345ca6c40f1907e16ac39e8c010822222c5ed80f11cb2239446c8f770d1a06ac46d84bd010a16ec10a92d3054216c439b824304de154c7cd84f081e32f6c2088c010e7a06d42d580f11f2a40344648ba51a5228444d88b670cae34525edc4110e7a06d42d5883f0e56343c93785131bc22f6c745ce591d5a3dda6f0c68d1a9a139c0b881dd1ae9222e39e841117a21c1a208cc010e7a10442d5883f06aa222c6f0946f001239644728f77087606ac46d84bd06ea02142dd8215142e1e0c68787371362090c6e6835f19a234744648c3316b65c947938a0f20e63a2a793c9c71cd63a2e4988ba89bc3222c1aa873d0b5620fc6c5d46f1cb23ddc23881ab11b6003c1b185bb0f05325e1cb803f0f5a06e433685cf12fe261c0918ffb13eb02d46f0488ba9b20d56006873d1a5616ac39e8fc1180210440da883f06aa1cac687877f09ea086c64b837507560edc4fa8d47293616ec48d843b111630845d98b5917f6591c5bc488b8e5620fc3bf8d0f076e351ca4d85bb2afe3f044458b649a8f1d6c0ee8fd89117341c3248009076e0eac1ba883f0e561dfc10d8d0f09ea1204467888b17ee3a2c7ea8d8b171d222e6838649107e1cac3bf821b1a1e13d42e78d4711162dd2785c5bb1cb1351e004883f0e561dfc10d84f51a8e2dac5b48b771b171b3477c4d478b9e20fc395877f043613d4445c7ad007e14d44fb80531116097a4facc0901e22d9c5c38c2f1782173c33687ad007e03ac1ad89f50a69325e2d5873d1f8248841aacc01036a16ac1aa8c971a522e9267ccc2f2db22f0266cc8bb0e6e1cd403d9004992f34a468b8b93172e362ca1c4355836a16ac1958c9718b2310468b83552871325e2d58d17065606d41af8c97275a0d566008d8b06a9325e1959436980316ac3884bdb987e33e460e4b7f9b0e00325bec8d911ca39647bb8ab707aa18c487d473d882206d441f8d47016233cc72c8f7716fa210439e8f9f08c654aa39ec73d08222df442081b51a8e20fc6798f77087616ac46d80b119b200245ed8d291a2e0f045bf4bdb88222df442081b51a8e02c4a95473d96fa06d42088d470b56236c05883c30e792df60da84111a8e16ac46d80b116fa0f0cb934b7d836a) (ReplayFast.packedGroup 6 0x17441ba809b049a025c44781dd22be2cfa045c3d501162cfa1eac195011a2cec48f8b36811706540468b3b0116248c589408b832a012c037804d00da012403583d5160e150459392fb11ce2a840468b3b01362a748e38b0f00262c2c4268a71164622dc45a87990112022c9f4839f099a02d40f79015133a26946a28cf712fe37cc10d836b06de10ec06f890b02361b2c36b8aff1f122c7a2a0c195011a248459d44cd862e1094a2343d5811a42d21a8c39f0a963f5420481cd09990bde18b862a832b2cfc0468b3b00960134035806d00de01245a18195119a43520cac08d212a2cea046c00d00d601b4025806f0092013404d8a9d167e014459b8795032a2c9c05886891686212417b8d3d1cb62c2c5838225136e023217bcb3f00a20bda0cacb3f032a3754591419586a22c5c035806d009601bc024804d01362a7459f8051166e09340ca81d315fe4b4458f86771a6a460a0e9c6911b12043a0cacb0703a62bfc1c8819483a71c2c1268351008e2c5c035806d009601bc024804d01362a7459f8051166e1e541ea8653163e257c58981d3161623240468b2b133a329c66a8ccf161d074e2f786911fc238bc0cf81d287ab0d4458b806b00da012c0378049009a026c54e8b3f00a22cdc3ca83d5163e3d0459743d5967e014459b895f230506561a88b1700d601b4025806f0092013404d8a9d167e014459b87950112022c57f866d25a22c7c33b909f032a43444fb80df25f90d4659f8051166e0d4459383d5168624c45898dc3160e0034691854087ab0d445938b3f00a2249459b43518d2634840588b43167e01ac036804b00de0124026980d00a22cdc4938b131a6a43ea0cad0c7179e2cba046c06b00da012c0378049009a026c54e808d01120de4856412b935227b2089c3a50256044a04dc09b167644d404d8b3b032a0bde5898f27166d026e04d9094832b026c58390b501362c1c46183d5116e22f445d9085011a023c0ca8aff0bf244d459b81b50a821ecc17b8b1f1a960d445938b171d9619b480a81ef1aea1d642658807218e290444842f78f660234044808b011e341c49f8d170c9222445858a3b01d60bda2fcd135049a0654021809b166e1eb43d08b171656002c2aa800c832b42141e196c5162e377459b81b50f5a026c58388c307aa22ec126808d011215046ad87b31d961a140ca825e81370f541268317013617e459d8a11216517e68a183d507922cfa04dc5f9166e026c59d8a659182144459545f987aa22dc97d8b3e81371abc57f83d5116e4214126808d011e221c0da809b162624fc2fc88910f0e1eb45b38b168bf30f5418c8b0f062e2c2c57f844f147627046f38931163e2c9c28d85f8927f201c47e8b3e8137421444381b507aa113c257832b1186012c037804d00da01240358aa1156a0234044808b14ca023c1db8d291a6a48843c38649301a2024845889103ea28ec4bd88c702460484010809b127d230e1ea88c3160e0c5c5858ac3070a2bfa561c3d511862c1c18b85d116760dd41268ac32165230e1ea85d116760dd48c688da8ba30e4c1c38b07062e2c2a1eac04b009a01ac036806f00921744c0690c5210a012c026806b00da01bc02485d1301a0f540f788c321161e84357508b809601bc026806d009201ac550808d011e40540388a3b167e014459b81b510122242461c04b00de0134036804900d6421455085d1301a0f540f7824d011a023c1ba88c30f0e1ee43df8b37036a2c5c404918d11222c1c51d8071118e2cfc58d88dd19ba1a2457f9243070a2c4c2f68b0a91870dd446d46af967e014459b45d187aa07bc84285d1162e230c59d86af166e06d43d68ecb202a0dd49104ecb8f661cac046808f134a01c44c38a3b1122201c68387570c923b2a357c6af1187144459b88c3163634bc8c7908b1685463e2888b3712462c4c8278b3ea1171cac00688c5167e2c1c81f93989a9f364cb77821096fb248459345d1801a17445e88b3a8ba3174459b8511925a247c2888b3e8d5f44d459d45d18e5600347138b3e87ab174458383d521691506037806d00d60134024804b23111446589897516850f56025806f009a01b4024806b210a2a8459f8051166e0f54403880916561cac84543d5a10a2cfc02881b5166e1744583808d0112022c047918d07aa2c9c46c800b11b63cec3578649162e0dd458d8aff0f5a02fc6a743d5967e014459b8dd5164624c44928b13168646cc4728511163e433c5be8f9f07aa2d14232854105fa191a288c6cd0a214636025806f009a01b4024806b0f664626464980c8a23022404588db11b2345c1ba83c30c922c2c2888afe8ba3174459d9135166e2cfc8b3918396263c9e49389311e4d459e21295eaa26b014459f45d1967e44d48998b13084a2304595800d01a617428afc37507320d142128b12a2872c4c899d133167d44d659f834b084a2c4c899c923125a2d0c9dc8b369e234c8c271861a9d97132c8634a5b9e2206822c7c81320d21ccc42d8ecb0ffe163c9438a5a9e330e741c3839315fe2c2c5838f19084a3aea894c92509e1440e05890e1924e13c2842c04b009a01ac036806f00924214c0690e121f7232458350e1a52a2cfa6a7c8911a9e048a86ac8c13019432626c8616a16f197432790b6a18b230459d50b79636034457f50b5918a2cea84ac8c5160d42167e88b3ea107)) (q (ReplayFast.packedGroup 6 0x19a455e83790f4e07ec91e46c98efa1b241d58acb074a2b0406e8ae70c7a2ae46438abd0f661cac60e8acf0062341c7f486490cfa2b4c56f8a8b12fa23bc09546c98efa0dd406e8ae70f661cac019802f15ee01444d58d4b15de2af44388adf201e341c7f48acf0c9233a43d681ef1f4e1b2412e477d81ba2b9c3d98b7e8a5f0374573802f006a024c57787ad0b9e2af49e7852e8edb23b448b891528b23e7a06ec76d01ba2b5c019802f006200347f48d630f0e0dd4aff8a2b00a6271c1ad8ac507560e941d78acb15822af470690a10f8a2bba3b6c0dd15ae00bc01a8af3001a231446092e915ee2b045718d4127962b3c55c87970ce257fc51489870a66132c4a6464f87523f542308f9f208622dcbcd46298dfe582a272c8ed10ba3f7479f891684ff23c42078319225a42947cf4005841a0ecc18687c923be0a1c13f82db27de56143e78f59008a04d400242db87661f24106830d050e477c9918423104e33ac3af872f27a61394061804481bb1db44db80dd15c61e2409540dd8c9e2b6c01880350eda27cc3148a0f138e0b6c57d80b115be26dc06e877d157a1e543cd8aef159e4c143618ad28efb236c1ba97f11ef51db63ed8af285b726dc3278adb006600c401a86d70c52282c6618dab15d60b6c57987910f2e1e2c5778acf15c61cb440993f300190b6e3be80350066193c56d80310dae18a45058cc30eda00d4019864f15b600c436b86291416330c6d58aeb136e037430e8761107e212457782db15c61e343c78acf157a1a4c2f18db511c63e3c45742db8e5a373cbe68fc5114e0b6c2ed88f509721fea4f9c6d70d9a13c40588ade936f1f6c57980dd006600c401a8f5d220d1f6e3278adb006600c401a87db15f61b5c48f862915ee2bbc5059229198636ac57547db95ee27743ed8aef27722094a4047db95ee23944968acb1ad2370ca40464f80122bec3ed8af30c9e248456f464f8fb62bcc32789b715ed193e32786492f79193e3ed8af315ee26dc3278acf0cb25ef2327c7db15e6002457d864f1397247c577464f8fb62bcc57b89b7006600d42f196450e3e1da456986cb1452193c4c5861e936f1e443c58aef2e7e2b8a3edc7610fb62bdc234c1490d1211a244dc92715951f6e0048afb0efb2b7c2fcc925025503762fc8af301ba04ae577805115ed037601a80330f0e1da4514898b0bf22bcc01880dd15be02c457d8af71baa226a06ec03500661e1c06e87691452262c4c386af158217e4579876100621f6cbde86290cae1b3455c8eb115b503762fc8af30f0e00cc01a87c50f962bbc06e8adf02561f6a06ec5f915e61f2c56787c515de1e1c0198031006a02c406e88490ed628a44c5877d15a64b0444dcadb0dae18a23edcacf0ca63e9a3bec61d0c9a3c92357c8c915c517e62fc88c5158117e63c38033006200d48838761119e1e1c30e8033006200d432486590c9e195432e8acf15a62b7c55c85f90ed228a44c586290d961abc8e087da8d5f03444f9839300820ee40e1844f062e3ebc0a345f98c9e2b4c32e8ab90cb22b3c32484e70bf10316398872f018917e6068861a8ba352a4a208d0115da133219dc33b021602ca2b6c31704724d7c1d093571e6e401c1a3415d854e0a7c0b3815d0ada01a2288c7d523e1022661c8051187501be3ad84b719d101ae3e0873310da01ac44d8d2b016251bc8088ddd223a39f2036c6cd009901ae3be8f0b1d15013632b8ef880972f9476c8c468093144459d808916062cfc0288b371e4e2c4c1e085f916862494593804922962c7a024c06b00da012c0378049009a174454e851116762cfc0288b371e4e2c4c2fc8b43124a2c9c5418aa101122c0c9a98b170f2621246ea8b230dae3b8470b8b1b237e2bfa2fcc51116762cfc0288b371e4e2c4c2fc8dc3160d17e60448b030a222cec59f8051166e3c9c58983c100d601b4025806f0092013476b91888ba3144459d8089160617446958b128ba3144459d8f270d5d152e18690508a2317440448b03136e144459b854b164e17e45a18923231e2c4c18689b4936f01bc036806b009a012402590d48c57435c30a454b925e2484589854b16851746025804d00d601b4037804901122c0c2e887c921a9174631585d1119e2cdc28887d88c57022458187bd166e247c4958b43167e2c9c3158877273526a62ed800e927f22e44e548cd8d163f22461c61909d2138487e90608c5724b459f8b1311ca46cc81d45d18ba2230c59345d18c562d0c497892b0ba22c4a411c8f1221e2cc4434882291870224581800d11821a1c5e48b2a911f244c30c43bf861a0efa3e7c7cf041a0d1445d8a5f089d18ae0448b031242248c48f8b2716262cfc59b8037a25600dc4158d6a8bf317e45899133212917e653285d1966e152e1bb8b3e877f0efc9334541a5be35c227fc16100d10f561d087cf21790e4e04595a0832b178427f809b88121c92047c82f1b7d023623092612049022e7b181ff02e102260468b3b011617441c9838707320e745838b0b16262bfc1ea8b1f011219243278659216e2c6c58b8f11221502260468b3b032a2df41ea8b1f011a2cec045839d15fe0e64589819500d601b4025806f0092013404d8a9d0112023c0e6854115423b5458b8695123e266c59b4541811a2cec045839916263c6459f43d5811a2cec045839d15fe0e1c5858393160e) (ReplayFast.packedGroup 6 0x11dc12982590406081c0ff88af0fbe26bc4ced3a3001922be12c820325f6180400646af83463bb223bc00d04a609640ee820703fe0c6c23b92950d5e574c6b889dd083643f4216833d1bb216542cb861b0d0e1f8c345864911ca444c4578725256a1b2ca3588c1147d22be1b788af06d51abe23b966504b2080c12981dd040e0c6c00c93b9238e4bec45a95a10c020a74341882b120a0cf4357894f86de2d341b546af8d5e1f9c61d8c2b177a2f5c5b1889f18e91f9e49186c991823162357c99717dd1a0e8b192a68c271a0c30846018d0e45b223bc25308d3081c14942a390ba3f9c151902484a7096410181dd040e07fc00c80b109e21804234946d003a011c12986af08ee2efc30991790639184e616861318c22e146038c631836089432689b28d5f19f446e8341212e0032129c1492c2a094c3448683a27213b223bcd11245e5be45a64469816213c402889b108d2161c35797b10d061f744ff9739240e3da469c8477124e1342341c693252a01442a188dd067a1a0a357d29500a23894342867d1a960cf43ee8683920a3afc38e88368c03096405884f10406081c0ff8ce70016150ca3689ff13624a542c38dd50c0219f446e833d120a3afc41b859521dd1806bd88b6d1a7213444938be316de3ae45a744d184ae2e0475c8c38890f1b5c303425983c607743648259090e096436480512f4a1b244f580510012081c2688f93255e3aac61c86c3188d1346364805113d60c6c0f188e5117e13443df8e7103fe011c3c380091362161c48381dd040e07bc00c83e11b2e4a5447e8a0516da1b7c4808807142e226c19e851f11ba1e143248879001e062c3008be517da2f8c5b78beb169e2f8401f907301d6281c91e8a2f04421b1c3f48a1b005e012401189e706b9180644d858713d60024300862d187118064988b79184218046ca8a368c5b095c614936b188d18064988dfb16b1134600481e303ba00643c088d91f9e18b428f8bd10c01121e4f5946f18c21ee44e94259805e012436489eb0012081c0ff81ef03ae1d8435788f111da23942c3894f11362fc461e8b85155a315cba48c690d0610f43c7822506fe26fc4e1854d1326350c15a8851109e096424383df07ba05540a781530fce32542688742929f1b244f581dd1b1225344a788e2929b1a4400648ef834a4c4a357c31b0d9227ac0f1876103ba081c0ff800d07c21abca379305008e365c18e88e39a2248bc457c4730211226e5d98ba9126221c65dd87db80a22efa3e7c33d12011df68bd92fa8e2b310cb6e8c5e8d071a0c364d17b16424beca7446839432259465381e303ba081c0ff831b13d61a0c36488e52e9234441d2836b1f6211cc6b181088d9327ac00483e10d5e51bc61e8c4b185a4c149668c068d5f0144480833d11b6237434687dc8d0727ac00481e3040e07fc18d868311ca014445f89010c020cf4342c8db11ba1a043ee468393d6197e00487068c7b22cc85141fb9d6607ea313c6832032145453186430e6e54da0b1c42502c64e3431088b70cbd14be006868f01a23c4429745f98d1e14be2fc9408828b073422788b7076a189c81781451e9a0ce42974627916e438c8548fae8c4312b4161938c8bf3113c45e80d1219114be45b90a9095a442425344d38dd61bbc0074217839a4302017c02f15ed07eeb4f800e81b3113c06c40dd9a5e4dfa017c21703f62b2c0178af312ea2bec06e8905104a272a06ec217001a037457381fb159625d457d802f15e635ac69789ca842f00bc57988c115c507ee57b802f15e607ec4918afa83f727740178af3125a2bbc9dc88250d5e2b02095c41b1ae103de34592011ae25684308958921f210ba06dc5150f86323c64d403591ca23fa019c7c30a2a1a0c07b403186a20c42017c00d01ba2b9c0178bd1159d00be095821715f607ec56b802f0cb600c2017c12b042e2bec0178031957200347d5889a805f085c57d812b110e003429481fb15ae0374573802f006200d408884d30d961b5c3698adb15be094c2f890790d12132c05a852f0a6627dc4c08053023e00cc1ba905301b6356c38a8acd106514be00687871e75134e0fd8ad7025614a401880350c4e282c6a18a0909a62b040198adf1f4e1e7c2978ae2806704ac00680dd15ce00cc0178e5b0d122b2c8ec8abd072e17e2269c03503f62b5c01886271416350c095800d01ba2b9c019802f1df22b142698adf219a1a245658df9071a2af42fcc7ad1c19134e10b85f915f5085e095800d0a5207ec56b80dd15ce00bc0188035001202c456d8adf13e6194c3108a0b141e28244c08fa70f3e1eb45718abd0a5e47fc6958ac115722b2c1c68fe283f703745738033005e00c401a86c915c6403c56781fb157218f45658217157a1e9c1cb868515a6199c269853313ee260402985cd1c1a2b7c6868aee8d0b18f456581fb1572085c55e839701ba2b9c8078acf0d922b8c3d38033005e19dc2f78d0b15de0bb47068adf0cd3325c4d242178c7a07ec55c80dd15ce403c5678033005e00c42bd87c117ea085c5608fe9158a388456986672fd118f606e8ae71a561b245718abd0c7a19dc4638ad28c7b34d4560863d158a0eac6b188cb15a518f636480dd15ce403c5678ae30f4e07ec55c839121422674653803300620d6a0fdc0dd15ce403c56786c915c600cc01780310c7a1a147128ac51582))) (q (q (ReplayFast.packedGroup 6 0x248c4828d6b14e51fc612d87568efb37643ae45eb801a0194199859911fa186430888b30cf21d5c90b90bf00ee1f242f58f6f0b5e191a33fc90d0019168e4f4921523d6003a2cec3e7118a00344978a730b02168c412859c8b470f9c006892f14e6160446289dd0b4324845d2459d92562e7a2c0c42500c22412219c5a30b4239ba030cd5f001a40fc069806087d713a4417859887cf520400683eb07ce18742f785810cfe20ac4c18d6f01a622dc9aa949f0866186433a859c8cff2304a408dc30cfe31622c0c8c117ce1604a40800d07ce0fac46793a30ef91c664608581925a314a1f3c3eb290200b435188c1119e00341f386cb0a123e8ca8c9201277223946e18d71190a43f4216868b0b011ae603f8c9887cf520446088cf07ce54644728dc317ce24b497d8c5287cf0f9ca4092fb118219fa1f3c8c118460faca40800d07ce034c4c1867f923e314a21ac28d051e17fa1f3c8c129020fac45a88b711f6239c62888b3001a186421a834b0b2e0b1c41b867f0c020f9a33fcbfd232638ec00c84b7189e2bb43de8a468b4f0034068964b0c320d2ca46859da32610e61638019042510d646088e518b222dca408cdf08690fae46088fd11ca3164a408dbf07d510d646083eb92462f9a1f3c92118810cee347861a8667138c83f405b8e76200a016c02d00b6404c02d802d118a23040068b9510be30ca099c00d207e268c30c405b80b600b2030c3eb07cd016e006805b26765994a40405b801a230402d88c5172a30e4619891f105e4b1cb13405bac8a42ea016c8c1119e156c006943d18ae30f400485f1005a505c94981152c262bf42708755089e33c2016c02d119e002400685f11182315ca1e86b70d7222ccbeb820700b61d5c72c941680b7584433f402d9182315c467943d001a1674016805b00c2034c4898a5c80c3233c004800d1182315ca1e806109d21384034844f1f1a4a4a02dc207001a17c41998341067a185403084e709d21384034810b0676062431981330e321a82016c00d0be250f482384392fae016c01688b311761cbc39889131d421d7c35f834b19e2042c21a459d8b3a1b2c467800918ee00342f888c118ae50f4031820f14ba411c21c88b31176244c02d94930d7e0d2c5ec890b029a0ffc4c6459d919e002463b88c118ae50f4006843b14821fc42d3859d2a12544c1cf8f8d001a17c452e88b321da3eca52ec00d0be25f5c648820f2c22396472880690c22166438b8f6e8b3b17c402d812d0e5a57742ce800e8b4f00342f895d1148210ec00695092a260e7c7c685a694830c6418b95128fe3233c0048c771182315ca1e87f1022a5192461c5970eaa41d23f8c00d00ca034cb0984e10eaa113c6e8949f2a11169ea6985a68aef30b43398c4a89ab161426a44398e565f5a02bc1b500ad030e397873101850f9e97280d3118509de73187f082db209c3af405b84ee0f9c47b93df02da17c402d829287cf0f9c2f8861912260a4a1f3c5f111ee53e213bc3190be223dc45f872f052508ae2f588330b3105966338b9d06fa2ee202bc05718cd04b62f888f71482297c47b812d02ca0f9a096c4e10e5e006413b8a4102d6020447b887b063204b421c822a825b23dcb118e7b025910e600c80810be223dc15590590c32453c2b592df030e4b8c21c427782d602042f888f700b609dc11590590356297430c8a5f0ad615dc03482ab030e453a52fc05b1cba123a52ec5f111ee138472e93de84ef05ac2f888f714ba13841938e5d04ee43ca52ec5f111ee016c0b58a4121e622ec18c96230f9a04b6791875d059204b2520c16b035648e250cc461123511e645b88b5170d0fbe6248c2b283e1b340048c3a84a309444aa42bb9f2e2e0cb6f8bbc82b7147428d88b302b601ec0698a19040e28146ba875d01021de488686ab07de5aca0adc8b502b618d430a415b916a186423c851d0a3613a40ad82ba88f3147445b88b3040e28148aa81a7035611e46ce867322f52866459807b0c1e28140d381ab1b392816007809105ca1aaa15dc069041e146c45b88b5116627441a58dd11186527c15d82c90df63244beb87b30ef21dd4a9e8f5711f24e5c48883cf0cf254dc320415b916e22d445980b30302056c1a587532add0ace49d895483770acc0dd4933926621824ffd19918a517a64a988608093318ca33402f805e01242f445ff805e01242ff49f3805e012474d435d809200bc1ae440580921012203c049080d274e024802f1951272e01780491c1d167e01780490b3d26de02493f8837700bc0dd4589809200bc2c449a5809200bc9f8499d805e01247d64853805e01244294157805e01240ab4961809200bc7da45c9805e172249bc02f126d24ee017893a926700bc499495d805e012464a4955805e01244b04953809200bc4ae4003805e01240014073805e01240394055809201524a1c049128522be024895490c301244a947a580923932113c049044d1dee5f28a5d17c119fe270810b19210a16744916107820c34430868d050911a63cd894684b31e947f28b7a84a7094c12c846889df21ac825425988ee094c12c8203040e4a5427795d30dda27744728c85106e3afc33f85818b2a45aa277c259252a11dc0f181dd040e006497d8a71115e1dec2c0899d238e241487e8dd90bc2166484b84ee8b0316042da88650f091dee3dd877a915f) (ReplayFast.packedGroup 6 0x53a4a0283e71182315ca1e800d005a0a5c39882070636527c032829b80ce3e0a14bd4e928825014a1e800d02e20a6c1518619052e0032151cc2d177e53a4a209405180e50f4006806500c650445c282a309c2113ca4f96050eaa2d944448dc118c10a8e30c800c853700340b8829b0c32019400684e1089e527c7c687550ea61d34b9483e1060a125423c8629001d0a6e0068205840a0a5e27484e1264601a4227940c840b003404fc1710c3100b613c8bbf005e233ca749441280a23541f38c07189619ac4608c57155a50f4016855b001a02d406880d312262d9408a893911122e14630803f1b8208949748c2d1bae139406f80e701c631a42b0855f013e01ec58a84e109ea1d7494681ef12e5027e00681d7040e0c6c677893b0eba33c44aa8d9d059a3e7a017c27907ce301c4608c57119e50f400688d311aa027c5c28205177e0a5c27484e1054602d406880d30c1a183c03d8b6500d2075c01f802f185a0b0c9499323053500be13c8b65177e03ac017811e858718ac006429b919e50f44608c57040e31dca0b830b022a51841658ff918d20a6c630801317b10a8ea1e800d09c2113c2748bbf170a301c84b8c2d0546527c99181ef0ea61d34a048b65007e37040758c61247a086c7de42a3801a425c270943d2526502c15195a1079e0c748d0872b0f62040402f42a39d32208ca4d91db10c64402017c979005e25da14bc279177e027c5c288d511a61c2c1f388c118ae233ca1e855b001a299415188b502e2217c4d18207052e22f441387b114be31846e8949f2cd10a5ea1e941728160a5c3958a97205e42a443b8a04854709e43858a65177e0f9c60388cf287a0034ad0861916ca02d401f80eb023e375c4bc8977043a00be6538965005d0a5e5c28c07287a003463087e11b82268cad08b64840b234c385827907ce301c4608c57119e50f40068317040a505ca05839f10ae0bdc23080df0436028425284ab264607142748f0514ca29bc6304205919e09e4a1e8317013e2e1446983e71182315c2ad800d061208141cf8f8d00d213a452e4205801a156c46782791182315c1f388d3013e2e141848205287a00b494982a318d215842af8577107e21ac4318869081231842908471001e5aa414b88b516ca0b0c2659205086d0b0e161800c8aef00348cb88b505860034ad08b65170a1c2c26584e900d2034c57e90970aee0c4463087b102024402188cc07155a583c82e89ed19ee25943b48625227603943d24309a87a0c5c603800d00ce018c107882915e241d47fc8b652526318401f830909960c44bef8899134e22b4b58860f21dd269e60385c30bb614dc4f6896508e2412c48d86cb2a5111c62388a9a91332d94006883f113210dc454c67324c910de6038c2d2c1e11a41fcc01f20b90c464148317001a22cc4898747232e5e6cb588f1b08125aa2184c00d14be217c30c4205a87a00342f984e1040a0b0e52f8618840b0034270872f0be650f418b941728160c441cf885705ee11847c69333265a4d242558673038a49e204fc3e7118209e462b88cf287a0034106809f062e0e84578948f217a1edc3e4941728163b7c42b924524c2023423092eb081a5ad403d90e724f1027e4678279287a230462b820d11a61c2c1f38c07005a156c0068bbf013e0814227839316ca0b0c53184e900d241bc0698bf10696425c6e883ff185a2f64545979d087a26fc35390388587230462b88cf287a0034637940b00560ecc27490eb1c9229946348c6101d62d047368e42840b233ca1e88c118ae08343858c07001a17cc3978b1509c20fe42fa875d09ea39245318a6516ca19cc6f78e8f1cda511204fd43d041a0034033809f0e5e2c54270875d14c60b0ca0b940b120e00ac1d988b7086e363c814902e813f018c033943d041a0034227906f0726502c02287c9022a0c247fc82050502456c454402f8c3a09e41f38c0716ca19c4556802d177e269c07586a721be437404f893b005d2a2e10696cb1ba22efc6f38bd894cb003497485770c21298e00687c914be268c30c4a5d904e297252fc00d01a6244c08a875d041e01a452ec5e10b3124ce27484e100d202640bb8932948f034ca4f4a41801a139c6a689a3801a22e40b882070eb50f9e1f388c104f2315c00684e7119e268c30c800d09ce50f445c8171040e1d6c3e394050d0e186a4d1d43d001a034c4898115282e502ca028687134622d445e8171205e42a41038f7f081239cc00749a3a7ae00321f3c8c104f2315c46783e6931b034c48996d700d1217e006859d91724bdc0b843e7801a50f427383e71172223a1f3c00d09ce50f49f9875d280a081c34381710c2109e646288cf001a0f9c2ce827909ce04cc5cb93d70d0e22e445a861b1c4e35a420cc6e72ba504ce030813284f30f9c006890d04f101866af842d00c109e613c8905118a0f9c13c8d71174a209448f8b9e84f3231442f8b8f07ce09e46af882508522e7c4968b8c84f323142ce8b9707ce00b44ee8ba511fa22cc45a88e7131a106400689dd1ad610a4274892f0eae18643398787242e09e43db8076931b003436586d71726425c3398d9d030e42fa497c00d09d2019c03293490c36485c0b8485f801a23142ce8b9707ce1a2c42f88b511fa357c41788250392429a42fc8c50b3a2e5c006868b07ce4cf446686110dce1d3c2748ba5001a)) (q (ReplayFast.packedGroup 6 0x293c4808d6b2ba60a5c9df85ef10f2185414c91850cf20f2a527c8b711ca3e2a41ec00d030e03244808233107a239410c896c940b00b40208035037a00344998d5f19aa2f5c4d3882518da15bc5d087870ab61d6c5028187019e24045b188b511ca184463a863b2ba64f5c3398c0518561e4c3d68c5f17063bbc7cc80c9177a2c541bd844d09ea3912502c035126606f46af800d134e1e1c3ad802d00822094636882f0c36186445a8171120208046b58b830f5a30143439308934f003445c872f0e621d2c7d44933837a29a4020802d037a1e1c01a875711fa239463a88eb17ae22d400684e109d210fc60287591fa2319c99d8c3b0ade24141628cd31ad618545f786491252110c62488cd212e2d8c61586d71c8e2ef44998c5f109a34c46dd49339dde3ef411c82108f474dfcae9467f85160a3c499456f806a19fc0de4041806a06f4006890d006a0034691803500823b0400687871e7627ac0de803500821e8c760800d23fe46443c38f3b00a2002447288d91fa2236cbf88cd50c920dd42c38a170f5220d44b98081156e21fc3958789117e5db47de821b126215bc6418c310d76268e4df86a7225d25ce25e800f22ee246241acb5317111ea65cf955b1ba51e8e760800d23fe46443c38f3b00a22d3c5f28bed17c21dec5ee866d0f262fa4395878929ba13c49cc88db2fe23354bb6837517523ef439ec0eb224a382a020c00d037a1e1c79d8051006a01046ea8d171f56348c7f488d92e9e1114324872b1aee351c2748d6b19aa24042c388e509e23e544928bda808300340de87871e76014401a804100861554ba7922100a21cac0068f3b008615541e3889711b219dc6bb83610e3b4e644f544e589ca2dba020c00d0f0e1a6201bc73d0aa900d60de8787005a003401a953900a200dc1eb8d3a806f00343c38f3b006e27fc0208bfd0f26313c695971c8083408c0064037801a1e1c02888c9173e1e7c1eb8b8e806b06f4016800d106a00dc63a93b918da1e8c63d8c99006a01045908d710a771a1c0a3d0fd085a1c72020c0d107721a3c020964b2596051a01bc1bd001a156c0168835006e32646368c5517061e9c60286b921fa1e3c62f87870f5224145b3800d105a260c069834b042648b439b890122da14ec3c047a9906a3264636800d120a260c06990b90c311ae64159620806f00b40de8835006e2fbc3d48c55001a1ae487e842d085623444b989a30f461a1c38e49a3805a2d8c0de800d18561e1c2ad882b14e24bec30085e1187622cc602829d0b321b5c3c684dd1c8e317c5de82391f7925ce48394a891a30034468896b917a022a468c00d120e5684a5446b9805a06f441a803717de1ea462a800d0d72234406883b922e123460168c2b037a1e1c5b188d1180a0a743c68c5f0ada2ef472386d714e230ea468c02d001a2344343949491a32414006898301a618540b881ff25c91ae641a89072ba500de0de8835005a1ea435c803718751ae6212883519f2294463686b918f500de006883511a210946158c550f0e1b5c01b8b8319321e3c6368c5f1ade2d9ca0489432c7a18024a1cb63001a35bc4758bd7084a30ac57c8607177a4fa406988d59306241201bc00d106a23441d980f3084a20d403f8c7b1ade1c345338037116e067480048d1884a315460287a70f1a2e0c62f802512091ea601681bd106a31543c387a918da234460287a70f1a2e0c62f88d500ff109403f890491ab00349e493b92a3217bc5f78929189219cc527861291a306f441a802d0f5206f4016800d0cea31b497d833322da43f484847a9801a17bc41a8787110e36943d48c7b0cea38fc69981a915d2226680386148f4322643d08adc91332e043c78c5c906b1e1c0068051106a1a344a88d3a912f05c42f7823f127d217e28d8b14905303441dc820d13a11e2614b81708c571404722416d89d205b22bbc68921350f9e1f38bfa89cb2f743d68bec827704ec021444597f62de43d68c4687cf1e6c621438d978e010c09d861a837b1e1c0168c7311b200b463981bd18c20f9c556800d0c921a3434486770d22301c0228c4b185a583c5b2879b0f262e146378ed917e210dc5d1838d23da2efca8b906d1c8a00244bb843b088a10f461e80290b0e01b405c8df710ba31a42b0855f044d10de12297f487cf0034a1c8c570f121e343c78c6f180e2e143468d56837b00b4639800d037a50e462b88350d1a301c3cf84bf18dd06f60168c730f0e06f4184c02d18e6341c006868d0d1219dc52682cd9db2545c161c72b1bba218c8bf91010b5e39f214bc233256906f614b8ba30e561e1c0068b851a0e192434686890cee1a446038d770f5a351c63784e909c2183c30482bf1a1e4a5c4319431058608fc0ee91a52a2e06b46758897037a421a161d2970e564db406590371f76045444142bf801a1a343488b650cee1a2432484f50a3e021415f8243206e040215fc21b185a312c11f8bbf1df21b4c6628de28547018c89082bf19d50a5e3c3800d012631bc14b8b850f5a301c14dc68d14810a5e10691d90776392430789d0805b2344016427992d6250a122c7c9040b0e8485e402f9e6a41d2016c02f118209e462b88cf287a0034a02944129d200b418b839f05ee3e3408a820501a2244c36d900319221ec412282070536513a102c317001a0e7c7c691a1040900b601788cf04f2) (q (ReplayFast.packedGroup 6 0x37546958a8306aa29242288cd70d9a0a5c10e8313140e282c5078985143628f450489c700461fdc2e78891049e0be429a85371b0612d42c28587133a0e3c225818d01de065a3fbcb9f090723244ff438f8b9e0b42189ca4916020e3c83989e085a300d451d86c711220b4417c8313119229d41ae8b9c86272a641ae8c50852f1fdc5bd4281801a3cec1af8fe919a2236c5e8804511fa0dd45808051078e0a5c241890105920a0410d84511d2239fa140c31305011a6600686990081135e020800d17a2135c0208119106a20ec45f844f0d4a0c6c02f84b7001a186419a88da8c5b0144316491d955e30a241dc00d0e6e1cd403d800d0c3220e68c988fc906b254402046a589ae0464020800d0d4a25445d346a5801a010408c8f3b1a2e0144a25800d1e760d7c46489ff1a2e380226bc00d0082135c5e8889689af00342f785f10232010479d84d70d1a1a4449f821b0d4a236c694837519a22c041af845188a223245ca84b1169111465ad8451071d1a9600685ef0082135c34687890d2220e400685ef0082135c34687890d221b7c49f821b0c9217c479d8051006a00b44d885870cfe1504352862d926218b404446a5801a17bc2f88b4f17c612c45f0467f8dbe311c5fd891d16b22f945bc803f19f915065d489311775135e46c8040871f30cc94e8bb4823301040068119148a0034395811909d201041c786912b1232fa1c7c00d023213a43958cbf1aaa0034395811909ce138405782d900820e3c8c883c71b0d0e3e16c800d0e56046427384e1015e38842748cbf008235842c388bf1baa3cec0288fbd0f52086c0f380c90c2a192441a889b071e1aec498823d169e12c45f1438f8ef624c421e89bd134630c211ec93117c10466020872b001a1d5c3ad882f2396046439581710be607745e88fbc82330e3c30c4041805a0464a9c943d0e5601043ab8825001a20bc3ad86a5047a05c42f985ef03ba3ef41c7861b08331a1c590438f99a6240211ec00d023250f401695390e5601043ab88250d4a106430c4041805a0464a9c872b287a003427384e909c202bc020918b197d02be44b8298808300b408c9539001a13a4395943d197e139c3528bef008205c42f78609127e08f40ee906318da249c63a85411642285c204883a808300b408c9539001a138427486a50e5650f445f86150082079c0f08fcf0f02418c26b8b20808300b45de86a517de0464a9c800d1ac22f5c21e8ba108021cac45f838f09d250f465f806309c22aa42ad80af0d7e30ec4d38dc70eb2319c02088070aba19fc1ee89cd139e270451989bd13321faa4d3c02d023254e4a1e875511f91a960168119287a54e439586a5274e1d5a352c00d09d205366b58900823300340de811911761cdc39a807b1042269c08c8737001a1cd403d88bb037a0b6408686a5029a0ad6006807b21fa0ad41a5414d829a0032352c00d037a046439b873500f61a942b646c18e6a1cdc45d83a3295a4c9466c410d821a003439b873500f622ec16c86c10696523457689028d830034352d0fd029b4af447e410d805a2fbc3998737001a1cd403d88bb1172156c0a680b3021a3dc40d386c1091e30ec5eb86a513b505360168bef0e6e003439a807b029a276c5eb841b02c244546f883cf041201a495e890293b700b45b18bbd185610f46f389bf13260f7c1ff817e934f046439b800d0e6a01ec45c81bd0c32185433a8a7711f9208616c916f19be0ecc15ad2c3042504660de8119056a14fe22788bd001a137430c848d867205fa15ad627037905fe97d8d71092104660de800d117e05c429f811921fa4b940638069057a07b4119823f009e4b5208cc53f056a00b400688bf0bde30ac2f88c3b02e206f416c8c55006a160c410821b0466079411f8b8302fe2ef45eb89a70c3603445b180eb070a0d6c4df89c3138a27044c98d431316276c97d804f18da2fbc96a82fb1c1a10f41ff848d02320f7c3538e0a934f00b45de8b83001a17bc61585f1187605c40eb8aa9006a1924305916f06960d245f783ff06ea0f3c4de843d0d161a3c4df89c3138a0fbc60289931a86262c1ef8f1721022672410c00d117e05c429f8d1f0bde17cc2ad81bd03da3ef435c88fd00ce2084156812b12d914fe15a800d117e17bc2f98171037a07fc0ee82030f023ef429f861b01a2034c1a1804300d2031c2ca85588a7f0034016855b0a7e1a1c62489330b32587a499c00d02e200b42f79627105631b44928c751b8611da15ac00d117e17bc2f98171037a0ad40ee8fbd107b138cb1342b5801a183401685f1187605c40eb85ef0ab606f416c8c55155245bc1a5911506922fbc1ff90fd17ae0dd42c1859709c6225c95a8789177a086c0f28b83087a26f402d89bf1386319c4c982b50ac226741ef481b801a1d643ab820709c205c4544456f89d235aa248c04f2ba50f2e4128d692ba506f60168c7282bf0a3c4ce404198ce12bc2b08c6b187500d601a8933037a357c00689a7005a01044128c6d1036319c418882f100e15bc5d08aa90f0e4cec66a8c3b17ae15842ae8a0509ce13843aa8c050f261eb462f8b83107a0f2c0b8867f02be31d402b87eb1466295c4938bef1ad624047cc863b177a425c22684911855057e66a8bd7001a2394480829907fe35ac5de838f17de10f41ee89cd139e270451989bd02be1faa1e5c00d0466) (ReplayFast.packedGroup 6 0x1dcc1b584612251043602087b30f72016ca1c800d150623f475f8fab02721f043df88bb117a04340818299246e186448084dd1ad5043600694391f562a0c69e810d2eda22f400691931d7e185c90b80a4818f50e454181b5052e1fdc06385cf19ad04366c1943882070d7ca1c800d150606d414b87f70cee334466b85cf1b06031ea1c8dd5001a3eac1898985141e271c8b48b0108a229243668a830b0e249427889dd100e0b440a980ef089606344ad405b8082156c00680c7021a040c3d987bf11ae1f043dc86890cee0d5408c805b063205d402781ac82eb113c46b87b30f82336433b86892362381c0ba87852652245428c8f7882eb113c3ba8877049625cc26e84652646399c48c405b801a19dc1aa8cd90d1222fc7b28efd0c12182c027834706924c8c2078ded035a016c419886d1961016e02d859904563dbc1a94119801a040c02087b30f820434063867706aa1a243dc87bf023226c4a374119801a19dc344946f0dbe0034b329295036d040e020855b001a04642f781750206113c58a824b05261374b134103801a04642f7817f018e19d43398041021a0f9445f829319922084081402184f20082081c00d0bde22fc66483e502fe040caa987bd1641040e00685ef117e1cd41f2829302fe040c9ab87e3277217420bfc31b284504660638041001a06f416c817f02e2182c0d193e9046604643dd8418846707fca4741a3818e00340bf860b02e222f445c81bd05b200b4615810d16c601045de81a325f61a1c02787e317de07fc1199115069607b45eb83ff0512379c21e9224834700b4086800d02fe06f4063860b0c1222f42ad804118921a842a787c32c4e1664499834922de0f3a0bfc1bd001a05fc664848d117d05fe0de8041001a068c3de804f02fe1864ae990fd0b2e27720d1c1bd05b2031c020800d25f61f8c2a48618821b031c016800d0d2231cc063800d0d221a3c02082d9023223fc020802d018e0034348868f0ab60b6408c87bd01a20cb40868339117a0c64227853f0c3212dc87e961f150a068c41b4339801a022c45f410d85b2003406386790d221b04086432d91a231d20a3c3172215031e00680c7028e47da0d1c3b9278d051e1c782d9018e003406885f30c3620f441c4119a5f61f8a063c119008200b400680c7185617bc0ba8643028e0c5c9be88be82eb1dc41964147871e010416c8119005a031c6158147001a17bc30889030b2e42ac8914147801a17bc30a912306724602063c119071e18740638af9053a013c0a38901071d031e1c795f7018d05cea668c74818f1874016811916c6156c1c782d917ae068c61d80c7177a013c5f7979d0d960fbc36b92fb18ea480464240c78c3a031c9af9357034e1012063c38f0ab60b640d18317008200343b9817302ea0dcc1b584050102497c06384b5117205c40f68341067a080c30d890303124c7a25ac00d113222fa202c00d021249e4157c17100f618520bac38f0ab60b640d18317008200343b9817302ea0d940d38cd902123d920bac317008200343b9838f06de0abc0ba4173862e252c9ab817306e50ad61cf8bee83473a840064175801a05d445c81710f9e07b20bac00d117e1cdc39a807b016505ce0d186af02e605d403282b4857f1ccc15f42af871e0b94afb80c785b237b418b800d080a0d2c06984b500d20af40638cb7117e1cdc15744b580ce3aec1564405a52a4c021c7c02d023231ca1c6c0d123ee46840b84119823223720d6cc2d16ca301ca18865b03590d565d38b6d02e1046602087b90f821efc3d9800d06ea0edc1d283bd023226c4b329295036e17bc891883b065b4f3445f41b7836a161c0068139005a06dc73889eb142e25cc0c58309065a311c5f6866d0c590cb673880352a560cb45bc8be5186219fc54a8c21146e320c2ae855f0442196cbce89bf12ba1a9c4c9840507bd0cb64988be315022f8483980eb140e283c51789c70d8e279c86f835c86132d6414dcb4f04cb24c412b41b78a822eca08cc3b700821ee471a4041808223640208119036e236c00686910cee1a243468649076e0e941dd951700123d6a0fbc29b001906de08c8041001a06dc79d8c4a836f01040068fe9023250e4395800d036e30f42f888bf008207dc184800d1bc21cac6a384e1049e099470341f7823250e43958041001a0cb45e881f71aed0cb608c94390e16010418482cd8e560e3400642bf90de2012132c00d112e3302127c08501023cb20fbc00d28721c2c5e882cc836f0464a1c872b0082156c006824f1bc206dc1aa81f70f1235843ad8265244107de0208119287200343958d47148a35820dbc11928721cac020824f096a351c2658b850e1600345d182bf18de06dc5b28fc128dd06de08c870b008200346f08c071ebe2ab410d872b006a156c1c8803f0cda3fec4fb898100a6097412f81ef065a07dc17a87591aa206cc0db835d18d2207c586838f10090afe5d19439001a1cac6a384e10d461c2c26b8fc1206e342c7f48649057e378c0d688631a1d135ea1c872b001a23646ee86911f3a0f1a127c119049e2e1425ac30928710e3e43692a4871b35dc273868d071a2aea1aac72b001a17bc33b885f29d5093e126811928720104395800d0e22348c6bb4119808200d400680511e76046435284d716020d7c34c8fe919a2236446d8bd10c920dd447e88070502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12040118e350081016e0118041001a1a4402d83b107860f2e1dc909b28dd0ee600680b10aee51b21d8c00d19ba01021a0c691077a0e320bacc8902e2185202dc3412871008e020805100b6008c541817502520d041d8838f81620e3c27843b180b60104011817506822a0c19c8051025224c41af438f9ae60b4e46482d286833ba4006433995b22f9a17dd29506bd05d60119295001a010409c804100462a0c02d817484670bfc23d41b7801a1a444dd91bf025233747d8810d052e0dd458081a3ab4e065e1ed8c7c8047008c01e804104660bec081805b05b23d4c21d8dd500a206d401a800d036e26c42c394a31b12481c324868d0fba065c19c8c4704ae30a448e81a318b90ce600680410d1a19240da803d06820ce43bd83b1071e30d43668c4287632fe43668bfa871f0c5c2809763144628a44c9898b0c4a037c6b38269283a0ffc1ef86a70c6d0ce619c9726868308f46104339806a3f1c7384197989e308c7d18fc717f9008e01e804104660bec081859b00b60b647a9843b1baa01440da8035001a27747d58d83009e118440385870fee04345248cd106be2c042b0855d0d9a0c4c5038a0f143628bc4e380230d8e279c3f5894910c20a3414788c912a626745a480ef0366065a0bac35f00a205d43fb42fb801a3c0c02042338082016c11982d980a200343448bf3120223f409c82c91d7e26ec7d5842e85a348bc5e281a714190ab61548051262908ce02084f100a2016c119804f05331fdc492835e84673904020405b80b6240209dc4e7157641ac3e590ff0c36398c09d422b84ae300c336943480b7016c020800d03ae01446d194d883af1a2479d8901260e23f201bd19100a234842aa8037008506f6006919100a206f455d8d21262215520dec08b0019016e0208dd505b2014401e8035001a02c49d48d2319aa3f4402d8b9718622fec0de91910b52022e04584e1239506f602080b1007a310c5f28051036a161c01a800d1ea6040c610843b142e251c7d88a2316b2264c58891ce80b701044808051001a3f440da8d23275202c46ea803d11fa4c840de891d00b630d43668c24837b01040da803d006a5e9402d82571852068e8e78c0280b739c402d823c820702c47a9805112e63df455b408b8bde472c6668a4280b7187401a85010ca639bc48e89310ef5010602d943d11fa00b4006805b2a7250f47e88c6719aa2f5c0458041187600f462f8aa9100e357c412817718da240442083ff030a061c2148bef1642425c6158103170609dc6028b41144628bc0d1828f0fd5040e016800d212e30ac5f783ff1fa2319c4208aa9006a0bec081817103ae068c5118a3908d2224460285c31a59068e420855d0ac2264c51789e70fd6267414683df08820d72081c02d001a425c615803527ae186430a80f7180a132c3248b630a020fe45a0408b805a016ca9c943d079623f202dc02d00b60a4c14c888700b60a4c248805b052600b4582802d001a016c149929518ce221c05e88fd020600f462f84811642589c2cb8595011656843088b630d0e19cc6028c2b222636f470b408b801a22f40b885ef011643bc3058687222608cc6de946a8207016c149802d007a317c0068b83034622e445e81710bde040c5f782d1277231b423b8b21252a23f4480962718ce165442081bd1da62bc4b5a8f7f26b6026a0d1c02d00b60a4c1568d6f18da10941158b831b86240c63a81a3177a13340f18aec855b0ab402d8293005a00f462f8035001a4ee463683392b4235c44ee90fd085a4a542cb859518ce184442086490d0e19cc8898c0518561c943658fc68673016c14993b916410cb637f8f0e845739dc11542d180b60a4c02782adaba6016c97d8292845700b402d829304560a6697d8c6c8457016c149802d007a317c5c18bbd034631d46e18bef037a210494a8c66837b00b45de805b052600f462f80351c3e28ac4e396872bee2f5a0d1c02d007a317c112805b18aa3b2451589c7020658645f7410380b6013c14940c78bde41f202dc02d05b231ca020c02d18e600b400680412cca54e2020d33b001900f6006803d02e200b4063804100b654e43d88103287900f6016805b018e54e4a1e803d00821ec4081cd69001a574c47e86e70e9e186201ec103008200b402d80c72a721ec43da943d001a22f42f78c2b0346335447e89011abe20bc9838429030a192459095d30d162d8c0de8773007906f65f78bd7177a285c83d979c807b1cac94589dd19aa0ab401e41a3906223f2081c02d018e016ca9c8fd12879031e02d80410f661ee43fb800d02061a241af8761018e24c413c410391ba031c02d80410f6650e43dc87c10ab6003408188bb117a06f41e3822b03460d7c5f9813e8347016c02087b3018e1ee40d1427995b23faa115c00d12021284ac48ca3293a10ba0dec00d037a50e2081c0410f66016c0069439018e1ee408181bd87623ce40dbc35f03471fdc08cc11912622e32081c0410f66016c0069439018e1f043dc87f70f7e0f1c08185f311fa24048c982c90c36061c2178bf306be05d6b92811991923802086cb9d11923142081c00d117e508c39a85b2818f016c02087b30f721f043df800d1f5604340818d3d018e33442f791812245031ea1c800d1f5604e41af8d83018d040e08680410f66016c00694391f5604e41af87b90fee1f043df88d70206) (ReplayFast.packedGroup 6 0x19dc001803d064201840998e9f1fe61ecc18a432183d2003433b8d351c690c568ab90d0807b00346b181e900060edc01e88e51c6900f61db800d03d200f2154c95f03d2050c001946f11ca222a125cd09001907a6011800d0cee01440f48eb5021e426ca1c41e9801a19dc0f487d311b107a6028824b0046003433b80030dbe016c27a8d0b170a2efc001803518c208943b48a2b138e0d5cba488f10ae5016e0068677116a11d2011c00d0cee008c84d800d0cee34f402d8e3481d315dc69e8e3480b7003433b8003116a014469e805b1d060c5202dc00311ca014400686772e11010602887450005008e00686770006008c02888e51a7a00f617694d88047003433b94a4800700d4006803d0082008c02d8003055203a4a1c8bbf074a0c841e58d63180e2d94625866d28720e946308c2d03d250c44d9821b1a222f1417f83691ea107a66038b65189619b4a1c800d001247b41d881e90436238c0b843cb80460aa4603805b16ca0c84625866d01d250e40018bbf008200f401a92a500120f2c1d8821b05ee38d21e5c023008203a4a1c8003177e0e946b1800c864303a40118003177e50e402082b7801a03c63448d8881d3000c0118bbf00b6008c020803d0ab600340748731199a0c842f780f11b9e2ca4a9787fb2a9a200cb9d81e51f8a1d74274860d00d20adc17f83ab086208cc1b9894b1c520422119c23310e611c217fc321129d0ade1d291a081e3003402080e9199a17bc2f882a900b6008c01e803516ca31846038c69185a583c61e865b196613c405883f9107e03c481b91ed0f8a0bfa074c02300820adc1d580e907950fe65b28c61180e30b46f191ce87df13c45b28c61180e30b4a499431239d03a602082b707f21cbc04c855b007a0aa4006817101160fbc1d783a507561a244f58023170a002407442ffaf360922074c023187a0104006868918961924154805b007a00d45568b6518c231a461682ff0762157c2b080e90f490fe61d783a5001a05c48988cc087df00343968dcf19821fec58a85bd0a490ade02097f1056d0ec66308c07185a378c4d942b7801a00f402082a9011605c4011855b056e1a241d8872f162a138473b85251fb216f42dd87c5122a4a921d8c041001a00f415b86890c920aa404581710046032c66091e701be555c1d8874d29562e1417f8c4a8763003401e80cb23ce555c04f42ff8552016c011803d006a2ab45b28c61180e30b4b078ba3007e18948838a0b141e28244c085331a0612cc20342b7801a05c446f82b70196571430842b79ab20032154c041001a348c020800d0006008c5df868d294907a618b83a5001a22fca888f4703d208a603d8ffd24f107a608481e925e907de27390ff1a99000e0118041001a000ca1c8d23001a01040fb834f007a016c8fd41f78046301c01e8c6100b62d940019439056e010401a855b185a583c7478a0b198651144a3872d1b9e397a0d6c7cb03ed000e02082b70046000c71a411d9d3e472c05a811d21a1000e15b81ad004601040068e5b076e2e1415492a50046312c02d8b65180e19b415b8c6f0b9e00f46308041006a00340048c3d1ac630b4b078de301d641cc88390711c2e10cc7378985045212cc2c28563107e27e41fd89170006161c21d81b302a6256a15bc1ad0046010415b8ed917090ade0d6805b0046010401e8035001a0adc17f85770f8a0ec456a8b6518c2236461695170c921a34004960f180e378c7228e2b1cdd0ec617f87c5001a07dc022843717090bfea1c836917090ade0d680230082003433b82b72872355c5c242b7808207f60068677213506b602d8023008200f40d6829103f9092e125800c852300345b28bf118c24c146038dc1185a092e89b91cb1fd250e427484e129e107f602080231c6a07f4126805b007a00d42ad800d16ca3184112824b1a6a192433b868d2c1e45f4616424b98c238d41a7800d28721cb46e78d230ff6200c43e8a930bde07ac3ae88bf05fe36dc86841fd80b6008c020803d006a00340da8e3516ca31841c282251c3e28ac4e3835b01be03ac61686771a6a50e469190d1239506b60118041090206b471a41e3801a1f2c0fb8554835b06b402d834f1e86008c020803d006a003412582b7260a006e630834f090209340f18a2b138e333c2c3801b0639078e6308225069e09340f1800d1c3e1da441f84f5122a245c0d5831d0bde19dc148801b0c86019c0fe8107255a36dc55542b798c20894278949324623682125c041001a1f147f48041007a008c02d834f049a12040f187c503ee0c72124c9150bca16c49b441e3801a50e41e387c51576361c18e41ad849a010401e855b076206b43968dcf0f8a3f14401881b152506b61d8805b069e3d0c240824d0046010401e80350ab60034a1c8c61044a0fbc4df89c31326330c70f8769107e13d41248819102e3c1c06982b7035a02c47959305122e285c14886fc835b50e4240834f001a13c422381ad089e092c26c8291063906b6a1c82b70b0e00347aa81e307fe4c841ee8289100a22e495386150d1a06b20f1caab0696078c6f68804856f0c64672841715550926240834f001a1fec3ff88bb0e721cec1448ded00f60d2c56883ff07f213c422383dd0b0e0a941248dd107c60adc46b8efa87f30ffc3ff8dfd122e0f8c2c343ef844a333c65c8da10b0e10ecaed84f08763)) (q (ReplayFast.packedGroup 6 0x10427888e5009203bc5c28c07001a04cc7d58b65007e02c4625866d2872002461e8023116600d46168ba3072208a481b87c5177e00f4839880110c635dc50584f504364d9a114c003008213c4472804901de2e1400681331f562d945d18391004630b4a1c80b11896002461e88ed006a06d41fc87b3059a345c10d84b1177d04ce001804109e2239471a8003008213c407788e5009250e43e2800d21361a4446d83c7116602c4441882702660024011803504520fe2099c863026508a60248003008213c44728ba3001a50e484d869116ca23c42c38009187a008c6168bf112c61f1407788b30162220c41388db078e19245c288ed18d2158439f855f006a180c41f813318c20c4442884d513c62572099c0b1116620048f58fb726d103be001804109e223940249439016223c42c38009004600348ff8ec101de47b45df8c2d1bc606fc5f840ef8006010427888e5009250e40588a4c8093000c02084f111da23940588009004600d400680490d2203bc1b481b50af60fe2077c003008213c44728023185a04cc1d2800d00921a443248003008213c447280b10012008c45b803501de12fc90387c50762086c68888e304522b42077c003008213c447280b10012008c6f180350006010427888ed036a23940248c070c923f1c6308e3500460034024869102662db41d2804109e2000c45a88b30ab634a442b82f701de1ecc3bc93231e263d42099c003008213c44728c07008213c400188e5177e04cc00680490d221924001804109e2239405880090046312c5c28b65070a00fc0758de31c16283c4c08713024104ce02084f1000623940118c2c8093000c02084f111ca02c40048023001a34d46c48133009203b66258c2d180e194c7ad40499aae38d2020c023000622dc45a88b30ab600340248041074a03b40f482470f663ec45b68ad100f62f143bc84c90c1e23720cec8b724e606740cd836c81df2db400181e9097e0e9445b88b51166156c00694f5013a183c03d84c9178a1464120908d26e6003c9a0819b094503b60248041240e012402083a5004600d400680ed01de0a143e287d3185a312c63086d3180e194c4d9821b1a223374168428581de03b495140ef80920adc02040ed809201041d2800d14fe01240068fb1120e012402089eb01d301441d284cd0b5609d42f640418092000c07680e900a20104123824b01de5432125c051116a00343448d3d0c2a237430883af0fba24bc3a7908881df010407480510006239c0da88e901da01244838023006a3e540778d3d0c9250d44928b591842473c62142478092241c0068f3b1a2e27aa0f4c3af0f823b1a020c04901d207a402882990f66345c02041e98ec2014400686891a7a3cec6838279026f249c3fb40e9809250e400681370d1203a209bc907195a03be48389ea81db393c024c907001a03b4077804900a23eaca6c404981da000c006804902671a4445a91f681df03b400188b7001a03bc099804980922efa099c393021d03be0068691116a014430a861119ba04dc9f390a681db008c00180ed01de23a461640ef801a07a401180ed18421a245d78b55000600d460f813300a2239c0778c29036a23744e1892719862f8472d83c119a2341cadd4133804603b461640ef801a1a24546800300a2239c4758c29184e161c46e855f0ac211341ba835706b2114c0718227184a341c6688d35196903b60f480230006003412380ef049604cc02888e711d603b40da858717f62fe422686890dae2374485837514aa27046654133848e008c099424b848e008c00188e9026503be12381e900462d445b280ed8006003402888e711d223ac0da8587089a092c5368b5916be2d5c3448f3b0abe158436b88dd12160dd452a89c11f7e0d5c4db80ef01da2d743e08b47043a0884159424b800623a4016865b0496391c49386d70111092e00188eb0b0e113402888e7036a23a445a800d04960a143448615016a0a448ba83388523196c075890711ba0dd41e08ccb138a25fc4c5811f1c1600fc3024285920e2e5c7ca94b68497000c475858700a2239c0da88e9116e00d4006824b1cb616ac1db91671a5209d4626424b8cb62f8c12586d7239e2fa2125c00d17ca2f8c34486d723b2181c5b7424783d2000c01a800d16962eac5d98689177e014447388e91e762eec0da8bb10dae473c5db87b3160234d44938ba883d307a45df8051124a2eea0f4c70b03d2091c028950c848f301c0f4c1e90046091c099c1330091091e32986d30006014447388eb036a161c226890b14aa2614705892504ad07a60118c2d00a25142099c00d02661a2469a88d917e238d43dc87d32b1904ce48392a5189627ac1b489291a522e143dc82908093241c011800311660034a1c80490f6604cc5b28d07244219243448375254a27ac76c8c2d28621cf46bb4133a87201243d98023001a3f041234049a872241c00680490aee1f140998fc113d504ce00694390aee008c01a803d07de2e1414295168093301ca1c80230006003409991ff16ca01242c3844d17460dec630862b18590126006943923fe23dc47a80488267241c011800d170a51b47d5803d8ea23182011c00d0cee008c154803d026645741259438826700f40f4800d000623947f484f102661ecc18ac2ed053104ce154802323f60032030c44d032d00f61548023001a) (ReplayFast.packedGroup 6 0x1a1c9eb86110c2a54e426c84e300f6249ca278bee80e3093401e8023005a000c08d88e518ea210c0a78c2b11d230ec36b855d0abe23ac5eb81d9110e2aa410195392ba60acc9bf8d5f02ee01c45478a07130a28bc52a89e712c2242a038c02d0046080ca9c811b007a221c00188e52ba60934159937f1abe05dc4038b6317420e4401f8c751086053c61588e918761b5c2ae85610abe23ac5eb8aa9006a039421a87eb146228cc4e9807114ae098448582f912c10ace45a88b3001a0aa603284e900ee082690b8618840700b401180030236239463a8b6303b2053c61588eb17ae23a461d86d70c0e2ef4126802d004600d40a78c2b000623a461d88e518ea07644508c5f0a5200f444395d31b7e160426687e3058e3bbc10941d98c9205cc011802d029e30ac01e8003116e22d400681d9023623a447588e50c2a30ec5eb8c750c221b5c10495392b422d8c14e860109b210ac03d8203068a0dd412a8bbd099a532212ac44d1c3a332a104c0230006046c32488b5001a05cc308861511ca053c01e888727ae13a414e80cf1abe1e8a0ecc03d110e1f940118003005a015c68d4173807a008c001802d0ba5053e01e8023000600b42e981730412053c01e88870fca008c00188b7116a22cc006867303b250f457e93491922019c1079623057a18541648f91068a034439090ef11865004956832f0a0e23e48d183f283b300343398173005a008c01e8003116a239463a861109d207646af82a882e700b4011814f007a000c45b88b5001a0a4ca9c88e518ea05cc33995a10c22249c5f78dbf2326165c00c84b700562bb426691228413008c01e88870006095414988e50c7600f4011802d0006095414988e518ea053c44387e32a7222d4006867315fa184410480690b2e1942104c00d0ce622d430893c900ce082421590ab2b0a448a154d37f29910956011803d110e000c45a800d023623940b98673045f1844274874f0f4507660068673029e00f44438b3282e72394443863a829f000c45a800d0cea3534006803d0046000c01682932a72053c4728c5f18ea38fc69981a9124e2fbcb5e81730c02425c6df92ad058e13320a7c761029e008c01682932a72003419986f4829f00f4011802d00060a4c4728c7511d62f5ca9c800d0cea221c3f288b7116a22cc01a88fb0c2a41fc8b684d9058e0af403d834503da0dd410d822f1456271c04a8927056a2ef201ec003001a053c0ec8ff1005a008c006800318da053c0ec8675007a2fbc1499539084a09544824299a05a38fc69987bb10ca4e1212ac82d22d907660a7802d004600f45f78c6d001a046c0ec9539084a0954142d3a3120909560168023007a2fbc0ec95390006046c636825500fe109445b88b5001a58f4482882b1306034ca4f861925de084a12ac02d0006008c08d8d25007a2fbc0ec9539084a239463a88eb17ae31b445b8035001a317c482882b130600ac0698b8327d2091c5de41d9823600b40118c6d007a2fbc0a788250b0207649bf42479c36292a0ecc825000622d42ad800d07d613a42f085ea829f046c0168023007a2fbc0a78bd703b2091c6028c2b18da000c01a800d11d223940448c7501ba317c4508649053a514c0e690c3209d037641280dc848f008c0168c2b18da000c45b800d052654e447488e50112109463a94090dae0a741238251805620ac4824247805a008ca9c800d000622dc149842528122d8c4728c7518562e0c3038905177a58f44159083289e084c26641d9804600b4615803d17de31b400188b70ab600340ec82932a7223a447280890d72109463a802b28121b5c5c18943212218020ecc02d004631b400188b3001a389c639414f800623ac08dc02d004631ca01ec02d0046000c240803d17ae23ac4789292807b00b4011803d088631d401680230236000a01ec02d0046000c01e8d1a8237239463940498f8e290201ec02d0046000c01e88e918e500f601e890707a61204016802318da1f9400188b5001a30ec47c8049029e27344c9897b00e227044f8898514a60a14485884d18be046cad0933d2a721ec47e1411b805a008c6368003120e091c5c1884d18be215441f800d187615742af870b090222cc01a8b63072e046c61581d9180a0a7401f92191dfe214c27a8a0122021e1412a8c5504361d0412e41d9a3821eec2f182f126d1046e016802316c6317c0068481000622d445980350ab619cc84b91490c2202d460284cb007e046c06f86410c861bbc27a9273134214c208dc3971f7e046c24581b104a20762142c6cb0dae30ac33990971b3a1c8c092819b24e5091e0118003116a22cc016800d107e213462f87bd21b61dfc5de821b1c4602545d083812b422d8a0a7c02d00462aa41ef83dd029e054c09bc28d05160d72024c00d0046000c45b88b5005a0ffc200890517422094416882b13064e8c2d386010d06034c6158b63053a00641a586d71c8e084caef8bbc807b00b4a4a802380060034011803d0092239c47588e50b0e13c409989eb001a1a3401e88e711d6161c47284f1026604dc4dd88b51e7608a42a3861084532bf487741378b0e04cc0288137067104ce028800d0d1a34f469a88dd1f4a408c58087f7021a0dd414b844d034501260068003004600f434694391a6a008c02480ef8fa238d2024c02300830f5c006403d8d1a22d46a640238006))) (q (q (ReplayFast.packedGroup 6 0x2405c801f01ca1d8471a811d0e0e089e6b18fe907821f7208ece350172007c62b80e518de301c3cf80b118962d943368009003a2ab46f18c2d239e4b344d9883f109609845038a0b07f611844d68a090b0e2efc72b84cf00061aa40a98155044d0396630800d180e02e400f8e3516ca02c46258009003a0b0c634886d11da0394505811c85872d946958b85007e02c46258009003a1b143638c6f18ae1e7c7af8aad0fca20240da82cf19c628c451789f11d5228e443b887902ae22440078c2d05f20bd416142cf98ae20245b28d2b170a00fc0588c4b0012007436286c70f3e2ab400191e9146228bc4f88ea9147221dc43c81571122003c61682f9059e0b0e0c58d030bd108be00191e882af21e47f48f9f0eea4c3a08ed1b1122e24542308f9f177e044e8398c2c81cb01ac5c2803f18de315c3cf80b1189619b47af8d43141214d427a8ab30436044c0728bc317e1044e5c28ba32a0a0e4412e40b9817229845f840b998de02c4a2e401f80522e14058800916ca007c5f88075022602e43834113872e02c46258c070cda31bc3d68f5f0012007463092d10e0e30b408e91cb12fa132cac7401f8162312c6038b650cda00a45c28c6f0f5a3d7c004801d022631849688c2d03d631a40068d6323960eac2658bbf1ff6007c63e41138162312c004801d0e0602e60148b85180e31bc3d680b11ebe02e45d187b30e56312c004801d1a1230b46bb86530436351c265811316ca00fc1c88ffb13da27dc4b2805320e638345df8d1717e1044e7d58e3481731ecc0148b85180e02c462580091a52024c5f88c6f00da0d045b2866d02263fa47ad406d8162197a014c009005202c438340299d821f341c08029058638d2014c009003a0e0461680b11bc6312c60387cd045e2d943368ec100ea2fc4a948c61140e283c4c2960f135a26044e397f127a238845df802929ce2e8c0df80eb00da02e421d82d717b204846fb883f251214ac001896902ad0e063e68fe886bb23c4040846f10f50c6e18d9098868b3a5439587b325610cce48e8c46865f23c47294321988a309c188c6d30d9a13c4004801c85e34d841788d6c810f5c2c1d58d172eee021c1b5836d2d6a3722178c8b308c6119400787b910024b3c6ee82a1092a102a16ec4650d610b4694385210b7a1fea0b4d4812a7104d647d8187059201a47b585950e3e067c2cb86110be605c409a935b1b86485a09ac71f033e061c034816901a204d42178f4f23360bf47b6427f97ba248c6044233919e09fc11940c589ce4fcc45c80c4859b423c6b7427f919e31e457c80d10c92320413f86550c36139c15bc8c1188109fe610892b04fe30a2141c5130bb2155a13fcc21185a4d444908377185d08ce4628af4803b02240588c31046630e420f801d011230f46e18a4881cb07544768d29076e34d413f868d0fba446423280e51ef109fe1db80b1128244b413f88ef07f502264678089056e30c4278801d1866249c5f182831cb63fda15ec3ab12e2115452d9382856f233c8948089811230f2141c01d1491098641f8b2d036908be1e2909283df20fc64f81b482270e9408991df03de05c43348dfa827b08343e683bb05060a1c16e813d230a37d49ce401d845e13c400e8be3119e30f44938088845f08bc119c051187908be0588c31003a2f8c4988c3882e73cac0b9418f831e3a02101c1eb11da3e1c05884611f3505de3d98d171a52341c3958ec12362433c0bb8fcd0486381c6a386092845063e10a9118803b30f400e80b11862233c0c7401d919e08cc61c8089040600741174203846630e43e288db07862d5c2408f73040630d47608b7717f200346e08fe9183d08ce1018c351d822ddc1378bf9001a3eac5ab8233076e34d472d8d630c9230c460f8f950a023d848eb89ec846709845ca8ec104de00347d58203186a13c45bb82b517620de415b8587089a08ca15bcb951d822ddc5ab8391040630d415a8bb1044a2fe40068dc10d12307c84f8b4521a2138406f8e5d06b63adc61b42b5a19a0032130c4f1124a30c2101c4f11d82233c3d992211a0e34a468b8375078619241018c31187a24940444233832e2a8c61e422f9a461c1a101cb9517622d5c3d9872b16ee002c79d8d4b17f2303479e8d77007e086c6eb41d991ca02c402884611a0a34f47bb93911f3e18cc1758704831f30ec044893117c624944ba84f082ef1cac3d98d770f023e7c6c741739fce24541198918829f0c64749411b810a020425e40e58b6e16ec5424071a8f6063ca6840358e2a5c9c0288c5c805b1cac766875880471ec42c74003805a000c011803518ce239c639403dad5613a40154035800622d40068173006a1a2c8fb8173001a00d4345803d110e008c00188b5005a50f4a9c88e5045e233201ac1d9004600b40a78c2b007a221c3f28003116e22cc01a8b63023623a447588e518762f5c63a86d7108601c45c180e5180a228462f81772a722e843db8203177a3d2416a8c8b0b7a3f2a101c37b04a905de0168023006a053c6158003023623a461d88e518ea07640728c051142317c0388b83007a221c03f95d281cb00b40118071170600340b9811b0006239401e8887116a1a1c9eb86112a721364271906f2ba501c601e8023005a000c08d88e518ea053c61588e918761b5c4758bd7001a05cc5b181d9116a181c5de8071180a) (ReplayFast.packedGroup 6 0x2e028800b0d2602c446c87cb0fae23741ba80751a6a2a0cad3878709e202e46328b8117760f6c7eb40b98d2623643e580751a6a2a0c086869311b21f2c3eb80751a6a0a5c005869311b21f2c46e83751a6a569c05c8197176902e63498d35126a002c34988d90f9623741ba8d35034501d6058800b0d2623741ba88d90fae1e1c2788051078e26c494a8587203e016c76d901f00b6249c63296cf17025d4c5dd405b97d62fb45d48be9032e2dba026c003153d006e006801b260a026200dc04d00b601d460391fb009a2efc02d8c6100ea2d94616801b1b822e1200dc09900363b643e988d90d12545a026c04d0172312c07894388173006c63b870b0172192469e841c81731c2c02d8c610036026403a8b65009a315c63b8aad2a2e47b469e8d17260a0eac5c286770f0e301cb078c2d286200fc8eb897713da37a42e280b91416330c42c87690436087c17f85ff080e2e8c6888bc51ea102e630f8c2c80db214c430405b81321ee402d8d2900d9016e04c8bcd00b50266026801b29724a92048c68d11c101d68df8fb100e9021e2dd836f0356024203acfab0d22006c036810f077a3d12036d439009b01341dc805b009b01b4137801b00ea318402680b9254a40dc76c8bbf170a236c1e18750809b01d4630806d04de3b045c2804d183643347d58086809b01d400d80990f8a2afc1378c0718c23b045c2879b00da583c0268c7718c630b4b378a0b130a330c52a890b0ed610ec10d8225177e0eacb7c922f06e22d945d1803f017e0e4406f905a81333b045c2807518c201b413797331a2e021e3a88bbe80eb01b4616826f180e1ecc3958075177e3b045c280991e7634a4b998c1b174635dc8b48b652dee021a04ccec1170a01d45df872b0f66006c026808900da30b41378c4b1a520fa47e08d7722d22d9410d84b080eb1ecc68b404d80ea026400d92a501ca31843958075013202e47e08b6500da30b41378c4b003650c463b90371db234a46ee8bbf174635dc1ba80eb043601341ad84f51382343c94b8a55107e04b4a89890a81cb01d404c80b91f8201b4137801b254a40dc76c88f28173006ca104099a5823cea03ac06d185a09bc6038c1b029219343d9872b00ea3b046949733170a236c68b8ba31aee2d941ba8bbf010f086c07597ea80eb0524036826f07d101b60fe800d18de09bc603801b18ee2ab433b8e351e522e143d6806d229a3cec86681431746472c3d992c1177e45a45b28d7f09c21d1c8688c61157e0224112803f01be36dc083923d06b63d9404c81f3138627046a18cc314aa097ca4b876b05ea23d44e595130dba242a036c01b2549016e00d951680831a3409d4029ad96479a00fc2e32161006e00f80410035007e00d80b11896002400e87bf0f961f5c3e88c6118ae2e14637801f177e00a46348c7d1452262c4648ba328de4c541db8b650d0a044a014c01b0fa238d400d87d7170a1efc630801f177e08940588c4b001200740f58c2d005223740ac83c309622d92014c3f10035007e00d87bf0fa21f5c3e5801f07565c2c3428cf50052080c0ea402988c202c404388b72721007e077801b8162312c0048c07003e006c6f18c2d0ca601b45c280290f0e1f143dc8c5718c254a44d98a0f043608944c088c9177e2e8c6c482f71a222fc406f805b16ca1a4408b402980da2e1401488b50162312c603801b185a194c0048de3003e236446d837501723e8468b8b650d3601d401f80e518c254a4b07879b1416283c504898120ba27d409140e59a2e22cc0588863100247ac2f28519020102e646c894d003630b45df801f0052236c1ba806d116602c46258c070ca6002400e8b651eb641cc07580e5141e218c3bf89c71dcd01b601488f10b0e002400d8c2d0162378c00f87d31aba47b446d8bf1177e0f140df4029803e01b41b48029287101b6036801b003e02e407282f1090a3774b5284951e39039600d8c6111b6345c1e188f281732e1403680b11896301c00d8c2d0ca600246f1801f01723184a94879b1416330c072831d2f36092441f894681cb253446c40b98162218c6b6811b049101b60588c4b180e006c61686530012378c00f87870fa61f143dc8b8518ae3184a94960f1366283c737821b044a260441f8bbf004e2fc44648ba3074a344406f805b16ca337408b405b807e173200dc01f00da02e400d883f10d221ac0078f9f00b62464b54846f0b0e1c443c387d30a99016e00f801b10d63e7c434800f107e01b405c88f1121e161c38887870fa615340828ced1a6e532a00dc711003e01b400d88f10162002402d891101ca5a043838d6306ca33b202dc01f0fa62e143e2806d0172318400d88f10b0e22dc5f88c0712363e7c08e8bbf0806016a08ed439203a0e9469b8d6320aa4b2202dc01f0f8a315c4648ba31c4a016a072c01f0f8a315c3e98b8500da02e463088f10b0e22d45f88c07122211c45df929b119213d45d1863f0c8e08dc71288d7020e5a5c7a8401b803e01b405c8bf10162245475989171f3e11c416f8bbf2f221e1c3e987c5170a315c4648ba31c4a006a05cc0b10f72218c6ee8d0b0172039445989151d661c04318910481cb27a43bf89952f2209ac2f240b990c6342c242891b0c622002036c01f0cc222cc0368c610f72342c4f4880110c65a94318891a80db257c3b0806d0cee34f48fd401f8162)) (q (ReplayFast.packedGroup 6 0x864155414d8f6a1cac04c8d4d0d1e010c2738d75087e05040a68d5f0c3203240f093990132353434693d700e105363da872b0132139c0a6820914063fd20a0c09927ae139c3da872b087e05042c685ad2ed508263da84e71aea081c04c872b087e5f8430c82ef0b1a01ea0a6c7b50e5602646a6868f09ce32846ba843f17963f640f0814d2fc208220a6c7b50e56026421f877f0fe622fa04cc4e70132186c13787b504c21cac45a843f0d1a1a1c148882f029a2c82148c68d287909be3da826104d71cac21f882517a250f204cce6309ce32843da8d7504c22f2c9378ea7117a1cac21f860b04de09ac04c80cf2b4a4434238956c81331ed4395843f1cc6139c6508d7504c22f2c937860b04de05c445a9217030e240404c943c84df139c08a8895019e49fa135c60b1cc6139c3da8261116a1cac21f826b02762f446b486e70ae22314ae3426b84de1ed4a1e826189ce05c41038d7480fb0ecc03e424b8e6232f20cfc0650ce62cca0c7c10f177a063c4628b8927722efa0c7cbbb177e043c5de88e5125a2ea44ba804f160105de39988ed031d043e5df824b001a043c346819f176a34d449a4163942e040a087c051177605dc5e080b1176600245d8819f001a058c5db810f16d609845a58bab0fba4b447f48bae82ef2efc0288bbb001605da0cfcbbf001a058c5db8261021e010c5b58b4b00a2002c5dd8bb304922eac0cf800917624b448fd8bae8493002c02885550d1a139c81f8610833f002c5d9805126362eea0b1c00b02c505de4928bb282c721c41258bb30492043c4438925177e2f0447284651232067c0bb83b702c505de5d98925178209245df88e5049611946ea8b8911922ed40bb8bd106622eb2124c7db1776092c5df800b04922ecc4928bc111ca25cc43b83530b76343c6e18b008493092c3ed8bbb177e002c8dc931b1765043e005810f1a56226a087c10f00162eca087c70b049609246d9810f177d09261248677251d043e1249191175e01445dd826107822a0c048810e84c300347d5824b8016226a124cbad0016052419840c58d1e031211bc4e91c79080e27b922283fb53a459094a922f6284c97d816883e711bc236800f10d211ac40a8f310b6e1ffc1f18d5283af3acc598800f1f3e5f120ead2fb116a56848bd41bfa6720a8400741ab873a3ffa03ec20d21e24e8495c875b0b2e22dc227941109b613848f284b7008a5d3414388ff1e960c34bf0886d00fa505a0d1c0030fd105be8938350813702c423184650136003c0e584990bb6583408a89830525026e2318465001e176c04d4143916e40ba09dcd5f019e186a09cc7c709ce1a1c2f18bc924fd04b61cf85e10bb642bc833411d801a045e0e6868b218658f498e82cc815719d49fd401189d2138427385ef00120044476872d117e0b44055411380ce3a8a083c72b0f66352c68b810681ff285c07f8a9081e34e4c7cf40ef90ee21e499a8471001e376c9b2921d1d5e432c32340e588e202fe609851d243a02261b3864680eb1f745e9813e80b7006c46e805b001a184445a817112020cfc0c3921680b7006c00580510e8a237446c890111fa0cfc0c3874f246e464a005c05b220602fc04485870016006c0288b9f001a37540288c0300ea02c42788689182a23746c48c29077613445dd40bf80b6120400d800b00ea0cac07280bf0019039602d80b109e2249c24140898112006a02dc01b0112016a05cc8eb154e105415e408991d6128466a82d880b7006c005805100b6022405c82ed001902e68a08d4b0f66003403a91fa8113006c005858700b602e407780b11baa022403a84f101e203945cc8b5b17fa308c5da837b199603ac32d90f481cb02c46ea808900a22a0c0da84f100ea3b046b488b3020e018436b945f021e11344858a55144a03947c29406821f2ee45a58bab1c2e2eda072c0b109e2375404486d71ad222d476080751382261437b86492bc65a44072856f0c2101865c98c2718522ebc5ba8c251f0a0182083cec10f663cec73a40f18036002c15a805a81df02c46ea8089150601d42788d351a5245343248787020e2ff46118c5101e222840b784cd01de313a083c3b700a23b040b181cb1abe36fa078c64900ea02c42788bb516b6308c284860702de2dea05cc0b91cb60032077cb6d15da36fa05cc73f01623754278858700ea0144006813905da1a2486688b50c2a02d466b88c916922e4c1488b8880b7375403a8b4f17ba161c05884f100a2022405c929517d603bc5f393d1121a13945b78bdf0cce03c436f8ba9203e016c3d98d4b090e2f82078c0b109e23624903867d1fd622845f040ef8162022439f92af252a1cfc02881b500ea2d3c05884f105da1a245f088dd1b121b5c1ba8255175102e65c680b911922f9c00680e5920222d479d86891e5e241205cc0751cca02e45f396d517be02fe0eb8f3b0d121ecc125917481731cfc463807517be04e4344923f116a061c91b8ac880eb1a5c2a188dd078601d419c8051220604a203ac69711ba0f0c1ba96f90162014489e812909e233546838fd1203e249c02d400b8036014434988d911ba1f2c0058543078604a4028838e80171a4c00d800b2cfa23643e580510fee002c3498d3d2cfa02c427880511ae602c427886931a7a23643e582d280171a4c46c87cb016213c403a8d350016360c2c3844d1601) (q (ReplayFast.packedGroup 6 0x30840e9811117ca2a5402085870f820e04004801d00d6311446c870f0af619240878c83146e2e5c35d80eb137e2714200896311961b544c9898b181e0f741ef9023051e05545fd90dd13e5074e0058b5903a63734005823d0036310c0f789ea847b074c005913f16b1074e006801b00162d6411e81d306822844156423d80162d6400d805104ae2f944678b97047a310c493831d03de3ec430e810f119200446918c40847b002c5ac86911a0e0d7a11dd4fb04e107be0058b5903de46fc00641ef80a21d840058e4f01fe3f4498a835e82e70104005823d1842310c5bc8bfb172e2d641f3803f0a02196c4648c4106a6311c15c86cb003623940b981ef06420c94511823b000628bc4468f668573385c6228fd1003508f611e89311822317211ec23d05030d4cbd3423d926208f4004801d259a282c661801b00a25d3c5cf88c913fe3f440da8946847b0d4c60141e1801200740058be516de2fa45ee8be1259a006c505805114122fb47d88f61169d022e30e81570022043c1a98e3511ca022a0d9c3531c6a2394006808b9fd2022c3ee4163874a23946b188dd240e1a1417c862f0a89055e1a9800b2f49029612b83971701004600881570149057e145815e82af0d4c0ab822702b325d400d415786a602c48c88b6f16f204a64988b80814b00441a980b1184230a4052823c81ff01044728162814b2dd4760801b1b863342008c24d01620d3c094815701fe5ea447680410bde19dc0ac872d1b9e00441f086170eba07844fe92090149056633b89fb01ff23b405880411e56217407f82f1122e17bc33b8f9f05ca4134308415786a204a612680b1069e010400d805111ca06d40948f53020610eca5191651f56370c8b4412980a206d4028824d1fd21f7433b81590bde5d3c1128041069e1d9c51589c7121a0d6c06f834527da203a073c34f188a320c0cb40a98366039c225815306b627044ad40418036360c020800b0152043c15c833102520a040ab8beb17d22f945b7801b06f201445f6819708763d4c8944041801a006c020868d0d22002c19881290502055c0288d83071f2f843bd8beb17d22fb45a78e1717b9010600582b906560cc4140812902ae006c028928f17c21dec5f58be917da23741e28b4f1c2e2f7402083388573002c1a9838e83bf077c15c438f82520a040ab838f07224a94478845b27210e466c1838f86622e344d88e3486631204005833106a638d44d8944a86630d4c1958481001627ac478800902520a040ab80a91c6a4e4421d8dd3126233541af41f78d1a1f2c0fb412986a626ac19880a90762003471a8d6313622fcc1e3944b071e04a2198c00d0cee17d419843458cee17bc84e43318bde0cc419387312606006a198c6770bde0cc4aab8614866319dc2f7828119da190c2dd8d230a410a0614088eb00350a061c887b3001a0264395833105020d142f7893f148a351a1c8c35300160cc41c883b19b06006a1c8d44b0a720e3e464971c85031f044a88d2b0501032606484788503006c00688eb14d602a43e08cd505010e0600d8051001653621b3c9b9078e48821b2cbdf0d862f921aecc930c210d4e028801a86a32a0c00d43319362006a0abc4a1003502e66ea801a815302e400d846b016223c40068f77065e02a4250815710ee4c4c2618ddb276102e605c801a864b55dc61041418e7605020e8c01b00a21e844ff8c4f0f2a2dea0cdc19b03a102a625080a88173002c05c89ea815323ac02880a88647161c5eb431d89e231d2183c7c90ead0be618b836f249e479a178c8130e5a1ff49f987fb248e4f62177c73b1a4d0bb61d1831721fa25bc9dd42e392261d34ae040c3917213a444740298e621cac06194ad074600a216fc73721d10b6639786b483e721740f9891685af46cc7cf42d391ca46cc1a9879c83f707ecbc08f9e83f746d40fd42d18db63e7a167c18100290b360d2835c8407239423086630352080a13bc68b07460e3200ec27717c6007461d82d1003a30ec16682cf277230f2167c01d187609dc1678be285a3248c61f42cf925a30e213bc01d187609dc166c8c517290a96784937e853f0a7c6b585e110561c9424f88ac853f0a7c152898311463bd2152c5e126fd0a7e482967513050576152829f02ba003c2b4918709fd0b0e6b591af094a072c183427388ae09ca15ec5db0bc2003c991969f08c60c14ac842b5861a0ecc25242a1831a0302148d1b121520a448174143916e050c8d890a9052321dc0074277803a30ec61e8581118230ca047c08f00d109be71f8d33212e1bbc956426b873e0c5c85784a32002066c8464267a95609840ee82fe84c305c46c082ae8497073434590c31c624c8c38685f9008d0866186962e829b33ec798847082830c94b2740f9801a02663da872b087e05341258099221a05040648276813302646a6868d27ae098407c814113ae01c20a0c7b509ce05341308d750a1e0504133864a81f305342738e49049609dc10c80f904d508661918a2681f305343da872b087e139c13082770496026407c80652fc2032447482190b1903e63da872b013235342738ca104c21a349eb80f9280909ae3958099117d09860a684e71c921ed41354219a01215f20a6c7b50e5602646a6868d27ae139c6ba843f029a209410c81dd14f2510210cc7b50e5610fc0a681150132139c5018fd88413) (ReplayFast.packedGroup 6 0x25cc6618ab7107e01ac5f480bb2ec628fa035c03501ca016c07f8e21021e022c5f08b4f01d6016432b8a7b141e271c1ad821b00161dec03a83530082161c3e0806b0f1203bc5f3872b1d2e3ef207fc00b13d6002400e80e500ea002c8df836481cb01641a98035011601042c3805b0016233c072831d001224c43d440e586a6537402c4075801627ac045805b006a03941b3803506720d4c01a808b0082161c02d800b001201d43d440e581ca0d4c79940e580b61d84020858700120d4c01a808b00161ea402c8e3512620ce405dc08b00b63f4407f408b801a00d405d808b0cee09e446c408b8116187402d80e5021d02ee02d810f0176022c30e80e58ec200441c040bb82ae342408c83530205022e00691910d0223641c0800d065a002402d810f06a600d402085870f7e1f2ca1c833911ca10f46b180d5078e3e7c0db8875241224047bb8d9b26421aca02dcdcb00b60e0407280bb0116002cb9340bb81160d4c0058c5d13d6039402d408b80b60d4c04580bb2322305a05dc08b017601d45ef40bba322016a045c00b13d6022c29487610366016a045c13700361d8402d8353006a464405d803701162f748708c0281770e0402d8353006a010447280bb027d04de1a9800b1f25016e02d800c823300d41a9800b2895016e02d803500b25fc408c8353006a1fda02dcfb100b504a64ce86a880b7016c01a804302520e040f081f7067104a61a980350016512c1c080350086016c1a9817303ee040e03a853881db23245ad40759262016202dc00b13d62f4402d87b306a600d400580410036239403a40e7812604a45aa40938ca6040a02dc035112e0d4c020817711b2006c4729277027e1cac7ce8fd8806b0d4c01a805b01265d841de90772629024e02d80590016024c0a481370039024e01a800b1b2e1a440688175008d00d60768035232203b41a980e7012639fc02c801d001604de3618f9281cf03b41dd80e7008a1f348ef813c825319b45fb403581da039c049805b00b2002c1b48951036a38d473883090f0e0e3c01a893118520ccc8e7412380120072076c0ed0035040e32b8b5081db039c049805b01da043c1c080ff0c3a055c008800c81db03b418b83a501ce016c028800b240e1f743a4903f0e3903b602880e700b6002c6c4869b02c627aa073c1ad01ce006c02d800b0069039e02c80ed003a1b0c07340ed80161dba073c0ed01ce0032076cef300b203b45b78b73260a04a2076c00d260a000c087805b012606d408180ed1c3e1e5463741038126016c0208587144628ac51789c718b65b44b6197fa81db01440da81d11c3d039e1d28e9c81274a5400d405b801a024c052900f0cee016c74f40b58fd604dc3f4409381262f84140805881270034005876f0126002c02080b5047627aa05ac093001623b44f54093812602967d88a6b0821024e02c80930cae2d3c25f82648127007430e800b01ce22cc45a88b7012603b40f483a5097e2db45638ad1016a01ec2578bc504360c2402c80a52f7e2f9a052cd3b00b2040c0dc8931014a2e045528c03007e048c4be89771a8628244b2825d04be340c53d81f505e617fa081c059119e2fb4492815081db15ec0738bd101d903be839979d140e2fac1388bec81db187400580ef00a203b2077c10f00b20c440818e0b0535024e07380590622002c04980ef021e040c705830882a3006c9cc831c8207016430e80410b0e233c50789c71816249418e88e5003503be3d9920681cf187407380df01de2db49ab81711cf20d52077c0e70016043c07584bf0611039e2bd861d01ce0c5c1aa8b6d0e563d92073c01d00b229ec50789c7140e28bc0208587119e043c36f8fbf1bca0d6418e8beb087612145f681b5045e2f9c486801a80b3002c0208587152a2f940e9811102062de41cb81ef06a6311c02c8c2101ce0e940878c83146e03ac4df89c5138e264c4bf898b00360e04004801d11ca08f450b823b12e631140c580ef17a22fec222867f007e196c86e8497043a088409089550912256449d40ef8702002c0f780e7074a016408780410206074c0888c21146e006c11e88e5001227144c580eb181e504c88d97a10c4a1ecc27a936c81cf002c4f583530016040c5cb81d30222010c4648c4103c60d4c71a88e500162f9408181ef03a604441e3805902e60ab4683872b06c208fc7b2869a80b3002c1a98c4703de074c5f281030222233c02c8b97078e039c493831d1c6a239446481bd1881039e00589eb03de040c0e9811100b20f1c072c0f101de039448d405980160d4c0f781d30222040c02189eb1c6a2394073815105720162073c04103de0e94087800b06a6311c0e98be502062de41cb8c43252a039a15cc5ef1d3e0cd46649399003505463d9872b02a2172c1f241ef801607bc4f542ad8f661cac7de8bc51aed07be006835311ba1a340058d631842236c02081d3020604446238e3511ca07bc910823b188231140da88c9172e0d5451b89bf04e3000cb2b41ef91ca040c0e9811100162f943ee823d1c5a05ca081c9ab06a6002c0f781d304e20ebc1c0801b2fe25ddc46d88dd188219241af8c2118862fec280878711ca002400e80410b0e241c6238a95252a23f437c8c4502060c94403859b144628a4517898b19c63d9c3128561086909c600589eb03de006c11ec00b01fe3f4417d41ef8016))))) (q (q (q (ReplayFast.packedGroup 6 0x55e005943a82a3002ca0241498016514a09ec00b25d504de00582d48267002c9494119801619ba088c00b15f1043e00583ce821b002c1e8410780162e0a081c00b189103fe0058aa881df002c5f740ed80161a72074c00b18cd039e00583cc81cb002c5de40d7801631b206ac00b180902ee00586a08173002c61540b180161a7a052c00b1741026e0058b62812b002c3f040938016317a048c00b0fb1022e0058c5480eb002c3f1406180161f7a02dc00b18f50026005800924520a4a028c00b26162ef47308bee8097002ca9c400990ba23b4004872d1026012c3fd805100b6402c0309571204a16dc379950309720af4570406180a2026c02dc05111da1cb442e88130ff6012c00493d90bb612e402d9773001e11bcb45405b80a22174409804b27b2176c476872d0ff600242f084c50af2246c38b835d0019014600588ed00a207cca74804b10ba204c47682ef0e5a1fec0ae800908b6402c4a095711e464012028cf2b00a223b4396885d10261fec02580090b6e046c25c968880b3002c63940518e5a2174409876c8097204c8064041950e0104235831f11e20144025805910f60b9c2fe40598012068403181811cd20642025c46b063e0dcc0258e8480a30104235831f11e2002402883f5059e0ff2028c04105ce003c025c5bf065d01064788083008206a4b54932e808311ac18f88f106e6010499793b1034a07942fe4041863e11ac1b9808311e2010424781e507fa0694b544041863e020c4788019059a5aa201bd04b0c5221ac007403580160034a1e8245287d006e43187bd127a22cc8cb401180162fbc539800c80170044005857b0036002c0068011014a0d4c01a8e5b076e16ac1e48c4c802300d4005800d1cb60044621835318ba006c028912880230d4c01b85290ec2004412680410fba006c006800b006a10946c54041806a34a400540118022016c278835304ae00d4005800d1cb63eac4928b58802304443b080350016003472d83b7006e14a4020804b1a5200446b1810f16ea0bdc18b846104da3bf402c404b808213c41a980350016003472d83b71ac65e3a020c1110082161c02d84f100961134087801b006a002c0068e5b01d234a202dc01b00a3002c6e18034809700dc32d8761006a002c0068e5b00a2012c4838353006a002c0068e5b006e4a9406b8dd511420072028c90706a600d4005800d1cb600dc1888b1d130a4a9406b8a552965002e00680b9006a3eac03a8061119e000c668943900a22a0c00587f7036a04341af805b124a0c4c18e8a072f1a277202dc07500b6024401a83ab119e2494045801a812301841af408b863a00d468b846105a63ddc3bb820280eb00d433b801b00b601ac27880370a520184685831480d70b5c1694061806e14a402d8035020e1ecc7f48d17021e02e403580610d963e54169801a80d700dc294805b006a1ecc7f4922106ea345c08780411d821cac6bb821b0b0e233c04a81590639018601a80410b0e270452a801b00a22a0c4ba81b51c3213c202dc0b9001a016c38580370a5200d4467806100d60c747d580e7003601445418f5303b206d421d810f1c2a01d4008879306223f1a03ac8cf00d60c7401a801b12ea569a035c01b0082161c035810f089a018402d870b00a2249470a406b803a016c367890700c200dc2948035003601445418d170f0e2494115405b9b96016c0058c0f00c319dc01a806b1a7a0182035cfab0069018601b852923f5016e005801d00b6372c01b8035119e303c6218c21188a3eac2808b590cb6012c659831d189625d41af404b988600dc294803509020f9c3c9804b16f1016e1a88034806f00dc0064059806a0eac1b6819b1c7100de01a805900b61a3403580611a6a006c01a84f10082161c5418037026501865e8806b09e21a3401a9305185a34d402080350b0e2a0c7d58d3d251e0182035c68d006a34d46918cd10d1a00d469a95c91a460a5c34680351a7a043c9828d351a462f4446e837503d6569c0da88d90f0e387c1128a2b138e0d6c06f8d130a7a41fa02dc059006a2fdc33b805b1a7a043c0358d0b00222ffa035c03500b22fdc02d801b11ca25d406a82d7044d016e278800b17f6006c02894d480b3016402d800b17f5016e5e8868d006a187446e83c1076e0f0c02181f700b602c41af405b806a4c1434688dd0756043c1e08375001601042c384f1089a00d46238c4316f2312c0cb8a831889016601a805900b61a3469e405b806a01641d5870b003601445418fab1a2e300c074805b03b244a202dd22119ad016601a8fab021e1c2c30e80350082161c467805b008601ac346801b1baa2a0c1248d3511ba2f441ba80750876113402c4075803a043c68e8c1901d901ae087805b0082161c18888cf16e2024c5a88607063a006c01a89751b86335a02dc035078202445a8805b171e00d476c83c10122300c89480351b86006a02dc0351db21c2c02d90731caa007202dc37b0c3a00d40208587119e283c4e3801b1cd6332c5418d2b087601667a9831c806b00d403a80e5171a01645ee88cb20462f7a02cc0e501fe2d3c02d80351c42022c005877b17c201d408780590082161c294806b06062f7c34d8a0f0d86271c00e8ccb08fd01ae294808b01ca2f8402c80ff169e195c02d810f01d6002c3bd8353008227ac71a8dd5003a239453d8a171416) (ReplayFast.packedGroup 6 0x31640382d1018a124c1a840c580aa0b440e281cb1b96001c08e91c101aa01dc074880700b232ac47e937f2c7a241414f831d065e22d42f0849f242a17ec45880930c9219cc0624353914202e2168c11d00aa201c15280588503543c2dc8598805b00b4a4d82c51916084208ec05500ee201c168805911fa22dc08e84d308ba0c14a31937f120a1784458950106aa01841b5867b093a266a08eccab023a0ab414090af060607146c9816885035754186937f1b7e0a02168c6cb00aa01dc4038059195635a4168832f116e0d8406a835301720d7c08b8daf000e0c0c326835906b90d4e6b488b71956134c22e937f120a17841a983550c660dac24e90c286c335a445986bd26fd0d7e19780b91ad222cc1688cab0d9606941ac925106ba1d5c3ac90af06420c0ca4d81c5198e37fc6a7435d8bb616fc45343598f0e1ec43e380931f8e03521a9c5e106da0dcc24d849d06aa0d4c3924355860a0bac45643538bc226d445695d50f622212173c30505ce22b203bc07700190d161bd809a85a325d418e883f00161ec4928407781ca0154074880705a201dc1a2820b00b104363e4810c841703bc4ee88fd120a471c18e88b3116a0ab419183531aca18542748dd9030e43f4105906319d6029408380930f0e0e2a1a2c077100e01644ee81ac80ef0b441a280d500aa03a4403805913ba35a49bf8905065e1094214831d116622d427487570c2218643c386490ce61a2c05c9217114201dc3db809286a3241402c42d180aa201c02c8325120a0b448e3832311fa0ab445a89dd063a241407280ef06a20d4e32486730d1602e444f809a86a318540b480d1069f44e487e434580aa201c343834500b2022c4828d6509c643f446480a4868b0154343880709ce359402c43418d7a5f7c9934327a7e61f241868ead0ead0c1e1a3834b041a043a100c72b0f6e08047a4823919161d5c43b84b705fa11c406582e580720dca02ac055063a0164172808b12ea06e202fc05f2222041411342a389be01da0b3c23912d90156006805500b1026604c8d2f0f6204a40b392e31ff20a8c22c8457242a43dc23e933f114d0a8e3d88129064e1cac3ab8ff901320a8ca4d83071dde2852183c72b00bd0a8e042886521ee1dfa0b3d2e31ff21ec43958455049e00b40ef83f302ce058490a8f2d00d244042d782a285630894b6c42018e623b0a094c72f09c21d5a02ac2e5011633540dc890705ca022c02a809301ba01c2062c0b90f0e228202ac0e9109a0c8c0dc890705ca022c08180ff100e04a419786cf00aa281c52980711216292c47e80c50876039445b80d5208a2c7405c412983720b940458907100e01c4100890511fa35ac45984e9060e0a0202ac6cf000621344d68a2f0d521b1c3f7858b02a60a34158828f07b2015445785c90252242c4ae8a590a06262219cc79b007e25e44f78a2314a617143b28df3121613ec10d840708763fb2176c5ef1fb50b8e2c580548403362c47e8d4121fa22cc2748d8d036507761598e12821b083449c82e30ebd02b60ee8201021a02b211bc23705d90cd6406880b10c1015602a8a3510210076156801c848b16741228043073e1cbc48987490c2a229c05d85530b7a149a199c5df18010cc692a964903bd00ce3dd8032865f0ab447e42e58e7e01640dc8807120a0b462128168803b0b94a8d801c81e3193c50c839f02de0b4205fc47110ee03c405f432581d2035c404808a83db4c040f640ad85fe02b41b741fd864a05a20a6c8e5029a5e6c7cf4139827207f408a80c4864b0c94509815c864b0c7c5c6866501490c861d3830d28c646a4255431f82ba25d40b440fd870603941bf8106810f22dc45a80fd191a021c7ef43158e6e08fc7dc4313855a4bea188c12302660ab47904097812e0ba464e4309855a1a2c159889281430e7c05042838cf63bda09ac13513b90a061418168836306c41404033a03600ca014c72f005108ae375822a86071a8c38442fb8d4623e200ac6a30029005e351801685f31a8c2bf42f18d4615f2177c6a30af1007635f801c85cb1adc00e410b821600720b5c16b00390b5e2b5801c85ab1ba400e42d38dca0072167c6e300390b362ba801c8577159c00e42b98bee0072159c5f100390ab6474801c853b23dc00e429b8e6a006428d805e81430c5c0504135826a35c2016c01900590a5e0409150820304042914293810a2652141c2b302b90a0636c8e86806700cc3134145862e051213fc0650fe909e623892be84e31a1c6d4420b8f92082a0d5c7af035509960658fba800300042ff425f82de400a07ac7c301e9095e22e8da68053113c01440ab8c3a02aa125c3b5049509263dd8282847b1cac4ec423b8e6a4e22117c31f08cd08ae2f78fee844f0e7c84641fd8d1e38220fbc3a1274107063db81c083eb23d417741d791e2075a0f9c8631d7907be13f80d483d714a468c41e98e621aaa0f2c72b0df5078e59a805883c352d418e41d9932e03ba0eac7910ecd074e07e83ac83a354dc657400b801640d20dec00b03a906e600581fc82cb002c0b241b7801631fa0dac00b057505a600581688367002c91d41ad8016574a0d2c00b053906860058b208337002ca054191801652a20c5c00b1e3d0606005829282ef002ca0b417580165102038c00b00e105ce005951882c7002c96a415d801650f20acc00b2781)) (q (ReplayFast.packedGroup 6 0x26c1cb8107032a03f4032827103a2071ca558317035a0c4c0ced2fb0bc220ac89c819d0ce6183c392829f0b6e16620e8c9051ae2260c0d641c78372094c1308673017203540a3809b252a022c20d8dd90c32165c81e88fd035a0c74156824100161b5c049878d239d051e57881470d16094c13090fc836f43f403480d3068d02460228091050d06d611b809b072e041cb65820d2e36244c0698f8121f906562f7817112d608c417f40fd88565ae2028c05101fa25acad081bd034103f607e87f901dd05ae11f82fe82cb145433d88670f76178c6ef84c716722e442ab81d1008502c6b0280b10e51045ea0488bd2b4100f6106803d05b2113a07ac31b068e05c46e2844e80970a74207828122a609cc007816b1c65001e0da81b7000e045c0e3828d06ea016407a804b039a086469f8d6b032a09a2025c117036e016454181e1009625d46c1816483c306dc0da81c7000e0c343de932b2e52164c4ea816882cb001c08b81c7051a06d40db805902ca073448282691a7d059600381b7022e016419181b5061a071c1ba8165095a09f42524165822e040c00381b700b2059404981e10016031410880ff038e0ffc19786cf1496294c4c98a2f0d8e3b140a980b484fb124c4824007822e0a8c0ae80a5038e0a340db827d1ad601c40e688cb000e1a2c9f38d6484fb09f40ae42a3863e06da140c73310de0a0213ec1c71209045e006815d036a071c14681b704fa045c6b788b3064e05a207ac0f50a210a563458d6509d24dfa13ec27d0421071e0e38168851b08441ca83450149071e10881c706fa0a344128ba2851b08440e3827d86fa07f41518ba4838f0a340ae8211014a0dec04d8295036a06dc1ba8d5f105e10a40e382a52c620c04007827d034e2cf42f342a5854a01c20e3c1b7042202941bd809b1abe071c2148375094d0a960db82a500b10b0e43c86ac852b06dc18f8294854b357c2148d70852b0a3414a870b00e10a560f0828d052a0a8e48f905e852b0a546af815c852b040c0db81b506ea01940ae8085010635a488b82c2851b20940ae4281859a1fea13dc72b13d109a66b58429082a260c2f083ed28b647bc15240f5877e1f5418682eb0a1a219407a421181ca23145c44201a7ae22d46b440559cc64f5c0d080551cc64f5c03b408f8006510a03bc97500e1015673193d702a100b6403805500ee00b419280591b96001c4ee808f1ad206b2047c9dd063a035c45988b504d2023c04282010502277418e868b04f6249c07782a926fd023e4ee828d27ae0c7406b8211124e03bc9bf806500ce13a4047875c84f7277418e8dbf04f50a364ee831d01ae19cc140c61109d24dfc13dc92701dd07a603d8afd03d20a549a44269916a4f5c06a82ad13ba0c7407480d701261e4c131861109d24dfc0d642638c9219cc1a942118e56322c3db949b0ead023e39590af04c6023c6a48bcb04223a341b5837311020ea4040810884cb26144b442018e5608043db816684c700646df82a326fd03eea6780fa849f48343f840fbb0020db2016c07700aa201c062802d049e03ec0898058839f020c04285db10d21c9445688a7039e1f24031830e84470e5c01f879b0a0211a48e78a291456289436c86d5130e014c2cf828d12120bcc1118966830f24648cb886908e1044e6558905063a23f400582ad02260034655831d01de33541918443012604e40c38673058a17d4670418781aa02e436b890b14aa26145129227128e06943c388cc822732ac18e80ef19aa0c8c22188fd055a024c365890b14aa2614512800d0272035408980b9128e489c3c386491f920692089c6eb030d03ee403805500ee0314016805904ca05a4030c5db010a35244828cab25f637ac87e842b1af203ec089830f00c2575414088ac81f7176c04283a106d60db413180fb2baa09a413d42638742176c136826306ba09eea4787250e3e04bc0ce4265900e016402a8d49120a01dc655802d018a0994007888502d243f421585e1115a229c187827b04da359c0d3836a8583178c45688a705821f541874265810209940064235846a43f41d085e128b60daa132c07700aa0164655808b049e00b404980c5100e23f41568187060609948e0878d01a9061e4828673212e35940c382c504b609c42f1853d0dc10b1684b81870ce6190c6c8834f217d099603b805500b232ac18e880711fa0ab4016800b049e024c05c83030dae47040b480d52b42473c04d424f900e329402c423b916a3a64bcd8471205500b60168058812f1ec439581391a5e04a444b8ff901960b1466988bf00d2425c7778fbd049e099411c830f001e48542ed88aa805b01dc0628055100e32ac48283511a92372c00391c711fa22cc45a82ad012e08ec01690fd085618042f091391a5e090414f833f0c321374a4d834907420b940894349801e485482b42e58f7a0204980830f115a1ddc701850505c90a7e1a4819d0e4a48ac181424188560cf412087bd245a0bfc10942419d8e26ba016c055100e372c00388fd00ee03144828351238e22cc45a809702d21ec48318139005a275211dc055100e372c00388fd018a24148e388b5267a03446ec906302d1025e33982990c223a0c0079215053e168c12090570476184c85580971cc90d4604285db10ca22b445382c10f7a0c3a168c6450982148214fc72b0f62168a08ec47109dd) (ReplayFast.packedGroup 6 0x7436b807919aa031c191809b034a113488f4079920e01c2022c07501261cac3db805501ee02f41268051074e04dc08981c119160dc47cc893f015e011409884b7024e185a035c07501ae1e4c4928103003a098c065404d80ea02f4028804d00fe0c74472806b08c2064c03c840c80ff013403a807f0126022c05e80b901ae0144424800d01ee03a40018169153e0c5c266802b146207fc51282612ec6249406a86870205013603a804d063a057e0b481539b860142026c07500fe024c07b80e9011602f405c800d00ea035c0728051003a1b5c6c183231496294c517804c80ff01fc0b440bd80a202f4186815f02d220943e491ab02ce054c0c1c8251e362274116416780a21f242a5415f80a2109415a870d22e623520a9c051061a1f540a3c9c926fd04fe0e2845f095504f61978d55130504d613984a8817b014409a84251ae201c409a800d0ce617bc05e407f80fe014209ac13502d2003409dc673019504d6028831f00e101d602880751b8604ae028831f00e901e6854926116324194ba5406b80a234144728461122e16fc03580f72d6a21fc98981d306024f94819807880d701441d38d0500d608e4101407580ea01c2092c4e10215044e1d3872b0f6e47340b340f795060142067c4cb0365021e1d480872089032e0288d69116a0804308827f09d203da03ac8d300e902f681088b700a236fc4ef802a80eb01d400640b59e020142027c051055a013a056c335016901d603a890d019e23145cf4075817a01d40b480918ce6425c2f780511b7e133406989df15c901d60b480bd003a0144541804f084a36fc26682c70c02024403a80ad18e231946148c031142317203ac31700a20e7c266807f00ea0c5410940bd80a2032c2f786730c2202f410084e9033e03de6af937e81df19cc2f780511b7e277c308826f09da146c89140cb803a01446c180bd121a001c06380cb019f247c09d40cb98e22eec5ea8c2916c211348a340c780a235a445a82950d1603bc46640bd843202b648f86c8803b01446c18a83055a0acc1978d6912020b24a708d6b003a4aea028c0510019025e378840908e2409a036c85b1d7901860a9806c80a301840288fd102d101860dc809700c223940288d7124021a1c06181350c36139c194813f085e178c0c2872880c301440d68191238e178c030868701ee0bb40638729019e04940e889831d4a344c29e88b0812f06e40958051012e07f447280c3142602b40c788c5017902b604b8d71025633540289201085e061450988e501861b9c4ee8ed3015a032a04bc1ad032204ac4128905194a04f4074820b01ca025c089413d80220144491813b918a2e92095c05102d104262da82ee815b05c400c88bd11723994778868b0c1202b43ad8f7f027a07b2065c61909c21d2c065939881ef0c2434591c10bc61ca40e481c313060c0c48280850b7e0b02030c68700c103be3a7813a818717bc33986ed033902f60778d7107fe277402880c30d1602f46af882f030a3bc2061c12301d202e40fe80d501fe069404d80eb02d233548188de7087a5e744b189bf138a1b544c9898b07be0f7486e8155051e27ca05ec0f702e222f434589dd240223940918051106e04fc75f85951ed61c7c0e186f1081200548728cda80c3178c87787290306061485c861480a306840308051028e02f40848d70817b06840308051028e030c94a81ad03de0c4c0db90fd227202f4074831d011604ac049878d04c504ae0308051018606840d692fb116a06dc87e80bd038e051c89c85e111f610ac45982350626471c18b929506a20a7c19f83a10c3226bc26e949b05ca0d2205ec0c30fce0042030c1a1017a06b44728d712c4e018429d40bd83421a1c0de92fb0bc622d411440518186068494a805103b2048c47293b91ae204ac0da89dd2c4e02f41ff9031100e16542c1818f046e057c07442378e3200420ecc0c3035a06f497d91c7062608d40ec81a50fce08da061c0c31b1508de072831d01360c8c44f80b8846b06f40d08673069e0a120dac1b513b90426472831721fa10b44ee8ed30b2e165445490ef22261c9437886f308e209e4742952324f20424aab8618846313f436a861e843323046294211ac020afa0f5c46f002d02463c382591c220e842b6809117fd07862c882f8836b034434595a1036a186a030c0d100c1030e87e841b207e20bc27480c30efa18620dbd2fb116a0c5c4828d8b105a260c41580d30d060d2caef8438836b12ec8c9415f81de10f407f809b21de19cc34380b901aa379c4df80031c8a264c51787ed09f2057c1ef419dae02190207ec195062e0db48138105001e287c130807b0c1e18d46cc40918f0e3b1c0f5406189c60cea028c051062e0dd494a80fd21fa10ac0d08091028e52ac84b825304ce05c4343861909d2165c2c9903d042623f40d682350482018444288a704ea22b2048c1a101fa43f42168051062e0dd40688091035a23944ee8ed30b2a43bc88987250de21bcc2048e85266d024607e834301a2068487e80910622014418b8375277206720d0c1a12772064207ec051062e0dd41a380d303a10246028831706ea03bc0dc814701360e5c08380fd036e0dd402880ef0372051c04d8397020e065407e81b5062e019413881d1038e52ac0f093b927323b4c664809105c246120f0c05106ea03bc0da81b9028e))) (q (q (ReplayFast.packedGroup 6 0x21c4e5828f03b61fb436381f105c5036604d806b0cd601c43cb812305ee03c410d80d88227015c3358797024602ac03c8225001a044c06cc0510d9a26ca055c09b05ee215c327821b01be014406e9106812f026c03580710246047403b802d000a013404b8079001a02ac2758050812f026c00280f1022e036201bc7c9013607dc04b88b3030d00ce0198036824b026c2f786731c962bf408a824e819b026c1d193c901990476297809a820b026c082868b0dda4f0c725968104b5041604d80d104764cf2073c5ef0dda19cc2838e4b024a33840d385172d2e047407340f18136118417b885701e204143148e84824b1bb4339904b144218fa058c09b10ae11840b7839f062e097c3b180f70056065409789de812b025404740498092026a04ac0bd001a026c0168005009a01c405c81190272092c00e805100ae01dc6e0807880cb026c648875d041a0252031c09b00ca018c0e580b0803b026c18b839f025a3e3408a802f09d2167458486190b32244c03d85650eba42bc1a184a7094a071400e411781360c5c1cf8f8d005e13a408a802927e6177c12240ed81360acc09280ed022a045c30c8913024d045e04d84e909c21d4c08b412781360acc3ae8619131a01ec2f082d721b1049604d82b30396108c06981890c320c6c09240ed81360454648812911761cc448982af0c321d3467840d98f8e00a407680430666026c01480430f8e0e7c991802f01b21cbc26d85591562049c3ab402981360e7c3e3831700520d02095c09b073e0c5c0318423297a5c6c9c64127914609aa08cc09b0bde19cc57e934900ce00bc210820f022a0c2c16c82cb089e597ca4f81e909a6434c8d48722807b026c1d9820d13a2034c886803c822f113c03d949e8227026c1da86790719044604d86730bde3a0c18b82570056134c00785d50e3d041e230921082070a4445a86ed0ce608ac31f8d7f001e0bf4b3540ff853a1cac0ee40f7861a193c7ea82dd2baa12f2077d145042a2452041d0f719d100de01b86730105029603080a500a201dc8a3807881b7178c33d851501b64d2a041c0830dde3a0c08282d081d307142f186ef0cf61c9a046c52d08c222dc19088690119039e4d48a7c800f001c17d40e5800e549a020c007008100d6003803481bb001cb0740d7800e33ca06ac0072be5033e00391da8197001cba440c7800e078a062c007033502f600381768173001c0ba40b5800e54a2057c0072889029600395128137001c0ae4093800e055a048c00702a1023e00381328117001c8d34087800e2ab203fc00718d101e60038bbe80b3001c02c4077800e2d9203ac00718dd01c60038c6080d7001c6254061800e31da02bc007180d01460038c2c809f001c62b404d800e2e12022c00717b100ce23885db115100b600381808017072c00540218f761a1c10b9533008648541248ed1003b0c1400740139b5a1eec01992151721002e2098134800f004c028858100a2002c0098d69055a22dc6cf8975000e0034063802d1ad6413c9bf8075019604ec40388311abe03a418e86490172072c02b86d70042039c0d18a311466261452b801c805b002c009800d018e01446b488b51166001c154402180a2004c6b4800711f6188200ec90b151e10ec06f8373265a12a2009c0510016001c0b48425252a013c010810701d2004c06b8153063a015c00681171b06026c191801d01ca11341c28197012603bc05c86d704a9007602884251b7e045c0038091099a0e7c163801c8027002c00981688043002c0b480750027004c006401d95da48b417f4013a5f622dc45a8051084a001c482963d130620ac069868308720d2a005c01302a601440058fd300e1002e009800d121a004c0a98051084a002c156890080170114074808b005a0c7403881030d9e001c083800b01ca00340288013084a35bc00e88b3116e0c8ca048021022204640358299048e024a010c05100261094006800b01ca001c0838d6f116622dc00e8323281201341ba80030136113408186cf0c060cac88f80b900d6091c049829901aa008402884251ade22dca0481f905161fb44828a311306287406980cf0e85008601f80ff00c225e4010406180061b3c4d68a2f0d8e1aa40d186c500c101ae3c787a701260a6406a404580a201d41bb804502e5008636386c50e260082022c921056d007647592fa8027014418f80f702d2004c18e800d0206002c07280e900e2001c0838051003a01146b780dd06461b3c45980931c4e091c3cd80d4803b209428540138016001c028812b02d22094914850b001a25d406e88c5174a2e745c48b691716004c5cd400b80a200740058317073e0034026c051084a3e3446a400b803a001c0288169008a48a403580e9020e002c05c800d1ade25d406e88b3063a024c713814901aa1e6c450400b80a200740b4806b014a040c003810701fe48a407480c5008a053418e86cf001a35bc06e88b3116e024c0058e2701aa013404d8119011e0ce2035c06b118a07f42d0404d8cf20132035c8c5172d013645b8086803b007403b8050803b057c0384007800e00740b38051000e007441287c923560c340a38182808b0ab409e8050803b0034003816900a235bc45b842504a1001e0288075009a001c4ba831c800f0034483804d017a01d405c80f700aa03a406a806b0126011405a80e5000e) (ReplayFast.packedGroup 6 0x287c18b810705ee215c7c6802b001e5b2c1ea8205004e244c03d826d01fa02ec09f9278801f026c18b802b00ce00041ba8f8d032a001c002825f05ee086c42b80df020e016c007807700e2014432e910701ba09c4048400f8136001c002825f02220242002c09b000e00041ba8461143e215ca56800500660242002c09b062e49846d7800f01e6041c230808d0162001407b8fd510d2245c27988b3116a3dd2003c0070179009e04d96cb032a244c27489df00c90086026838700f1006e03c838900ed0066026839d00ed001e003808e802700441cc804c800f00040038077073a0e24026803500f1001e04d8097017100060008087008a001c091801300a20064062809100ea12043859049028601fc01080570cb200b400d8079004a0134013807701d600fc001803712ee047c090817b007200ec4e289c1131644ec060898f12a6112442382f50442345201dd0df031a01ca01cc5a50daa211427e85c704c900de0758a2d194e259465d835b21be08c4747913b21ba269410d821d12a613d449b815902aa255c05b883f0159009e016805f0019009604d83b30075006e0a1810700a5006604d80070026014400088630042015c32c8025037200b439581f30f624404077821b09ea22dc00d8079011627144c5861f1d1e1b2c03b96811236279428f80192779006e43180ef116e006c8ac810108e60d8c0df4025805a07cc013823f00b9008607c802c802700040038013018a0244081800c8027026c003800110c6004c01081b91b0a015482588b3005a07cc3d8806f22020ba46ef815b010500860008007002603c402e802c802700e414181b8800f026c00080bd011e02e400980510042015c32c802d000e009404b80a4800f026c0008021017a023c03080b9002600b403687b10e560c5c096839f003a011c18a8063000e045473b89d5006e12ec0539082804302f404780b9000200840064013813602e404780bd0002004c01687b100da09ec044800700fa0cdc024408980260096044800c8027004c012405d81361ec40f9805d004e222419b820703ce04544138a4680df026c43187b11bbe113c880872b03ca083416f82c3022a01bc93e80c926b901f604d8d2f0f6217bc13d83e5084e0bc458a844e808f0224490804700d501ce03989910541014e029809a80bf026c1da868b0719009e04d805d0f621cac0f980270129012604d805d0f621cac90e842700bd011e0238048806f026c3d8872b0eae4c8c6d884df114e219401b921480bb026c3d8872b03ca01f410682db00ba045204ac24301020a4c15e8d7a8113026c69793230f6200f403480d3063605c411e872b01da186407a861509c20ed4227810b017602cc4f4863500bd01b63d8803d00462c34036405590c602fc8254053873e118417b82971e09012604d8317073e04b40c582d505a62c92023c09b059e0ae418b839f025a1c940e29215008e03ec83382bb02f1011e9b88088807b026c39597de804b1eec07480db02ca134a010c09b0042009489540398c7a07ea013c09b062e218c013839f10ae2864459933903524b1457440378072089a017c09b0e5609ec02f4001801a0124017804700ee025400080c500e2037402b80510cba01d43c8803700f23704747804d1416330c016803d015d00de04d82f710ae086c06f9106805f011c0248051012a000401b80c5001a01dc32e807500e21e44343802f00f203ac016805509ce013402182b1044a270c4e291071986262c27a81d50c46154441f86cb0bae3cfc48d402f805e00b2024c04700ee000401b80950092031402b867100ea01c43c8800d0136229402b86ed0ce6141c2f78e4b033e438c06f8d7d09ea17ec0d780d500ce28a4015897f20820132024c001006e0254062807500e21e44006809b114a1bb433d8ee300e2141c1968e4b0186037c79f84f50c02246c06a80672d6a28ac015961d138e013471b8078808f000401b8095018a0474023800c8067026c0e683b508c202846dc402f813600cc42b812b005e019c024404781361a2c06883b5039a05140a58393008d01262ee868704e218e438f403780020242019c09b09ce034419d4001812a01c40228053015200dc0268799009200b4071800d0002032c06789c31986039a000c07700ae00fc33880710f321c2c008800900fe221c091803300a20374111883f10a2213c00089ed0b1206c4507913a8003026c091805100e2037418b807700ae19c43cc800919ee25943b480b51c86086c10f86cb01be00041b984af08e2148c2ed85c103c2073a024c037012a02a4029802d0092039406781050019039604d82770019012634a8048806f02a4029801100e2025406c8077005a1f2401b807901ca038c02b800d022618ac02841138dda5a0409240d9813600b4414800c815306e4029c09b00e20254029816f00f202a403b80d9009a00b407180571b82003408c805081c704e400640d98136001401640a98136025e125800c80a7026c2408071012a002403f8045110e048c035809700ae1e5c335802d0e7e0014026811300ee00fc06c8079044a02a407189c306ae014c224899f13de049a071c03f0cd61e5c6a18a09198609740d585c527d606ea054c6d10151014e3358225007e1e5c1ab835b0892112c07181170ed228a4515898700a6049e2e2825d037606aa08bca2f0006)) (q (ReplayFast.packedGroup 5 0x44043881d00764432001c00d000a000c06240058002001c00c802d0002000c004800f002600dc2748071000e010403c804d044a001402180770cba03ac6e0910700ae13d43e397dc8013000c00380090189000e0388001000e23c4016845b0066002c031804d0512005403f804101ae01e470f8a23145e000c3f74013800200b40038041000a043c00988f10246008403d80390056004400b808303d6028a00bc8f1024600841fa83f70556028c0408016802b116c478872d0042006c77280728017000400388f108b6018c029801b005a0014010800903f60054b15805d005200fc73481df1236021418291bd02361c6c00581152a0500560038009000223c422d806300a6048c0168005003a05f40cc8edd022a005400b806f05ce0aac024803e803b006c01084a9237a0c2c77581df005200ac7c14007801a023c003802d003a02f40008033003600843d88d2f003e00f403480270056026402e80290eaa027a003c08f003a00b4003800101fe01840188455004a024c6978054803b023c0388061000a01dc01680010066013404980bd003a04e408c807900ae370402840258042009400d803108aa00d402f805b002625c4a6780112682555c15584a307e6066400b402780361ec401e8d2f00d200ac02e803500420094395927d005e0a6c104806d02c20112011c005000200843d8800f1a5e00f4087803700d200ac013401f8042009447a872b00461ec4409885b003e41a402587fb0f063c3464981088027019c0098046801f003c3e4807d02da045401dc02b007500660eb8050800f000401088f5000e1ccc0028073054e08fc0b582110282006411740078e6617bc0328072800b001c00280c4810f23c4010873310da07d403940078002001c41180050371020e198809a80fb043404d404b8096026a03dc307013501ce1a6809a80df0af404d406d82b6026a032c17f0135018e0a7809a80bf420c04d405d8636026a02dc09d01350156833809a80a7250404d404980f6026a023d1e10135011678a809a807f381404d403b9ba2026a01cc163013500de20b809a806b33fc04d40339d9e026a018c39f013500ae069809a80530d2c04d4027868e026a010c3190135006e207809a80330cf404d4013841e026a008c2070135003e106809a800f023c002c09b0002570c0064001800e00140008011073601da003c0050002036400940058002001400c809b000a001c000802d009a008401880cd0466003c02b87af0122026c06683171b5e215c7ea80ab02364c4c03892c52201003e0148090800b003404d8005000200b4414801a800b003404d8007000a097c000837508c2) (q (ReplayFast.packedGroup 2 0x6e2002c005000600040168033009a1ebc07c8056800b000c00080050012048c03887910f3201d4026800f01c21b0c411806a80130014001800100e21e640268033011d0016001804f0f1601c2001c00d000e00b40008003000a01040048023018900260038001000623c480b829101210016010894502e2) (ReplayFast.packedGroup 0 0x2c80010006001403a80c70f56013401980c4800b000400280071046))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  intro h46 h58 h64 h123
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u64 (R u58 (R u46 Z3170 46) 58) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,Z3689,Z875,Z875⟩,⟨Z1482,Z4108,Z1482,Z1482⟩,Z2112⟩,⟨⟨(R u71 Z311 71),Z2856,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3913,Z1000,Z1000⟩,Z1587,Z2257⟩,⟨⟨Z513,(R (R (R Z3207 u110 110) u122 122) u128 128),Z513,Z513⟩,⟨Z1194,Z3980,Z1194,Z1194⟩,Z1754,Z2427⟩,⟨⟨(R u70 Z667 70),Z3439,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4044,Z1381,Z1381⟩,(R Z1904 u69 69),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3784,Z903,Z903⟩,⟨Z1518,Z4124,Z1518,Z1518⟩,(R Z2192 u41 41)⟩,⟨⟨(R u65 Z396 65),Z2898,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z3929,Z1041,Z1041⟩,Z1630,Z2274⟩,⟨⟨Z552,(R u64 Z3270 64),Z552,Z552⟩,⟨(R u121 Z1257 121),Z3996,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1795,(R Z2483 u110 110)⟩,⟨⟨(R u71 Z723 71),Z3510,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,Z4060,Z1403,Z1403⟩,(R u7 Z1971 7),Z2660⟩⟩,⟨⟨⟨Z187,Z2807,Z187,Z187⟩,⟨Z942,Z3831,Z942,Z942⟩,⟨Z1537,Z4140,Z1537,Z1537⟩,(R Z2219 u123 123)⟩,⟨⟨Z446,(R u58 (R u57 Z2948 57) 58),Z446,Z446⟩,⟨(R u70 Z1097 70),Z3947,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1681 65),Z2328⟩,⟨⟨Z574,Z3324,Z574,Z574⟩,⟨Z1309,(R Z4012 u62 62),Z1309,Z1309⟩,Z1831,(R u58 Z2561 58)⟩,⟨⟨Z771,Z3575,Z771,Z771⟩,⟨Z1419,Z4076,Z1419,Z1419⟩,Z2005,Z2682⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2836,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z977,Z3897,Z977,Z977⟩,⟨Z1567,(R Z4156 u62 62),Z1567,Z1567⟩,Z2235⟩,⟨⟨Z475,(R (R Z3103 u123 123) u128 128),Z475,Z475⟩,⟨(R u71 Z1146 71),Z3964,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,Z2401⟩,⟨⟨Z612,Z3385,Z612,Z612⟩,⟨Z1350,Z4028,Z1350,Z1350⟩,Z1869,Z2594⟩,⟨⟨(R u65 Z826 65),Z3632,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1455,Z4092,Z1455,Z1455⟩,Z2051,Z2698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3719,Z882,Z882⟩,⟨Z1487,Z4112,Z1487,Z1487⟩,Z2145⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2862,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3917,Z1004,Z1004⟩,(R u64 Z1603 64),Z2261⟩,⟨⟨Z522,(R u64 Z3221 64),Z522,Z522⟩,⟨Z1202,Z3984,Z1202,Z1202⟩,Z1772,Z2434⟩,⟨⟨(R Z682 u110 110),Z3462,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1385,Z4048,Z1385,Z1385⟩,(R u6 Z1918 6),Z2648⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2792,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3791,Z916,Z916⟩,⟨Z1523,Z4128,Z1523,Z1523⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u65 Z405 65),(R Z2907 u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1051 u69 69),Z3933,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1637 u128 128),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z556,(R u64 Z3274 64),Z556,Z556⟩,⟨Z1263,Z4000,Z1263,Z1263⟩,Z1799,(R (R Z2487 u110 110) u128 128)⟩,⟨⟨(R u71 Z730 71),Z3519,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1407,Z4064,Z1407,Z1407⟩,(R u7 Z1978 7),Z2664⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2811,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z3866,Z949,Z949⟩,⟨Z1545,Z4144,Z1545,Z1545⟩,Z2223⟩,⟨⟨Z454,(R u58 (R u57 Z2955 57) 58),Z454,Z454⟩,⟨(R u70 Z1103 70),Z3952,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1687,(R (R u46 Z2355 46) u62 62)⟩,⟨⟨Z578,Z3333,Z578,Z578⟩,⟨(R Z1319 u122 122),Z4016,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1839,Z2571⟩,⟨⟨Z778,Z3589,Z778,Z778⟩,⟨Z1423,Z4080,Z1423,Z1423⟩,Z2019,Z2686⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z3901,Z981,Z981⟩,⟨Z1572,(R Z4160 u62 62),Z1572,Z1572⟩,Z2239⟩,⟨⟨Z481,(R u121 Z3137 121),Z481,Z481⟩,⟨(R u71 Z1153 71),Z3968,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1736,Z2412⟩,⟨⟨Z619,Z3403,Z619,Z619⟩,⟨Z1369,Z4032,Z1369,Z1369⟩,Z1881,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z834 65),Z3645,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1460,Z4096,Z1460,Z1460⟩,Z2061,(R (R Z2721 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2779 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3735,Z892,Z892⟩,⟨Z1509,Z4116,Z1509,Z1509⟩,(R (R Z2164 u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2882,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z3921,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2265⟩,⟨⟨Z527,Z3253,Z527,Z527⟩,⟨Z1212,Z3988,Z1212,Z1212⟩,Z1777,(R u64 (R u46 Z2449 46) 64)⟩,⟨⟨(R u7 Z697 7),Z3472,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1389,Z4052,Z1389,Z1389⟩,(R u70 Z1941 70),Z2652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2797,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3805,Z926,Z926⟩,⟨Z1529,Z4132,Z1529,Z1529⟩,Z2201⟩,⟨⟨(R u65 Z412 65),(R Z2911 u128 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z3937,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1644 1),Z2317⟩,⟨⟨Z562,(R u64 Z3284 64),Z562,Z562⟩,⟨Z1296,Z4004,Z1296,Z1296⟩,Z1822,(R u121 Z2523 121)⟩,⟨⟨Z745,Z3543,Z745,Z745⟩,⟨Z1411,Z4068,Z1411,Z1411⟩,(R u71 Z1993 71),Z2674⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2819,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z958,Z3881,Z958,Z958⟩,⟨Z1550,Z4148,Z1550,Z1550⟩,Z2227⟩,⟨⟨Z463,(R u64 (R u58 Z3063 58) 64),Z463,Z463⟩,⟨(R u7 Z1116 7),Z3956,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,Z2386⟩,⟨⟨Z593,Z3341,Z593,Z593⟩,⟨Z1328,Z4020,Z1328,Z1328⟩,Z1847,Z2580⟩,⟨⟨Z787,Z3596,Z787,Z787⟩,⟨Z1427,Z4084,Z1427,Z1427⟩,Z2035,Z2690⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2845,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3905,Z988,Z988⟩,⟨Z1578,Z4164,Z1578,Z1578⟩,Z2243⟩,⟨⟨Z500,(R u121 Z3144 121),Z500,Z500⟩,⟨Z1163,Z3972,Z1163,Z1163⟩,Z1744,Z2416⟩,⟨⟨(R Z628 u69 69),Z3424,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1373 u123 123),Z4036,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1889,Z2623⟩,⟨⟨Z846,Z3654,Z846,Z846⟩,⟨Z1471,(R Z4100 u62 62),Z1471,Z1471⟩,(R u121 Z2096 121),Z2727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3775,Z897,Z897⟩,⟨Z1513,Z4120,Z1513,Z1513⟩,(R (R Z2168 u110 110) u122 122)⟩,⟨⟨Z368,Z2891,Z368,Z368⟩,⟨Z1034,Z3925,Z1034,Z1034⟩,Z1621,Z2269⟩,⟨⟨Z545,(R (R Z3260 u123 123) u128 128),Z545,Z545⟩,⟨(R u121 Z1249 121),Z3992,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1784,Z2468⟩,⟨⟨(R u71 Z714 71),Z3501,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1393,Z4056,Z1393,Z1393⟩,(R Z1952 u110 110),Z2656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2803,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3827,Z933,Z933⟩,⟨Z1533,Z4136,Z1533,Z1533⟩,Z2209⟩,⟨⟨Z424,(R u121 Z2942 121),Z424,Z424⟩,⟨(R u70 Z1089 70),Z3943,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),(R Z2324 u110 110)⟩,⟨⟨Z566,Z3320,Z566,Z566⟩,⟨Z1301,Z4008,Z1301,Z1301⟩,Z1826,(R u121 Z2531 121)⟩,⟨⟨Z758,Z3566,Z758,Z758⟩,⟨Z1415,Z4072,Z1415,Z1415⟩,(R u71 Z2000 71),Z2678⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2824,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z973,Z3885,Z973,Z973⟩,⟨Z1563,Z4152,Z1563,Z1563⟩,Z2231⟩,⟨⟨Z471,(R (R (R Z3099 u122 122) u123 123) u128 128),Z471,Z471⟩,⟨Z1132,Z3960,Z1132,Z1132⟩,Z1721,Z2395⟩,⟨⟨(R Z602 u5 5),Z3378,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4024,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1851,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z795 1),Z3615,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1442,(R Z4088 u62 62),Z1442,Z1442⟩,Z2043,Z2694⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2850,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z994,Z3909,Z994,Z994⟩,Z1583,Z2253⟩,⟨⟨Z506,Z3155,Z506,Z506⟩,⟨Z1176,(R Z3976 u62 62),Z1176,Z1176⟩,Z1748,Z2421⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3433,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1377,Z4040,Z1377,Z1377⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨Z858,Z3670,Z858,Z858⟩,⟨Z1478,Z4104,Z1478,Z1478⟩,(R u121 Z2104 121),Z2745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2751,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z3696,Z876,Z876⟩,⟨Z1483,Z4109,Z1483,Z1483⟩,Z2117⟩,⟨⟨(R u71 Z312 71),Z2857,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3914,Z1001,Z1001⟩,Z1595,Z2258⟩,⟨⟨Z516,(R (R Z3209 u110 110) u122 122),Z516,Z516⟩,⟨Z1196,Z3981,Z1196,Z1196⟩,Z1758,Z2430⟩,⟨⟨(R u70 Z670 70),Z3441,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1382,Z4045,Z1382,Z1382⟩,Z1905,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3786,Z905,Z905⟩,⟨Z1519,Z4125,Z1519,Z1519⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u65 Z399 65),Z2901,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z3930,Z1043,Z1043⟩,Z1634,Z2276⟩,⟨⟨Z553,(R u64 Z3271 64),Z553,Z553⟩,⟨(R u121 Z1258 121),Z3997,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1796,(R (R Z2484 u110 110) u128 128)⟩,⟨⟨(R u71 Z726 71),Z3512,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,(R Z4061 u62 62),Z1404,Z1404⟩,(R u7 Z1974 7),Z2661⟩⟩,⟨⟨⟨Z188,Z2808,Z188,Z188⟩,⟨Z945,Z3847,Z945,Z945⟩,⟨Z1538,Z4141,Z1538,Z1538⟩,(R Z2220 u123 123)⟩,⟨⟨Z450,(R u58 (R u57 Z2949 57) 58),Z450,Z450⟩,⟨(R u70 Z1099 70),Z3948,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1682 65),(R u46 Z2330 46)⟩,⟨⟨Z575,Z3327,Z575,Z575⟩,⟨Z1312,Z4013,Z1312,Z1312⟩,Z1833,(R Z2564 u49 49)⟩,⟨⟨Z772,Z3577,Z772,Z772⟩,⟨Z1420,Z4077,Z1420,Z1420⟩,Z2011,Z2683⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2837,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3898,Z978,Z978⟩,⟨Z1569,Z4157,Z1569,Z1569⟩,Z2236⟩,⟨⟨Z477,(R (R Z3104 u122 122) u128 128),Z477,Z477⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1730,Z2409⟩,⟨⟨Z613,Z3386,Z613,Z613⟩,⟨Z1353,Z4029,Z1353,Z1353⟩,(R Z1875 u5 5),Z2601⟩,⟨⟨(R u65 Z828 65),Z3633,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1456,Z4093,Z1456,Z1456⟩,Z2054,Z2699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3721,Z884,Z884⟩,⟨(R Z1505 u62 62),Z4113,(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2147⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 Z2868 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3918,Z1013,Z1013⟩,(R u64 Z1607 64),Z2262⟩,⟨⟨Z524,(R (R Z3237 u59 59) u61 61),Z524,Z524⟩,⟨Z1204,Z3985,Z1204,Z1204⟩,Z1773,Z2435⟩,⟨⟨Z686,Z3463,Z686,Z686⟩,⟨Z1386,Z4049,Z1386,Z1386⟩,(R u46 (R u6 Z1925 6) 46),Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2793,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3792,Z919,Z919⟩,⟨Z1525,Z4129,Z1525,Z1525⟩,Z2197⟩,⟨⟨(R u65 Z408 65),Z2908,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1053 u69 69),Z3934,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1638 u128 128),Z2313⟩,⟨⟨Z557,(R u64 Z3281 64),Z557,Z557⟩,⟨Z1269,Z4001,Z1269,Z1269⟩,Z1818,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z732 71),Z3522,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1408,Z4065,Z1408,Z1408⟩,Z1979,Z2665⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2812,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z3868,Z950,Z950⟩,⟨Z1546,(R Z4145 u62 62),Z1546,Z1546⟩,Z2224⟩,⟨⟨Z457,(R u58 (R u57 Z2956 57) 58),Z457,Z457⟩,⟨Z1105,Z3953,Z1105,Z1105⟩,Z1693,Z2382⟩,⟨⟨Z579,Z3335,Z579,Z579⟩,⟨(R Z1320 u122 122),Z4017,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1840,Z2573⟩,⟨⟨Z781,Z3591,Z781,Z781⟩,⟨Z1424,Z4081,Z1424,Z1424⟩,Z2022,Z2687⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2841,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z3902,Z982,Z982⟩,⟨Z1573,Z4161,Z1573,Z1573⟩,Z2240⟩,⟨⟨Z484,(R u121 Z3138 121),Z484,Z484⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1741,Z2413⟩,⟨⟨Z622,Z3415,Z622,Z622⟩,⟨(R Z1370 u123 123),Z4033,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1883,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z835 65),Z3647,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1466,Z4097,Z1466,Z1466⟩,Z2062,(R (R Z2722 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3742,Z894,Z894⟩,⟨Z1510,Z4117,Z1510,Z1510⟩,(R Z2165 u110 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z3922,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2266⟩,⟨⟨Z533,Z3257,Z533,Z533⟩,⟨Z1213,Z3989,Z1213,Z1213⟩,Z1778,(R u64 (R u46 Z2451 46) 64)⟩,⟨⟨(R u7 Z700 7),Z3479,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1390,Z4053,Z1390,Z1390⟩,(R u70 Z1944 70),Z2653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3806,Z928,Z928⟩,⟨Z1530,Z4133,Z1530,Z1530⟩,Z2203⟩,⟨⟨Z417,(R u121 Z2939 121),Z417,Z417⟩,⟨(R u6 Z1069 6),Z3938,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1647 1),Z2318⟩,⟨⟨Z563,Z3317,Z563,Z563⟩,⟨Z1297,Z4005,Z1297,Z1297⟩,Z1823,(R u121 Z2525 121)⟩,⟨⟨Z746,Z3545,Z746,Z746⟩,⟨Z1412,Z4069,Z1412,Z1412⟩,(R u71 Z1994 71),Z2675⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2820,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z968,Z3882,Z968,Z968⟩,⟨Z1553,Z4149,Z1553,Z1553⟩,Z2228⟩,⟨⟨Z466,(R u64 (R u58 Z3064 58) 64),Z466,Z466⟩,⟨(R u7 Z1118 7),Z3957,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1707,Z2388⟩,⟨⟨Z596,Z3372,Z596,Z596⟩,⟨Z1330,Z4021,Z1330,Z1330⟩,Z1848,Z2583⟩,⟨⟨Z789,Z3598,Z789,Z789⟩,⟨Z1428,Z4085,Z1428,Z1428⟩,Z2038,Z2691⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2846,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z3906,Z989,Z989⟩,⟨Z1579,(R Z4165 u62 62),Z1579,Z1579⟩,Z2250⟩,⟨⟨Z501,(R u121 Z3148 121),Z501,Z501⟩,⟨Z1168,Z3973,Z1168,Z1168⟩,Z1745,Z2418⟩,⟨⟨(R Z630 u69 69),Z3425,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1374 u123 123),Z4037,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1890,Z2624⟩,⟨⟨Z847,Z3656,Z847,Z847⟩,⟨Z1475,Z4101,Z1475,Z1475⟩,(R u121 Z2098 121),Z2728⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3776,Z898,Z898⟩,⟨Z1514,(R Z4121 u62 62),Z1514,Z1514⟩,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u1 Z370 1),Z2892,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3926,Z1035,Z1035⟩,Z1624,Z2271⟩,⟨⟨Z548,(R (R Z3262 u123 123) u128 128),Z548,Z548⟩,⟨(R u121 Z1251 121),Z3993,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1786,Z2470⟩,⟨⟨(R u71 Z717 71),Z3503,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1394,Z4057,Z1394,Z1394⟩,Z1958,Z2657⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2804,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3828,Z935,Z935⟩,⟨Z1534,Z4137,Z1534,Z1534⟩,Z2211⟩,⟨⟨Z425,(R u121 Z2943 121),Z425,Z425⟩,⟨(R u70 Z1091 70),Z3944,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1675 65),(R Z2325 u110 110)⟩,⟨⟨Z567,Z3321,Z567,Z567⟩,⟨Z1303,Z4009,Z1303,Z1303⟩,Z1827,(R u121 Z2532 121)⟩,⟨⟨Z763,Z3568,Z763,Z763⟩,⟨Z1416,Z4073,Z1416,Z1416⟩,(R u71 Z2002 71),Z2679⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2833,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z974,Z3886,Z974,Z974⟩,⟨Z1564,Z4153,Z1564,Z1564⟩,Z2232⟩,⟨⟨Z472,(R (R (R Z3100 u122 122) u123 123) u128 128),Z472,Z472⟩,⟨(R u71 Z1139 71),Z3961,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2396⟩,⟨⟨Z607,Z3380,Z607,Z607⟩,⟨(R (R Z1346 u25 25) u59 59),Z4025,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3616,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1449 u25 25),Z4089,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2045,Z2695⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2853,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z995,Z3910,Z995,Z995⟩,Z1584,Z2254⟩,⟨⟨Z507,Z3193,Z507,Z507⟩,⟨Z1181,Z3977,Z1181,Z1181⟩,Z1749,Z2422⟩,⟨⟨(R u6 Z644 6),Z3434,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1378,Z4041,Z1378,Z1378⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨Z860,Z3683,Z860,Z860⟩,⟨Z1479,Z4105,Z1479,Z1479⟩,(R u121 Z2106 121),Z2747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z3716,Z878,Z878⟩,⟨Z1484,Z4110,Z1484,Z1484⟩,(R u58 (R u46 Z2136 46) 58)⟩,⟨⟨(R u71 Z313 71),Z2858,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3915,Z1002,Z1002⟩,Z1601,Z2259⟩,⟨⟨Z519,(R (R (R Z3210 u110 110) u122 122) u128 128),Z519,Z519⟩,⟨Z1198,Z3982,Z1198,Z1198⟩,Z1763,Z2432⟩,⟨⟨(R u70 Z673 70),Z3443,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1383,(R Z4046 u62 62),Z1383,Z1383⟩,(R u6 Z1912 6),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2790,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3787,Z907,Z907⟩,⟨Z1520,Z4126,Z1520,Z1520⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u65 Z402 65),Z2904,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1045,Z3931,Z1045,Z1045⟩,(R Z1635 u128 128),(R u46 Z2285 46)⟩,⟨⟨Z554,(R u64 Z3272 64),Z554,Z554⟩,⟨(R u121 Z1260 121),Z3998,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1797,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨(R u71 Z727 71),Z3514,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1405,Z4062,Z1405,Z1405⟩,(R u7 Z1976 7),Z2662⟩⟩,⟨⟨⟨Z189,Z2809,Z189,Z189⟩,⟨Z947,Z3854,Z947,Z947⟩,⟨Z1540,Z4142,Z1540,Z1540⟩,(R Z2221 u123 123)⟩,⟨⟨Z451,(R u58 (R u57 Z2950 57) 58),Z451,Z451⟩,⟨(R u70 Z1100 70),Z3949,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1684 65),(R u46 Z2331 46)⟩,⟨⟨Z576,Z3328,Z576,Z576⟩,⟨(R Z1317 u122 122),Z4014,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1836,Z2568⟩,⟨⟨Z775,Z3578,Z775,Z775⟩,⟨Z1421,Z4078,Z1421,Z1421⟩,Z2016,Z2684⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2838,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3899,Z979,Z979⟩,⟨Z1570,Z4158,Z1570,Z1570⟩,Z2237⟩,⟨⟨Z478,(R u121 Z3132 121),Z478,Z478⟩,⟨(R u71 Z1150 71),Z3966,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,Z2410⟩,⟨⟨Z616,Z3390,Z616,Z616⟩,⟨Z1354,(R Z4030 u62 62),Z1354,Z1354⟩,Z1879,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3637,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1457,Z4094,Z1457,Z1457⟩,Z2059,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3722,Z886,Z886⟩,⟨(R Z1507 u62 62),Z4114,(R Z1507 u62 62),(R Z1507 u62 62)⟩,Z2152⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z2873 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z3919,Z1019,Z1019⟩,Z1608,Z2263⟩,⟨⟨Z525,Z3251,Z525,Z525⟩,⟨Z1207,Z3986,Z1207,Z1207⟩,Z1774,(R u64 (R u46 Z2438 46) 64)⟩,⟨⟨(R u7 Z691 7),Z3467,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1387,Z4050,Z1387,Z1387⟩,(R u70 Z1935 70),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2794,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3801,Z924,Z924⟩,⟨Z1526,(R Z4130 u62 62),Z1526,Z1526⟩,Z2198⟩,⟨⟨(R u65 Z409 65),(R Z2909 u128 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1054 u69 69),(R Z3935 u62 62),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1639 u128 128),Z2315⟩,⟨⟨Z559,(R u64 Z3282 64),Z559,Z559⟩,⟨(R u58 Z1289 58),Z4002,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1820,(R u121 Z2519 121)⟩,⟨⟨Z735,Z3531,Z735,Z735⟩,⟨Z1409,Z4066,Z1409,Z1409⟩,(R u71 Z1988 71),Z2666⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2817,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3875,Z951,Z951⟩,⟨Z1547,Z4146,Z1547,Z1547⟩,Z2225⟩,⟨⟨Z459,(R (R u58 Z2972 58) u62 62),Z459,Z459⟩,⟨Z1110,Z3954,Z1110,Z1110⟩,Z1695,Z2383⟩,⟨⟨Z580,Z3337,Z580,Z580⟩,⟨(R Z1321 u122 122),Z4018,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1841,Z2577⟩,⟨⟨Z784,Z3593,Z784,Z784⟩,⟨Z1425,Z4082,Z1425,Z1425⟩,Z2025,Z2688⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2843,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z3903,Z984,Z984⟩,⟨Z1575,Z4162,Z1575,Z1575⟩,Z2241⟩,⟨⟨Z490,(R u121 Z3142 121),Z490,Z490⟩,⟨(R u71 Z1156 71),Z3970,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1742,Z2414⟩,⟨⟨Z625,Z3417,Z625,Z625⟩,⟨(R Z1371 u123 123),Z4034,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1884,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z840,Z3652,Z840,Z840⟩,⟨Z1468,Z4098,Z1468,Z1468⟩,Z2063,(R (R Z2725 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2781,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3756,Z895,Z895⟩,⟨Z1511,Z4118,Z1511,Z1511⟩,(R (R Z2166 u110 110) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2888,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1031,Z3923,Z1031,Z1031⟩,Z1618,Z2267⟩,⟨⟨Z534,(R (R Z3258 u123 123) u128 128),Z534,Z534⟩,⟨Z1214,Z3990,Z1214,Z1214⟩,Z1780,(R u64 Z2455 64)⟩,⟨⟨(R u7 Z703 7),Z3498,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1391,Z4054,Z1391,Z1391⟩,(R u70 Z1947 70),Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3817,Z929,Z929⟩,⟨Z1531,Z4134,Z1531,Z1531⟩,Z2205⟩,⟨⟨Z421,(R u121 Z2940 121),Z421,Z421⟩,⟨Z1079,Z3939,Z1079,Z1079⟩,(R u1 Z1653 1),Z2320⟩,⟨⟨Z564,Z3318,Z564,Z564⟩,⟨Z1298,Z4006,Z1298,Z1298⟩,Z1824,(R u121 Z2528 121)⟩,⟨⟨Z751,Z3563,Z751,Z751⟩,⟨Z1413,Z4070,Z1413,Z1413⟩,(R u71 Z1997 71),Z2676⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2821,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z970,Z3883,Z970,Z970⟩,⟨Z1561,Z4150,Z1561,Z1561⟩,Z2229⟩,⟨⟨Z468,(R u64 (R u58 Z3065 58) 64),Z468,Z468⟩,⟨(R u7 Z1122 7),Z3958,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1718,Z2393⟩,⟨⟨Z599,Z3373,Z599,Z599⟩,⟨Z1339,Z4022,Z1339,Z1339⟩,Z1849,Z2586⟩,⟨⟨Z791,Z3603,Z791,Z791⟩,⟨Z1431,Z4086,Z1431,Z1431⟩,Z2039,Z2692⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2847,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3907,Z990,Z990⟩,⟨Z1581,Z4166,Z1581,Z1581⟩,Z2251⟩,⟨⟨Z503,(R u121 Z3149 121),Z503,Z503⟩,⟨Z1170,Z3974,Z1170,Z1170⟩,Z1746,Z2419⟩,⟨⟨(R Z632 u69 69),Z3427,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1375,Z4038,Z1375,Z1375⟩,Z1892,Z2626⟩,⟨⟨Z849,Z3658,Z849,Z849⟩,⟨Z1476,Z4102,Z1476,Z1476⟩,(R u121 Z2100 121),Z2729⟩⟩⟩,⟨⟨⟨⟨Z35,Z2785,Z35,Z35⟩,⟨Z900,Z3778,Z900,Z900⟩,⟨Z1516,Z4122,Z1516,Z1516⟩,Z2170⟩,⟨⟨(R u1 Z379 1),Z2895,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z3927,Z1037,Z1037⟩,Z1625,Z2272⟩,⟨⟨Z550,(R Z3263 u123 123),Z550,Z550⟩,⟨(R u121 Z1252 121),Z3994,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1789,Z2479⟩,⟨⟨(R u71 Z720 71),Z3508,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1395,Z4058,Z1395,Z1395⟩,(R u7 Z1965 7),Z2658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3829,Z937,Z937⟩,⟨Z1535,(R Z4138 u62 62),Z1535,Z1535⟩,Z2214⟩,⟨⟨Z434,(R u121 Z2944 121),Z434,Z434⟩,⟨(R u70 Z1093 70),Z3945,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1676 65),(R Z2326 u110 110)⟩,⟨⟨Z568,Z3322,Z568,Z568⟩,⟨Z1306,Z4010,Z1306,Z1306⟩,Z1828,Z2537⟩,⟨⟨Z768,Z3572,Z768,Z768⟩,⟨Z1417,Z4074,Z1417,Z1417⟩,(R u71 Z2003 71),Z2680⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2834,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z975,Z3895,Z975,Z975⟩,⟨Z1565,Z4154,Z1565,Z1565⟩,Z2233⟩,⟨⟨Z473,(R (R (R Z3101 u122 122) u123 123) u128 128),Z473,Z473⟩,⟨(R u71 Z1142 71),Z3962,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,Z2398⟩,⟨⟨Z609,Z3382,Z609,Z609⟩,⟨(R Z1347 u59 59),Z4026,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1860,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3619,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4090,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2048,Z2696⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2854,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3911,Z998,Z998⟩,Z1585,Z2255⟩,⟨⟨Z510,(R (R (R Z3205 u110 110) u122 122) u128 128),Z510,Z510⟩,⟨Z1187,Z3978,Z1187,Z1187⟩,Z1751,Z2424⟩,⟨⟨(R u70 Z661 70),Z3436,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4042,Z1379,Z1379⟩,(R Z1902 u69 69),(R Z2641 u123 123)⟩,⟨⟨Z872,Z3686,Z872,Z872⟩,⟨Z1480,Z4106,Z1480,Z1480⟩,(R u121 Z2107 121),Z2748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2753,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3718,Z880,Z880⟩,⟨Z1486,(R Z4111 u62 62),Z1486,Z1486⟩,(R u58 Z2137 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2859,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3916,Z1003,Z1003⟩,(R u64 Z1602 64),Z2260⟩,⟨⟨Z521,Z3211,Z521,Z521⟩,⟨Z1200,Z3983,Z1200,Z1200⟩,Z1768,Z2433⟩,⟨⟨(R u70 Z676 70),Z3446,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1384,Z4047,Z1384,Z1384⟩,(R u46 (R u6 Z1914 6) 46),Z2647⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3789,Z913,Z913⟩,⟨Z1522,Z4127,Z1522,Z1522⟩,(R Z2195 u59 59)⟩,⟨⟨(R u65 Z403 65),(R Z2906 u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1048,Z3932,Z1048,Z1048⟩,(R Z1636 u128 128),Z2291⟩,⟨⟨Z555,(R u64 Z3273 64),Z555,Z555⟩,⟨(R u121 Z1261 121),Z3999,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1798,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z729 71),Z3515,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1406,Z4063,Z1406,Z1406⟩,(R u7 Z1977 7),Z2663⟩⟩,⟨⟨⟨Z190,Z2810,Z190,Z190⟩,⟨Z948,Z3861,Z948,Z948⟩,⟨Z1541,Z4143,Z1541,Z1541⟩,(R Z2222 u123 123)⟩,⟨⟨Z453,(R u58 (R u57 Z2954 57) 58),Z453,Z453⟩,⟨(R u70 Z1102 70),Z3950,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1685 65),(R u46 Z2333 46)⟩,⟨⟨Z577,Z3331,Z577,Z577⟩,⟨(R Z1318 u122 122),Z4015,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1837,Z2570⟩,⟨⟨Z777,Z3579,Z777,Z777⟩,⟨Z1422,Z4079,Z1422,Z1422⟩,Z2017,Z2685⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2839,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3900,Z980,Z980⟩,⟨Z1571,Z4159,Z1571,Z1571⟩,Z2238⟩,⟨⟨Z480,(R u121 Z3136 121),Z480,Z480⟩,⟨(R u71 Z1152 71),Z3967,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1733,Z2411⟩,⟨⟨Z618,Z3401,Z618,Z618⟩,⟨Z1365,Z4031,Z1365,Z1365⟩,Z1880,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z832 65),Z3641,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1459,Z4095,Z1459,Z1459⟩,Z2060,Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3724,Z889,Z889⟩,⟨Z1508,Z4115,Z1508,Z1508⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z3920,Z1022,Z1022⟩,Z1614,Z2264⟩,⟨⟨Z526,Z3252,Z526,Z526⟩,⟨Z1210,Z3987,Z1210,Z1210⟩,Z1775,(R u64 Z2445 64)⟩,⟨⟨(R u7 Z694 7),Z3469,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4051,Z1388,Z1388⟩,(R u70 Z1938 70),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2796,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3803,Z925,Z925⟩,⟨Z1528,Z4131,Z1528,Z1528⟩,Z2200⟩,⟨⟨(R u65 Z411 65),(R Z2910 u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1056 u69 69),(R Z3936 u62 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,Z2316⟩,⟨⟨Z560,(R u64 Z3283 64),Z560,Z560⟩,⟨(R Z1290 u25 25),Z4003,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1821,(R u121 Z2522 121)⟩,⟨⟨Z739,Z3539,Z739,Z739⟩,⟨Z1410,Z4067,Z1410,Z1410⟩,(R u71 Z1991 71),Z2667⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2818,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z957,Z3880,Z957,Z957⟩,⟨Z1549,Z4147,Z1549,Z1549⟩,Z2226⟩,⟨⟨Z460,Z3052,Z460,Z460⟩,⟨(R u7 Z1113 7),Z3955,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,Z2385⟩,⟨⟨Z590,Z3339,Z590,Z590⟩,⟨Z1322,Z4019,Z1322,Z1322⟩,Z1842,Z2579⟩,⟨⟨Z786,Z3594,Z786,Z786⟩,⟨Z1426,Z4083,Z1426,Z1426⟩,Z2028,Z2689⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2844,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z985,Z3904,Z985,Z985⟩,⟨Z1576,(R Z4163 u62 62),Z1576,Z1576⟩,Z2242⟩,⟨⟨Z493,(R u121 Z3143 121),Z493,Z493⟩,⟨Z1158,Z3971,Z1158,Z1158⟩,Z1743,Z2415⟩,⟨⟨(R Z627 u69 69),Z3422,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1372 u123 123),Z4035,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1886,Z2621⟩,⟨⟨Z845,Z3653,Z845,Z845⟩,⟨Z1469,Z4099,Z1469,Z1469⟩,(R u121 Z2093 121),(R (R Z2726 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3763,Z896,Z896⟩,⟨Z1512,Z4119,Z1512,Z1512⟩,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2889,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3924,Z1032,Z1032⟩,Z1619,Z2268⟩,⟨⟨Z537,(R (R Z3259 u123 123) u128 128),Z537,Z537⟩,⟨(R u121 Z1246 121),Z3991,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1783,Z2466⟩,⟨⟨Z709,Z3500,Z709,Z709⟩,⟨Z1392,Z4055,Z1392,Z1392⟩,(R u70 Z1950 70),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2802,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3823,Z931,Z931⟩,⟨Z1532,Z4135,Z1532,Z1532⟩,Z2207⟩,⟨⟨Z422,(R u121 Z2941 121),Z422,Z422⟩,⟨(R u70 Z1086 70),Z3942,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R Z2323 u110 110)⟩,⟨⟨Z565,Z3319,Z565,Z565⟩,⟨Z1300,Z4007,Z1300,Z1300⟩,Z1825,(R u121 Z2529 121)⟩,⟨⟨Z752,Z3564,Z752,Z752⟩,⟨Z1414,Z4071,Z1414,Z1414⟩,(R u71 Z1999 71),Z2677⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2823,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z972,Z3884,Z972,Z972⟩,⟨Z1562,(R Z4151 u62 62),Z1562,Z1562⟩,Z2230⟩,⟨⟨Z469,Z3098,Z469,Z469⟩,⟨(R u7 Z1127 7),Z3959,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1720,Z2394⟩,⟨⟨(R Z601 u5 5),Z3375,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4023,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1850,(R Z2588 u122 122)⟩,⟨⟨Z792,Z3613,Z792,Z792⟩,⟨Z1436,Z4087,Z1436,Z1436⟩,Z2042,Z2693⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2849,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3908,Z992,Z992⟩,⟨Z1582,(R Z4167 u62 62),Z1582,Z1582⟩,Z2252⟩,⟨⟨Z504,(R u121 Z3150 121),Z504,Z504⟩,⟨Z1174,(R Z3975 u62 62),Z1174,Z1174⟩,Z1747,Z2420⟩,⟨⟨Z633,Z3432,Z633,Z633⟩,⟨Z1376,Z4039,Z1376,Z1376⟩,Z1895,Z2627⟩,⟨⟨Z856,Z3660,Z856,Z856⟩,⟨Z1477,Z4103,Z1477,Z1477⟩,(R u121 Z2102 121),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3782,Z902,Z902⟩,⟨Z1517,Z4123,Z1517,Z1517⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2897,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1039,Z3928,Z1039,Z1039⟩,Z1627,Z2273⟩,⟨⟨Z551,(R u64 Z3269 64),Z551,Z551⟩,⟨(R u121 Z1255 121),Z3995,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1794,(R (R Z2482 u110 110) u128 128)⟩,⟨⟨(R u71 Z721 71),Z3509,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1402,Z4059,Z1402,Z1402⟩,(R u7 Z1967 7),Z2659⟩⟩,⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z939,Z3830,Z939,Z939⟩,⟨Z1536,Z4139,Z1536,Z1536⟩,(R Z2217 u123 123)⟩,⟨⟨Z437,(R (R (R u121 Z2945 121) u122 122) u123 123),Z437,Z437⟩,⟨(R u70 Z1095 70),Z3946,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),(R Z2327 u110 110)⟩,⟨⟨Z569,Z3323,Z569,Z569⟩,⟨Z1307,(R Z4011 u62 62),Z1307,Z1307⟩,Z1830,Z2541⟩,⟨⟨Z769,Z3574,Z769,Z769⟩,⟨Z1418,(R Z4075 u62 62),Z1418,Z1418⟩,(R u71 Z2004 71),Z2681⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2835,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z976,Z3896,Z976,Z976⟩,⟨Z1566,Z4155,Z1566,Z1566⟩,Z2234⟩,⟨⟨Z474,(R (R Z3102 u122 122) u123 123),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3963,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,Z2399⟩,⟨⟨Z610,Z3384,Z610,Z610⟩,⟨(R (R Z1348 u25 25) u59 59),Z4027,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3620,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4091,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2049,Z2697⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2855,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3912,Z999,Z999⟩,Z1586,Z2256⟩,⟨⟨Z512,(R (R Z3206 u122 122) u128 128),Z512,Z512⟩,⟨Z1191,Z3979,Z1191,Z1191⟩,Z1752,Z2425⟩,⟨⟨(R u70 Z664 70),Z3437,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4043,Z1380,Z1380⟩,(R Z1903 u69 69),(R Z2642 u123 123)⟩,⟨⟨Z873,Z3688,Z873,Z873⟩,⟨Z1481,Z4107,Z1481,Z1481⟩,(R u121 Z2109 121),Z2749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
