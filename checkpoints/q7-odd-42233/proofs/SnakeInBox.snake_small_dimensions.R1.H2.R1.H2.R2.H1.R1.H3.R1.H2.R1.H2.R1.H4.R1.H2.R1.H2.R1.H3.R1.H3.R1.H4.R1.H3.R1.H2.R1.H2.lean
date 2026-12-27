import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s1650183 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 139652607492186) (lf 141841429446674) (lf 141841429446674)) (lf 1080969475564880040) (lf 5973368901) (lf 1007723)) (node (lf 120409073885339) (lf 104466155389082) (lf 123710025195727) (lf 3227913)) (node (lf 11476967587) (lf 9445602264933595545760) (lf 1908841) (lf 3211601)) (node (lf 102816082649251) (lf 129207314768067) (lf 132507192090831) (lf 105563317338136))) (node (node (lf 1679533) (lf 1387141673934684180) (lf 123709622395033) (lf 69826975227999)) (node (lf 10805813403) (lf 105565801365660) (lf 53332555735073) (lf 3195163)) (node (lf 56628540153895) (lf 4899512387) (lf 15638012073) (lf 3490145)) (node (lf 11611234469) (lf 15906513101) (lf 8855513644349823500462) (lf 126455112319016))) (node (node (lf 1677893651) (lf 3825655849) (lf 122610379350171) (lf 8658083953)) (node (lf 6375596059) (lf 106115691405487) (lf 9445746396616225063072) (lf 3375413)) (node (lf 1035923583082487970) (lf 127007486189767) (lf 7584194667) (lf 3309935)) (node (lf 4228243495) (lf 16040730831) (lf 132506789224625) (lf 1523770))) (node (node (lf 101715631349897) (lf 12953526425) (lf 6510321741) (lf 17248952513)) (node (lf 53330676293661) (lf 9371810785588751483038) (lf 1603340847951675428) (lf 3309887)) (node (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 130307833036972) (lf 3375485)) (node (lf 62125695672361) (lf 12396716465226540220488) (lf 811059) (lf 119860189937736)))) (node (node (node (node (lf 13020446866) (lf 139653010145376) (lf 13020446866) (lf 13020446866)) (lf 417811) (lf 5973254165) (lf 8523833435)) (node (lf 120409073868947) (lf 4094124077) (lf 140202833862815) (lf 3260685)) (node (lf 2751766563) (lf 4765294659) (lf 62129454243913) (lf 3424597)) (node (lf 837765199746654370) (lf 5167996997) (lf 132507192058031) (lf 123155503644696))) (node (node (lf 1695903) (lf 93696104730989123407855654) (lf 1794139) (lf 115457138711704186634747966)) (node (lf 10805813397) (lf 35738356244535) (lf 106390194929471083827036192) (lf 3178785)) (node (lf 10846928735012546469922) (lf 598085) (lf 61030076801099) (lf 3424613)) (node (lf 12685025453) (lf 8707854109071898132676) (lf 1974385) (lf 102266795671606))) (node (node (lf 204821) (lf 31339772715033) (lf 999920078253801626) (lf 70927023743041)) (node (lf 10805829787) (lf 106115691372703) (lf 811043) (lf 3506485)) (node (lf 26940786663461) (lf 126457663250626) (lf 7315742797) (lf 3457393)) (node (lf 12819243183) (lf 14966972615) (lf 8892402629997261095088) (lf 128655343566906))) (node (node (lf 7969822186296669536392) (lf 34638710399019) (lf 123709890977997) (lf 3162371)) (node (lf 106113677910169) (lf 96718788228421268288241712) (lf 108203214782563847118798886) (lf 3440961)) (node (lf 8560118009301034107016) (lf 1663051) (lf 69826572574827) (lf 3473789)) (node (lf 11216124835161333678124) (lf 123709085556937) (lf 8523800631) (lf 131954818023496)))) (node (node (node (node (lf 11275534473) (lf 131957099724906) (lf 11275534473) (lf 11275534473)) (lf 3959840787) (lf 1531274456344330260) (lf 8657936477)) (node (lf 1946378261) (lf 4094124061) (lf 1144037465621381278) (lf 3211535)) (node (lf 335909) (lf 5570617411) (lf 7047028777) (lf 3359067)) (node (lf 3288703019) (lf 7315497029) (lf 131407411994831) (lf 139648178307096))) (node (node (lf 1812111379) (lf 105015642742935) (lf 52232909905995) (lf 141304358887615)) (node (lf 14832345237) (lf 69823216705591) (lf 123710025113761) (lf 3408169)) (node (lf 100617059377319) (lf 13423386818) (lf 131407546245323) (lf 3424615)) (node (lf 15906349229) (lf 7449747535) (lf 111225898279995991999184944) (lf 119858981978166))) (node (node (lf 1252017190694215698) (lf 106115288719529) (lf 1810525) (lf 8657838145)) (node (lf 10671579287) (lf 105015911309487) (lf 7315677253) (lf 3424567)) (node (lf 89464347826474012186542088) (lf 128106595147973) (lf 7584194637) (lf 3424627)) (node (lf 16040452267) (lf 1712209) (lf 1007735) (lf 1572928))) (node (node (lf 50029725442067) (lf 94905178115550791936065562) (lf 1826911) (lf 3227907)) (node (lf 123708011454621) (lf 106115691421873) (lf 131407277777095) (lf 3227975)) (node (lf 58827831894059) (lf 58829979607107) (lf 69826572574799) (lf 3383707)) (node (lf 132504104607919) (lf 1008921229322191048) (lf 2105529) (lf 1884262)))) (node (node (node (lf 630829) (lf 3422855189) (lf 6510288921) (lf 14020102023849020457020)) (node (lf 6241394717) (lf 499741) (lf 53332690051105) (lf 3326223)) (node (lf 11544076450) (lf 13624729795) (lf 15638257865) (lf 3342687)) (node (lf 7315267629) (lf 14832738507) (lf 140203773452495) (lf 109962437656616))) (node (node (lf 10403094675) (lf 855785096552431766) (lf 104576584825608357357961242) (lf 140754603065534)) (node (lf 4228128799) (lf 96111964126363120197550110) (lf 8302034753247350751392) (lf 3260715)) (node (lf 127005338427555) (lf 56630151028807) (lf 1071986469458493610) (lf 3391851)) (node (lf 4228259887) (lf 7449862223) (lf 132507192074449) (lf 131953610063926))) (node (node (lf 86871620378770) (lf 12416639145) (lf 6241869901) (lf 17249067201)) (node (lf 14966579351) (lf 140200551866527) (lf 1603340847951921220) (lf 3391803)) (node (lf 101716705222823) (lf 128107668906181) (lf 132507057873101) (lf 3252619)) (node (lf 8781505959783715651750) (lf 62127843418185) (lf 1007715) (lf 128655746220096))) (node (node (lf 10404368998033204142098) (lf 104466222637226) (lf 69825498701903) (lf 3482023)) (node (lf 1008911880453079196) (lf 106115691323553) (lf 130857454854310) (lf 3162443)) (node (lf 102816082665643) (lf 120410282221763) (lf 69826438291503) (lf 3539327)) (node (lf 132504104607913) (lf 680003) (lf 17248886969) (lf 123159932829786))))) (node (node (node (node (node (lf 1335443) (lf 126458870415456) (lf 1335443) (lf 1335443)) (lf 450611) (lf 5973368853) (lf 1007707)) (node (lf 102815008776339) (lf 1548349) (lf 140202833862875) (lf 3178765)) (node (lf 11476983971) (lf 9445602264933595480224) (lf 7584161895) (lf 3342673)) (node (lf 129204361715875) (lf 981897982156300482) (lf 132507192090799) (lf 109961363914776))) (node (node (lf 13691617436) (lf 1387141674337337364) (lf 15101272217) (lf 69826975096895)) (node (lf 10537361557) (lf 103916332482716) (lf 106390194929471084095537232) (lf 3244315)) (node (lf 56628003266595) (lf 5167947843) (lf 1080992019110232232) (lf 3514795)) (node (lf 12684992683) (lf 14832738501) (lf 9372026984762365821102) (lf 128654135607336))) (node (node (lf 1946329107) (lf 3825655833) (lf 121510733373595) (lf 8658083937)) (node (lf 4228112407) (lf 106115691405471) (lf 843875) (lf 3391797)) (node (lf 1035927981531660455) (lf 127007486173379) (lf 7584194667) (lf 3375473)) (node (lf 7449600047) (lf 13893198023) (lf 141303419117745) (lf 119859250413626))) (node (node (lf 6789122479188201341064) (lf 12416524441) (lf 6510321693) (lf 17248821441)) (node (lf 53330676293657) (lf 9371810785588483047582) (lf 1892455) (lf 3350935)) (node (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 131957301805228) (lf 3391869)) (node (lf 62126769446957) (lf 123709085573321) (lf 679987) (lf 123158724870216)))) (node (node (node (node (lf 40134926082057) (lf 128658296356966) (lf 40134926082057) (lf 40134926082057)) (lf 3959873587) (lf 1531274456747098180) (lf 8523833403)) (node (lf 837756402579759250) (lf 4094124061) (lf 140202699612367) (lf 3293453)) (node (lf 303139) (lf 5033730115) (lf 62129454243881) (lf 3473749)) (node (lf 1053937981860438178) (lf 5436448837) (lf 140203907735759) (lf 126454038577176))) (node (node (lf 1695919) (lf 93696104730989123407855638) (lf 52233044189259) (lf 115457138711704186634616894)) (node (lf 12684894365) (lf 69823350956091) (lf 106390194929469984315408416) (lf 3211553)) (node (lf 10847144912193109418018) (lf 630853) (lf 61030076801067) (lf 3457381)) (node (lf 15906250925) (lf 1695823) (lf 62129856913489) (lf 105565330604086))) (node (node (lf 237589) (lf 4362543145) (lf 122060556427418) (lf 70927023611969)) (node (lf 10805829783) (lf 140200686117047) (lf 7181492323) (lf 3522869)) (node (lf 57728186064937) (lf 44535120453701) (lf 925805) (lf 3482023)) (node (lf 16040468655) (lf 16040714439) (lf 9445818464107209818288) (lf 131953878499386))) (node (node (lf 7969822190145161576584) (lf 34638576115739) (lf 123709890977949) (lf 3187075)) (node (lf 123705863954585) (lf 96718788228421268288241696) (lf 108202919607636519910162470) (lf 3522881)) (node (lf 1400875) (lf 58829040083011) (lf 69826572574823) (lf 3506557)) (node (lf 106114751783085) (lf 132505178579145) (lf 7986798647) (lf 139651399532616)))) (node (node (node (node (lf 13423018121) (lf 139653681234026) (lf 13423018121) (lf 13423018121)) (lf 3825623077) (lf 1531274456746983444) (lf 1711438235333132380)) (node (lf 6241361947) (lf 532541) (lf 1144036915530023070) (lf 3244303)) (node (lf 368677) (lf 6644392003) (lf 62129453998121) (lf 3391835)) (node (lf 3020251173) (lf 7315628109) (lf 131407411994799) (lf 100066832859176))) (node (node (lf 3422724115) (lf 104465954168998) (lf 52232909905947) (lf 141304358756543)) (node (lf 14832607389) (lf 69823216705583) (lf 141302345474209) (lf 3424553)) (node (lf 127005338443943) (lf 13691822274) (lf 131407411765419) (lf 3457383)) (node (lf 8707709976289488486564) (lf 5302214727) (lf 111225898279995991998988336) (lf 123157516910646))) (node (node (lf 87421443301523) (lf 106115288719513) (lf 6510321755) (lf 70926084087873)) (node (lf 12819095707) (lf 105015911309471) (lf 7315677221) (lf 3473719)) (node (lf 89464347826477860678582280) (lf 119311039013063) (lf 7584194605) (lf 3473779)) (node (lf 12819226791) (lf 53331750412361) (lf 974947) (lf 119859653066816))) (node (node (lf 50031738724379) (lf 105016045559963) (lf 53332690034767) (lf 3326211)) (node (lf 123708011454617) (lf 106115691389105) (lf 128108608413863) (lf 3342663)) (node (lf 58827831861283) (lf 12175256455500821782594) (lf 69826572574767) (lf 3408255)) (node (lf 106114751766697) (lf 1080978823360118984) (lf 1908953) (lf 1917034)))) (node (node (node (lf 147339658756124) (lf 1387141674337452068) (lf 5973286937) (lf 1711434935858593852)) (node (lf 4093878293) (lf 106115557187757) (lf 53332690018385) (lf 3227927)) (node (lf 11544101029) (lf 111063963566275) (lf 15638257833) (lf 3408225)) (node (lf 4094009381) (lf 15906480331) (lf 140203773452463) (lf 1376296))) (node (node (lf 10403111059) (lf 104465886920854) (lf 104576584816600607743361050) (lf 140754602934462)) (node (lf 6375612447) (lf 96114251527134608856825886) (lf 9445746397716005191840) (lf 3309867)) (node (lf 127005875298467) (lf 1468216364308684866) (lf 129758144315562) (lf 3441003)) (node (lf 7449485359) (lf 14027448523) (lf 141303419347177) (lf 139650191573046))) (node (node (lf 100066162573463) (lf 12416639129) (lf 761947) (lf 141304358904001)) (node (lf 14966841503) (lf 140200551833775) (lf 1603340847951921188) (lf 3440955)) (node (lf 97318121824393) (lf 128106595131529) (lf 132507057873069) (lf 3449251)) (node (lf 1450033) (lf 62128917192781) (lf 1007699) (lf 131954281152576))) (node (node (lf 102815008792731) (lf 104466222637210) (lf 69825498701855) (lf 3514795)) (node (lf 2885984291) (lf 141300197728433) (lf 1071984270166769830) (lf 3195211)) (node (lf 102815948431523) (lf 129207314784459) (lf 110620845065368920025317422) (lf 92369177608216)) (node (lf 864788446912544936) (lf 679955) (lf 17248755897) (lf 126458467762266))))) (node (node (node (node (node (lf 1597587) (lf 128657893703776) (lf 1597587) (lf 1597587)) (lf 483379) (lf 6241804309) (lf 1007675)) (node (lf 120407194820755) (lf 4362575931) (lf 123710025195679) (lf 3195149)) (node (lf 93469629776035) (lf 9445602264933327044768) (lf 7047274569) (lf 3375445)) (node (lf 129205167055019) (lf 1053955576194228418) (lf 140203907735783) (lf 1245208))) (node (node (lf 148439304618014) (lf 1499191) (lf 14564270233) (lf 69826438225983)) (node (lf 12684861595) (lf 105565801250972) (lf 106390194929471084095537184) (lf 3277083)) (node (lf 56628540137507) (lf 565315) (lf 1925227) (lf 3375461)) (node (lf 15906218155) (lf 15906480325) (lf 9372026984762097385646) (lf 131952670539816))) (node (node (lf 172051) (lf 35737953558569) (lf 122610245001371) (lf 8658083905)) (node (lf 6375596055) (lf 140200686117051) (lf 876643) (lf 3424565)) (node (lf 1035927981531652258) (lf 113263121064130) (lf 893035) (lf 3408241)) (node (lf 11879702699) (lf 14966972619) (lf 9445818464107210014928) (lf 123157785346106))) (node (node (lf 7969714099905612644488) (lf 864792845495894168) (lf 761933) (lf 141303419248833)) (node (lf 10625612834976808796184) (lf 9371806279240076607646) (lf 65428391780423) (lf 3375425)) (node (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 1957999) (lf 3416479)) (node (lf 62126769446953) (lf 132505178595529) (lf 13651140118577370775602) (lf 126457259802696)))) (node (node (node (node (lf 145140366901257) (lf 131956831289446) (lf 145140366901257) (lf 145140366901257)) (lf 3691405347) (lf 1531274456747098132) (lf 8255266875)) (node (lf 981871590655615122) (lf 499771) (lf 140202699612319) (lf 3326221)) (node (lf 3020234789) (lf 6644342851) (lf 7584161865) (lf 3490133)) (node (lf 1053944579064422562) (lf 6241787981) (lf 140203907735727) (lf 128653061865496))) (node (node (lf 13825851550) (lf 93696104703966975552176150) (lf 52233044189211) (lf 115457101795695841518534718)) (node (lf 14832378013) (lf 69823350956087) (lf 141302345490653) (lf 3277089)) (node (lf 100616656707747) (lf 112713432342723) (lf 109412288176133265261609034) (lf 3359079)) (node (lf 12684992677) (lf 5436465227) (lf 62129856716849) (lf 109963377180726))) (node (node (lf 10470203538) (lf 4362543129) (lf 120960977551514) (lf 8657969249)) (node (lf 12819112095) (lf 140200686117039) (lf 6913024035) (lf 3359031)) (node (lf 89464347826477860678582308) (lf 99135754527527676485877828) (lf 7584194637) (lf 3359091)) (node (lf 11745452199) (lf 16040845519) (lf 9445818464106941382832) (lf 139650460008506))) (node (node (lf 7969822190145161560200) (lf 94905178124558541550665770) (lf 121510666272924) (lf 3195139)) (node (lf 123708011454623) (lf 96718788228421268288176160) (lf 108203214755541699262988326) (lf 3547567)) (node (lf 32438613270563) (lf 58829979623499) (lf 62129856897103) (lf 3539325)) (node (lf 106114751783081) (lf 132506252353741) (lf 2105577) (lf 1785946)))) (node (node (node (node (lf 13423149193) (lf 139654083887216) (lf 13423149193) (lf 13423149193)) (lf 4094058533) (lf 1777753) (lf 1711438235333132348)) (node (lf 2214830101) (lf 4362575917) (lf 1843297) (lf 3260687)) (node (lf 95119098552483) (lf 13356277955) (lf 16175145191) (lf 3440987)) (node (lf 7315234859) (lf 14027432139) (lf 140203773485263) (lf 102265856147496))) (node (node (lf 1812127763) (lf 104465954168982) (lf 52232909840411) (lf 140203773386943)) (node (lf 1302559) (lf 69823216705567) (lf 123709622460577) (lf 3457321)) (node (lf 127005875314855) (lf 13691846853) (lf 130857723322570) (lf 3539303)) (node (lf 3288719403) (lf 7449731147) (lf 111225898279994892218925104) (lf 126456051843126))) (node (node (lf 100615582834835) (lf 12953526455) (lf 6510321755) (lf 17249067249)) (node (lf 14966579355) (lf 140200551866551) (lf 6644342821) (lf 3522871)) (node (lf 97318121824421) (lf 119310502125705) (lf 893005) (lf 3506547)) (node (lf 16040452263) (lf 62128917192783) (lf 974931) (lf 123158187999296))) (node (node (lf 50031738707987) (lf 103916399583387) (lf 69825498701915) (lf 3350935)) (node (lf 864779649745649816) (lf 106115691389089) (lf 131407143297191) (lf 3408201)) (node (lf 10994520702001000833058) (lf 12175328513094859710530) (lf 69826438324327) (lf 3441023)) (node (lf 132503030833321) (lf 1080987069898670284) (lf 1908921) (lf 1966192)))) (node (node (node (lf 1417373) (lf 1387141674337452052) (lf 53332287234073) (lf 1711438234393477180)) (node (lf 6241624093) (lf 106115557187741) (lf 53332690018337) (lf 3490073)) (node (lf 1368103) (lf 1613893) (lf 16175145161) (lf 3440993)) (node (lf 7315365933) (lf 14027432133) (lf 9372026984762366017742) (lf 119858042454056))) (node (node (lf 84672462880915) (lf 1515577) (lf 104576584825607806998102042) (lf 140203706269886)) (node (lf 2080595991) (lf 96114251527134608588390430) (lf 9445746397716005126304) (lf 3178801)) (node (lf 127005875364007) (lf 113812943986883) (lf 130857655943338) (lf 3457387)) (node (lf 4228243499) (lf 14027448519) (lf 141303419347153) (lf 105565599039546))) (node (node (lf 100066162565266) (lf 106115288604825) (lf 794717) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 1603338648525766692) (lf 3522875)) (node (lf 101716705222793) (lf 8560262142083443769540) (lf 131957302051020) (lf 3187075)) (node (lf 62126769446959) (lf 62128917192777) (lf 1007667) (lf 139650862661696))) (node (node (lf 120407194837147) (lf 855787295844155546) (lf 69825364451359) (lf 3547567)) (node (lf 6644129827) (lf 7121298999747529801888) (lf 127558852591782) (lf 3342667)) (node (lf 129204227498147) (lf 120410416439491) (lf 132507192090855) (lf 100065759117336)) (node (lf 1080961229026328744) (lf 6107586627) (lf 140753059381432) (lf 128657491050586))))) (node (node (node (node (node (lf 1597603) (lf 131956428636256) (lf 1597603) (lf 1597603)) (lf 417827) (lf 5570600981) (lf 8523833451)) (node (lf 120409073901723) (lf 4362575931) (lf 140202833862863) (lf 3244301)) (node (lf 1351717) (lf 9445602263833815416992) (lf 7047274537) (lf 3391829)) (node (lf 129205167022243) (lf 5436448843) (lf 132507192058063) (lf 119856968712216))) (node (node (lf 1433759) (lf 65425170178103) (lf 123159866572952) (lf 115457138711704186634747998)) (node (lf 14832345243) (lf 1564735) (lf 106390194929471084095471648) (lf 3490077)) (node (lf 56628540203047) (lf 5167980613) (lf 61030211084331) (lf 3391845)) (node (lf 11879686309) (lf 15906611405) (lf 9372022478413690945710) (lf 139649252048936))) (node (node (lf 1946361877) (lf 35737953558553) (lf 122060556427466) (lf 70927023743073)) (node (lf 6375858207) (lf 106115691372719) (lf 811075) (lf 3473717)) (node (lf 1384489) (lf 126457663258823) (lf 7315742797) (lf 3441009)) (node (lf 11879702695) (lf 16040714443) (lf 9445818464107210014896) (lf 126456320278586))) (node (node (lf 7969822190145161576596) (lf 1531963) (lf 761885) (lf 1157564758318907584)) (node (lf 88521357631641) (lf 1581121) (lf 108203214782563847118798918) (lf 3408193)) (node (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 62129856929895) (lf 3441021)) (node (lf 11215908654132681343016) (lf 132506252353743) (lf 8523800679) (lf 128656283091016)))) (node (node (node (node (lf 110512261243017) (lf 139653412798566) (lf 110512261243017) (lf 110512261243017)) (lf 3691405331) (lf 1531272257321074708) (lf 8255135803)) (node (lf 1286173) (lf 4094124077) (lf 1008928926708908190) (lf 3162383)) (node (lf 3020234789) (lf 5033746499) (lf 7584161833) (lf 3539285)) (node (lf 1417261) (lf 6241755205) (lf 140203773485287) (lf 131951596797976))) (node (node (lf 1543675923) (lf 105015777091751) (lf 51133398212635) (lf 141304358887647)) (node (lf 12684861589) (lf 69823350956063) (lf 123710025212065) (lf 3227943)) (node (lf 127004935774371) (lf 112163609419970) (lf 109412288176133265261609002) (lf 3408231)) (node (lf 15906218149) (lf 6376005711) (lf 111225898279995991999184976) (lf 1490998))) (node (node (lf 10470228117) (lf 3825541145) (lf 122060489179290) (lf 8657969217)) (node (lf 14966595743) (lf 140200686117023) (lf 7181459523) (lf 3408183)) (node (lf 89464347790445215167578120) (lf 99135754527527676485861384) (lf 7584194605) (lf 3391859)) (node (lf 12819226795) (lf 8781650092566125297862) (lf 9445818463007429755056) (lf 109964048269376))) (node (node (lf 1269787) (lf 94905178124558541550665754) (lf 123160135041180) (lf 3219847)) (node (lf 123705863938201) (lf 96718788228420168508112928) (lf 108203214782563847118569510) (lf 3211591)) (node (lf 58827831877675) (lf 58829979639883) (lf 62129856897071) (lf 3359103)) (node (lf 132503030849705) (lf 132506252353737) (lf 2105561) (lf 1835104)))) (node (node (node (lf 368669) (lf 4094058517) (lf 6510288969) (lf 1711438235333001276)) (node (lf 4093911069) (lf 499757) (lf 53332690051153) (lf 3293455)) (node (lf 11275640994) (lf 13624713411) (lf 132506789404841) (lf 3318163)) (node (lf 4094042157) (lf 13758980293) (lf 140203773485231) (lf 105564391079976))) (node (node (lf 10134659219) (lf 101167352037526) (lf 104576584825608357357961290) (lf 140754603065566)) (node (lf 2214846491) (lf 69823216672799) (lf 9445746397716005191888) (lf 3195179)) (node (lf 100617059360931) (lf 1630279) (lf 130857723322538) (lf 3359083)) (node (lf 3288719399) (lf 6375989319) (lf 141303419363561) (lf 128655075131446))) (node (node (lf 100615985504407) (lf 101717107875993) (lf 53332555816989) (lf 17249067233)) (node (lf 12819095703) (lf 140200551866543) (lf 7315431461) (lf 3359035)) (node (lf 101716168335525) (lf 128107132035269) (lf 892973) (lf 3539315)) (node (lf 16040583343) (lf 53331750395977) (lf 974899) (lf 126456722931776))) (node (node (lf 10404224882845128286226) (lf 105015911211163) (lf 53332690034719) (lf 3449251)) (node (lf 1008894837821505688) (lf 141300197744825) (lf 130857454854342) (lf 3457353)) (node (lf 10994736874783114616866) (lf 120410416455883) (lf 69826438291535) (lf 3473791)) (node (lf 132504104607917) (lf 745555) (lf 1777849) (lf 2080894)))) (node (node (node (lf 1679517) (lf 1387139474911428628) (lf 15101272265) (lf 2089087)) (node (lf 85837127663781805736280084) (lf 105565801365676) (lf 53332689952801) (lf 3162395)) (node (lf 56628003282983) (lf 4899512387) (lf 16175145129) (lf 3473761)) (node (lf 11879686315) (lf 14832771277) (lf 9372026984762366017710) (lf 123156577386536))) (node (node (lf 1220629) (lf 4362543159) (lf 122610379350219) (lf 2105473)) (node (lf 4228112411) (lf 106115691405495) (lf 9445746397715736690848) (lf 3211569)) (node (lf 819750800968704162) (lf 127007083520195) (lf 1941613) (lf 3285391)) (node (lf 7449468971) (lf 14966989007) (lf 141303419314385) (lf 109963645616186))) (node (node (lf 84628054252200188107194376) (lf 12953526441) (lf 6510321693) (lf 17248952545)) (node (lf 1318945) (lf 7084410014100092207262) (lf 1603340847549022244) (lf 3277119)) (node (lf 128104984289417) (lf 7969930299079227113608) (lf 131957302050988) (lf 3219847)) (node (lf 35737416605737) (lf 12396644407632502292552) (lf 811091) (lf 1638472))) (node (node (lf 120407060603027) (lf 103366643761306) (lf 12913153249393756454942) (lf 3383707)) (node (lf 11208532131) (lf 9445602264933595545776) (lf 130857387475110) (lf 3178833)) (node (lf 129205167038635) (lf 129207314800843) (lf 140203907735787) (lf 102264782405656)) (node (lf 1080969475564880044) (lf 6107586579) (lf 1040507) (lf 131956025983066))))))
set_option maxRecDepth 524288 in
private def p1650183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b24cfc87711f11b163ad86c48e731d9439c499d81420c024cdc0d504f526662ac855b00451a3e347802488c7118c14c8616932f0adc4cac47b0c55264e023829904391a2e00d87170d1526462ef84d88107020c004498f8c021d262a18614896b12d42e743a18b8e0e842e6471f8e921d2c38f498d819e0c124c5c0ad004526262ff86148cdb19b40004987830a09e24c2c521084a17f24c1c039014601324c0c101023125fe08182788edf1dbc2d846df801e1094035456d8c06115430942bb8ada15bc01286df057525f62ba862692f7061c13c497985060bfa48ec0c9014203da06ec0ed010e0372396c91d0e5902ae18282ff015603da4bbc5b10c2a25d63b187448abf0a0413c80a5107515762ae80210abd2186300886092e7130c2f3856b09d125c609a823292df143c47f496d84160ac4137496b904e18a44b4c2ab0f55259e3d785e90fed259609d823a8e3b1d9c38e84630c2e025c2524963868a0ef41e585c892c30f742b385090a8616ba4afc2c900ae08d24aec7c9050e1f624adc3a107e12566328893091ab130c46a495784160aa4114474187ee105c3a0474f8e9e17924aac58d05ae18e24a9c41707ee23f24a8c20504061ea24a7c111129e24423aec4c3098a202a347c75d0d1d253e43c821a929b0c5c1c2488d89ce223426c494b840a086a395c40b0e5613724a4c7670c35251e30085450c2525162ff8612928707942da49418a06136249fc54b065224f6309889f08151c263ad87089277163c31b49398c9a143430989378cee136a394c75b0e51248649b8776913b17fc2a5889d1242184a36ac6ed0da924de39984e6926b181c31449338986152c33549318526185a497c74b0e910d361ee834c925b0aac314492b8a82131426d46938d260092494c5650b951c863918720924f18042a1861291e7001404488f290ab215429749258c0a0a3430b46b58c0a1ad2491c103031524864378760923f1db4365821a8edf1dbc48ec7710e85246e4568616923322b43134917894a185c48ac7630e35244e101821a9223044443548f98c0e23e2487c5650c4d24360a485b09217038c25249098092087a483c12109d1241620b83dd09451b463ad86d092071dd4398c75b0e612406088821b10f221b247fc1e50b6123f6194840a91f7193430948f98ad2189a47bc259046d23d609d84fe91e70e1422746eb8c02186a33ec67d0dd523c61c2844c91df15d427348ed87ba19342da48eb8c3619de33b872891d30f742d748e78ca60f742da48e58aea13a2471c5450c352386154822a91bf151430a4547898a151c19584d88cdb1d7c33646858d0a009246ec0470439236e14282ea8d071a0c00d48d980921032335c32909b119a6335866891af012410e48d586521d0626c872b081515ee012857b0d2e1c5c3a048d382de05cc21c843700e601d41b8836d106123462e98111119e21e426d48cf8bae0124088824f043d1be63ae86f885430c5c1cb8332853f0a8400e829e8cff17fc30b87610cfe1dbc41348cd826a059a465c589027213e2464c6370c760b3c43348c78fbe107c3f748c587460cca45fc8bf0a1a143c3cc48c38b121732460c5030fe1017e127800b00bd22fe3f485110f4922f645e87e50a221e8245ec5050a0e1e62065c0cb01ae0c0a45dc3c70776173239bc61b0ec219fc39b874d0a5a10c42f248b9884212fa45bc34109ed22d62cc802c90bb162442e48b38c1222a2458c5cf0396171237bc74b0ded22be30988ad90ee1d82455c57f109d22a62f482ad0c55223643787248573009415c86df8d2a1cfc36f4699875e223233ac0250cea1a62453c28d04dd22962f385770c4d228e04482808d671d6c35948a18cee1b1244fc6770e1122762b584c309cd226e26184ec91330afc11a4897826a13e244ac2d504f5224e2cc86369123074c016488f8d861b9a446c3b10c4d1b0e3b286c28e4f21dc31446e58eca1c9a34ec7230d391b3636687710dc91a7e3ae869e911718ac1dc86288d431d7c350488983f20c1235ac2870c2d054636381510cf319e435a48878bca1b043b8874c910b161431c47638eca1d8a441c8770d81220641686c08e1b0e0422746cb8cfa1b2a33dc67b0e1921fe207872b8e561d2c385487d843e21ee38687230d911c1e3b2870690f320fc36348778ee21dba43ac4550c2d1abe3ac86ae8daf19fc36b46f18eb21bc235cc73f0d7121ce102828d043521c6360886f8ee21cb2436c32909b921ae26184da90d306d40ba486787962142432c59b079600b2431c1870a79218626285410a5d217e097851b09f921762c3802c90b715f429e4859898a15142964857898a1514426852d10ab1d84429c7710e6d21460eb802c909f195431b484d8526191430a484b87361132424c0870059211e16c82d70059211602487888e671d2c3994843824a049c40ec81d00012106044844a907f19e4395483d891600b2417c001022620ba41dc5370a7a06c41cd802290730dec01146918b2a00b2342c6910cdf006c3378684906f159c27446698cd2000241ac3810a7520ce022804b10630004417c01b0cd21d74341482d8ee21b32415c37f1053122c22348278bd20ac431448258a96208e149861490430ca43f1433d867a207e1be831a903b0094336875f0d21206e34880248cef19dc3b34819862e14d240bc00f02c9) (ReplayFast.packedGroup 6 0xaac31544a9840a0a2425449dd93ba111a22bc45713ed28062b4880693ef01cc21c49ef870200224eec0d508990e4e1c9866e91bb081414588dc911f081444749d987b627da0cac28f0c2a06541364993856a0acc40d410f8aae043a2a4c20b13dd09ae3b387610dda10e421b807504d60ed44ec869687e30e541f843ad850e038c17540018fee1e6c1d68267127200042a487f913ae18ac22d89928a93099c49c89d708ba15224c9c8ad124900061d6820504ce24e415a82b300021fe44eb845b07ee24943b387610d2e1bb443b84370872189c1da807513b100064c9824f075a099c49c845d124a1d9c3b0876b0dda1c843f68475056a08141fb8697086e10e403980750001264e3cd8a150fdd1aa638c84a50d1e02544ee467388aa11d42a4c925115a18aa267c0e50d1e1aa2231c4631142264a230c76b0e4212921ebc46107ad12a6086822086d70acc15a8205051a11e43128693103619c43378a0306d61524267852c881311e438c869908c219cc25443ad8fee099c49c83ad08121fba295c2050ece1d8436286970dae09bc13680fd0a5605dc00b810d00f21ae6022822088130814146845d124a1d8436b887704de09b4314862b08f628943cd876708520a3435c823d08111ae60df86c5040a252c4d8821d1402042420186a50d2e1ae42958176944b1174492876110ee18ac23c847b0c520a3410286d704da06fc13787670d8a1c242148a210d12206c35280790096088420680fb0941288e0258220940308145038a01043928861fd804508190eb61338939075a1fba50fc4c312010eb63cd8a15047a117449283ad081310543b386c50e521d84102828d022217f411085010096011420184090d2a138426484c70aae155441843ad942a093c11e845d124a0a343c2876110ee1dac39087190ece1b14384872905660ad41028111142e088402287670e521f7c40d84250d8e17f434b85010759285622e89250ece1b143ad471988f22852191c68f10361a0c191866c8d8f1324263866c8d3b200c2ba880488ff19d438c847e89430fe41fd866c80bf1b2434e867b0d8e1bdc41f80490832002c1948a1700be12841a74a1d82060622447c285111d286e3ee82a90f75286634a872509b5285e19485110816177c436432387f20c8c2054a158d32128a509c32909c128463fa8a0f8ad21fca506c7d90ad21f6a505c4c50fe52826194841293630a24086894a911f01244d8888f043905f60be8536940f0814145804b04392816067830294071a8435b817704e22806018807893ff1adc40d49f98222130c434857913f1220e08884e0903b0f144a644cd899a207243ec57d09ed1bf610f83ad8bbe101c26e4387809221f446c40018626220c26284c90cda000435586fd01ca129c1c383ad06e927f61fc83fb0cd1236620c88d893f701243bd43ff87fe19c24fcc4dd10360e4433749f781ca12aa1ebc3d7094527d609088e493e720441ee87e68df31be434149f185561f424f7c2b1045527b61e5834493d70ef41f849e980ea20c24f3c23d0439279626184c50f8e163c3e4474f83ca1d3a4f1c2050e25276e4ed807693c3182c30788008ce7039433986ac93bf1fcc2c787f093b3131c4ec49dd8d520392441c2ab0eb2220c31549db8d42206a4ecc4c910391d66142875893af1fdc3f784750fd926d6105822892d325a44da49d5877e0f241b249d385520a1c17449d18f2e143c3ed49cf830e157a1edc3db07aa1a124e6c5450f6d272e0e881d50209272609c84fe938f266429a49c580560f1429e87510311270e30286010f91016e06c805a91cb132c2f388e49383201422a87fc937f0aac15887aa92d318ac4c28968937326e44dec545102526ee06a808a937326cc40949b78eba151426c49b58f7a22a43d449b3898a13624cbc54b0a8a20424c2c5e9056218aa4a7c027092116ee2db85bb0a6924e630285ff0f99237e06c80588f87180c30287c2913b07f40d58825833e14da3b8c28d0c0a152c3ad88a10c291d9600f808a8ebf14d43a885628eb704444394759840a1d5e125811104351d56154824505d11d4e1c0831a8ea314d40d2853c8e9f17ac10582a9048a048411486cd8d9a0ba2087c10f10d51d36320889c8e7f141c4a747238c9e209238bc60111bd1b8e0e289b280371b8c00d40018dc60002012c71700491a2639f86888ce71cfc33946718eb219c234dc7590d351a063ac86808df71d7c37d46b78ebe1ada34bc75b0d2d1c4e3b2874e8e231d9438946d98eca1b6234ac7710d291bb63b887108dbb1bb436e409f8e46027a2f2c7570bc91a9e3aa85e48d2f1d442f246958e9a1792346c7530bc9027e353809e804b1a5c01246898d2a009200dc68d00351a1e343801a8ce71a2400d40018ce60002338c67100011cde300873691a71834469489d8a06227215dc56b0575240628889009267152c49c488d8986223246ac50511a91426284893290af180442b49818bd2265a4b0c64d12c125ce131898492bf140c4b946df84c61b7a488c25312bd21a62838910904f182c413484d8bfe213242cc60110b106860d0898083230644434494d872e25324d9c19f03fd26c6071824d05d526be059846f135b008415249ab801e01aa4d4c37f0a69269e1e683bf0b9926962e383c10b9d268e1a585ae8e970dfc2c885348e7b1d2c39e49a1801e)) (q (ReplayFast.packedGroup 6 0x80c11f87750ef21b14368867d043608a40a4c14913270a4c32282e892bf062c13f48db847e0aa446d4933864a19c2496c2a504f524ae149804908ba106410e86c90d8a19ec3b3840d0bb62562494c41b1411017e024805e921b0444499487b8cc214742fe43b1822214441d848378032185215bc13f09f108ae09f84fe818b17a415b822b018a18aa418c03100ed20be23a86090c5610e4153806f04f5133e21184ce8eab1a5c4a4474f86160dca3a6c3f70e9914ce043844f0a660a023a6c0490aa51d1e0e581fc856b182c15a89948e8707b40ec45b583b60f442da4727890618ea381c1850a6d1c0615682288dff182c49646f78ec6184c383871309a2102a369c5ff126119e606d80d504f90d3e27b84fd0b1204fa0a9c4c3024217ac4da86cf0da61b9433c86f70e6613640a9834f09d214fc0ed83d112511b7626384c90cd1017e088805f043d0ec6194886d043e177c1d846bf83ca1d5235cc1110a1e07941ec86e905d11ace19481110e551ab628c83448d570b1432c863a8d53034c22746a786560c9441846a58d2a1d8234cc0d305bd1a2606780f88d03007c00e85608ceb14741b346738daa17922d9c3ef06c916ae18a834885770fbc260422d84f6068c14040c38406140c26188690e7e0484392829310de20b4274822d0452030c15d4573850e1d3a2a6c293049604441ec44e78a1e13142b484d9092f25bc1efc6e50e890f6639486c509b60e362f0821a8697033c07a432786520fdc186c30d09b1079e22581c1889e02cc1cc80228373042c41741b7852e155c30a41978992081c389414f8c8217fc2a584c30a06179c2b5814f0c52189c06381b9032e139c446874d0e5e1cc41c786e50ec61d1c43586150b5e02740cd86830d321a3a0cbc6410ad6179c2ff814f0c5206e431385030986152c0cb87470e8a1ca43b1886b09b2184c30a838f013a066c0e041978bfe19042b585e7029e189c1db81970c5206e406385030986152c2d7868f0cea1bfc37981b709b220fc3b48613071a125c1ef41b7876e0c2419d414f8ad6140c26186410bfe152c3ba87730eee1ca43988763125e21ac26c895f029e184c30a85b103360e3c0db809d0cde1afc42681e6832f15ac2f38503098619042ff854b032e189c3ba87770e5224bc4d184d8832f065c2b585e70a06130c32085ff0a961d1c3a287430e521d8c43b886b09b2184c30a862903360c9c04e81b9038319bc2a641978ad6179c28184c30c8217fc2a585af0b620f641a584d90e4a20fc43b87690c52184c30a81b90a9a02740cb866e837315ac28186410a9607040dc895f0e5a16c22a9c28d08b6087443d840c8a9b0edc063881a8a5704d412c816480830104104821c8a4f132c41b44cf81e601b2159c57d09f10a3e1fb843881fb03f43cd414b81f6064c0bb40fd80a20acc3fa814b01f906fe393876081fb0a3430582050222143c2a586150ece1d8439486c50dae21dc26d826f051e222c06080fd1035052e15986250fea182c24a87710a4e1d9c3b487610e521b1449788770222143c2a581e1037e28a40a588830cde1a64194870107bd12a630586db0eea12a2159c28d0c161fd4159862b0ee61d8c26742b38fea149c305876110ee189c2b88205051a1d9c362872905660ad440d81110a1e152c07e84da8a4f0a3430584cf8a9618520a5c5af029616ca254c26d0a4e18a224dc7610dda10da231c6dd0ed9118633d86a688b3093446b440986a20c5419743e18a1e0f82201c8270f5d0f86088892a876321ec207436b8c4e23e42b5880a861b20fc346428f8c160acc2b986288517131434a426b887a10dc03a807308b220c20f0c2050516288a0dfc32b0a9a220a0b6c28f0aa618520a7c95f0a962434435412b862e0e5c197410d88c22492028c0010fed00be017805082131b1410e40fd82221ae4363403f807e01a2000c0010fdd00363b186ce80031e6c146860b040a0004006867308ba24943b086d710ee09bc315888b0c52030410287610dae09b40df826f0ece1b14012868910361aec352852b07f6128403c8109144503964508924801b0aac00687d0802f093c46b400d8cc2003400b845d08ea1fd4102828d124a1d9c36287610dae1da449787090c4a11e415982b50c16264c34986a107620114025807904e203942a981e102da16cc250867109361a5c186840a81cb081449287610dae182c14682b5009611e44c986a108ea011403c827105661a2435687670ed61c843b4873d05560dac4ec80fd08061a5a00cc8a10439005e3058205049e118c23a828d08ba24943b387690ec21b1439e86d710e608744d88a26801b2854515800d08aa182c3b088770c4e0acc15a83f704d50036515876b0e42182c3b088770c4e1b5c3b386c50d660aac15982b1056a0a3410280e5002e006408684a908ba1aa402284170812264c33a8693099e1a8438186810d5e129c03c800d07c209c42b581e10b5605b4095814e881315c43fa40e594561dac390876110ee081414687670d8a1174072804b0763044411040e58c16189c102828d0d8a0aac15982b508120444110804508061a5c36386ab132603941d884a68813102426784a4942b093c50a4a2b88ba2492490c577067224844524a2983c2154c2d84a27808204241b54a25924a24542514a0388aa2492345c68b0d75223e126888e93ef) (q (ReplayFast.packedGroup 6 0x107c43d84b704c2097c0088adb8cea0d9418a88c4911b14144464ad98a3a107c1ae4ad787320e12470c23f11c12b56352861295a71f2c3ca87c701861ea2568c75b0f252b3e11f824b0f252b362278447014e022a565c01d08dd2b262a587ca958f00ec0454ac5848e0aa41d6434d8a1a0ca420b834c9587130c4a04ac190061f5c459878a957f117422d87f8957b060413c4abb872a113c22380a7073e11ba1cac3bb072a0fd255cc2a1089e111c05383a308dd2ade0988232956b06142af4ab3815e0a92558c2590502040c0a04aaf82d614f2555c2db153d2a962ca8636953f165c31c4a9d84c20c02469c36306ca0e7419948d181ae219a40bc8170fe217ac3d782dd05b600b440b87f10bd61ebc16587d10bae174c2e888d10b2a162c1e583c1154618c43f987f5155a230439187670e5210f426c87df063a25cc290835d0f0a24ac46348d18ba217542eb88170fe217ac3d782cb0fa20b543e088d10ba618dc427863f0cae17b42f787f5155a1fbc4608a2f08ba24ac53287df153a1e12468c293054e11c4243848b0c6a0f143f787ed08ba288c3b086d70dda09b40b588d30a7a1fca40bc5d30ba2205c54f848707920f341df87ef0c72117431f86550bda17bc3fa88c1145e234254fc8170ba6174431d863d0c7e195c32a85ed0bde15941e583c115461fbc3fa8a5d08ba2304468c7df153e299240bc7f111a2195c32c86550bda17c440b8aa50c7a2aac11a80d9005a04c42eb8aad8fa21fd43cd82930a96092c39f4aab8bd61eba40bc5eb0bae174c2e882330f661ee43d5845d0a06152c517892b151e1eb43be87670e5215344778793020e205a552c8d10be217b432a86590cae17ac2eb85d30ba215945528aa704661ecc3dc802d0f56140c2a58a2f0c92072c49587ad0f261df4554c00f02cd2a9e0ea802c954b1ebc3f787d1046a015c52dc92b0f0923462f586390c761ebc46881d5154600b406c823504b2096c3cd8a5b0f092a8e2a2854b0fe615fc3fa48d18bd61ebc31d8639046608ec12c825b01b21e6c3c28507005a23442cb858d132d296e28388d091f7117447d426b8c1e09aa061c54b0185176e28285da9487141452d4a2f8c9a28ba02fc24f00bd139e2a084e68aa70fdc2a940fd8c3e03f23bcc5e90ef126de29289b691df140c521459f8bce23ba2cec59d0056167a135c3f704d5176e26185da94bb143452e46b984961ae253fc54b0cd524f6300893c945f143453f43b18a220ec202fc51100bd19263278a2e89cf19242734553840a154a0cac6050329000630f80008e9b08143a643ad8ca20eb24b5c60b12d51afe32786be949f131452749f78c1627da380c5e90e0126c612589b092570934495416d8c0a05b222bc60f08ad27161e689c491df132c4774a8b8c0a2a2a087c507021d10f6262843c926b15d449a43d78b120f5a369c6450da52616305898492db182c4b64aa18b1e13fa50ec1cd14392a7e18e835c953b0c740078363077a0d9a45bc8b7005921962cc8865112213f251ac03b14692a6e15889b495330a4c489c23f12252a5e16a823282a3002c0a88908952b190c4a24a938c0a0a3441b4a918092090c10e46bf850e1afa547c65114792a3623c88a495170a3430a4a89855a292252dc4c314b52a1e51686be92970904088888310f2252a4c8c7070dca2642542c12d04652a0e001804c95030b1431c49919322102a53fc32914fb11745324a7b800e0d1253cc91b0c5129de22e8944922b24544a245ab8cea16ac1b24a33898613a2459c24d14651dde12d80588e6b09142f482ad0986141c09084e90e6a1ccc36a87770e021774314464b8c9611d44594a758526080c10e4a7388ce185a538c2cb0c7529be024822294db1814143861487730a5417443af875e0ee42d74a6b8702111a534c08904fd299e2a284da94cb152c52cca5909b124f62a1893c94c728b4175443d8a1a10f2530c0890899297e4b0845d0e8a1d8c4934a5d87ba0ca42d783df09b1296e22e84170bb70ca446a84d90bb6296641f87690c25030e2f580c294af090439f4a5592fe04fa032c05d00c9294e1498836806f01b4035803700b929461b285ab06cd293e2a0852c93b71ea43e689f50f9124d62f3893492ef061c29d468583ae0b9401485a28cd7193c4bb443d8a8219aa1ffc3a70166008a1fec3fd07fd024e21e8437017e024c4ed43d78a2e0f4e09984f8812f0f5c25184a507a6025c34241bb859e18ea05cc629111602e40dd881a949b0fbc33284c094970cfc004438d89a60e32524c203047e08a2070c0e108be1292523c0b3014e09f2061c24101852916052808a9487152c4354a4181520c0a51fc0ad01ed28f6149861c83730cac19281b8840f042c103821e90ff012443f4a3b883e21ea439c51f0bf9039607288728e07164c3814a398b1e18e251bc57d0a6928d6068805890ff1444194887f076126c614282050e7d011e14c8047044517860a081d513610ec608883b10bc221b2190c321098e1372519c45d1256178c46c452b8a3614aa518c447079a14d205dc595091618f205cc0b9017618aa2dbc63d0b6e18ea517c1e5052625da516c7630dcd28ae32d82cb0c7128a622d86030c2d289e1fb845b0819288e3288a2a942b06141404a098dce27663b189309363073429b49a383ae0b8a4cac18505ae0a023bcc293055a) (ReplayFast.packedGroup 6 0x20245dfc4c5145d2e2e32187ee9297252c30586070f91252e3e6860d1025028e01382a1089a1d942238471054e0c742808bbf178a2e2c16385190a422e9c5cb8b9f0c82252a01cc03901452e2e150844d088e2f14013876508e20a9c18e85010a3214845cb8b751742270c31587750ee61ca43b18b8a978b009c3b28501059a14645e28bc98fea2f1e32787d0978b1d7418e899717871f445e0c4d9107e1f043b48a6c977f009c28e8764977b1fd432087f6973b1d745ce89bc9777265c30a4bb9804e2ede0158490937b1fac40789bd148620223b2c331066a00143b24bb586ae0e7419a4bb3873a172a1a8c351062a0cc25d5cba70eba2ddc2808bab0a3e265c5d6862b17631dd45d7c72909b12eb640a87dd137219dc3914bab974e2ddc5d48b810c552ea63dd87a7101e1f744de820304820a4c39f4ba7972a1eec2f5880e974b04540d94b6f96de1fd25cbcb97058e259c5cd4ba3830204125c1c2d90059050e5c18143000e0a9c18e850105420cc44bb844701b600b416082d705a21464290851d08e2259c5cd8b9f174319045bd4b9f96ee1d745cd8b9d8c561dd4394899709b1139e406880b09ce1f5a5cdc7a7101e204c40a87bb13720484392886f0a4d2e660eb81cf0a6d2e0e00383330542007c5c14b9792721e9c40787cd10261f7440a81e50ace0a1c53f4b958bce17a43da4b938a42046a5c1cb831723036c06984489707000c5c14b8f80a21f343e38b8d829e1f2a051c0a30115229e10288a69717265c54588830f29252e40887cb0f4a1ee42a2828d129502a6034806b015201325c4c4cb09d12e1e3e587db100e223c3c74b2196421e7a5c2c0510f81050e0a18029000e000c19982a1003e2e0e045844c8d3b1fdc5be87750c5618b4321869c97031dd45bec72916f31d7426ec4dd136e04443d14b7584621fda0a1c143000e2dce28e833092c320243f58813101e26e41ef896086b71e9c40780c30f75050e5b98007063a140419982a10662007c010839d06b20d6c1a885190a42050c5ba42318bce1fc20a1c48112ee113413b811b0056050a117cb7d102a190c403414388e204140a182bf046208bc344806b16da2de45bfcb7b16fb1904326880896f7205432287da96f32ddc2ec87f5127a1dcc1b5c36b0fed2dde2ff8601102524f62ea893c96eb25dc2ce83ce96e7122c5b8c2a1088d2dbe327864d0fa92db63f784190f0924f63f787f50fe6117449e4b6b8f5e17ac3f845d9932e1b943b18b690bb213625b4c8230c2611743ea49c780460dec4e34b6783a60b8a5b2c0d1007601725b1c541098a0c325b0c45b0ff50a8e00f802105452d7e332883096bb0b1c1824b5b881627a61fb87ec91730fbc45c421184221a52370c58f0c790af601286e1057901ce03989e896b30a841b048fd8baa23f25abc0490ef92d562e9811109b5125e1f08541092d2d4e1468a8b16a3118c1374b4f88a62362529c2dd0059154e2eb85d10a86294a18fc0490aa61ef2135c31f04d50bae14982ea969b09440cc4b4b857e09ea428c3cd01b62142164c2c9058e00b25a4c5cd0b8a06ac0fd466b83ca19aa43ac287075a1b9c3b18874968f059c0b281a703fd2c361de834493170b5431e4839890a2c32374c25f05fe0c040f9898a87270b3c31c423792aa18e42c5802c833304d411b40b98896111c040883881330a4c32285ff0dd21d9c3ba899305d621344988199017202641c94b4584b60964008434b89820d2c25b4a038ca2280a5a1c3e110f21d6a5a0c8e712ea29b259fc2db160d2cf63ac84c3110d27b627c89ed09f9060e0c1802c9677166c31c45bf8b7e12ea59cc5750fe12cde14e829b00452cd626287170a8a2152599c2bf04652cc60bd8278965f0f340164b2d8b02160c016487588521f0c43a4b2b84f209ec0bf8b298102008a533c4c514cd2c9e0d681188eaf175c3ab4041849a0102592c639154e08ea591c815055a1f6a590c7b30242200a58fc4bb097e0e7c1f94b1d945a29b258dc45d128d2c6628c836106ba109400848d1846e13f446884f8962f25d42d74b15814e2b1a4cdc0db13352c4e0ea813e962317fc30188008313073c0c4487384be19844394b0f87860c641c14b0d86f6008c235807d08952c2e28d84f89613009c0158345000a0162583c59b0c792b1e0688ac6960b116c4a24b03810209fa580c0d308950a5616e82db0059078e14a81e305d120c607984be887710ec21b80c110612bfe2c5863695fb0b3c166802c95f7035c01e49158b9a171c1e8853f122a128a2d5c5ab15f305740084af784c626821f8c3bb07e1014e029800895eb17cc2f684b695e702144b2800895e317fc4a285e912312bbe06c80db04692236246802c8d6f067c0fd45478bea0c1224fc51515d5115e2fb816687b7174c2e886410a1a29921b9c6ff115a29b2148c329111906d609e84f88323180448c8946813f0da442c40438c9a11744a387690e7a218442c87610dda24bc3b387290ed61514262860114ca151c26d85af0b620c9407d819307aa06d41ed881b0d6e1bec250866d03220dcc03a804308ae0a4424f809e95db121c0164aeb81b613e427b83c911211d0e07f874302352ba6240802c95cf22b44fb4ae58aea1cd22bdc8770dda18ac313843703860ed42bd4ae382720412570c37f15bf0e041a246f593221bd256ec51d07de)))) (q (q (ReplayFast.packedGroup 6 0x15143f9436b830603dc051836b17222cc4594436b903a29844ee836b0916002455e802c86d720744ee8471063a14045bb8b73179e25fc13c8181005a0f241e6848109fe2dd44cb89610eba14844dc861318361374392887706d52f3e40e8bce90a315d43f9418381ee21445e88841088e112c05c8087035a0dfc0c1800897a3028c07b8c3f17a1214607b80a312f6214405180f712f62f3c222827a987f25dc2228c2a987b307c40949b98ece1d843948877137230ee05386269653111c2258397165130e63db82ad0fb130de04382808edf23e42b4876e986b0f241e684fe97472e8c09c802c986705ec082485584061ee41f087928e9318042a188550e9130c631d86390916272c2d04b2396461ee2617c7d7055a1ed2616c2930e9130ae0c38280984f1d744cb8bc909b220fc3b48c030c39307e4db86770e2d2b963f8879b0fa21fcc57287ae97ab15a43dc4ba3974600b22d2c53517f616924b0c961171f1fc40a787f494fb309c4edc13d0465209e3d38c1f0fb903de07b831d0a020cc428e85210a32209c1178a7d1272276c2e985e7101a2ff453249db845e2e3a413c3310a32148428e8333003e0a8446280f70146276c5ba88270fee2f5c07e8ad2904f095441349db86621464290851d06b20ccc00f82a1176a231407b80a316f62f546138827846a2b1c22648198ece1d84394873110ee206441389da94fb08bc40788151012130c49c8a7c985301443e64bd5974e2f52604cc0900b1309e2fc825b069503de07b8c258a320cc2611c7a10eb21f5a610c58d005930763fa82a38c9a1fba07bc0a30e4e0c7428083330662007c010851d0a42307432c863b0c720a8c246874705fe0c0c13080f6983b30745f5c7c1179218143f88beb0fe930763938c1d1815307e2a589b0983b2f2460d845d0f3e1f5412587709837117440347278cae1c9a573cae70d69306649c8617051a1f3436987bc982f185c14687c512b21ef260ac28d133930464e18c109827015c0164c118c2e184c4ae85430f961ad43ed4c0f8b820c12606c0fd0f9500ee01d80089437286c3e64c0b88ba1f12604c0d901a2112237fc7d10dfe1f02518c37f14612f6e0f581b28307060c29b8aa717b52536225844d09162532603c27104de06f40bb4b9f8c0a2e7a602c7c1180624924cec2930f790296052899c948302bc5204c0388ba1fba600cbfb00592ffe17f830304ba24724e4c02d139200225fec45d10052fee29a81d10a752fe608a810497ef009c2d24bf58c3a185c3028ac897e724943e5469d810a002212bc54b151504c60168131046608ec12b869c95d3121457447a98f7a0ab43d44a4d81da29325cfc28d04e105f603e8085004605f40044a59827a08ea4e6c813137219dc4a3435786b20d5c25b48198f6e27344d943518c2e251c4ae40a7814e15ac2b4880a814f20342ba881081470d445fa8819172e0c5418b800701460e8c228831d0a020cd45da851d0a421464053859d173e00742378bf305822dec52c4bf3805a12041e74a5996ee29625cfc2a70046020423580b3089e257c1178471174e2e7a053c00705ae0b145f98201089e029c13b82730286008a5fac8c501450cbe28e832e965f073c0e481b292bf0b444af4819862e14ec5cc881904ee113c06d8b2e8b63136441f86e50ed21d142d8894710212fce16b883c97e305fc29d4b9781b62e5a5f7c43f0a6a0f342d24be78c0a0a345f7892497bf00141c08bde97bb11ac0114a5f8fbe1fbc3f987f114be1fd259ccb390fe50b9601482e485ef075c31b42f585ea0bdc25f4bdb820a0022418c65d10610d461a880a317ce10fc5ed80db118a001c5ee4bef88c609b25f6c03d00112fae2618a6497d30e8c19a4be38c8a190c3ea42e580560b925f0c99717c12e5e01480d3129a113a1a8c0a307460cd44628bb506a20a84228831d0a02270c5f18be701b62e5c01684810a3a14641178a59932e29625cbc4510a0214742908519172e265c4e18bd714b1139e27387a097cf028c15088c5000a2f7e5ef844e94b31d7452c4be5975e1d9a5f1c00517be140422780db0c6618d42458483112200b427f81c9059a1d742e5899716de2f0a5f0c7630c252f7e05380d301151de63dc87a50ef21f6a1adc35b1029214642080088147028c150844710a214d25eec9c500592f6e0eb8534972321045c8844697b300b41e28a6097af19043fa4b53840a2d4a4edc7c713b61e525bdcb7b1742193c3ee4bd58fee240e07e87c08b3f240c2cf4bcb840a0a141374bab80560b7a5c8c317001125864b08814927b15d43eb469d807601622ecc2930d71050e08b81b281472eac05182a117220d440a182a7063a14045e58b770d3a2dc423885d9005a12041e68967045e08ac5ce8521173d08ae28d822a8bb32f2c5b8847116ee0a845c882a7063a140415f802d090208bc2ec8bad0ee618ac5ba893d0a322f4e3ef84170fdd2f461508bcf889a2f3604480088d3b2eac5e58b7705422e44153831d0a02147c28a802d088e12042388b750d39149e09085269757028c15082a703ae074c16082d703920b442238bb506a20c742388bcd09fe1fdc5d08baa979b17b42e540a381462f325e5c2a117222f2a5e6c2a117222f345e78765005a111c240851d0a3214841178b75171d2f3e150844c979b0a845e5c82900592f1640987eb102a) (q (ReplayFast.packedGroup 6 0x19dc53b411f823e15e451941df83be0ee214cc29914e5066e195855509b1027630386270ee61ce43b187750e52064453389b70e2e21641c7819b013a0ecc37c874e8d7b0324050c0a101e91a262bb89f88b5f0fb401140bd902220144f985ae806b082c5e588e1017a00d4421466b890a112a2fcc2870cd516c602a80088b4b0a34102826c8b3b2cdc5a54253847608cc1298c088b03069413c44e7888a102618d800886fb122c57f43598896111c0408379004507060448841045a070413d41e7845a079a1abc33d0011079e0f3827a862f2e644c342a188d22f72134cb990473160c55a41eb86fe160429a41e98d1e1af40f441d986fa00b207bc0211595029e0d682a4811703dc1d183170115028e0168087089d022e0f580a301161c9c55c408b83b203dc1d183350a4209a41998007000a0d645da82a103d61144051831d0a022ae4227846b158e022c0148027019216940a084bf129618fc2fc8663139a08e4053881906a1076607b83a3066a14841348333176a0a8420481eb08a2028c18e85011572113c235808700462dd45f8859d079e00b40bc83570b3a265c5bb875d16f627345f080a709ce1cbc274811d03b2076c2d845478f361fc43f987af02422e22257c8130da61f6218bc519066907ae07b83a304d20c5c05181eb0e4e0cd4290846f1792007405680b30e8d07ae07b83a304d20c5c31f80a3045e11ac2578b7b00462ba40f58546887f2cdc13e4317887e028c393831701ee11041d18451063a1404237801d015a02cc19a85210a321d1c13d8bea887f0c5c07b83a3014610fc5dc8333066a11bc00385210a3200745f7818b148e240a26ec3030bf20bf221fc31701ee10fc23883a308a20c742808ae9066a2fec28c89cd16ee2df45f08772862f03dc1d182698a3a0cd2095c54d0ecd03de07b83170256111a0c1c25b181104ae0c180f7062e04ac00280a3063a14043448269129a12344dd8a45003a028426e85210a321d1c3ae899717922f0a3a3c65906061d1c31c44dd929a26ec00f833484d31a240c180f7062e04ac134802b004e12441348317000a2ed426e8359089a26ec05085ed0981137601384dc90c31d745d74269938611c418e850115d208bc48185210a362f140538b7516fa1fd455e87c10fe62e743b982690e722182481c501063a265c1178a7d120630a253ec5d309b220fc3b4897995161f02375c48500591a260c180f7062e04ac051831d0a0211344ee808112f21a2431f822f179218e4245802d1676072c4cb875d06ae2ffc14184d9107e1da43f98c030dd51a264bc80f7062e113404089dd030604ac051831d0a022cc4344848b005a29f428d8b910eba265c5f28b6894fb0c742808a7d065a14640118c2702f22e4e141827894fb148c2f68b3a8d132cc44bc80f7062e27740c1812b01462edc3444961839a08ca344c31d0a022584238831713ba00b41e6844d01021a24003800514fa17cc2fa823504660134604814100da146400a4b3192f203dc18b844d010227740c1812b01462cc42458659005a2cec1ab852114bd0d5e00381170a460cb41ab4b3192f203dc18b89dd030604ac0518bb716612e0622e87b2966311c418e8501005a0f3459889618a42146c4b04b3196ee001c18e850114fa09541198141132e146419a802103162cc413c4b7196e21d9a53ec315000e0c74280822b12ce2e6c5bb831d0a022df43ba8729132e1d7426c49798306028c3938bbd01ee0c5c4ee8481005a04ac051872716ee060c238831d0a0225e453e851b132e1d745ba87f7176230ea53ec31713ba1204016872716ee11340408471063a14045da85f316e62eb45be8a7d12ce0e5a5becb7518752dce4cb877516e31ca44d9497988e20c74280866316e2146c12f81ed12f22af25b8c9970cc62ddc18e85010bea1d94598c283136620fc4dec769177526ce4d988830f451d9613c81c505fd0d5e59b8357004516fe5c587f6830703dc18b81830a3a001419a801f13761132118cbe3101219443ee418381ee0c5c4ee85bf0fee08c40c18b8a8463060c28a851d01ee0c5c09589dd0b7e147c18e8501137a2ddc238823116fa1d9c3ba86270fe615d458d88028b7f122c4aa802c830703dc0c18317090a147426ec7650899060e07b8317090a12040168bfb01461c9c28a851f000a0c7428081830b7e1374594ca310fed1376258865f03e203cc2e588df154e1fdc11d84dc94c3106c3c244dd8eba1374392886f0fe61e6c3f889f50f5d28c632287d0830703dc2428481005a197c18b844d0102060c051872717f6145428f851d08e20c7428085bf09620cd40108a31054a09e2518cb7716ea197c0f885cb0aca1fdc5c086268b7f197c5da85f3098112e62df84b892f71504262856914b9207614d8356872f18ac19788f916450d5e0bc8bda830707140c1432f8fb222a43db418382f207445d98022825727745188c0081ef028c0c1863f01ee111c1cb832f0c7608bc1ab812a86d7002414d897a81ef03dc0518bd1103a29844ee836b09160024016818112aa2cc413c436b83062dcc5de418396e203dc1b58183103a27740518bcf1652122c016895516612e4630087f2966330942f68c31035a2e4c19849558caa2552594c36b03060a0c6128471063a14045b98abd96ee30f40538abd0c4e179c60f880a957b1dcc3b18bba9373) (ReplayFast.packedGroup 6 0x12400c43ad884a003c137cab915760d9a0a9c99102a609bc5ba87ef046211745c2825904c60eb2158c24d00920426084809882a71fbc3f88b7504de08c42e1800b12721fdc4b685fd08ba305c158876110ee1b5c37f815308962ae422387c10aca29ac037837f040a2e7c1a4816b06ba16f429b496d96ea0ac42128baf0f8122063b088770fee054e1188152856327c43e0426f84de08f412f8255174e2e343e288090f3e1ecc590875b056222044da426f8fde2dd400585c30896111c601896d123a1fdc03786430f8224e43308b79040a0a3449281f90ec20c1436b82a704dd25b633087f712721f04321806f00a20814146892503f21d8445d86d704de25b415387af122204c22e1cb750fe2170c3f74407840a305c1468ad50ece1ca436284df080e08822e1cb9b0cc203dc00585ef0be22ae43e08baf0cc218fc02885c313e10eb63e083ad0fed170e007867506c60f942e1834902d2001c08c4baf840a296a5cdcb75175e2e6c3f84bb1913e22ca5d5c7cf0f0201244944b9b97361fbc3e0820513e225cc52dca5b0fa127c63fb823113e22eaa5d7cb7500162ebc12f8b9a975f2e740fc8b9a96f32de43f743ad846226fc3d787d10d6a1db43c2867d048e0eb25d6c4c306521dc25d5c7df0fa214141438210973b2e745d5846e973b0e9c5ce4bab816602b41834b9d873e173a480c28d12012e6e3f78b8d8f822de602886430fed018e4c18062955b1fd4447c7c10fde1f444478784951f1f443cd84970fe523ae2ca8294911f194c44747918fd61e9c02f87908ee3118420546cd887a1f7a2bac7a118461dc404f82410f69002e00587f085470904127877c81cb1b345244035855200d2005c0e500160a8c2908ad30fea152c290879b13e61eba151c00b0aea1f040058b790cb218dc3fa854b0c760b3430282a313f20f1c22384510fbe0a343cac8eb0a1103965bc800b013e039439382a70aea14842ecc7f50a96209c3ca87bd0c9e17622bac7f514c21f02072c5750a421404072854b155a1f1460587950f7a15343b38a8e955b1484413c205155903965e487cb0f4a306c3ed8111049603922dbc5b70bce205441387cc8b6f2dec5c685b7029e209a5c6cc0d10292e260148bf696fb0e9c2b14b79801626425a8c3290fd529863ef854b0a1220fc3b487d10c9e29b24fcc65d005926463fa88e5829e1fda39dc37b08d2111a348cb170c2516de5c687cc85471fd415184d88aeb2f2426cc7f50fde1f7c2a58a428593196431d8637059a0b3c348409f8cb229c2005c7f1013e22ac00587f684930b2426c400b8492002c3e0851d0fbe147c14684c308ff1e6c3e8824b040a2402005c7c10a3a1f7c32f851f0a0211fc00584d98cbe147428f801504c203cc211806b097e00dc06b8c0e88ff130c28f82c90f361e14102828d06e7093c48042c984aa147428f801501e6108c035806d09720154235804c801729843cd87af0f0a0ca400542499716179c04f88ab0a3e2e120a9c7f30aea1bfa04fc7f10b6e1fdc28f85b7013e1f045c585e700a1002e00582b10492054a04fc09f0b6e147428082c90f8e203c40587e50fae0ca43228287183d0b2604f85b70fe62dd42a287d10fee1f04428864506e503061948b78813f16dc28f851d0a022dd404f87f70fe21f7c3f98851065226dc392886f0a8e239412a811d0465027e2db851d16ea12544e1851f0a0210a415382c90756027c2b287f70f821e6c3f887df0fe6151419489b710c21c9436d877510de18b408f847f0182229a164cb750eba1fc43ef87f310a2151419484d90e4a21bc1648546813f16dc28e850107ce2dd43ef87f30a8a0ca4430873b0fe21fcc2a2885105220cdc04f83ce90a321443fb45b98fce15d43f545b78b72195431b851f0a3a14042db8bd3180626422dcc6550c6e0df431d8afd0b6e16e42c686550a3e147428089f905be114406684bf082a26465b585650fbe151c551832913221cba58ac447162a113a0dcc04b037129fe1058605050e29b41548b5083bb07742b78a7e96a724243c04b31878e0e122b3c7f10ace1fd2581c02917552bee3d988d90ef92b2e1e583c70811197632e81ba935316544d44839854220e42234ac988a22c023a8c37f0ea1295e0eb8a56957b18ec0eb8a5294fb0dfc3af4a77819a035c0354a738c26185c564854b050e1f6a52bc2cf0059291e3028b52948b0e9c2234a0585b2070400449fd819200b24fcc5b90b1a12f406682de93eb0e6422745a58c0a1692220c441045927ce105828d14ad104e4cc81ea8423130c302845d0c2e1d9c394819b0ec21b5c3848417065221b4521840b0826155c2f183f904de09b404880fb04211d1e3068746846f0b5411b49e38a8a208a2dbc37d0b6d273616d86388b6f18dc2db858d14a526ee4e18c0306a1261e16b897d939e00224bbc37d0529253630e86150c0a302a46ecc030fa21ad43e041b9808a06e2020c04111ba06e24a5c17f14d1240e30589e281c303840dc43e988d20fa425b42118d0627f4108866891c3036c50248438406181c2618111048227d437e872e90332c0c040874f839e09ea3a3c2050d291c5e0bc827886072cdc16083028dfb1b9436186fd0e251be6303897c8b3f08143e0409d8fce15d4313809d0b3d19de59b8b2a8af30dec4bb43b983822bec016432b8102113a087c10f0aae))) (q (ReplayFast.packedGroup 6 0x1964238854f04c200b416686390396165c18282ff01be0a0c3f9860d0fea1fbc601864d0a86186c2b7810d0ece10043948940921f0b3454f454f891a122c2388b6d040a19643f78c030fea00b43c2828d0c9a0b340248925021a18e43b380df03961b144f3830487a319841e88b7506fa153a1e8c7c10cc211c44878977130e2f4c1e8498784c2109443d490f8cc211c45b6897707a31fdc3f78c030c16190c6028a2500a21d841e881f90a3e21dc48785cc92ef122c2a7c48d005a0b3423f40e181c2205c5ba447f8caa163431c4407884a003c29089d50922036406786de861b09343be40e181c200d2108c7df050a11fa070c7c1042211c43028b6f0fa20c343fa83fb180630143f788c10ed6152c2038bc10e421004070430d8c0a08142b78695100e1d8439142118f8211c41088c030fee24043e84211861a21ac32a857f0c72153c153828d180a1fbc3e8876704221b143ef875912e61e6a483c51f0b8d153e1028a5b0fdd0c36186854f10d727c43f7454f8caa08144dd87670d8a1fcc3f787d10a8a296c3ac8a430f3625cc3ef445f8096117c20641138a9e044c43542118a0a0842344c5070d110ac614982b090eb099c43a410f8c86043a3a1c7430231149e3278906823f179c08f450b8a16149a304c58f0cae18dc24184870c72036c44884ff005a073c29e8b9907362c3a2bdc6090af525b645f8b70922b190c48a44b58cca12d2421c5eb10850e5e30f8396877302241dc48758ca221d2072c23f01c917e630285f88a8f2dac2a3494d840a2f9a495cb7717890d464e1835082a3093c0a8474383421d0a490c5e71241077628181dc920f1804616476585821d92480c64515cd154e327855291cb198456e48d78bd6241a08fc507023d149e2f58526918f036c5804871883621c245cc6011669078e32781e2914f081454946f98bce1be2447c597130d1976244865c91032f64420487f97be29aa416c605114d209e1fb8b4e8f2b0fbc56c45498bd215222ecc2e70ae916f630f8ba08b6f0f241a243ff83620ffa091c66f0d06206c09186688adf081422e86050d4a2492091c56f024613a22d5c7d50fb216ac3e7405f8f1e1fa402f87a48b57150452e45a7937e1fda284c88f170d12562128af68673108c18840a1897a0284224431184c617f20a9c2ab02a50c36118888111b90bd6581863c813f197c20f85fd06220c3201ac7c1006a1fc2020c663084609842fe4035813e0104331803500160ce42fe87f511ca1c9c31b82cd05ea0f044fc43398c0a198c24a87f5029e152c3fb87270c6e0b344fc83c7088e11441468795118d0a461f1802c80831f043f88041006a29843fa40418fe2027c01a82910082027c20f8035001617f41318826808301043f84153850e08141584041813e107c01a804102a60a4632b899082a700d404f800b0bfa09642db8727054e1762020c4c30c0a00d43fa87d111821ebc3c2854b0c9e0a1c123861517821d9c362804107b100d604f865f02a608f401a825515ba097c4a887f10f82130c3ef89010f3500d63e08153006a096c04f823d0a122dd42de40358f821fc404f81530016130c14887d1050e00d4131831108fe1f7a01ac7af04161f44154828716d6002c3c28339006a1f7a19cc65f07de0c3425f8727109e0df40668c208623197c1f788b9096e018456d430d8cbe0fbc25f84b7015a0a8407a8029004e16ac2e785cd0ab6169a148cb6b013e125421187850fa2231c3d7828704160aa401ac03505621fda01ac7af0416141419484c30c0a2dac455884f0fe6159455189b705220c343928311067221bc41686d7006a13a20a9c1530f8121c6127887e82a7027c005865f0bfa054c211841f0026125425a87f1051a08142618785118e1bfe1b9879a896b07e40b3816901fe2c9c08c8307035e12d20a9c09f10e2054c59486050e4e22ac42785650b1a1bfc16f828d01a6112c2288aa30c3521c6005865f0bfa108c2848b750b7a1e1412687d08b7b0a343e882050f0a012410e86c50fee0aac04c45098cbe25dc3934153813e002c5b5865f0bfa108c4a88153051a14242ba87bb0efa1eac4df82b08aeb08fc12187808a130a343c28049043a1b143fb87d1137e02620a9c7271156213c2b2858d0dfe0b7c5648924813f054c59086590c6e159431d82a7013e25b4284823d04be0984569857510e219342a588030b7a1eca438c80d0f721e9426185eb0eb6141c43889068aeb2b4c2ba8c1b17fa11745c0854b0b7b27cc3cf457595a625442de89250ece1b14368857515a217ac4da81210ef60a3446b450992da25345c6896d0016054c59086590bfa2de42128605051a24ac392876114ae200c40385090fc52de64b6894d16f22e363e5864d0f892de64b681531642027c4a88605051a24ac3b086c114ae1ecc548878894af117416489970c3525363e08153164225b4146892b0ec22fd44a6854b183524ae30286590c760a9c31b86d7114e01bc22783c714ad1dfe495877e96431fbc3f8896d0016167c5e487c1104e13641d68a5a93e319443e846ff85be1bfc0698369089d25b60a9884f0b1a159445589c30caa0df431d802d01a60b3c227844b06d2114437f89bb12da194414988e3100925b63de87d9051a238a37fc7690e7a21643f9415382a61fc22e1ca2f0bbe24fa2dec9510f721e3c5f9828d0486) (q (ReplayFast.packedGroup 6 0x29a2a3c8bd0fee2ce42a387e50f5a1f9c421879887f3197c28f83f90672004a50fca1f117a295a52fc5ff0c5622b44c446f98df20cbc521877494b728d41404a5794ae19145724a578fae1e5c3ec88430f55238e47184ae94871ca40604a41877200222a3c0c10e4a21bc2a34a1f901e1fac3ee87bb0f4e0a4c11f8203143d26fe4df8423096d28ce5028a2585261f4237cc7cf0c8a1be2502ca3113f317fc53c41fb83f6067c0d482788b030f9c4d284b705420ffc2c0439d873a1eba4fbc1af023127ce150835893e31fdc42bc7f310ae1f4238bc10f0e2d279e013802b03a22a9c140827902c60204053439d8fa20e743c241c9839217324dfc4bd0d7a112a4dbc841030205e41ac800882bf148c0af83048d0f098407986868d9b1ca43f986cd0fe926a61018a90932b0b0c4c8c2c1005925de15080b89283080c11f8906867b136404381c106791366013802909b119ae04382d3045a0a843354935858a18ea499c02911610b1e0248220815707c416380aa8e9f1d3c313490f84862422480c029004e021c051818b073210fa3a7c8ad0bc11cfe3a7827e8e6b1cfc016472d85a208e237ec5cf0b8a072c0fd46f98fca16e43cc87350f5916ae22e85aa8bc3300c30b45ab97621b4a197c32f185e18aa20cc41708321e0a1fac7d50f661e24156839d84060ac2197c6f9065d0d8e1b28363073a0fd22d0c8070fc610f440245798faa201c29388048a67113c56b844a8a170b4455b44978f6e1eac3dc84970f2512862d587da880306b408d41b1835e046a087c1b1054902ee0d8854c815f038405787f10fde043c32c82c50dfe18ec39686390fea122c60180bb154e19342d0840114be24040e589270f5e1d9c398850b0f36097c4b980aa821f1fbc3fb80af075a190c2ff8c030fe2130c5ba80e1021e1fcc42885451636064452187670ed21d8423d84790fbe1c24362873d10ee261c2f0852f0c521e143d781bd0092090c46c881b040e1282087c7ef0fee02bc1d686430bfe16a43f884c316ea0b9c07085330f5e080c2bc879b0222141c087824102421bf4358872f0ee60534519811f130215dc0f449078032185a230c46111b1178615f8255046a08cc4c38a3503ce0a041168bb9124515e633081f90a3e097c2a78b9d037e02e4225855b010e09a40164533815e038415f8255046619dc00f80210ab215e44e385e1165a147c2a785329203095454b484b8e121a5c205820f041a24ca2a6c56316fa212a05dc4130176153401648a9845a062a447cb6500d1223604082808e5b123416c863a8b6b080c34b4413882602244ca454d810e30ac013848d140a13661c080a28827165c0c2888f070214f219ecc2b001102be057833d075b2e3c3fb433d815e0cf43968b9109162f243e88c030fe21fbc3fa84d912b2152c28187670e121534459879b0f0a14841d6433d81c216d4300833d0fe6104c01645b5815e2f2460187f10fde1f443fa84d912b2130c2a585030ece1da4532854d0e521c24497831d0f3623bc4598521020e1e14212800f04c605a42da83669057080c352472d905626a4233c0f716f9104e16b859715690cf624688b08657266c1168ab3007907ae11a8ab1047504c63158627054e15944e740af81c21cb45ba8231015e00ac0988471079a1fdc60187f10fde1f4436985ff0ece1d843848877116622a431586f90f0a1ebc15387f304b608cc4e781eb028214fc2038466826302bc396823101c22ae409881bf0fee300c3f887ef0fa21fcc36988510a8a1d9c3b0885714861ca4384887706d21f7c43488b3126a113c19e879b0f0a0a9c044800904c62a120dfc37f0656104a098c0af005600a439680e105c6079c0408413037e1fda057c72d01c204c42488bb91336035406c80db135e0a04116844d054a007c057803d111904c639680e1116224043fb802d05a2241c0f3813118061fc43e887f30f361b4c2a285070255240607088b10e5a24040168907037f2ddc1188b7518061fc43f787d10f5e256442882ad037d241e134855b133202e44d7881892031cb43fb473f8fba1eec11f82030526203c3d38ba90e7e14fc13448b1804e021c225844f073226bc07b846f04fe02c41dc888d911a0e14003818a911b0e040c380088e5b038437fc9550caa0df4446865512aa2e0c31d4687884600da0a2c16902ca071c0a244b585b611fa233ca430fbd1016281896f0e5a235a070c56b01c10c4612f85210bf9038607087f08577147c18840e181c21f020cac41f0575038601a819501c10fee202851d08cd06562428481090611c44c88195080a0fea233c41f07de21cc232c01114a11016331804101e6098421189870a3e005401b806d00d60154016804d03e20b1c52043fb851a08141fd851f0a3a0dce3c2879b06e61f7a1fdc28d040a00b43c283fb0fbe004c1fc86fe87f7107c458887310f614fc483879a87f3097c25a8872832b08145ba87f70fa2182c48082ab050a1914232846713ee1dd43b986c50d2e1d8c36c83fb07f210140ca826d04421a1c07d8670920f08f439f48b18cbe14741f788b08c8f07bc48340e181c215ae26187f08a9f198412f81f9134e124406d898c88031fcc487802c87a317344ad85c681c31fc401a847101c20f442008b750f821fdc3f787f50c1615ac32386270ee61d8c6024401902e1f041e8848b091a) (ReplayFast.packedGroup 6 0x39202fc249005600a45bf803503ce02044c180f900be114419880f7135e265c4958279128a062c0818767013a1ca428d85f30bea005403682330739017e124802903ce020407c8983038200d418681d9088e05ec00483c30142178c42f81830be6017c00a80648663119c3a5417b806a09241868b7f0aba265c5bb81d90662210400483fb161a0f0c1d484490102008c0bd82790506029c2f08c33025e0d6a204c3290fbd0fee5bf899716ee00d442f8183117e259c3d7820316d21d9c4b687290d2e131426a83e994261f9a0afc8bf0f5e1f7c0af8329055a2dcc31441d9805600a40ec84468797080c3d74183827623d44b28233078e060a186c8410b2229ac4be4249806a0704458830d0a32092423389af05da09e401682690302292a124c035061a14640f3808111620704124802d04d226dc19f800904f2029c571430d9162079c04080f916fe00d41f4845108ce26bc1868279132e24ac01681cd03a2251458584f90ece00542f985f50e520f2a1f4c8b103ce020407c81c116fe00d4124844716ee265c01689b716d209e43b380a70e522e8c004831904d209942f985f5002a0f2e4ed8037073b017c1bec8550fe50d6e3ef834d865225b2186c03505db0cf4381802c84d313f427b81d50b45099628d813309f909260e08035067a29ac00481f583ea273a11cc345139207d62c9802c83df168c11541c9917e1fd40e485690fed07263f383290dea0d320dfc4f90272040c61b802c834b13fc4e48103186d017e0d287f300be2804404405f8f2215a402f41a58fde2dfc547805e82bf1f6426284a0826f1ecc3d687b7098a2972096c4fd154e13da061c34510be0022060c319001102861e383c309ed027627c83cb09f900d6057809d090600d437f80a081530df401640a1813a02bc241803504ce1c9c16c86570c6e219c2b282d505ae1aac050841f07d2211c1f18595078e12dc25f855d089e1144150808904ee2d9413986bd015208040d98107022e001c199835d0a0203043eb87970f56030c3ed40c1932e1d7414980c109b6193c392880d0f4a1ee443788d68143027405784830cae18dc01a872705aa0a9c3558847014216541e383c10846265c2ae8447089e12fc3e8845108d20a84044827704e6037c14987f5066a2b2c3278a3d0eda19f417582ed159e076c5d240c1932e1d7449b861c81430b54241863705b2211c2ca83c70782265c2ae80a10fa2114415087f50526193c51e87670eda1b1433e80e1089e0a9c13b8273018103862ec830c81830ba40ed81b3020e244c5ab8222813b0274070409f8a42098c554409d815e027404f80c10902121409683fb075904b64c883ad07f200b411c85468183027404f80af0cc6099c060841f062223941ad40c1813a027c05780c1025a151c0df89770ab604dc134815d858600b209bca790ced04b6133809d013e0d6c060c0af013a0fe41d6409f815e198c15f8255113208cc0608ae904aa0afc05786631526027c079842107d22cdc18040c1839a071c140830501e628d204fc255057e02bc33181e71526260c02080f3084609240af806c813b02bc1d6865f013e1204242809d0182107c28e83ef0bfa29440e4812d04ca01840ca8441054104b628e81c914ae0572060c09d015e027c242848108e20eb45ba80c115d222f439a8a310bfe1be411c8269054e14fc4cc8a5f05062062060c09d015e027c2428481075a197c28f8a85002600b40f780c1025a07245b389a307da058c32381af0ac104b60f7851f13ce04b4340864681832dd411c82a7073a1fda04ec0af013e12041d6865f013a107c28e83ef0bfa2d14528409d815e027c2408485018211c41d6842915d21cb43fb8b77146222f45ba809d14861dd459c8626813b02743f240c18a1600b204fc3ad015e281404f80c1143e030405783ad013e281432f8b750a3e2a140098137054e1fdc204845108d60a840fa8a330aca171c0d7810f034a058c13f808716cd1026542851f0cbe112c04386bd05c62d9c25d81ef08ad04de542851f0cbe079c04380810d7a04b401683e7137e12fc15085f703ea05a40d789a4825b07bc4f385c707421c5c2b040c1815e0eb404f8a05025a04dc06082a7095e114420487f6895f0f9c015865f088e2bd41e38b48881322f45ba8a33068e290c3b386d3127a12ba1a3c5b90fc903063fb80af075a027c09b812d005607ec1a38235140a079c5bb80c0868f197c2fa85f70b01030651a825b04660474060409f8a3a027a09bc0af0cd600b416881c103ce0eb432f8347097a2a4c35e8a350bee12fc25d823b07da110c09b8335081112f60968a05015e19ac01682d104b608cc08e87f716ee03063ef88bd0eba2dd4521876701821c9443784bd0fae202c32289e2897b2144274412d815e19ac1d6865f0a3e142c542809f005a0f9c54f80890d7a28d425e88f708d20a84096833503ea2b2c2e64a9f8896113c15081f511752a4e0f38a91946a08d2502c3ad015e25dc2ad826914092a1632f851f067128160df802d16ea021c19e883908960a9c0bf855b08a209fc29b87f705061594502450b84b2142a53cc02108d202e2054c00f04c602a2232c663083e0c44020846482bb14740ae802d0b9a173c0e88a618d02043c13c41c9934607241714a578a3a057401685830b990d6e5c7835a911b121419e4843911a))))) (q (q (q (ReplayFast.packedGroup 6 0x21c0168ba3020e0394280851b0a3217b42fa811b004206b41f9876515ea2dec22886130ece1ca4082ca6707d103960038533010e00b409c8181174609a41a681bf039609e407281ad0cc6010408d825f02ce17f41aa801281cb001c1ac8385088e113c235808701c9029e02f800d006a029c2ae851b00c6045c004810513e6008440e829b005a021c2ce81a2820b041405341a380c6002428d81170aba113c2258319054207bc0bc8b2f04f904160d180350a32146c00a805f0bda17cc2fa8b1f036204144c1888f0d7904160f3873f020906c60fa823b03cd068e01a851900be0d641f9828316f600344cb851b0a022ddc2f685f30bea2bd458f84510542068c0d881f5050208ee4ed884883eb0b44082c0cd0059029e006805f006a09a4031800901820c6419f845108d20a840518027069a07d42ae80a70cc6207459b86e9022d029e02f82a102f211ac13c803509f2159414180a705da041411d823304b62c22176c1cb13ce0584131801283eb05e45bb81c7027a04cc4cb855d022e22fc0d9881d05062dec0d8c1050c2e1d9c39489b306521fac3f485690fcd06be4b387f70c4a0e5a082cb7b01f3259c0af8a8f1645003601a805f001a03e428c810512ee17b42f98b1f019a00b45d181af0e05057e3fb85ff0c521dcc3bc87630a962622082c33d03e903e6006818700be00d44bb801d01f20a9c1a682d30586021c5bd844b04fe1144141883b035a1594082812f12ce057a07cc33d05da06bc5d1400d806a003428c805f14f225dc1f981b101f221044a5802d07fe1c0a0d8c977003a009c26c888d00120ee4066804f0bda108c25f400d80be00d453c81b1111a0b0c00641b1869a070407cc009070200b42c9875e801b00d402f8a7912ee007407c896716f605fc01384d9111a002446383b9054e035c066894b08a2013c141883b0aca003427e83450dbe057e4fc88150fba1e9c2a586b8801b259c5bd811d13f220543ee87bb0a9629240068a3c81f303e41a682ed021e2caa07cc2d31119018e04481b11081017e01a80f90a2a017c19b8003000e232c0af80290b0e027445b84f7025e04ec0818b0d002a0b8c02e86610b9a0be417982f10bfa09fc031842686b3007c4d64337806a03e428a815f0b0e028427b844f06862f320afc0f900be00d428a815e847303dc237818b016629a20ecc7f5141e2a3a0e4c37f047103e60ec80f9006a072419b851b0a3209de6018276866f2ae455d8035013a0284097844708a20b1c13bc99716ee08bc1ad86128473164443141d981f200ac02f803504720afc0ec83c7014209ce1e1822a83b303e4227808903b107260e48034847300d402f80f9005600a417181c903b2022442080f7135e257a0e4c74b06fe119c22341b193ea23ca07cc05f132a00d40e4851900be03e40038003045e06c45bb8331068a272427f8087020609fc14185e10d9a1d9a0d8c0350392146c07c8035116200b45d181b10e05072602f803502bf0d3416188b081f3017c4ca803506d6146411c892b0aba265c02f833116ee146c00a822f022e09dc0438081011209cc4c1802d112203e400482d1165e13fc2f985f506b20cdc036845117a6259c1fa81c902bd09de01a805f06d608e4198844f08960e6407b89af070a257c18c809f03dd08e601a851900be0e74043808904ee08e4535846710690e7602f844f08960e641c0846708de2e640588a4086d7017c01a8933069b04b4448886709f10cc60eb85a283f715a43fa40b997aa125a032c0650f6d027e0e984fe80bf017c0e080350a2a027c014802b0b0e027405088b709ee0d0c1de8009025e040c4bf8281010202e43308b37148a171205cc51503f6043c4b1409f806a145404f83310cc2070401a85150172002406080f7120204b4016833f03e216241e8409f806a145404f8331919600b4124c08703cd027e0e080350a2a02e400480c1013e0c64051844f0b12020427c846f038e0e9c1cf85c88183111c2258087018204b205cc1c105da266400480810e19027e07b80350a2a13f427b8589154e062c04389af04f9017e01a805f038202e407b809f005200ac19881d9069a027428d851903fa092426e8a3f04c20d5e2f682fe869b001c462897f025e2cdc1cf8249058f0d0458c424996ee08bc18641d9806a002455c817b8686207a04fc0b9006a070411781d916ee0924003809f0a3614641a2830d034a09e40e885a2813f001c01a80f7132e2ddc228822f04d206fc1a284f50b46072c4e581d1020e09e4141811b013e1fd430987670d8a05ec2f182c70f0909260ec803500be070405c80f7132e11441178009120200b4124851b0a3224ac1ad89448493265c1178269067e1fcc4a387df02320d3412f813303da05820ecc0b9006a119c17640b980be00d442080b903b200241248446861b265c141835b0bc1092601583c701420ddc1e188f50a362cdc52a84fe82f71fcc4c787670e121fbc60188d90f0902e602f822f108200d4223844b06d2021c05c8b77005a26dc0bd8009070a09e45d1802105061d0c2b287f50306293c3f941838e7a26f20bdc9b706b20a6c13c40b980be2104535836b017103960538ba280bf09240158029006a017c28c8341116e0f0407281c102f6001c42f88c5163105ee55c835681cb092401a805f0a32028422340658fb2204461c87a303ca) (q (ReplayFast.packedGroup 6 0x1ae2006c00d0116121401a80650a2a017c2a780db010e009c06080ff0afa30ac15b40ff806a017c032808b001a121404380db0a2a03044b380a308e22ddc07f81bf1336159414187f717161d3a07fc02702fd022e01a800d00ca1454051805f0cc2124405186eb0b1207c446183a109620c0a032c00d00ca017c060896701b6021c0458485045e11c44cd8677045a0a0c1bd854d13ba14d422885650fee03962ff891b0c4d030612a8aee81771dcc3b187f5014f152c4a2408b801a019406d8087004e017c01a817f004e00a42d1800701ca1ab40df40818fe607ec0c8406580ca003401a80bb010207240164081806a003402f80650102022c05d802d0176146c61a83c5079a1d2c3a8813f0a7a22742a682bf04aa09d41ab408b81461242040c035090202ec0164065806a019428c851b00be003404085ed0bea022c2408276811700b45d184010ec9020601a80650aba022c28c851b00be003404080a7001202241178b7709222ee41868c35169604fa053c17b0921020601a80650a36045c2ae851900be0034240802d058220740408009068a068c45140818542017c01a800d090200b4032855d0116001405384f3063211340408023075212c402f800d090200b4160866300ca265c280847104a617d44b387f5060a076c3fb86410ede1fca053c2c103460c6c2228379087d019601a800d01460d340168065092209e401a80651146003402f804111be2ddc238828314b2259c3fb87f50c822eec3b0899f0fe5017e006803500be145405180a7000e232c0168485010e036c4cd8c2b135e0d6447840a7806a003402f85150146029c2be80ff138e02040608485035103061a681790059029e01a800d00be029c013818a8173019445140a78a2a028c1a6802d0922162403280f90cbe29842e340a387920f3427b409f902a14343f5405f80be00342388035013e02e4280851b0a3217d4053808701b62bbc61580a2814f00d4006805f013e02e428c851b000e00b45d180bb08020d1405340b98172009c04380db1856168c0df40b9869a00b45d181810176210c05c409f806a017c006815f013e030405d802d010e0694004838113ba119c29a808b09e21d4a060c18f013f00d402f800d013e1bac05dc7030b26061429e844501761cfa04fc00d090a00d40af85190a36140402f8471005a027c27980a30bea0b4411940a392ce2ddc5bd80a3132e208c3ee80c1072d027e0af80350aba022c02f800d0346027c45184e70501027e198809e834707340e884fe82bf057c02f800d0922068c0af800d010e06a606d81a500120e044ee89af04f5069606c80db0655068e0af818f801a2ee402f800d005a062e04380db02ff22a4140415f806a017c0068485069a1bac0af81798b26061429e88a313dd057e01a805f001a12141a6812d005a01944518009067e057c4ed877714b1057e5bb800d16f611c44b380a317262eea07cc1cb038e13e2051c7670ec21ca443b8397102a204c21e87ea80cb07340e884f880bf00d400683cd079213dc28c851b186a00ac014805f039204ec171806480bf00d400683c9079a13dc1e28481005600a402f874b0ebe119c1d2888102f6002202fc481005600a42ae808b02f6002444080f7135e062c534400d80be00d400680a30a2a197c2c383e7014217342e281ab00c503064cb877316e61d8c194884d0f9d019608e897f05062dec4cb8b7712ce18543b386d10e52019430a876110ee06bc07c4065917e0192051c00d00be03040af80350182146c28c850100be0034051899716ee11440bc41398f1e1e9443887e88183017c01a800d014603044cb800716ee0274050812f088e11444628139117e05e60ba8767177a184a0bac729081226ca0afc44707762bd209cc3e3058d030601a805f001a028c01580c102721574045817b001202240e0844f057e0f1c1394139806a0284223844f08d202240048343063613dc1e0833501bb0104331841f06ca0c4400840c1806a003402f80a301821574045817b001200d428d80891082113c228836901ba046e50887f681bb265c5bd8b770c261da4497885702361f72060c05f16f600d400680a316ee0eac133809d0142111c2278451054202240048343063613dc18e85650182265c06e8612818313dc2b2818f08a20c7451280c081bb1d9c3b48729125e03740ec811b902a25bc3d340dd93a226ca065c72909be086434b40c1932e2dec5bb813512ce185c3b387610e5221dc3f984c51172137c08587f713f20e5c0de80c713fe05d2051c37f0b221d44031c2a1088d003602f8035001a145408d8063000e232c01680870a65018e01a805f001a046c32f851500c6002406089f308d2028c59b81f702f200b416180cb01b9028e02f8035001a046c031800913e604e40bc80a30632057a0bcc515004e05e41a6827882bf00d4006851500be046c27b85650b12028c1b489f0827300d4006851500be046c03180c108a200244f98b770cbe0a0c0d483ff0b8e173c2b2858907de00b405180870632079c27e82a705a604fc4b38a850fee238c4fc87670c8a1c245d5411b8afa25dc07fc17f0ab614da072c0070006009c16185a30349029e07f8101014e13fa032c15f00ca2d444d940b981fe040427c80a7866209e2032c0650ad202e452487da801b029c003805f001a2ddc01a89970a66) (ReplayFast.packedGroup 6 0x1ea431442018092106c20741ef8222143c2a583d882130a4c08441bf81420e120c0c0d902e905e60b3816503e604620bac48f007a12420afc9e9157e10320a4c3c1079a12fa05ec29303ca193c50482e8816b0a4c15686d301321db436286d10cfa086c0a48700807b00f42418035037a1fd405e8bc7017a00f424186570c6e00d40c08abd016902f601e84830cae00d40c080bd02f102d601e8087090600d430481750e4e195c05e869902be18dc2b282a7030206f42718533089e0adc225800706d213f42288249023a04fc60886cf06721da44a8828d0e7a02d41548575045105d601e8483006a06f43fa803d006a18240438483037a195c31b85650e4e02f434c815f0a02146c4cb85190fa229b42fc87670f461e64394843c82bf021c01e84830cae18dc4f28035037a159430487c90f96150c3de844f06d20a4c0c141378ab620942e3410585aa18ea05ec59b0c6d00f601e863f006a060405e802d091a057c0de8bc8817b18fc0ba8b3b0b362f2424f884e80ff16344e6405f8efe1f1201ec0870422017c01a803d0dc2163c31b8659037a02f434c807f0a3213e422580f708ce287429b40bd84e20dfc3a58a45020901fe02f8035007a163c31b80870dc221fc03f83450bda13da03fc087006a060432c81be807b00d405e8519010e00f40af805f00fe18ec31b858501a60a9c5cb8abb056e0d8458c800f155902f601e805f00fe18ec06980bd08a2112a05ec03500be01fc31b8585132e00f431d82dd0aca04dc04387c10416057c3e880d3054e138c15b844f06d209243678285047e02d4114811d017a13f205ac9970aca174c0c189de80ff01fc31880b50caa00f4043803500be2ae455d81ef18060802176c98300cd07be01482ed03de2bcc29942ed8a320cfc0548b188403195402f8abb157201fc05a8997007a057c0148087006a080429982d380de094e3e887c114fe1eba100c5650a32195419f831b06ba0da421282490dce1f443f787c118221da439e82a9158a21643c641d98416131456a41c186320d1205ec9970a3602f20a1c51b015102d632a807f0aca00f405a803509c61fbc4ef87f50fbe14340214137826e1ee203fc03d00be18f416e8029006a07040ec403d807a00d4108805f112600b202ac519116d00f601a821100be2ae40bd86551576021c169865905be18c415382ed11ea01fc01683cf00120ddc221846f016200f402a850880ff1574043844b088e00b4004837700fe008c100829f0285080604380350a36094a0a1c20102850bb604386550f82017c4cb82d3054e0adc0378a4685a700d4108805f116a18f2154c7b70c1a293c3dc428986fe216c3a885bb143a13e2139c103027d09c652986e080f319a433886830d4605bc144807904e1094e31e82dd04a620a211cc12f0139084601a805f010e009c2cd8b070c6e0b6c16685ed04e504f61ca8b5880bf122c246802d00be08e401a82111472165c09e85ed09f108e602f8035022e084451c865908fe104c3e087d111ba1ebc3fa879b050e2a1a08bc51b022d084601a8597091a122c0e981cf069a2a8429e851915bd017e02f80350cb205d202fc05f0b1a00d424f847e80bf1fd43f9808700be00d20fac3df11cd017e2cd82110a321f0411c81b50fa207d4154879b050a017a0fac1f50f25084611c87d10f82282c10842c782662c2a11cc51b04710ade15b844e8583093445342b787860c64299427784ba26aa0c1c601030614b20f1c38f0716128a0bec33f063501f6535844708960dec03e899902f905b60b68a2d03c509d6042853284e718f40df834c84a718f412982db026a00b41e184fa84a708e416f424993861d8c39c8bbb10b2257211dc65b02e908e62cd83d284571d8c4118a470f7905ee0bd802c83eb1d6443c83e083df2c541c28533003e2b1a0f3c0190f59076631e80d30a66113c0e4c31909ed0706013863d01a614cc2278007063208aa05ec8bf06a21da4497873d10b202f20dfc59905e906f62c2884e8033080c149801883770b6c59d4143831a050a0d8c24b0ef506be14989408033006451e41ad8e5223ba0d4c50f14c906963b18a6c83171b140c541a38a961fd20c8c8030ca21f5a0c7cc230f8d062e149821a8303122c449417982be00b20bac2cd1675057e32c848d037504b605180a1089d045e2c983d2820b164453e40b9868a04b2054c13504b223444b8408b81420c6409640898a3604d412c8b0b09fa219c4b84087801a021c24682d90491021e00680870caa25540544087810e003401a8659058a1aac59d883c810f003404480350116146428d85010916021c01682d708262cec31f87f50fe6265c05c883f0ed22c6c2bc40b9887a0414088879881170034044848b006a045c045802d05ae02e208bc02d108e166c0df40c185ae2cea045c087001a0224045848b006a00b42cd841309f204cc45f899717921fcc30080c116d1022e0068089091600d4016859b00120cfc27b4089810e003401a81170112022c01685ed1125022601a800d022e000c0448841005a113c1bf83770471045e16b8b0681ff25d44a1408b811600b401a800d0b32027409788b70392028444988bf132e18fc22384510fe6180430980c182ea1d9a045c00d006a0024045834d160e00b2045c599068613da043c00d0e4e00d4241865700cb224c423405f8a82))) (q (ReplayFast.packedGroup 6 0x259c3fb8a3112a21f4407087850526012422c82710d8a1fcc25487c080c70f8451883e100b200d428d803d001a2e4402f841f0cbe0fbc2fe814312ce018c2b2885d042212143b984b70ec6114460c406389f205642e6405f8f0a1fbc2d587d080b301640428997007a00343c280490fa20b043e0405980b2000c01a803d001a018c02f825f0a36198c04d8013028602240b4405f80c6097c02c8003006a146c01e800d1722017c09a8b4d02c228d408c80f70669018e03186630185018e0f6825f010a016401a851b007a00345c885fd0286018c21381d90506022c55c8abb013e00b41a0809d02b60d8204fc005005209d2045c0a30922036c067830080c7146c002803d0136018a042c059000a000c01a851b007a003431f822f16f6097c04d8143002602240b4806380c6028c2db826880c707cc150809b000a146c031844b0142021405c4089964e055202cc0350a3600f402c808b0186058c27b8b0b062a04cc0bd8ae9011218fc5bd825f0365022601e800d00b2001c01a8163161604cc0c680c315d22e44044851b09ee0cfc04f831502f6022c2ae899702ae041c1e78663036703b403186a90609041e4cb855d006a146c02c808b007a030c003808902c62c2c5c8800d09ee0cfc04f813315d206340ab8013020e05a40ed80630606283441180e1145a264a031c1f300c5041e4a8851b1722041c59381b3141a198c0aa41b390460a4c070891e82af00f4006825f02ae056414f81b305420b4c2244163807a00d402c80c30112259c0068951132e146c5c885650396099409980f9067e004c04f816702c608f412f810716f608443ba87730d8a1d8c4118b52839700d428d808b007a003457485a300522b32044c0350a3600f404488970052009c2d140c3807a00d40068b910286017e11781d9051a1f0202cc035132e146c01e800d1722002411c812f09f2168c0e58331004e0de4061822f00b225940ec828300be097c17e891d0a65017e4a887d1051a017a061c0350a36002409784f90aca08e401e800d0186016404d896516f61fdc1e7c30312ce18a43b9876312f10de601a851b001208e401e812f09f2168c01383310aca265c0068b9108e20de40618059013625945bd830312ce0f3c4bc4379806a146c11c803d025e13e44a785a2811700f41bc808a83b3265c4b384ab102620243e6831d0f7611740ec44ab8fea1ebc3f987c1180615a433f44a18fbe1fbc3f9897b0fe9027e4b388130f9a0c743dd820b102a027c5a88b62878f259c5c24387870e1eb20e4c5d50bd2110a0dfc51903f9022e04581c9037d022e1e385a31662009c04543e1807a1fda032c0650c7507d628981e50a8207d41f0449b8ba617a43d68a2f0f7102d6101824b0bd202d224bc24b0e460a4c0f787668833106446c838b0815123e0668b1e8363123c0d88780891f093c1268796891b1f0c60b448b8faa23643c043a18c060e8218fc781063e1f4a241c78b0ff62d3c40143919472163c49d80db02ea0e444e283c911e908063bd8329040111ae23587e488ff08d411988df00060502235c7a110e21e2a234c3f70ff5119e3e687dd0f4e203c4f0835088af1f043e8879b06a21fc2222c7bf0f321f3c1a887e488871e4c3be88710f591106413878486af04441ab443f90e21e02210c79b13621f421cac7810f2e21c43e7418f92a21b141ca818e883b07540e385c68827196454040ab804e02aa13ec6030ec61c4430b8439050601bc13e440987ea18e2200c1f116b90ffe538865d15d90cf619e84f687f7036c0ba43f3890e0fca1fac3cd02e90fce244802c87d3036401643df800e27b21ecc49b0c250e3e014838e87a7082c33989b4879f1d8443b862d0fed0e0e29b853d07360e0a1ddc29314dd0b461688a1487731fa40a787e484331ca4384869710da086420842e392a61fa213fc27f04f2034c17143778e3e128a1adc65307ba0dda17fc64308ea2bc2172c203121d086e4c1821a85872c1444f8a26822b04541ad8bf8839f26143d74189858609e20aec189039e05720aac3b905ca0bfc0f6815509f202742d142e5819a0b941a643b9860e0c040aa868509f10ec609a851705650eae024841b02220904101890910f20ec21d4c60b0c1e1fdc107c03d0fd9083626284c30f1a18243c541fd8f0a1e6c43887de833f067c0fe40978386025a049c20d041e19c41b880928387189c0e1862a84bb097444443a187ba193422a8690873f00b42438aa4873b198c2fe43998ece28a21cbc7d30eb21e721cac4c30d2d0e465818639079a18ea1c7c02b05c50e2e1948782870f10f43db43858c9a152c2b6437781c61074255436b914a15dc1db84ee835706ac0ff435b833e058a1abc45307ee0e1a1a8c20516790d3e20f834e82130ab411f820302110d3e28e85b2816702cc2364343963a274a19ecb1309f9085e3ba862c81eb12dc25f80ad01e9026e331841f062100ce3b187070c060fdc51486130816067404d83910d0600cc10b86dd0e2500ce01986f685e70bcc3b543378506039219ac199089611341e2818084a71fcc2a2825286570c541a7431d8fee00f44f4430d854e09e418142f5868a2c3401582f48607286c2d387a885f3116c3f642f58b0e2d22179c72105e31e143f7890b0fa10ba607c88c285530a1c30c4271914e267441b421b845a2acc13d421192d6) (q (ReplayFast.packedGroup 6 0x5b427185850b3214644cb802d0bfa033416e823d0976114410687f513be1f443d7855303760124144420d932e1f0460a8b91040a187c18e86570c361d9c3628697041a1d6c26289730f4505b60998b910f82081430f831d018209ac0eb80190cae205c3ae89b9182a1a543b0861b08a212ec25b80cd052104ce3e0861f063a030413581d70032195c01e81330c1215fc16f8b6b019a1f0c60a84bb08a20a144b9800d041a1d9c0b684c304890836102861f063a1b1434b821d00920832142cc150fea063c2a5894884d7195c31d41bb8f361fd40f2864f068505b63fd87d7053e2032060c65704d603040dd816d102e18e431b83f3059a0a12122c7af08ae0914144c9730f090a1601e87c30f820a3430f831d0032195c3f884c30d2e1d9c3e887af08ae1c8c12287f505761e120b6c65702d905de3f881770fe506ee32b826b03762542135c6390c6e0b5c1f941bb8172167a0bbc545084105b631b89cd07e5030606086570c6e0fcc0dd87ae8183030432b86390c6e2bac28d879a818303043e086090cae05dc1208637093e05b20bbc6570c7105b63fa8b430fe5049616682cf005a0fcc32b8afe8173195c16a80b9020a18e412d848907e6121c0e88288823317ac11f816d0c9e0f4c38986970d2a049c09286e70db61d9c36088db04da208c10e809502ee1544345401980321f042118415007a1fb43c281190f5e090c3a6411988461e1401e87ed083e1f7c00c87c102320a9c30f831d082a195c16581330fa21fcc1d4859f00920a1422c86c10d921b5c376867b179609b4206840f085a10bc0b7817304d50a7e22d864f0d69006608c82d905ae00b432b83f30c6e162c3fa8119058a047c3e882d5084600f432787850fe61ebc17c854300310a2652d8b2484eb1fec3a6878a84e3116c3f0426f8f3a1d343bd42698cae09ba12ec0490f0d046608c861f063a107c01e87df0fda09a43f8845b04b909a608c826884df2cec1f9863a84d303043e0803d0fda107c3ef8b91082a116c4dc832916b61c243b38265851a186a12ec41513722352060c65700ca03041f940fd8fea1f042a580fd15161d9c3cd87290a1e2d52129c51b112d04ae3cc812b0f9d00ce22d803284a3298c30b4249803e0fb41d1834a848b17ac1018887135108ee1e483c3088d023628a8655037616140de88850b8a0b741df802c807700f404380091709000e01d80d1000500ee01d80d1011908e61598137143908c623e82af0c5508ae1498a288423196c11d8585072622da0ffc3ef0cca0ba442e88b683db28e4165839083d309541ce41db878a0fea0ecc4170b8504ce0998118825704ac41141d58cae09541ff82cb139a075411940338e0e00cc513407f80fe28ac12882cb14e2162c1f4823483970824022821e838f2a2c23185a48127177404940798c1a01e20c1c525030504861738120836717fc2f041098bd204220d5c57d0511069e5ca832e8333130c20240bd849602f20c6c007065505b6327816c831709341dd417b8c0a0aa2089c503022501362428838800b0014026408d800a0232001c00301190176001805c82c728a43c3416188b61e720adc45b0fa500661238049003105663fb87ed0f0a012416141578ffe190440041558c061fb20a6c97511d904f647488ff0f9d04d63cf86490fa904ce55582dd073d04863fa864f0f5e1fc43e0879b0ae61f4208fc65702320b6416b839e8233195c31d86390b2e0fca083c7af055a1f4207bc8af0c4d03860168591116d036e22a82fe81a7141c09086b10d9e1cbc3b9814d018a047c1b581e88187098432c82cb046618ec31c8911079a2a9a04cc2450406026205cca9705aa195c31d86390912121c55340998222026204fc2030222286204ec4250a3217f204cc18b0131022e06d834c81131154042c5d105262564450875680cf114c19485110e8101660b481650dc6071c0ff81ab004214ec587813c80730f7c0bc400d8aea1df412687aa801300d402c8039001a15941638008801b00d402c8039007a1fdc0a1897300c600345c880b9150a0222004c51b007a22dc27c84f7025e0cfc004809f090a101a01cc0350a360214163889701a6018c02c8035007a00345c8802d007208c4033847112ce02743fb4067807a003401a851b00b2018c069802d00720214045806f056e030c27d40398a36098c2118339090202840968447162a00e4259806681a7016413180350a3600f401480d308462a14075848504d20adc06882ec81a700f401a808500c6146c00680d2813b02744b440d3807a13e4061c11d0462259c18189bb0ece1ebc3e886d11491022e1188252810b018c02c8035007a00345c88565010a2a1442e808b017308c44b387f7042202763b987631375022e13180570331021601a814300c6016401a851b007a003404283390fee022601e830316f6265c5c8896704221dcc124822b06d201bc22784ad0899018e01a851b00b2010401e80630112003c212840704dd022602c8063006a146c0208085807a08bc250892a80c700d428d804104c600f433081f9173a153c223844b07ae22ec4fe802d01a6097202cc0350a3600f402c806304be19840fc83d7010a026c2a78b9d0896111c48e88bb060a034c016408590e60fe42134063806a146c01e800d1722018c009808504b204d429588cd07be069c08c40858606) (ReplayFast.packedGroup 6 0x65c3b18605051a185c00c81ff157d018e03187f703fe1b643b18605051a006455f861b124a14fc4dc863f034615fc31c82a70b4a05ac29b41ff807a065e03187f68117028c04541578fb6201c50187fe81530a8c3c982430ef501ce22e86431249018e05481570c3e1d8c0fa80730cc21d8c30f80a903ea018c039cc1b045e2492031c073006a1d8c0fa81970152055c0b1864303fe1e7c439825f00c607e42be887d173a171c2e6823b06a6256a0ffc6c30e0e1b9414682050eb6044400b823d0f1217f44c384150fc6208450b85110c2213820b1c28d036504ce2be82390a6d02a60ab8073006a1d8c0fa819700821e1436181630cc6081414681970bfa107c09980170f3602a41fc87b8832f14543fa4163847a097c130821280e701cc0abc1630fa101ce3b18073157e2e2c492407380e6187c361876302ae065c0ff823d04be084e1468205043a1d6c4fd41ff8ec601cc30f8157032e07d44f487f514760fe40fe41f58c82095a0cbc28d008214543fa86411451055e3618763032e010428a87ff02ae095a0cbc28d040a1e1c09980170f62050c3ce40738c3e1d8c302828d03ea1fec5b084690c362dd42a285550aae1b643618605051a08144818197098e134c0398c0703c21a2a0fac605040a179c26189e90e25058e36c87630c8a2134155853f0b4a05ac0fa89b905ce1b0c3b1828d040a288c22c8a2902c6049401a41638d861d8c14683970ff22a140b141f58ec6181439187f4835f008400e846c800b013c00285b1046906b61ea8473094506a619d83b3076e10da0c7c9db182608d2083c1070c5106362a589450ec221dc3b387090c4e18ac0e18571017e206c37d818d07120c941ba418d8352104401886c6829b2afc4f487750e1210320a4cb11010e24e208dc28d0181038e1c281ad0ecd01863e08939051a241a008c519083e009c1f7898701ba00440ff833f06ce231452640278a3a197c1f7811b004e00841d286fc804f046c071841f0a3a197c2fe8027032a01841a783150665009e08d841f0a3a197c2fe80e304b60fbc00c88c5031a0c5401a834f162202cc03084bf004e00ac0a48b488237038c20f851d0cbe17f41f787950cea018426084bf0792053408d82e9169200b42be848508da007434086fc8237147432f83ef083e17f4071867500c213040a68795097e0f2412d8019006a2c440598027974e11c44f48493004e266c5a484670aca046a0a6c021074e1bf208dc303031e085a071c3ef0cbe147420f8011069e0d9c18a8249066502e63d7879b016a1f4201fca11029a28443fb811b017203fc2b281d7007e07d43d7403f8fa200fc3cd87f51722125a01fc7d10fde28443fb803d0fda11543fa864d023602e407f85651722038c2128263001e0b1c5a384f7116e06bc097833f00a600fa071c7d10fee1e143f7803d0fda11543268b9103761dac3b687210cfa038a0fac1d5036a22dc2f882dd15de18f208dc7f514222e440fa811b007a2f2418e8bd3041b2afc0fdc93f0fbd07d605c8a1101fe15943fb81d78cb2075631c8aeb0c6d07462a186bf145a05ea0ddc9310a4e2702071c24d0aca0a4c07182eb05de0a9c2d6863d08e2129a0b6c45305c503fe07f8a1107c103fe3f980b90a3605b45c881bb003203fc3d28799177e1e7a07fc4c502da1f7c2b280ff0376104c3e08019132e05b45c887f503a22afc2d0883f0ed209920e8c067003228bc3fc41bb83f61fda07fc7f501fe1fcc2b4814d80321fda07fc0b9132e146c0b685011792053440887e70f461ff43ec8805070a0f7407f414d979202e44cb851b02da14045c887f5029a1e7c24b87d4829b1e6c0a681bb03ea04aa0ddc4550fa505360a687cf098a24320a6c1e502560534493416d8fe614642b340998fae2e543da8c2f013105861e2853c82670a344d441258afa14da078c6070ad2293a060c0870f8102e62b387f2803303c406080190cae02e42c2859b0b3209a41f98133005902e6060803d102e04941f986350b2e16340e88b910eba26e408f80b90ece05b40b040b99722187c18e80f10e521a5c10282030f8202e41c387f482db03041f9859713721d745c8858d0c3e0c7440b80f1007a07543fa87f302da0f2c34a416d8e4a1d8421e82710c35049630f831d102e03c406080190cae18ec0eb8125026600b42ca814907822e443ae89b901be12dc22887f502da1f4449a8a710f822544146875482db0a9c391864f0ece1db456a87290cfa081410182eb0f82084c16a88ef0f6904ce014848e824b03040eb80190cae162c4558125005a2e443ae89b9019a0b7416c84bb12a23054228875481e304cc06080f107e6165c2cd875d172207442c6863508e200f430f8817063a265c08f81610ece1d8434b86ed040a080c3e080b905021ec4037845b051d058630d815b08b61c8c3ff4133818203c41f985970b361d745c881d10b1a18d400c8657007a187c18881d5102e0c744cb811f02661d9c30d8b6102c2141c04f845b0f6104ce394837d0d2d047e141828d04f21f02078c0c1023e195c00c8311007a18ec32e88c903ae00b41f18149096e20c4078801108da0e8c1af411f8182159400c8657007a09ac0eb8133023e0b645c88867005a26e41f1858b029212dc07a80ad12e61fd423683a306ba14043e886490f3504ce060826b03ae006432b87c10266)))) (q (q (ReplayFast.packedGroup 6 0x56c3e0406588e2010c4eb8065027a099c4a881198c0214940de89e9157e26e43ae881715a9019657f82950c75010e08c812d00ca00f4292803f008504b63fa89d70232149401f813d00122a3a032c03d0fda0464292803f00ca1f040d187d108e218ec44982950f5e0a1c09e84c514fe10d40c1411988e21fcc08c812d1276275a096c1190fe6019409e803d0fee048600680fc82330eb43f987f10fea1f4403287c1050e18140d1813d08e200f431d81170fda0a9c3d78951148e10cc261811880cb021c23889d7025a019431d863705b202d42ca87f300871fbc3f687f508ee2304021400b8fde04840ae87f50a961fd44eb85010fa204f4238815f0f82002c28d85190f361f7c0f28b4082bf021c4eb415d8242275c28a803482431fbc3e8847102ba1f0409085150a3e22ac0bb41218fa21fbc0ae87c1007a1fb422a8501027a11c43fa81210fbe0f74096854b162e05ea090c7c10a021464290879b0242152c08b80ff0bf1057601e87ed027a11c403287f10c7618dc08282d90aca1ebc05a858b0b2a1fd43f9854302ba1f7c29081990f35057628083a082b718ec31b82d90b1602d209ec86b0b7e18fc2388c1d01cf18ec31b858b15f901a609e88e90f31017600789a100d2039c02e41558fea0eb41c2820e81a30d041f2836481930324068806a829f27540c08175019e01aa052c25511320afc0528b4a829b198c0798a9c825f105c359412d8aca18da06ac2d5096a08dc06c80d503d5045e08288ab022d04a631c81db0a69045e555863701d218ea08ac6930d5e04a2080c401005903de3d787d10f361fcc55f81d081d323ac5c482e081c30f741bb88e8816b05d401682f70c7501c64dc861280371bcc37781130216006c038866c81330c1400f828081070c5c13f4067829e1e8202dc6410f49014e5428987004d013e3cc87cf016a1eb2026c0990f4100e600c8b2880431ec43d9879300ce1eb200fc1c5033d007622d83f70bfe152c1ec86130ec221dc37688f9031a10e2009c2610139003602c81170a36050c00680130136038401c822f009a17bc07b856509ee13e419f812f00a62db400e804f003e016c01080830a7e056202dcb0f0ebd007e043869d17da016c58a844b06f611ba00ec00d0026146c08b80e1009a17bc02c8143007203dc2b284f7067e13e40978053003e00742b1808280a703a4029827681ef026c11787f703fe026c117896704be05243fb851b13ae189c3ba87730e1203b400780e914ee055424a898304f6056a076cabf13d22db457d82030ded013600680130136016401c822f0286259c0a487f70a3625cc5b6804d09ee15940eb808713ae1fd43138773029a1d8c12e83851089013628d800d04be17f400989730136016401c822f022e03840a1896702921fdc1aa80ed0aca13d40bc8165022a040407b853b06d207fc5b6822f12ce27a44eb8abf0c4e1dcc0a68711009903de2b2822f0a7e14c45be89dd13ae2afc07b40ed8026003404d8b6d00b200e4117851b022e038412f84f9025e08e40b481f3010614fc5be8563073627740ac40838a3613e40978013067e003404d8b6d00b200e4117811701c200a40a485350a6e0da40ae8a1d010e020c4f489d7157e09ec14186170ece1d8438486ed02be013621b825c8073004c006825f0a3615f443d866110fa07e41a985cc8027003428d80130afa198443e81f907f20f441de85cc8027004c02c8bbc8027146c006825f025a198c2fe84150082004c02c8149022e01345748038809b27a43fa87ed08b607ea01cc039025e1cec0b38591005a03b402681f3060e2c9c0b4416789ee29f40e0875e825b050c02c87f70a3608bc0b3856509ee0834238862513ae1fd42a580870f82291c037870d025a0d12106c0590fee050c1178bd30292084c3fa87af130a1f0404389e90419084e5e980590286259c0a487730f5e080c03187c1010e27a455f86f682cf08bc0b381ff810e075e3e0840300c61dca0b3c22f17a605244f48abf03f61fd20aac2fb02ce05a40978b26801b01640a481430fee146c0ff800d12ce0554159811d0426021c4f487af0fa2080c006864505262a2436787630d861c4c1c6898882ab259c00681490fee2dec3fa81d70aca13e408e8213010e085c0aa421392ce1f04181895100c61b3c54d87ab05621df20ebc7f516f6259c0a481d683ff050c02c851b03fe13e408e8213150a1fdc4b387d1043a1b3c54487ae843b1d8c03186d30f82021c55f42138fee2dec3fa89670426085e3b386d10f5e2a243e842138292055404381f50f8107fe0a487f70aca15f45bd87f512ce075e08387730ec60554043815b80c61f020aac0a70e46056a02cc51b007a00642c781d709f204bc0ff815504c6084c3fa8217043a016411cc1a113ee14da10ec61f063a00f400c8abf17a61f0c0fd421783fe055428d858f04c6084c3fa811703ae006401e81d50bde085c5e9861f063a00f455f87ed0c0607ea10bc00f01c2016453b81a10abd084e32a81d483ff146c2c7863f03a9055601e87ed0b1e094c3d7851b0b1e075c3e880190fde1e1412380190a36163c0eb8117007a055422a8b6d03fe0bc423886e1037a0a9c3fa835b0fbe038416c88750f8107fe22a89d90e3501660078058814b029400140f98b8a171c27c84f707ce0fbc07c8a7b027d055e2a58156832f) (q (ReplayFast.packedGroup 6 0x2a54038853f001a15f415985c5083a0fc409f81030a71007627187f708ea0fdc321814908ba126c03d80670a4a00741c2816d0f721c144c0857a803b1fdc23a81490c86126c22e80670ece1dac384872102da241400e800d0f3101ee3ba87730e121d8c1c2816c80cf00fc48c807080bf00d43f787f70c86017c004c00d0011017e04383c6800300cc3ef87ef08ba1fdc321803300f61fb403387670e12105c47e87ef0fee190c019807b0fda021c181814900be0004315407b80be1fdc321814908ba0fdc23a8081082e254c38287070e121bb438d87670872129454a861700f602dc0ce8ba7012d02063d6864b0f9d01ee27187f70c86052422e8385128e02bc23a83f70bd22604325857b0f9e1c144a9405f8fee190c22e87730ec6019c02f87ec80cf052430b80871829017e22e87750e1201764a987de8067017c04080350fde0174033851d0fee1fb423a8ba70c86052422e8661130e01445b687c10066189c3158565054e24540fb81f1017228a4141807a817311d40e18b6d07ee1d9c3b587090e42120c57d871909862604425869280f72a5429f85c507d60f94011802d00f609ea019c64300661dca057c9590f55020e2618293052e1eac3cb82030482044438980d280cf1fdc01a87ed08ea2e9c32187f5003a019a040c05f0a3201743f787f70c86052422e800b12ce020c04080fd010e02e41a0833f015e189c098856509f20e0c0c2813e815f1fbc3fb864300ba020c07e8087015e1fb205cc33d09ee13f408185650b222a9c19b81888107259c02f851900ba1fbc3fb8643130e01445b687c1010e020c43e89b902b1020e1a0833f010614fc4dc8703056615f409f81030705020e321815880bf01743f787f708ba02e202ec7ef0fee190c0a4845d0a42030404387ed07ee259c04180c700be1094131800f12e6003433383d700e203443b0802d10ee1bb40648a77105e08b40bf821b00ba0a92063c08312ce1fbc3fb80c1010e1fb423a80c7001a02063f7864308ba0202041c7f701062e3c063c9670fde1fdc06080870fda11d429086430292117443981f90cc2261c20a89150aca189c3ba87730e1203b2041c7ef0fee030404387ed08ea1484321814908ba017c2128263001e020c03888ad034d020e4b383f70106001c098818711a61dcc1a4838f04f9020e0a28b2713ee068404140c18f821fbc3fb80630ee6190c00581ce815f1dcc3b18095870a1fd202fc05f0fed01f6261854b0e0a1c2c3848695107e1d9c47782150c3500ee02c803a80f319542c281d480d308043cc406587ee07f2030c8530d2a10c4078401181360042021c143006900ee01e858f09f213dc1a0833f070600be0e68272804b018c3a280690269002e0008471005e002c3fb8659126a1f0401287f30fea150c5c8803f007a131409e8abf124e1da439e852f02de05c43f6852d086a0db41b787610dae1d9c362831d05ce1d1c41680c7057a089c3478a070d0500be01287f3172204f4017861f13ae10a404387c1051a08140d989b9001200ec3b387690ec21e6c2e986230c42044439486c50e7a1b5c3f78a47038e14b40f084df044211ec018817307120c2c03c402f8fee00f40008471027a00943f986610129002e005802588e2000416489d70fee04f405780870f82009433085150afa21f41598137143a216c0b1838106fe1d9c1a286c5130e00343cd8051119e1e12012c00108e20b243fb813d13ae021c09080ae8017187c4eb80c104ce187c4eb8009027a03f2000c00113ae1f44012879b001619543fa87ed0c06125a012c02f0fe2051c00087ed0c06002c4eb86550fa204f426187f50a96140c39182930ece1da43b081dd0e521cc449786d7158623bc1d7810b0fde11dc349881b0de20ff403080250bd616d2012c0250d761fc423887af022a13ac27685650ace175c0a5804280c3180c184866d067608241d084e50d29010e4c5863d0f820a9c136402f801600044eb81430f5e01643f98655007e1fb430187d1027a1fd42a1829303761da439e8203005e293c3f9800b0002275c32a803f0fda10ac2628736805f00044eb8059001619543fa87d1027a1fb430181bb0ece1b140a187af047e29d454c87690e7a0a4c3f98543007e174c296874906da0dc40c980fb1065000600587d1027a00f433387f7010e1f0400087af12ce00bc28f8035032e1b3c544811d05660022017c0870f82000401e8967027a0142000c7d1007a1fdc04387c10016199c09e8471005e1e6c02187f300c214540d5857d036a00b4000807d08a202143f74061807a04f45ba805080870184017c143015d002e238804300ca1fcc45589d7018201943f9804308e222ac4eb87d1005e002c2be8034805f11c445587f70556275c09e81970dce00bc3cd805104960bac3f78499010900be1d8803480171f44021847100ca1fcc45587f7055617fc005813d0f5e259c105823f032e046436786e70ee61fc42a48957018a222c09386930fde042434d8ac5005d0466133813d056604dc08e8a1d15360494367853f03490196021813d08e201944eb809582b60252032c06500c102563e08205023101863cd86010fa204f401e80870fee1f0460a82ab00a2175c3f78c0300e611ec23c819704960184128894d0ece1b9c0ef8095008a12740b881730e120c8a032c5250012010c23889d700ca) (ReplayFast.packedGroup 6 0x22fc4dc82cf0c9a03840954025803600043f78519007601e401f87f50c9a009404e897304c22a3a012c51900f21fd401d803d0cb218c427b84f90682224416c80cd01ae1f0436f80f6803b2f4c0fd401b8002006c00e80310066010c16a82cb0c661f040f6825b1372027401e87ed0c0607540a185010a2a03fc3fa8bc90049010e018801d04b6006c02185ed0146063a021c001003a096c028403384b618bc31a80508063006c00e825b000200c42cc8295031d00c600d800100660a54449800100660b2c4c5801b167e1fbc22e863f0caa050c018876b0e4218fc00086550fea1fbc00d800b08ba241416e82cb054e00f43f6860300aa1f3c05e8798806718f40004031807a1fb43018a72803b1fbc22e8001003600740188033007a02543f64033807a1fb430186130a7e0232018c05f1792145403c401d8002017c01e87ed07ee1fbc22e87670e120074328848a803b1dac390800100be2db400587ef08ba0bc200dc0010fde1174005801b082a019c02f801d0c7e0bcc00d801d0bf6000431f806700be00f43f687ef08ba00f4514848d05060b545488894803b010c12c800100ce017c019803d0fda180c1fb8031003a115a021c00100ce017c019803d0fda180c1fb87ef08ba01bc16a87c1182a081403987670c36010c0ab40738e121a5c2618ac080df01440004067803610943ef8001007a1fb43f7845d12a61c243b383850fea00743e0828d0087195401e87ed0c06186c29f89b9115615fc0944033902e000200dc0430002017c5e4800b007a1fb430183f70fde117440b87f500de019c0198a290ec21b5c376843706d2006c15382d50c621f042b785a5155e1d7200dc60307ee117451487610dda10e421b87670e621ca4119811d00e6105c2b587f11182226c0cd80e3061e006c0d440339792180c14987d70066152c261821515a901ce30183f708ba28a448b87670ec21dac39487090e621bb4390840b1442117c21b8439035a078c185856b0fe2230405b81130245019e037800100ce0142037c00100be010c12d82590061019e00088170086017c5e4803d0fda0fdc3f7845d054e0b5414a82db0f8215bc4a6875d02d6045c074816080bf0b2c12a865900a318ec57784088087000432a80430596095403f80c3015611fc31d4043800200743e08655007a1fb430183f7102e010c28e85fd047a096c12c8b6d04de09d41a8831e808700043e08205182a195401e87ed0c060fdc3f7845d008610644a982bb0889010e38287090d2a1d9c26181910c2d00ce3ed80e30fad00c6000803d0fda1fbc01887db0fae1e5c08880e2806306c4000803d0fda1fbc22e80310ece1c243fa8293116607bc3bd40318c062562011c45d0fb607643e7401d8caa03540824001806200043f787f70c86052422e80330f82021c3f68475008601443e8847507ee190c22e86d305261d9c3b080e50e1221dc376862b038608c421b8439105e0a9c1da806f06b2206c11686a10df6008c00e808f082201dc185838904120a2c1ba40518f82021c3f683f7044a0b9c33080a5050628a4072876110ee1bb431581c3086e10e405f83b50571010e5ba85d300661f0404387ed07ee00c400087ef08ba050c021879b010a1f44330805f0a2204ba021c0010286175c01987c1010e1fb43f787850f36093c1ab403380021fbc3fb864308ba01cc3b38709006623643c280010fde11743fb80730ece1c243218033006216a403187730ec2010c5ba81430f3602143e88661130e017c5e988fc80871bb410281490fee014415a86950286010c3ae87ed0a4a11d421b84390af6070c1898075151a1332019c5d507ee014402187ec806300c43f780010fee190c01987f716ea050c07e40338fde000401887c10fee190c0288143171d00c63f7800100661dac39087610dda1d9c38487f7029200c4112864308ba099c04387ed0fea0fdc23a8827086e10e44828369010201ec033862b0c4e070c05f85650ae21d7c15c82e706b101ee0a487ef000200cc3b086ed0fee021c3f6847507ee117421c806f086e0da4321876b0e421d9c38487f5120a209c03d825511322ccc15f859d0502040c04485b116ea1f7c196817c811311043f6407b8fee179c03d87ec810305243fb80870fda11d421c806f0c8620bc5a585e700f7199c3e8808900be120c0a1877a80bf096c5ba809d0fbd00ce3fb87f508ba190c05340318c86117405d402180921e0a00ec031012201da000c0330fde1fdc321814908ba017c3f683f708ea00045d3801d0f5a1ed404084170986176c28287050e121c7449085550aae21dc376866f0c56070c21c80bf103500763f783f70292117400e87750e12254c3f284c30b6900763f787f708ea0fdc321814908ba189c2b2801d0e0a1c243768767086e2a5403d8070803b1fdc3f7864308ea0524313856507ee117400e80210e2a1d9c21b8a9500f70da429f853480431fbc22e87f70c8605244c0847503860fdc4a987e509862a343498bd3109500764a9834680031fbc3fb805f0fda11d41fb80010066190c0a4845d09c600742d4807b0ece1d8438488770dda10dc1b48021137202042f48981130a036c31581c30af60ed4294869301261a5a040c9530f59008633085150fee00342be887d056614d429f855913d60ba409f88630f82261402885d3004101ee33085150c86))) (q (ReplayFast.packedGroup 6 0x36418285c116bd005e13080f30cbe04043434013884603cc130806b099e197c01483e70d0e2d7c26083c507922fa4058831b150616c2008c45b07ee22f4026804f09860ca4041821907310016002800d0fea000c00480150002108c00c8011003a1a1c33180f304c229dc0648098800b004c00687f50006002400a800100321fdc12d80fd003a2ccc15f814d099e04ec14e8004802700343fa80090006000400c81490a460104009400980020034001801902921fdc0048a850fda1fd41fb845b0a962c143b3801707720ca428683db0ad6086200bc00100321fdc00487ed001a2a143fa854b160a1d8443b81490a36010400f400d802e00243f6845b0006000400c81490fee006c0108023160a0b0c3b0841b004a1fa41dc800d028628443f387ad15e213142f4820300c1009600487ed000200643fb82c30836105422d80030cbe0fe428f87cf0bfa093412c81e6804700243f6845b07ee000c000854b00461d9c38486c5125210443f484d707f2062c3e74023937200342a580090fda116c1fb8003000200640a486170456008c19487cf07f21fa2011c0190fee1fd41fc87cf0fae106c2f3850509861cac10a8bac8043006c00b80090fda116c1fb8003000200643fb838b08221c243b3822b160a1e042a583f90f1d006e00b80090fda0fdc0018001003205243fb802100920ca400d8b050ece008c06585e90bce1df40a1878a80471314261878d001a1e2a00dc00300420ca402280490096005c00487ed08b60fdc000801902921fdc4dc854b0aae1554006878f0d061e2c1fc86dd0bce14143c082190045005e0018001003205243fb80170fda0fdc22d80270e2a1d9c14c81b7124a2c14038853f0a96155409c865f004a02a40e48443040600cc3bd868302221a7c018804508761b741b48a37003500c6018821e8067012401889090222134c26b879908361dc2018c6c10d921a5433d84d10821009e39487090d8a01a408880270092093c20882070446072c02382970d4d009e088878307161444441841110da0c8401840178006021c3e08205051a009c3b387290d8a005c3c1877b07161444088888310da0c8411080318aae15542648832802f009c00b8766804f021c3e08035000200643fb81f515161fd429f89b90cbe14540994017810e1f0414682050d8a005c3cd40258fda116c1fb8003000200643fb89250da628a43e08283014a0e52011c7670455006e0e482990886080c34b86950d1a17943ba87250e0a1ccc36a80c500d222f4235868911ad003e2be82b310fa04dc50e8ae110b5000e000841f00321fdc00187c10036014c32f851d0bfa003c013825912ce1f440a987848013002401a401b80020064001801b0fee16f43e0814900c600443b980228037000400c800301362ef4008c0fd0fed000e00080190fee021c008801b013600940018bd70061000e04d8663083e07a40058519000500c600080190fda116c3fb87f500621d9c05340318d8a1e143cd87af02220b92012c0010036006400887f7008214645c7401b8002006400880870fda116c0a487f70b7a006c3fa80a70ec221dc011c3ad003f1fdc0a1800d12ce00fc083401d800200640a480128037000400c801102921fd4009c79b092e1f42008c087083e014c1f7865f001e004425b84bf01ea06bc35e80ad019a24b2008c41f00a6197c28e85fd0022021c00c84931336033c1ac80b3032900461f7802901ea269c57c89d4801f14741f7801111ca03741e484648007095415f80a5046a08cc14e800318560b440a0400b84aa0afc052823504660a6c14e80030502073449140018016006c000803d0fda180c1fb87ef001e16a45b587af02aa15ac415400f801e006c0058b6b000200f43f6860307ee1fbc22e87f500261ebc2b587d104061a544c3870500b9004e00d800b000200f43f6860307ee1fbc22e8b6b0f5e15ac10186a512b1003e3c28b6d0036002c5b58001007a1fb430183f70fde1174413870f0e121b2c3b387f112b21f4432c800f01521d343e08413126a0fd43d782031352118414184cb11c219e43f9857f003d003e000803d0fda1e143f788270036117430187090ece25643e8825f0cb20fdc00587f116d6130c03e84610fea25440fc80e708260b144c683f48017004c000800f001601e43fa400b8026006c000803b1372002c01e87ed0c0600743f7400f8026003c00040138026002c000803d0fda0fdc0df4013800201640058b6d003600f43f6860307ee1fbc22e80130fa2194403887670e121b14206840b15f606e454c4013800201644dc80130a36002c01e87ed0c061fbc10887f5003b23ec3b387090881004e000851b001f00f43f687ef00f20072005c0010046004c28c842500f2002c0128263001e053c31e8b070b322d1c27a83628027196400940258fde0004011851900f21fd4326801b007600fc54740238016000401e87ed0fde008c00ec7f50c9a0072011c6551109007630183f708ba0072005c025000200f43f6860307ee1fbc22e800b0c7e195400e87f4801700945e98001007a1fb430183f70fde1174005851b011606f43fa864d03f5002e0128bd30016006c000803d0fda180c3f7845d002a00c428a85f50be61fd453b864d016a00dc2cc80df021a245c3e082930826008a018c03d0fda180c04581d5037a24ec2b288650fea) (q (ReplayFast.packedGroup 4 0xd400740098012001c002863f000600042be8515056613dc2fe81370846003442d8a1d010e003a006c0a103810026003800100321fdc0028641000600241308255001a1e3c3f487b90756016a006c00904c2001c002863f00060034007c0650fd9003628a8087001d0026003800100321fdc00286450c7e000c2de87cf0f2e145415981110a220474004825b087e1e042f18150801314542be84f7056600bc42d831905e9001e00080190fee0014001800707f228c2003c00100322ef4002c003000200640a4800d0846002400a80050cbe004c00885150bfa08f412d8967002e03e427c84f7000e14fc08e81d3039a0bd408f83190c2a14f43b386810d8a1b440878279061a1f044a8822915a1005e0008019001a001432f8423002214542fe825b12ce000c0048015002605243fb85650afa041c4dc87730ec6018c58287c1010e1fb2003c4f909ee04fc00382f480230004001800d0012005400280130cbe16a4211801902921fdc01a8b750fda116c008825b0bfa005c00e801b165a00ac1f3801f133203bc03680b10981007e29b86b70b95006e00b8493005a006c077858313322e644b08536803b22f44dc807102561d9c1948860803701b425c84bf035e02c42d7401781d6015c03540138cbe108c02080f304c201ac009801714ee) (ReplayFast.packedGroup 3 0x9000200643fb80050c82000c00383f90fe9001e00080070846000c0fe80010846000c2f189e90236177c1b94007800e26e400080190fee0014320863f000605243fa80130fda27a400a875d16ea22f4006801108d6002c2cf800e802b004c4f4800100321fdc00180050c821fd428a804103f9004e00080190fee000c00286410fea00d428a804103d21ebc3ef879b07561e12008c3f70886080c04f83270f31003e1fb86950e4a1c1443480688013000401c8004800f001c00080190fee0014322864100061fd400487d1001b00540094009800200643fb8003000e001432087f50012))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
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
  intro h43 h60 h107 h122
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4053 u43 43) u90 90) u107 107)
  have u42 := (R (R (R Z4113 u43 43) u106 106) u107 107)
  have u50 := (R (R (R Z4125 u43 43) u107 107) u114 114)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have good : Claims4 f s1650183 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4139,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1214 u72 72),(R u42 Z2119 42),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z616,(R (R Z1480 u89 89) u125 125),Z2410,Z3353⟩,⟨(R u65 Z824 65),Z1636,Z2647,Z3690⟩,⟨Z1041,Z1895,Z2835,Z4019⟩⟩,⟨⟨(R u70 Z279 70),(R (R u26 Z1294 26) u58 58),Z2267,Z3228⟩,⟨(R u70 Z661 70),(R (R Z1530 u90 90) u126 126),Z2450,Z3443⟩,⟨Z907,(R u50 Z1696 50),(R u124 Z2693 124),Z3762⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),Z2855,Z4042⟩⟩,⟨⟨(R u26 Z424 26),(R u26 Z1377 26),Z2306,(R u62 Z3266 62)⟩,⟨(R u7 Z701 7),Z1562,Z2487,Z3563⟩,⟨(R Z947 u67 67),Z1778,(R u50 Z2754 50),Z3824⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),Z2904,(R (R Z4080 u43 43) u107 107)⟩⟩,⟨⟨Z570,(R u124 Z1420 124),(R u62 Z2343 62),(R u124 Z3308 124)⟩,⟨Z755,Z1584,(R (R u50 Z2567 50) u58 58),Z3611⟩,⟨Z999,Z1848,(R (R Z2804 u114 114) u126 126),Z3873⟩,⟨Z1176,(R Z2034 u8 8),(R u57 Z2927 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4146,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 (R u26 Z1226 26) 57),(R u42 Z2132 42),(R u57 Z3117 57)⟩,⟨Z625,(R u26 Z1486 26),Z2418,Z3376⟩,⟨(R u26 Z847 26),(R u1 Z1644 1),Z2653,Z3710⟩,⟨(R Z1051 u69 69),(R u6 Z1912 6),Z2839,Z4024⟩⟩,⟨⟨(R u71 Z312 71),Z1344,Z2276,Z3233⟩,⟨(R u70 Z670 70),Z1535,Z2460,Z3469⟩,⟨(R Z919 u3 3),(R u50 (R u42 Z1707 42) 50),Z2712,Z3778⟩,⟨(R u70 Z1097 70),Z1952,Z2859,Z4063⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z1383,(R Z2324 u105 105),Z3273⟩,⟨(R u71 Z714 71),Z1566,(R u57 (R u50 Z2497 50) 57),Z3569⟩,⟨Z952,(R (R Z1798 u67 67) u107 107),(R u62 Z2761 62),Z3829⟩,⟨(R u71 Z1144 71),(R u71 Z2002 71),Z2908,Z4085⟩⟩,⟨⟨Z577,Z1430,Z2357,Z3317⟩,⟨Z771,Z1609,Z2616,Z3616⟩,⟨Z1003,Z1852,Z2808,Z3877⟩,⟨(R Z1187 u8 8),Z2048,(R u57 Z3012 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4158,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1235 57),(R (R u42 Z2142 42) u58 58),(R u62 Z3172 62)⟩,⟨(R u6 Z638 6),(R u62 Z1491 62),(R Z2433 u107 107),Z3384⟩,⟨(R u50 (R u26 Z860 26) 50),(R u1 Z1655 1),(R u50 Z2663 50),Z3733⟩,⟨(R u6 Z1060 6),(R u6 Z1924 6),Z2844,Z4031⟩⟩,⟨⟨(R u1 Z373 1),Z1365,Z2287,Z3246⟩,⟨(R u70 Z677 70),Z1547,Z2470,Z3509⟩,⟨Z929,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2729,Z3787⟩,⟨(R u70 Z1103 70),(R u7 Z1968 7),Z2881,Z4068⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1406,Z2329,(R u62 Z3280 62)⟩,⟨(R u71 Z723 71),Z1571,(R u50 Z2547 50),Z3575⟩,⟨Z975,Z1828,(R u62 Z2767 62),Z3837⟩,⟨(R u71 Z1152 71),Z2011,(R u57 Z2919 57),(R (R Z4092 u43 43) u107 107)⟩⟩,⟨⟨Z587,Z1453,Z2382,Z3321⟩,⟨Z781,Z1615,Z2626,Z3645⟩,⟨Z1019,Z1869,Z2814,Z3881⟩,⟨Z1198,(R Z2059 u72 72),(R u124 (R u122 Z3091 122) 124),(R (R Z4126 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u26 Z1277 26),(R u42 Z2236 42),(R u62 Z3182 62)⟩,⟨(R u6 Z648 6),(R u62 (R u26 Z1500 26) 62),Z2439,Z3390⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u65 Z1679 65),(R u124 Z2681 124),Z3757⟩,⟨(R u6 Z1073 6),(R u70 Z1940 70),Z2849,Z4036⟩⟩,⟨⟨(R u65 Z399 65),(R Z1373 u123 123),Z2299,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z694 7),Z1555,Z2483,Z3522⟩,⟨Z937,Z1752,(R Z2750 u125 125),Z3803⟩,⟨(R u7 Z1118 7),(R u7 Z1978 7),Z2891,Z4073⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u124 Z1410 124),(R u42 Z2334 42),(R u124 Z3297 124)⟩,⟨(R u71 Z730 71),Z1576,(R (R u50 Z2562 50) u58 58),Z3591⟩,⟨Z982,Z1839,Z2782,Z3854⟩,⟨Z1158,Z2023,(R u57 Z2923 57),Z4097⟩⟩,⟨⟨(R Z602 u5 5),(R (R Z1476 u89 89) u125 125),Z2390,Z3335⟩,⟨(R Z789 u72 72),Z1621,(R (R Z2642 u113 113) u123 123),Z3661⟩,⟨Z1032,Z1883,Z2824,Z3886⟩,⟨Z1207,(R u57 (R u42 Z2072 42) 57),(R u124 Z3096 124),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u26 Z1220 26) 57),(R u42 Z2121 42),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z618,Z1481,Z2411,Z3372⟩,⟨(R u65 Z830 65),Z1637,(R u50 Z2648 50),Z3696⟩,⟨Z1043,(R Z1900 u69 69),Z2836,Z4020⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u26 Z1295 26) u58 58),(R u124 Z2268 124),Z3230⟩,⟨(R u70 Z664 70),(R (R Z1532 u90 90) u126 126),Z2456,Z3445⟩,⟨Z911,(R u42 Z1698 42),(R Z2696 u114 114),Z3763⟩,⟨(R u70 Z1091 70),(R u70 Z1949 70),Z2856,Z4043⟩⟩,⟨⟨(R u42 Z428 42),(R u26 Z1378 26),Z2311,(R u62 Z3267 62)⟩,⟨(R u7 Z703 7),Z1563,(R u57 (R u50 Z2490 50) 57),Z3564⟩,⟨(R Z949 u67 67),Z1784,(R u62 Z2755 62),Z3826⟩,⟨(R u7 Z1130 7),(R u71 Z1997 71),Z2905,Z4081⟩⟩,⟨⟨Z574,(R u124 Z1421 124),(R u62 Z2345 62),(R u124 Z3309 124)⟩,⟨Z758,Z1585,Z2594,Z3613⟩,⟨Z1000,Z1849,(R (R Z2805 u114 114) u126 126),Z3874⟩,⟨Z1178,Z2042,(R u57 Z2928 57),Z4105⟩⟩⟩,⟨⟨⟨⟨Z161,Z4153,Z161,Z161⟩,(R u57 Z1229 57),(R (R u42 Z2138 42) u58 58),(R u57 Z3118 57)⟩,⟨(R Z627 u69 69),(R u26 Z1487 26),Z2422,Z3378⟩,⟨(R u50 (R u26 Z854 26) 50),(R u1 Z1647 1),Z2654,Z3712⟩,⟨(R Z1053 u69 69),(R u6 Z1918 6),Z2840,Z4026⟩⟩,⟨⟨(R u71 Z313 71),Z1345,Z2278,Z3234⟩,⟨(R u70 Z673 70),Z1538,Z2461,Z3470⟩,⟨(R Z924 u3 3),(R u50 (R u42 Z1710 42) 50),Z2713,Z3780⟩,⟨(R u70 Z1099 70),Z1958,Z2865,Z4064⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u26 Z1386 26),(R (R Z2325 u105 105) u125 125),Z3274⟩,⟨(R u71 Z717 71),Z1567,(R u57 Z2499 57),Z3570⟩,⟨Z969,Z1800,(R u62 (R u50 Z2764 50) 62),Z3830⟩,⟨(R u71 Z1146 71),(R u71 Z2003 71),Z2909,Z4086⟩⟩,⟨⟨Z578,Z1440,Z2359,Z3318⟩,⟨Z772,Z1610,Z2617,Z3619⟩,⟨Z1004,Z1858,Z2811,Z3878⟩,⟨Z1191,Z2049,(R u57 Z3014 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4161,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u26 Z1271 26),(R (R u42 Z2143 42) u58 58),(R u62 (R Z3179 u58 58) 62)⟩,⟨(R u6 Z642 6),(R u62 (R u26 Z1494 26) 62),(R Z2434 u107 107),Z3385⟩,⟨(R u50 (R u26 Z863 26) 50),(R u1 Z1659 1),Z2666,Z3735⟩,⟨(R u6 Z1063 6),(R u6 Z1925 6),Z2845,Z4033⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1370 u89 89) u123 123),Z2289,Z3247⟩,⟨(R u70 Z679 70),Z1549,Z2477,Z3510⟩,⟨Z931,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2742,Z3789⟩,⟨Z1105,(R u7 Z1971 7),Z2883,Z4069⟩⟩,⟨⟨Z501,Z1407,(R u42 Z2330 42),Z3284⟩,⟨(R u71 Z726 71),Z1572,(R u50 Z2548 50),Z3577⟩,⟨Z976,Z1830,(R u62 Z2768 62),Z3839⟩,⟨(R u71 Z1153 71),Z2016,(R u57 Z2920 57),Z4093⟩⟩,⟨⟨Z590,Z1457,Z2384,Z3327⟩,⟨Z784,Z1618,Z2630,Z3651⟩,⟨Z1022,(R Z1874 u5 5),Z2815,Z3882⟩,⟨Z1200,(R Z2060 u72 72),(R u124 (R u122 Z3092 122) 124),(R (R Z4127 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u26 Z1291 26) u58 58),(R u42 Z2238 42),(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u6 Z650 6),Z1509,Z2440,Z3425⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R Z1687 u105 105) u113 113),(R u124 Z2682 124),Z3759⟩,⟨(R u6 Z1074 6),(R u70 Z1941 70),Z2850,(R (R Z4038 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1374 u89 89) u123 123),Z2301,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z695 7),Z1558,Z2484,Z3524⟩,⟨Z939,(R (R Z1768 u3 3) u43 43),(R (R Z2751 u113 113) u125 125),Z3805⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),Z2896,Z4076⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u124 Z1411 124),(R u62 (R u42 Z2335 42) 62),Z3299⟩,⟨(R u71 Z732 71),Z1578,(R (R u50 Z2563 50) u58 58),Z3593⟩,⟨Z983,Z1841,Z2783,Z3861⟩,⟨Z1163,Z2025,(R u57 Z2924 57),Z4098⟩⟩,⟨⟨Z609,(R (R Z1477 u89 89) u125 125),Z2392,Z3337⟩,⟨(R u1 Z798 1),Z1628,(R Z2643 u113 113),Z3663⟩,⟨Z1035,Z1886,Z2829,Z4015⟩,⟨(R Z1210 u72 72),(R u57 (R u42 Z2074 42) 57),(R u124 Z3097 124),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u26 Z1223 26) 57),(R u42 Z2124 42),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z619,(R u26 Z1482 26),Z2412,Z3373⟩,⟨(R (R Z840 u89 89) u113 113),Z1638,(R u50 Z2650 50),Z3707⟩,⟨Z1045,(R Z1901 u69 69),Z2837,(R (R Z4022 u43 43) u107 107)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1322,(R u124 Z2269 124),Z3231⟩,⟨(R u70 Z667 70),(R (R Z1533 u90 90) u126 126),Z2458,Z3446⟩,⟨Z913,(R u50 (R u42 Z1701 42) 50),Z2700,Z3775⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),Z2857,Z4044⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z1380,Z2317,(R u62 Z3268 62)⟩,⟨(R u7 Z704 7),Z1564,(R u57 (R u50 Z2493 50) 57),Z3566⟩,⟨(R Z950 u67 67),(R (R Z1794 u67 67) u107 107),(R u62 (R u50 Z2758 50) 62),Z3827⟩,⟨(R u71 Z1139 71),(R u71 Z1999 71),Z2906,Z4082⟩⟩,⟨⟨Z575,(R Z1422 u90 90),(R u62 (R u42 Z2346 42) 62),Z3310⟩,⟨(R Z760 u8 8),Z1586,Z2611,Z3614⟩,⟨Z1001,Z1850,Z2806,Z3875⟩,⟨Z1181,Z2043,(R (R u57 Z2929 57) u58 58),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4154,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u57 Z1231 57),(R (R u42 Z2140 42) u58 58),(R u57 Z3123 57)⟩,⟨(R Z628 u69 69),(R u62 (R u26 Z1488 26) 62),Z2424,Z3380⟩,⟨(R u26 Z856 26),(R u1 Z1650 1),(R u50 Z2659 50),Z3713⟩,⟨(R Z1056 u69 69),(R u6 Z1920 6),Z2841,Z4027⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1346,Z2280,Z3237⟩,⟨(R u70 Z674 70),Z1541,Z2464,Z3472⟩,⟨Z926,Z1720,Z2721,Z3784⟩,⟨(R u70 Z1100 70),(R u7 Z1962 7),Z2869,Z4065⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R u26 Z1387 26),(R (R Z2327 u105 105) u125 125),(R u62 Z3278 62)⟩,⟨(R u71 Z720 71),Z1569,(R u57 Z2503 57),Z3572⟩,⟨Z973,Z1820,(R u50 Z2765 50),Z3833⟩,⟨(R u71 Z1148 71),(R u71 Z2004 71),Z2910,Z4089⟩⟩,⟨⟨Z579,Z1450,(R (R Z2380 u106 106) u126 126),Z3319⟩,⟨Z775,Z1611,Z2618,Z3620⟩,⟨Z1009,Z1860,Z2812,Z3879⟩,⟨Z1194,Z2051,(R u124 (R u122 Z3089 122) 124),(R (R Z4123 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4164,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u26 Z1274 26),Z2223,(R u62 (R Z3180 u58 58) 62)⟩,⟨(R u6 Z644 6),(R u62 Z1496 62),Z2435,Z3386⟩,⟨Z872,(R u65 Z1670 65),(R u124 Z2678 124),Z3737⟩,⟨(R u6 Z1067 6),(R u70 Z1935 70),Z2846,Z4034⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1371 u89 89) u123 123),Z2291,Z3257⟩,⟨Z686,Z1550,Z2479,Z3512⟩,⟨Z933,(R (R (R Z1745 u66 66) u106 106) u114 114),(R (R Z2747 u113 113) u125 125),Z3792⟩,⟨(R u7 Z1113 7),(R u7 Z1974 7),Z2885,Z4071⟩⟩,⟨⟨Z503,(R u124 Z1408 124),(R u62 Z2332 62),(R u124 Z3295 124)⟩,⟨(R u71 Z727 71),Z1573,(R u50 Z2551 50),Z3579⟩,⟨Z978,Z1834,(R u62 (R u50 Z2770 50) 62),Z3840⟩,⟨(R u71 Z1155 71),Z2019,(R u57 Z2921 57),Z4094⟩⟩,⟨⟨Z599,Z1462,Z2385,Z3328⟩,⟨(R Z786 u72 72),Z1619,Z2639,Z3653⟩,⟨(R Z1025 u5 5),(R Z1875 u5 5),Z2817,Z3883⟩,⟨Z1202,(R Z2061 u72 72),(R u124 (R u122 Z3093 122) 124),(R (R Z4128 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R u26 Z1292 26) u58 58),Z2241,(R u62 (R Z3184 u58 58) 62)⟩,⟨(R u6 Z653 6),Z1510,Z2442,Z3437⟩,⟨Z898,Z1693,(R u124 Z2690 124),Z3760⟩,⟨(R u6 Z1077 6),(R u70 Z1944 70),Z2853,Z4039⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1375,Z2302,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z697 7),Z1559,Z2485,Z3545⟩,⟨Z942,Z1773,(R (R Z2752 u113 113) u125 125),Z3806⟩,⟨(R u7 Z1124 7),(R u71 Z1991 71),Z2899,Z4077⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1418,(R u62 (R u42 Z2341 42) 62),Z3300⟩,⟨Z735,Z1579,(R (R u50 Z2565 50) u58 58),Z3596⟩,⟨Z994,Z1846,(R (R Z2800 u114 114) u126 126),Z3866⟩,⟨Z1172,Z2028,(R u57 Z2925 57),Z4101⟩⟩,⟨⟨Z610,(R Z1478 u125 125),Z2398,Z3339⟩,⟨(R u1 Z811 1),Z1634,(R (R Z2644 u113 113) u123 123),Z3670⟩,⟨Z1037,Z1889,Z2833,Z4017⟩,⟨(R Z1212 u72 72),(R u57 Z2081 57),(R u124 (R Z3103 u123 123) 124),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4143,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u26 Z1225 26) 57),(R u42 Z2126 42),(R u57 Z3116 57)⟩,⟨Z622,(R u62 Z1485 62),Z2416,Z3375⟩,⟨Z845,Z1639,(R u50 Z2651 50),Z3708⟩,⟨Z1048,(R u6 Z1909 6),Z2838,Z4023⟩⟩,⟨⟨(R u71 Z311 71),Z1329,(R (R Z2271 u106 106) u107 107),Z3232⟩,⟨(R u70 Z668 70),Z1534,Z2459,Z3456⟩,⟨Z916,(R u50 Z1705 50),Z2704,Z3776⟩,⟨(R u70 Z1095 70),(R u70 Z1951 70),Z2858,Z4047⟩⟩,⟨⟨(R u26 Z433 26),Z1381,(R (R Z2323 u105 105) u125 125),Z3272⟩,⟨(R u7 Z706 7),Z1565,(R u57 (R u50 Z2496 50) 57),Z3568⟩,⟨Z951,(R (R Z1797 u67 67) u107 107),(R u50 Z2759 50),Z3828⟩,⟨(R u71 Z1142 71),(R u71 Z2000 71),Z2907,Z4084⟩⟩,⟨⟨Z576,Z1428,(R u62 (R u42 Z2348 42) 62),(R Z3314 u126 126)⟩,⟨Z766,Z1587,Z2615,Z3615⟩,⟨Z1002,Z1851,Z2807,Z3876⟩,⟨(R Z1184 u8 8),Z2045,(R u57 Z3010 57),Z4108⟩⟩⟩,⟨⟨⟨⟨Z187,Z4157,Z187,Z187⟩,(R u57 Z1232 57),(R (R u42 Z2141 42) u58 58),(R u57 Z3124 57)⟩,⟨Z633,(R u62 Z1490 62),(R Z2430 u107 107),Z3382⟩,⟨(R u50 Z858 50),(R u1 Z1653 1),(R u50 Z2660 50),Z3715⟩,⟨Z1057,(R u6 Z1923 6),Z2843,Z4028⟩⟩,⟨⟨(R u1 Z370 1),Z1353,Z2285,Z3245⟩,⟨(R u70 Z676 70),Z1544,Z2465,Z3501⟩,⟨Z928,(R (R Z1742 u66 66) u114 114),Z2722,Z3786⟩,⟨(R u70 Z1102 70),(R u7 Z1967 7),Z2880,(R (R Z4067 u43 43) u107 107)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R u26 Z1389 26),(R (R Z2328 u105 105) u125 125),(R u62 Z3279 62)⟩,⟨(R u71 Z721 71),Z1570,(R u57 Z2505 57),Z3574⟩,⟨Z974,Z1825,(R u50 Z2766 50),Z3835⟩,⟨(R u71 Z1150 71),Z2005,Z2911,Z4090⟩⟩,⟨⟨Z580,Z1451,(R (R Z2381 u106 106) u126 126),Z3320⟩,⟨Z778,Z1613,Z2619,Z3644⟩,⟨Z1013,Z1866,Z2813,Z3880⟩,⟨Z1196,Z2054,(R u124 (R u122 Z3090 122) 124),(R (R Z4124 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u26 Z1275 26),(R u42 Z2234 42),(R u62 (R Z3181 u58 58) 62)⟩,⟨(R u6 Z647 6),(R u62 (R u26 Z1499 26) 62),Z2437,Z3388⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u65 Z1673 65),Z2680,Z3756⟩,⟨(R u6 Z1071 6),(R u70 Z1938 70),Z2847,Z4035⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1372 u89 89) u123 123),Z2297,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z688 7),Z1553,Z2482,Z3519⟩,⟨Z935,Z1746,(R (R Z2748 u113 113) u125 125),Z3801⟩,⟨(R u7 Z1116 7),(R u7 Z1976 7),Z2890,Z4072⟩⟩,⟨⟨Z506,Z1409,Z2333,(R u124 Z3296 124)⟩,⟨(R u71 Z729 71),Z1575,(R u50 Z2560 50),Z3589⟩,⟨Z979,Z1837,(R u62 (R u50 Z2771 50) 62),Z3841⟩,⟨(R u71 Z1156 71),Z2022,(R u57 Z2922 57),Z4096⟩⟩,⟨⟨(R Z601 u5 5),Z1468,Z2386,Z3333⟩,⟨(R Z787 u72 72),Z1620,(R (R Z2641 u113 113) u123 123),Z3656⟩,⟨(R Z1027 u5 5),Z1880,Z2823,Z3884⟩,⟨Z1204,(R u57 (R u42 Z2070 42) 57),(R u124 (R u122 Z3094 122) 124),(R (R Z4131 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u26 Z1293 26) u58 58),(R u124 Z2266 124),Z3211⟩,⟨Z656,(R (R Z1529 u90 90) u126 126),Z2444,Z3441⟩,⟨Z905,(R u42 Z1695 42),(R u124 Z2691 124),Z3761⟩,⟨(R u70 Z1086 70),(R u70 Z1946 70),Z2854,Z4040⟩⟩,⟨⟨Z421,(R u26 Z1376 26),Z2304,Z3264⟩,⟨(R u7 Z700 7),Z1561,Z2486,Z3546⟩,⟨(R Z945 u67 67),Z1775,Z2753,Z3823⟩,⟨(R u7 Z1126 7),(R u71 Z1993 71),Z2902,Z4078⟩⟩,⟨⟨Z553,(R u124 Z1419 124),(R u42 Z2342 42),(R u124 Z3307 124)⟩,⟨Z739,Z1581,(R (R u50 Z2566 50) u58 58),Z3610⟩,⟨Z996,Z1847,(R (R Z2801 u114 114) u126 126),Z3868⟩,⟨Z1174,(R Z2033 u8 8),(R u57 Z2926 57),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨Z613,(R (R Z1479 u89 89) u125 125),(R Z2404 u43 43),Z3341⟩,⟨(R u65 Z821 65),Z1635,(R (R Z2646 u113 113) u123 123),Z3689⟩,⟨Z1039,Z1892,Z2834,Z4018⟩,⟨(R Z1213 u72 72),(R u57 Z2083 57),(R u62 (R u57 Z3106 57) 62),Z4136⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650183 ok1650183)
