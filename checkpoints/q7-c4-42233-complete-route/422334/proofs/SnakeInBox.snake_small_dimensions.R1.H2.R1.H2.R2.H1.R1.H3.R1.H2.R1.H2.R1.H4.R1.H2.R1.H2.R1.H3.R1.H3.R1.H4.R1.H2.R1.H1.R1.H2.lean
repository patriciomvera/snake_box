import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2314785 : Store4 := (node (node (node (node (node (lf 286739) (lf 103916332482716) (lf 8121147479) (lf 131954818023496)) (node (lf 118209782145171) (lf 1053955576194228418) (lf 3547567) (lf 118209782145171)) (node (lf 11342749859) (lf 122060489179290) (lf 3457393) (lf 11342749859)) (node (lf 132504104607913) (lf 1908905) (lf 13422362648) (lf 132504104607913))) (node (node (lf 73735) (lf 106115691372719) (lf 14020102025499227553884) (lf 14362280022)) (node (lf 981871590655615122) (lf 16040714443) (lf 3162395) (lf 981871590655615122)) (node (lf 26940786663461) (lf 69825498701915) (lf 3441021) (lf 26940786663461)) (node (lf 104465954168982) (lf 1941613) (lf 131952670539816) (lf 104465954168982))) (node (node (lf 385055) (lf 96718788228420168508112928) (lf 140754603065534) (lf 139653681234026)) (node (lf 6375596059) (lf 6376054807) (lf 3309867) (lf 6375596059)) (node (lf 129205167022243) (lf 140202699612319) (lf 15033475168) (lf 129205167022243)) (node (lf 35737953443865) (lf 16175194347) (lf 109963377180726) (lf 35737953443865))) (node (node (lf 1812111379) (lf 14430036163) (lf 70926889394241) (lf 1812111379)) (node (lf 123708011454623) (lf 6510256153) (lf 3522881) (lf 123708011454623)) (node (lf 7449485359) (lf 1941701) (lf 196625) (lf 7449485359)) (node (lf 104466155389082) (lf 62129856946225) (lf 12483231802) (lf 104466155389082)))) (node (node (node (lf 1597573) (lf 35738356244511) (lf 7986667575) (lf 14362001492)) (node (lf 1269787) (lf 14832738507) (lf 3244301) (lf 1269787)) (node (lf 30239724216359) (lf 68725718605909) (lf 3252619) (lf 30239724216359)) (node (lf 3557187603) (lf 16175145129) (lf 15033171992) (lf 3557187603))) (node (node (lf 1237127) (lf 140200686117023) (lf 2089087) (lf 131956025983066)) (node (lf 2214830101) (lf 132506252353743) (lf 3277089) (lf 2214830101)) (node (lf 8560118009301034123428) (lf 123710025195735) (lf 3383707) (lf 8560118009301034123428)) (node (lf 31339772813337) (lf 68727060930637) (lf 12214255668) (lf 31339772813337))) (node (node (lf 1695879) (lf 9445602264933327044768) (lf 2105473) (lf 1015928)) (node (lf 12819112095) (lf 14899929238) (lf 3522869) (lf 12819112095)) (node (lf 7315234859) (lf 9371954918370892693662) (lf 17046683653) (lf 7315234859)) (node (lf 106115288719529) (lf 16175194287) (lf 128655075131446) (lf 106115288719529))) (node (node (lf 10403111059) (lf 114912455614601) (lf 141304358904033) (lf 10403111059)) (node (lf 2885984291) (lf 8120967241) (lf 3227993) (lf 2885984291)) (node (lf 7449600047) (lf 15973810374) (lf 1187924) (lf 7449600047)) (node (lf 33539064504365) (lf 141303419347177) (lf 12885590080) (lf 33539064504365)))) (node (node (node (lf 1335443) (lf 69823350956079) (lf 8389615707) (lf 16107044948)) (node (lf 10404224882845128286226) (lf 1695823) (lf 3162383) (lf 10404224882845128286226)) (node (lf 100617059377319) (lf 68725718556749) (lf 3449251) (lf 100617059377319)) (node (lf 11363446580124630417428) (lf 109412288176133265261609002) (lf 17046683672) (lf 11363446580124630417428))) (node (node (lf 900799099506311300) (lf 140200551866543) (lf 115457138711704186634747998) (lf 128657893703776)) (node (lf 12684861595) (lf 5839167571) (lf 3162407) (lf 12684861595)) (node (lf 58827831877675) (lf 140202833862871) (lf 1089560) (lf 58827831877675)) (node (lf 66524816023607) (lf 15906726093) (lf 688180) (lf 66524816023607))) (node (node (lf 927837191354318982) (lf 13490495683) (lf 70927023841345) (lf 927837191354318982)) (node (lf 12819095703) (lf 6510272597) (lf 3359035) (lf 12819095703)) (node (lf 11879686315) (lf 1153045214564941984) (lf 12885426183) (lf 11879686315)) (node (lf 94905178124558541550665754) (lf 16040943823) (lf 139650191573046) (lf 94905178124558541550665754))) (node (node (lf 46732801155093) (lf 120410416455883) (lf 141304291786944) (lf 46732801155093)) (node (lf 6644129827) (lf 1794139) (lf 3162467) (lf 6644129827)) (node (lf 16040452267) (lf 15973531814) (lf 15704342545) (lf 16040452267)) (node (lf 68723570860061) (lf 1007735) (lf 131954281152576) (lf 68723570860061)))) (node (node (node (lf 172037) (lf 69823216705567) (lf 8523833403) (lf 119861129461846)) (node (lf 120407194820755) (lf 7449862223) (lf 3326223) (lf 120407194820755)) (node (lf 12282290339) (lf 123709890977949) (lf 3219847) (lf 12282290339)) (node (lf 93696104730989123407855654) (lf 130857723322570) (lf 109962437656616) (lf 93696104730989123407855654))) (node (node (lf 1417373) (lf 7084410014100092207262) (lf 141304358887615) (lf 139653010145376)) (node (lf 4228128799) (lf 51132995624981) (lf 3457321) (lf 4228128799)) (node (lf 102815948431523) (lf 122610245099727) (lf 688133) (lf 102815948431523)) (node (lf 66524816023605) (lf 69826572574827) (lf 1015860) (lf 66524816023605))) (node (node (lf 663569) (lf 13893181639) (lf 70926889590881) (lf 663569)) (node (lf 35736342732825) (lf 8120967255) (lf 3350935) (lf 35736342732825)) (node (lf 12684992677) (lf 7181459523) (lf 15033491552) (lf 12684992677)) (node (lf 104466222637226) (lf 17114718415) (lf 117660227125306) (lf 104466222637226))) (node (node (lf 30238650343447) (lf 129206509461699) (lf 3227907) (lf 30238650343447)) (node (lf 1351717) (lf 104576584825608357357961290) (lf 3342701) (lf 1351717)) (node (lf 62126769446959) (lf 62129453998121) (lf 426008) (lf 62126769446959)) (node (lf 68723570810925) (lf 1007715) (lf 13422461000) (lf 68723570810925))))) (node (node (node (node (lf 9518817198302440767492) (lf 105565801250972) (lf 8121147447) (lf 13422755912)) (node (lf 118209782210711) (lf 1053962173398221003) (lf 3383707) (lf 118209782210711)) (node (lf 11611185315) (lf 1810525) (lf 3482023) (lf 11611185315)) (node (lf 8855301943827497320592) (lf 16175145129) (lf 688152) (lf 8855301943827497320592))) (node (node (lf 188423) (lf 106115691372703) (lf 14020102025499227553852) (lf 14362312790)) (node (lf 1286173) (lf 14966972615) (lf 3195163) (lf 1286173)) (node (lf 57727112241189) (lf 69825364451407) (lf 3473789) (lf 57727112241189)) (node (lf 104465886920854) (lf 68727060930667) (lf 11275272232) (lf 104465886920854))) (node (node (lf 9961593105864873607174) (lf 141300197744829) (lf 140754602934462) (lf 16107110512)) (node (lf 6375596055) (lf 103367511432038389123694614) (lf 3375413) (lf 6375596055)) (node (lf 837765199746654370) (lf 140202699579599) (lf 16107044869) (lf 837765199746654370)) (node (lf 66524816023593) (lf 140203907735787) (lf 12214501430) (lf 66524816023593))) (node (node (lf 5570207763) (lf 14430101703) (lf 70926621089889) (lf 5570207763)) (node (lf 123708011454621) (lf 8120868937) (lf 3547567) (lf 123708011454621)) (node (lf 4228243499) (lf 129757942939812) (lf 1187864) (lf 4228243499)) (node (lf 1548349) (lf 111225898279995991999184944) (lf 12483264570) (lf 1548349)))) (node (node (node (lf 1204359) (lf 69823350956091) (lf 13872528070710259417144) (lf 14630469716)) (node (lf 50031738724379) (lf 15906480331) (lf 3260685) (lf 50031738724379)) (node (lf 10846892702916925472774) (lf 68725718605901) (lf 3375481) (lf 10846892702916925472774)) (node (lf 3959873587) (lf 132506789159081) (lf 16107044888) (lf 3959873587))) (node (node (lf 1368199) (lf 105015911309487) (lf 69826975227967) (lf 14630715482)) (node (lf 6241394717) (lf 132506252353737) (lf 3178789) (lf 6241394717)) (node (lf 8560081976655523119240) (lf 140202833862875) (lf 3408255) (lf 8560081976655523119240)) (node (lf 66524279136309) (lf 68727060930605) (lf 12482723892) (lf 66524279136309))) (node (node (lf 1433759) (lf 6644359235) (lf 70927023841401) (lf 17046683768)) (node (lf 10671579287) (lf 14430027926) (lf 3359031) (lf 10671579287)) (node (lf 3288703013) (lf 1843297) (lf 196615) (lf 3288703013)) (node (lf 12886417576) (lf 140203907735759) (lf 131953610063926) (lf 12886417576))) (node (node (lf 29138736029715) (lf 1044949476249731208) (lf 141304358904001) (lf 29138736029715)) (node (lf 6644080675) (lf 8120967193) (lf 3359067) (lf 6644080675)) (node (lf 11879702699) (lf 15973810342) (lf 14362001425) (lf 11879702699)) (node (lf 33539064504349) (lf 9445818464107210014928) (lf 117660629778496) (lf 33539064504349)))) (node (node (node (lf 1597587) (lf 69823350956063) (lf 8389615675) (lf 983124)) (node (lf 10404368998033204142098) (lf 5436465227) (lf 3211535) (lf 10404368998033204142098)) (node (lf 11745435815) (lf 68725718556701) (lf 3473785) (lf 11745435815)) (node (lf 11363464594523139899412) (lf 109411845445267746617638954) (lf 11274715176) (lf 11363464594523139899412))) (node (node (lf 9887797121271134814212) (lf 140200551866527) (lf 115457138711704186634747966) (lf 131956428636256)) (node (lf 14832345243) (lf 6107603027) (lf 3211559) (lf 14832345243)) (node (lf 58827831894059) (lf 123710025162911) (lf 12214255621) (lf 58827831894059)) (node (lf 66524279136281) (lf 15906726061) (lf 14362001460) (lf 66524279136281))) (node (node (lf 139273) (lf 13758931139) (lf 70927023808625) (lf 139273)) (node (lf 14966579351) (lf 5839167561) (lf 3391803) (lf 14966579351)) (node (lf 11611234469) (lf 9445746397716005126304) (lf 688135) (lf 11611234469)) (node (lf 94905178115550791936065562) (lf 16040943791) (lf 105565599039546) (lf 94905178115550791936065562))) (node (node (lf 46732801187861) (lf 129206509478091) (lf 141303352131776) (lf 46732801187861)) (node (lf 11476967587) (lf 52233044189211) (lf 3359083) (lf 11476967587)) (node (lf 12819226791) (lf 1908841) (lf 983057) (lf 12819226791)) (node (lf 35738221977645) (lf 974947) (lf 12885884992) (lf 35738221977645)))) (node (node (node (lf 303109) (lf 69823216672815) (lf 8255266907) (lf 123159664394326)) (node (lf 120409073901723) (lf 14027448523) (lf 3227925) (lf 120409073901723)) (node (lf 12282355879) (lf 121510666272924) (lf 3375485) (lf 12282355879)) (node (lf 93696104730989123407855638) (lf 130857723322538) (lf 11274977320) (lf 93696104730989123407855638))) (node (node (lf 1679517) (lf 96718788228421268288241712) (lf 141304358756543) (lf 131957099724906)) (node (lf 6375612447) (lf 6241820693) (lf 3162411) (lf 6375612447)) (node (lf 129205167038635) (lf 140202699612375) (lf 1089620) (lf 129205167038635)) (node (lf 31339638497305) (lf 69826572574799) (lf 17046683700) (lf 31339638497305))) (node (node (lf 1319057) (lf 14430052551) (lf 70926889590849) (lf 1319057)) (node (lf 53330676293661) (lf 8120885321) (lf 3375425) (lf 53330676293661)) (node (lf 15906349229) (lf 7181459491) (lf 16107044871) (lf 15906349229)) (node (lf 104466222637210) (lf 17114718383) (lf 119859250413626) (lf 104466222637210))) (node (node (lf 47832447000599) (lf 129207314800843) (lf 3350935) (lf 47832447000599)) (node (lf 29139809902627) (lf 104576584825608357357961242) (lf 3285391) (lf 29139809902627)) (node (lf 62126769446953) (lf 66527500509225) (lf 12214255640) (lf 62126769446953)) (node (lf 68723570810909) (lf 1007667) (lf 117661166649416) (lf 68723570810909))))) (node (node (node (node (lf 1204357) (lf 1564735) (lf 8523800663) (lf 13422788680)) (node (lf 963857191810515078) (lf 7315529805) (lf 3178765) (lf 963857191810515078)) (node (lf 774711505958748292) (lf 53332555817045) (lf 3391859) (lf 774711505958748292)) (node (lf 3691421747) (lf 15638012073) (lf 14362001432) (lf 3691421747))) (node (node (lf 319495) (lf 140200686117047) (lf 14020102025499227422780) (lf 123159932829786)) (node (lf 1946378261) (lf 16040714439) (lf 3244315) (lf 1946378261)) (node (lf 89464347826477860678582280) (lf 69825364451359) (lf 3539325) (lf 89464347826477860678582280)) (node (lf 1515577) (lf 68726792478797) (lf 11275305000) (lf 1515577))) (node (node (lf 1302663) (lf 141300197728441) (lf 1153061708313116862) (lf 16107143280)) (node (lf 10805829787) (lf 122609976533143) (lf 3391797) (lf 10805829787)) (node (lf 1053937981860438178) (lf 140202699579551) (lf 983045) (lf 1053937981860438178)) (node (lf 66524816023577) (lf 17114734831) (lf 117659958689846) (lf 66524816023577))) (node (node (lf 1812127763) (lf 7896134315035445444742) (lf 70926621089857) (lf 1812127763)) (node (lf 1335331) (lf 5704851481) (lf 3424597) (lf 1335331)) (node (lf 4228243495) (lf 16040927399) (lf 12215001142) (lf 4228243495)) (node (lf 35738222026805) (lf 111225898279995991730552880) (lf 139650460008506) (lf 35738222026805)))) (node (node (node (lf 1335431) (lf 35738356211743) (lf 8523849851) (lf 15033172052)) (node (lf 50031738740763) (lf 14832771277) (lf 3293453) (lf 50031738740763)) (node (lf 10846928735012479320070) (lf 68725718605853) (lf 3408249) (lf 10846928735012479320070)) (node (lf 11363464596172608782372) (lf 1925227) (lf 983064) (lf 11363464596172608782372))) (node (node (lf 1630343) (lf 105015911309471) (lf 69826975096895) (lf 14630748250)) (node (lf 6241361941) (lf 8265082710607389065360) (lf 3227941) (lf 6241361941)) (node (lf 8560118009301034123400) (lf 123710025195679) (lf 3441023) (lf 8560118009301034123400)) (node (lf 35737953558569) (lf 13429734148749316948012) (lf 12885426228) (lf 35737953558569))) (node (node (lf 1695903) (lf 13624729795) (lf 70927023841393) (lf 17046683772)) (node (lf 12819095707) (lf 122060220711062) (lf 3408183) (lf 12819095707)) (node (lf 7315267629) (lf 1153045214564942032) (lf 1105944) (lf 7315267629)) (node (lf 1531963) (lf 140203907735727) (lf 12214796342) (lf 1531963))) (node (node (lf 46732801122323) (lf 58829979623499) (lf 141304358772929) (lf 46732801122323)) (node (lf 2886000675) (lf 8120770585) (lf 3277149) (lf 2886000675)) (node (lf 11745452199) (lf 130857454583974) (lf 14362484822) (lf 11745452199)) (node (lf 68723570860085) (lf 8892402629997261095088) (lf 119859653066816) (lf 68723570860085)))) (node (node (node (lf 1597603) (lf 69823216705591) (lf 8523833451) (lf 1015892)) (node (lf 120409073885339) (lf 6376005711) (lf 3244303) (lf 120409073885339)) (node (lf 12282306727) (lf 105180088500219139439820828) (lf 3539321) (lf 12282306727)) (node (lf 11363464596172608667668) (lf 109412288176133265261412394) (lf 102265856147496) (lf 11363464596172608667668))) (node (node (lf 1286289) (lf 140200551833775) (lf 115457138711704186634616894) (lf 15033368672)) (node (lf 12684894365) (lf 6107586627) (lf 3227943) (lf 12684894365)) (node (lf 58827831861283) (lf 140202833862863) (lf 12214902838) (lf 58827831861283)) (node (lf 35737953542185) (lf 1080994218401956012) (lf 15033172020) (lf 35737953542185))) (node (node (lf 270353) (lf 13758963909) (lf 70927023743041) (lf 270353)) (node (lf 14966841503) (lf 8120885333) (lf 3440955) (lf 14966841503)) (node (lf 12684992683) (lf 1153045214564843680) (lf 14362001415) (lf 12684992683)) (node (lf 103916399583387) (lf 140203773485263) (lf 109963645616186) (lf 103916399583387))) (node (node (lf 83418980732527781374738436) (lf 129207314784459) (lf 3162371) (lf 83418980732527781374738436)) (node (lf 11476983971) (lf 51133398278171) (lf 3391851) (lf 11476983971)) (node (lf 16040452263) (lf 66528037642313) (lf 1187960) (lf 16040452263)) (node (lf 68723839311925) (lf 974931) (lf 12885917760) (lf 68723839311925)))) (node (node (node (lf 1122437) (lf 69823216672799) (lf 8255266875) (lf 128657222615126)) (node (lf 120409073868947) (lf 13893198023) (lf 3277077) (lf 120409073868947)) (node (lf 6715398561535624495238) (lf 123160135041180) (lf 3391869) (lf 6715398561535624495238)) (node (lf 105015642742935) (lf 129758144315562) (lf 117659019165736) (lf 105015642742935))) (node (node (lf 1679533) (lf 96718788228421268288241696) (lf 140203773386943) (lf 15704457322)) (node (lf 2080595991) (lf 12544200348022960848916) (lf 3195179) (lf 2080595991)) (node (lf 102816082649251) (lf 122610245099679) (lf 14362001413) (lf 102816082649251)) (node (lf 66524279119913) (lf 69826572574767) (lf 102266795671606) (lf 66524279119913))) (node (node (lf 1450129) (lf 118211393151171) (lf 70926889525345) (lf 1450129)) (node (lf 53330676293657) (lf 8120885273) (lf 3408193) (lf 53330676293657)) (node (lf 1433647) (lf 1594332548849745954) (lf 983047) (lf 1433647)) (node (lf 855787295844155546) (lf 9372026984762365821102) (lf 128655343566906) (lf 855787295844155546))) (node (node (lf 47832447049751) (lf 129207314768067) (lf 3449251) (lf 47832447049751)) (node (lf 29140078370853) (lf 122060556427466) (lf 3342703) (lf 29140078370853)) (node (lf 132503030849705) (lf 1974505) (lf 12482723864) (lf 132503030849705)) (node (lf 106115557187757) (lf 13651140118577370775602) (lf 123158724870216) (lf 106115557187757))))) (node (node (node (node (lf 1335429) (lf 35738356244535) (lf 8523800631) (lf 139651399532616)) (node (lf 2214797333) (lf 7315628109) (lf 3195149) (lf 2214797333)) (node (lf 1368103) (lf 68725987057755) (lf 3424627) (lf 1368103)) (node (lf 3959857203) (lf 16175145161) (lf 14630469656) (lf 3959857203))) (node (node (lf 1122439) (lf 140200686117039) (lf 14020088513050138345532) (lf 128657491050586)) (node (lf 6241361947) (lf 16040845519) (lf 3277083) (lf 6241361947)) (node (lf 89464347826477860678565896) (lf 69825364418639) (lf 3359103) (lf 89464347826477860678565896)) (node (lf 35737953558581) (lf 68726792478765) (lf 139649252048936) (lf 35737953558581))) (node (node (lf 1433735) (lf 9445602264933595545776) (lf 140203706269886) (lf 139654083887216)) (node (lf 10805829783) (lf 14899929286) (lf 3424565) (lf 10805829783)) (node (lf 3020251173) (lf 8265145767599913156766) (lf 1089656) (lf 3020251173)) (node (lf 66524279021593) (lf 16175194319) (lf 123157516910646) (lf 66524279021593))) (node (node (lf 5570256915) (lf 4899512329) (lf 70926620958785) (lf 5570256915)) (node (lf 2617548835) (lf 8120868889) (lf 3424599) (lf 2617548835)) (node (lf 7449468967) (lf 16040648871) (lf 688145) (lf 7449468967)) (node (lf 68723839311931) (lf 111225898279994892218925104) (lf 109964048269376) (lf 68723839311931)))) (node (node (node (lf 1597575) (lf 69823350956087) (lf 8389615723) (lf 15704342612)) (node (lf 50031738707987) (lf 15906611405) (lf 3326221) (lf 50031738707987)) (node (lf 11342766243) (lf 68725987057749) (lf 3424633) (lf 11342766243)) (node (lf 11363464596172608782356) (lf 59930565173291) (lf 1015832) (lf 11363464596172608782356))) (node (node (lf 756683911430455428) (lf 140200551866551) (lf 69826438225983) (lf 139652607492186)) (node (lf 10805813403) (lf 8855378520966094717072) (lf 3309861) (lf 10805813403)) (node (lf 1400875) (lf 123710025162959) (lf 3539327) (lf 1400875)) (node (lf 35737953558553) (lf 16175177963) (lf 13422362676) (lf 35737953558553))) (node (node (lf 1695919) (lf 111063963566275) (lf 70927023841377) (lf 1695919)) (node (lf 14966579355) (lf 122060220711062) (lf 3424567) (lf 14966579355)) (node (lf 7315234853) (lf 1013431976714698912) (lf 12214919222) (lf 7315234853)) (node (lf 94905178124558541550665770) (lf 17114718443) (lf 12214829110) (lf 94905178124558541550665770))) (node (node (lf 29139004497941) (lf 58829979607107) (lf 141303419248833) (lf 29139004497941)) (node (lf 3422871587) (lf 12691900407449786056728) (lf 3318163) (lf 3422871587)) (node (lf 12819226795) (lf 15570878630) (lf 15033573472) (lf 12819226795)) (node (lf 68723570860077) (lf 9445818463007429755056) (lf 123158187999296) (lf 68723570860077)))) (node (node (node (lf 873787397950718084) (lf 69823216705583) (lf 8523833435) (lf 17046683732)) (node (lf 102815008776339) (lf 7449747535) (lf 3260687) (lf 102815008776339)) (node (lf 11745419427) (lf 123709890977997) (lf 3187075) (lf 11745419427)) (node (lf 1499191) (lf 131407546245323) (lf 105564391079976) (lf 1499191))) (node (node (lf 1679505) (lf 140200551833759) (lf 141304358887647) (lf 15033401440)) (node (lf 14832607389) (lf 6107586579) (lf 3408169) (lf 14832607389)) (node (lf 10994736874783114616866) (lf 140202833862815) (lf 13422362629) (lf 10994736874783114616866)) (node (lf 35737953542169) (lf 1957999) (lf 983092) (lf 35737953542169))) (node (node (lf 401425) (lf 118210990497987) (lf 70926889590897) (lf 401425)) (node (lf 8191210140627843104918) (lf 5839167513) (lf 3522875) (lf 8191210140627843104918)) (node (lf 15906218155) (lf 1153045214430625952) (lf 14362402902) (lf 15906218155)) (node (lf 105015911211163) (lf 140203773485231) (lf 12482936890) (lf 105015911211163))) (node (node (lf 1237015) (lf 120410416439491) (lf 3219847) (lf 1237015)) (node (lf 93469629776035) (lf 51133398212635) (lf 3457387) (lf 93469629776035)) (node (lf 16040583343) (lf 66528037642281) (lf 11274616856) (lf 16040583343)) (node (lf 68723839311901) (lf 974899) (lf 139650862661696) (lf 68723839311901)))) (node (node (node (lf 1351813) (lf 140200686117051) (lf 8255135803) (lf 131955757547606)) (node (lf 837756402579759250) (lf 14966972619) (lf 3227927) (lf 837756402579759250)) (node (lf 1384489) (lf 1826911) (lf 3416479) (lf 1384489)) (node (lf 104465954168998) (lf 130857655943338) (lf 123156577386536) (lf 104465954168998))) (node (node (lf 918828892453732484) (lf 96718788228421268019740704) (lf 140754603065566) (lf 15704490090)) (node (lf 4228112411) (lf 1761367) (lf 3244331) (lf 4228112411)) (node (lf 129205167055019) (lf 140202699612367) (lf 14362386518) (lf 129205167055019)) (node (lf 66524279119897) (lf 13503584176538449985582) (lf 105565330604086) (lf 66524279119897))) (node (node (lf 1712273) (lf 13893165251) (lf 70926889525313) (lf 1712273)) (node (lf 87046200935750735069642768) (lf 8120967253) (lf 3440961) (lf 87046200935750735069642768)) (node (lf 3288719399) (lf 1941737) (lf 1106040) (lf 3288719399)) (node (lf 103366643761306) (lf 1974385) (lf 131953878499386) (lf 103366643761306))) (node (node (lf 84023517438318590189256710) (lf 981897982156300482) (lf 3482023) (lf 84023517438318590189256710)) (node (lf 10773096719422698307588) (lf 122060556427418) (lf 3408241) (lf 10773096719422698307588)) (node (lf 132504104607917) (lf 1908937) (lf 12885426200) (lf 132504104607917)) (node (lf 106115557187741) (lf 8523817079) (lf 128656283091016) (lf 106115557187741))))))
set_option maxRecDepth 524288 in
private def p2314785 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x81c2e845fd837a17760dd858c893f022417f40238336059c24f80228bb70b7c2c645bf830e07ac039818e8b2f12b407f455f883219322abc00f001600aa251c4a3097604dc0e980610125153e0de80fd830e03f22a6c61505c2163a29fc6130a6b0b842c642b7856e000a1acc359056a123a294c67908150ba6174860483d305ec11d40fd83d203f40c64127824e0494073810c838305ec0e0451f8032006c0c841b582f606d411d44f38432085c2434475811e11d2098c48909e604c41c8449f893e125228cc3cf0c39145e28b81c30372164a28bc597037a16b2288c18b033114261a18345001d141e0a086b281ef05c40ba80f6822f045c1b845058826103c2ee44fb8822103c31344f1841608542df44eb882610342f244e989d20ba4176858889d317f4175858089c7104420985da89b300b4015837082a703cc0a944d7840e06b411d41578732055c1cf41c181ba0704120415382a6007a265c4cb0475005e29f801689a714d426c405d8a8e135a028c53109a5009e0b5805c803b00740134031803a00c2007c00f00a1003600680508017002c02840178aae005a26cc54f002d135e2af801689a7153400b4047808e005a022c045002d00b60168016805700ac00b40498092005a014c029002d00ce26c8032808713ec02142ad89f60ab2001c509000512f628484e8895b1424256449f8a12127a24dc509093512ee28c84bc86bb145c1ae44b18a2e12ea24bc51709610ff628883fc891f147c282448b8a3e134a244c52909d511e627184d687fb141c1fe435d89e20d72021c497008500ce2478032855f122401942ad891600ca001c479000504c620e813082170ffc33640df805a1ab203fc02d0cd1008e011807e80ab015406f4075803201d207fc01b01fd0096012810a821b00940864151881a18c202ec05d02a1099601682648307017c156402f80be0aba013c027005d00c60138030823b00b431c408580520212082c02b0239007e00f810482a305440c146d3807a080a368c26306e11b3e13d83988a0709ec1e8839889ef140c27b46cd831a131e28884c689eb147c27a46cb85da17e2364c61305d6160a363c0cf03b51246248804282d30cc4221416782d2059c0cc406f80de07ec0c746c5815a063a277c6c50bf1123601984ef09191b1617685828d87103c360c3a308451afe183860a8d7b03d40ec46bb88220c1c21046b98676111a35bc60905ba160a35ac3e30846147427f46b383c20764058866a8d6304540cf465d8cba10cc10585be8d5f04640d146ad845a18e2121c2450486067a355c2070331141628283fc8d0f00ac34346a9879a08c422046a7846e110a352c187030a16f2248c51709211a8e0c3818c87cf05ec1f344e58a221392350c3cf087d19e633c84308d3f07d421245018a06140224ac49500851386009809d09c11a7620981ed084912e620984b88d0b1a142184699882a1a622b6c1990a5a133e28884ce806f0b9c2b140358ada00dc01a831d06520c6a2b6c5690ada0b5c2b1469b82f60f8a34cc3b908611a5e08c83708d2b04641b744e185020c02240c48109c11a4e103819a890f121c0214485830a066a137c485006509b60fa845b084904d6038818e826304c409a82fb05f2022c047826f04da11d212cc25906d11a46083836a8d0b149c28d44e7880e083c21a44998a22139a14ac2950d0911ee021847b09311a3e0f681d08cab1954263468d822a0daa345c22f03b51a2612d83688d0f05cc0284685852e10c2262c51f0989143e19482c88997132c29484da88fb11f428744a18a2e128214cc435053210ca251c51909451a0e12281da8973079c212447f88fe12e2340c3c5088119fe212867d8a1a147628f851c8ceb19d425c467b876e0daa264c481099119e628585278a52149a33bc33b059d19d62818512896b142425a44d1839e120e24184d08ce7096c1b7456f8ade1312338c18703da0632336c44b081518e615286388cd30f6c15280508ccb05041cf466387fe10ca279c52909e518e60bb80508c6307d422884228927124c318840f0c6d16d61ec843e8adf147c28645598b1201c42da454184660d1422344938c6e124c331813f028204ec2b785590a82103420886390c4a09f413d8275002e014401f8665013a08cc05b81da8ccb124c331813f028215bc2ac8541081a104431c862504fa199400b8667813a0bfa03dc07b0335124e33386690cc604fc09d856f0ab2150431b84110c4a026c04a8665092600fc17e828f073119a633483010cd919a6331813f0cda15bc2ac86670ccb0d0419f80508cc715642b786650c7219a4249839f0cc618dc208862504f60144337c23103c119a633286390cc608cc0f046638ade15642a08669016219b404d86630cd70e6c1cf815b051600fa334c56f0ab219b404d81d90cd20e7c13d863700a21034335466d8c4a104431b46638c6e1034331466b846218e2334c0cd0ade15640bb805107aa199e31c8665881a18da331c63909270f5c1ea8050890f124c23bc03308ee121a23ac003006611d428b84848cc30664285865f8a52132a32ec407042a10ca32dc1f50845196612d82c68caf124c021465588fa1482329c2e70b11194608a836e85b70b6c30d82e90bf50b6e16c82db0bf90b46168864f8c9e182416c860c8c9f0b7c16a861a85a3184c31082d10c69) (ReplayFast.packedGroup 6 0x19421cec14107390ade23d84fc83e3108421283a903e209ba147c28f016e00fa15ac2b5056d0f0611484428263106c09843b18aca0034005800f09a505862198299000e058432b43ad8896116c2fb4033806613e41d640518ac60034007800b00a10eae0c281a70331001600286ee81c700140714125800a04921c3c0050aad0d5e0028506808f00140234045800a0112014c00500510126002804880570014015402d800a00b2193c0050d6500fe002803e864b001433542f3800a1362172c083034109561e9825485870f3c2204179819602120b2c083034502ee117844080130f5419f8446800f02e405d8434800b001c002800902f201720afc17b03ea1ad2077c16502bd039e07780e70319057e0af823a83e70c242088424829707cc0c6814b047509b6187840d04d90ac609f866e84d707d4228823a843b195421141f9880e08740cd80c3086907de0fc83aa82f307dc29d416782f2059c1f14255827e0e6a0fbc2e700a105fe0bd84d680f7102403d412587660ec401f410d83b605540f040d983ee0364120410b845e0762078c34307b2111a071c00d001e00a200ec0f10216163400e803585c6160200ec20b0afe03ac26a805f08de00d4298801d01c5042e07880eb0416017c26a82e70a8e15d42f9801d01c603f6172860281f70f041b540f181e2082c2f440f181d6017c26a846f006a14ec2c1801d01e2038e237803508320aac1c3826b06c209541f583ef076e05fc01f80e306ae0d54181831f0d0a1a72078c6cb0c2503ae30a864901cb0b9c2c7405f8042017a060c56f031d01960748147026d017e2d180598b360b9c2bb405381d603fa010c6e109aa008403280590bba039403280590ae615742a281ed0832061c0298323064a0304290851b098e120c293867101fa073c02f843301f612ea060c325064607b420c81870d3a07bc179830b061a074423b84790cae14bc02f405380ca01642b9855d0a8a014c28d80c10c25014e03280590ae615742a281ed0832061c1a584d10182130c02940c183da10640c384830a4e074402f8299018216fa072c06500b215cc2ae854503da10640c380f10986132424185250d3a108c0f783a90746039431583230945039618182150b9a085c2b9855d0a8e151418f84190c260c4c259826f064e12c4310850f058e0bf417f8081049a022401481d301ca04da078c05903da061c086405983da10640c381bd06ee1b8c28685130a161474262848b0a02149c34e842303de1b740c6805f03d60e841d483a301f601640e78571086501660f5818703da1b7420c842f00b209bc27684b105e6194a032c643037a0c7c03284c90a2a042c1bd86010dce196430f406583da061c378861080431b840f68419030e13541ae8021086a14b429584c7093211f428e848b0dba1a7421181ef039e074418183a9074602240538125037a15cc13784a10c260c24315806505fe0ca431082b107fa03c41614125814e061c0f686dd0ce21b8c07d857304de12c430981370612010431c40218bfa07b40c381250042043630980538db61632010c217042a086420c86e30a16149c218869900420434029435d8c86092e30882e70b1500861dd80fd030e147c10b821503da10641bb86e30a1a144c28e847f0d3a108c0f583a907c20abc27984b50042049a078c24b01e20d72259c313062213ca251c30b061a13ca086c5730ace1b8c184867c80a719c407d80fd0ae6014c371810d0a1a128c259467588f21492251c18703da063c28e848b0d3a07ac251412583da10640c384c30992120c29385250a2a10d421886990d3a108c0f786e3076e0eec31e83a1075215142ae857309e6029c35f4057873a0e6c1e8827e80a7014c02b857306ee1b8c33a8124811f023c04580748de31b6c2c54135836e04d2370c6e10b491bbe199832f0aad1bb616a859a80b3016402b83e48dcb17e4173858080bf106410b805b877a10ca01ac6e500b6017c01a83568dd71804176858a8dcb016c02f83548dc31b84302864905da163a370c6e50dc11ba616a85e88dcf0b5430846e58c92163c18f82dd0cb2188a370c6e10a5a11f43248645037a1b8e1bb840a8dc3106421883b70c92163c16e86c50c4507be0f783ab8756108a0e3c1c70af11b5e36b80548cdb03c433646df898e063a276c48d098207b40c384ec8977195c1dc84ba8db706ec09a46558caa063a276c67109da1b6a36ec0190036064a2b8c12f076e0ef409b84c1091a0e6c2b846db83a603ec09b41e5841606d60f281b48a7f14fc31a467d8cfa1a7236cc4b1026d1b5e02184a883d7061c0f546c586fe1a220f5c1eb0d8919a61438476897712ec09b42df85be170a2edc5db05c219a235fc1d30cf304bc1cd45db8bb6160a29ac1ef084605240e740dd83ce037411e40bd861e1afa032c0bd00ca024a276c0bf0c71135629a86790c1913460c381ed0d3a108c14384d1062a029c05681d1031e131c26a4315862a0ab427646d58b2e0aba364c00d00b913460c384d08d5b06fc2bb46798a6a1b22336c38f026d19a617586128c73061c07e818f055a018425380928a6b14d431c45bf830e07b40218491094e16fc34e842306220c4c13784d181fa052426884c28b7f061c290851b098e120c2df81d08a6b0b7c29a45bf830e16fc0c7806d0125194e09b81d28c73194c31a46318bee)) (q (ReplayFast.packedGroup 6 0xb1a231c5c90746172a04fc01304fa027a229c319007d11462eb861700be16c2169c2d30c05113617382d50b0910e621c843d8aea190c22f85f2887317d432484650c890b362d186430b6e0b342f9409f860202cc066809e81cf06c4205402581ce00921f9c5e10c960fcc2d144038806193432484530c8910de32083a30c8d10760278238882b17440d585ba880b021c202864a8807100c325844d0c8510162028620881314142f1841d0c7d100e22585088803021c20385cc875b08c4119800c87230e441d643ff8bc2175c173857c82df05dc0b7839a87e700842db43ad875a19321d8c1870d1d0eb620684150c7d0e46206840f0c810bb604385cd0812188216dc0d10196078212cc03b007a0802043c08708060672112c3ad0be61144325419d833a170a10ec3cf088d07a608785dc820b0da41b8838102090676173857a8227044c3284161811611d20afc465038607a2054c5c105c6170a043c40107fe067404383c50152057c220846905a1057e1e28235046e005c151815d86fa0da2098c46b088102a60ce83ff010e0f142238235046e10fc23481d705b5021e112813108020bb40ce859d0c3e0ddc1ff81610b6606f42aa856b07ee0fc41a5839107620cd400b815d023608d4220846d0c4617ac0fa817b04b2196c0af821d0a461494280848107ce08ec12082970152021c05c86d684b30e841d1861d09a60e641b5824d04b10ec61fb83f1087e111c090846d040a176431185eb036a07b426e851d0916196c36081cf074219e430e4391846e0cdc223413188020bb40ce859d0c3e0ddc2d983ff07e20edc1ec83db0a32005c11b81310886089423686230bd60b361d1815e844b0674327413187fe10040ce83db07b2005c11b8519076e058418f8341066e033c30c861b0262188a0aac0cf03c215c40aa8144826315542b5853d07ea0fcc1f883a3060e1aec291851b09ee04c41c885d9025e07820b0c44902c20f641ed83c5002e187c11b846308860cdc30d41618892110421f8235044a08dc0b08335002d06761ff84030231052e2cf83770c65046608c83450686052c21d843705e6045e08d81a30b7e0b1408b414b82320d0c1a2814b088208d4179414b82320d0c1ed843d076104660a581190599052e00884df029608d411b818c8297137c22383670aad046608c84470c5e1abc31c82ce823308d411b8439023206341798049029606741b842cd888610fc11b862f023a0b322d7c67503a10bb61ff85fb05da100430442ed822a0594329811502ca16fc11a818d06e208d40c6862f087a0b3a12ec5af05da15e20a5c00f04ba052a2fdc4010bf60e141738584870b04541c245fb880217f417185fa8bfb0ffc2fe811502ca194e08c83db0ca30e041b5463984c200b2317c083029917f608a83ff02ca16fc11a818d07c116fe0b281a30aae05342df8028806b0b9c01a4165846e05922fbc37306d517761c0836e8b7f09841b843ff87fe14b630b82e70b21142622b864689bf020416744ad87a60f44071449f895a0aba24bc34501060d9c167418d84c2098c005802c8233046400683d90da1005e007800b001a005a0b0c5eb08ce186a0a8c4b903a20c0c24f414d87b20f6c071414b8a120b3a090c22f088d03be17f82fd012a09d401f402583ea03bc11d818d02960484012849701fd02ae0fa8451081a137c290852d04d608f40a8869f029a0584055866886a3081c1a8428f86e20dac12cc37f04c907fe1ed844083fb07fc0fe803e83af0dfc12c414383ae050a01bc037051d001601b8004824b00dc0924357806e0d5a006c0370019002e01b800a801f00dc0074509806e142206fc03701bd01fe01b807e806300dc018411d806e047201fc037007d0c9601b8324870f00dc1c3800b001e0034016836c86ab00dc00786c886a306c42df428d86a20d54146802e8b7f117c20180ed081516a6180867705fa160605984f288bb117422b84590c65117631a845d0c8515d622b845b0be115c606a86c68adf15a432684110c5d15a620684170c591596322840d0c8d050e0b781428ac70a74126827e870b0e1433945578102068a080c10101ed151e00980848a770f6c22344f3819613ca29ac4c306fa0daa255c0d1059106ce0d985a8892f125c25543ef838a15e2076c5150902142c32f850d0916147420981e7031612e421881ef0a2207440e78287014e0e8c13780ef01da1b621c5c38b07dd05660ac81d88a6316ac0c585a88a5f0a24140450781a208e227ec30105fa02cc04f44f980720c72279c069013d136601b844309b210fa276c1af040e0372071c0370016038a05ec0bd0c1a0c243124327806e04fc19344d981a204720bac175070f00dc1c343b1806e0d14284800d00160ec401580290345008608f8020803b047c00e415f88be057a26bc4130a69037623080dc8833106432e417f88be05fa0f7c41303dd0d6620d83588933104c24c44d3879e0dc2268c1490cd9096612c82f2899300dc1ec807f09860dba0bcc06902f10bce01b800b001e003417944c3806e1a1a1c3c00d070d12ee0838510896708bc0cf44a380e206a40c7417f83ce05fa01bc0370ad112660f684228907041c33d43bf82820e6a15bc2b7077d11fe1dd83e488f70c4c2124479844a110a21ac071032900de01b85748863104c0f3842287fb09f417e43e18702) (q (ReplayFast.packedGroup 6 0x147404c405d8076097c014846d06560f64223841d00fe017404e83b4825b01fc310807f0c260dfc169409980fe00a423685f30c7a19242348643081e16da01dc07f007600a4195835501320544096816882a301fc310803b06aa026411b857d0bc2173420486490c7a00a4195843f07820f142f98643087a079c1d184230a42133c0b74099807601fc1aa863d00520cac224846908da190c2f98649074614640a8812d0112032c04c809b0cee178431c85af0d5e17320b7c1af0b1901fe0b7833f02de00ec014832b089a05a4096807e83fb08bc221416f889a00ec0fe8151005211b4195816f00fe032c287423f8bce0b8c2f441fd889a00a4195803b02a2026c0b9807e838700a41958447040a178c12b85a5038611d428a8481036a16e20b9c26308c904260bd81090dae08fa0a8c02906560e4c163403b82e607f401d4077810e00a42ef85f10b96062c0d88151099a1a4c03b850e82a3177c291851d0916054201dc04f00520cac2c2803b0a1d0546014832b0bbe17c40a885ca849b0b8c30241fd80520cac32a41738052012c027832b0caa0f6c29d817303f908de1a086a6805300a422484d8805300a429f4165892e05920b7c04d04c609dc13885a880530b4419d82c70052098c1684029867605bc168802900fe12ac10e4119832e0462096c0d1019a0e4c33b402985a20cec014824c80ff002c265402985a20cec0b784e100521ae4140807f013614bc17f801509f204b2014c233075a003c014407f81c601fc33b41f1812603a40e941ef83de0c440f8409f843a0f3c04f828e82af08741e7823705e5050e10e83cf046610fc179827b0c32055c0a142c98126074a140c44708860f142394257822a1942100c37506ee1662087c10f054907f60fe828e82df0cec0b782270a7505be19d8201046a05bc2f986130c6a1924187833b040208c42f084b90a4a12042e684ed0b1908062218447079a11ca0b7c33b04020f5c12b82d10d7205bc21f4151831605420b7c39507d205ba12bc33b05010806100804f06760934168415183ce0542126c4e908ca0b2412b803a84030cec32a41fd80260dc412684fc82b7091c12481fd02b602d410043958096013c2de821c87270e4c18041b38a1206cc2bc4393853a0934297433b86760b4218ec39307290a8618e835484ef0cec02782630542137c13b439387f20e4a140c3db0a7610fc11384728307060c1f6403b8b020a04297803b09e50a861ec861c84ef13f413b82a10ba516d60bc81a283bb07d40ee433f867e16d20ffc22703fd0ed632983b50601199e1da824d02e919761e9839e8cab08c429d425f87b2097c1b4465385460a9c1b4410d821a0782270c09d09c2199a31dc03b0da5186613d83d10cc90a86150829d0d2d138630c84e08b7b05d4261811d06d500ae015802d06dd132e007800d0051128e0bd84ca82eb0dbc0ba8368876b0a8414e8368854b0dac152836e847b0ed431d4159830a128a077c15901dd001e003823c83bb06140d3863282fb01c40c94029805a00a4167412d809a012c04d80450b7a051414481dc822305f4088812c8c9b020c071452f860214bc17f4485834e121231dc15b040515b62b684328c67195421243b5807600e41da414382860e7a086c10d028907060fa81c08afb0d0421dc23308850c76119831c856310ec04e82b0863b026c2be804b06820c7413e85bc88770f5c09f843b04fa0e7a2afc4130abd07c60f781f0881f117c2074117846a045a0aac0d502a9079622a81e483e3104c0f844cb834e132a2b8c0870ae1161613082c6881f103c2c240c1810e030208bc3db022d0556025815481cf021c07345a9867616a223ac0870dc510ee1eb843a87830cdc1e043fd830e11d204fc09f07f90ec620983b08817021c20544f1839a13c201bc15b006d04de03081368c3b107422341af831606bc30e46318dbe02aa265c4cb075518be31d84570c7d187e287858185fa16041804229844e08a41aa45af8316104c0f38431040e16ba20ec04d08391876103807a88f311b423c43c188da0f020afc1f502bd186e1ea86ce82af09ec0ab431d84660c74022461985120c022cec4130b3917f60f384130a3a122c21881cf074219e22fdc23508811366168846506761364164443b84620d5c02341438876050c18045eb813a01222e9c0490501172613e815688f707ec23d44ef806a13ba2dfc5d505c6175a188c313062209ba2cec1ed030e073a0e3c1bd038d114e2ce864a863b0274333810d03b60c040ac80b705120c721aac00b06a9056618b8452803f056400f427784ee003a27cc03d09f1121e1d384868b7b003c04d83008b7717cc0fa85b689e313c429841dd83fa07722d9c6110b3f0b5430f459d8b9a083c2f9458583ea1b022bec14103c1067e08d819e8af7175c16a85d88ae3102c0e185708aeb185416a86228ae31bb42ce45558dd217aa034c069005114c631885e48a53073c05f80928a33113416bc6210c260b5c2c6444d889a1ada09bc1d303a2058c09b4475882611d2076c5670a72175c30885c30bd2146407645238be2081c2e545198a32170a060c0c10815146610385e88a1306ac0df857a8a0b021c29444f78ba6083c2de447583da074a235c6a50a61119e08d81a288b7116c31b864908ce17d222dc45b0be6118431a445b88b2116c2f744658676) (ReplayFast.packedGroup 6 0x14740f681ff000601a60df858a8007002401681ed0a3a07fc3148543010e015c23682a509ea122c2628413030e19c40c7812f084e0c2c1868003055e153c0a385a1039e074c10282f7063a0edc0898068800700b400486290a86156c0c383590916104c139848f06b6000c035858a825f021c01681ed0a3a07fc2a1855b001218a40c382a508260e94097848f05661842099c08d084904c60db858c825f104c1ad83a702c1027e123825902b502360048078805b0f1402b8469039a084c016808b888210fc11381c2805b1a0421f802d01aa14d202bc057098a18d40f68187025e063c2ac860c80af14740f684130012027c13c8307084e11642a2855d08b6117422482a50916015c31e83a505960a4409882050b3a0ec4099808b011a121a098c3cb02610b2e114868080af14740f684130012027c13c8307084e0e8422c845b08ba015c1e18130856b01c42c642798c561164312409f8012147420981ed013e10920b0c48b06b20e3c0b0427385ea0ad407483fc825f06fc2c4405789160f0c1cc8009040a08a42ce827904e604bc02b416182c2074a163c14f093e014a11ac65304690ac6020809285570c3c227869c854b159c2b982e70ac106d60da842085430024146c52d0c950a2e12a800a850306fc2c8427f802a015a13bc6270612183a066c0cd002109c6027804b00ee19520acc1ed02b107fe22b86c2821311b40ff8108826f01d4000813684c3105c1dd83230a09040612d865906fe040212fc43f088208c40b9424d838610ec005423f861a0aba064c04d0191084e21f85fb0385001e109800682e70d0c0b9422388de0604155838a840f11a435481c3087d001634b820701020db408d800484430884111800a80d3070c22240138026032c008401380d2032c00941ab835606140fc400f841e003a0d6c1f503e5047612d811c834f178c11f800909c505fe1de8211086504260e1844281db06b4084405d834e0172014c02901d90036203800c8143101c2b64097836e05fa00bc097002d02060408016813b027400b401380260282008c011014102160088084817b02f42f641c5838a163a057c0b5015e05a203fc38100fe00aa11fc55f09d6178a0f4c1e9020908e632284110aca0024314405d80ba0eaa11bc0ab03ea1b3211ac0d50b7908360438642840f09841b441e789f6079c31f40c981920a320f2c4dd03c9079e20d862c83bf1ab42c941d780be16520e1c335066e002a063c0c9018e068a0dac52108fa102a0d7c3d10da1062e1cd839f051609fa0bfc1f5086905ce1a2800a82df0f6400541698282077a08ec2c7065e0b2c08e82c682bf031c1a7415786660dfc329817481fb13bc2c680fd0c25038e145856301c505461e883d30015050e1b582a507b903ee1dc864281c70e5c1b44099822a0e0c07d40798c260c24315405187920f1c0054005800a0b3a024c46d03fd011e2f482e70afd011603c820d033500b620e8441054e110a00bc049008e0114005400f810e06e4055400d841e069c0c2809880170034005800f005a038c1658355002e0b74028412d816e0c6a08ec2c501a605d2080c65302ea034c165402b87c2098408a8381054a095c2ab802b0d5e0404326410f8cfe102a077c53109e213da05ec5f5061217a2054c41909ee10ca04fc0bd0c5a18dc1828614813307d4318407f8d1a0f84111811c80ef0d1c004834880bb133c055403b85be171a014c5e908be1842004c03b0012017403f85e100520f54324832b009e10fc224846d0be602a42928481088e013411c84690c86081412b809880bb00ec014832b0d4200a401d832b00ee027c014805d08da00ec195821d0a0e143c004802900ba178423685f30c92173401d84490316081c1e785fd099a05bc310409f80121734004802900ba178423685f30c9211a4321803b0892062c10383d70bfa13740bf85a30656111c02584c30ca10176004803b05620a82004c029065600ec350803b005211a402e827b00fe027c2d9803b00ba09ec03f8029013e11b40048554813f00a4195861e801300ec014805d013e11b42248008815310c41d0861a8013013c03f804d07aa002411c82050a06095c0eb83a1040215c428685150a3a1204218859502be16aa04fc02908da013c03f804d001208e422485f500fe0f540e1407f84f60f54014832b0cca03bc18085c90bd50176014803b0656017403bc21d046a055a02ec03b089200a4234846d00ba01fc2ef86450c22104c03b859e80ff00ec014832b00fe1964054802908da01741958659047e00a41958659013e062c2df409f8362027c014832b043a08141e78449010e043c2fe84cd0a1a1aac07381070bed043e014832b0cb216fa04fc02906561964126861480ff01fc2e282d50b8501fe014803b089211b402e85750aaa01fc0c5857a80ff06c4014832b043a08141e7808700fe0b5429e856b0bb217f41a884cd06e61a44288407f836200a4195821d040a0f3c04385d70bfa027c26684ba80bb00a419582b1028500ee01d833f00ba05cc01d405d80fe18f4014864908d2190c1d1846d0be6112401d832b07b2111c102805d045e17842188525090202641ec82568133168c0da85b680bb00ec1ec807f0b9a0bb4096805d021e0dac0838099030a16da04cc07f005211b42f985cd0b4606b4195803b07b2111c1028199099a)))) (q (q (ReplayFast.packedGroup 6 0xf040b7808a80e3070c239404582ce0114038405787ca0f8c0a7828500ad03460b9864e817f0b9c2c340bd86fe08d405e84c901a2146412d82ce817b0dfc344851881730dfc12d808301020944333824e8157034c0af408d8846109c0468224814f08ec05c8240814b083c02e409f822e05ca030c061014a024204cc01703b5024e1178356811f012c119810c811302c4009405b8436016a02ec40700b9007e0a9801e80ef013c025807680f3013c1ed828e80c708bc2da868a80a703ec31e402d80c6014a007c02d054a003a02ec02d054a017203ac2a5005a08da038c2a5005a0ada006c02d054a0032037c2a5005a03b2035c2a5005a02aa034c2a506a1008e01682a50045019e01682a50cad019601682a50929018e152802d0921010e01682a50085015e152847680a70a941374041873a0a2413f4033873e0a7c0c540218042069a018c32f0666002a016c5530a960b9c2ae402984b61b141bf83d906de125c0ba402189c6107c316401d88d2081c35483cb0499000e04184ac8003000c000864b0502000c00084c503da061c0c7859100e2185a000c0010062147420981ed000600841128425098a176c28b84d5003a00ca000c0310a3a104c0f680030042089421284c5023e000408481ea800300c4043851d000600841128499082607b421282870082053c00d82a50916061c15684a700a608641058551005200b400081f080a70104245859d01d200b2018c02103da17cc26281870b1a04d4309402d8082147424c814f082607b42128287054a006c36a40218082006c0168003054a131428e841303da061c018820d0806190c2ad858b004212642128029037e0b9c037814f050e0bac18a403189aa07b40c380570062163426286db0c2500c602b858d06fa014c0e685a3006217340d48062806311bc0e4803080c707b40c38057098a1634032818e80af0df4029834b098a147420981ed039a112c212801d00ae00ce0f5803280af11bc0d285090062077a019c0870826061c1528041003614740f6842509320a1c163848f029e0d2c262818f05720c542a98028803b010428e844b0932053c20981ed084a0a1c043801b005a0a9424584c5030e00740de83b1031e07ac01980630572015a014c0410a3a12640a7841303da1094143801b054a00a411f405386fa0aa4237851d082607b4029844b093210941d0830307d60a9c1a64053808203e426281ed030e163430980710db605640c785a30b9a06940c081150251010600184c503da061c35181930082014c033405785ea0c52018c1810442092404f80e10446002c018811080a706fc2258590808313140c381ed03260064351802d054a122c28e84130932109414380ad00ae01041568033094e12740348087037e123c1c781cf03a602fc0308053012501a60c381ed098a064c033c58d00cb01c430940638a3a12642458413030e123c00e838f0b390106262818703da064c28e8413084a0aec26281ed0d4601040df858280831634020851d09320e9c31e81870916135c001864b042a173426281ed0d4606ec04c85a280af13140c381ed032614742098425015a126435182a509160ae403180650292135c0e980bf05ea024c252849b00ad019603182b9015a0a1c00c82ad093a015e03a81bf0c25014e0f98074808300b40f684c50d4601a4321402d8a3a104c0f6800307be100c21283030d860a9424584c5030e00b402b85450c9618ac30982ab03de18d42588041080a0ca417f858d011204cc0be40418a3a0a9402b854500060f7c201861303de12c4250841308f6192c01681ed084a126424584c5030e00840328193057201b4020848f00a6074202bc02d0a3a000c1ef8403082607dc0f686c3084a122c043805700d6185c0108065014e0ff409980e90b2e12fa032c01b0a3a000c1ef84030932104c0f68425050e07dc36182a50916061c156848d058e129c25784c1091e03fc099806700c901ae02b801b010e147400183df0806126420981ed084a0a1c0fb86c3054a122c262818708f607bc24684a1096212bc0998041031e06f407f800100cb03a429440418a3a104c23d81ed084a12642458187057201b42478093017e010202bc0870a3a104c0f6800307be100c2128499050e07dc36182a5091613140c386a3032606940de81bf003202b40ef82ad091a129c24e84c1026e0ae4036848f0082081402986b10829014e10b821909a20b22020c59d07620ac4268402d8a3a104c0f6800307be100c2128499050e07dc36182a5091613140c382f103e60c3403c86170a72154c156848d055e021c24e84c1004200a43518193037e04da014c51d082607b4212830d09320a1c152848b030e09cc0354003854a122c262851d082607b40c381cd001200b40018439093210941438057010e042428f8671031e07ac0a782ad091a129c24e84af098202f40a381ff02660184020809303e60bd4047848f025e014c3048475023200a2020c041041201942ce41478c5207cc3084133882607b40c381d107fa058c032412f85ba015a084c1b9037e15fa035c2c7091d015e28e841303da00b400184390265000e02b800308da042404583d90451000e02b846d00d6070c35081ed082614740168003001204ba035c1ed082614740168003001201ac097c62f04ee1092035c22700ae11b41614003805a) (q (ReplayFast.packedGroup 6 0x40c07b4005800a0b5c26a80bd01f900e602b804d007200fa020c18703da02da002c00500921352002c0e50a320104047807f0009010602084d5017a0972020c0c3012a02cc0288403051a13540ce80bd01360614043840b00821434285851d098a149c32f80af0036016a05ec65904b6055a02dc05b017a020a059c09500fe014420180c905ce185c059859a819301fc2bb859101670ddc07e80998d8a02641db831f016502e612a80128133096c1bf869501720b3a04ac05106b9020e13080830059006e00c801b013214ca031c51d03e6018c2d840518a32135402883330129031e11682e480a3014436280fc818b17a429c800f0b85030e26a803101f9018e30a80010bad009e28d848900c50086010802680b7008402d401580420052046c021011902f601081aa803b008400e40bb8042043a05bc0210c6502d601081dc8143008405040b380421412058c02103f102be01081f68157008432d40a980420a62051c0210529027e0108432813b008417d406380420be2005c11500c606bc0a8800b04560c9a041c02107520c2c0da405d80ba01e6038828a80df17bc2e3820f00d5008e2938021041e021c27386630532030c160802280c701bc0418063045a031c06b4025841e0092003c021000d012e01081fb062601cc3194041804207ec08780ad018100c602b865880270104025807900de002a002c1c70025000e00280030061009e235808f099a14ac0cc8483004d0176037805d00f102261c08257005605dc044409b86ea1b9204cc1850321012e025807a80e30f44038408f813206cc04785b6813306cc2e6407180960e6201fc03f00e201e201cc03900f501de0cf807680630b3c0d1811b006101de32681a0809f01dc03c404d809a013c01f40958cb203f2047c1a90b19022608a81428083018c020800a810b08042d0837b0c01020631e83a30c8501f62db85b105ce15e203dc2fd011101e617f808880ef02740444071812a0222037c09b0111018e19e808880bb0cb4044405786520222027c3190111013618b8088809709ec04440418672022201ec27d011100e613a8088806f07d401084248067006c02b402f88c20702013c4010151007e06a80c8803b11540bf4017829618d2009c1df0b45004608483ef0b59002600b810b045e00440d1816d0d7a004c00b822f0022068c085816d0012002c07883d90242070c1684009845e00440d1801702161af40b68145007a002401c831b0d16013404c808f018a009c141812106ce093c128802f069e0b4200bc22f0022068c00b80f502da07540864017845e00440d081a3003a005c357811b003e00cc005808f047a09140fe4017803a004400b801f845e06840d18365023602ec1228070802f08bc00881a3022a08bc00881a3006600740f081a100121abc08d801f0016023c062801703fa09441298245005e04b41a7847280670f643298120804f05942a0401d845e004400e86af00250076008822f08cd004e1e2815d06fa04841518155070d00461178009002201740ec4011802208bc0048013009e05c40b6816b024202ec259801d03b6090c013820700ee0204162863b03960a0c1c4824f04a20d840c14027801208bc008801302e202ec0b6801d03b6090c09084730662012c2a38078803b00241178011002605c4090801d013e01da00ec011001208bc009817102420cc40bc4015859a18f2009c10d028a00e40094011845e0024008813d0029004616d8010802b00cc00e81c308f2009c09080f30272002411780cf0966072c00a814d07b205942ee838100c6099409580b704d202aa019c009045e033c2598033024207f41e2814d08e6032c341403381a605cc042401183b200440f0401f803e0d8a010c02103ce00241c8402181d215bc1e780e9006e0e64010839b027e15bc037823300160a74020812100660412037c0e90ade0874020c0e90ade008401b839b027e070c24980890822153201bc0e90ade02242088021006e02c402484930c92010413886c505d101060688648806f03a42b7808908220ebc11c8033004202bc020803704be150423983310caa01160c68104808319241b983750082181405e8070806f03a404484110c4615bc01083af015e173c09286490bea071421c823901460e842b4838d07f60fc420585130a16140432f803702261694022858e806f022420886490872102c28a84810a16197c2e785f50ade08e401083fb07e201c41028233006e066c03d800b05b2041c03e82910ca201bc2d240af845e024e1938071888201c4223403787f60fc40d8866101cd00ce074801500420504019818b0cca0a6c2b78357043e02bc0b48037064a02d4075808908220efc2dc81e30bea0a7411882050126173c1f883af047207a426985a5020e128a057c0e901121044010856f0126173c3248357043e17d40d88665002a05040c5829d0462081414d8033077e0fec1f880cd016602bc07583af047207a426985a5020e198423a40eb88920d4c22d40e981d6103415040e581ca1852071c00901110386000852a808304fc12a80e30cb900de0a08037008102de05b8202819f03d402e86bc817f006400d8194808b1a6c1f38297008902c610f821c802302c4008408f819e023a044c62b017e182a02ec08903c100960fa805d030a0092045c13b07660e6a024c46d0092) (ReplayFast.packedGroup 5 0x65c15f842900a2001c3218649000a16ec2f985b70872002c2d183f300be05ec00784b709ba13fc295826b014e090400e82050022184c00182b303e60c2429084e5002a019400984b5097a036c03980d9024e0bbc13382bc802b01440038643000a10e4051847e802701440028439000e19242dd81f30a36122429084c706120acc32185f30b6e010c03384a70952004c04e8321085e015401980968027001c32480050b7616dc028843900c202440c480b68007001400784dd000e168c02886430be616dc324858d039600bc03b863504c601c41af80028023001c324800500a2014c00a400f800a001c2f985b70c92014421c851d006e184c009830f0c69002e00385b70c920144002843904ae00ac01883b7040a1784070809e800f01f40728519002e040404d8101000e005c005803d03ea001400880510872102c05d850d0a3a02ac20783a1001e038c18480630c1e0f3c12a83bf0a820112007c3a10606014430b8023086e0c2405c4007802e002c01e80050022021c02884390042001c1ba85f90b8214dc0c2820f001d001e00c8017001600f40fa80050022021c0288439081602ec003850d0a2a11f4181851d098a120406280ab04da006c01283a10052118a010c00b007a0014008805108720dfc362825b076e0dbc0838021017a00ea010c185041e028200cc429002e002c002808700a210e400c80ef06e60dd426a80bd0b82175400080208053017403740238c8e152430385d10bca0dd40344019801611ac002842901de00f40fa8011010e014421c840b018211f400c806a801308bc00483cf0045002e28c800b007a07d4002801100a2005c01c803f06ee00d401880850052169a01ac017000a004401e81f5001600e401f837506ee046401a403f80a2001421c80bb0612046430b4039802e002c214800706ee0dd401a80590063095c1f080df0055005e028824a800f00f40fa80050022021c0288439081602ec286850b0a2a0c3428e84c50a4e120405780bf000e0074041400b8a32038c0288039012a0ddc1ba8035001602142cd80310aee0b8400b4035810e00fc01a80470b4d00d61c28034808f0144002843903ad00fe0288005087211441c285f88073038c01e80050022014421c840b0a1a147400080ab074200fc20783ff0016072c06380790c82183c01c82e30bfd00fe002801100a2038c32380390dd500f600280468017038c028800b011100e6028800508720262011c00500a2024a009c6130c9200142dd85f30b6e014421c808d006e06b4040830300ae004c01e807a801f003c00682e7098e133c0368025090a008c26d401380ae00e4009804f0116))) (q (ReplayFast.packedGroup 3 0x60038051000a000c1b986430be616dc32480150b460de400086030bc2003c2c684dd005e047431a4003885201440038643000a17cc2db85450c9210e400184010b9a114c0c2800d00d6131c267802509ba136c28e8527015600dc057801d015202c41d480ad0059000e02880070c86192400285bb0be616dc21c800b07ea0fdc00a85a3002205ec00085e1001e137427f861304d6029c120804b040a10ac216821100060f940f9830900260a4c013400180a2001c32180050be616dc324800103c900560288005085211c400385f30b6e192412b802b011200c41c2858d02a208142f0800109ba037400f86348017) (q (ReplayFast.packedGroup 2 0x1402886130b6e10e400185cd0c9217cc000864b01c60c2415a80b48007001c000864b0012001c000864b01c6014432480050b6e10e42f0861306120ad402040018a3210a400280070be616dc2a2864900a210e40018001080217342298185014a01ac03a8107098e048c2d18651004a0edc26d8527013d) (ReplayFast.packedGroup 0 0x5000e16dc2f98131000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314785 : (runProg 5 (evenMask 217) (s2314785,get4 s2314785 0) p2314785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h76 h114 h115 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314785 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1532 u90 90) u126 126),(R u57 Z3002 57),Z4109⟩,⟨Z516,(R Z1901 u69 69),Z3339,Z516⟩,⟨(R u114 Z875 114),(R (R Z2328 u105 105) u125 125),Z3829,(R u114 Z875 114)⟩,⟨Z1207,(R u115 (R u114 Z2677 114) 115),(R Z4020 u76 76),Z1207⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1565,(R Z3179 u58 58),(R Z4129 u124 124)⟩,⟨(R Z628 u69 69),(R u71 Z2000 71),Z3441,(R Z628 u69 69)⟩,⟨Z952,Z2385,Z3876,Z952⟩,⟨(R (R Z1371 u89 89) u123 123),Z2753,Z4044,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u7 Z295 7),Z1613,(R (R Z3259 u123 123) u125 125),Z4161⟩,⟨(R u7 Z701 7),(R u44 Z2177 44),Z3524,(R u7 Z701 7)⟩,⟨Z1048,Z2424,Z3924,Z1048⟩,⟨Z1392,(R u115 Z2833 115),Z4065,Z1392⟩⟩,⟨⟨(R u1 Z373 1),(R u115 Z1786 115),Z3280,(R u1 Z373 1)⟩,⟨Z775,(R u44 Z2236 44),Z3619,Z775⟩,⟨(R u7 Z1120 7),(R u122 (R u114 Z2584 114) 122),(R Z3979 u76 76),(R u7 Z1120 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2863,(R Z4087 u124 124),(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1537,(R u57 Z3015 57),(R Z4113 u106 106)⟩,⟨Z580,(R u70 Z1940 70),Z3375,Z580⟩,⟨Z903,Z2335,Z3854,Z903⟩,⟨(R u57 Z1226 57),(R u114 Z2686 114),(R Z4024 u76 76),(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1570,Z3211,Z4136⟩,⟨(R u6 Z644 6),Z2045,Z3472,(R u6 Z644 6)⟩,⟨Z999,Z2409,Z3881,Z999⟩,⟨Z1378,Z2767,(R Z4048 u90 90),Z1378⟩⟩,⟨⟨(R u71 Z310 71),Z1638,Z3264,(R (R Z4165 u124 124) u126 126)⟩,⟨(R u71 Z720 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3570,(R u71 Z720 71)⟩,⟨(R u6 Z1067 6),Z2433,Z3937,(R u6 Z1067 6)⟩,⟨Z1406,(R u115 Z2839 115),Z4072,Z1406⟩⟩,⟨⟨(R u65 Z405 65),Z1832,Z3298,(R u65 Z405 65)⟩,⟨(R u1 Z798 1),(R u44 Z2240 44),Z3727,(R u1 Z798 1)⟩,⟨(R u7 Z1130 7),(R (R u115 (R Z2641 u113 113) 115) u123 123),(R Z3994 u106 106),(R u7 Z1130 7)⟩,⟨Z1486,Z2896,(R Z4091 u106 106),Z1486⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1543,(R u57 Z3111 57),(R Z4119 u106 106)⟩,⟨(R Z601 u5 5),Z1958,Z3382,(R Z601 u5 5)⟩,⟨Z929,Z2346,Z3861,Z929⟩,⟨(R Z1293 u58 58),Z2722,(R Z4031 u76 76),(R Z1293 u58 58)⟩⟩,⟨⟨(R Z189 u76 76),Z1575,Z3232,Z4142⟩,⟨(R u70 Z667 70),(R u57 Z2067 57),Z3498,(R u70 Z667 70)⟩,⟨Z1013,Z2414,(R Z3904 u76 76),Z1013⟩,⟨Z1382,(R u114 Z2785 114),(R (R Z4052 u90 90) u106 106),Z1382⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u114 Z1722 114),Z3268,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z729 71),(R u44 Z2224 44),Z3589,(R u71 Z729 71)⟩,⟨(R u70 Z1086 70),(R Z2484 u108 108),Z3953,(R u70 Z1086 70)⟩,⟨Z1451,(R u115 Z2844 115),Z4076,Z1451⟩⟩,⟨⟨Z437,Z1880,(R (R Z3312 u124 124) u126 126),Z437⟩,⟨(R u1 Z811 1),Z2276,Z3765,(R u1 Z811 1)⟩,⟨(R u71 Z1152 71),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z4005,(R u71 Z1152 71)⟩,⟨Z1491,(R u57 Z2919 57),Z4098,Z1491⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1550,(R u57 Z3118 57),Z4123⟩,⟨Z619,(R u7 Z1978 7),Z3390,Z619⟩,⟨(R u115 Z939 115),Z2359,Z3868,(R u115 Z939 115)⟩,⟨Z1344,(R (R Z2747 u113 113) u125 125),Z4036,Z1344⟩⟩,⟨⟨(R u70 Z277 70),Z1581,Z3246,Z4146⟩,⟨(R u7 Z694 7),Z2124,Z3512,(R u7 Z694 7)⟩,⟨Z1035,Z2419,(R Z3917 u106 106),Z1035⟩,⟨Z1388,Z2808,(R (R Z4061 u90 90) u126 126),Z1388⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u115 Z1778 115),Z3276,(R u7 (R u6 Z319 6) 7)⟩,⟨Z751,(R u44 Z2229 44),Z3613,Z751⟩,⟨(R u70 Z1100 70),(R u57 Z2505 57),Z3964,(R u70 Z1100 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R u115 Z2849 115),Z4080,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z480,Z1890,Z3321,Z480⟩,⟨Z845,Z2297,Z3817,Z845⟩,⟨Z1172,Z2666,(R (R Z4016 u76 76) u90 90),Z1172⟩,⟨Z1499,(R u57 Z2923 57),(R Z4102 u106 106),Z1499⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1533 u90 90) u126 126),(R u57 Z3003 57),(R Z4110 u124 124)⟩,⟨Z519,(R Z1902 u69 69),Z3341,Z519⟩,⟨(R u114 Z878 114),Z2329,Z3830,(R u114 Z878 114)⟩,⟨Z1213,(R u115 Z2680 115),(R (R Z4021 u76 76) u106 106),Z1213⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1566,(R Z3180 u58 58),(R Z4130 u126 126)⟩,⟨Z633,(R u71 Z2002 71),Z3443,Z633⟩,⟨Z955,Z2396,Z3877,Z955⟩,⟨(R (R Z1374 u89 89) u123 123),Z2755,(R Z4045 u124 124),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1617,(R (R Z3260 u123 123) u125 125),(R Z4162 u124 124)⟩,⟨(R u7 Z704 7),Z2196,Z3563,(R u7 Z704 7)⟩,⟨(R Z1051 u69 69),Z2425,Z3931,(R Z1051 u69 69)⟩,⟨Z1393,Z2834,(R Z4066 u106 106),Z1393⟩⟩,⟨⟨(R u1 Z377 1),(R u115 Z1789 115),Z3281,(R u1 Z377 1)⟩,⟨Z781,(R u44 Z2237 44),Z3620,Z781⟩,⟨(R u7 Z1124 7),(R u114 (R Z2590 u113 113) 114),(R Z3980 u76 76),(R u7 Z1124 7)⟩,⟨Z1481,Z2881,(R Z4088 u126 126),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1538,(R Z3074 u58 58),(R Z4114 u106 106)⟩,⟨Z590,(R u70 Z1941 70),Z3376,Z590⟩,⟨(R Z921 u51 51),Z2337,Z3858,(R Z921 u51 51)⟩,⟨(R u57 Z1229 57),Z2692,(R Z4028 u76 76),(R u57 Z1229 57)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1571,Z3229,(R Z4137 u124 124)⟩,⟨(R u6 Z648 6),Z2054,Z3488,(R u6 Z648 6)⟩,⟨Z1000,Z2411,Z3882,Z1000⟩,⟨Z1379,Z2768,(R Z4049 u90 90),Z1379⟩⟩,⟨⟨(R u71 Z311 71),(R u1 Z1656 1),Z3265,(R Z4166 u124 124)⟩,⟨(R u71 Z723 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3572,(R u71 Z723 71)⟩,⟨(R u6 Z1069 6),Z2435,(R Z3943 u76 76),(R u6 Z1069 6)⟩,⟨(R (R (R Z1427 u76 76) u90 90) u124 124),Z2840,Z4073,(R (R (R Z1427 u76 76) u90 90) u124 124)⟩⟩,⟨⟨Z424,(R Z1851 u108 108),Z3299,Z424⟩,⟨(R u1 Z802 1),(R u44 Z2242 44),Z3733,(R u1 Z802 1)⟩,⟨(R u71 Z1139 71),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3995,(R u71 Z1139 71)⟩,⟨Z1487,Z2906,Z4092,Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1544,(R u57 Z3112 57),(R (R Z4120 u106 106) u124 124)⟩,⟨(R Z602 u5 5),(R u7 Z1962 7),Z3384,(R Z602 u5 5)⟩,⟨(R u115 Z931 115),Z2348,Z3862,(R u115 Z931 115)⟩,⟨(R Z1294 u58 58),Z2723,(R Z4032 u90 90),(R Z1294 u58 58)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1576,Z3233,Z4143⟩,⟨(R u70 Z668 70),(R u57 Z2070 57),Z3500,(R u70 Z668 70)⟩,⟨Z1019,Z2415,Z3909,Z1019⟩,⟨Z1385,(R u114 Z2786 114),(R Z4053 u90 90),Z1385⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u114 Z1725 114),Z3269,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z730 71),(R u44 Z2225 44),Z3591,(R u71 Z730 71)⟩,⟨(R u70 Z1089 70),Z2485,(R Z3957 u106 106),(R u70 Z1089 70)⟩,⟨Z1453,(R u115 Z2845 115),Z4077,Z1453⟩⟩,⟨⟨Z440,Z1881,(R (R Z3316 u124 124) u126 126),Z440⟩,⟨(R u65 Z824 65),Z2280,Z3801,(R u65 Z824 65)⟩,⟨(R u71 Z1153 71),Z2647,(R Z4009 u124 124),(R u71 Z1153 71)⟩,⟨Z1492,(R u57 Z2920 57),(R Z4099 u124 124),Z1492⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1552,(R u57 Z3122 57),Z4124⟩,⟨Z622,(R u71 Z1988 71),Z3415,Z622⟩,⟨(R u115 Z942 115),(R (R Z2380 u106 106) u126 126),Z3873,(R u115 Z942 115)⟩,⟨Z1345,(R (R Z2748 u113 113) u125 125),(R Z4037 u106 106),Z1345⟩⟩,⟨⟨(R u70 Z278 70),Z1609,Z3247,Z4158⟩,⟨(R u7 Z695 7),(R u44 Z2130 44),Z3517,(R u7 Z695 7)⟩,⟨Z1039,Z2420,(R Z3918 u106 106),Z1039⟩,⟨Z1389,Z2814,(R Z4062 u90 90),Z1389⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u115 Z1780 115),Z3277,(R u71 (R u70 Z343 70) 71)⟩,⟨Z755,(R u44 Z2231 44),Z3614,Z755⟩,⟨(R u70 Z1103 70),(R u57 Z2506 57),Z3971,(R u70 Z1103 70)⟩,⟨(R (R Z1477 u89 89) u125 125),(R u115 Z2850 115),Z4081,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z484,Z1892,Z3328,Z484⟩,⟨Z847,Z2299,Z3823,Z847⟩,⟨Z1181,Z2667,(R Z4017 u76 76),Z1181⟩,⟨Z1500,(R u57 Z2925 57),Z4103,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1534,(R u57 Z3011 57),(R Z4111 u126 126)⟩,⟨(R Z522 u76 76),(R u6 Z1921 6),Z3372,(R Z522 u76 76)⟩,⟨(R Z892 u90 90),Z2330,Z3835,(R Z892 u90 90)⟩,⟨(R u57 Z1220 57),(R u115 Z2683 115),(R Z4022 u76 76),(R u57 Z1220 57)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1567,(R Z3181 u58 58),Z4132⟩,⟨(R u6 Z638 6),(R u71 Z2003 71),Z3445,(R u6 Z638 6)⟩,⟨Z976,Z2398,Z3879,Z976⟩,⟨Z1375,Z2761,(R Z4046 u126 126),Z1375⟩⟩,⟨⟨(R u71 Z308 71),Z1626,(R Z3261 u125 125),(R Z4163 u126 126)⟩,⟨(R u71 Z714 71),Z2214,Z3564,(R u71 Z714 71)⟩,⟨(R Z1053 u69 69),Z2427,(R Z3933 u124 124),(R Z1053 u69 69)⟩,⟨Z1394,(R u115 Z2837 115),Z4067,Z1394⟩⟩,⟨⟨(R u1 Z379 1),Z1794,Z3282,(R u1 Z379 1)⟩,⟨Z792,(R u44 Z2238 44),Z3710,Z792⟩,⟨(R u7 Z1127 7),(R u115 Z2627 115),Z3986,(R u7 Z1127 7)⟩,⟨Z1482,Z2884,Z4089,Z1482⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1540,(R u57 Z3106 57),(R Z4115 u106 106)⟩,⟨Z596,(R u70 Z1946 70),Z3378,Z596⟩,⟨(R Z924 u51 51),Z2339,Z3859,(R Z924 u51 51)⟩,⟨(R Z1291 u58 58),Z2700,(R (R Z4029 u76 76) u124 124),(R Z1291 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1572,Z3230,(R Z4138 u126 126)⟩,⟨(R u6 Z651 6),Z2059,Z3491,(R u6 Z651 6)⟩,⟨Z1002,Z2412,Z3883,Z1002⟩,⟨Z1380,(R Z2776 u50 50),(R Z4050 u90 90),Z1380⟩⟩,⟨⟨(R u71 Z312 71),(R u65 Z1679 65),Z3266,(R Z4167 u126 126)⟩,⟨(R u71 Z726 71),(R (R Z2221 u108 108) u123 123),Z3574,(R u71 Z726 71)⟩,⟨(R u6 Z1073 6),(R Z2482 u108 108),(R Z3944 u76 76),(R u6 Z1073 6)⟩,⟨Z1428,Z2841,(R Z4074 u124 124),Z1428⟩⟩,⟨⟨Z431,Z1860,Z3300,Z431⟩,⟨(R u1 Z804 1),(R u44 Z2243 44),Z3746,(R u1 Z804 1)⟩,⟨(R u71 Z1148 71),(R u115 (R Z2643 u113 113) 115),Z3996,(R u71 Z1148 71)⟩,⟨Z1488,Z2908,Z4093,Z1488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1547,(R u57 Z3116 57),(R (R Z4121 u106 106) u126 126)⟩,⟨Z616,(R u7 Z1967 7),Z3385,Z616⟩,⟨(R u115 Z933 115),Z2351,Z3864,(R u115 Z933 115)⟩,⟨(R Z1295 u58 58),Z2724,Z4034,(R Z1295 u58 58)⟩⟩,⟨⟨(R u70 Z271 70),Z1578,Z3234,(R Z4144 u124 124)⟩,⟨(R u70 Z673 70),(R u57 Z2081 57),Z3501,(R u70 Z673 70)⟩,⟨Z1022,Z2416,Z3910,Z1022⟩,⟨Z1386,(R Z2803 u126 126),(R Z4055 u90 90),Z1386⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u114 Z1731 114),Z3273,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z732 71),(R u44 Z2226 44),Z3593,(R u71 Z732 71)⟩,⟨(R u70 Z1091 70),(R Z2486 u108 108),Z3959,(R u70 Z1091 70)⟩,⟨Z1462,Z2846,Z4078,Z1462⟩⟩,⟨⟨Z443,Z1886,Z3317,Z443⟩,⟨(R u65 Z830 65),Z2283,Z3803,(R u65 Z830 65)⟩,⟨(R u71 Z1155 71),Z2664,(R Z4010 u124 124),(R u71 Z1155 71)⟩,⟨Z1494,(R u57 Z2921 57),(R Z4100 u126 126),Z1494⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1553,(R u57 Z3123 57),Z4127⟩,⟨Z625,(R u71 Z1997 71),Z3417,Z625⟩,⟨Z945,(R (R Z2381 u106 106) u126 126),Z3874,Z945⟩,⟨Z1365,(R (R Z2751 u113 113) u125 125),Z4038,Z1365⟩⟩,⟨⟨(R u70 Z279 70),Z1610,Z3257,(R Z4159 u124 124)⟩,⟨(R u7 Z697 7),(R Z2142 u58 58),Z3519,(R u7 Z697 7)⟩,⟨Z1041,Z2421,Z3919,Z1041⟩,⟨Z1390,Z2815,Z4063,Z1390⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1783,Z3278,(R u71 (R u70 Z344 70) 71)⟩,⟨Z758,(R u44 Z2233 44),Z3615,Z758⟩,⟨Z1110,(R (R Z2511 u50 50) u51 51),(R Z3973 u124 124),Z1110⟩,⟨(R Z1478 u125 125),Z2856,Z4085,(R Z1478 u125 125)⟩⟩,⟨⟨Z493,Z1895,Z3333,Z493⟩,⟨Z856,(R (R Z2323 u105 105) u125 125),Z3825,Z856⟩,⟨Z1196,(R u115 (R u114 Z2674 114) 115),(R Z4018 u76 76),Z1196⟩,⟨Z1509,(R (R u57 Z2929 57) u58 58),Z4105,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1535,(R u57 Z3012 57),Z4112⟩,⟨(R u44 Z540 44),(R u6 Z1925 6),Z3373,(R u44 Z540 44)⟩,⟨Z898,Z2332,Z3837,Z898⟩,⟨(R u57 Z1223 57),(R u114 Z2685 114),(R Z4023 u76 76),(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1569,(R Z3183 u58 58),Z4135⟩,⟨(R u6 Z642 6),(R u71 Z2004 71),Z3446,(R u6 Z642 6)⟩,⟨Z977,Z2399,Z3880,Z977⟩,⟨Z1376,Z2762,Z4047,Z1376⟩⟩,⟨⟨(R u71 Z309 71),Z1635,(R (R Z3263 u123 123) u125 125),Z4164⟩,⟨(R u71 Z717 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3566,(R u71 Z717 71)⟩,⟨(R u6 Z1063 6),Z2430,(R Z3934 u124 124),(R u6 Z1063 6)⟩,⟨Z1395,(R u115 Z2838 115),Z4069,Z1395⟩⟩,⟨⟨(R u1 Z386 1),(R u44 Z1814 44),Z3283,(R u1 Z386 1)⟩,⟨(R u1 Z795 1),(R u44 Z2239 44),Z3719,(R u1 Z795 1)⟩,⟨(R u7 Z1129 7),(R u115 Z2639 115),(R Z3993 u106 106),(R u7 Z1129 7)⟩,⟨Z1485,Z2885,Z4090,Z1485⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1541,(R u57 Z3110 57),(R Z4118 u106 106)⟩,⟨Z599,(R u70 Z1951 70),Z3380,Z599⟩,⟨(R u115 Z928 115),Z2341,Z3860,(R u115 Z928 115)⟩,⟨(R Z1292 u58 58),Z2707,(R (R Z4030 u76 76) u126 126),(R Z1292 u58 58)⟩⟩,⟨⟨(R Z188 u76 76),Z1573,Z3231,Z4139⟩,⟨(R u70 Z661 70),Z2060,Z3495,(R u70 Z661 70)⟩,⟨Z1004,Z2413,Z3886,Z1004⟩,⟨Z1381,(R u114 Z2780 114),(R Z4051 u90 90),Z1381⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1687 u105 105) u113 113),Z3267,(R u71 Z313 71)⟩,⟨(R u71 Z727 71),(R (R Z2222 u105 105) u123 123),Z3575,(R u71 Z727 71)⟩,⟨(R u6 Z1076 6),(R Z2483 u108 108),Z3950,(R u6 Z1076 6)⟩,⟨Z1450,(R u115 Z2843 115),(R Z4075 u126 126),Z1450⟩⟩,⟨⟨Z433,Z1869,Z3310,Z433⟩,⟨(R u1 Z806 1),(R u44 Z2248 44),Z3756,(R u1 Z806 1)⟩,⟨(R u71 Z1150 71),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z4000,(R u71 Z1150 71)⟩,⟨Z1490,Z2911,Z4094,Z1490⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1549,(R u57 Z3117 57),(R Z4122 u106 106)⟩,⟨Z618,(R u7 Z1968 7),Z3386,Z618⟩,⟨(R u115 Z937 115),Z2357,Z3866,(R u115 Z937 115)⟩,⟨Z1322,Z2729,Z4035,Z1322⟩⟩,⟨⟨(R u70 Z273 70),Z1579,Z3245,(R Z4145 u126 126)⟩,⟨(R u70 Z679 70),(R u57 Z2083 57),Z3509,(R u70 Z679 70)⟩,⟨(R Z1027 u5 5),Z2418,Z3915,(R Z1027 u5 5)⟩,⟨Z1387,Z2806,(R (R Z4060 u90 90) u124 124),Z1387⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1774,Z3275,(R u7 (R u6 Z318 6) 7)⟩,⟨Z735,(R u44 Z2227 44),Z3596,Z735⟩,⟨(R u70 Z1093 70),(R Z2487 u108 108),Z3960,(R u70 Z1093 70)⟩,⟨Z1468,Z2847,(R Z4079 u106 106),Z1468⟩⟩,⟨⟨Z474,Z1889,Z3320,Z474⟩,⟨(R (R Z840 u89 89) u113 113),Z2285,Z3806,(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1156 71),Z2665,(R Z4015 u76 76),(R u71 Z1156 71)⟩,⟨Z1497,(R u57 Z2922 57),Z4101,Z1497⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1564,(R u57 Z3124 57),Z4128⟩,⟨(R Z627 u69 69),(R u71 Z1999 71),Z3425,(R Z627 u69 69)⟩,⟨Z951,Z2382,Z3875,Z951⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2752 u113 113) u125 125),Z4040,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1612,(R (R Z3258 u123 123) u125 125),(R Z4160 u126 126)⟩,⟨(R u7 Z700 7),Z2170,Z3521,(R u7 Z700 7)⟩,⟨Z1045,Z2422,Z3920,Z1045⟩,⟨Z1391,(R Z2832 u51 51),Z4064,Z1391⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u115 Z1784 115),Z3279,(R u71 (R u70 Z345 70) 71)⟩,⟨Z761,(R u44 Z2235 44),Z3616,Z761⟩,⟨(R u7 Z1116 7),(R u122 (R u114 Z2578 114) 122),(R Z3974 u124 124),(R u7 Z1116 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2859,Z4086,(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z496,(R Z1900 u69 69),Z3335,Z496⟩,⟨(R Z868 u50 50),(R (R Z2325 u105 105) u125 125),Z3827,(R Z868 u50 50)⟩,⟨Z1204,(R u115 (R u114 Z2676 114) 115),(R Z4019 u76 76),Z1204⟩,⟨Z1510,(R u57 Z3000 57),Z4108,Z1510⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2314785 ok2314785)
