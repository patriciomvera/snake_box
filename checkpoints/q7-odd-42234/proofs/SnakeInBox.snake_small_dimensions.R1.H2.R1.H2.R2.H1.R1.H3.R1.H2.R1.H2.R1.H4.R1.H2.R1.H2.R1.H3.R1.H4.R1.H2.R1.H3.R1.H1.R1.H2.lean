import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (node (lf 101716168335525) (lf 117659958689846) (lf 101716168335525) (lf 101716168335525)) (lf 8412634141899923931268) (lf 123710025195735)) (node (node (lf 1812127763) (lf 3162443) (lf 1812127763) (lf 1812127763)) (node (lf 12685090997) (lf 138553095848026) (lf 12685090997) (lf 12685090997)) (lf 1053955576194228418) (lf 130307766132901)) (node (node (lf 119307280507029) (lf 3416479) (lf 119307280507029) (lf 119307280507029)) (lf 33539064487963) (lf 14564368533) (lf 1657395038865129552)) (node (node (lf 1318945) (lf 12080783412) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 9150593986187843141784) (lf 17249050813))) (node (node (node (lf 172037) (lf 3359011) (lf 172037) (lf 172037)) (node (lf 8560118009301034107016) (lf 15436562490) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023044291) (lf 9371954918371161194702)) (node (node (lf 83418980732527781374738436) (lf 3424599) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104465954168982) (lf 2080998) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 57731139051561)) (node (node (lf 50031738707987) (lf 12214255621) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 122609976533143) (lf 2072805)) (node (node (lf 8265006124671624773776) (lf 98966247473176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197744801) (lf 999920078253801626) (lf 8658067521))) (node (node (node (lf 110512261243017) (lf 3359031) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686309) (lf 116561655005256) (lf 11879686309) (lf 11879686309)) (lf 99135754527523827993837576) (lf 141302345490653)) (node (node (lf 47830433718291) (lf 3490145) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 5436448841) (lf 1117020816129425576)) (node (node (lf 2214830107) (lf 15301640197) (lf 2214830107) (lf 2214830107)) (lf 68723570810909) (lf 53332287332425) (lf 13872528070710259417144)) (node (node (lf 55528357437477) (lf 100066832859176) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 68725987057741) (lf 1157564759124410560))) (node (node (node (lf 1679533) (lf 3473729) (lf 1679533) (lf 1679533)) (node (lf 3691405347) (lf 136353669906516) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 6715326495144419672198) (lf 3506547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107875993) (lf 5839151123) (lf 13429788191944442740780)) (node (node (lf 14832378013) (lf 12214919222) (lf 14832378013) (lf 14832378013)) (lf 139101174472877) (lf 123709622509721) (lf 8389615675)) (node (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530505183301) (lf 139103322218709) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 15436529718) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 123710025162959)) (node (node (lf 10403094675) (lf 3342667) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508503) (lf 15705309280) (lf 65424767508503) (lf 65424767508503)) (lf 7315497035) (lf 15571148998)) (node (node (lf 119307280507017) (lf 3539325) (lf 119307280507017) (lf 119307280507017)) (lf 1414197357230645274) (lf 990910679573102740) (lf 974899)) (node (node (lf 53330676293657) (lf 13422960712) (lf 53330676293657) (lf 53330676293657)) (lf 1144019871287656606) (lf 104576584825608357357961290) (lf 141304358756543))) (node (node (node (lf 1220741) (lf 3309861) (lf 1220741) (lf 1220741)) (node (lf 102266125508770) (lf 17047175226) (lf 102266125508770) (lf 102266125508770)) (lf 8486466157489772093574) (lf 9371950412022486253726)) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 66527500509225)) (node (node (lf 120407194837147) (lf 12885426181) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311931) (lf 999917878962077846) (lf 1876149)) (node (node (lf 6644080675) (lf 109961363914776) (lf 6644080675) (lf 6644080675)) (lf 141300197728417) (lf 53332555817045) (lf 70926620958785))) (node (node (node (lf 237573) (lf 3522871) (lf 237573) (lf 237573)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 141302345474265)) (node (node (lf 1252047977019793426) (lf 3457381) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 35737953443865) (lf 114912858317001) (lf 15839617194)) (node (node (lf 4093911069) (lf 1916933) (lf 4093911069) (lf 4093911069)) (lf 106115557187765) (lf 48933972287513) (lf 17249018089)) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97322144410151951708749891) (lf 105180088500219139439820828) (lf 3162371))) (node (node (node (lf 1302663) (lf 3178821) (lf 1302663) (lf 1302663)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (lf 181424519471170) (lf 55531981545509)) (node (node (lf 7896026205551422750854) (lf 3424633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288703129) (lf 51132995625029) (lf 139104127639757)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401697948) (lf 123709622493385) (lf 68727732019293)) (node (node (lf 127005875298467) (lf 119858847760436) (lf 127005875298467) (lf 127005875298467)) (lf 97926681079912863791333380) (lf 139103053717709) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 128105521160357) (lf 17047142454) (lf 128105521160357) (lf 128105521160357)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 29138736029715) (lf 3375445) (lf 29138736029715) (lf 29138736029715)) (node (lf 11437512781245968695318) (lf 15436906596) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6241755205) (lf 127558852591782)) (node (node (lf 6789122479188201341064) (lf 1187845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559963) (lf 103366625961301253300994070) (lf 811091)) (node (node (lf 88521357631641) (lf 15033573472) (lf 88521357631641) (lf 88521357631641)) (lf 11806492703664571351072) (lf 104576584825607806998102042) (lf 140754602934462))) (node (node (node (lf 1237127) (lf 3522857) (lf 1237127) (lf 1237127)) (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 48933166964805) (lf 53332555800657)) (node (node (lf 117110136316053) (lf 3277149) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136309) (lf 14027448519) (lf 136904835915977)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860077) (lf 48934106603593) (lf 8121147447)) (node (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (lf 9445602264933595545760) (lf 51133398294605) (lf 141304359002305))) (node (node (node (lf 1286289) (lf 3440955) (lf 1286289) (lf 1286289)) (node (lf 97318323159184) (lf 138551887888456) (lf 97318323159184) (lf 97318323159184)) (lf 128106595147913) (lf 9445746397716005191888)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (lf 94298575369917379513745432) (lf 1008921229322190992) (lf 1941613)) (node (node (lf 6241624093) (lf 16912449541) (lf 6241624093) (lf 6241624093)) (lf 103916399665325) (lf 66526963769369) (lf 16712016057)) (node (node (lf 125905424130211) (lf 125355600674856) (lf 125905424130211) (lf 125905424130211)) (lf 111063963566275) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 1187977) (lf 3211591) (lf 1187977) (lf 1187977)) (node (lf 33538930286613) (lf 136353804124246) (lf 33538930286613) (lf 33538930286613)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 48930482233367) (lf 3539321) (lf 48930482233367) (lf 48930482233367)) (lf 106115288604825) (lf 48933972254741) (lf 1135037413930598604)) (node (node (lf 14966595743) (lf 15301927012) (lf 14966595743) (lf 14966595743)) (lf 106115691405495) (lf 136903762026649) (lf 14020102025499227553884)) (node (node (lf 1035927981061849222) (lf 15704948788) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 125907571876035) (lf 9298167940976811344028) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 117660227125306) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 140202699612367)) (node (node (lf 46731190542357) (lf 3490133) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 17047519332) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 7047258185)) (node (node (lf 7969822190145161576584) (lf 11274616837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637210) (lf 103367511432038389123694614) (lf 2072825)) (node (node (lf 106113677893785) (lf 16644186232) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744829) (lf 122610245001371) (lf 8658067577))) (node (node (node (lf 40134926082057) (lf 3424565) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686315) (lf 15705047104) (lf 11879686315) (lf 11879686315)) (lf 57729259970569) (lf 106390194929471084095537184)) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136297) (lf 14966972615) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311925) (lf 66526963769431) (lf 70926621139033)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 1597507) (lf 68725718605853) (lf 141304224751841))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443769540) (lf 9445746397715736690848)) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297269) (lf 5704933443) (lf 8389501005)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 139100906021021) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (lf 46734412128323) (lf 121510733455517) (lf 3416479))) (node (node (node (lf 1204243) (lf 3408201) (lf 1204243) (lf 1204243)) (node (lf 11363464596172608782356) (lf 125358956118106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 13134568224772871192612)) (node (node (lf 84628054252200188107210760) (lf 3277179) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405433594024) (lf 12544182333624451366932) (lf 1135037413527748780)) (node (node (lf 12819095703) (lf 16912539772) (lf 12819095703) (lf 12819095703)) (lf 140200686117047) (lf 136903761928345) (lf 14020088513050138345532)) (node (node (lf 10920940896786378424328) (lf 102266795671606) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 117111747322053) (lf 1826911) (lf 3227925))))) (node (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 128104447402149) (lf 119858981978166) (lf 128104447402149) (lf 128104447402149)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 3422773267) (lf 3195211) (lf 3422773267) (lf 3422773267)) (node (lf 12148056213) (lf 17047437402) (lf 12148056213) (lf 12148056213)) (lf 1679437) (lf 15638241477)) (node (node (lf 88520954929289) (lf 3441021) (lf 88520954929289) (lf 88520954929289)) (lf 1414163272303001626) (lf 14832804037) (lf 1007735)) (node (node (lf 35736342732825) (lf 12215001142) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 9150593986187708924056) (lf 141304224653533))) (node (node (node (lf 303109) (lf 3391779) (lf 303109) (lf 303109)) (node (lf 129204227498147) (lf 15704997946) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 8265145767599913156766)) (node (node (lf 83418980840616371454885892) (lf 3473751) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101167352037526) (lf 16644915320) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 8121032777)) (node (node (lf 1270046982634954770) (lf 12214902838) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 35738222026805) (lf 122060287959238) (lf 2072789)) (node (node (lf 8265006124671624741008) (lf 100065759117336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197728441) (lf 120960977551514) (lf 70926889394241))) (node (node (node (lf 6198790635083801870468) (lf 3408183) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 99135754527527676485877768) (lf 141302345490649)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (lf 31339638497305) (lf 6510223437) (lf 1117020815994978472)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 95507501207548606221221916) (lf 66526963769429) (lf 13872528070710259286072)) (node (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 68725987057693) (lf 1157564759124213952))) (node (node (node (lf 918828892453732484) (lf 3522881) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3691405331) (lf 138552693194836) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443753096) (lf 57731139264549)) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297257) (lf 6107586627) (lf 139104127639781)) (node (node (lf 12684861589) (lf 12483354682) (lf 12684861589) (lf 12684861589)) (lf 139101174472861) (lf 136903762043081) (lf 8255135803)) (node (node (lf 100616656707747) (lf 109963242962996) (lf 100616656707747) (lf 100616656707747)) (lf 55531042054213) (lf 123709890928797) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 128105521160359) (lf 15704965174) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 140202833862871)) (node (node (lf 10403111059) (lf 3391821) (lf 10403111059) (lf 10403111059)) (node (lf 1396146674501828630) (lf 136354475212896) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 5436448837) (lf 15571148966)) (node (node (lf 119309428007063) (lf 3383707) (lf 119309428007063) (lf 119309428007063)) (lf 11585104750433446281242) (lf 1761367) (lf 1007715)) (node (node (lf 1297071879269613592) (lf 14228267092) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 1581121) (lf 104575551798932480008470554) (lf 17181958366))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 128654404575394) (lf 109964048269376) (lf 128654404575394) (lf 128654404575394)) (lf 8486466157489704943750) (lf 1843297)) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 17047683192) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 136904835916005)) (node (node (lf 102814874558611) (lf 12885991488) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504365) (lf 122060220711062) (lf 1745077)) (node (node (lf 1306097771362943011) (lf 116558433779736) (lf 1306097771362943011) (lf 1306097771362943011)) (lf 141300197630113) (lf 53332555817037) (lf 8657838145))) (node (node (node (lf 630789) (lf 3211577) (lf 630789) (lf 630789)) (node (lf 15906349229) (lf 15436677192) (lf 15906349229) (lf 15906349229)) (lf 128106595147973) (lf 141302345474257)) (node (node (lf 1252047979033059346) (lf 3506533) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 66524816023593) (lf 123709085573321) (lf 129758144315562)) (node (node (lf 6241394717) (lf 1917061) (lf 6241394717) (lf 6241394717)) (lf 106115557187757) (lf 66526426865689) (lf 17249018073)) (node (node (lf 88255274414894044026257412) (lf 117659019165736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13356277955) (lf 105181121531399715726917660) (lf 3187075))) (node (node (node (lf 1695879) (lf 3227973) (lf 1695879) (lf 1695879)) (node (lf 33538661834773) (lf 125358687682646) (lf 33538661834773) (lf 33538661834773)) (lf 113813212455107) (lf 59930430971973)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 136902151184565) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 10805829787) (lf 14362402902) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401632412) (lf 136904298930389) (lf 68727731888189)) (node (node (lf 819747502366670982) (lf 123157382692916) (lf 819747502366670982) (lf 819747502366670982)) (lf 97926681115943859833552900) (lf 139103053717661) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 105565599039546) (lf 128105521225897) (lf 128105521225897)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 46730922074131) (lf 3391829) (lf 46730922074131) (lf 46730922074131)) (node (lf 1396180759429439510) (lf 15705342052) (lf 1396180759429439510) (lf 1396180759429439510)) (lf 7315497029) (lf 15503769766)) (node (node (lf 7969714099905612644488) (lf 1187973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 103367511432038939215151126) (lf 811059)) (node (node (lf 106113677910169) (lf 15302008932) (lf 106113677910169) (lf 106113677910169)) (lf 1441222253865304096) (lf 122610379350219) (lf 140754602934462))) (node (node (node (lf 1368199) (lf 3457325) (lf 1368199) (lf 1368199)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 48933703852103) (lf 53332555800609)) (node (node (lf 6641530511650192507012) (lf 3342685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953558569) (lf 14966989007) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860061) (lf 66526426882133) (lf 7986667575)) (node (node (lf 93469629776035) (lf 125354526933016) (lf 93469629776035) (lf 93469629776035)) (lf 9445602264933595480224) (lf 68725718605909) (lf 141304358969569))) (node (node (node (lf 1417361) (lf 3522875) (lf 1417361) (lf 1417361)) (node (lf 105564995944592) (lf 17047289928) (lf 105564995944592) (lf 105564995944592)) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 100615985504407) (lf 3408241) (lf 100615985504407) (lf 100615985504407)) (lf 106115288719541) (lf 1008921229187940496) (lf 8389501029)) (node (node (lf 85837127663781805736280084) (lf 16912523388) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399665309) (lf 66526426767385) (lf 16711884985)) (node (node (lf 99517413499043) (lf 15436415016) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 1319057) (lf 3227975) (lf 1319057) (lf 1319057)) (node (lf 31339638464533) (lf 138552827412566) (lf 31339638464533) (lf 31339638464533)) (lf 129206375243971) (lf 13134568226422340206660)) (node (node (lf 48932092846103) (lf 3162491) (lf 48932092846103) (lf 48932092846103)) (lf 136902151184553) (lf 51132995510293) (lf 1135037413930598572)) (node (node (lf 10671579287) (lf 1884295) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 136904298930377) (lf 14020102025499227553852)) (node (node (lf 1384489) (lf 136351522422836) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 9298167940976811278492) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 119859250413626) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 140202699612319)) (node (node (lf 46732801155093) (lf 3539285) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 1917158) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 7047258153)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844155546) (lf 122610110881991) (lf 2040037)) (node (node (lf 123708011454621) (lf 16912621692) (lf 123708011454621) (lf 123708011454621)) (lf 141300197744825) (lf 122060556427466) (lf 70926889590881))) (node (node (node (lf 1188972293469052932) (lf 3473717) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11611234469) (lf 136352327729216) (lf 11611234469) (lf 11611234469)) (lf 48933703852041) (lf 106390194929471083827036192)) (node (node (lf 7822230220957885309060) (lf 3375457) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279136281) (lf 999913480378728646) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 53332287348761) (lf 70926621139001)) (node (node (lf 29140078338083) (lf 138548666662936) (lf 29140078338083) (lf 29140078338083)) (lf 4765294659) (lf 53332555767885) (lf 141304224555201))) (node (node (node (lf 1679493) (lf 3375425) (lf 1679493) (lf 1679493)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 7969930299079227113608) (lf 9445746396616225063072)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719529) (lf 5704933395) (lf 8389500973)) (node (node (lf 14832345243) (lf 10201653272) (lf 14832345243) (lf 14832345243)) (lf 106115557138605) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 6641602578041397330052) (lf 17047027752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530505150531) (lf 139103053766861) (lf 3449251))) (node (node (node (lf 1543675923) (lf 3424585) (lf 1543675923) (lf 1543675923)) (node (lf 11363446580124630417428) (lf 15436824666) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 13134568226422339960868)) (node (node (lf 84628054252200188107194376) (lf 3309947) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9150449853405433495704) (lf 12544200348022960848916) (lf 893033)) (node (node (lf 14966579351) (lf 2080903) (lf 14966579351) (lf 14966579351)) (lf 140200686117023) (lf 9150593986187843240136) (lf 14020102025498287898684)) (node (node (lf 1333122668064743432) (lf 105565330604086) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 125907840344261) (lf 53332690034775) (lf 3277077))))) (node (node (node (node (node (lf 548899) (lf 3375385) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 123157516910646) (lf 97318121824393) (lf 97318121824393)) (lf 8412670172895966150788) (lf 140202833862875)) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 846777897163456660) (lf 125359358771296) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 1062977070777794724)) (node (node (lf 101715631349911) (lf 3473789) (lf 101715631349911) (lf 101715631349911)) (lf 1414197357230645298) (lf 121510330671253) (lf 974947)) (node (node (lf 53328528777241) (lf 12483436602) (lf 53328528777241) (lf 53328528777241)) (lf 864796144299327646) (lf 1794139) (lf 16980484317))) (node (node (node (lf 565253) (lf 3457315) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 7896134315035445444742) (lf 9371954918371161194654)) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (node (lf 855785096552431766) (lf 16913350780) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 8121032745)) (node (node (lf 1270064574820999186) (lf 12482723845) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738222026797) (lf 122060287959190) (lf 2072757)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 106115557105825) (lf 122060489179290) (lf 8658034785))) (node (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906250925) (lf 119860189937736) (lf 15906250925) (lf 15906250925)) (lf 99135754527527676485861384) (lf 123710025113761)) (node (node (lf 47832446984211) (lf 3391845) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119913) (lf 6510223433) (lf 130307900137643)) (node (node (lf 4093878299) (lf 1884165) (lf 4093878299) (lf 4093878299)) (lf 95509714830349899919622172) (lf 53332287332377) (lf 13872496543862660726840)) (node (node (lf 55528894341157) (lf 105564391079976) (lf 55528894341157) (lf 55528894341157)) (lf 6644359235) (lf 68725718556749) (lf 1157564758855778496))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 3959840803) (lf 17047388244) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 59930162520133)) (node (node (lf 7896026202252887867526) (lf 3375481) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614297241) (lf 6107586579) (lf 130307900350669)) (node (node (lf 14832345237) (lf 12886007872) (lf 14832345237) (lf 14832345237)) (lf 7084401006900703232156) (lf 119311441666201) (lf 1702428837122097210)) (node (node (lf 127004935774371) (lf 116560312827956) (lf 127004935774371) (lf 127004935774371)) (lf 55531042086981) (lf 139103322218701) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 136351656640566) (lf 128104447402121) (lf 128104447402121)) (lf 179225227747394) (lf 123710025162911)) (node (node (lf 84672462880915) (lf 3440973) (lf 84672462880915) (lf 84672462880915)) (node (lf 1396180759429439538) (lf 138553498501216) (lf 1396180759429439538) (lf 1396180759429439538)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 88520954912905) (lf 1105925) (lf 88520954912905) (lf 88520954912905)) (lf 1414197357163462682) (lf 52232641372183) (lf 1007699)) (node (node (lf 1297089471455658008) (lf 14362484822) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 1441187618913452064) (lf 104576584825608357357961242) (lf 17181958334))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 128655344099490) (lf 116561118134336) (lf 128655344099490) (lf 128655344099490)) (lf 1646665) (lf 53332690051153)) (node (node (lf 99516339658901) (lf 3440987) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813353) (lf 17047715964) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 128108608659657)) (node (node (lf 120407060603027) (lf 13422362629) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 1777753) (lf 1135043460841767092)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 7121298999747529801888) (lf 68725987057755) (lf 141304359002361))) (node (node (node (lf 630829) (lf 3359035) (lf 630829) (lf 630829)) (node (lf 8707709976289488486564) (lf 15705112648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035271) (lf 141302345441489)) (node (node (lf 87421443301523) (lf 3539301) (lf 87421443301523) (lf 87421443301523)) (lf 66524816023577) (lf 123709085556937) (lf 129758144315562)) (node (node (lf 4093878293) (lf 16643981317) (lf 4093878293) (lf 4093878293)) (lf 106115557187741) (lf 66526963769417) (lf 17249018041)) (node (node (lf 95119098552483) (lf 119858042454056) (lf 95119098552483) (lf 95119098552483)) (lf 13624713411) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (node (lf 29140480991253) (lf 15436791894) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 59930430971941)) (node (node (lf 18143619768341) (lf 3473785) (lf 18143619768341) (lf 18143619768341)) (lf 101716973658265) (lf 51133264076869) (lf 139104127590605)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 9298010295745849426076) (lf 123709622493337) (lf 70926889361469)) (node (node (lf 1035920284480454790) (lf 125356405981236) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 112713432342723) (lf 9298167940976811344076) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 109963645616186) (lf 128104984289417) (lf 128104984289417)) (lf 127007083520195) (lf 140202699612375)) (node (node (lf 46732801122323) (lf 3424597) (lf 46732801122323) (lf 46732801122323)) (node (lf 1396180759362289686) (lf 136354743648356) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 7315628109) (lf 1908841)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911211163) (lf 103367511405016791359471638) (lf 679987)) (node (node (lf 123705863954585) (lf 1884305) (lf 123705863954585) (lf 123705863954585)) (lf 1441222253865271328) (lf 122610379350171) (lf 17114579134))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 57729796874311) (lf 53332555735073)) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558553) (lf 13893198023) (lf 128108608430249)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 35738221977645) (lf 48934106603545) (lf 2039929)) (node (node (lf 1351717) (lf 15436283928) (lf 1351717) (lf 1351717)) (lf 9445602264933327044768) (lf 51133398294557) (lf 141304358969537))) (node (node (node (lf 1679505) (lf 3277117) (lf 1679505) (lf 1679505)) (node (lf 105564995911824) (lf 117661971955796) (lf 105564995911824) (lf 105564995911824)) (lf 128107668906181) (lf 9445746397716005191840)) (node (node (lf 118208171548823) (lf 3441009) (lf 118208171548823) (lf 118208171548823)) (lf 101717107974313) (lf 5839167571) (lf 7315693645)) (node (node (lf 10805813403) (lf 2080773) (lf 10805813403) (lf 10805813403)) (lf 139100906021045) (lf 123709622509781) (lf 141303956185305)) (node (node (lf 99517413531813) (lf 15704850472) (lf 99517413531813) (lf 99517413531813)) (lf 46734143692867) (lf 121510733455565) (lf 3293443))) (node (node (node (lf 1450129) (lf 3342663) (lf 1450129) (lf 1450129)) (node (lf 33538661720085) (lf 17047404630) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 13134568226422340206628)) (node (node (lf 84628054252200188107210772) (lf 3187075) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184537) (lf 12544200349672429731908) (lf 1067481769849749676)) (node (node (lf 12819095707) (lf 1917063) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 123709622395033) (lf 14020102025499227422780)) (node (node (lf 1333096278779002888) (lf 138550545711156) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 125907840311491) (lf 9298154428528259072156) (lf 3326221)))) (node (node (node (node (lf 1089541) (lf 3244321) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 123157785346106) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 140202699579599)) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 16644882552) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 66527500738633)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 122610110881943) (lf 2040021)) (node (node (lf 123708011454617) (lf 2080913) (lf 123708011454617) (lf 123708011454617)) (lf 106115691323553) (lf 999920078253801626) (lf 70926889590849))) (node (node (node (lf 1188989885655097348) (lf 3506485) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12684992683) (lf 138551351017536) (lf 12684992683) (lf 12684992683)) (lf 99135754527527676485877828) (lf 106390194929469984315408416)) (node (node (lf 1237015) (lf 3408225) (lf 1237015) (lf 1237015)) (lf 35737953542185) (lf 1712209) (lf 136904835670185)) (node (node (lf 981886983952629915) (lf 15033171973) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311901) (lf 66526426882121) (lf 70926621024313)) (node (node (lf 55528894275619) (lf 17046896664) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 68725987057749) (lf 141303956119745))) (node (node (node (lf 1417373) (lf 3408193) (lf 1417373) (lf 1417373)) (node (lf 3557187603) (lf 15436775508) (lf 3557187603) (lf 3557187603)) (lf 8560226109437932765320) (lf 6778806339)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 6107619411) (lf 68726792429645)) (node (node (lf 10805813397) (lf 11275395112) (lf 10805813397) (lf 10805813397)) (lf 106115557138589) (lf 123709622509769) (lf 1153058409375531192)) (node (node (lf 8412490009117514285188) (lf 100067638165556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042021443) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 1812111379) (lf 3457353) (lf 1812111379) (lf 1812111379)) (node (lf 11363464594523139899412) (lf 15705260122) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 15906709733)) (node (node (lf 88520954929301) (lf 3375485) (lf 88520954929301) (lf 88520954929301)) (lf 9150449853405299277976) (lf 12544200349672429617172) (lf 893009)) (node (node (lf 14966841503) (lf 10201735192) (lf 14966841503) (lf 14966841503)) (lf 105015911309471) (lf 9150593986187843240088) (lf 17249050861)) (node (node (lf 10920940896786378424328) (lf 109963377180726) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 125908377215173) (lf 192420978090074) (lf 3326229))))) (node (node (node (node (node (lf 1161964990027153412) (lf 3408153) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 128104984289447) (lf 125356540198966) (lf 128104984289447) (lf 128104984289447)) (lf 8412670172896167501956) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3293515) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 15436873824) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 119307817394327) (lf 3506557) (lf 119307817394327) (lf 119307817394327)) (lf 11585104750433446281242) (lf 14295802005) (lf 974931)) (node (node (lf 53330676293661) (lf 12886089792) (lf 53330676293661) (lf 53330676293661)) (lf 1144019871287689374) (lf 67626341212251) (lf 1153060608667254972))) (node (node (node (lf 1122437) (lf 3227941) (lf 1122437) (lf 1122437)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 8486430125394151096454) (lf 9371954918370892693662)) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (node (lf 104465886920854) (lf 2081002) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 7047028777)) (node (node (lf 102815008792731) (lf 12483338298) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026781) (lf 118761685827734) (lf 1876181)) (node (node (lf 3422855203) (lf 105563317338136) (lf 3422855203) (lf 3422855203)) (lf 141300197728433) (lf 1810525) (lf 8658034753))) (node (node (node (lf 7379454313395251101828) (lf 3506487) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 123158724870216) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 141302345490593)) (node (node (lf 1252030384833749010) (lf 3424613) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 66524279119897) (lf 1513262256791060552) (lf 15839617226)) (node (node (lf 2214830101) (lf 1884293) (lf 2214830101) (lf 2214830101)) (lf 95509714816837451367415836) (lf 66526426865737) (lf 13872528070709319761976)) (node (node (lf 88253503491431971867082756) (lf 109962437656616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644392003) (lf 68725718556701) (lf 1157563659344150720))) (node (node (node (lf 1695889) (lf 3391811) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 1486237360156401730) (lf 59930162520101)) (node (node (lf 7896026205551489900678) (lf 3408249) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288703145) (lf 1744981) (lf 130307900350637)) (node (node (lf 14832607389) (lf 13422878792) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401697964) (lf 136903762043033) (lf 2072701)) (node (node (lf 127005875314855) (lf 117659824472116) (lf 127005875314855) (lf 127005875314855)) (lf 97926090784102505085681668) (lf 139103322218653) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 138550679928886) (lf 128104984289445) (lf 128104984289445)) (lf 179226167271490) (lf 140202833862863)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968695318) (lf 17047486560) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7315529805) (lf 127558852591782)) (node (node (lf 119309428007061) (lf 1106053) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 103367511432038939215151174) (lf 1007667)) (node (node (lf 1297089473536073756) (lf 14630920282) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 1441222253865304120) (lf 104576584816600607743361050) (lf 140754602934462))) (node (node (node (lf 1122439) (lf 3457321) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 53332689952801)) (node (node (lf 117108525703317) (lf 3490139) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813337) (lf 14027448523) (lf 128108608659625)) (node (node (lf 120409073885339) (lf 13422862408) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 53332287348821) (lf 8121147479)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 9445602264933595545776) (lf 53332555816989) (lf 141304359002337))) (node (node (node (lf 1207006484530167812) (lf 3391803) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 106114751766697) (lf 136352864600136) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 141302345441441)) (node (node (lf 100615582834835) (lf 3309933) (lf 100615582834835) (lf 100615582834835)) (lf 66524279021593) (lf 941365585509941392) (lf 15772237994)) (node (node (lf 6241361941) (lf 16644087928) (lf 6241361941) (lf 6241361941)) (lf 139101174472891) (lf 53332287234073) (lf 16712016089)) (node (node (lf 99517145063587) (lf 123156577386536) (lf 99517145063587) (lf 99517145063587)) (lf 13624729795) (lf 123709890977997) (lf 3219847))) (node (node (node (lf 113260302041222) (lf 3162439) (lf 113260302041222) (lf 113260302041222)) (node (lf 33538930286629) (lf 15705227350) (lf 33538930286629) (lf 33538930286629)) (lf 129206509478091) (lf 57731139018789)) (node (node (lf 31338296188951) (lf 3506553) (lf 31338296188951) (lf 31338296188951)) (lf 136901614280873) (lf 51133264076821) (lf 139104127590573)) (node (node (lf 12819112095) (lf 15033491552) (lf 12819112095) (lf 12819112095)) (lf 9298023808193998979228) (lf 119311307448473) (lf 68726792364093)) (node (node (lf 1035927981128999046) (lf 15436513332) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 117111478853827) (lf 8265136760400524181660) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393167559) (lf 122610245099679)) (node (node (lf 29139004497941) (lf 3473749) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 138553766936676) (lf 105015777091751) (lf 105015777091751)) (lf 100344827939109294114947140) (lf 8121032805)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637226) (lf 103367511432038939215052822) (lf 13651140118577370775602)) (node (node (lf 123708011454623) (lf 1917073) (lf 123708011454623) (lf 123708011454623)) (lf 11806492703664571351072) (lf 121510733373595) (lf 2105473))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 1351139265865949220) (lf 15436611648) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 44535120437257) (lf 106390194929471084095537232)) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 66524816023607) (lf 14966972619) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977629) (lf 53332287348809) (lf 70926621139049)) (node (node (lf 29139809902627) (lf 15704719384) (lf 29139809902627) (lf 29139809902627)) (lf 9445602263833815416992) (lf 68725718605901) (lf 141304358772929))) (node (node (node (lf 1286277) (lf 3309885) (lf 1286277) (lf 1286277)) (node (lf 3691421747) (lf 119860995244116) (lf 3691421747) (lf 3691421747)) (lf 128106595131529) (lf 9445746397716005126304)) (node (node (lf 118209782161559) (lf 3457393) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 6107603027) (lf 7315693613)) (node (node (lf 10537361557) (lf 2080901) (lf 10537361557) (lf 10537361557)) (lf 139100906021037) (lf 119311441764553) (lf 141303956185273)) (node (node (lf 125905692598437) (lf 136350717116456) (lf 125905692598437) (lf 125905692598437)) (lf 55530236715075) (lf 139103053766869) (lf 3326211))) (node (node (node (lf 1712273) (lf 3375433) (lf 1712273) (lf 1712273)) (node (lf 11363464596172608782372) (lf 123159932829786) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 13134550210374361710628)) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614182553) (lf 12544200349672429731860) (lf 1135037413930401964)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 106115691372703) (lf 136904298930329) (lf 114852675792889672121417788)) (node (node (lf 1333122668064743460) (lf 17047126068) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 125908377182403) (lf 9298167940976408625308) (lf 3490067)))) (node (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 140202699579551)) (node (node (lf 83417800140907063963435012) (lf 3408215) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 104465954168998) (lf 16913318012) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 66527500738601)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 119311441649815) (lf 2039989)) (node (node (lf 7084274890716363292816) (lf 92369177608216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197744817) (lf 122060556427418) (lf 8658067553))) (node (node (node (lf 1188989886728839172) (lf 3522869) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 15906218155) (lf 17047224384) (lf 15906218155) (lf 15906218155)) (lf 99135164195684672269221896) (lf 123710025212121)) (node (node (lf 30238247673875) (lf 3440993) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 53331750395977) (lf 1117020816129425608)) (node (node (lf 1286173) (lf 15033475168) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 66526426882073) (lf 13872528070710259417176)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (lf 5570601027) (lf 53332555767837) (lf 1157564759124410592))) (node (node (node (lf 1679517) (lf 3440961) (lf 1679517) (lf 1679517)) (node (lf 3959873587) (lf 15705210964) (lf 3959873587) (lf 3959873587)) (lf 8560262138234951729288) (lf 6778806307)) (node (node (lf 118209782210711) (lf 3424627) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184567) (lf 5839151171) (lf 68726792429613)) (node (node (lf 12684894365) (lf 12080701492) (lf 12684894365) (lf 12684894365)) (lf 139101174472885) (lf 136904298930391) (lf 8389615707)) (node (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412161093) (lf 123709890928845) (lf 3514795))) (node (node (node (lf 3422724115) (lf 3490121) (lf 3422724115) (lf 3422724115)) (node (lf 11363464596172608667668) (lf 136354072559706) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 84122774184073) (lf 3391869) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 14832836821) (lf 7315726417)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866551) (lf 9150562459341049888920) (lf 17249050845)) (node (node (lf 97318121824421) (lf 116560447045686) (lf 97318121824421) (lf 97318121824421)) (lf 7822338331541218279556) (lf 192420910940246) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ea5b2c0250046008400f8837107a1f643ef882d113207e427c86a916c92ed616982a0976700940118021003e062449e8bad126213e44498bb18fb220b40fa4ba9804a008c01081e71712247412c827b107a1f7c44c8ba90e0e13e44aa8931175a24f40c48929175f0b6c1bc82a4975b15545d5c60b0a492ea6011802103ce2e2448e827b106e1f644738b9b12520b6c5ae82a4974f15744964ba58d4a2e8e011801f03f21d145b7cb6f105d2e8630b852a973b1cc40248025004200045ce871504ae097c48e8123101e1f2c40c8ba1031e1cac49884f911261f6447387a50e852e860c4893d1736009401088e70fb2224c27c8b7712612e76398828d10821f8c4728945173624a43a1879712aa24444868b9d173f187430f806e973b2444486852b084601bc3c9c37b0f252e6e3d38742973315542924b978fb2239c3a14b9586460c125c9c47d0b492e462e6859e971f09ec5c6c7e1107d0d861b080629717239c480883704f52e2616a82a2970f1f7c44c4b8589f2232646488d9112d2e0e3da8954970309ec5bfc89916fb230c41e4b7b9202224a5bccb3310752dde2aa85250c1625525bac6d31281235647488eb11a92dce30a852a96e316b43ba4b6f91b223b25b6c9250ec225425b5c1230ec604925b4c7e310992d9e12c8023004209ea5b2c931125a2d8e20d8b5696c30ff42314b5f91de110443fc7df10fd2d761bc895496b7106c347487391c621ca5acc4d709f12d5e2ab852696ab1edc2ae860b0cb12c7e58f883696a70d7c1db4b5185b20a8a5a7c259065e09da5a6c3e30ced2d2e2ac85249693220447a8868968f089c3674b4388fa089c00d47ed8fda2a2259ec49f0b452ce61c0806e966f231458fc90111cd2c264d8809b13d52b1e04784f68fdb2d0c5468ac714b22a3c5848b1f166e29a43f6872115092cde1138225132225bc49f8b2b00de12d423c84b70a56006c3ca878b01a20dd4237808701160c3c0d1877f02d2018a595c3811637187c3ca4ac796861c8c54647ed932225bc5848b1f044a24fc5a18a8d16560d64031846f00de1274241835513d60d3c519830f06421c3c49e8b390f2a1e5c3d6817b15162c6c56388e711d21f643ed883710be09e413b809d0136071402787ed0f9e206c0c683909657139c2858b43151a2c2458f86c5168e1e1c59e87ad14662cdc1bf8b2b14092d1e273850b16862a3458f899112de2d1c1ba838106fe28cc0378a05096e1e2c3d68b2a968f2c2458f8225132224fc24e806302b60c625a1cb1f1612089c112899112de24fc3af8a8f14ee11f423d8475003601bc0318b43026e0e040b38318968b0c640be859e96872c7c5848227132225bc49f875f151e29dc23e8b2100362d0609b859e967f2c843ca4b3d8f622a3a59dc37306312ce65848b1f0d8a2ce45468787061e1e345474b39932225bc3af8a8f14ee2c843c54b37963e26444b78319166e1c643e2879502ee12dc0374b37951a1f0c3af87950b3229da59ac8ed0ce62cce3ee88c89663030c1474b2f8d622a1a596c51309ee2c6658c889c96571c3c3818a8b15621a5c15b8afb0e892c8e3e5886f08192c7e5478b1f161208944c8896f127e2c8c546875f14ee04bc59080631653166c593c4ab0d8d2c8e5848b1f062a2c8c3c64b1f963e169453b875f151e2a343c58b238efa1b1a58fcb09044e1c3c3858703132225bc49f8b2314ee1d7c5478a8d0d8e1b443718a85163e05f41bf837500de281451984b90c3a1c9438c8a6913d62a2c15587a70d2e2b2447288e70fc61f6442088c5051e19cc05e80c307a626c41e8801b15e602940464b1f963e0c62592c7850d8d2c8e4c8896f16422a3a58fcb09132225bc1898a8f163e2a343af8a770b4a2c8630d861900dd2c7e4c8893f162e1b1a58ec7d9112613da58dc2a905560a845024b198fc6224257ec007038a2bf2585c5db00c52c26584831d12de264458c86cf0d9224fc58b8a8d0ebe2c2c53b4b19951e2c241c0831e962f0d645794b09932224fc5848b1582b22c4e36486cf0496127c0314b09932225bc584813516161b3a584cb0915161c3c3818a770ebe2a3c546831706fe0dd43648a0514661b8c15b8a8516231e9c587cafb15912c363f1884105192c264b78991062e05d43678b09161711ec0374b0994ee1d7c38c8a8c960f013c3e787ec960b1f2c04a87c98f92001a581c47d0d992c0604a809d15ff001c57ec04f0f9223d43f54afb851a2be64728af79216210257ac6970ce92bce37586e900c52bc623d8aef8c32166a576c34906312bae3698ae986721dca573c41b0a452b4639289eb0e46296438c8a8b0f622b441608a3295cb0f8c5234ae388222b8623b83d095bf1e2c3ca877f062a167a56ec11d15b7023c0464ad98ee22b5e3ed890295ab0f343634ad385c20462568c7af0f2e2a1c3d687b114662b1c5348721150a1a5c56487470e6214b42a3854b140a291c4d8841b159f035c2934acd88361a22565c1e70d1d2b2634b8740958f2b1c160872513d52b1e3cb872f0a161c8c5588742958b0adc5044ac3858227ea560c9fb157f0b2c4e04abd957a29a42a68a42957b14e429e8a4695772ae44fd82c113b92ae615882b713c12ade54e8ab58d2e2a42559ca6b0a722a12558cab11566295429c8a589567150c2998a6895632984538852f15152abe09c800900c5) (q (ReplayFast.packedGroup 6 0x124061892101de2ee405e8bbd06012d4615f82c9123a24645fb8b5098a32b5c44a4bfd91222ff2180c11d0042007c07d88070fb220dc38f891d187e0c841808954989f0dc41504c4d83ce1a2a180cc1b124a0c0460f4c1b86fe0c625c1cb8312512ee629f853517722532144c677186a20b2024c9350512012460d4c2992522d765ae8bb498372554488890d0f1a0e0c03780f38c3a1e2a024cc2901e601240008289050e032c40087cf1022049409180ef017a306c625c2cf058e246448e8bf71711306e3cb8021003e03ec40388090fb21f6c47f885f183624a44aa87b706f21ec449e8bb512a224741978b7098931a94623c9191887079c5c44c2981e624d405e8c28987f008c010801f01f609fc5d9880681e72534024800105120a1c06588010f9e204409180ef017a03cc61f8bbd8552310c4948bbd12a93116488890d0a4a149c150817d097201ba621c2bf176d31063ed88be987f008400f80fb100e1f6441b8b67176d03ce4a6804900020a2414380cb10021f3c4088123126a02f4488890d0a5a03cc61f82df0a4a149c15084b906ee01ba61fc94d12521c7c48e8b6704b20c8c61ec83518771f8c426830496732ecc42e4289926a248459c8289125130563d28c149873106c4a24bb3920220da144c0ef05122eca61bc4c5088930ce5ac8939184b18042924c1f8046008460f4289817a008c010801f0e120a243988945129a25546128c2d81f6201c3ec8837183d30962968c2d0a5a2eb4293893d083630925d9c0ef023a2ecc61982af0576247438f894c986b24044624c338042007c07d88050fc62104146825704be24744928b9d12a92ece05e80f3176630a44a64c3191de30be461880a967324d405e8b391813302449a4c2d926215142a4893d125a182c6154c098a5a255460489310a8a2eac49e4c0998121c744a64bfb905e2fec1ca4c2b883614a2614cc0912a9309e420885b9216216a612c54f1259308e3ed88e8901f23d44074c2191d223ac42f4c098a961544602c931175a24f259cc921056a03bc05e8021003e03ec402880710161f8c3ec87df108220dc44988ef180a30244a88c1d129a255401180211672307e13d8bb696732444486802500421c5412f8b38983b1cc43ce874298371e5c1ca4c09924204746048954982f05f41c44c0998121cc438c894c98132444486802500420a34604871504be253459cc4f9124a24c459c861d1695303e30a859e9813009401087430f5224f43058bad12622d6427e89390b4e167a602c80b0fbe23bc40487db10be04746028951181e255440487db10be302460b8390983318740374c178f4630563dc893c981f1e5c08e839118130c8419483191249301660489550f2e1eb44a68b658e621d0a3dcc60b0f1d03c647b881081df02f407780f116ca030c3dc8c04980f2d74488890d180e25443af8761127224944aa8c1316421e3a603cbd312a92dae024800116d5301649489210302301c5ae8929124230144a682df0541301649e89291242008c010801f0e5e30144a8879b0e86239c47687d90fba20dc4178c0f176a247413f8321076207d616d81f4981f2484494893d180a0474607892518270a841d18318981f2544397893d0f361d0c47387d9106e008c5a78bb51239301608e8c0b180a24746078259124a30461a78318981f008c010827b106e1f644738c0d8f4a2f82605c7b112a9301e494892116ba24a46038c098f1a2552603c7b712a930161af82d30761300e3b0892506fe2552600cbef00dd2ffe3d38be0974b0b545d2891883eb07d448c4be386aa0c625f0c72f0e851ee65f08189127a2d94061892101e203bc011802117c625343dc89510e3e24745ff833904fd2ffe41e87df11322ff65fc8bb897f71f744304bf9804a00845f547b98f7225525fbc1e712891ee63dc8911121a0e0c0378bf58c1e1e2a5f1cbe1031224f45b280c3124203c40778911121a1cbc4aa837f070624940378bef17c625425f9c8e90fb62fc642f838e97df183c5f6c7af0f152dbe0fa8b6f0e8d2f865b2811d01de03c40c4893d17c225525f5c4d509f12fa616c82a097cf0ca43ba4be58fba20ba5f0cbe1129a1ecc3c64be18e5e2f843c64be38f3a1d0c47487db10be2f725f0c7970f5e1d0c4a888e90fb6217c5ee892506322f7e190838e97bb0ca41c74bdb97ae25525ecc61308f616925ebc911121a0dd41bd892500de1d8430e895117ab1ec43c54bd38f621e32377c6ef00c52f4601280210e3a1c644988951179f16f427e4bcd92322f2e0f38bc985b60a925e3c4210a552f1630a8794977f1dd45ddc8e71763240447f4b65926a2d944a680f101de02f402480011776248406588010f9e20440918bc3123225145d8892912aa0b7c5dec37905412ec617f81811222008c010801f0716062449e8bbd177e247412c827b176220da5dfc55f05b22efc1504bc385c625145e0c1e705452d66012802116b12efe1c3860d0a492eee012802300422ecc383870917752ef62af87b30c16196429486550962106c25184ce97771c7c48e827b107a1f7c44c84f917731c744984bb397662ede38f891c9767008c010825704f60a345d4caf710692e761ba8aec96cb24d407880ef017a01240008b9d1242032c40087cf1022048c4a2802300422ea448c8ba50e0e25545d9892906f22ed448e8b650e12) (ReplayFast.packedGroup 6 0x25540fa8be10f4e316449441f592aa1cbc488890d0042007c47781f50fbe24a440580fb031224f44028c03070630044a84001887e030c49087cf129a0c0405e8001125225541bc81f517c21f763cb878c83eb0de4011801f11da1f7441781f505410c263528746800310fc06189210f9e25341808001017a25543d3872f0046008400f874311ca239c47787e30fb21f7c42688371126202c5fc80fb1262062449e8309100a247413f833918a90c26488890d07060dfc492806f0c1e1e2c3d7895106520c22402cba5054110fe3e7894d017a24d421f8805058e0aec166891d124224a45ed8bb4900b10fc05e83010f9e253449a880512521c0c41887430f2e2eda418c9350e1a009401088e711da1f643ee889309f224c45bb8bb9127920163818b9b0e1a0094010801f11ce23bc3ec87df1126202c27c80fb106224c221fc9350f9e253418080bd100a0b1c5ab8921087e24a44aa837912321e5c60a4919804a008c01089190e0e1c2413d8945106e20f43ec87df11ce22643a384f912622d2c5e64919972e00940118021106e224c5b3827b124a1c5462784f905b624c448c8b4b174510fe163895516ba1e9c21f4b5d804a008c010801f0e0e1c2413d8837107a1f643ef8807113203ec27c8189180910fe16380230042007c5e1874301f6239c0c081890fb224f441b843f04fe1ebc19c895096af1f3c4a682c70046008412b827b106a1f8c42087cf129a24b6398828c900b2014490892d125202f462d4b518ffe23d440c4b4b8d522d5a496c7cf129a0b3449a88051242247418080bd004a008400f8b4b12aa24b407d8181031224f43058bad087e24c44a287a717361d1c38384f911261f6443c8b5d0d462e9c294492d8f4e24b25a5c7cf129a0b3449a88051242247418080bd0042007c3cb8955125a03ec0c4893d0c1625145a58c490e8d2d2e47687dd10fa2d74295492d804a0084403880b17861f643ef8707112623bc27c89450e8e24c45b1892d0d52311a402c0bd06021f3c4a6891d16a200044aa88050e4a2542402cbd112520aec39889350042007c40280fb03022fdc49e843f0f321d0a21fcbad1262182c0128021003e239c47687d90fba224c43e843f16952fde15d87310f361d0c47388ed0fb21f744498b8312622ee649a887d17712016398802500422014403880b0fc61f643ef884d112623bc3a1879b182a24f41ba8bad124a24c412f83070eda13f25ebc7e111e12f4615d8731126a008400f8955178603ec0c4893d179f182c3c54bc390161f7c4778b9a916b23d445a443f8aba13f449685a70a56195c20484bd087d2d4649a8b5112522f0c6058950978724a43cb87cf129a0aec18080bd16ca239c47687d90fba224c43e89550f6e24f45c1893117732ee45abc92d18722d5a5dcc025003e1a8c61b4b5d804a007c204841b16ba24b25c1c02500422f3a5a8c7cf060202f43cb894d057624d40128021003e2d9447688ef0fba1f7c43e880b01f6062449e8b510aba190c496852b08122d76351844096a3007c010894d05761e5c5b288ef0fbe202c07d8189127a239c3ec8893126a25545a5cbad186624c23e7c301017a1f3c061892116a21c7c48e8b5d05520afc5a54b518f9e030c4908301000202f45c182a916a224a46278bfd124a1f8c4268bc3123a096438c8bb8978702f43e780c312422e0c5a88c28977325445d5c32f060d2e7e262863a97071f3c0618301017a2d725b6c4dd0bf616325aec9210e3e24745ae892905be313c492871d04b224c460f8b7f17f12d7638f891d0046008438e8719126225445ae8bf8969724a438c8c4f16d91f3e05e87cf0e3e247415782c312422f0c48c48099126240445e47cf926a0c044048b4b0f9d2dae38a84f896971564498855f127a008c010801f16d624a438f87190ea62f4448e8951112622643ec87df100e20f407d8c1f04fe2d3c0c0832104ae24941d8837112411f3e49a8301017a2e0c49489550e3e24743e7892104ae008c0108b4b126209ec41e87df11322d6449c86150a492d2e488890d173e2d2a5c1c935060202f438e893112aa2eac49e8b6b804a008400f818901f6201c3ec889309fa16f438c895096bb226419c87df107a09fa418c18916ee24f2404cb830f2e0c04010801f12aa1ecc49e818901f620243ed885f07290c065dc830090231f8441847cf85be3112077c17d070d01265de8774800302f40118021003e047407780490e061c3c00080c31242301c49487cf1022253416680fb100e202c3ec87df106e23bc13d8745123a25546298bf690230474603892916a21c3c0118021003e30b23e7cbb9000301245b588110f9e2004386870301de02f40128021003e000449a80cb06022d744a682bb01f6201c40587d90fbe224c47784f90e8624c43cb8b77127a1ea44948bb792aa2f5c60a4b5d860201245b588110f9e200400080cb01de2d741578bb696bb008400f80fb0e1e1c0c5868804860302f4604404981de02f402480c312422ee4180894d18ae24a462e8c5712520474010801f01f6201c3ec883716ba24745b38c3f124a0c8460d895498bb0b1c62dcb5d123931661bc8bb498af008400f82cd01f6201c40587d90fbe224c4778be117f21e744988c558e462542629c911121a0b545f082a10f3a1ea41c18951180224f25fbc6a512312ef656b88388603))) (q (q (ReplayFast.packedGroup 6 0x262267bc07300e20aa415882bb130225f42ad8cf58162046a679c329130933c631c877519df2ec445e4ced81ce0154028860b0c2a1c8c2f94ceb8a0a116a61cc07500e61ec461c4ce98f4a15343518ce518821cfa673ccdb08c133963d284c50a9a18da671c25704ed3386039807105520adc166898312fa035c2ad811899bf035c5e14cc78aa2331a073c05500a2039c4ce860b0c2a17ba66ec5430e7d336e20d899499b301dc038841b0d62158c2304cd7831218e266ac09b04f5334e2a08cd1898a18da422c8eb1089333e0e1827716f22d32666c0d705ba0462665c54b013630fc3a24cc980e601c415482c719912d4e03a807305520adc5a98986999325f4662c0d702312c962a582cd0e85039e4ce805500a2039c2fb86050be9039e032806701ce188c2c98b25132d32be1488847914a230c423410b821e042c0464c739306087c3efc1e71329039e4c5898d0b4e01cc038863f01ce33143ef8999130e14cc5968bff11ce1f644498ca3011e044c4be809b181b1c944c04b2d80e601c415482cd023225f23efcc0d1996262c4c68cc5133214cc39780e70bf2169c03a807300aa0144657897d199226743028c450bea1d14666898101362cb465180c31132260c3ef8379107a0ecc190834f18e609e2666c07500e60d7c1db82e70d4a25fa664c53309aa239447387e30fb222744498cb11946260c04d898118b22672606cccb1316263466289990a66039c26a85f90b4e019c03289910c4e33244c38caf12fa311460688e511ce1f8c3ec889d112632c46518983013631644c04c4580ea01cc15482bb188932be299872f09aa01dc03980710232044c17882a9011e25fc651889111261f8c3ec889d11ce143c3a284090d2a1aa46574cc98a661cbc03980710f523322665c98b131a33144cc85330e5e039c2fc85a700e601c4033806500aa01443cb86411322189c2fb87b1130e3326663897d0232044c154808f0e8620c46514cc7859a06243a18639188331044744cc580aa014438c85f70bea330e302899c86030c046514cb18e6632c2660c6ab132932de38f898081cf262c2fc85a700aa014465b89910bee039c65dc7191331039e4c6852f017a135403b807300e21cbc5968513011e227407387e313022244472809b09ea2e944be83d3130e046c17882a9197532de05e898b131a13542fc85a700ee01cc0388cb7130233044cc872f0a66144c596889d011e026c3f1897d1122239408d84f505520f4c3a2869508c61a8c4c44cc180aa01444ce86050e3217d265bccb701ce32f638f899881cf02f44c684d500ee01cc038806512b21cbc2998513113a1f8c44888e509ea0f4c65e80e702360aa41768cba997b0f4c4c685331972005c067897d197a26241f18cbf8e52264a65ec98d0e5e01dc038806712b2118c22d86950856316c3a24cbb8e8a25fc34a86a908c6262265cc07300e201944ac80e301d20b5c08d4cb7817a2634047871f133214cc596c4d50e5e2cb265ac1f511c932ce34b89989963030c2894caf88c22622656c3e309e932ae3cf87709953181432b4ca789aa13d2604c07500e20b8c6044ca588121172651c4d509ed2e8e5d1867498d301d403882a9057631a2650cb370ce9327e0f48692993b07a43474c9b8d2a1172431c4810b491f863f08862993313542de84f718a21de264bc4c50f3e1c0264ac0c31927097c1474ad795ae231a648c07500e61ccc4c1899d06f21ed41da4c8f8f5613143804c8d80ea01c40f3821699170f843394c899662260a643c4d909b62bfa642caf9051d320e488809301322bfa3e6c8f70f9932060c4839698ff08c41cb4c7d84ae0a3a63dc07500e60b041588c45130d31e604b827898ef0c8c1c84c7585820964191827698e709644c24c718d6a1a223f5c7eb009d31be03a807305520ac41d68371130531b639589810e4e264c38e89990a5a319c34e89890aae15bc4c6897d058e2f8256ccad911d131ae1ba83b298d3087c0f3898298cf1d1c16082b1058a261c4c1897f18cb26744ca8c6386f231860f38c0698bf135462ec09b09ed316e35a82cf12fd315e34e83e30ce531561668c53933a1edc4c34c4b970a19ca3e5c3d308b91f263e587c89893264c623c7291301311661c8982987f23bc5c384f698730de41da4c3786721e743ba4c33813609e2616c673119213d2614c7050386305460fcb790ce93056384809b03860b0c13d488191ea22021b4c3cd093610121b3c36900ba0d9a605c2db1813079c10f436186c60d82603c2db053d30160cd85e70ca9300e25383fe9803158c2b98a6897fb129c2024bf797ee271c34d8a4897ef1a9c34c89d097b70b0c01c80fa961717745854bd786f21e3a5e8c2f1033a04625e6c4190d112f0e2ad85269773106c2934bb78e5e1d144188b9a974f2e6c498483f907e2f5c3a04ba585821ea45f04ba3966e1cfa5cdc53317f12e5e0f182a296ef308c39f4b678d461cfa43ec8d910f92d763048b57882e14a25a5c02300421cc412b8b8b0e8524660f482a2921b17ec31c48a188121a4a426c74710632dec473482f8fc6227428747cf8f422baa21fc8eb11410c0658c850e83eb242c44e4001817a1f3c4a6843f01862484625843f018624843e7894d060202f4011802100021c3c4aa81f5123a09ec41b87d911ce2f843cb87a7125220161bc878c83eb) (ReplayFast.packedGroup 6 0x154c0f48cc90e8e239c47789011186231444988ff1016265c67b89811a3a261411381b31a4a1c9c37c86c89a4b26044c5872d0136074407b803912fd33de394872b1326262c1f186d309ea1c4462b4cc985523324167898112fe073c6464c4991d2266c3cc8ce101ce169c4c187311a4a2654291841b1312312439f87410a8e33dc4c54c498a46106c4c4898300e601c447388e51202242c449884118920aa467b82bb0562262c4be89810a8e046c394808f1326351e1f184fc989302f44c187310f320a3c387825719fa31226a0c2f1075934ae36989011a8d3496073852491d323a44ce4d0b87c6264a66dc08b063123a62d380e70bde17444c885d71316150c67087a51a5623a447588bf1a4a239448588410a46149405e8cdb01ae260c6858987056e0a3c696c2571819342e3d8878f16a60dd46854cdb8f4a150c4be8cdb17aa261a66dc1890c7a131466d89889a4b1e9439885250a4626744c189950836349406b8989130e25f426281890c7934ae2a18cdd0e8e1cc4292899d1306349406b8d2c99c31a8c6a089888bdf039c03b807300a201546958ce10bde17d45be899c99c31c8c6704cd18a6e3342670cd2b01ce01dc039805100aa17cc32c8d4b01ce01dc695807300a201542f986591ab6354c4c68ce118a5354e6a989931a56014402a85f301ce01dc03986591ab61a5c4cd87970b4e263c3af86d30ee2240c47588e9055201c46a6873f0a7e25f408d80b113020b046294d5f8f6e26726adc0e700ee34ac039805100aa17cc32c8d531326356c6a48cb29abb044c4be4d5b81ce01dc695807300a201542f986590f2e263c4cd875f1aa6264c2d38d5b131a35346a48cfd1331356e07380771a5601cc02880550be619643cb898f13361d7c6a989930b4e1c7439585230a4a26644c08d5b0e6226744c189950f6e035c20d898712fa26246aacaeb0aa635526adc79719f935660f2868a9aaf34446aacbbb0e8d354e02880550e421c9c2fa4d5199ee33244c14d4f8aa61d1a6a6c72f1a9726646a4c7b31339351e47f87709a8b1a543518b611311350e19c87749a8301dc038869519cd34fe0738d3096c301dc0388b609a7b236446b4d3b898a10f269cc6a30a8e34de39f8d35906213d25bec7af0cb1226644c8b7d04f134ce1e984f49a631e2c4ce4b53855231ec5a989809a572674695864901ce1e2a697cad90e7d34b64be82cd130d311662289869a57014402a84ff0bdd34a64ce8d278f5a1e2a692c7311a36260a691c6a90e8d348616387429a3f06243d48639188331043a34c69859e31a44bf4d1b8f622f5a460c8c3118134565dd877a8c5302f414740e781ce18a4683c71d133134161bf878c99ff02f428b47e38fc621041474cf989ba32c23ecc8370fb233b641681f699d723fc3ec8cb990ba0e3a3edc1891962190645d86388c7f1ed403a807306f20b7c1da46299a0e34144cd862919da263407385a700ca256465c89870c8233ac31f897d19f223a43ed89031a2a260c62c80e3011633fa68ac0e719da26346838cb9130e1904675863f12fa33e447287e3113a210439785f919620aec0618d0d8e2a0a3a67fc07500e60de41698aed075a261419087610ee933e6397807500e233e439f82bb059e1a544c18d0d12fd18fe3208cb9130e33b44c6872f01ce17e42d3807300e202c4174811b0c7e15bc67f4ceb80e601c4296853f12fa02c4174811a8c8333b44c689810c82264429c8cea8c8332e44c386290b4e34144cd8d071a2a239c3ec88ff1a3a26141ba80e700ea01cc2e68641131e0ecc3af8d1986421dd2675ccb9130e18a42d38d051336341c4c08d1511ce1f6447f8d1b11d21f6c45f883711ca1f8c44e8ced131a1cbc2fc806700ca26443118ce90c72164c2ca89891a32260c675870d0ee21b44363899699d733b44c680e70bf201dc03980710a26143c65880bd081225f42b78ceb022534664cd89811a3a261468c82dd12fa306c19087750e1a1c3c28980ed04f134763b0832f0ee934661bc899b00ea01cc0298051076a34641d64d1b9302345447387d911fe23943f1889d1972261c682899b19da26343978d070c5217e42d3807500e6019c032805300a20aa41588c7b130619043c489910c460eb429c85951a330c841b6877518261c3405e85129a2b32e44c38ced131a1cbc683862901ce01d40388cf905520ac41628c7b130625fc32089910a721cfc34a8d0d9816265267cc72f00ee01c45f08ac90e8214b429e89930d2a33e265ccced131a1cbc68380e71a2a23fc3ec88e7197226041608be11592343265ccd1511fe1f644738ced131a1cbc683862901ce17e42d38d190c0a264429c8ce9198e2f844c4897d0ade32e268ccd1511fe1f644738d05133633b44c6872f1a0e039c2d3805500a2263c2f9875f0c7e32e45f08cfd1a1b1d0429e89930d2a34344c44cb9856e0b34596898312fa033c0588cb89a2b169c682899b1a0e039c68a877b0672345e39589809a2b1b4c689c727132534463b08be69a1f1c343ba4d0d80ee01c41fe84630a5a15bc5f082cd12f922ee0fa88ba9a17324c4c24d079a0a266c6838d098f322662683c71d01cd341667680e700ce01942eb85e10c45340e3d089869a0332bc289462999da039c03380650c4e17343144ced99da267267fc99119d2262267ecac919f71b4c56c4cf996c2)) (q (ReplayFast.packedGroup 6 0x36866f0874299c3010408d4b218d8a168a41cc8eb10711bee0ff868a875305541d840e599c203941d38dde81cb039437d8ddf06420d3c1d48a6314ca039434a8dad13fe25a44c587b50f6e298452e86a31b4229043ca868908362c8452a8ab114ae2f843af8de19b86239a6efca6501ca1a544b4898b0f6a298452e86a314821e54344841900de37760bb83189bb7137452a4dd9844a0c5a6ebc14f0ee9039653280e50f193756307879091af236446b8c969ba717e43c843eb888611141dd83ea9ba3170c6e7c3410ee9373604b834104f103960728a648fe7013c45b87f29b9713742874dc98e2219ca44ec1650ca503963d887b714c629646d689ff113a298439880e5148225a44c587950bf233a42d68b2114ad371e2d68a56913b299444e878c9b8b095c39980c3055e0a4442385169b7f2ec444f40e581ca338269fcd3f052136f60cd83b29b6b1f9c3e6c7cd000d30662d3859a81cb039415482f314c236b44ff873105ce27943cb874111ca242c420825705e226ac5988c189b63013c1f387ef10d7238c43540e581ca33863c68a6491ff02240ab80b8906f06bc0f0480b80820442072cdad13fe306439980e5101623fc52d83a7113a29843cb850b1b621cfc472890b1082239c48088370e52279415882570756338459889aa99c327fc4f282570d7625a449980410222023c13d81b5043a35a40f88ce1082a1a226b4c1b1062d23fe07287971b5a27fc60c87330a1622745308db10e7e29943db88ff14b133866da801a91ff239c48088ff0f2e25a44c587b114c61b4c3ca8b2114ae23163af85ad0ee1202e07287971b5a27fc60c87330a16231435d872913ca095c4058321075235a2405cdad13fe231439489e504ae1aec072879718321ccc2858931131624cc1d68181113a29846d882b10e7e239c47288ef1202242c46188371082202c6708221036a075c13b827b0522053406180c5135602840cc87f900c6238c24187ef009e0cfc53187b114c9231607287971b5a27fc60c87330a1636fc462832106920ea44f282571ad322745308db11b421cfc47388e51202242c41b884104ee06d4110829100822cfe06189aa918b296c6df80e50f2e36b44ff8c190e66142c1d68181113a29846d8873f11de230c4058ce1044206d453288e7120223fc462879712d2262c3d887b714c6296436986750e161dc42d68b3f14ad338601b80411356030c15d80f881cb36b44ff80e50e52279412b80bd0f2e3064399889d14c20ac46428740913b1ed453240e5913a0e9c4b48c190a1636b466d80e902e62bb44f280e5075602f44ff87331ad229843cb8ce09ad301042bc8dbd1ad1227644e8a649b87240447f8772913b296c6df80bd0f2e36b44ff8c190e66142c4b487b50f621edc5308a6315621b4c39f88e711ca240448588c5108222746e18675036a088402089ab01ca0aec045829115da095c4f24dc38e22144c6e0c5f90f2936fe35a8a5c9b7b05cc18c4c1998322992323c6470759306660c8a549b7713343294db98d7a158c3ae4db7844e0c5a6dac089063133861588ce10e8136ce1588ac898332cac3ca8969131630626d8ca6114aa14b4558853f135601045e84daf87a612f422d4dad85b60a7c0f38a5c9b571b4c3b94da98d7a1d726d3c47907a1369626e8a569b472ec44694b15863e2c5418b4da185520ac44f28d9f86920eb2379c6d10d911bc637880610de521be47a886e9b3b19d433d865d07cd366e0f3829e9b3328443998a749b2f27e43998a189b2b1cbc3988a009b2707a4153485b856a0624658839110b622726c8c903117e170c3ba81490c71363e381870f0e8617a658f82768bcf17ac2f480628bcb17942f380629b1b14bc6534d8b86ee034c1504d8994460ca451c4d878f46350a6c2c25f051930b626b85411859237646e87169b070f8c5224d81806601ba6bfc54109ae32b26bec3830f1d35ee12c825713f135e61c1861f0f1d35d64bb806e99f705e42954b43879a1202449ccc9133623a44cc87991aea26742f78cc9133623a44cc89930ab21cbc07380531226256402a85a70df21b4c6bc85cd13161354299873f19f6239c472870f0ec224044858985132e224c42084f70d921b1c3ca808f062a2d0c1ba837f011a261c4c180bd056e0a3a6bcc99b13321cbc4c885390e7e239c48088ff0ee21d844c28d778f2a1e2c1ba87c69aeb264c4748cb299f733ec39f4d738da61dc26b6c4091ad935c612c827696a71ec41548b531872260a6b7c4f5119219da6b6c0bd0a2935ae1bf82a69ad3046408d808701d1359e12b8b3091d3014402a8d670e3223a26b3c0e71a5226726b1c6d307c61dc462884f4912b23ac44a4d298f661e2a683c8c90ce523a638e85f6918f23ac463455991d226642ac80e71a51156668388e91332263402880550ab2157c2fb4d079ac623a46834d658722309c1474d6381ce23a44cc807700e6014402a85f71a9219626a9c2571a860aac6a94d618c7e267243dc8eb10f523a6474898c9ab7155c5734d5392062114147484990ca212269fc0bd0a55349605e8c7c99ef25f4624c0d7130523a647484ff1891338612b8c8498933124664c77f1a7d312647480e700a201542fb86491a6123a64ca8c4901ce149406b897d01ba02f429188e913361e64670873500a6244c4ac80550b4e106c21089890036) (ReplayFast.packedGroup 6 0x6fc13b486990de21a2734c7211559399e40484f4905f20bc4724e6587d2027c3fe886c9cc7398c52c8531148d398e2978537148139862d484f69cbf1aac5504e5d857a0e3a72dc6ab0d6e292a72cc6ab0d11395e1fb83d09cab0c8413b4e538fa61fea728c12115fd391e4458e470b19393e5428e4d94d617ec53c4e4b931e004c0078011114939261e284f5085e122c71e4e478a1e38fc44681231c8b096c3e888129c8702040a081229c831c645564e3f8cbe001a71ec3e9164621a25a8c11f0242062c5a880c69c77197c32e84f519460f8c04a80069c73062c71bc7d7103d001e206800710e938d612c8b7b1766223413d8d710cba197c04e809506561f243f58e338b7638c61f284f49c5f27a4716c5fb13cd38ae40d818a9c5313742894e279c4e0b2c16089be9c4f271416289e09c4b389415c82c513b938964df82b11381256e191895a9c472a3c53a85fb1505388654585ad14fd387e30e861f0025387625984b908c1386e1138b149c3338644e082cf1345386615d82b9133d385e0bb813a9c2b2a3c2d68a829c272a6434f89da9c2312dc367890f0451383e3b08a229c1b365439f4e0b897212dc1e84e09806a00c42934e07897210aa702c75f14f9189654485ad14f91886312806d0c41380e03580690c4d38063b08a289bff05ec0714d018e1a1c3c6804dfd9bfa37fc2a68553136137fe5238551135137f654589b90a9e293a4bac3ef08b525b64ba896c9bf705ec0744df98d361a9454a404780e2011a6fbcdf713820ad44cf4df785920acc4d14df18da62a4a64cc94f1332018a608c9af0186280a4bac97514d214fc4d8459381ce17542c9497b81ba0a824bcc75f0ec2286a4bbc251048a08e436449758a7215444d6497391c214e400d4971914a16b447043f3879a0fcc4b1496f8d161a4c22786c292db2a2c538853b137125ae4f589e70a7227ca4b4c32f0ec21b4c4ae8bbd0ee5259e02f813892cb00d4019869292c71b1c48786f883b706bc0ed49618d4a1cbc3a0495f93420b944ee495d83862d3a2c9c5930bb2243c031495b84b2256615e81c304ed254e159838e927711f41e8490f8d8e08fc367490b83120b241cb41db8476076a480cc27071d23ee12b8df091f314bc64c401b926e006a47ac93311e923ce49588f291d7248c47548e392a6238a470c93f11c1237e4a788de91bb255c46e48db9296236a46cc92f11b1234648f88d09187245c46148b7928e22da457c943115d22ae48d88aa9153249c45448a59276229247bc371182101be489806e90b3244c42c402f804e00ba41bc02b106d011e01380468087009c0214045804e0112037c90f00dd004e009806e80230044037400f801e01ba00dc96b003523d64b4801a91e7259400d48eb92c2006a471c979003523864b7801a91bf25dc00d48dd92f6006a46dc975003523664b3801a91a3257c00d48c392b6006a45bc973003522be4b8801a9157257400d48a992c6006a452c96d003521664ac801a80d301a400d4035806a006a019c033003500be017801a80d701ac00d40318062006a027c859009d001e42c80069007216440147fd90b21ff23eac8b70fa9221e45b88868faf23443eb47d391a21f4a3e8c8e30fa1209e47188268ff3238c3fc47e991c61fa2441c8f71105209647a88248fff23d43ff482191d62082446c90111b9125e4808496879324041e447f592021fd20a9c90102a5222e48088aa909f240442748179216205a3f8c90b0fe1219648588a890a72194429480d90ca2032042c8c30109219e46188ae9067230c452423791b208da0d5c8d903551d9647c8764904b23cc3b2482391f61d9238bc8e10e2d208646f8716902f236c38b44979116125a3fbc88d092d0f2643383c8846f20cc11b41ab904a06aa3fac82303551fc641081aa82a7205c0a940858fee0212027c7f5009d1fbe3f7804e8faf1fc402740078fae001a3eac7d5000d1f4e3e980068fa31f44003484185762102667c6a1199d33f63cc8cfc99970b1c6654cc78f52331a609c37f182537d616e8d8a980b1eec6024c7b855231ea5a5c2b116952ede2998bb6974b14e45d24c1d856e3072568c7af15a1028601080a08147008405141cb8046072a0e3c023038d072601181c887d300941f443e7804a0f9a01ec01f007900ee00f803a807f007c01f409f8042027a41bc23b106d37be03a8dee980700b46014c098d6630225fec02d17f910ae01a842a884b00d42124429806a10a2213c035084d100e0168402808f00bc02344d380ee134a268c07709a1133e03b84ce816700a405940b7805202da05ac029016902e601480b884a301d4128425580ea09520cfc073033d068e03981a2808700bc0214045805e0112070c03101c1038e01880e283df00cc0f741eb806607aa074c03101d10ffe01683fe817700a405d425380ea094a0d0c073034107c601981f083db00cc0f64405805a1012200c02d0801101e016840683c300ac0f041dd805607720efc02b03bd076e01581da91ff00a447f4b4389362d0a1b4c02d06d12106398853f01861d0c472890b10820a4a6f9c53f196137c63898261038e19d26f7c23904a537b60c482bf072137ae0b385f71bd301841b740e581ca0dd45324de7808204626f2c47b0b35378e23d86cc9bc3108c3494ddf88f61b1a6d6c47b0975039653287dd01c9)))) (q (q (q (ReplayFast.packedGroup 6 0x9ea7f9cb7b111a199427a4ff1833a0ed27f7c69f0386328665087409fdb18440374fb79f663edc0d04feb9fc6006a6b2c029004e046c08b8181017a35927f4c65d0cbe1f2275dc1c31d7609ea7f3c059004e00ac12982209e9b0f8c5a6827b0e223d327f2c61d00dd3f8e01480271da93f8620d88b69fbf18042cf8f7f18493f762de893e9fb719747ecc65f15fd3f5e5998e8a9fab1ecc4ab4fd38e662cc27e8c11b022e05b40d04f0388be3c0c2314fcf8a5e062462f8fcd901218e27e5c3e3038635ba7e4c6190c3601ba7e3c09d1f8b0f941ee8afe9f870e0430d87949f831b4c4a14fbf902e23f258cc52f09aa32c458c8c5c9f7b12dc2d14fbb8bf2349a7dcc17507093ede0b7878e9f6b04447d9c17103413ec63d58cd09f5f1b7c19d877a9f5b1b9c37280629f57135429a8f409f5317e4287489989aa14d404d889909f13e9e18c823d063d3e960b586529f470ce415e81c31f3d3e863b98771067a0cec24684c69f3f231c41c86751f3b1c4c13b4f9b86fe0c5a7ccc48707cd3e5e3f6876314393e563b087ed14393e4e4c88011001e23827c8c59f0b4a059c24e80629f1f197c12d882095fb06f457e4f8d867e1b7c3b94f8b8cbe096c4464f89865e16cc5bfc27916fe13da7c3c61d0f293e163db87b89f07154404984db1f0316f47434f7f82e603827bec1e705c608726e6cdd10e1e37327bdc09104ba09e27bcc6bb1eef010422f4f758d3e1d027b9c011002600c27b8c19d023520fe162883e9edf135c2c64f6d91ce1d027b5c19d07613da613c84ef0e853d9e2a5809b1a423d9658f82789ec714cc74f4f618d2e27427afc6011ce93d760d481c89eb71c747acc71b14b5090e12182509eaf23f4432858890a7214c4844717970e1c5a7aac19d0ca930ce15f8c329ea7112c1e584009ea30f3c25a84249e9f195432d84b3099d3d365bf84f89e9718343048e968ddf01cc03b85590cad1bb637686ee911f067416e83b081cf223c039807701ce196a666c19d0ac23332042c4d704b202540908084911f01cc03b8658898f131c027888e9d9709641968eca960b2c143f54f4987ca1b547454f478b6213d27a2c2c5057a28ea7a1c323071d3d0604d84f89e7f15745734f3d8e22143a79dcf351e721fac2e086d90ee13ce62e183330ee93cde43587ee9e6b0cc4799c6db0ee53cc621f88951d3e03b46514f2f87a63632767c895087e23046518ecf1d3d3cb611987729e570b24794c18907293c9e1e6849b08013c9638d8aaa9e473b6c68e4f218e4e299278fcd8514213c765f281f69e371fa43f74f1983b61b2278bc4d709e9102e20584de9e2b061c0a786389e27070c0fb43eb8fde21ac1f54f11977a3472787c2c318653c365de827889bf137c2874f0b9a3a33bc31b4ebd857e3af2784c4d50a1d3c1e3588acc9e0b1b1c3c1859a9cbb0c8c72e4f038962134277acef50b353c062de8ec51776347277fc4c30c6d3be62d78ef89c6f18e431b818b098638da77ec3231bd93bee29b84c519a2052c31d4ef9823e163277bc03908813bd60bb85a29de718ec24686389de339d44da4eef8d122a42059c157011202ca776c84f10b93bae3568acc9dd306dc13d4c7984b20cb463c4ebd84b23af2092c12513ed32061948c809dcb2604007801300222342767c0ed0c7138d629c8a749b8f16f46e341259d9e276c5328125058a3ba2092cecf13b63b9471a408181020492772ca651dca3ba638e8aaa9dcf09641824ee594ca0cbc41f88b18e4e2a622e4c5c90fae22c2771c013001e00444554ee180fa028276fc01111bd3b762a88d2096972d2c4904edb920e230431c4ed98ffe031a56bcad70ee5138603d84e10a250006010801f000203da76bc3fd0d093b5606b81169ae335c47358ed3836e2bfa768c4e10102144a767c2591c6a0cbc17f8e01151e16f4766cd1d187730ec47e4ecb813a09f2764c4db012a13da763c6dd15fd3b162a187429c6b38d44fb4ec38cbe19743e64e35951e38d45564ebf8102032a75dc83d185e2e1c41d887d1666026c2a2803907c63ab45ed863508893a660d882289c6b3a6471a8ebf1d753b0601e81f89d7f276c16285430e86239c5d98e6b1d3a30d447289550e1609643908a991c26070c33b827b07ca0f7404a87eb0fe21f2275ec3231d4538d64ed8e351d771c645554eb989aa29d275bc899194538d64aa82c50a861d0c4738e351d093ad606b8bb89d673ac40f4852b0c263a5a5dcc56517713ac60f484231d2d3abe08e859e9d5b0f8c35084f50e222d32755c3c111193aa63a188e716f63a1c27e8e7b07ca1faa71acbb3186a150c12c81c30d3e13ac71a4ea789b6025474343d989b20f6427a4ea587c619ea751c09b1bda2ce413c4ea184461b2274fc4d50a253a7612c832d1d37027413c4e999d1e2ab274bc013001e00ca74ac03903f53a4e03e81249d2300e42224e8f8e46299241fc1c30d3e20fc6b84e8d986a3a2e0e1867a9d1312dc5a14e87987e1d0a742c72115313a0e2df85bb160d3a061628e6b84b239aa275c27b0e2213ac33b4e7f8d4a1d0273ec1b7037e321a5c0c09b1702317273dc4d909b61f2225fc5bb097d31762a28c5c89cb13943e84e7981ae2d8a218c431085e18da73bc55b1ceb035c2924e73811e0c8c13c4e718b5612fe25f86369cdf06d43424e6d81ae0a82735c32b10df) (ReplayFast.packedGroup 6 0xaac006800b003a002447187a3067218cc29685670aca156c46f892f12661cc460e85bd11ce23947538b7b17622ecc57b8d870ef609dc74d828f0e1a08cc27a80c907be19b658388008c67244c4958339020a24fc3d187e3122e248c12b82ab0052009c006800b0012044c05e8d4711be1cc41478843108a21245d88bb310be23c413b83911d8a30743a088f50c661dec393866d1285351e489892b0672041449f87a31246095c155871d126616f46a38d870e06354a6a3c2570556240c422828a99d733ac6a14105922624ac006800b001240ec47187a112ae0024006800b1a8e006c3058923020a1cc4694894e820b0024006800b1a8e006c489892b2076238c19c87e3122e15844918257055604143af88a5184a02f46a9c901051d04164918257122624ac15580090016003481d88e306721f8c48b8d47003615846b289570c16414c05e8105051e354c42188490b4e2ecc4788c850caa24cc3d98f6911bd414e19c85610052009c006800b0012044c5d68c25030224cc45283910b6621745d88d42a077255c004800d0016351c00d8ea38c162fb26a3cea30e323a8c4ab87b3001a002c00488e31a8e1d7c45286050f15351e489892b0f42244c49583391d46255c3d9800d001600243f189170a1615dc6a382f71156248c3998257055600a4013903b0722060408980bd1bf6354c2d38654a0770ce442f883904ee070c81d505184560c72769c1bf1da53a6e19b8e9aa09f2f846108390a09b41340894c77855631da826c9230e66095c489892b055618a2824c18107213a8e489800d0016002446f892b0f4e3a8a820c2ab05193a8e489892b12460aac75189330a662f844728af70e662aba751c9230e661f8c48b8257122624ac155800d00160024273856d203e238c19c8c850b4e1734452875f09ba1c7439388df12861e7461b89031072308c41082770cc61d026a3c029004e002408b811b02da03a2642c02d005214223f1c92304ae244c49582ab001a002c0048ea311be1cc4820893f0fc6169c82488e3208623d482589370a7e248c820893f0fc6169c004800d0016244c49582ab04ae3a8c46f87312092238c82188f5209624dc0618d47190a3482825c02d0052155428450499246095c3918933122624ac155800d0016002475188df0e62351c57d8b249a8f1e9c49547e3801a002c0048ea311be248c398891304ae24ac15587e31266026c2a58d47114a135c27b9047961a2242822c21d1235351e004800b001a244c4958ea311be1e9c820893f0012002c00689131256248c15582571d46237c39887e31266410c47185d10a96026c0758b251d0e239c26a8b7b003618042cf8f7f1a8e23642ae8c249a8f351c3908942a0871e7419c8f668fc7410449f800d0016002475188df12461cc412b891312560aac01680292086229439185cd11c614243ce852d0aaa348449b88e501861f8a821c957208224fc491800d0016002475188df0e62244c495872311c61e743af8d53017a030c5d6801aa083003400580091d46237c49187311226095c49582ab0aa21ea457d8d209fbf0ce404d85bd0a8a09e441e8839170e240c27b870d1b0d3a8e489892b0012002c006871911c60ce47ef893f0f46248c12b82ab1d4640fe38e88f4a07b1e844954fdf92463f7c49b80c30e66095c489892b0556003400580090e321c7447189330672026c7b84fdf81d6003400580090abe1c74499903d0b4e1c6447185b31fbe229281ec91312560024005800d0e32238c19c892304ae0aac04d82791072240c81c903b8e36250a81cc7a10da61dea6a3c5491a8d244e48989569d77026c75d4f4d83861a847a650379e1a1dca81ac1eb0d2540ce25a8692a0631b7474584910ee140be03e81229e670cfc799502d85e225c2815c743205332d428a50278c7a03ec262803ea047026c2a5801d199613e40a8849120430d1442ac7d710a9407e004800d00161c8c47a50198b8a1dc27b8c28f17532ea413c49718052009c7b8494b8aee3dc2489c91312e20dd41bd806f0016252a7e4c79b05623c024b8c0090016003480f891312461e343cb87b70f6a237c7e4897088cf0ef423349718e6224fc004800b001a238c02b88a51c2e25c43af9021124e408c81288d105623c0467e9018a04b00a401582850e520aa467e8942a0470024005800d11c6016402b832106da1dd43958729120624cc4a18c230d2e3372810c731001a002c0048aed0632234419082b10eea33f4481894318461c9c76289329fdb183c7f6501f92261ec4005878d06ea0dec037894b9c22252a348c691128d244e4898922a02f135c80b501d8e622abe12b828c9227002c004800d203a2344489805900ae016c3ca878b06ea0dec3cb87b70f621ed44938aaf127e238c46f87610e620ac478088f50e4e250c67e85a70b3e25c280ec02900561e543c5839907360a121a1c7d710aa0d0a80dc03f01ed40664a1872711e9405e04d8f889d8b1e6c7625011801a002c004861b0c3e404280ac7990e82404e40b88e4a023229426e8936a01f0d2418b500d89ae13da805c5fb19a140261ca8149071d401e245848d194d401680183910296051c651500382a2053465150018aca14927ffc6050f1d3ec62fd8fb09ffb0cbc6d04ffb8f2a255a7fcc1c5066a09da7f9cbb11fe61dc27fbce7b102e19a427c4ff589e6)) (q (ReplayFast.packedGroup 6 0x251c154800d001600246cd82a111561a7c167873f122e1cbc06b801aa0e304144a3895706f2366a835c1051b3622da808c21b12860aa40828029001a002c004802b128e41c48358d9b11560b14808506ba0d641c6154810500b2009c015892b0596246c837c1e72057094c10b5011923e1c9414288e306420d243698913124d086e082800d00160024394871b11a2237c815821b058a246c70bc1e7116d086e006800b00121c6c46f87271266041410d85470a9614cc46c891700363ad445b421b8436255a68cc6d10d8d086e005800d00121c6c46f872111c61e64837874311ce2ec483c88f316f61c9c499872911a20414839821b00de37d4461809b09ee4044838421b80120034005872911a21c6c46f872111c61e648398d1d1152086c082805720ea1e544528e170ebe346460d50798436003400580090e36237c39088e30f321ca4468805900ae0e2c1b7895720e6344461b88a90ebe0c644529077826a01bc83ac6190f2941ce10d872712660024005800d0e42238c2de85b3127e22943028794a057255c006800b001240ac45b507184361e52815c21b020a0a7c15482a7017a41bc006800b00121c6c46f872111c61e64393893320e224dc26a8533114240aa838c21b020a0a9c34985210f2941be004800d00161c6c46f872f0036086c4ab8f87163601ba10dc00d0016002438d88df020a086c39789470036255c1c1806f08461874836c69320cf0a74295421b801a002c004871b11be1c8447187990e522344833906b12560b0419c821b11562fcc73f421b80b2094c082802700563f9c14b821aa0d71d6c0825067801a002c004810520ce41a63ad88f2a0cf1a54006800b00121c6c46f872111c61e6439488d105820ce45f98740a0cb255c1bc87b8a0c70b74830c0d7189d417e06b8561184941761bf8794a0a714cc5f0502d870601ba7f6c105001a002c00487a70f4a23cc4ab893f1fda346a6a3c38f0ee62f7e5d8885c92470b740ce83ac92271d843b9475b86f2255a3acc52d001a002c004893712e614fc81689168cf3211c28a44db84c6136c44641059246003400580090eb6237c39886790a5a351c082891f122624ac00e87a717be24fc82988e3183a239c47688e5176234f457b875911b215742ba89371186030c147870f0e52250c34b86d320b33e843804759820a247c3ac800d00160024082891f20b2416e39588f4a0b30024005800d20a6238c369875b11be244c49589230cf214b460e88e515ee239c5bd8c350f4e1cc46a3801d20ae315c38587130cbe19746d08cfd051e0cf419d85c500f62bfa82bc6d32049414e082904f8e4a247a81dc3d515fd40961f18c570e2213e25efc00d00160024082891f17be1c944714bdf801a002c004875b11be244c49587a7124619e42968d47183a23c43f08bdf001a002c004875b11be244c49589230cf214b460e88e515ee1cc46a38105123e1cac49985bd204a3f76387828c8fc737ec7ee90388cf319e44918731129e1d6e082871f123d19e6082891f122624ac006800b00121c9447187a10cf11d6639489428cf30024005800d020a247c49187590e4a238c81d85a7190a24cc3f185c50b8e098413187131a8e244c495801d0e3e1ca446f89430eb6239c61a904f06761dbc3f788270fa20f7433986790d3e071a827c00900160034082891f0e4a238c3878daaa083030c149503b8012003400587590e1e041448f87e30eea0c8438f902511bd1f8e6a38105123e240c61187e29bf73fb43ca47599a8e37ec3ac4f698a6a32c26fdc105123e244c495800d00160024392871f11c61e7446f4d47820a247c489892b12460adc6a34759820a247c3ac884911e21f8e3f18d478e3e253a3f1c105123e1d6e39487410d2e250a3acc28d12451a462d9875f0ee918ce26b85b309ed04164ab8633020a1f8c48b8267122600a4013800d0016002481d88a91ed2351c6fd838100de03a4089811105ee1d643ad81eb0f1612e43484dfb9226099c0828009001a002c81d88a91ed2351c3f189170052009c82080090c6637ec3ca5041822604443ac878c9f6f095c8204d4780b2015c0d0816f02d6351c7db486f866a21ba826c8e515ee2aba7b4c00d0016002446f8633126e248c12b8733122624ac1558105127e14e47b4503b924618cc49b8733020a24fc3f18917122624ac155800d0016002481d88f5209a14b42b888df0f523fec3a1504d80120034005903b11ea18cc49b8105127e1c7446f8539122624ac19189230c6624dc3998105127e1f8c48b82ab0052009c3d48743209e23940c08af7209940ee082893f0c6624dc489892b001a002c004903b174a253c829884317623f9482ac71911c5414e3198937122624ac49187330556361281dc923122624ac31989370e660aac7fdc8e515ee36127f2c7a30b7a34727d9c2571ac918ce489892b12460aac12b87e3122e0414006800b001218cc2b388df0e6214b449f8f698f523592319c9130fc6245c082863301aa015c014802702263ecc0b78ffa9aa7015c01480270ab6044c7d985248c67255c7f286329a8f0c643d6836e8c67041449f891312561eac31989231aa6351c3918f6912653c6e78d803a9ed3041449f892304ae244c49582ab0a86359657d87429aa71cc46a3cd27129d18ce489810500ae0684285893f0fc6245c49182571256) (ReplayFast.packedGroup 6 0x30413d809701220034005800911e641ac3ad800d00160024015810505be237c10d894305b622ac34f874711ce2ec461a81c3003a2e1433a870b0cbe19748188afe970b086c7e040c18eb6003400580090056041447982df11be086c4a182db11561a7c3a388e7186a070c02d88f50e2619d4369800b001a0024835405b8436250c015875b020a003400580090136016c47982df05b6237c455869f03861d1c4738c3516f62ecc60a827b04fe1c4c38a82590cea13dc11a876f2045016e04d821b12861d6c006800b0012016c83d883b17662f9447380c120aa22aa3f1c6a107c62e143f1405b8136086c4a1875b00b6070c7a6882d20ab086c4a181c30eb6406e34d81f69e9b086c4a1801d16f62ecc13d827f0e2a0cdc27c83e51e99016e4a3802b0eb60414006800b0012246c17188df0182239c4778c2f00b50306006800b0012041401582e311be1d6c10d90111285016e48d809b0436250c0168027001a002c00e800916f62ecc02d827b1d3606f480d83e507c60f7458388d901821f9c35a801b007e106c07d845f0312157449f501b96f630d410d894309f2415438886970ce5016e04d821b1286007438a84f907ca0f8c1ee805b0fca1fac01f818301f5030600e87eb160e1f243f380c1203541ee19a81c504fd41ce213852aa0d307040fb4fe3801a002c00485bd20b53f86324859e9e9b0f7402d87ea80df037c153402b805604144ab8379001a002c004908311be41a447281f5054202f47a687b7127e1e540bd806f1f0e186449b88a50e5e407a7a6c02b12ae20140824e1792ae04146ffc37917a52c161bc8f848c9b1934082492786f21e523f1c1c31e9a1c4c5a6464d8ab63f8a02dc01d04ba096c3e4402b8eb6086c4a18029001a002c004802b1bfe24cc49388df0d2e1d1c4738c351762016c4978b05123e0a14392832120e6238a02dc92b001a002c004892711be1f8c7f388ab0eb6086c4a186970e8e23b469e88f10fc223940fa8dff126604144ab8fe1126e1cbc26a805b0812145405e89470542106470b405b801a002c004821b12861a5c016802700b6117422f84bd0e021b4446d907b1c2e1344326878ca0f7041402c800b096612bc3ca86cb06fe08a27f0c00d0016002401680271fc2117c2ae8565127e3cac4614fe1801a002c0048fe0a05b12f422e4e17a05a0412582c7e3001a002c004892711be37fc499892b0eb6086c4a18105004e00ac34e874711ce30d45bd8bb3160a246c70b821ca08b062407a47e3801a002c004875b124e237c34a874711ce2ec4495802b0052411448f82850642086c4a1872511c6015c02c836b1bfe24cc082895706fe1f8a839c6d320df315c3858772a0ab2ecc5bd801d09f213f438a8e7b092a3a6c3f54b058436250c0e1801d07c62d347568e8b0e221c4c32f865d092a13e474d886f160941163ad800d0016002449388df0d2a1d1c4768be50436250c8228f1311554116006800b001222dc0828059004e00ac8374927801a002c0049055208a24fc3ad895700160024006871f11a2086c4a187b32096249c4b49070a0973414082504580160024006871f11a2086c4a18dff126624ac315904b122e41f48228579126e24bc1f1871911c60ce42de8d8d112a240c81c504b92ae002c004800d0e3e23440828dff126624ac3ad809b0312412c15080bd01ea201c5bd9055205716f4815504b820a0dfc75e8926a08b015c01480271fa140ae7ef871518b937fe38e821b1286002c004800d0e562344495875b11be40ac6ff904b0b4e17842e688e3114a1d7c61b89031846404634b87469bff0034004800b11be404439588d112561d6c49b8be111ce2ec439188e31bfe255c10d8943020a0dfc49387610f9d37fe004810512ae0a846ff8794a0570034004800b11be4044461892b127e40ac0058009001a1cac468875b0436250c08282a30e46238c19c8ded10be308c3a3869f128e079c48d502b927e0034004800b2022230c39588d112561d6c10d8943020a009c015902b053a1c8c47183391bda217c61187470d2a1a7c822502b80120034005872b2022230c834902b20d71c8c471502b8016002400688d1205624aa834c75b0436250c08287470d3e251c6cd891aa0570ce449f88f10fc237b2808c00b0012003439588d1125640442b6855b127e24dc39188e306722e9447887e10eb60e3a80fc4dd0bf6144a808c00b0012003439588d109ce24ac3ad810500ae00a4013811b1fc6045c642816d126e169c0d08be1203e173447388e3114a2ec43af8c368eb740444818c2320d2253c839875b20f641aa3adc1050eb640aa83ed07d020941ce0058009001a40444818c2320d2253c38f907311a141f62b38fe2a057002c004800d05521c7c468810500ae00a4013892b057a246c83e902aa0e341c448d502b80b2009c015902aa0d741ac48d5011a022253c83f8956a0e7230c1619072a0ff0414005800d001241fc84088f2a1070414840c37920f141fe0058009001a1c7c46882bd20e741cc48d507d853a044408b816f0aee0682835c00d0012002c154906aa0f7002c004800d0e3e234415e88f312ae41e63da878ca0e70034004800b20e322dc7bec105004e00ac3598f7ca0d30aa40828059004e00ac4a390691236079c10b907104a541a68398105001a002c00482cb20d141ce082821b1286))) (q (q (ReplayFast.packedGroup 6 0x55409c4c8b8dba322a701c7b101e623ac6fdc61f0f2523ae4c18011001e004c4754d53955a32a63ce8a3e994b0a345074c9b8a8e409264cc025004619ea642c68b0d1210540f4803489b7136c13087d09873199c7ce4bff9f7a167a461c97d0022004c00788c2969f061c2df8638962f28645348a2f0f56397258ac76311192c4e3d7891a96171e9c2a882cd202223c43f08efd181903060e280c089bf0eec26f400980123e4257ec0091e952bce0048f728ddb0024376498f80123eb24b8c0091d6125960048e9692af0024759494f8012386a4a3c0091c05164e004859280d300240344031801200c2035c00900d500ce0048032928700247044035801200d249fc00912c9179e00485e68bcb00242f2493780122c521b0c00906c124ce0048b0a80c70024031492f80122c4a495c00915e5247e0048b16803b039c47281f511ce2dec26a85330e5e01dc039807100ca019c2ba897d0136317c27c85a707a6246c32b8e4b0bf2143c00e8ca4922f2dec65184d509f2169c1f18993122e263c48d89910b7a236248dc07700e632a248bc63311b31c844cd488f89ce0154029805119321d6c03380651c9613742fc8c7b0a5a1cbc285807700e215fc4be809b111e32c44c1801d08ba0f4c27c8b7b11ce1d145ff86a5130e25fc16d8c38803b026c26e8c7b0e5e244434a87451996239c2d88c3516f62ecc3908993003a25fc35a8994911f01dc038889f10662dec47784f90e8a0f4c64d475b80ce019472584dd0bf231ec296872f0812143c41988ef0e8a1a5c3acc721132519363e3878c8c8b15bc08945e9893611fa16cc23b0451086e158873104ae17a43a04105801200cc01a8693116d016e19c877a80af0f941ee8afc805307040dc8afe803b135427c81c300160f7413d827f0e26097480186750fa208d43f7400d85b60dc46cd400b837a096c13d4009803a00a4006800b0012015c7f688de80b320c427c40578e3200a2016c09b0fc500a600e800900160034471903d12ae0414014894f05be1c7c02d893f020a0de4016850b003a1e5c02c805700120a84825836d0762223c0b680e280b70024005800d11c61e7c00e402d801a002c004801b005a24fc00e800d001600243cf87ab11c6385c479402d803a1e5c082800d00160024014894f0e32238c3d0906511e500a600e800d001600243cc8fed11c5009e06f82a0803b0414006800b00120074016891f004e0b6416b88df1186152c82d4027805a247c00e852d020a00a4013800d0016002438f872b11be24cc2a58533122e3b5400d402d803a14b4006800b001200b4154805b129e086c48b871d126619343ad88d9127e25c449582bd12361af47f3421b843624dc02d894f001a002c0048535207d086e02d894f055214b4006800b00121c7483e8933118619343ad82c3057e236449f891b11e61ef46d4405b855214b40828029004e0034005800905820b1416388f31236245c76a8758805b00742968105005a00a4013800d0016002402d821b11be151c2a585430a66236448b893f0036035c0898947083614a4322845a8437016c00e800d001600243ad893f043641c23adc105001a002c00485450a5e245c00d82e520f9086e10d8943001a002c004871911c63f544ab8969209622a2326c52d020a003400580090a9214c47f5891680b70034005800911ea016c38e894e80b70024005800d003a23d439188e30a5a321402d85cd114a1d7c2d3821b1286041467e89570e5e251c00d860b1cee356c4618553125d016e082800d0016002449f871d11be25cc2a889170c9a035c16e8d5280573c445a7401d80120034005821b12860414015801d122e0b5c46882e11156070c17288df0eb63d3200ec05b123e1c9400e4b8597e61d1a00ecfe3170a016c48f8dfb0e5624cc004800b001a238c015810505a624ac19e8fc10eb60b6446f821b12860b54455869f0e8e239c5d88b7b186a00743b8870b0e1a19d433984f703720f941ee809315fd3f8e00680090016413c5c2805b123e37ec015810505a624ac471875b05b2237c10d894305aa22ac34f874711da34f44738bb11fc61dac380801d1f41413e5c2805b123e37ec39589330012002c00688e300560414169892b067a3f043ad82d911be086c4a182d511561a7c3a388ed10fa239c5d88b7b186a007462b83e3204a1c2c32f865d1d22024c3b8848d15fd2e16004800b001a2e144714dfb8012002c00688e30eb600ac082805b123e0b6446f821b12860b54455869f0e8e239c5d886d3020a003400580090ee61dec3b08fe312ae22a449f837f1bf53f063ad800d00160024015810500b6247c16c88df0436250c16a88ab0d3e1d1c4738bb1186a0b4c49581c11f82238c36f833b20471dcc38586749f83413c02dc05b20463f0449550238436250c0e2810500561d6c006800b00120b7c16d88df11563d3634f87471e3b3c7447640c19f1a0cfc6c7405b80120034005805b11ea3d340604fc180120034005805b11ea3d367a6906a9efb05cc0714f4d970a3df44818f4c9efb2e1461189470eb6086c4a1800d00160024808894f1efa22ac34d8fa29e9b016402b826707161d9c1b78105001a002c0048ae90ebe1d844ab88a511520dfc83b8c1a81831d6c006800b001200ac08288f305be237c10d894305b622ac34f874711ce2ecc0e1805b11ea) (ReplayFast.packedGroup 6 0x2fa64ce88b916d613544be8535003a266c03b807300ca019c4748657123617e483b8e4b0ebe33cc44f8cb10a26260c05e8be91206225462f4be98c7e261c6a18d11130226141bf8be899e714d4644cb7b18bf317c65b4c83917201dc0398c890bf2195c474801d133622e44ce88e7176232242fc807700e6195c2d38cf313062dac26a8b7b12fa14d427a88e503ea317c4c08d5d0a2a0eec27b809915ee039c28584e7122226642bf842d057634bc3ba8771092608d40278c8310da09847f983e899e71e3c1bc8cf29abb02f40618d5d1305322647281f511ce2ec45bd899d11722dac26a897d0a6a00744cd807700e632c42898983017a322432b85a718be26046aec78f18b233ce1bf907c9913222c5d88b7b133a25f45b58535003a266c03280670c0a41dc7258c5f0ebe3dbc3488981023a0c8462c8c1b20f9315639f86951ab922e66a5897d18aa00744cd8c890b8a16cc2e38b6b09aa25f429a862b12222f8447281f519e6260c6588d5f18a60cec02788b90bf9357e6298bf317c133ce5b5801d133625f429a8be11abe261c47887e1191216cc679899c9dab0cec36d8da099e701940338e4b0c0a00744cd8795071e0dfc6794d49813609fa697c70f166132265b58d4d12fa00744cd806500ce34bc7258d490e1e1d844ce89850c0a1edc3d9898713320b3459288e515ee1e541bf8c889a932dac6a6897d1a9226743db87b3130e2c944cc4d5d97c231a44ca4d4996d625f429a801d1336239c5bd8bb118be1dc44c086d3197d34be5b58d4d12fa14d400e899b0ebe26743db87b3130e266462382cd2136264a623c6d30d2e34ba5b5c98d16d626646a48d5c96d725f45b58993188e0b344c3899d0f6e1bba623c98d212a152c84c8c470f2e15644c6807700e6194c2ae89890d3a1d1c4738c3516f62ec44ce87970a9600744cd87b7130e1b4c82b8c570ee61dc432e865f067617146414c478f2e15644c6801d133601dc039806500ce1c0c385875f0e86392c4738601186a194c2ae86d318ae26225b5c97d003a266c0328067212242645b587030e1e26743db89870e52410c7724b6b8ab2263403b8073212e25f48488989133a426484e8797003a266c3db8987188e152c3a188e717662ec45bd891106722dac61b8ae907be171c76a509d8f2e152c00e899b00ca019c384899d0f6e261c39486a31dca1d1c04d83391ec9426e26b85b30a963a1c04d8c46a1331bbc4ce50978aba194c84ac60b1339424e3b083290ee542464be82c7188d423619d838e803b00743d7899c962711f42cd491784521b3a447c03f01f51d6e3578aca803b32ec4ce873500ee01cc84686570bf2039c296807100ca019c58986ef0e461c843928e4b0e5e13744c589931dca1a5c63d874511ce239400e888f0eb607d44c48513122e02f44ca808f0222423e349868904161b0a846c5d10bdd33de626897e965b0adc59682cd19ee2632845c69d07c6420a5b5c2c71ece026c5b550898b52392a843c15104f14216153820b0541420e39f8b370ced41fe09b831c9baf2ecc5d8834104fe363c6eb507d930e34444c2507780ca019c2de85b3132218147254fe78da63f9c339506b8bf217ec835507197be0e42835c59b1c95419609b85a29fcf2ccc482877098d701d40398c6a9abb157c0734d45966e315a377c98d0c161bba5eec3b506ea0db25b0cd6903d5236657d8e7e850326741408b6111b225fc352850b050e412c7f382a90a722e12140c7350a160a1c82588d907160be44cd90650e6a142c143904b11b20e2c17c897f05522674397807700e639fc47887e117ba26146ae865305023512832c72b13361cbc285904b0552264429c874311ca07d40288055131617dc82a4fe791b225fc352899d0e6a142c143904b11b20e2c17c8fe7132214e4154874711ca07d4392899b1aba415482dc72b1315415629c850b20960aa4397807300e2019403384d50b7a3a1c0478113017a03a4289901f011617e42cf8e4aa09f1c944cd504d8e4a1f1a7f3c32100ee01cc07387af13360ca44c28d450ca6357639488929a8b039c039807100ca01443c48605063204ec053808b02252d864c887af01cd236603380650a160a1c82582ed1dca0bc44c3872f05522d8446c904d0e812d863cb87a91fcd236603380650a160a1c82582ed1dca095c1788987055201cc0388b61017a044c04788d913161a5c6a2899291b314cc82988e716f62ecc6ae827904f619bc19c88d91325412e039807100ca40925b0c72f00ee01c415486970d46264c4c48b6108c2262c204853309aa40a4829503f80ea01c40f382e1043d40f6039807100ca019c08c811305da0b840478ee51306095c19c90369dd3096c7744d5d80e601c426a84f9011e026c6ae50258236046404380e89fdb19dc389827a9fd70f3c3634fe781ce26426cfc07500e6367a7f1c6e50d8d3f561b88fd502ae2bb27eac72900ba0dc41698285053e0c5c18c81b102aa07740ff83ac9f830ca44fc4fbd8d5e1be2656c70d0a8e32b27d6c01701693e4677683049ee7089c3664f4d86a20d4c0314f4b9e96166c2cf847b026a23aa7a5c6c70b3211ec18c817d11d53c463b887750db20ccc3f54ed587aa13cc13f82790466069c12e8afe9d6714d462f4eb18c2e04cc2cf4e978956059c03144e589c6139270dc79f12d1385e0aa813a9c13)) (q (ReplayFast.packedGroup 6 0x2664474897f133a18fc4c18cbd0f6a1a6400e899100ea01cc1ba898518d2266c3cf876111ae39e44c082eb076e0c843b9890310f641f2474c66100ea01c402986b305e623a4110871f03c141f6634866100a6015437c801d1322131434c854f0072110c2048693132e32ee74c86c891af00744c888d7107531a665d8adf803a264434c899d0f4a31a456f898716a61ec46a788e515ee1e341bc837513062614585c7311b092b7e4ce8c69003a26443d284c50d32153c032806703120b346a788ef118218f431d85f920fa1b444cb86c9161626143918adf2112262a83ec01d13221e942628699059a41f2634c01d13221e9439a84c50d32153c4ce8c69130e1f1c0c482cd1a9e23bc460863b212317e43c54c698cc21cd42168c690d86266c369801d13221e9426286990a9e26746318983197a41dc5b24c6993361b4c00e89910f4a131434c8c6920fb353c83bc8ed1a7a1c0282bc7d70ff6028a68bc1c31a2d40ae369902aa09700744c887a50f3e2664815c719133539e600e899104b2257475d899b1abf1c8c4c5451786f2301a140cd5f13320a0400e8991133a357c4cc87a50aa2357447288f103ea1f843498517017a0a9c1bc8f29130d145e3308893003a2644032805300ce0154204841b082a26343978517203e35342fc8e4b09aa262c2cf859b0e46120437c85190d91357e358868a9abb15443d290109a9b102420d8515131932f615782bb197a26026a5c7330e62263466c89989a5f02f40618b631319342e03a807305b60dc41d64d0989264082681c07300e218a408c4cf78a5a14e44c58d51131933d60da8ba2998700744c885430aa215344c5897d1cf2262262dcb070fce00f262ac6950d3e33da629c2bf20552cb600e89910e821cfc2968539165931161658f7497d31b5c3f548e980ea01c411081ad043d17be110821f035a078228cc06500a2146400a8227027114660298859026e08a2073c3cf084d00760738d4b003a2672140cc5b18d1007662a801d133601cc2f780770502262c62289890ad2194c2fc80e717d201c403280670f6e23a430289871c96314c3af84dd19ea102466184630d2a1d0447388e5176207d428785190a7e02f44be811301623b943e78d12998701cc2f780770502262c62289890ad2194c302801d00ce01541fe83ef198533d603985ef00ee0a044c58c45131215a43298605003a01c4033805508b625d41fe8cc388fe258c4cb4c558e5e23a44ce414b82960e42629c281131601cc03882a9059a0b044be89810ada33d2622c0e7133a1ecc4cc8c4511d30a044c5898d0aaa23a2622cbe9003a266c0738d4d0d4614f439f88e717662ec461a8c450502262c31580651222019c39587271dca264c16083390f9e40e4060870b0e1e1d7c6458279029e1722622cc5301cd0fce1fb83f28ad7005409c40e78bde01dc039865719860a044c580e70aaa26342b589990e5e15a44c4856d12fa01dc03985ef0cae17e42968be900ca019c72584dd18aa1a8c47688e517ca07d46588983132a31140f3897f19e70b3c74a4c458502262c073855500ee01cc2f7865700ce01942b6897d0a5a263472584dd0bf215ac4cc8be90e5e315447281f50a1e1024349899497d30a044c5801d13361e5c073856b1a1117be140898b0b9a17ba140c28113392dae03a807100ca019c39f87430d2a1a7435482a9132a264c4bf8c0b0442260c0ec82b11dc922e619e86ef8b8e1dd2321c5c507be13d22fec07300e2014408d8119010e02e2140c9950dde1e5c5b5801d133622e46228d4d0f66266403982810b4e01dc83b86530aea2624351873f11e21f8447281f511ce2ec461a85b30b8a171c26a87b7130e03ac31589110f2a190c45a85fd0a1e10243448be90fae207c0c68393072a0ca415b898506fe260a5f4c33b0db641bc1c7899305961abc4bf4643803a266c315891110321fac0c6833b07250a0637788b9188a35345b587b313321edc4c38797003a266c5f48643132a0a044c18cf312fe40fc35a86af1a162622679c2811306135403980710d4a0b2c39f8e8711ca023c0fa8113023602f414d8c8991421452140c4d50a1601cc0388065050e307415b82812096239474381f5011e044c05e80e90a2a00542048693041607aa321c8b9188a2fa43778d4d16d61ecc4cc87b7130e1e5c075801d133618ac48886430aea262435183df0e7e239c4788b7b17621f8468889850f2a0dfc4c182b7200a0e3c641c3950676317e3eb881f031931164c6856111d12fa65b586ef0f6626643db89870f2e22e400e899b09aa35346538d3716f61a5435288e7132a25fc60e903f13052dae37787b3133214b429988e980ee01cc4c685590c16194a377c8b9003a266c07386ef0a5a15dc2ba84d51332262439788e90f321a8c39f899711ce2ec4445801d13360194033878b0bf21814725875f123716243b884651a3123a600e899b00ee01cc2d390770cad22e600e899b1172342445c879716d625f400e899b00ee01cc4748657133a17e426a853520ee246c4c18cb11912227a48dc63f1a0522e65b5897d003a266c03b807300ca019c45c899d17d21c0c39787331332260c474863f0cae246c4c385f920ee392c6228891112a21944818f6f0d22344408e832118362612622c53518bd2fa64ce88b912fa2dac29a8c8317d226645928c4517c1) (ReplayFast.packedGroup 6 0xde4481898318461cc46d9495d86ca00743e3899b0da632cc3cb8999050225f44ce8c4905d2257439f88e7176226044c2876115fd26061ba8d9e92bb0a044be899d0e621cbc4c1898d01ae3162474c2270d910d964cc869713320a044be899d003a264403a807306ca266c369879b11d231244ae898105d226141db83b50ec20c841bc87731306240c3988b7692bb312400e89910f361b4c4c3895d12fe0b2c3a38adf11ce1c0c5d88afe989300744c8854320b52f767ee877095bf00744c8879b0da6239c5d89093130a239457b895d12fe0b2c57f870f15be0a344c14adf9a0a26724aec01d13221e6c369828112fa0bb45ee8adf056e260c62488e717622bfc381870b19ea2572624c28112fa1cfc3978995131a30e60f38c0f81ae0a8a56fc28112fa2f7400e89910f362b7c3a34bdd803a26442a68c0f13112b7e00e89910f361b4c47388e5186a2ec457b8aff0e062b7a57fc01d13221dc42de905a95bf0a044be82ed003a26443cd86d300e601c4385870d0e1e19d40da895d13060a4405e8119022214b404780b11f02262a4aecc8d132923a600e899113361e6c369828112fa2674032891100ce3b9463d88e9130e0ce44ae897f15be239c4728c3517622ecc57b902315d2016c0da81c50e061c3c2de85c10b861f5c13c87fb014201ec1478983132a0b846464adf803a26443cd895d12fe0a044be8747165a2e9429687030e622634624903c92bb0ce40e18fa31206408c5748b330e0623b43a048e9933a019c0328ee518f600744c8899b0f360a044be895d05e20b744bf898311d21cc47b6495d80ea01cc029805117ba0eda474cbb3176230d4369899d03862574474902286cb266456f89890e4a0d944bf87231316019c0328ee5003a26443d2899d18f6150c80887df91da2f9478943658e4a0a044be87df05e20b844c18d5f133a019c0328ee518f600744c887a50e621d044738bb304ae261c664876700a6014448885431d3630e43c3832106ca086c13c82ff038a06f404a8aff00ae1b5433387eb1cf634dc62ac88d0b52209261cc257003a26443d287310e82239c5d98e9b16f623943688aff04f20c8c61c4aff803a26442a18c350e62244404a8aff17020f941ee805704362e8c19a8fd897032dec61a8b8095ff025400e8991122216ec279867b0ce607140de865d15fd30e674d801d1322150c488800b20f609ec75485bb0b521fcc3f588231fed1f7e4ce806700ca1c947728c7b003a26443d28c3918aa1c8c3ef4c6983c60a7a3efc28112fa17f408087df05453156047806700ca3b9403a807100a2260c39882570e82239c5d9827b036a088410b86b50e4607c400a80b89873267403380650e4a3b9463d801d13221e94140897d00e601c4405811b017a14b42b785652022262c4c688e50e5e07d474f85f91a6130a6176856f01623382607c2ed003a2644039852d0a863384058898a95bf266400e89910a9a13143d28cc905022674032891100ce1c8c392898b1dca0f8c63d8c6711ce23b461a8b7b176621f42228adf0da21b5c3c3832118722d340e181bd00761f943f38e7b1d0613d256fc3e30502244462b8e8b1936197c32e803b012a36d2140c281132926061a48c6a91d326141908c6a90b3263426a82eb881200744c8806500ce2634215850f079e41aa140c8e91302413c00e899115be2664175898910b21ad44bf82cf1aba239c5d88b7b186a1e9434a82811316151448885bd0da6303c3b883e507ba1c0c385870d17463e0c74380990051303e2de86d31703372427a485995be0a04175898901d6198442c4adf996e23a600e89910502262c2a282eb131223a44cc8cd90d62263434484d515be25fc60489831a9632f406182570522211c6a64adf933a0bac4c488e913321ac4344840919b22634815828113160b0c0e1869b18522b7c3898af98cea233440881f695bf135404d801d1322151413d8b81106a16f40fa899b1f76143a474c281003a2644175898901d6198439a82c710b21a5435a897f03863c746ae4859803a01dc03880550d122b3420a857d080a118a140c997003a264438e89990aa20bac4c4806500ce1c8c395899b1dca1e6c16388e915be0f4c14089831a962d9457c8c6885030b1c00e89910f361544175898912220a040f48c5503ce2164633897f00f2239c0e18c351762375c33b867b0182197c32e8ec695bf1c744cc806700ca1cac77282c7003a2644391899b0f3626742a882eb131201dc0388adf0812106c4c6872f17c2239c4728bb315ee07d4634898305021a1c0f3846312fe14044ae8c0f130a188c82e4c699a5e31f2607c68b0cc2224c0f38c8512fe25744c28b41026e17e467f808c95bf23a4391899b133a198403b807100a6019c02a86890d26116c34a86b512c61be4636897f0da611fc36488e71a2e146474c81b1186a2ec40f590230642306a474c723133600744c8807700e2019403383ef082a25d41e8847d0aae31b42328e4b131a239c2fd84dd0ebe16b444585888c7f1ec41c242eb8cc2224c4ce805300aa10b434c8adf13320bac4c3863f12fe1acc63486f910c2265a46bc3e30b7a3f9a430c05300ce015436486c70d161a241e781e51d32109442c847f026e303a31fc01d13221eac164803903f62f944308f2a85d72b7c4cc863f05d61b4c634899a8c7f41e44ce42eb95be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c3ac88e7176234744c288e503ea2dec02a805109ce1d9c2fb85430502264c02989890d7601dc03a807105520ac41638c6f043e260c4be832103ce17f457f87750aca1c3442c87cb09e91d6600e89910a860a044c9805313121aec033806518da3b9403a80710eb20aa41588c728eb300744c8879b16ca31944c141db80ce01946368ee5003a26441628c490eb2266c3cd82eb1316150c0ed86a518cd076e00e89910a321b44175898b0b7a07cc033806518da3b9402989890502264c03b807111ce2dec0ed868507a624446c6809b131a25f42b28ce683b714643688c6d03b61b244cb491197662dec033806518da3b9400e8991122213e427e87150b7616fc73e827a996f0b4c1bc829e996716f46c64c6b8e362662184c8e706113126140899300a62dac4c44995867223561558ce280a731ac4cb8053085a0a044c9805515aa1c9c1ff486191aa1d1a029c0531329156616083391b1e30da029c28113261c844cd8519132e1b440298559189210b46598861133932ce14089930e42266c3948519132e31243688f190d09014e00e89910a6e142c624842d0502264c390871b0e4e266c4cc857b0a321b444ce86850d460a044c98721133600744c88727131616f426a871b13321cbc3cd806700ca1ca4772805500a217dc0298c671996239c472897d176207d42fe8d1d20aa0b744c282e106fe0dbc0ed831698d7265c14089930da21b8c6354c9186fe0a7a646cd8f0ee9321606b82d7054531ee06b82dd054131261408993189233044cc4c498d2a0a044c9801d1322019403387a50a9a3124611874718da3b94162897f0d5e2652636c281197d31ae28c899a9893267414089930e4200744c88c49117e1cd4140899313361f1c8488ce50b7a1c9c4c54c498eb2266c48188bf003a26443d282811326019403387270e52262c77285bd19a634742fc8985133a30361ba87948eb30a043ac4c0b802e04e25b5c6ad132914661408993003a264403280511222019c02a876705d6262c2fb85bd0e361ca44cc8b6b1dca1e6c2a1899d181222fc48188931a3a1dc4462877b130e2614381870d1c960c8419f834106ea3a1c4cb8319062e026c28c847d0b3617e471b4c09803a264414089930e3626642a1879b00ce01943948ee50b7a22546118c6717c21d0c5b28695131a1c1c4c18c5d132a25f481f8eb512fe1aa44c44b7792063b3c4834b6b96ee0aa403380651dca0bac4c5801d132216f403b807300e226643cd8543058a0b1c15882c112fe25f44c189870bfa30246058903112a10fc6118b6b131215944c684d51946363404783d3022235b422e4c0b8582261c00e89910f360bac4c585bd1a3a1dec4c2832118dd30264c5801d132226642a1879b0b7a0a044c986950d761cfc2bd88e701ae2ec46278d1d13092dde03380651dca0a044c9807500e22ddc4cc82c505620b044bf8983130e26543578c0a96ef019c0328ee505d62ddc4be82bf055e261c6b0898296ef019c0328ee516ee261c15e82ab12fe260c604899496ef0bd42fe8c910ace26325b0c64307aa35c2596c761065e40da56fc09b055e09e24c0c7b50f15254e194895291271e8c02d4855865e1dca2b8c23103ed0d960478c2f01f50bae689828185d61c7442a899b05d6412c2b8806700ca224c7728365050225f400e8991131617f42de82a905ea0bdc4c3897f0672016c0e1869b1f3e240a2b8c36505d60a044be801d132214b42b885670af2262c4c689890b7a135434c83e31ac613d43858d0691271c7c17548558e320baa3efc8d3191d0d9681582eb850225f44cc88550e62260c397898d132a330c1b28cb30f2e019403382eb05520b5c17087471dca1f7c4bf42eb850225f44cc88550e62260c397898d01ae0d944ce82eb132e1df456f4855933a0d94175828112fa215444989830efa265c56f80d71302263256fc05305420a8c1bf8cba93030d944ce82eb133232cc3d889870f2e2cb4140897d0e46265c00e89911316150c3c08893130623940fa8cc900ca014403380bd019e407c7b18e4b0bf2167c2cd813908fa14647cd496f8a72407a4aec1af03b9224e4ce836505d61ec44c38999056e32cc3cb8b2d11ca2bdc1468d2d05d521561548999196626741b282eb0f62261c3cb8b2d11da2f94140897d00ca019c42a898305ae0b847728f1312fd2156175889318190d1e42a834691270bac4ce83650f62095c15489991966261c3cb8afb16590bae65983650f2e2664140897d0cc200744c8806500ce266c36987c712ba3b9417582a907360bc416e83a312fe260c0e18e1b0e62095c4c28adf1fde2d84473870b132a224c61a8bb319fa3a2c13d85bd12de0f4c047850913150bae033806512ba3b941b2801d0f8e266c3698cb30f2e2664140897d133a19844c8807700ea01cc038891113020dd41d6832115fe2b7c47388e5186a2ec45d98af703ea1dcc3bd90230e161c3438785a70b7a17042e181b503860714339898b0fae25fc1e987fb04422ddc4c685391892260c64686bf05d615bc22d4c4985620a4413c807b01412dde140897d1cda156c4c18d511a052bfe398872f130641844c64adf80ce01944ae8ee519660d943cb8999003a264439f8ac919ba33da4c0c06700ca25747728365003a1f1c4cd86d30f2e26644ce807500e6014c028898506da1d8419783ad0ee6) (ReplayFast.packedGroup 6 0x2a4438e8a5d0e121c1c3818bcf150e16f43d1897f1a8626d448188951072235413c8e9b038602544e9805705ee36e427a854114951d4e00e838300a60044009800f12862bcc3a982a298cb01cc3ac8a6c80e701cc6328f8714d931be020822098db037c2924c6b803a187c70f8011001e23ac0198031054d319e6e38caa98cb01cc536879518b7187c3ec40738e6601cc504878d0f2a1d34150817b0fb131263888e48988f135471d44db8e12136a5b2c76116c9235e3cf88d695ff0b0c57f499d89ae2672604c2c71ecd261e2a88986930b0abc4c245f1803a055c03145ed8bda017c2f84bf789ba391a26dc71309b52dae3cc8ed496cb1e7c79d485b8a76216a2acc79d0ab12d4e3cc8c4691af1a6446b4aff8d423aea014c02300512b463b08ffc80af008c02b499d84b23e224cdc5351e6111ae2358fe29333151c845499784b2405a4c9c2cd208526461628fee931b1e8c640498b8f363c024c4c7331a01261e1668d1e92a71e844a949858e66359a4c1c7311f9125fe15f8fde90df0af4437497d8ec23ce24b2c69b1e9124463b08f3491e71d8c77c44bf8a8212fa003c3c3000d232e1e38e3e90ab1d8442a48998a66328a43fc72f1ec50b661de8f9881cf12d407341af835e0b6242cc08b1efd01ce38f89ef0e362a4438e8a5d0eb201cc38387030f1a1e543cb87b30f6a1d243a584b909662a1c51b85bd0a5e1f3c6b189031496225479784588eb301cc3ac873314121c7c4f78379146e0ce41bf8a210e362a443848703107730ec3e7481188be12c423147d9803a00440078013116d1d6638f87330eb2277438e89ff0e36281c039850b0e061f6403a837b070205bc0be817913f6365c3c583390f2e1ecc3a6874b140a1b4c75e88f91346023c08a47d98e3a1ccc4ff871b140e01cc38387030fb21e2c3cb87b30e92281434485bd0a5e10643c047d98e6627fc38387030c1e12e430c8a050d12371c297879f0d621e066b189fc8eb31c7c039838306f20dfc14087810eb227823c0c71f0e361c24381878113da277c36987a1065230ec849478186721c6c03a87cb0f02274450f87a11cba21745d88fe50d222a1453c86031a511f2e38e8f5b1392285c15e87a112d11e0638d87050e061e043ec8689097210643c589c717ee1e5c3d987ca8fb31c1438186950e921ac43c589c70f42183c3e5c8d7139d1e0619c87090e06070c15e82771072240c3e747598e3a1c6c03987050e0628b451a89c5038601dc3ac8689097210643c58bf714561e5c3d988d714651d6638d8a350e3a28b403987070e0a1a543a486b10f1628ac307861907c614c45198dc71add01de00e8011001e004c47940738e661cbc038807300ee1c6c38e87190e3e2a5c5318a9f13ea1e041bc875914791e06150829f03d200743c687950e9205ec34484b912c91d66384870507060dfc51383230502276415e8ccf14a2146635882eb979a01d2140c6b3189901de397873300e22a7455487210e4a27cc03b8a4f1bfe28ec175837f144a146414045fd8d6a313228cc323152a1c243818c3d12b50bae397873300e201cc5548dff14761c944f9829f00ce3d142fe414181163df203bc72f15521c944f9872314c21c8454a873300e21c1403b81c30d422d3446688111bfe1c8454a872513e6070c7a281f680ef00743978aa90e4629843908a9507c61c944f98a9d00e61ccc03889d700ce366c1518c9107060de45128a3b064601dc4dc80cf15e61a4c25c84b50f161df43638aa280ef1c2415f889880e71cbc39980710a1601cc54e8aa90e421c8c3928a9514c227cc0a08a4f0a6201dc19082eb13ae019c03282db14760c8c512838d86fe0c64153817319b6038a175c721152a1c8c5308a4f07c61c944f98705038614643508b4d05ba232c5998a3b10fe23b41918a2506fe1e3456884c5087a102484741418e5e1c944f9872314c21c8454a894d05521c243828703085a0bac0e1851901d60b7451d85fd06fe2894191895b107620d45d98df916662f945b4885d071a19d47a481fd060e050436b8c5a8bfb1cbc3908a950e4a27cc0e18a9d0f1a1df43c08df90fb2256c512831915461e543638177096e01d228cc1f30e4a37fc17e42eb8e5e2a74140c9d700ce076e35a868a80ef0aa4397850b0e121c141f18ccf113201944dc4075803a003c0098011127d01ce397873300e21c643a68751153e1e3414b868a80e3283c38c8a0c80cf275c0f38a9c80cb0b9417089cb0e5e275a029c01d1b0101462a185bd0e8e239c5bd8bb11a1e13d200ec06700ca00744c882811326014c4c48c6d1dca0144390871b0e4e266c4cc898b0a321e8c2de82c10a861b4460489031a861564381870d036a1d0c4738b7b09ea0f4c5b5868480a30a044c98c6b00a20bac4c5405183b625fc4c38051133601c45a9899c80e300744c8898703b625fc3d2854300ce01946368ee518ca260c02ac7311f65014600e89910a860a044c9805313121aec033806518da3b9403a807300e214642de86d10eb2239c4728b7b17622ecc57b805100aa260c12b807712fa0bc411081b504f6023c40587310c5101de033806518da3b9414089930136335427e81b507a61a1202ac06700ca31b4772801d13221e6c68e89850502264c02989890d7601d403882db1a16088419081b51919014600e89910b7a019c0328c6d1dca)) (q (ReplayFast.packedGroup 6 0x3aa6725845113e61cc46c0891d13c6106434486ad13da0a3436987010e1e3e82725c4511c9627ca573c45113e61cc44fa8d8113de3aa44f08ab9183a1d04564852d0d462b9c4f64ea98f16360422889f30f6e0dec7728e3b0e7e392e34a86a30d1210644f14e3f833a1962573c72713c62794573905313cd38ee4f5845113e614b42a8896b0a9a14944d0852313c6035420b8ee49baf1a5422889f30d12313420c89bf0d52278a6dac45113e61cc439789dd13de279c211906c9b6740bc2c74d8193ee35b63cb878d08a227cc3d289eb0f4e27844fb879706f62fd47724d2d90621d12689c0db00d133260bc808c95e70bdc67044518e3e33246b68db30e3e11444f38cc913e21c644fa871d13ca3c1c4f18af30b4e16cc71d8d2d13d2375c2cf4af3803a1c6c38f89ed0d321c744f283e308a2279c689871913ea33247f387111ac614b42a485250a46268406880d508462bca696ccc90e3e27c438c89f50e3a27942d385bd0b6638ec4f589e908f611d423e8d2c88a31c7c22889f70e3e1c744f2871913ea16f46c044519b6a344c2284db58e3e1c644fa879f1b6a27aa689c71f13e21c644fa871b0ec21d7c4ef89f713d2344c1c08ee515e211ec36384ab12c5344e38f89f719921e52228c71f13ee1c7c689871913ea1c6c4f686d30ee2241c2288d8193d6332469444519182142c2288d809a271c7c6648d130f2a27da704c4d50a62358a6e4c0cd00d134b62cf84cf1a5a1a24212855f184a194c0b9808b1c1134b63a787490ca1344e38f89f71ada1c7c38c89f50e3627b43698cc90e3a27943c58d290f2e1ed43a4874d0e9627ac4f086890b7a34b46894db982f605f41504cc98e3e33244fb40838106048a664c71f1b7227ac72585f90e3227d438e89e50e3627b43698dc91992344e4f183e30a821a646698b81117933266648d6d0d623922664c71f13de1c6438d871f13e21e343a4874b19921ed46e48db913d638fc72585f913ea1c744f28f070d12279c20484d50a5e143c44f8bb11a26186c7724e3f9c961c7c38c89f50e3a279438d89ed0e061c1475489f71b7201cc3c689eb0f2e1d2434486d311ae38fc3b84ea98e3e27dc38287030e3e1c644fa871d13ca1c6c4f68db900e627ac72486b111ae278a73ec1e5043939e62af85229c971c7c38c89f50e3a27942de8e4a98a7158c6294dc98e3e1c644fa87970f3e1e344f5817d1b91392e6dc89ea9c9305f4723c68b0d1212e40294e3f93c6241c78388c108a138ee38f871913ea1c744f285a70b66166c4f44dd7826a11ec7724db98e3e27dc30786111dc936d638f8db51b7227ba6e4c60f1dc936e638f8dc9097236e438f8ee49b931c7c34989f70c1e18440294db98c2227da6dac71f1b6727dc6cfc7970f1536062fc871f13ee1c7c3c587490d1227ba4afc9df04be2772228c71f0e3627b438e89e50e3227d42de89e7170e36341f189e30a5e135427b88330812114431c851112be03b42bc89a088a31c7c38e89e50a5e10244fb8b87106613542fc8d9f0a2a11443a6878a9adf12742404451817a360438f871d13ca14bc38c89f50e3627b44fb85bd1b1a0f8c4f184d509ee023c1e98db313ba030c4d08579022e11443ae87b51ade27826d9c71f0e3627b438e89e507c6278c15083831dca10646b64d9f8eb21e524afc08f0c72143c288818101da1ccc05e89a112be04526c0c71f0e3227d43cf871d13ca16f4315871b13da1b4c25e8cf513d223146778d7098a72b9c6294d718a5e17ec31b4d6f8f161d343ca871f0e3227d43d0871b13da1b4c22c89ef1a5b1c7438f89e50e3227d42de838b0e3627b434584190836014c4f3817902de0e041c1875909aa14bc4ef89dd0ec2097c19488f91fe6023c42e81151a5935b638f89ee9ac30aac1474d5f89aa35467df87709a9b287c0e189c29a9705e41c247cb8e3a1f2a69dc5a50b36056c09c4c5398a61e2a698c05d0bed34be3698a1e9a3f022c09c4c5399ee148c38d8d1f18ca314a68fc5250a4612d468f4d2d93c227744d089df056a263268fc7951a2f05e467f4d139a261b4c4f68a3514f21d7c6a14d0f8d320f8c2a08d3a9a03026c4d24cff803a343a629c71b15221c7c67b87970f6a340438e8d0b1a26240c2048cff082e314c52e4d138ee21d7c4f4805b1461314e00e852518a603540688af298a7225467b87b50e3e314a687c00f1a0d314e4f78a87146e314c4da47cb8f9628b2685cdc714b216cc53b4d07803a2bca681c0d10172046a680c01d0a4a16942cd81730116169c680841715e534063da8797081233dc38e871b0e3e2a4467fc6d313de29745438a371496016c2a084c50d320f8c481887b087933de38c8a9e99eb339c2d2859b02b6128c2fb4ce7895e12642684ce386d216942cd815b094e17da66cc09b057e41120d1c1a1034605740208116999f058c1b74cc9897212cc25b845912c6330e25486c699830dec1c08a3d0646289a65fc61d197b105c2914ba997523f4a655c01d0022004c00788e2991b10ac639c45f08c212842024bcf8f662f3a039c71900e62a7a632c6d10d8e37c2039cc6500e6187438287030e3a1c6c52e8a9118e61ecc3a58a870a46235c20b8a4a98e73194079807380e631cc51b8c8186f61f62639c07318ca31cc3c4874b0a4a05e43ec4c738e3e01cc63289ef0ea6282415583390e36) (ReplayFast.packedGroup 6 0x1aa454783d30f5216a442684f48d03321416b8e6d06fa25c41b881e701ae029c75a85270a560234023856102563ed21aac2d706fe32441508e6d01a6033c5368d9b03d2014c018841f20ba1e3434486190c1e12dc340834906aa1f1a340c2d71f36306c09d805d015a08ac14286c70d020772859c2a914ea276c73682cb06e228fa858c9f7215f1ca454c50ad940a15546ca50ab945a285c4ff8a5d001a272276ac6071da942a616e8c4ea05314cc26a90291fbd2d762ba8c8501ae37d45ae8052a14f152c69050a58b66163a851c35d06b6018a850c59f0b3604bc23a8062a13f1814694509d8d9e243c74c4b39871e2ce413b509b86ae376284cc7af0f71425e3988a089f133e244d382b713453e2616682bb13f5399e4db82cd1471216e53889b914fe28ec5068a8b0bf61eac42d41038b520f8c7338d7081ff0aa41518cff0d26107c00d80e30832290c3458695096212d414f8379145e324450c878b0f2e03fc534810314e21aac6938a7318ca323c6d19092820728bc39a82c1209a279a07fca2f05521ecc3d78a7105820b2c4f389cb039e06cc6f782170212040c07f8653050a08f47c44f2b8f563caa84acbb11a21423e021845a90a32144182508b8d5a1092844c8e720fb213c182506b869a0d2c031505b8d5a0baa1acc35906ae018a82ac4b90d25413e1b8829ea097272c1658a2ea08b08c41c75043862a08a25b8c58512f22dc281fca910d3e274a74bca8b0b5229fa00ec01d1d2d002600e800895fb007457e46ed803a1bb24c7c01d131d25c600e897092af00744ab494f803a253a008c01d0021003e00e800e802700740094e1f803a387a2f3c01d0bcd179600e85e4926f007449b4361803a0d82499c01d1265010e00e8042808b00740224063803a018a497c01d125d24ae00e892a923f007448f503d846a0d0a815d02b152e1c6454a502b8e421c6c554501389aa404c829501784ee09ec33b814d09261fba7fec4190d193fde00e8053001e004c0088fef806a1a32662c2e119893f8e00e85d90baa018a7efc5330e7d091e12381e09fb3007410b8ea90089256638489589f930b847364edf803a004c76f4d75803a186430d8d749f771f34583825b10dd2d9e2a38b669f330adc7cc4fb38caa196425184ce9f331e843988ffb0e813d3600e8f4c9f13059c1b54f83849609241424f81803a1ac422e84590af2010a771c01d0f1a1e2c079817d1dc53dfe3988ffb18393db600e892b0d91316e291852b0aca03825f0c52d0e6a28dc62d8a6d17c21cbc160873f13de1ca455b4c5b946e1cd43b38aa11efe316c3e38f6c9eff14b42ae8561149626d435182cd0e8d3db62968a37183a28247b6878f1efb0e0c3ec4c5b98b63db630e87350ece3db42b08f669edb18742968a370e6a1d9c4da82cd0e8e1a8c525855d1ecf1f1c3c54f638b4a2dcc2cd8f4982b6347a79dc7990f3e2a2a79cc08701c137760be8ddc8bc700742ef85e300c5136e38784da9e6b2ab43af8a829e631c2c38187a519431a5c6504f2f803a0044007801311513c7603d828e9e33354c5544f01896a0f3c23f4ef9803211e41154ed5803a11d403185d30252167a763c6b30d153aa635a8b5a9ca703741534e4b88a227cc58587310e5e27744f389f703ce0a9c7c380df1dc9347e0b98d1e9c7705f46eb4e2d8d5a1a2a6ebc1750b3d36d6097831c9b0308943644b0b8a0227da573c2bb13b9140628089f09083394c04f450188a227cc28088410c3a279c397860f12d627ac25b84b91b021b3c363890f0da227bc72486930d2a06c474c873f06fe0dd447681eb13c234f435a8c8f13c52106280817d1dc914064f781cb0a022f544f045018a0211444f981cb0e4627943c587af13d61c844f686971b023b941c0838313be277412f8731056e2bec66e450183961c844f6845113e61a5c39189e51b021e2c6da877d0f5e27ac71d8cdd11ce222c4f886c70d92377c25a89e90d121a4c2d484d7036234dc1f189e30d6a07ac1bf89df0d8e377c23284b513d21a4c2d484d70ec60a742c4852b1c59072e6c089f503960dfc1c1837913be3b944f089ef1bae36d428088e71762424c68886d30b4e27b44f88af10e4e27a42d989e48a0327846c0845113e61cfc3a0852d1c4e0b3462689a10d6a39d41efc9e30a7a279a0e5c9ef13ba2b9c4728af711da21f44738bb10f1611444f9873113ea36040e587b706f60dd41cd83a113d63b944ef8e3b12fa392c12f89111082389415c82bb13420f7c34485010d5e148c2ad872c87bf102420c89e3098a0f7a280c6890d261abc106872d052a409405e850102210f7e48e83df1e36110a420c451161627ca0e5c9dd15ce23c43f088e515ee23b443e8be51a7a239c5d88b7b186a1e2c22889f30e6227d46c0891d0f8e278455c862b1ff6277c1c08ee51c963aa40e58409084612d44f3853d211a0f7c76387d7103e0e5422889f31b0221040c64ec791e21f844738b7b1b02401476389e50e4e31921efc4c11d7610f44f683df1d9f1c9c4f24ec791e21f844738bb1067a052c3bd4ebb89820f8421e47d58fde209c47d828c839711444f987311b022474344828d05261c3c389871504c2098c05e852b13ce14f45b587d50cc21c9c35789e5137e22e432187ef03ee209c0e547d5885a247422889ed0d861b4c339867503e60f5c0e387d51051))) (q (q (ReplayFast.packedGroup 6 0x30666f08010931b2eb430589b5146e28843ec8a5d059a26345b98a7b18323b8e5f68a9e98331c24381879d065230ec348498d896a182c5f68a9f0f3a2eb452e860b065232e419487090e062ec44278d110d220c1c2d38a7b023a167203bd0bd06fe06b462c80ff0e5e01dc4da8a6d146e2a1c51087d9059a1ea430e8725153e263485b885d14f62ec45b98d11096a306203bc1ad18b203fc39790c700ee26b45178a69059a310c79589ca9713004c0078011003501de85e81ad00ee1e24461c075084614aa03bc78b035a42cc15182a917121cbc62c90c701fe187470f8ee31f2601dc79588c2a18f1e5c862878b0c3a387c7c987a900ed42ce8598052a18b28bc3d48a68a17b1f7485e50c38f3a2a7a6eacdd500a542f60d682a7217a014c3078794a17b06b415082d505520a9c62c80ff0e5e42f43ca50c18c3a014a85ec0530c3a26b451789cb1e5629a25bec9710a552dbe30e8cfe835b2df40d680dd16dd42e635289d2a09b1f1c3c74f2b8aa21a9485c8f2a96fb2df40d680dd06f2413485e50bf9a220c1c757c5a71d5d413639a904ca17b03cc68350b78652263442e8bb116e142563698c5696fb2df40d680ff212a14b42ae8fb5008a292c4da80bd0e6a0de414c829d146e42dc4e990110e521afa85bc7a70d460b346a788f10fc223b45f280390c9e07f41c7808f036a0c841425095835a425465f8cfea12b2df40d68a4b0c161e5435180ff136a0dfc1bc8a21146e0b343d38d4f11e21f84392838f06522a7a808c21f043a09041294fb58c161e525bec1ad16fa3bb63498c31884633fa5f3c36b00be057c0b384cf0ca52df60d680dd053a2dbe7c38d068c9f0b3c01c8747186203da1aac2cf00722dba0d6c72f14da06b434a8b1d05d6290a0d6c0ff0e5e26b41aa8a2f035a17e467f860f0c3229a453389870b52355a1aac1ad0bf203fc07180870e5e29b44d687350e060de463082d30e4a272c53982cf19fe183c30c896d14d2299c3ee85ad0e8e239c4778bb111821dd431c832103020a141d6824104a106b63978a6d06aa06b44938a2e86ab2c74521864f06a92c7634e872914d506b607f80e3002e06b45be84b5163a10925bec72f14da0d56349829d0f2906b63978355148606b458e84bb19fd2c763978a6d0c9f106467f41ad8e5e0d545218d9f01fe26b4166905d1432038c045873519fe132c4b681ad0e8d0d563978d9f01fe26b4166905d1432038c0458d4f035b239c5d887030e561c942d28a5514e6299c2d98be681ff1cbc38282d706aa3ed477681ad0c9e034c06b8d07202201ac0f4868b053e1a4c34a8379083212c425c84b5145e290c07f8b1d0e5229ac6cf8b7d1aaf1cac52a4b7d8a8e1d1c4738c3517622d340da82850e4a34ec1908a730d22299a58ec72f1432023c05680b1020203f409c8a550a8e2c7432c8b7d0ca61e5c53985a71aad2c763978a550e0e29a485e87a914ce1d1c2d088e70b4e2c72808c64f01a63bb40d68d07083e06b43278fb50d260a743ca8fb5035a193c06980d70d121a4c14e8eed1a0e1cbc3ee872b0c32299c3078a690e4a29cc34a87050e0629542d487291c1629ac1e98fe697f70f4c705464f835a3bb47da835505ae1cbc39a8c5905460a845e081e9070600cc029841f0d121a5485d8a19145e272c16590110e562954327860f0c3229a45588a670f5216a43a388e70e4a4254539464f8e6a42dc4e58a2f0e6a2fec327878a97f70b2c34486950aea045c08a87a7006e06045fd81faa17b1cbc52a87350e0e29a455887a90b5230fc3a350118e5e3ed40d682d705463bb40f4803305420e0c029841f21760d548088e1114dd404639780b11f6a06b416b82a31dda07a401982a10706014c20f90bb14aa023c62c8a2f1782272c16586890e0e42f429690bf0aea416c22a8a6914d60f443d3901108ee239c5338b7b1cc142fe39a90c0a17b3ed40d682d717820a8c15083831dda07a40198053083e42ec62c80b1217a02b434487350232068485f90c18e521b0a85fd05b099612ec1b4845aa17b1cbc20f8689008e115c1e8847914dd42ee70f852aa17330843a341ad8e5e29b47da82d71cda0e0c3ec861d1cee29741bc8a3701ae321477683550e0e39d4295852d0aca158420e80e714962a1c01987a903c606b44e9804705961aa43a388e716f642e404780ad09ee04e42d385a90b3a29ea85cc2850222057c0d04eed9f6a0b5c3978735019e316415182a10706014c7768a6d0c3a39d42b090b78e4a3d9a776c2d7019e0a8c1508fb50706014c62c83550e5e079c8598a2f13960b2c776464f808e045c088864f0af53bb616b80cf05460a841c1805303ce029c00a808d1dda0e0c30c8729027a01740ac81dd05093bb605380cf011a047462c82d705460a841c18053216628bc50c87090e061e2c3cb872514e60ca41838eed071d42d608b811102aa0684327878aa16725c430e852a9f6b0d5416b872f14ea2a847368c8501ae079c0f486810066029c75a808d008e05d40888957070e21360cc813c8d032a843978a7501ae1c1c2108bc31d6a149c2958a6514a614b42b085f902fa2a3c02989571c162a0c1e985a909ea2dec45e8ce486ab0b5c39787350e0e0d5453a8aa11cda321406b81e703d20dc41be805312ae25c485989db147e2a0c5e18a650d02237475a85270a56294c29685611c16) (ReplayFast.packedGroup 6 0x2c6e16d8bc08fc70dc418c473b81ba3ad416e8ccd1782011a39cc609099e196a39bc2a301ba2372144c723219503fe07f828913b51a063578c4c85132a843978a7503ce0a2406f8eec85132a845e082db02d903fe39d873700ee27dc550872f14ea03fc06f80dd051207a4029897111ba1a0454c872121951a0638281c319da30d433b83d307a211e455343f79ab6155c259897485131cbc53a80ff01ae26f4550873b0e7201dc4fb87070f322ab43918a6501361c8454c87e314a6060e20d869281ff07cc550872f14ea01dc39a80ff0d02060c51f82fd0f520a8c54781e915fa2f1c46e418395421cbc53a818303d2364c1bb8c18830703fc3408aa10e5e29d446e84210a56149c1448183054d07e638283d307ee07e2144c72f14ea2a8421089bd0e761cdc03b89f70e6a1c141bb80130d12382c30484b707a611542c18a531cae00e40fcca9903860a240fc4681954205b416e82a1054604f634090bc81ff07cc550872f14ea0054046813d01fe28fc3d48a8f0ac214942938177216503fe16e80ff054504f600a8aa10e5e29d409e8e5302ea0d968598692827b01dc3978a75154226f439d873913ee1c1c1b2852b16fa106c098813314a628a4541813d1732299404d89970fc61fee7428aac86cb00540c1cafd027b1e9454740ff8f2e0a84627817512ae04f402e815902aa028e12883b680ef1cbc07f8077137a29d455080a303061fec1b2817d21650d962908c4313b60b3c20d8a5300721aa42a984210a36250c1538bb515fa28fc4b88a8f0f5206240bb8d4f011a0d9447747fb80ee1cbc53a8183014617e455080ff137a099c3838b1b035a276c63f88dd01ba394c2938bb515fa14b451f8a8f0f5206243fd8b6314ca354c00781770c2e0234541808f0b523f3427b4d538bf2184c5418eeb0b52384c4c34c7f80ee2a843978a75163606b44ed80a301fe26f438283b918fe02f40bd8ebf14a6154c3548cff0c122a3c3948a990e561c945328aad0f36354a75fc0a318fe05ec03b872f14ea3afc30480129d7f028c397807714ea31fc28e817b154203fc4de8b1b035a276c1678043151e004c68bc55115421cbc53a87070966184c705897515063bac1e98a65153216a469a8d5c98ff01dc550872f14ea060c58d81ad13b6028c07f82a70a4e2ed451f8afd1a2e1a223fdc9bd151e06243d4852d059e294c35480391a9e0d5447788f1185e1f8407d80f918fe1fea68bc9bd151e1ea429682cf0bf21a544c3874711da2f9475f8d168ff701ec3fd4ebf96c611545328e0b0b5201d430b8a82963703fc03b872f14ea028c0be8b1b00a60a7455089571506079c0c185270d1226f43978a750c122a3c2a889db059e17e455087070e061a543d2874711ce23b45bd888b17ca3afc5b1845514ca382c2d488dd09ee2b742c64ebf8d2a276c4de8d179d2a294a58dc07711871a4c55047fb94a626f46a788ef118230bc29689550e6a2a3c2c18189130e139c07d8ef3029e415a336c00f002623720c1c077154207a4051872f14ea327c2118521054e05f400840a380ee2a843978a75163641b4211841b14a6060c4ed86a900ee2a843978a7520da106c52980ff137a2c6c21188c30306276c01c81a5219a28fc16685530812433c4aa87310e121c0c3a388e711da23c44278be510fa1f8405184410886435424587fb06fa28a418683051d7e051433647fb95421cbc53a84230021060e68b8c4281470b342a9874711e21f844778c2f11da21f45f2895504ce00e43278441088603e4245818321aa1fac3eb87fb0146024c3958a6481471f241ea80a2a1ab41140fe48c381fe01dc4de8b1b0e5e29d4550906d0846433451f82cd0836294c2a98421219e237406e8c4313b61aa44618746a0db2c6c03b8aa10e5e41b453a50d381ba14aa868c29d0d25433e03b8725219543361bb805305a633fc15150cb8f322ab2864c423218f004485950bd83d2237258dc07715421cbc53a80ff137a06b44ed8b1b0a5602f406f80dd0e52148c709872b0e4a2994556869303d233fc46e8799077214b403b8a9901fe26f4167872f14ea1c14381874711ce2ec46a98a530aba2a3c2de8aa70ee211e46324d53859e1d1c4738c350c9e0d546458099012600a258dc1ad13b60b3c204841b14a6154c35480391aa62ed4395872914ca2a643928b1a9aa7108c5afc0df19fd2c6e6a983e316be353a0b6c7a7147d01de03b8383163605b2844c8270fdd230e476803917ca07ea0b6c077070603fc39789ad14da06b44e5816d14e6230c51787950c2229a48628d57859e3caa461c383176a05ec68d416d80ee0e0c3978a6d035a03fc4618a2f176a0b4c06c816d053e07a40188d5706420d6c1a487990e5e26b44e582cf0e6a1c0c12886a5076a1edc4b68a690e8e239c5d8877316e21b445378a671b3f11f43634d57875a094402e8241050a1cac05a48c38e5e01dc1c180ff135a1cd4381879d118617e40bb86110c3625b45348a67031216b431c88bd176234443ba8a19163b0c8418c48c380ee0e0c3ca41ad85aa366a03bc0ff0e5e06b462c90bd06fe01dc46189ad14da28bc50c8b89059a183c6cf8bed14e626346ab841914862c746a74d579aae1a543444d578e8e152c6ab498d86521c243819088918701dc85e837f035a316407f860b11862632859c4210846003c01a4f9383d2)) (q (ReplayFast.packedGroup 6 0xfda1b2c72f14da025c20990ba83b7079c0ed83648a3b1ad40f38b5a86cb025c397851d0f2e1a3c3c681e707063e4c1b2468f8f2e1f741bc8383218a2fd45c4451d83ce025c39787090a3a290c2a3868f145e1b841c182a702e6034c4d6809b0e6d1b8628e872f14861a3c517854703ce07cc04b87090dc20a9c14f8065135a038c04d808b0e6f1a8c3a388e7176609e4190832318362862370c72f0d1e28bc0f3809706fe286419185470d161a545c2468f98c6025a28ec1e7012e103e207806f1f2512fe04d8a13133a28f2220c4210069103e0f383eb012d0fde869861d001d0fae037836483f3152c2a389a880df0e0c037410b813630f413c40ff91e21f847a1409780ee27dc550872f14ea025c51f82c1021603fc06b80df01ba26f41f581e703d225c402989db0086237429186130c121a2470585f915062a3c34a89871a2e16a45298a65007207e21f5c0ff15421cbc53a80df1862230a144c339072103fe3978a7502161494550852701fe0a9c0be90c8827b09e456e830681ff2a843978a750216149c20d8a530842149403b89f7012e28fc16080ff0e6a079c0f4897115fa276c46e817d02ee2a3c3548079054202342a6874705fa023c47380a916f62ecc1448a64821701dc4fb8097147e0b0407f8aa10e5e29d439a852d027a108420d851f14a60fac4ed86a90e8e239c5d88bb307ee07a44b888dd081e0a8417e855b0ac2042c5328a8f026228a44ad8fe50ff5103e384818502ea28a4739808c87ef14b44fb8a3f0582106c52989db0d521d1c47887e10a3e0a9c0c28e5d14510fae550872f14ea04f428f807713ee025c51f82c101fe079c153818514520c8c1c783230e121c0c7c8418588460df403a413d80ee27dc04b8a3f01fe2a843978a75027a02f406b851d137a0fac29682c10e5e29d40c28a530d5200e43a3864f11de026c6178a6501f215540c48a8e830b14b4550872f14ea1c246ad855d14ca2a3c4bf8cd9155a201c5d98c151d0904f6296807713ee025c51f82c101fe2a843978a75030a2a6409e8a530aca2d8c4de8a6507ee276c7098c15163e1d1a1fbc6b5159504f6550852d030a2a6409e83eb93b6079c349413d81fe1a7409e41858e5e29d429585f90a5a01dc4fb8097147e0b0407f8aa112aa1c24330875b13b6061475a8bc30ac2294c5328a8f0d521d1c47388ed11de2ecc69e88c110de3a6c25f87f3119e12fc3548ce5191e16f4370418595421d6c4ed872f14ea14b403b89f7012e28fc16080ff0d4a1d1c4768be5030a3bac52943b38d5e1a3a0c2c9bd1d2a276a09ec07713ee070c162872f14ea1c143a3835511ce26f461a80d717862d3453240b788460ddc863409781fe01dc4fb8aa10e5e29d405b8097002a03745b18b1b14a6276c351813d216637d44de855306aa070c458413d80ee27dc4ed82c50e5e29d455080dd16c6294c35184e701fe25548698bc30a4e17e44de852d0aaa061204bc07713ee1cbc53a8aa1016e04f44de82c709ce03fc4aa83b3012e2d8c293852b1636294c29685550bf2276c35181859a9e00e454788ed11de131443e88c11d2218ec31b818509220d540df81c307d5025e1d9807713ee1cbc53a8aa1016e04f44de82c701fe255405e80df088223741dc869303ce014c4ed804307ee1a9452985530c9e353c01c8355012e024447681b7037e1f243e6887d0fd621c4260840f0885110655083b303d2230a1d9c07713ee1cbc53a8aa1016e04f44de82c701fe1c0c20484230842106c46e8a5303d2154c351874711ce23b45d8887d0766301c15389db017a147c01c864f0882023c1e985090e4e1c8c2d38a991ae62ab21d9c37700e904f606b8bc305ba1ce205bc0ff14ca02dc1d9838b15421cbc53a813d01ae037c4de873713b6079c6f08d068e6f1a9439b413d87162a843978a751636276c3528737137a0b74151813d1cd91cde03b89f7058a2a844aa872f14ea1c24383809b0a961d1c47388ef16f62ecc61784f709f23c3c60a8cd5092205441188a990fde2c1c435881b0e6e294c5ed818f0b7a39a239bca99085a106c35683e9193a0ee446e43b381fe01dc4fb8aa112aa1cbc53a87090e0e01e406e8b1b13b60b1435283b3137a010c04d854b0e8e239c5bd8bb309ee13e41448f0f182a3354774849102a20f4c547823115321fac3e483d514a6106c2ae86ad08bd0ece06e8b1b011a005c00a8eb505ba42a46fa80470e6e04444ab884c85131c2438383b2816f299407f807713ee2a843978a750e121c1c0478289151e150c05b807901ba2c6c4ed82c50d4a1d1c4738b7b17660ece27b84f904f609e42de815100ae1fea05bc08f14ca03fc550872f14ea01dc05b80b901ae3ad416e813f14a61a8c26283b30a561ce6210891911b90ece3978a7501ae42a451480eb0a860e2c03b89f71542255438385f90766276c162874711ce23bc5bd8bb3118213dc735863b1d0638aa1d9c2dd18710a2607f8aa10e5e29d403b83b30f762ab414480b701ae158429285270c121834863428991fe023c53289f701ba1cec58d89bd0176276c163854b02ca1a943a388e716f618cc54186010b3d03fe550872f14ea01dc3cb80ff05121e943d38a8f147e0ece39c801501ba1cec58d80bb00ba05740b1825107660ddc00790b30c12434a39cc0b70172035c75a8561033a017c0b287390a49) (ReplayFast.packedGroup 6 0x239c61a87fb0e4229aa3fdc7050fb919ae3fd89030e5e13bc0ed8a69012e1a3c03b866b13cd2036397807709de279c03289cb03b61cd4558872714d6070c16286a50e0a2be23fdc1db0e5e019427789cb0d4a025c347807713ce0b1439a8705118e308c3a38ab10e4e29ac3eec1c30ce919ae38188550ee6231450c832114ce377430c8b8883b71cbc03284ef1396025c347807713ce1cec33581da8eb71b443698a6f14d61a4c363868b079e422a0edc7090e061e2c82e8bed0f6e286453981db145d1cee1c186110f2919ae3078b8889df04f4207809688731a944e7440f86ca18741fbc61f00e90d961b2801521a61e541c190b286cb1e541c18f93216601d403590d106c90c2619788550533214c183413d827a2a7c14c807713de01944e9872f14da025c3cc830907ee28dc5828a870b5a2f1453d43f780ee27bc03289d3058a04f454f879906722fc403b89ef027a2a7c19c879900ca274c3528299058a1c2441c8c2304f225643a38a9109de1ce2184c7090e060dfc1bc8a21146e076e1978f911cb904f614c813d00ee27bc03289d3058a025c3848d1b146e1a943d381db06fe28841918e5d10be20e461182790e8e13bc3918a5c83b704f40ed4299887204f404b83f7153e346c51b8309150e103c3978a6d053201dc4f7806513a60b143528b84887304f404b83f7153e346c51b807713de0c8c82e8a2087ef025c09e83f7012e04f4184866b150d0c2604b830914f604f403b89ef00ca274c3978a6d0e121c0c82f8b05136a28dc21c8bed153e0ce46a18903107225647878a910e731c9c52e44398872430a184c13d012e0c2421c86e18f322a7a21ccd1b0f4e28da184c309150e04f404b8ee306122a1c09e807713de01944e982c5012e1c0c3c587b7146e0ce46754309827a01dc4f7806513a60b143978a6d012e0a642078309012e04f420784390dc228dc1bc872f14da01dc4f78c7b136a1c1c5bd8bb10196231452e87378da61c9c54846e1812e04f4335c40f0e5e29b414c807713de01944e982c50e06350c4818c2321721d1a21cc13d012e2a7c68d8a37081e1cbc536829900ee27bc03289d3058a1a943a388f10fc2417472e8a20881f1e6c3d48a9f1a3628da14cc52d0aa23bc209ec72f14da04f404b40cb8b523172032c0970e5e019453680cb027b187c09e40cb8196076e3ca8096819701dc03289ef0e5e29b40658a5d1cee26d404b87090e060dfc1bc8a21146e0c8c0ed8555081e2a1a0edc0650e5e29b40658a5d1cee26d404b83830fb20fac5258553008a0de451b837f144201dc4f782c703b6149406e8299053a22dc21c8a8717de2a7c3ce898d0e8e1a5434e8737043910e619187090e06103e3d48f911df90fae2ab8cbc83b7032c0328a5d0e5e29b403b89ef012e1c240ed83eb06fe0de45108e1f217628dc1918e770a460a6414e82c1136a14b42aa8557150e01143d48efd10be20e461182770e8e06d434a821c87d7025c3ca80650e5e29b470f809683b701943978a6d012e10740378e1f0f2901be1c1801280cb1cbc04b806f03ce145c0328a2e82171ad47fe4065812e032c085806f0e5e29543918a730d1e07cc38181db1b3601944d68c4d05821a5435786b514d6355452141db82160ce404b806f0e5e079c384870306fe286434586af107629aa037c1e700de3e4c0f383ea821701dc72540cb812e1cbc03b80cb13ce27bc0f3840e8197025c39780cb05520b04163810b03ce076c28b8a2e83b7079c6318c0f134d042e06582c70582025c3978a6d146e26d407bc3791f91032e04b872f0e12076c53680cb01ae037c4da813d02162a7c07b8a8712fe0fde4938a3681ef025c0ed872f14da032c06b89b50a9602f406f813d02162a7c04d80dd0e121c1c3818b05146e1e7419c8279206e20f45d986d1170e30bc47384f709f218cc07b87470b4e0f4c3358a7b0d2a10e4548859b14961a142ae81d10a460f3c018413d8c3a1f62085c72f14da035c4da809b0a9602f404b87091a3628dc0858a21064609e441e8c2f19b22fb4543410b812e346c51b854b0e5e29b41bf9099150e1e9c66c8c2f11de1d1c3908ab481971cbc0ed8a6d012e1c2438180cb1496151c085801707ee109c370861d153e1e2c82e8d1b0f2e288451b83230d461d1c4738bb3109e04f21fbd0d30c3e0fda370c1db012e1cbc53680cb1496151c08586e1150e16f43cd80170e121c0c213861d20ba28841978ecc8dc3182c869852501ce15844da8bed20ba2a7c510899714f6166c324878a8217076c0658a4b0a8e1cbc53684e7012e1cd4384870302160e0c30f86e1116e14ac1e5852500de0a847e4820105b6082c4da8583146e026c84c8a9f0f3a0ce481b82790da22ecc34288e715221a743a346e183c601ba085c1db012e1c2438186e1116e078c5d782a7054628dc1bf82e1144226d4191810a8e6f074454846e18e5e076c536809706cb004c20e90ba81971cbc0ed8a6d012e1c243838365019622dc0f18baf00de0a9c1518a3706fe0b845108011136a0c8c30e84170a96026c13c852916e620f42ae8a7b170e398454340cb8e5e076c53680970dc2187c292855d150e0e0c39781db14da01e40f987310e0e3f244bd89b505b6152c51b87a90312032c2d385a91d6229ea065c09b18ba226c5bd880d117a03d481380cb0ffe1f92370c00f082e)))) (q (q (q (ReplayFast.packedGroup 6 0x19454e4bc7978e296a63fc21100da0da400a8019080a017c09c85a28b4318642d0486790ce3c6261ece270e8d30c639f8a9c98332a3c532852f14e930563cf8a8e981f29d45478cb314c908461088c0f08f62a9a607c21117e12ace5598a94980f2a3c71a8aaa97e33dcc5534bc78b7a2a12188cd371545084600c86190622084438d80190c320c44108871d0c320da42cd4bc38f421e7c5194baf975e2f0c4d5853b14b12f0e297853513612ebe5348a550a8a26b25ccca090e6629b2188c59b08da2d6a108c68304220c445ff421184222e1630c878a96fb3cec55487a515192dbe42188e71c1a28344dc898514e1084e0328a0d0e6629c2108c61906ea0dfc0368019002a1f1c2cd846d096a12bc1b4840117fe15a4291872b0a0e115c18a812f0ca603a4031819f022e0be4109821104992d6e3918b398d06101258bc4a107fd2c1615482b1054623aa57cc6930fb12b2e7a68db4956b05e40b9831e933b05cc04580e8931b01942a187a90e85261e2a18533151e180453a41d983b20b9c14249198c1a1824336c0110cd9230e03287990da62e8a398c6c7154d025e5ff8b430b4501960328731012d219e6548aaa8c9f329c27a84d714cd147e0e78e7c83b713742fd85390a1d036e0908006812f3654508851f03b6036c04b837b0f29036e6ca8a110a3e036c4ff81db140a230c5d641db9b2a284428f909701b627fc6ad89fd0d4623ac211898d0a4614ac04b87a50ab6380c4d1885915f2283c50386d309fe1cac2cf89dd14060b1c46281db1205147e30e861f11d5036e6ca909710ce108c4758a110a3e0dec04b8a0513f61e9c1c089f902ea036c20d89fd0a8e1a8c29285611f121d1c4738bb112322674688451f8f2a284206dcd95212e219c21188eb142205e406d8a0f2132380c04b8a0481b7365484b8867084623ac06a89a301b6108428f894302e602f420d89fd0a8e1a8c38387030f3226746b18a07130e193c4e081e50cd5261e4d1809b1569219e6ca85231b2a28444338e03141e1c143818987140e2c14565852a960b15842b28a0511ae27f2565cd951422425c4338e03141e261c50386d30d2e14b43cc87070e0621644ce8d630ee227f44818c230e8e255c70c499d8b4e16cc2cf8a02930f3654508909710ce380c50784e70e6a26745658af906f63bac4c38790876707941d94af981c2005456ec6890d261abc0f54acba12e14b43cc8d950e0e1c0c49085610aca28144fe86890d2616f435186af03d6069439489dd1c4a1d1c4738b7b176213d43218ec91ba23ccc81d499d8a5636524c3c7b70b05219e6ca809710ce28144ce855d13fa261c503852b012e28146ca855d13fa1a8c2b08f8913f61e9c4d18d4f11ce2ec450880e110b205e484c8a0f1596280c7f0878e959727ec38185b3186e2ad639489dc933b148c6ca49878e62019404b898d13fe151c3518d951422281430589fb0f4e261c59988ed0e8e3e242b08522931b01946ca87311422281430590ad0a45261e0328d950e622844305870518ae1b4c48ccbed141d219e0328d950e62284404b8a050c1627ec3d390970e0a005448c852b0a4623ac068855d215a2fbc4d18f8913fa27fc50786a31a9e239c61a86930d1207ac3579095140d025e39880651b2a425c04b89fd10ce255e35a8acc9233036c29548678e62019484b8d95012e27f420d886703d606c448c86d10d92282a48cc73100ca270435289fb0f4e425c6ca8a11012e27f403b89ff0a860b2c3a388ed17ca106c69e8eeb140e07ec01b88e7186a1c143808673097a0f4c22d85651e56268a433c0650d26425a04bc0650e62025c503862b1422365484b873510ce108c475861f0e423d9a467c6a305961a3a433c62b0e6a219c475861f0a56230e0bc879490cf18743ca852b1a961c846bb409780ca1cc44fd87050e06025c16089dd0e5627fc46b88618e4a283a41dc1d50509025e2a6873100ca1a8c4fd87a70e8e23b469e809707c620ec4ff48538a461494211884d81aa33fa41dcc8f0da61d6e3918a0e812f1cc403286a313f61e9c2a6874711e21f8447788c111da21f44738c350cc2131421689211422365484b87350e0a19cc21e84450da21b4c36a86d71416102450786930d12025c361879503e620341c8863d0642169c3ad8a031e9638ec1c2480d830e062478d475b8b521cbe39189fe8d1f1e9c2a68861191d19ae357868a823f047c72844ef8f4e0b2c1c744ed8e5627fa0edc0651b2a308c3a3852d0a4504f61b4845c812f187c86040779ab62d8c30f8b6e80cb1cbc04b813d09de1a3c03289cb00ee279c16287090d4a076c276879520ba0de41c18a19162e28bc191885f1672308c0e1874714d6416c55e44ed89de1cbc33586d114de1b1c25b8b8909de1cbc3ad8a6b00ee279c03289cb03861a9416280970c36299c0fb84ef0e5e19ac3ad8a6b14de1b4436384650dae01dc4f380651396070c2fc81db14d21a9404b868f058a24d438487070e0a1c0c4168be5186a2ecc44588ed0cee09ec13b90170b1216443a38d5d09da05343fc8ee08eb719ac36885f90e5e13bc0ed8a69012e04f4347807713ce1cd438387030e4229cc53786c708ca12dc3ad80530706186c0bd81770f1a299c3e385ad1826162450c8867120e3472335c4ef0e5e01dc4f3806513961a9416280970d1e19ac539880d0e8e) (ReplayFast.packedGroup 6 0x21e0438030880b10144b98723219110165538973221e447c30c8b430b461c8c2024efd8b7a2a1a4b9c97321ea3bf430391130b3e11542298fa49dfb3e444b991311dfa3e444b990f52226166c2cf845508a611ec87f8652a27f0ac416389a2a26343d43028af12226167c22a84530ca605ac87fc155220925ce7c89131217a2a847c89131217a1afc225845321fe25cc89ec61b0fb125ce7c89131217a1afc225845519c60fe4897872b0a46166c2cf847b224625ca0d0c645022e0bc40d0497383963e4464e8972a277064c67051398ef61dd43b08d2ea26b04cc0344d078da621524b9cb7d1bca341c4758cab1dca00447978edf115e25cc15886d315a142f635a90bca26744e43ca51319f221b0c36084550896432489883d30d2a44d489c872b1de62df48998aaca273377c89bc61b00e944d67c886c30d82115422590c922622df40e583d30d2a1cac3ca8aad1de644ce0928aab143e270c6a689df143234bc33d82c5166e2582898cddf0a462d8c30b8cfea25f140c5fe4f9183962a9c8868794862338d41e983690b3618145be8ab115463e44885873f11ce30d45528bc70ce61c44188512d8c02148a895c85513d544a64278302a24f08440925123825204cc8918062a24b166c89085a2a2473a84034495f9af6257a890c17718fd447e2cd911d8e460da2683c00f1a0e014c153511b951626e42a28a6095732ae456189dca23328542a68a1ca22f155461251158266003a889cf270802129c2cd5111838627d2887c5d717f9443630c861b12cd44160078138a1eb17345fe50bb9b121dd2729c6b11535072e34190f515aa42ec1e583cd0396129c72985cd07de134c882510b94be29bc86d8aa29ca743d485d8e5307960f34882d1051aa62a9a884ca07056227b2883c2250d99441625d8012a17705f485d50f58396140c87a51038c2a1e2a87ed0fd151a2aa43d48a3ca20329cc4fa8a0f130a26ea87fc6191b5943f687d8a3b0f462a2a87dc79b0f3a28ca87cc6150a4543de1b98010a1eb072c879c68317f9436e26a90da9d9b1d8486b8ecca1e3289468e89f2a183005c23e90c0a1df2a3c3d58a3ea1db049451450eb8ba6018a873d0e7144543a653184d514e53f967f28aaca1cf34744f850e59432030c4d250e38a9614cc4d650e195161eac51d50df9a5a329a71fc7b71c7d436686c90dd8f321e8451d50db8a6634da86cca3d0f4e2aa26f1c2231bc600425b7cbb116de27ca86bc32f0652278286aca1f1a2228d24b3c0130022259a865ca8d0a7229ca860c24d0b4942ee0368175168616926a9c61900252be65d88771154909360ad81750271072e34190bb219638ec6a98af9212a09340e590c095f3072c1268d5316822c4c0358e3b15f1433e15b8740a1970934864c3690d8d431e0078af9806a014c57c4d538d06354a610cc2109dd37966f2800e9aa7072c1268e3b2176431c6a98e11001d431e2cd90c388f619b26a9c1cb049a354c85d90c1a17a0fbc46e50bd9e4e1b1a85dc1cb049a38ec57890b980a6004c00790ad806a2be284bca07057626ca6a9c3691aa6425c708859aa12f0da420285a2849b1a0c1265095801e12dc832508ba0ca2372836cef3155638ac3a050578b7a297a184c259061140ee29e853314813f267e48a64a04f3bc4556501789360f341ff4307944a27cc12c83069fcb1e8451f4fc994a614c453a491593ea3af44dd4001800224527c8c06515453cae7dc859e849b09347958375154d3cae12681cb012e04dc7958e3b1f220e245778f938026236a7c8c37f154d3cae5a183cd00d509367958723049a2a9a77ec6030cd935366a689de9c57284415889f6849b072c04b8175049a186477e424d9e56025c0ba8c7f1dd2072c1e986950b362d0c24d83cd095e12d4200806b045a115422b808b025a148c031872b0e3a2c2c3c587971f220e143db839f07360e841cc824d023606d44b68b6f186a2ec47158aa49f2305d463f83791a9e194c0cf90b5052e0b8434986c083bf077c1264f2b83963caa7a5c6b320693d0e2a08a689e572a9c1b48d5315de3bf278dc79d1fbd2b0e5618a0d055628ea561cab915853c667ef854714853c3e54787a515553bf60098967801e236a202c013001e259c2024ef380ca2aaa778c799155531fe0448c7e9ddb28f43d58a8c9dd3383c5524ee38116216463f811a9dc330545564ebf9be21dca758c06514c633745464e7394c63f7c5394e6b949a151c52f4e69944e27d451e895b13b1394e22984a1080d394622583cb0805072e0e58e3b0021392e51a833913d9074e0e9824c8a37146c2124e359be22a92715cdf10cf61dcc50f832f13d9387e1c080109c27276c6228a3e9c1b38943a34e03944a285c60489a49b2b38045564987930e29926aad093147d354e0be81750b3932a61c180108397072c6ef8aa698ff055c09c4bff957a293c5388537151508465558ca91559072e63f821100da00541e9861915e2166c5ff846d096a12bc09c815702aa1c8c6a9845508ae0ff429186530e561c740e5878b0f2e355454d4d5d84b22eaa6aac0150d2a1ad464f80e90c8a25b45b78c3517622a946f8885513863a2c50f4d5380321a0c2004c7f8d0631fa0aec53314d9016602c873e8173045c08c815d01710c4652f8a890b7a0c426a7c3791ecd345e50c84d5142d32a63cd8a8e993b)) (q (ReplayFast.packedGroup 6 0x1f9c8ce51ab85b631a44bd8bc8a3530c8c160838ea31b41ac8c651a799161c4432151a584da13e28d1c53109f1321e27e84f5013a321a8d0ca2b0a8e28b28cfc06b0901467601d844491a30bc40ce83b6915322a468e88d0a33711f4487519991ea16f44704cc9974233240074acb959611d43664acb9596018a8b2c13717422f648b251979ee636dc8cac47520d5464e7f190a083a7088c0e94d5388fa354a8c6c319062e04bc8c65191892a19ca8c7d0a306e23f5418b918d844a018a8c5c8f10fc2239c5d8833d02961dd28c4c93321411bbe1a086ee92bb08ec4ae51878b8e400c3ba46dd87ca1b743395185882600d20fcc1f91356154c5205183a19a0a828c0ca150a8e285a8bfc2cb059a267a8bec5c70b8a1faa8bdc0cf006145e652e8fdf14d9113e295844f0a4945de4f182b113f945d64f282b113fd3b9e1978ee6a2e70b1416789a0a2db270c15c89f8a2d719fc8b4515da0d61f8a875c34b047e0c5a7a9cf5314a141ce6df8d869ea729042de8a4689a7134c5774edf86fa00426a9c41307a134c60ce8652974304dc5a08fa7063216947f18ad502ce12742fb40099f4e002418c4ae395c601aa59cc00f1dbd2b562e790ea9583039c2954731802633fc8394683867e1dd2269c47700d5101623b80128803018469841cb9aa6150c560401b9672072c3ca9169080a1ac400d84a70d561cc420044059672072c3ca840488ab004c09a85a4880b006c34185d11e1e006c34185d708aa10141e585dd16720f342d28d1f002e04e45d08ef30b4e0f4c34a8ad52215115600d86830bae17444998b39094e169c1e9869509a63d4c1b48407220e11542918ef31e1e442a269c01b0d06175c2e891691672129c35684d28d0745ac00d81cb0d063f8c8ae8683003645b47f146838d06006c2538f531672169c1e9869506d2101c22a8523204e338c77985d300c6441c8855169a2d21a0c1b486c7153545c651d833913e545be52c84c51481134e80b83ff09a60f2c2d284bb026a004a8b6d107154d45a659c81cb0f2a45a48b5c4050e630f3439851698036072c5538fe322ba441a8b3c035006214a28aec5971f4d451611e86cca2671e945434b3996724434553511d9f46240a59ccad50036072c20284a7167216547d38fe295ff2bfc4fa51118c32186c0094aff94a2298c4ec8a97151a2bfc4dd50f3940a16f44ff5057a0ae2a225c7ca4d13aa29bc4f88a5f136e135401685310a6a26a200dc01b171e0f342cd50bd8c06181c0095065857227fa6a9ca410a9a29625c7c01b079a3bd46a98b8e9e870fbc3614b8f80360f345c74e8982da2aaa728c9e50386272266cc9f114be28e45448cd9136d2e3e04b8aa69583151c52348ab9582166615b82b91389025e77a8ddf0025006e00d80970b361a0c4554097880a16647448ef5171e025c2cc8aa6971f3a2483288da919b233412b82ad171d250e4a189468b3316642028e8d0d06006c455c71d06d1166620281cb0b3237648504599839610146db801b1e8641948b388b68623409c3028b7c80370c4400d8405039622ac2cc83110d8e072c2028f4311551666746849b1d1a1664201831f044a018c0b188b71ca242527a1c59906313a362d183130d9939460bd808c92c3186c84a48ab862210146c090a08a0f389c3a0431180362a6a04bc6190021006e20281cb012e377c00d8227002204d418f401b812e3a3434184050036237488e90648037025c34190bd012e3a348138683080a0c441e986950d861154225801b11ba04dc832909506d205ec283808c80372d0429188df11a222ac45788e300360b1472889609d1b072c8994097880a072c04b8135026e2a9c8a287949cbf44444ec4e518da63a344734bf180d201d25dbcbb71261100e113831e86231cac879831108aa1a0c2014311880a397c832868308060c4435888b71ee62a6a188c4051cbe41941888bf111b90c463418e510e4a072c34a8bc522660c42728c683080a1c947288e5f20ca1a5445b8f73154e43e4188415d82ba297272fc68306d11016202871d080a397c20186b11e862a8272fc4051cbe3d0e202915d1e86459e35586b10e3a100a8aec71908093ffe54889d3146e256c4f74f43880a1c740e5840507a61a0c2018e5108aa1af487c90791ffe459c38f8a2114ba3d0c7768a9f0ec2457448188951b1a29b27a1ceed151a2a144e789eb14660af44b44eed97863bb2731ce6314863d0c52a51679ffe3bf652e8efd153d3ffe3d98ffe880b1a0c20251658c2e003a8b1ce010ee9458668e89f6a2bf38043ba90d71451455e3a082cb22ad45763ba90d7143a277c6c38a12a2b71d845105141a1ae45044ef515981a633fa8abc9cb1fbe27228aac06521d9454e300859a854b014c67f82a4a2a3022c018514f944e28742de8a16a29705ec8a5514d8d0e14aa8a5c1730b393ae675c8a64979300c40198bc8a29327dc1608a3ea28f11ec301859aa28b18648a2497392e629ba8a2c01111b521de1818b6910ed438e8718a7114c214d44dc50e3a1c6295429f89aaa2870e5c51b51418672284a898c011116d0c163b08304875305641d4511f942e3fec4ff510f80ba08a287fc1990225432653485bd14a9380e70189de9f4b42240e34f9180b2053c69b4b5b84be28324b9ccb1136d10164b9910f080a01b477a8b4308ea2d6a7b2cf650e81) (ReplayFast.packedGroup 6 0xa660ab830505310f2e3de857705ea1d72182caa10f7a1e2a14cca911442297414c8a3714961b4c3d0869907c6424c48188c70ce61c4c84988fd16d20ca4182429982ae10a42b99201146e1b4c3d09093120620e47ff87a10da6424c48487e10ae6282414c8953023a274c17b80410eba167c32583cb08c548060ab85730ec210a451b8a6d136a1b4c3d083290ee6240c41c88451fa628247ffcfff0f662a827ffc75d0e3e0b8c7ff4fd384be0ad47e950f5881212f422c43cb88c20f2c87a402d858600b277ec2ab055e269a0abcaa11302055a4b4ca5b13ca25a44e44157953e1c7c0ab4e5b92fe26920abcaa102ae314c8c88567144229745438a3713de396c4da4157950e3bb42148a2114ba2a4451b91e513de29b43b0890304b225fc9058839136a292c0ab8ffe9d7b235c3888d6282af15e40208ce319ea118a05ac08902ae02d272dc25912fd2d8651f89bd1d7a27da35bca1914aa29a451789ad0f563af2214caa10d6e349c21447178e2e13d235bc4290e3a28842148aa1240227bc90686b70d72396c90189d314da483c6948a5d0a62135454f832f04b225145438efd0f3e347475b8903012a027444a883916c23632907c2ad057a28248cc8a36a41b2a842148d29152248044f78aa1153e28843b08429150e3bf43cf8d1d120620e490686bd1496480c9058a6ca41b2a444f789d31ffe25a48cc82ad1411482e52e8a9f150e3bf43cf8e08a41302547ed490192023eda901d2030851481e25586f8a38300d403591c0a40b12bc24c84cea40746443aa878aa4031c7c21451ff87c6294a8fec7a1212547ee0bc8386a3d31e7c52c51998f6a2f5a8c8c5250a46039c7a4516b8b9e11b42cd513386f6443e008800f00261e944704d2d8a6634b444c4429a21e10a45508a9d17da44ca8adc7a51465454e3d28a1ca247289c3cd8a1ca21f2a743708428a1f31e64513508f855a27ca229d15308a63d262cd8f490b4910a62148a9ca10b2c4c89a859e964302745904f71818a02547b8504d86f62ce26afc5bd1abd0a6612f876106520a648494ecda2f21cec59c4eaf91de30bc66c4ea194720adc505442988522a6a6d6c06d0709320650289ff13ba31744d1442988522a843c587950efe1df42cf8af11c761b240078011221d2eae248919095b723c43f091a895832bc43ec4ab985ae038a214c429153522a612c8bb1109e439c7578baa8f271584070467d8f6e1e4a280c33909dd114e3248c2488532a84229867d1bbe1ca4214872700ca1a543c587950d8e1edc280847508fa2b045138cab210a096489188a902f2330455c8ea11eca2b6c0344ac195421e543c587b700ca1a543ec873b1582448c454817912be2ae42cf8ea10e82447c2d3806911ce3b340468b7b1432023c44c48a995aa3b542cd4731870637d4826457d8afa423a214c429153d167620b90f888532a6c21491e9154245e403286950e622ac439f88e70b3a32043c5459d88f61b1c368884f1762456c3b885a7229e43cc2ce825f023a0c32398c731082e33d46d644298852019434a91e903961cfc4738bb108a63bf439490e68853019434a91e903961cfc4738bb108a645ac55091fb0e6210a449d87290f161e543e3837b0022003c8cc88a88e631cc455051fb88f619f436351e98e4e114a398cbc523d22b042278730a3f311ec48751799a9e1e528b4c47b12c5114e229878b1541114e2298a9ea10b1cec6554453954245a43db84530d2a01945488a5d146e28847cc86d3212628244818c2322f22c9482f89b4854b0a94069908486d724bc11e836aa3ef287c51a8f99140d47d68f98cff023147ce0b78179023147c60328a171fbe286286acd7321a947be00780110da622ba8f3c2e7039e0a128f2ca9114423bf436987610ee146e60a68342964f11d459344538d7e2a8422986f1003645a45c8845723c945a68f38aa1190332043ca4453a3ce1afc3608aa123721edc2e6859b08ea2a7c5c8845308af05d43ca44538ad21734032869523ca1cac8b4845308ae1e5458586d10df2194c02982450492060410b82a90e82239c4788bb10fc221541448a12a37346e454f51eb86f632aa8dccaa10d7e479c8f580650d2a2a448dc8a210da61cfc4738bb110aa1cac4f751ed849e0eb2640cc810f8d47ae2278bc523d32b0467f51e7a3c22a6a8f2c5cd172215a48f1cc7f0a11478623d8ddf23be258a184c7610611477e255859aa3bb0e045d08068a3b704b4007846d00c53b9e3b08ee6a37f11ec8df51d9865241f63b0907ca3af298c2998a72a0af415c5524863a20a004c4314ac18c2a05e40ba85a5089e2b0286bc2f10769244e86b8912a21f443c09c409788fa025a8eac37b0c361e426ebc61b1bad474e0688030a3a31e2482185a4a39f08948e28b0311b92c8604a8056923f24ac2ee891f164146ce30091b2a39b15442a58a58a3971c5466a51c993d615444d051c793be0b1c4d251c5844a41fa6dac13700d52c860978b211b69470e51b82c113dd4706268845aa2cb354c46e813722ca2f641b9866ca37f243c8c951bd8da616f42a18cdd16a6230c473870d16f62ec427b82750ef52b1e5638284a37714cc53a51b9950e14e453648b394b6152c4d945cb809e22cc2e551b7856231f28dac227036546ce2ae852289d730d45d984eb111946c600a80b4a35f0b9c0ea8216a35b))) (q (q (ReplayFast.packedGroup 6 0x8ac0b3907e87eb12741fa8f4ba4f22a9a6fbc4b5193d0fd624e8df71ad641441b883f5250a12d47a543f5893a35ac38c859b0b4a1004097813700c601ac94983f5083e0f42828c49d0e321c7c38d8bf1252604dc5a084011bd641425f8cddf08f648ec2cd449d9bee127487b849d0e32004438f9234893b2a9c6b592831ad61c642d2859f093a11f42fb816519922fc294bc3cf1e953fbe0198feea50f2a249438a92a52b1d241d752939ad624fc6718ae1883e2b8293ec013002249ba6fbcdf70e3649f45538ddf063648ea948cea514994a3e03684050b3549f66fb927d154d4a364f68257140d4a2e5328a5313ee276c4de802d153149f65a08b13129e01aa6fbc719154e35ac5d080748bbb28e46fb927c8637176c1ac89330bba24ac112831aa5130b8c6cd52879a1e2932942c4b50d114a0e09a80749ad72a8484f8d6a801304d40bc8008a25f167c2d2912f096a1162850c0610b9e4282940cab519fd3da626a8f68a4ff181c5d0527d971e2a4a0f0c24903c149ee112898f0d9949e623d8b4695bf095c56f527795aa428293ac257055649625d0d23f026a2e842018068a47f01b491f52738da62a62938c05f00ba1be237bc4ab0ded49be01a80310a5549b64fa8a0f04ae27d450789bb19ab0abc66a525b81ae0b9492d4aff94c626ec57f89f5152e27645288715005949a650389b324d227b226cc4d909fa49ae027926190da0fa22a2d261148215144d452618a82153c4d540e78a4614940739260a4d3095c4bf51e588c2117c25084d0a1df479454f4b61951e43bc5148b6114c9499e4e986a7149535be2d28d6f0b3d499615582b3137d498e0eb8684a4c321642d24b9781ae2e5a92fc4a9080d49760bd8cfea4b7014c151431b8636441a92ccf0d0ee9495e23d85a29ad735ac39a8157154249563da925386ea1e32131c2630fa10c0626a8300a4a3029c066808ca3bb49048ee87d8a483004470f9240a4731b1c59ec6f9240e2cf28e8c6190c36003a6b5c71f1ad50c6e2cb831a9ad748e439a815715421c8454d8d6b07021f6430c91f908f61e2c3678b4723a135ae83a92410fb123ae0298cff1ad623aa927d1d10d9d49367d3822aa4971f943f5803d037e07f2924c61b07021e3a923cbb100b549161dd8676a4731c6491c52438702490609a840323bb186c8ee923f88fa115291ccaa1247248f454d52398e6a055c91c87d8a47b2bc46ef923b8802481a91cc61b2469333e6ee8fa7199e023291bcb2104ed48d609a859f0b4a12746f584010bee0c740b28cc9246a120400c822aa46b11f41138068a4671d8455652318af21d72917ccb1108e3f4a677ccef19a536a61798da8a45b28fc61989bc82af055c550913d8c3244f2915cc510ee148a675989bca44f28b43d18a5882af055c54e5225849e075c63752238aea065432a522187f6018a90fc7eb0fde1f24413809504f209f415e81c8a43b02742df84f6a437027427b51bd8f4a46f2788c9111e21068602081a0a16f0bfc85b41038a5e040a582ccff16092ea612b8ba8a1bf019486f4f1980ca3c626abc7a51aad0d563548354a14b135c8524fd586a63f521fbc0f307ee1e2a7ffc6bd0af23ffa90cc7b30f16183c3c6817d00e91f5664c87d4a38314bc71b50b598fe42d2788c7611e213dc63998f70999304dc66441a18ade068285bc7a3216d040e26a81029b3b32646ce4901855624028abc02f23810a9617682a4a17701948ab4e0f9c1e42ea582c05316093dfe15b8f7e80a31e6c028501580ca405247dcc9911f53ade2978eb69a5b01946964e7380ca39ca283c0650a0d3b8e0b98ee29c2701947094f6580ca3d9286fc53321bd3e460328f909e333c6439f480d803e20321aac55306a932860328ca08d1f1a8c347405980ca01623e5c7cb08a131ae30e8c6aa02701948094b6b80ca2daa841c06521052e8e0328ba295a301945684da180ca3682743c0651d0d3a9e0328ea69a73019469c4d3780ca34da8f7c01323dd436e03290daa19f01948674f1b80ca3c6a016c549005940a6032902891871a5c46150a58ebe429275dc6991d7542363d0908c98a72f3c6294b6780ca2d9a5f0c79917c135c62d48d709ec718547b14b2d84b22cb26b0c2571ac12d4e0328b52933301944cc499380ca264a41fc065107d264603289909cff019473f4c0980ca30224c5c065131533a60328ce899fb019467e4ccb80ca332a663c065198d46de03291b68cfb184433e51af849e46ba4b0c9611681485e2aa912ca12b42545a050c1a1822c4a6aec7611ab9076e03281daa14f0194853521589ae032a7efc0651fbd3dd60328f74988b01946224edd80ca3b72762c0651d8933760328cdc964b01945924d2180ca34823a2c0650e891d0e03287428e8301943a0473f80ca1cfa564c06515910c161c58304a2b718145f64e178f4e456a561c2671585146e25c851a9233182c48c4467890e119a0b5c16b1c2d17a61e685e8803b092c00e521384b216f43b08fbf1a3931be1788c6ea42302742df88989d6f02742df8eb6a05b1024816520f94aa28b44d58fd313fd055e5508d2702ad1ade35b89e6a41b0f8c50a4b3f967e2952905c1f10439480e68e8c511d652ea604d82af17512bce2bc8af2a40315dc7ffc2f70eb90c1677e82b51341055e38d8156853336b43ca4157953e0a640ab8bcf1541) (ReplayFast.packedGroup 6 0x7aa8edd10d1663115c2cf45f1a21a167c2cd85f10266476a2f8c405221a356c2cf87231c6a166c89b929d00324a8c2f884810a1237dc942852d0ade1ad49508b3115494a8e89b910d0b3e017c22b8138a5431cfc3a1913f1e4d4a7e1788de6a53b2b8c2388063233e04a4009447180be11c40348138a537004c8ab5293826a259a889d113144146fe7128cfd15492be67128af90e85427e248848b0c6d341e6838a9e966338944af806511ce23945d88af7213e279c4d08b3113b9381e20a83d08d83381c22c845b00821b02793c69713d91cde054856f0a111016202871d0e6e2a72560d24316711cde9498f270e6e2e4422b8ac09a0f27bc5108d0715212b062028737237e17345605299978a4a5e3c5837b0f8d1cde3959299080a4a5c79391910a5a1c8c38e8736a5334a5c38e8bff0e4610147938737a2f227bc5108a9f222628243b082b10e6e368294bcf2721ed3d9e3918f66a52b0b5c15052938e4610143704f558ada3d5290bcab71c6a1cfc4738bb10ee22a7a02ac2b100a9478e4728af7203946fe2028a9aa22f240c6118742a22727bc1978a9ea1c31a8c5254e179c2e4382793d13d080b1c9c79384050c2a1e548df90c1222616042e69117172215540bc91e2a37f18548df8b2b00e93c9e3938f26a1a71854211829921a6368a6b0cd61141d404654b89f513222762793c40520223c9c90b923f88461a2290bc615225601d2808c615222e2e4490b808b0846108401a90111c3e2f12793cf270bae1c742028615178a440c3e3837b00ea108c27f8522a0672a9491f873e9e4f1c7436184050c2a166c79392930c2a167c5e2903302ea0de463f80750a12108c2ad88590a554a4e30a90f78e3a43da202c405252617343028b9115e22c4c3ca8175084a014c3495293880a3e9c2c0c581250f1e2c3ca871d1fc6175c8fc87c7238b0dec03a45818f2a2bc42cf817500e910163938581221a10142e691c4a5073e243a1523f9776439a91ac6a31491101691f85d70b4e1c745ff910d080a48d293fc8e70e8549363ca838503ce3fdc25a868ca46b1e543c587970e3a353c3958aa3154a439c4818c230e7e48d43a1523f8b0244348e2c7950b364a148e252398d322a5291ad1770d3a4422914c697152d47162cf81751fed44ae0368f4a8b031c9c2c0467f8cfe006a2c0c71d0b02175c2e68695080a3ba42d38b7d17fe44ac39f8aa2a25738d457ccaf911cd160638e86c3221a10142c0878b0f6e40ce2cf859b0f2a05d41c281e7206601d22c0d10d0b363c9c2cf871d0d861014391878b0f8e1e548bc837b07360e844ce8c7f0a1201d42c084b5022208343494e6993a20ae45034e0f97662ec47078e69152d427e42a8a2295c344ac50e4405880a3e9c8df8795070201d246dcae100251016393909f0e3a1b0c88691370b9a2e442cd8b41026a101446d801103ca40ca89bc71d221a43de3918d76a13f427c87b85cd226e2e4287bd09f21ee175c2cf91378b3604d49428ff6a1ef1c7484f8d769a83064c6a050a186723d9284fc6190c363fda808cf49090235bc02f8d1e9f4f186489b4391830e0e427a5c79502ea35bc2d283cf0d11250e3ca81751ade169400c9296845b095c19c894283bf08b40ef4da39b4634ea786c1e72021368e2028df7233d09361268794984f0ce493a4bf18672016c12b82ab1e19250e786805a8eaf18648df449d84ae0a3c6138288862735ac72c8bf0817302ec7e180bb1ad63d2c18980b9050e1d5c4a18fa709391d5e1bf81e919221a2c3ab878c928702ec7a580b9050e250c6d18fa78c3223aa7a5d255017502e605d80b90c32004400780bb017235ac30c801300a600d434940b9862602ec24e80b90e921e2a723c8d30e01368e6b586ab062612746b58075017635ac0358ae11a4e338a24ec0bb002a04dc5a0800f0b4a11ec2368d27093902e638d871f017117766d187008173250c0088d6b01761a2421180e90d16079417592790f16011c3a5874d017217724a1cd6b1fde41440094313a13e02ee38d80bb0626250c0be8135154e1c648c68fa708ea48e24bbc4a7080d0c4e553831324f20042189cd6b0176250c5538e4700ea1c6435586b320aa12dc6ef91f903d61b3c4bb8b3d06e20b7c18992949cf33ae49454e5989721a224a1c7191285333e9438a5e928f2a6434c8a52928702ec4a38943026a05f42018aa69287250c00889479ad61c7c4a180bb128e1aac73c8aa700ea04d46678e5900d139e605d86071ad6250c03a49478e36250c6b58ff7154e251c6b5871f017604d46678fef1cb311f477a923b0d8d333e0bd817d199d37ae926831e928f35ac4a180bb0c0e42f40078fee92871c647a58d6b0e3e02ec25c8e590d1212dc301806d0e9e251c6ef8963247612a484a8ae11285251e309860300da1bc400d8ae1128e42542008deb045641fa2bbca7513ee28444c289bc87eb108c73c40bb81760fd42bb8aa6a0a3107c3444fb394ca48a453a457788f647e456a859a81772a9c6b583f5017615dc358894f0e921d3c7d9816f002115de05d822707ea35ac93b805d1fee04d4497831c817735ac82886b10d560fd438c90a1099e02ec007893f08fa258a05dd27700ba1c7c38c923f24fe01a4664816f01761d242bb8658a0a335ac7fb83f524ee0174112923f00d224bc8e24de980be37a224ec4010bee)) (q (ReplayFast.packedGroup 6 0x2e2400d8089156229ac34b873f11ca2bdc50c825f00ca1e541bd8a2f056e0a32895d12b01123df68988f7d0f2944c63ca838300e944ae390912b01122f543ec801b156244c44fd89f9140e1a5c39f88f10fc246a489b513d8efe38ea89bc72513b944c60448bd500ca44c451a8a130d2e1cfc4728af71b0a1c9455d5131856e414c4728af700ca361415b905311ca2bdc0328fb7225f1c944ef512b81122f543ec801b1562006c4ff8a1704be28b415b911780ca3592888c2b71b0942b657790ac91d70a1c1bf9075174223aa3ecc7d9206702246bb4b27964e17da577caef0f151f6604485710f1640cc88687d915df11ec57791890f06441a886c79507021e2c03a847b24f247e492745718ae22a8a7bbce35156e17643b845718ae22a6a772c74312eb25d450445718ae202248bc801b156215c47bb910d22223b9454487291dd216f45a98a929dcb2a242de90e71206308c3a1873f0d2a38940448b671dca45da88aca010562279a772cee505d5444604485711aed404e1589012a21b15c4552510b8fde1f44062828ea20b28dc3ec8b2507063e4c4da50f78f2a0e0c9268aeea18f1f1c85fc0890f1542b68198b388ae315c454d501384ae404a819c3810f2915c60448bd5154628e42b882c11ffb1c944f84f9381a64a522b8c01b0ae2288c3928ab10e8623c43f091a913e1042e0f3810a9eef006c52f4f67911a3d86473873e9dcb1ad4895457181124174390857099571a8c35289c68ae32a8c5498ee504ce2e441c08cab1b462d0c00d8ab114be1cfc47887e111da2f944738b7b05fe1d9c4a48a8914de28e44ea8ea109aa40142778e330ae20d1a772cb91070232ac6d1801b15622d0c39f8abb11ca2bdc1098a0b155e27c26d1c6b505d535d6406844499572a8c559801b19562ac439f88ed10fa1a24667c409199d354e1f180589957006c0448b910d2a297c36182131956167c2d3910b15260f8c5264cab870204dc65589778f1625dc03581e50d2612d4683c77f0b3525de00d928f12ee236a655c3811c3e3e4a5c8c0890f292d0e6fc8f6113ad2ace5599239149d2cc652783e315292b9652c8ae51509258600b8960963f10246874af9942e150c50e4ae79762213c19490be95c728ac6878a34957f278c68789ec9573285c50e8a1f1a1e2852559c697246925d615889ee92c3104c62d4863856e28d23abc2b7157d1cde14f8ab9054d04f6673813c8e632c7c3a146c1a126285a322c9c31a9a07da30ac3af076a41ac851824b02be0db22f8c2c1222e350a2ecc9030bab308c39f458194961a74548456994c228b450b8a5b13ca2724191883e8aaf28742978a188a0729646518a6889ff257c47388e517622bdc1478a0f13ba34744fc445980821912202c1e71ff906860d085a4862315bc7bb402f9322270200dc01b005e18142e68b9115e20c44096896102664412188c01b005e18142e68af116262cc40298011215900be38e802f01671c8c5be402f805e006c05983110a062bc488a859e86234744059c405005e0fbc00d808901660c442818b3122610c463ab83fc8167160400d40899f4e44f2017c089005e3f8c059801b0e3a3d9c3ca91f906f6003a059c71d0036022401784ff0bae175420280b307fa0c446a9916725320042188c02f09fe006c04492870baa175c0598429080a0ff4268845906223f8a1fec06d08f634ea188d19b085502ce00d84050eae4904921929a805f1cac044859f003600bc0998de4805f1014044859f062202cc28485570036166c6738b1315e20ff42c0842908561174017845700210ff604490f6862310142cf87230b36339c00d847516262bc42b787370a12455c05792411a3e1604292842908561162044c0890b26006a126cac3157627ca044c72b1f4e0224391861b0c32185400d84050e3a1c9c126896d1aea32ac7978ee5160a47bc568424d8ade1424892847d19ce1b0209cd13f15ce2682044c7230c36186400d92412222431a00dc4050e3a006c3cb872306222df486c85cd0ad22e447aa859b0ca2132c5a185090e5602ca00dc0890b9a181439387230b361bc409c8b4300364a1454d4139811218142e68405172215a4284813908ae31fa09cc4050112173430285690b3614245c8872b01664a4c26584b50ca6043422d40898e562a6c202808907fa1c8c88686f1003644ac17540898e4e1c74551871d0272175c2d39137221a10141268ab708520224673859703421cc422c41a1896a0f3c6b74089849a04e42eb85d90b4e44dc88684050e3a16947a48863026602248bc8ab71dd21cc429285f1034225b48194863a26e44342d284571a751cc62969032849b44dc09c85d71dd217542d3910d080a1c746ad824d0b4a339c27f8731002e12048bc8ab3225d1cc609c84ff221a09342d28ce7080a356c38e85d7226e3ba42ea85a70e620064240806d225e368c5594731827213fc886824d0b4a339c2028d5b0e3a175c89b8ee90baa17642d38ae3233e218c20a897508b21ad42f8873100850936202910d1ab61c7409c85d7226e3ba42d3824d026645e41758ab38d6a17c2126c139226e443412645f19c6a2be48df8ab282731c74551910d0b3e1c8c89b871d0272115c63f85090a5a2adc39f88e71762341a09cc405221a167c391859b226e1c742f8805d23b6441409c84b5250a00548bc86930d6a) (ReplayFast.packedGroup 6 0x1ac3c587b50f2a055c05c83091f72352c14c859f0a4a0e643aa868a8533006c07380b9011235ac03587950f161ed40ab83091f720a64358868b0732167a1cfc969142d0e66200923b19750c268f091308533006c07380891ad601ac3c580b90f2a430414c84250e921a22035c0e70e3601aa14cc01b01722e143da829885171ccc6c24255879e10920efc2ab051501ae073806b01121e541c1806d003635ac4a18f4a80d7006c07380b91ad642fc3da806b06ae01d2035c0e7003635ac28c801b01ce02e45c887b5070a055c6b5808919c6236c03585a70b36077c6fb8ca880d7006c52f801b01ce35ac0ab808919c6236c67a8e6301722e443da83850612327c0ef8255097601ac23685970bee059438f808d017a0a74067868d0d66383c4038cd884ab003c6b783991a75077e378801b0172167c2cd839900d611b4096806304aa1c7c1b381de84ab006c05c8d6b0d6643da0efc25503bd0e66007847109010c2600d80e70172055c7748e63073235ac0448ce311b638d45c887b5070a10940d084b51e921c7c18482e505c60e7c4d98aff14d6480c4f64309823a055c073801b017235ac0448bc1008e42d4228830915fd0e7e15482e505c62e3a1cccd17143e289c6b18a1482af039c0448d268213295450b89ff167e483c399867881cf055c04483fd073e0424073801b0731039e0738b3907fa055c044929887fb039c0848a2500362984545815701121d9c1cf83fd08f62f643928bd51ec604744f98a3b0812105c19182592056293c43b8d0e87fb039c0ab8089153a1f6459c4109811204246bb439f81ce2a8a084c0e7011242b455140e78112039c8bc810886af01b421190d308da3d8a084c08906ae055c22180e7003604241cccbd915e20ff40968b2682130e6404481570886006c07384ff16e6148c2968569085204242b288590b3e169c20086f714be1ca477288e716f62ec45d990e716050426073808902ae0d5c221878b060615a4511842909fe3d8c23b846d0a4614b45b98399178a0e7c1cd857b021203448cf872913e216840e882208b433ba455292671c1a22a4473456982ae022427f85230a5a2dcc05e844301ce3ba41cc8add0d121ca41d98a230d2a27c470688e711ca22a457b91b7141d13fe0ab835708462a6a1ccc35701ce006c91e808902ae110c00d80e70ad2148c29691bf06ae055c22180890f160c0c2b48f6308ee11b4291852d16e602f45e283990736006c073806d0b42159462d88591e7200542cf85a7080213fc1428c7103b913fe03292a111ce13fc5d8913f21ce27d231fca6316a6296a2d0c52316e6006c2c180d10d26467c34481e50d8515a622180e71dd20d5c0ab80890036105c25a84230396166c2d39216888740cc073c72101cd0c0e6d68bc481cf0d5c0ab80890036039c23d8bd915e22bbc5ea8f63023a169c49987250812105c211822f03962adc39f88e711da23bc478884f10fa23043f08ab908861e0c2d08abf04b20c8c181444394b228b452d916f148215a431e84431d7607cc40640e780360d5c0ab808912ee2adc0738d1b0f16341c25a8b730a4602f406b852d0e7e1c9475740e786ae055c044806d01ce1e2c31f8bc481cf25dc1ab806d02ae02245b780e7082e316c5a0877f2205039e00d858301cd2dbe1ab815716de15942ce4b6f82ae25dc55b801b0396282c39f88ed11ca21f457b8b6f16e602f48db8ffc96df006c667497786ae055c7c3842316e643440ab808906ae108c5b98b850f6201b414c897701c21dfc5a049778846148c5b9806d01a215944bb86c30d112c0e4dd926d13ea06d404d868507a613f24c1d1cd1356150c4d8457b8036160c8c843578112055c1d092990112055c1d08b030706260c2bd837b06ae43040bc8b73084e2b8c292852d250623c43f0808902ae0e84581837b070615ec1ab90c1130605e45b9842715c63e245438a371e5226d2581cbc502ad2b8e06a9000930702240ab83a10fb31e5489e83f68f072b8c51945a1a35227aa2bdc08902ae0e841e48bc48ae3287c513914f16a50f260bc817503422dca1d0c00f24f90d5e8c486eb044a0d5c83f8b03074236dc93743a18702387c009926e82af022400d8ab10ae21f644c18a8b14c2055c51287950f160f24036847b1bbe47e436786d123be3a64114868b0d26005434a8409083215ec52785a115521f1c37c8d4f1f7a16f43b0839b074203a402387710e5204645b745a188f6289400d8a6117aa421439287831476343c4f985a110f20964191811d22510f262b887d90112006c4c181570f162a2c55891c50f8e47148988795167205d4512801b14c2169423290850e4a27cc506825f1476084c53884d515860c8c75b90c71ee20f22842c76720550f261918bb304ee09e45bd894d1c66256c4eb8f7d038a06f459085a70fd642143e48fe903ca22841e450c784be210c1464f7d96f62ecc91b84f4930702242b887d9130611ec8fc86cf045200541fe4b89811e202a4c1c0891efa006c04487d91712431c89591c513062972788c91122fa3c424c1ca87153e288450489830e5227ba8e2d1c50f29431e5c490c6a257006c3ec8b8922562ac48dfcab722af1cfc89bc8e7176243ba895cb8901121e5494b80749e0b06c40f54b898ae22e24044847b1e0a1e2a5c4c08922562e248988a6c97131c843ec912b1402)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae553801b80d61814694801a8103289c3d08a128037020454e80e70102006c0d28a2500d6456c55486050f161e5c3db8a3b084e24243f0879500da0e14184868113ae397439489f2803701ac302878b010201ac3d786051d9a006a181c2b51371006e0408a9d00d61ebc18187b70c0a1e547dc8d4b00363f84612401b810201ac3d78303144a1edc51d8aa9141a039c12f91d910ba254c4eb88430c0a1e547dc90c1167229c41098fd31372006c34581e51f6e24fc92889f280370204538806b0f5e0c0c3028795155228943b087970036298435a86af149e2a5470485a71bad0c0e0408ac101cd020685f80e7010211ec0d2806b0886006c3d787b70f2e0c0c1fe8a13145a28dc0d2806d00d6181483a83850612377c340905b0da232ac78c872911ce2ec4489444380d618142294427a1261b446ef43fd81ce02040d2806b0c0a1e5c3db87af06060ff48b58a2114da109c12c844313dd109e00d8a5d01ce02040d28a2100d618143db916b0f5e1e5c21391c308871ca48b44427a0a6476447343fd834a01b4035860520ea0e1400d83091bbe1a0482d86d1195642ec39488e711e22ec43f09093138614044ef4303834a01ac3cb87af0f6e01b483a8385147a2a7c0d2806b0c0a0ff418441a588f601ac3028b4724ee16948cd8db48103039c040830300d6181489887b7034a28da181c06b0c0a44c421380df07410696035860501ce02043d781a50f6e1e5c181844300d61814898862b0036297453684ff11ce11b45d88259212627bc3698729152113fe8299105238511b64a283290ec2239c4788bb10fc2424c488829311721b4c5838a9110361ca44f791c3132606348a1444380d618143d79131153d0c0e8988a20834b01ac30288ea8103039c0408a0900d61edc51b801b00d61e5c3db87af034a110c21380bd00ca0adc54f846d0ec2097c1478303108511b603587af034a2882213c06b0c0a30945b9855d0c922c4c2134443941228dc221825f1441110e52e82b702660f264728af712590a6647390528103039c3cb806b0f6e1ebc00d81a50c0a020479f8299079227ec4fc89ff13fa11b45b343c98f2e01ac3db87af034a0a64302879500363cfc1e48a13145a28ac5b388e71762213c22186d3146a3b9c3948b0a8887284c3b0806b0c0a1e543b885a71e550f2614c806b0c0a3cfc00d844307921c4c12f895f230228543948c1d1a5e351450f43c9856e0a6403283c9003601ac3028f3f05320adc032918115f63072221ca1714820d5e3518f98853301ac3028f3f0f5e1edc3cb80650036283c51e8a63144e294415b825f05322d9a040c0e70f2e01ac3db87af003606941ab8081140227ec4fc89ff088611b64738bb123b2424c4af86d307b1110e3db879720a63f7c34b846c8103006c03580e70f2e1edc3d781a50c0a0d5c2c28443145e284c51684ff05522aec7c485990af63f7c4728af701021b4c3948a348af71e5434a86a31fee28ac6a5816f0aea379a040c761125201947ef88e71762213c7888773101e0ccc12f830d01020a5227fca2f00ca3fec829444380d618ac00d82b708861c3c12f8a17124a2864299905316d6239c47288f123162ec457b87e1052613fa269c81b0901110e15b80650886134c1e48a1889a70adc0328afb20a5110e15b80650036285c1e4d1d9218d0d5e0328a0f14e628f45318a27056e097c829829991ca2bdc65241a580d6181488691dc81cf2a8c0738b8501ce01ac30281a50f720f241d041a5888606940738a6f12ce288c14c91d51416006c52f85331efe28e2181c06b0c0a2b9a0d2c0e724922e144b341a186fe1e3a099d05314d9039e221876700d618143cb87b7034a068408e80e71dd2288c6c4813308ae0e8418184d320be14b45f08e6711ce36844278e351aba1ca44f84133944628e4035860500363cfc1ab8e6b07423dfc1e481730266282c5b98d930881039e03581a10c0a04dc09a83a101ce2a6a269c06b0c0a16748c840e788463e1c1bf80e6834b110c0d28a6f15361e5c03587671dd2006c52f87b7147236242698a230a663dfc505857b05961a044ea44d395263afc34b84d28af7288c4a4806b0f6e28e400d8a5f0a6636243b38ee90f2e16148298da111ce38d45d88bb3109e22e4788880f0e52362451187671dd227c412c82791d260c2a2b4c9c5059e269a269cbbb1e3511c629e873e88db0adc55d83d98e52281a0d2c1a515350a4e36c9018834b006c238846d00d6181482e806d0f6e1e5c00d84430c56297c4a48a0b14de28e475084d5183a239c47288f116f62ec457b87e1200a06942d3829320b615a43218a4c85271d9c0328e3517b9069660e88e716f601ac47887e1200a239457b8bb109aa01b4315909509a6069414980c3018a15a436c85c507b23a1c02d88408ad3307447887e1211a239457b84ff960e206c14980c3090306341ca429380ca0a4a238ca5f0a6629ba236cfc312cd110e552915b00d50ff6513868113b20b2c73f88f10fc2397439489f4834301ac302859f0342192429140e780d618145b987930a4501ae00d806b0f2e039c6b58fa70f150e660c990d68533186c6be40e78532039c0358797170a1e3c899904c81cf186c30c80e700d50a6670b806a81cf443c59c406b81ce1c6c0354157943a396c4ef408994c62a3448a8a2680d7039c044801b1ad6) (ReplayFast.packedGroup 6 0x4c01a42a58a52104c8b3410183e203345ab8101054a0ff4080c10100821ad420c84610992018c1afc1d5049e31ba152c26708a21c94066929f0302010417881170162023c5e8872903ff32745588b7d09422adc15281ff0e7e239c472835f16f607d43028a5514ae14340ed42a59562298453f8a711d2e18142fd8fcc83e31c94066929f0302010417881170162023c5e885f903e2387425c84b30d2a1aec35a86bd07fa116c5be83d3054a187464e8ab1094230c41afc8e711de2dec46086050c72342c53142a596fa2aac52e8a870a860c4c02c41f1819a4a7c0c9804105e2045c0538bd1020e00448c28041019a4a7c0c9801117a2041c009872500820bc40668117014e02c45e888f511c200cc4718ea90b7a07c435d86bd07fa22bc46f88a50a8611520f8c72918e5041e311801b0c4d040617880ad01fb066467040cd81fa0354066810119fe32fc55040fd819a07c435e83fd0d2a04041af80d30e561134047872501fa0e7415283d3020e409c52e8aab14ea14cc2d08058873b132c67f42a5808204040f8835f0e561c9407e86bd0d2a033405e845b081210a4083ce3f06f2183c15240fd889a03f4056808f06be1cac06780cd03e21af464e83fd0d761a5408080bd05e20104215839d06f212f46348bc9054a041c1f6841108b5113639580cd03e21af464e83fd0d761a5408080bd05e201042268ce083ff07fc5318ab114b6298452b8d0b08ab1d7c5a9435f8e5603340f886bd193a0ff435d8695020202f4178804106be4094226c181033a2ac43928b7d094207fc52a8a6114ae407c225ccb50e7d07fe55884a116fa07fc53f8a711d2e17ec320901e83ff1cfc47388e5176207d40ff844b14e6299c3af86d318cd112e39f88ef118223940fa88e716f640a480f84091502342c6598daf0c7910ae5be8ab114ba2aac53a8e230e7e0da665a887e86bf07c435e86bb133a1a540668101017a0bc4020806d02f2064c0bd8ce1011e02b4083806106d21024225844d08560f3c00c845f06be179471f8429a04e2974555902914e90d7e52e835f08aa2f8c2f6435f9562169c34a84290bda16841af84f707622dec3cb87b111ce1cfc555445f82f2041c030899d095a1c943788aed122d0da60bc8107011e1af464e86bb0d2a02f41b4808707da116c25e84cd094612648a58725073b2ac45be839c86d305e4083817b0d7a1aec64e8695017a0064392845f15622df41b4845b097a339c251914b073b12841ce873f11ce23945bd81f50c0a295480f8a568c0b168433c84f6873b298453f8a71203e22ec6b84369803205ec0bc80bd06d22ff48a586950e4a1e541ce45a189ae135453344a195162a347ca8a851a162d4a22fc4cd08b62ff4329439d956232745be87bf14ba2a1c55583b119ba0c841a4868c83e30334080804103e201b406a81930e5230a41ce801919190e760f8810105e2064c6708041019a034c141920a83e3033408082f10082117c670861b19fe105c70e84110c0a005406781f1043e0eac1ce87911541117e066810105e2010405880a7015a03f42d080870942117c2088cfe8b43006439480110c0a105c63944a1810e0fb48518063049e1922066c1010d6a033467f84190c36029c6268acd01d1033635a82f10082147c08080cd02f2064c0348ce1082a02b4230845f0942041e85191ed00c5040608081070e6e16823c7c4190eff132422e47558d2e1cfa39bc1070d6a0bac37bc37b02f61e520ffca79150a407c5354107820e159408082f115421bdc142875506ea0c641d68cdb133a05cc0ff87368eab2a84178852d0af215d4080856f020e1ca437b87550f621e5c55b915715390fd62d485fb07e91d568f3801b07620dd41bd8cff0e4a1d545528b7d12f2342c7bb8a9c8eab38443c546f79542006c39485650ade15d42bc852d017a0c841af8349193a2adc5be8c310d1b239c4728bb103ea1a345398a8d203e2a02346cd0b227119e668585a91501192610f83ad053a07c230dc2f100823384230845f0332128430cd0a31076018a302c03101d2073c0f1821c8b430bc402086b50a3e31c420c841511ba19b42cec0cd0326202a048c2c704ba024413d43f58a66239c47288ef16f607d44608d8d03b618dc1e9902c87432e8c38587708627135c54142f395322a0c359871907962ab479a8fe50b66382453a891907ea0bbe29280d507410b8e0ef875d01761c6c514871908a22a64556923305c61ef451f87cf11fa2da477342e383be35ac22880bb14521c64556832f189a2844919871b15321d743cb8a65151e16f468e8903112a20e456f89bd0f861b4c1718a75154e303c47c8313034a023c89d866c85c7077c3ae8d6b017628a438c84510e362a646268a11155a0cbc5328797151e16f468e890310722b7c4de887b05c621345dc8527163e294a171c71906262a9a0efc2f705e60bbc2ce80bb16c20b8c179859d017628fc17789f71422095c53282f7137a28a41918c33106a2ea453a8af7184a02f40ef459d85de27dc53282e314220bdc4de809b05e628fc5418719155a3cd419c85b31fca49d22ccc05709f115ee19c87a119d514063d183390716099c5b8915f09ff006c50d446d944a2cb44f94453a00609e203acddd00e9110e9088056884f1a5c54c43fd80362a82184ca2f0a6628b20d2ca6523fe2a62073cb3114c1)) (q (ReplayFast.packedGroup 6 0x30c446d91f31276064c1bd852d076e409c3df856106bb12b41ae820e8df7360c53c420f9552298c28f805881a30b9c142820301a2064c0ce82e70e4a076430c849f050a06d44c78f83240e479c395800f0da2236c20f842309721b3c0828de50e3e08a42568b7d11be35dc1ae40d185ce1c940ec8619094a127c142898f1f06481c395800f24be1b44068820f0df503461738285036a479c00783b7075a1e5c625871f18b6236c367822920860dd40729095011a1efc79a80bd01a2237c2d08203081212e4329852d181e2f12101c2030d112f1654a8bc51ac6293a607cab30e7e40a460785b314cd316e0ba925098970b9c1d691e7020a0f4420f86cf186708a459bc37311b5237e55491d714a22a5c53192290e7e2cdc752435d95562a0c5328a53034a237a0ecc05f00ba0d7405681d90df1085e559873e8407080c349410d875a043410b4c31840e350446d4c2b883e1a4a614c9bd05762842612c17d19f5307686681ac981f3cd44738bb117fb1dc45564bf582ea0eb25f5c1290b452fa62d98a6497c306742ba929e97bb29944ed89bd13ee4a2c16191ca979329942d98a82978b29842d98a7e97731eec1b083b0973f12343804b918036299a016c9ad1396290c52a802d14d52e3e4d9869b133d2e1653c869b13992dce54b869b13b12dbe48a8e4b0ee92d8630e861f11b52d5e34b8a5a967f08e41284b398a7e33e2596c2d71cd92c9e5168a2f06122faa58fc763160728fc00d8a30880b0e0c20288da95ff3a6436741a3808239d406b8cc502e2068a578c69d15df153439f49178036245c36486c704520184780491780361b943738f01122d2b9e29c863895832fd446d4abf8f7a1d724bbc53f0e8525a61c188da92cf36b43c6494987c626a24a3c53b09ba1f6a4a1c1e715410e260ba838890132024669493f9c3a4792404c8091afd24ce3da892d81e637ec46d49158f3e1b4c462491384f609dc0a6823520412436385870f1b1e19d4841827b029a08d468448f9a13e13d247ac24504a523ae0328fb691c70ef423448e18f4a2e7a46fc5b31a7123764238c7c91b7004485c48bb88d2162a45bc05d044a3db21b4c36920a522be2ae8c2a8bbf177c6dd410182022992454c51f1e2e2a02452cca5144e097c507487f9456278c273862b1352294c00d87ad148a29447a992150ebe31446c348778a421a22426ca5714ee2a041ce8f351d7921063d38a12833f194432c8161033d20ee3cd8d1519b9201e3de85731b511f665df8740879b00740b384a7079a451403147b9812e422a3c9c00300fa11a4852477f8ebe1cda3bbc5fb0e6f284400d8a028be701742f9468d9c2a2ab233cca6914e616b45334649896e0332320d0f3141d0d7e52c8ae506be13d2313ca6909aa2962311ceb9003612b230dc9fb1f82283a302c5b3143512b625685a114a917b66088a668b3b18cc27c851f94a20f8c54b450d87c6312a256c5a11b4912864d68a6919ae28ba22fca3d0b6628b222dc3290eed113606187330a76407a214c7a715910bce54c8267085a308c44a88c712aa29940d282f315561a742a387451c560b1c4de842909f209cc04e80950cee3a947f4842b8daa2fa2214ca65112a231c4aa87111d72135c5a68a83037a0714139905f1cf613f454785bf17561faa179c2f3085a06945328a99112a231c4aa89470e322ab48d386d30ce619ec388865f0cba071458084f885e710b44638719128e2ab45328549137a1504547852d085a069454c86d315423a2c4ed86b305c60bca209caab1e1e45521f6c1c30d361b4c7cf40bb907222540758a6515be30cc5088259145202ec541921507da2a3a208c71b15310fb62b980bb1506299438c8aad0b663ecc48c85250a46105c5af439d9a162a0454685a914c50d7e2a28a470a9226c2152ce75054618343048052819b05ec08340b1a44a4882034ca651d7213e201ac41507e21172007c0cd0d6a0bc401a80a70b3a2f34007403581620a9403180cd05e2010435a851f06be1e3c01a841500d10d7e35a83ed1fdd00d605882a500c6033417880410d6a147c3c7803500d301a47fb4035806a010406686b50ade15d4394813d1c0d0a9606686b506bd033639280cc83ff029c08240cd953e07fc0478729006a15e455b857516fa0a94066856f073a006c52e8aab150e023466e8137226d0e7617881ff011e1ca401a8579156e15d45be80cd0a5a15bc2b2880b030212841ce873f11de230420842a5819a0bc40ff808f1016060439480350ade15e42b285750a5a0a9434a83fd16fa12841ce873f11de23042088a6314e62a042d4890c8823342c31c8e4d08aa29ea1cec4a116fa298453f8aa9152a29c43698e970bf63b6c46242a5819a0bc40ff808f1016064c058861900820a940e788b707da004c208877e854b0334178880b050a0e9463741ff8e522a8401a85650ade15d42bc852d00362df455b84a103fe2aa45318e73106218120ffc4a1156e2df40f8873f11ce2dec3028a5c83e312845be8a6114fe2a54369860518a22312080c5bd155902c606682f1015a06644054035819a0bc4020811717a24a7c04780b1014e06040c9872503e2040400882a5006a0e741fe81fe873b00d408080cd253e064c02082f1022e02c435a8729002631ca0ffd1e50d761af40ff4035819a01041788117014e4a7c0c981010022) (ReplayFast.packedGroup 6 0x2ab400d813f14520ff439a812d0dce072c7758ab08dcf0ff4032873500361b8c09691270dca1b9c7de86d11dc22b441588c4d1421323662689fa97d72a1c76e89b497b3236c58ecad5191920c64988b9b10623f7a1d4ce2722823682096c12d0dce2b544c7914707522fac00843a98dce2b548a3812d1daa0042096c6e715aa0ea43738ad5131e04b4417c59f228e353a235c4d50a6620bc82943a9820a42f4589413f8e360ea46b7801b15561c9c235801b0dc61ca481383a9131e1b943688d35027e362c4c38a8f0202240c41d8c230d4a1d0c55089db1c5600348a4413f8036409c09f8e2b025e006c8ae9148827f04bc00d813f163a45744fb8339147d2c7658e817d17b2495c46d4bd982fa17e400d85a711b62f64558874311ce23944778b7b03ea23044fb8a8f142229d46748339163230b26c5c7730ef604043f64d3580362992664c6a5139111ae3718d788753263c09783a90d8a059c2cf43a9931e04bc5c986e70dc61efc1d4810502ca33221d4c7bf08f616940ad813700c611ac082431b8a66135469a9052847306742ba865282d71c542a184f681170dc443b88f7069e0ebc1d883a9167e08e40318c4f18d2022c082822b02d61ba418d80969b07260c3c844e98e221c343b884e90ce512ae25583b1075e0584122806283e3243c0f843b387662b726beccdb05d530b629c80651e12363457384df03162c8c40c4bbd8292054457342a581ae0bd4152497b81ae0a92464c8c91d1525661ba83b08a4315e4358875c8093012413b444185ca159c73a8acf0a4225ec22045218ace2b3c2118e7502fa496a05bc0b70d11110622085211b2523d60be8ff68d9b16b438183391b0e2ef44ac42538b520f8c3508c2c827b08846f7825311ea01843668f01027918ee0c3863a9af3006c5564ad795ae19ea182c3051346277415f89fa8eef28143bb8a009aef28fc5478c8f14a535be3018d4f8c0e236a6a5c12d0209352603587191a8b38145524d41955a294c54c8d3b8a82358a698c7ad07ed252615e87cf06720fb448146f99a161be46a145458a8a317427a8949136534a65168a3318ba269a4dbc9b7151102260448a3c897f28b44d389e1097e28c24dbc9b714bd303e6078a649a2f12dc3634305860a3bf44f049b7936e29f490a89f0819726d453d8a87019627ba68ac1e51d51342621086889a0f286c50b89a5242a277a67fc78d0f1605f408389671c2212e464f4cfb9b16236a67cca0109ba280a016c02d13cd0236046810499d7279c4f58e2f13c248bc4d04cdb8f1a05f43c540d9945209644fb403181b200c2511ca230ec629f2189c31314c9033e6758cdb019d237e255801d11bd033e67589bf058e267c7138e250552033c671c01b13b5033e6718e6d139e27344e585fb0a7201944df8ce319f233ec4ec8bd3024a270c1a788f719ea05ac06782a099f7240c45f85ad0ebe18e43ba8d1d03020c8467a89c299f314e4032843f203e02f41504ceb937e0b1c7138e25055233ac3db89da99eb0eb41288239062d33ae4cf819d19c60ed4121c2430761338e1bc89da99ab09cc27c4bd797ae19f466a4cdb8f4a273a66cc19d0aea196a4a4c94913551f6e2fd87da99af1eec3c34cd58c1e236a667c0f31af2236a65fce2f1977006c4fb493f927e148a3edc7ab0fb532a60be8106962f30843a340ab81560412223c447162d32964c1878a993312e492e4c8d9daa3bd2639d07b04f6002c13f825d066e3f1262dc16d0e7d0f6e3e683db160d31464818c230e81312e36486cf093e11fa619c3391a91304628785150bf63042618c2db189d303e2d48a82978b1c745324b41988647ec0d64205840a296257fcbed1307183c30888da91af1c3438884d714ee2a0452288d714f10e2618e8389062d24ee1c088da91bf0c64875815b00c521de1a78316909b095c66a47bf96262d0408246f998a218ca362c227063910960328f66876f16b47ab88c486bb1084141c52710ee148a0ecc21521c6076429685270a4605ec10742159306446a107c60911b5081e46d81eb20a907e612481dc83e32bfc34941d9a1c6106c086c1f9137229842a48a4e81a31a5c53c40a79932250203ac4d718a213ea019c72503b2263c007872b05ce034404780a7006601d4082871f03ca073c0d9823f0d8a089c34586f9240e449434a84a503e2108c008810d0a5a146c2b091c5073a409c79a8207076e135c53c884d1489081e31f8a60821b03540c98525023205f410a810c83e3109425c81f1040e14b46988bfe83e312b43c587b70f2e398c107897903e1081e813835c80eb0344141807483e312b41ce8e6303e2081c31f46fb82f64092102d16f0c6d01d61738033083e30741e7842100320344047872503b2263c007872b040a1a2c763869512c61b3c48784ab1866043410a88db0452064c77a80e500ea0c641d884ad238a26743cb8f35023214b41dbc207041d0816019841f11b6064c60e83cf08420064068808f0e4a07644c7800f0e560b9c38f89630d9e243c2558c331d323bd41d883ad01ca01d418c84ad0f2e08148e2899d1e6a04642968207155248a41074207978a2acc39f805911ce2dec31986fa80670344053872b001e1c940ec898f24be081c34981e51b4e00ca103c0d1014e023c395800f0e4a07644c7925f05ce1a2434986950d660794103820d0066))) (q (q (ReplayFast.packedGroup 6 0x25e21c2c587070a1c8450f43858816169c2f08a171d42284c514872513be3aa44fc82ab0852239c5bd8cad142a1c3c5d98e9b11e21f8461a870d0d2e332c4d285e5045e1e9c492862b070a28642998af908a72c1c26943858c1642645718384881728a43d78ea114261e9c39289df1d5227e415585990e1e1e1c39087230642287c50b86970816086c7b28b210636114a2cccea10b323aa451445998e1e1c0c4fc8719144a22bc3718a1f1622284a2c3c7191449102e20586970e162eac2d88b33143623b439f87411fbe14b42a588af143226947af89f88817102c229ca191d4628a2205c6970cc21d9c492862b0e1a1c2c38185331fbe239c4728c3503ea114c7c880590cee19cc11985cb0fd6161c51484e10f5e1c944ef8d4d037a1f242058a1514421ad46be44538b4e0f8c2798a150e4a277c22982c50582471c4e18a130aea06743dd8be10caa196c0bd84cb1609114e34b8fdf11ce2ecc5bd85330e1e1c3462a845304f6161c2cc8a2906d2031457ecea913f12be6386870b17560f9469b44538e1e027422948af856244ba3ffc1e7054d1f7e2a0869907c61b5c5c087de8f47321457e84328eb3249426b85a909ee1d7c3ba814d09ea1dc424982350fd6203c817858c8ea7135c3af858d0f26048a37ccaf91e7e2be450b854b134a083c30680d5115d136e3f784db051d026604c8e868d9b023c04645578dae0cd40e28f9d15e9140616080df88522eec3e7400b85821f62003c9f90016140451280070ece1c748a78a1d0aae286406f8a288aaf1c6c50f84511452288400d87590502286c4e186cd20f2284a003c00b0ece1404512871d229e285c38d8a1f08a228744fc8a290036037c50c85572102287450d85fb142e135c4bc8767229e249450987a31b0e1be448188fd012a225421f8f8f10ca35fc78480070b11037e00d897908a21c7438f80df06f21d4c509861d1b0e240c44a8d070ace39d206fcf8701be0a843a6878c81bf037c79745018016287428085ad18a914062808a17001627e43ff89a514521c9c50f8a1d1d7614e488c8a191d6a288275dc01b12f22d4a3ffc501142e1c9c39589df00161d9c8918a1d0aa234843ff88e68a03002c3b39123143a27e42808a2109ce1cd43b38ebb0d021cb275dc1e70a8616f43948a1f0d161a5435a8cdd1a5e285447383e317011ffe5d88d2f1d8514060058767224628744fc89c30a020b3c16282cb134a277c5098729143e1a7c66e88e503ea1ffa280ca1d0a86002c2de8767224627e43a188e7176214044ef8ebb1d872fdc69a4ebb8e5234ba3ffc54300ca1ffa75bc6d30741140650e8767224634042804ca183621b22280c5430e86239c5d885bd0a02284c47281f516f6019409f89a50fff28a416e801b06f2286c73682a1143202f480f41a385c215940d1400b944e1c8c50b8a1d13f21ffc650800b1a03135c62a4ca18e4a277c38c8a2513f20b045098dff1451002e5138723142e1c8450f8719144a1a5c3d28cdd11ce2dec39289df0a86270c0058ec90b52315650d8bf7803628a2005ca270e46285c3908a1f0e32289434b87a519ba239c5bd872513be150c90e89251c66002c0e287eb037a01947f48fc50b3213d41368c5480172ecc61a8a270e42287c38c8a250d2e1c944ef8723142e24945fb8ca10cee10ac1ee8eb90f92002c75b8d009d73097404a827a9d6f289c3908a1f0e46285c38c8a25133228545d98c350d2e019439289df124a3e2c486838b14423abe02082e11d5b1ad47864bf78e42287c38c8a250d2e1c944ef8723142e2494389827b144202540f38fe908563a9434586b514291ffe3918721143e1c6451287a50e4a277c0e187ff145113ae38687110e2a13aa3ffc9df058a39fc4738c35142e23940fa8b7b13f2249400d8a1b09ae3aa450e8af90b52487490a8ead09ea3b241ee87ff1432103c51047ff80ca407c2fd8bf71e62031c3ff842a9d531ebc560cac11b0519165138719144a19143d3915314263a865148e978cfa2fbc7974e939fd2492a322ca270e4a277c0f987210e3228941628e7f168623b45f286449cd71e346d688f50f150f6e76186750ce606f41ed4e678d2e281a66cc7b719b139762ae82828867158473a442f885e10cc27a4e5b8f5a1e32726c4c5151938be399910a988f006c8b24bf997f2311a3dcc01b0f7115c657c85709c3f1a5c8de4e158036473a10bc735042d20ee2de883a88af05dc22b4dd78f3a4282619cdd716f911ae032846a930f0afc61942e380360b8a22dc76108b523862a688e08277006c4c3412b84ce1142004c17b001104160958104826304c408240dd81ba0412052c0a5020902a60548104826f04dc082407980f2041200bc0170275005600a813a81c3005407040e3802a038a074c01501d1383e5af82a086ab27641aa8a509c1b0e0c0294e05939a16cc4e44dfb882e15942944de78a96026c02c422d856a026c1164de58dc62a7a5ebc7b717ad375e3cb8bd7204d2b4e0208ad29b772a0454685fb14e536d64818895019505560af81550d8936be0cd8f4e9b4b47a4531457b857a15ea6b7c12708051f6e29d87da95830e0c56045038fda2a3491585029a9f298c52b8a17135628b485b8a589a6b25e43b84ad1811e0c02080c101151d1b9e3948727025904fe2de8c5c825b04b400d8f24825b006c4fb801b0dc6) (ReplayFast.packedGroup 6 0x1c50a8081144a002c2a386450e4a277c3908a1f0d3a0f8c39e873f11ce30d40e286d70cf512560268495091a0f6c74591ac891f0f8c34e85470e22420c62b81c3038a06f473d87e50fd6125424784fd088a026c01d473d9452002c0038a150c8a1c8450f83e30102289434e872513be151c00d8afd14360ac426b874511ce2dec27a85a9143a3a5c42046458102289487c8081144a001c50a800b0a8e019432289df0e7a27e44af82b11ac91f6e2b0897a8e7b19144ef840b010228940038a150016151c513873d0be2284c14387da8e7b2c14005472d8d5e0ff2322ca2700162ae40408a25000e285400585470e52287c34e83e31a0234da302c60513be1c945138081144a102c0038a150016151c3948a1f0b8e2d4a302c081144a001c50a800b0a8e191434a869d0d52287c51089c30e42289c205872d11ce1cf430291228e7b02045128007142a002c2a38743056231344fc460581021814512472d8682171c04e8b7b17622ecc27b86ef0e2a1cf413c4645801602045128007142a151c3228a1f0e42289c2058d310df31cfc5dd86ee8c8b02045128007142a002c2a383e30c8a027415882570e8a239c5bd8bb3210e13f2322c08104ce002c273866116221cb2005c081144a001c50a8a170e4e287c34e87230816289c39586451452002c298911916a5002e4ef8081144a284c8a0879d001519163228c548c0b1e7430246458c8a285a371c56d0a1119163918a270b5a28740408a2521f21b8c32288e68dc702045128007142a1c9c50f869d0e56277c23887410e7e286415491c7056214b445746458e46289c205872b13be1c9c50f8bb10f9e18163718a12800f249421680070d2a365c51086ad0d6a287c4e18e5d11ce30d45d88605142e1c8c3958a270816277c6a68a291f1a34bc8188d9d00361dc44368a1b0b72013a302c00714421ab450f8081144a139c654841b0df219144ef8725144e102c2b88b5323661812322c4e7000e288435a89c30d5a02043224ca989ce001c51086b513861ab40408ca90c8b099c39687670c8932a60038a210d5a287c4ef8725081632a45144e5d800e288435a89c31b2e1a540408a250e820b148b682cf13be26943958eb523e1365e5108d310ece001c35a8645138534c604090f91449001e0038a209953006c50d8a1901022894392872b144e285c2d9853316a525ee16e897a97ef0ce43484007959a001a5e7c08122a628925bbc41b1cb9001e0038a28957f19a47fa44ff913213d47648fc6800f001c27f8a19085a02045128531143a454c0408a250a72006c50d8abf0d2e1cfc47281f5179d2afe26e8081144a249450f87270e521c8450b89df144e102c29982b10e8616cc80988e71d0e0c6c5d8809d07821a443b8833f0db249aa27fca190102289450984ff142e14cc55f8a1f0e521c844ef8a2708161e7455c85f0957f286427f8a17142602045128abf144e1e9c5bb4bcf8102289400d8a1b0d1210240ed4b778102289450982b709fe285c82988e503ea0a1c514801b1cd6286c34487af0812076c50e4abf97ee02045128767081628642998a1b0b662d4a27fc081144a284c15b87230e561c9c513840b13be037c50f4007810228940038385157e285c391872b0e4e289c4ef8a1f09fe1b8c50982c10f9e2eec5644abf957e289c588ca2915fb2bf40034abf8102289450c8533000e0e1427f87db142628a400d8a1b0b6617c45a989df0e52287a3edc0070dc728a4298c7b7194913fe3cb8ca51451094e1fb878d06f233fa040c0811452288490c8006845b0b7c55f40818e3a285c5888a2101021aac35986b1143e270c50a83e3045a284c15987db143a150412987050e221c4c82384f484a7288404086b1142a1f6c50e84c509fe1acc4e186ab143e1c7450b8a290036286c0818253143234bc6988a2689ff08b450987ab1d4108b651080810d66270c11684ff0c89148625b8ca889ff3aec510422d810228843588a150e3a285c27f822d0a8214c45e78a1c89ff1c7450b8a210d6228543558a1f07c61a54588870d0e223f9c5bb422d8e3a285c51080810d6228543558a1f07c61acc4e18b1109ea08b450e83851ac61912116ca2101021ac438e8a1716f622f450a8b1119a617e44c08a2881031c7c38e8a170a4226940408a1921ca0a1c6cb8b1113be0abc759889115ee31f2040c081126628a2040c4ff0102289c5098521134a1c7450b8b110e3634bc116845089ff284c29089a516221b8c50c84ff1d431f6c50e46e3944234c4514452188a22ddc12b82870ece102c38d8a1f1a5e148450982ab0f9e252448189c3108a1b8c6cb828c8dc7284c0408a1f04ce288478386e31d41148638d8a1f0ece102c38e8a17162228841e58a1d0f3e14847838a151d7b150475e45218e3a1d9c2058a1d0f3e0bd450b8b11144228647048a150a421ed45144ebb8f3e3a86514921914391f6e5149219144113fe51484ff09ba1f6a6bec17901c52c46588871d142d341e3538700979f28645e78a2896ef1c645134b118e322c165138ab98b663152511c41b225922be4fc897b000d21ee2fd85b30f3e2ddc48a47598eb2289a371ca1513be102c5138ae91206308c5788a2510f618ac33086b30d12102438e8ab88bc344745744599837a13ac7c54587833a0b741da438588160e14269c06b1445102e5138d950036)) (q (ReplayFast.packedGroup 6 0xef46d94b4983861a9416289d51d2639724eac7ef0fd23b02346cf350d1a1dd4556494b88ea1ba42ed8e8c9247456415048cd8c0e167a464d16114511d4e39e89228d373cd405c8d948c4b16cc52f4411899a0fec23142a59b1a14bc1e9863721ea3c22034c71b15420a9478389db15321c7c4fb81c300d22a3c4aa8a750e321c745568ee114ca3064311810108221a6c3698771120623f4463889510ca1fec4b28675243a3b24651812521da3e3c32e80b90fa22a0c7118813110a1d4a208c9d51c010a965e2871b00d21c645568c1509ce01a438c8101155a2a3c52982a506263cd46a042a581721c7c04089f71a3a08b6179890280d31044720822d14a6276c35386d30e3e01a438e89db13ee070c3308a5314ca2f745bc8ea480d3276c3128abb00d21c7c4fb81c30abe1b4c1168a530d4e011c38e82f5054a29944a58a111d4a023c46640698c4a2aec3698661045a294c4ed86a7008e2d2438e82f5034a3f244a5808f0e3e01a446489f6969308b431287670cc21c7c5a48e788c4b1b4c5c3871d010208b4529871f08a218944818854977f1c7c4fb4b87845a2e1c529871d0da6299405c8a830b661dc4481871f0c492e1e3b38b86845b08b4550483d82ea0052116c71b0ae61ac438c8aad08a220f41168d97170f38045df8f34907b11443588719155a284441e8b8701021c741e58f07065e29944de8ba914e920f641e8a10970f28fc55689db1532365c0e186d30d361c2c60f8994907b1ac438c8aad13b61c6c783871d19022a6453280b90796070c54189bd109a16cc41e8b871f6532063d98bdf8e322f7c5df8f351a852f7e6ca8d4293ab02e479a462593ee1c6c179450d8a92143228dcebb0c4a146c5374625954e34ec54d8edb13aa2a245ef851b190218942284c819a763ba454d462580361c7468586231dca1e7c6a482670c4a0ce44818907112a230464087331201320650189ff190214bc6538d710af201041e984bd08c53b96202928893ab27547724ee99daa28e24eac9d517be3ba46a48db9929211423a6cecd05d61d341c18db90f293c3620281ac9a4f3c2444f8b7b194d23d669388f51cb53bf65218a7314aa358c5354edb8e32146c76d871d0c462a9c00d8eed073a398c6a48a4d14be2a946b18ee98e362a4a772ca391db72a6c69d8aa71dab1ed4766c78d1c921e2a763c4b91a4d146e5538d3b0a362a6c5b08ec38d12108c292879502f23fda28dca9b1e0e34ec3448d090a361d2c3c58aa69a871c6c6cb84508a1b026c2864bdf8e322a9222dc95317be116a312c6251a85251e2fd89469ca7313c0a087e29a771c640358a9b0d56394c6a48aa5152629347618aa70f661c743128a8914be235c69d4ec38f3e2a2475dc7b3154d316e51885ad147917763cf85dd12292d2638e9026968b2d2423440ab815602323aac38b0e6a219c3aa44db80362ec45538b7b186a150c51489f707161a5c3698c5b09d20e8447284f7036a2bdc0478285168a136c2fc859b08f6236a26dc2a912aa1fbc3fc89f700ca331c4de809f05ae01ec26d8a109d472d142cf85a3096e236a5a2c1351689323619f8f2d1f39161e582820f1ced090e1bc82dd033a090c2c34bf9885a151c10b4bc38f6e360a593cabb21b12c7e2fd8b028bbb13142ee4abb8ece3f943d98bc28ccb006c5188a39146e28b433087130e221c1458f82ff0a16199451d87b3146633fc29785a90bf61eb451e832f22723fcc481889f112a2fe42874665803628c4516850b12520c2434b873f11ce30d45bd8bb31d463b2c55d842b0cca3fa404a8b2695771a5c1338a370e2619ec7528a2b191a09ec55d85fd1c4d32365158ecb0d2e28dc32f8929012a3f14740832b138a086c35a8c8c9d4728b428583090e7e239c5bd865f0e2224a40e2866909fe2c9c7c885b124112efe38e80b88e6343ec5df873e84ff1cc413f4e978aa201942fd901f01da2b9a72ec6d715e91a0e2d6868299772aec65d873525061d0410a8dfd12da39742a88ac90e4e26ca72ec695159a2a1a65dc32311e21f8465d89a31bda281265dcabb00ca3fea61ecb610f152c964fb89e1134211444f98cbb187a27d44ee9265164a39744f38e971d432c2c3ca4e978bf2182c4f585ad198d39760329040987b32ec22889f31342277472e89f7187a39ae57f89ea987b279c061853f00ca27844df87a9203e20cc47786a51879397622889f3134227844df89f71d463972592c45113e627843d389a108a227cc42488f113c22c944df4cbb997627a272ecd5713d52c9659289e5188a1c9c4f64dcf9292274a6cbcaad147e2a644a489da9a9b2e5c3d14d31940616cc4ff4d018da647f2665ccdb11b532a6156845098db0b241c74c558b661e8468843b5832e0ec41da835b04a11ece3d98ca496232d841f58ae311b52c163068c6c95fb41c43ba4aed8152045a55cc17111b5270e2dc8dce92f7178c7aa492589ae332a457c4d707c616cc69b484189ba16b4839850e8fcb0b8461c473d86ee236a322cfd505a60dc46278aed02e719140b980148c8b45440b980168c0b155427ec4230a45002e3f5842b038a19ea003c081144a01944928007142a002c2a386050c8a1c9439089df143e1a741f1873d0e7e239c4768c3516f621f42478d371bce016404a849509fa1fac7f48a292106006c1368a1b111a16a41c28a1c89fb) (ReplayFast.packedGroup 6 0x239c61a8b7b176200fc532810117fa150c41d84e907421c2c3b08af9046213dc70f91b8807f2ab405086d31e1e051c4768d3d15561a5c01f8a53192e2a3a01fc72b085a139c78780510142051c4778c2f11ca07d457b88ed11ce2ecc5d88c35155a1b4c5558697151e25544fb80fb007e301c27589db1d162644162870b0cba32348188db0807f2ab43698bb113ee03ec21684e71a7a30d4555869712aa15640e189db154e052401f8a7481f70d042e1877a807f255434b86d309ce10b42ac81c510aa28a44628a831a7a01942ff86730c5a1dec13a826f007e122c200403f836a07cc21684e71a7a25543f787010fd221ac01f83e709be17e4317919301f6093c4de894b18dd18b62e0862c8bff06f40e286d310aa28a44aa870b0e2619745a9877315421704137800d1c5e28422accba30cf60e84811865d0b86170419f8db082932ab43698bb113ee215451488c515062ecc61a8aab0d2e13ac0a489bd058e373455385590bfe19ea2acc1f3155a1b4c4fb8855145210b44628a830d2e25542ac870b0ce617fe1e98c471a2a2a822acc2c701821b4c34b8b530ee6170413a87ef0e021fa431a888e82932ab43698bb113ee21545148aab00ca0522275caad0da62ec44fb885514522aac0328551137a05261789061142238ac6928b631541051e5558697151e1cfc5648af119ba14b42a88c0714a629944de872b13ee41b41628e7719be276c20b804115723312050ca990e4e051c0508aa700a23c3c0a444d99c721bf431e4149951e2aac5328101085a2ab436d86d91532255439489f7029217fc55686db0db22a3c5558a9914ca1ca44fb810112aa2a6421681490ab2150c1c584eb11de230471c86388293150c76e809b058e239c7438b7b029213622ffc72913ee2a3c532854302022ab436d86d90da20e2c4aa89bd0ab21fac40788811c7217fc5bd8bb11116232468e868d02fe29945568a831e6a0c4c3198db311c613d2346c5f906e62b8c5d08e228bff150c45e88e70c7a1bfc66e45598a86052447384ea82932dec5d886ef0e1a48720a3c0a100a23c3c54c8aad0db61b645e28a8f1556294c02d88ef1182239c5d88b7b098a153454c8aad07162554674863d028e1dd40a487eb0fae22d440f818b1162299439489f7242a3acc2ff41478e1a3c841c5895509ee051c3eb881f0316026c5ee40a1953201447878a8f014222c45328aad155613ac4738b7b176223143b8877b15061c347008aa706421ca437389f718ba26f4004817f9bbe236a004c009032604d41b98ddd02fd13ae66e8ec50d2a1a9455089db0e52313471544db8dce2a9a200d0770e7d02865e28a9880b71a8c57740519e1e28fc27580510ab2016c54c8aad155602844738bb123fa28a485789f706721c9c6c540a18e860b04858405b9e1e13ac34680510ab22ab451f8aab00ca2a3c4aa86610d2e1d5447388e5186a2dec5d88af723fa23145148a83123e02845a983a100b61dec7d7870b0e1a2a9c0da89f706420cf43958a650dba0f7427b84db0fde023c200923b0ff20a145658227166a027c6cf8078966b0aa4049802913b60b543ea8a10814328fc3aa88f10fc2239c5d98c350d2e2ab45478955020216f42e185c10e5627dc8a4833901be155c38787ef1bae1fe443583e7000637b4050462d8fde21ac1f387010c5a137a48fcaad147e2aac3aa88e7186a1a5c48f86730e162d4c39581008ab32ab45558a8f0a5a150c5328727153215641e9872b123f1a5c51f89f72292037c564870b1669156634b8a3f0e5627dc8a480df15921c3c4738dd71762023c02d85a70a11014634684eb155a3c3c5558a8f0da62a6402885431e41014655686d315321b445298a3f15562a3c48f8a6502022e1c60c873f11ce2ec460f8051036a15645ee4051947e1a1439483d313ee452419c8050983f1ab41fe4c19947e1a5439489f722920ce42f8898d0e1a363c47381b516f634cc3424b8782022a645568a3f1e6a17c45ee491f955a1b4c458468d89d62ab451f8f0f15561a8c48f8a99170e1b4436c868d17bb1ca44fb468d95562a3c2a6873f11ce2ec4556868d036a15645e2c72702011a365558a8f0a9a1cfc4738bb1155a0ce434682c112aa1c9c532810100a215645e28ea707a60f543428ed30e5a276a5c3caab151e153478786a30e7e23b469e842d1aed247e5558a8f0a9a13ac78786a30e7e23b469e8aad10d31b4c64b44eb8e4a13aa3e2c40d10d20f9a132c65f04ca205a275c4eb1e1e2aac54789f70826452406c8e8f145228fc1918aab131a302447389bd176609e404a8e85147e28a4555898d11ce2ecc74e8c7511ca2bdc61a854309ce01944aa86970aae06f402b8b810b4e303c3e28aa1123e0b8478f491f91ca2bdc6cd8f1e8f8b38ec1c344eb947e1f145558065151e255448f872115321a5c391872514ca27dc8a48543131a239c61a8b7b1766155c5c384f5170206f42754b87951e2aac51f89f722922f144c688e717662a6461a85571e1e150c753869700ca25547e28b870b312f164c688e717662dec04e816b1d352e065bd8b810daa321a5c3ca3f15564524547898d11ce2ecc4fb8a99186a155c5bd88e51e1e150c75389550e161c3438784f51d0e487459087f11f89252e35a8aa0923f169c3918c0f12961e1c48f8aa692970d644a58aa696f31f5c3f788150fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x284412f82b9111a1974717424585a643345da8285053e06c4043423f817e1b246ef8069155608b451489db0d4a07bc4fb81b3012e1a2c0d888db03d638ec0188bb483df122c16288e70e8106ce0ef80091532169c3b38069155600fc5a985cd14ca14cc0d940bf83be01a455587670da21b9c54c80bf0b4e1dc44818c23007e1a5c5a985cd14ca3f7c0d9c54714ea294c34683fc832f2a3c2a18a64817f01a43b3803f105e01a43b3803f228e2f641168a2905e6284412f82a500d22aac3738a990d2e1d9c01f86d103be255402e8249047e065c15482e705d22b244738c35176202fc2b58c0b00f21cac53284e91e223fa480a40bf80d22aac3738a991592239457b88e7176230d44de8a1104be1a5c368806512aa05dc589913503661cac0f78a65052207642748f11017e3fa42124197848a0d6c7c18c7f032e2fd2179c2a500d21d9c01f82d3228e0bcc5ec835b048a3e0c395875301690bce16986e7228e168c2cf8b3d0e7a11d41ad82450c8e1852152c06915561b9c54c86970ece00fc1168a2913ee0cbc245883f11ce276c3a0906d058e26f482f8a7508e2294c5f0914722b108b6116876700d20a9417988df231a1efc23a85a3007e42f409b42f3845a1d9c1b9866d08f61b3c18783150ae50a965a3847b166e253a116c22d232e3dcc1b990c2845b1d9c034803f07960c4c56a8137054a465475141df8ece38045538f3505e614340ef822d1ee60a941e58ad483bf1d9c7008aa705e63cd419681df0abf49e433641df8ece3cd45538e0105e60cb42af801d03bd157e3b38f35154e1b9c70082f30abe466c85e92768ae71b9c59e82250639157e09b831d047e2cf2286cf350ba604bc1a68ea287970d2c70a432d8c0e0dcc5d0431388fa025c8838ad485e71d9c171c069007d08b623a906b00c60cb46f18e1483bf451c46d4101849e018a05dc54b01363a1a034caa10202077c2b9871d00d2201c51f8719155a2efc19c8fe514ca1aac5418691120602ec4de86bd0b661a6c14082eb14220654613808f15e5077e38d87190e3a01a455086b3045a1c7c0ef89f6845b040403483130c46157c17141df8e3a29945298aad0d362a64369822d137a1524080806915420a0450886990d66069417982af0a1a026c481870509f21f3c4488a3f15ee1ef40ef855f1ace29d2116c06915421acc38e8a53020248041e5871f0f2e28fc4fb822d15d1077e0ef8068854b3dcc3dc41018e3a2a8403486a905ee04043558313151e303c5418a650d660a0438d875d0e322a643cb8aad0d3624546a08903120e2b3444a843f118229d47118d9905491aa635489bc8d5735ac35982e28d531aa45df8a6502022a3c03482e315061c6c90a8a990e322254556890312291aa65df8a8f00d21ae435e86b31532294c6b582f31506240c48a8e4082031c74354871902021a6c5568579137a158c3118a65151e1c6c54c871f13ee04fc44a89031dc235ca354c71914ca1a6c080871b155a294c5478a991dc23af2346c55d144517a625785e88cff0f4c284467d8f6e03cc33e88da8c5f1b4c52d462d94fe1e6c53b45d78d0229ea2cbc6d315090ffe119908907fd077e0ef875c89b71e7c543448b865e096483e43ff8cce3d721dfc3bf1d550f36030805d0be908661e085891e12121c4658e3c83bb0a1439481dc836f31443b8417f8a8633744738b7b1d9234dc90e8fc480131c6c00d800907fe05fc00d83ff0b9a29941e68ad503ae1c8455581b7155a002410c85a7204e122c1e984db0d09122e00d831b14ea417c4de854b0e86239c5d8872911910ffe390848a879b1c8400d803f0036276c5558721155a0f345148d950e5227dc197902700361c8455682190b4e1a943ec43cd803600240bfcaa70ba62b5493d82250b2e11ec0bf41b780361c8455680090432169c1fe86ab0d5e2aac01f902713b639fc56a85d30e52239c5d884db11922a9c93d82251bbe165c0bfc8db06fa0c7a004c01b1542006c004871b00a2006c50880090e3625542d38661043228fc5558ad5045e174455688670b9a299439489f702fe276c0db8a53183e0ce426d8eeb14ea14cc18d85f107a639bc6c741b78672095c2a38d230d5217c44738dd704361c345bd8bb3013a06dc3218d3907aa487a0bfc01b0b9a29940048a3f0ba22ab4508871b15561ca44fb8257132626f443385cf15aa08642d386af03ae136c34283d3063629d45bb856106ba0ffa096c54714a50026394801b001226f450889f704ae08642d387210e4e1c6c5568a651556152c04d9027214e302474388e706420cbc3868bb114521dc41968aa70da205fa004c01b079a01a44ed801b0e422ab43938aab0432169c01f902715aa39fc4738bb111920d2c5538009025a05fa1e6c01b079a175c2e6871d007d0f36357801b0b4e299438d8aab0e422ab401f8ef115aa075c9128a5316ce2a9c473812d1bbe2ec434288db1192300c1e680088433136c00d872913ee1c6c5558e2b229217fc3968721055200fc56a821924c5136e00d84da8bff01a44ed82c51555156656a803e89d7284415c89da843319fc39a801b09162b540eb824f12860862245c01b007d05ae135816a865b04d459d430b8fde047c196830a87cf1c9401f414988362a820a3c6970801028639289f6807f01441c58aab00ca3c3c5478955155a028434b86d3028e) (ReplayFast.packedGroup 6 0x4821e5c9790ee9048647788c111ca07d4473888b16f60e742568a8114e6298c35c8a8c8147006c39584ad001e0ba42168065033a15d43db87530c96028c1e588e711ca0c848518bb1111607d426684111c7e336412f85f90b4e22343ba8a8114e625448eb8a630b1a0c6c09082188e5b1994395800f05d21e5c396819d0aea028c85184cd079b260c71f40a38036028c1e689830ca91d4e1a489588e5b1cd45be46ff8e6a2d0c3a246fd96f613d47f983bf09260fa2373ca1b142e1d6450e46b991e630b201fc735007d0f9e39a83e68d571a944e544ed8a662e6c27646658e4a1992354ca731a5a298a332c72b0cca1154394868d9e6a2a0c5568a65153216cc67e46658e6a1c948138725155a02fc553464b8c9639fc4e5464ba0a633243a043d98d1a0f62276d00320790f6627683d913062842276c3d90aea1c94507877f05d21aa4355845509da1f64190872b033a003c33283cd0c9638fc508464b8c96028a332c3d90aea0674332865489db1c94507868d140616cc27646ab801e1a944e043d9940a1c9450784550e5627fc76288e717620f6439b46a98f32283a34dc4d70b52150c743445588aa0ae4430845505721a6c502872b0f361aa44738bb107b21aac50143d9922a0f62355c45505721a6c502879b1416006c05f46a988aa0ae434d8a0513fe1a9466e469b88aa0ae450885750e4a067400782e900361edc4c18e3f0caa1334851872b0a911a3600d8a108ccb1edc5084549879a028a22ac00f0e56272422a852d0a66150c4e589cf033a199433689da841f067432a8549041d19b63db860b0ca9199622a800f0e5627242a189cf0e4a067429989cb05d2276c00d8b550f6e0f3426690a30145115600787290e561c944ec8ce3001e27444e68e0508a9191e202829e8c2b182c79f42438f6e090a306c8bd0c6d17363d2805a8ae71824219456b85c22e5a2a4c60d24451516497822706d5075e76b81d70bcd098e13082628a1b27fc2998a008a0729542d48a688823285c513869114350f2e1c283a792f21d8c540435fa076290c2a38a5486b724ac363432d997e27aa17bc227044a04c4093847300c50a960c98dc9253d0a562088a0e848f0e7446b854506bd08161d381e1843e08840f28246827b01a4081c6b300361ecc76a82810d121a2c20481e5065a0f2c1ad82a50e3a0bdc081871b08a21c7c102813d106e078436442059af60204311801b0f660e74731829512f243542458efd1206210c24e8821040a1ddc7278fb70cc90e662878d27113e10fc5728bb1117e3344522891514910a56731839d14e636ec5078a630e66147c693410386b60a9435982f70e3a0f2c76a82810d16079419687b300361cd438d84510e3e3b343a58399052a29445398a8d1502298c8158e4d02050a56731862300360e7414a8a670ebe3bf214ac62300360e743448409093a08142fc87771c9e1e5412b86d30702236c94290510d9e0c54281808f011a02f428a88470529140e5f88b1f0a050816102850e893b1c0c39989ff08231e045034205913e228c21f8bb110fa22fc102878306721a4481c8a7887330104175813d23e620dc49b435b8d660f2c76a82b58f663bb2152c6b307960a04196868908121ecc00d8411054a29cc5468a81141e0e6438f89f4854b10443d986b31daa0a04196801b056a28c453b8a670bda280c15283138e3e27a2152c73303120a9215ac4110f661acc76a82810d12102419683cb00360d6c15a8cf90eee27ec5028a010b5a062429d8639117a2ec4445858908ca346446242b588221acc76a832d0d1210243d982b5146628bc1cc871f13c10ad620887b30d663b54140868908120cb41e5801b06b60ad424e8a6909ba143438e83128a1b1acc19687b314d21ccc20880c30d12102428a88a7109231f4228449d88221ecc3598ed505021a24204832d0796006c1ad85ad128e062415a871f13ce0ce457e44118f661acc76a82810d12102419683cb00360d6c4d389ad136226bc4d189bb0bf61ccc38f89a110821c745d7435b86b626bc3af89ba86b710443af835b14620ad4501441194e62a3451e8dbb141e030c29d82b513110e662fd839887971a2476388f4873314ec6e2435b8e1e1c34381875f1f2a299c2f68a03135e14ec6578c10865b2d841fb874b1d850c4e52c86b31daa28cc296871f0e3227ac546825705560ce41ce8c2700922c240da82f70e3604f473182f396c2214a09ec04102790b6e2e28e30854b0aac24e429180820bc40ce8be1204a05ec0bc897b049e0e62122c10500c508fe2d98ca6845b0bc47b541df833a0b6c2ba86bb17c20104670922501a61044031816511b6132c70e82388367026c2a48bda817f077c05f81b3045a28a40348aab0ece09144fb80d9065e122c473823f05222a6434b906d1bbe1cf46308aa0852301a455581d10e5a1a143938a651bbe00446048ef5137a405c9128b1d007d08fe0d980bf047d09160d980bf048a08fe6ef80970ece01a411f803e848b077c05f81b30ece01a401f8245228e0042122c24506b62c72122cb1d049e074a0efc1df07f908fe33691351199077e11f8069155608b451489db0d4a07bc4fb80bf0d8e11d485186c91bbe1d9c01f81b3012e077c03289550e561ca45328a9912ba1b0c3468a750c463f7c29988e711ca2d4c5d88af704ca171c2e28911048a)) (q (ReplayFast.packedGroup 6 0x3f2059c7351562034c29c81cd01a614e403081f308721cd4318896b058a2ac429681c3016603a408b90cb16fa3e543698cfd022619ec2d38161811e19fa08bc7350e462ac2074c0d30a7201840f986310e6a2ac44b582c50166070c21c87130cea1b4c07440b38e6a2ccc47680b31cfd044e16281c317163dd2030c0d30a72018454440fd85e203f2030c73515620184074c7232195018603080d30a7214b455e87351562273c0b08727150a25b4020863112d61d9c0748509015e018c0898a870d6a118c25e84a509322df47b986d30d2e28742458e46822714240578063015211cc7038a8681d3018406985390a5a2af439a8ab1139e05843938a850c6225ac4b683f907de018c05781910ece010439a80e9022e044c87f82e10302055451990fd140a2874245885d18ed03a67ca876701d206642808a3281d3229c670899d01d20bc40b481791ade0d9a0c8c1911b462a1a0ebc2e122f60a8a0c8c0af0322372422c406181a614e44e78a8901a614e455e881103ae018439a896d157a0104558852d121e3c0418885e908c1075e39a82a482c31cd44b6816105e2385c06985390e6a2ac44b6816105e208ec2828abd03ae2a14318896b14660aa42f3885f14662a2445b91a91439179e61184288a0b1cd42f982a58036301a11dc7350c6225ac069853912da05841708a0504ae0bc451982a90b4e2ac40328fe30bce29dc86590fd09ba3e5c19c8c370fb2012448188210cc607363938a8482c31cd44b68abd0082034c29c8ab10a5a05840e6806307f2128c4088462839b14142968abd0e6a2ac44b680d30a722a1c127806100821ad46378f030476073412483ef054a236c20c8461095e1b2c54445058e6a25b455e80410a5a2ac40b08fd10a0a19e403080d30a723c0c408c6b5150d19e639a863112d6034c29c8a330582169c5588abd0a5a3f8c2f3806314ee432c87e84a31f2e0ce43ec869508c50586057816119c118c639a872b1561034e39a8ab101a618c433c46ab94e629ac53a8915172118c65348a0104ae0ac43938a6b00ca1e9458740d38e6a2ac433c881114d61cd453487a501a61aac4e58ab1058a3dd44768d3d119a18c43918a730da61c02466c9cb03860b14534872314e61b4c7988cfc90231cd43938ab08cf31cac4b540d3957a034c35a8a6c81a719e439a8ab112da2af429680d30ffd19e64668a670e6a25b455e8ab10a5a02bc45381810e5606644b58a2f218a0b043918a730cf20ce43af8afc8fff204446d40d38e6a25b455e804105c214b48f980d30ffe29b246bc0d315a5204602082e111ae018c40883ef0482078c8bd8aec84830874120821e91af0fe42648462919b006c53a48a785c23382449c84d13a90c4e189871915010c4e18980690f66224c53b88a7139a1c6c53c88cd0102386c15690811405233603492551125232692a8080916b12dc0f848938e3a01a43d98767073a22d4518871b14f21b4c03487b314ee240c4498450916b28c438d8a790da622d445389cd1f46114245ac8a70e362e12458c6d31a8d229e53d8069020629f2290c78d0a421b1a451cf3502920dd41c0837f11461c6c53f48a3950228c45938a03056e228c3a086a314f6416c52248a394060adc387870315f5223e5518a9d0f6221863c5878d06ea4134429c4b7097207c2423c1951b92044a420c36119ad20fe3cf86ed80d21ecc54345eb8f5a332a0ebc6bb0bd61bb40eb43eb8c3a0faa417c9830f2917ce03085f2856b0ad47f248078ab60bca3dccceb13b91e6e3d980688f03040c552429b853602323bfc1f503b51d663d28ce50a9a31023aac73513a22d0c58b4753837e0cfc10d472d936614fc53546fd9c16236a373caa313e20ac450546b9a07e06da346cdf10ee1082608a811304120be22a4c01b00d113b609b85a288ab2a2c5388aab0bf6006c53f444f9552388492c89f2882338944eb908f1419102e1bd914119810e4619b839087fb279c26e89e887cf28cc58f8a2e87b3296c2a38a4887970a8c6be829e874f2d6c512420f8d9e12dc62540e1944a28642358a1681472d8401f80a308361e543498acd06f61ad40f580e1089d028e79f83e6807f028c2b2803f041e106c332860b0a45083e1fe80a3007e1c943958455074e428c394820f0f6e1a32107c725033a1594395800f05d2152410743a7814600fc0ce84cd16aa2a820a4c3a7081500fe0518725007e052412f80a28293028c0a48b610aca148c5718120807f2d8401f425f8aca148a090c41711b5028e392845507b21994395800f05d203ac216872d01461cd4558874311de2304473888b17622dec00d839d0716048412f86e706922e741ba811d062e2cfc1d681810c72296453b8f971edd097e39a8ab10e86239c5d8801b073a12b4133838b1b76097c49a8a5514ce29a474386910ebe319c0a682932079097e3a188e717622dec00d839d04ce0e2c2088e87011e097c3ba8771052613b212fc40b06920dd414283170e522572090c8e717622dec1ce8735156212b403282ff04be0f2c0908dbb1a6a25e448883330db21bf42088b9b0d71104652b85fb14b1048617f83cb04be23bc46088e717620e7439a8ab1095a01940908d3512f2244419986d908221bf649a8a550d73013c43686fc88232dec0328ba70db2013c71b886d0dfa29621e5c8e717620e7420883cb1b76) (ReplayFast.packedGroup 6 0xb1c5d98b7b09ee0e642e385c5027e13e4032833904d2223455f81a907d207240c78bda87331c3c3b582788707122c158829882970cf40a543658db22e7a00fc01f004607f2172c79d059639fc47887e111da34f44738bb10d4a371c1c7908d20120e543b7876b0e0212341b2893105c90d963ce82cb1cfe23b469e86a511e21f841c7876f0e0212343b58395201242344738bb10b6624e4172d059160e206c3ce82cb1cfe23b45f282df8d4a33cc0c642a38ac206743364295833a0b5c1a4837119e90a3e50689b9144a298453f89f3055e265a12ac9b50346292a095cfe90ced03c652e802d19ed032e2fd8ae680fb4a1412a407381e2048a016c79b0059010e2348db2805b1c7c38d802d00d201cc16f806900360c4c03e802d0256142c02180cb0f2e1ed4548875f0b7a28244a28a3704ae245436985090556309c4bf82951206012404e8095118e211433181c507b60a3a14ac06900360c4c3af84d705be16f43698d50851f2004064828e819704ac021802d00d2006c189875f09ae0b7c2de8a9109b6245475e89031496225406589331ffe373c51b412b805a01f4034801b06260b7c0748b990e3629b44f7852f0f3e1d7c26b85bd0256240c47e8907112a10fc43288c1170613dc6598ec90b12163466884df028620849098e4508c5050e2978f091d92232c24c412b922a2a42076c9031b223ccc8e0404393de00b60a1802d0e36010c074807d00d2006c18980ed05bd00b638f871b031204ac2738043175e03a403e806900360c4c3af84d705be16f43b386b1005a1e7c14a849d05462c6421e42a38f3e16f44d48ebd1365091e44a89b68087010c0c4c0690206146a021c069126601a41fb876700d201f4095804303122c9c00d83130ebe0b7c2de871f0e3621fc1518ebd24d106263588563083624fa095c06903121ac403e812a81db1e7c0764189831201f4034801b06260b7c38d824701d21e7c07687490f1903b63af84d7003616f40764247848e01a20c4c0690312091e2b382f28313050c38d807d00d2006c189875f09ae0b7c2de80e903121e5c3a480ed8d121024076418980d206243598ecc8313050c2738e6301d2114438d807d00d2006c189875f05be16f40238ecd0ea21d3c8f9879f204a06047918cf101020ce492a82a2828701f403486b10257116428d40ed89ce398c3b382951dfa1ccc1cc407d80d2091c076807d06fe1e24129851a80fb03b403e82e5048e04ac3a48e59124504ae3c6806881db01a43c5806902560de482e824705be16f43cb828101da241c460879700fa01a416f8247088203a42de8cd307060de400d83130ebe146451589c70af61c7c4f1412b8f2a01a203ec06900fa2d84034824706ca01f2076c01b06261d7c38d90d480fb04ac16f8069210201f4076801b06261a4448a871b1c9503b68408aba80fb01a48408767056a01a4840871b05be16f448388c109ce2ebc07484a10c6e12f431c806900360c4c26b8903112a13dc3af88fd10ca16340a1858909ea0ef424383d300fa10fc4638247098a15e438285b1031203b4515854f0a2116c64d989a90da61ac47728b8f133e00a433a457980360c4c26b889509ea0f4c21f899b1e1226a42a7c4090d623b947c045058b7a1e7c6778690893314bc7848c491ae1091e3b38069048e4204593801b06260b7c22880730932142434888fd16d214141bf8ee70101141615080bd0a0a14bc5364509867228da282c691120610fc80f8a6c89331c6c38f806921020b94034801b0626135c16f85bd1b6a1d9c593875f16dd0a8e2de8a351d7a28aa123c2a30e3601a4123874b199d091e228806900360c4c3af82df0b7a139c3b384992332148c2048c53048e225c44a887d1206361c3c1449996c201a2151c06905ca159c06b8e751cda0a8c30e8e0c88c701f40a18122887b21ec4f642df8e3610f45978a87150a1b4c21e8f9509ce152468582df180215e44d8871f13d63acc44a89030f9e1de43b88a33065e232460a42df80d22a1421e8f9508c61c7c77289eb139e252451982df0f6a1d72231c43d151211660818310887b139c38d8ae5150a2a2421e8a470d321b4c2a48d0b151e24cc2288e63150e193c08188971fae273a21eca8f14661c7c4f5871b1f2a2a145448949139e040c543441d891632e20b4c16915590fe63048cbc87df04c418c436787ca16c465342a594c62a341ce8d7e82d32a7c3c08169054a146c3a6831180361a2c3448419082a3c1462542a582d21ac454f423b86fe253a0b4ca9f0e3a29440b4871b152e1a643d98a8d1376153c726801b073a298c454851f112e21f4748823a82d329443d98a8d003605a451e87b50e3a0e745318541153e1c6c54b88a9112e21f46878aa5081226043c69255116a47aa0b4ca9f0e3a05a411dc78113b105a652887b3151a298c2a0801b073a1eac726831303e61a9c0b48fb114e6110438d88a90a3e225c69e887d0e0210f455286d108121a4c0e6cca103d505a645f88950e3622a208bc8ab0c9503f61c08dea81d303a42fc898100d103a638d811707ce03f407483130ebe393c4a4871f065903f607e8168832305640b940fd822e388c08180fc822f045c3b3801b0f8505a60b48a8681d3273c07489ca82d303a453641178a9217e43c58e2281fb2a2453780e98bf601a400d831281a710746d340af815e))) (q (q (ReplayFast.packedGroup 6 0x9940d68fa506ee3a946d18a4483930fec12089af0392113e1218a82839326bc1fd838b050e1d9c1d081491436139c12080af04ce0aa41898a7f03e6353400782d114ce12b4522884b07c61a7486d8f910e7e072447386df0662370a1fdc241015e0c4c53f8a31059a26bc2278729034e29e21d0c0af089202bc12085b1062629fc1d089af059a0aec51885df14050e8605782410b620c4c53f85eb14060adc1d08a31148a0fec34e873f11ce1b4c0498c351d4917ae05782410b620aa46a685eb034e28c22f5c0af048216c42efc00d14f516c61898a7f139a0b3c16582b9135e28c414a8a0289431ca40574241815e11241898a7f0cc2034412043a1862629fc15b82bb1462003c4d74241862629fc53b824114ae1d9c1ce862d015e0aa436985430e7e239c5d88b7b186a20ec1d084e9064206d456344498e5229e2120c72b015f0c4c53f89e905820b1415882c7139a26bc2248241140628c44f484a1015e1ad453d40af8ade02bc3ff819311ad12861898a77140628c453f8a4514f6003450d848b11ce1732120c449062629fc16389af0562280c16289cd058228c415485b1048109be13787728483239c2c3857914f61284533831314fe079c12085e9148909062b6819d00821ad405785df0482018a2f4c6a308e1161e4c18a82894315b42c34449862629fc16389af0562280c16289cd089212822f3c9190865128652b831314fe299c29982b114060b144e685790bce239c250873e8bcf0aa41898a7f058228c416289cd0562280c2d8c48b14360dc46cd8a7a8af30c4c3cc8a7e8ad31d043a287971b0602ca2b3c9830f8d0b961898a7f0d2e1e648678939056e01942b3833905ca27a2130c26105190b9634b8799219e239457b82b700ca0b947ee8cfc85cb019434b8799056e433c2b3833b067a0ce44728af711ce30d4369828d0e26098433a8bab1f4a1cac172456791ca2bdc4738bb10da63f743b9454f96ba00fa28cc72b14ad14260c88316897f0c4c53f86a5097e273226dc31314fe2b6c1898a7f05822b243a187411cfe29e453d86a3139a29143938a570a66255c53344d38e4e295a25fc31314fe12862eb80d0893b1f4c40f444f862629fc15482cb056e27346a68a0288931f9453d44478a661e742e282c106361d0c249924711cd102e79f8a4487f70c4c53f85470a960a3e522803f135d024e369831314fe1a5c61a8799176213a45bd81b509ce24e42a3864320de0f8c64d8c57064208c427a8f91011e09d432f865d13d23e94014828505ca024c51882e9135d069e1898a7f0f4e1b4c34b8a671fbe239c5d8909314362dec29983fb0b420b6c47281f50ece139c03281a705960b9467e8e87194e0e8479a83dd005241742fc84e0834f0c4c53f87a70da61a5c5338fdf11ce2ec48498a1b139a069c19c89e9051e2a0a0d3c9cd062629fc7ef88e71762424c50d84e70ef61dcc5e4828f13d20b040d343fb8b8e400c81c428f86fe0b546cd820884ff006c1898a7f0f4e3e64501827f11ce1cfc3a082a905820b344f489af0e56353452b853314cd09fe00d8bb1091634044f487290401052e1948761062629fc3cc89390d4a0b2c3ec874105ca239c47688f109ce2ec469e87e112220d940a585c884132a8400d8a7a840329e400d8a98821322ec3b240e18e4e29947758069155626f42a5813913ee284453a8721155a15dc421884916f62ecc4788eb315be1db43a140a585e2029408840898e52127482d838109a60dec0b781790d5a1a2420a84190cd607943938acd0c46392400d80890e36084c126872101c20fec22384490412023c05285f50ca60e7455890fd15461d0c743911e81c319ac356868920b605e40b7837b0e4e2b3420c849d0702134c04487210e360934109804112be05d420a840901c2023c08481b504020464296857521fa09fc4f989e713ca0cb4235427f86f643f41c0801b081609fc22741098702257c3428b0b1d9a1b4420582790f2e40dc41a8af7114903860f2808c81130e041bd86890812188c724801b060a022447a8bed21c6385c08486b701c21ee41478a3113f628cc1f389a70b522c62147c323051d03860708a1d0bf6286a147ce170426257c7018cbb10b502261bd83050702188c00d80890f66084c8718109097e0a3c4fa8a731376283c6608ba8851f0c144af9141051e1e74701874311ce2ec4245869113d102261828d4f0112055e016816881130c145d784bf073a257c87e808902ae0a3c2f887b8893b1ab46d1866b0d120e040f28916891b1d0c65a81da83a307443578e7c88b302a442344418eb6006c4fe8a0300e2283421ec5ad19d10f6e4b385ea80e31c7439a89ff005a01c21ccd17f0ad109a667189cc839307242db85b312622c1a0e4c93914ae171458341a78ece0e741898a7f1e6a07240d380d083931d9c52b870b0ed23cd41ce8bb3073213cc61a867314f2069e451882e800b0c4c53f8a570a96026c5bd8bb309ee122c50d8005109a261c6988a3106e21d9c1ce8bc3150500161898a7f14ae152c3cc809b16f613dc2e389390b8a2ec41638bb307323ccc3f7882709f21d9c1ce8065034e00141ee83bf0392095c1728d3114622f5c54141a78136152c5bd84f70b8e17145d882c717660e643cc8f330fde21ac4138b0710361fac13482791ef6069c3e442698a9634844778c2f0136) (ReplayFast.packedGroup 6 0x7cc2458a1b11ca07d40eb85f914fe019430f8a67016601bc46184091e7903ee05189e900aa2a0418980050c5a03441b488e70916286c47788c111ca07d457b8bb1186a29e40eb85f9015e29ec53f8a7700ca24e44e6800d1406095c541861f14ce02cc06086d301f611bc3858f310ce606f484f84df1c5d11be3698da106423772068c31301a229fa0ebca8316c20c4c0028055150218b40578a7b14fe028c4f48a77016618840838743009a12e447388ed091634f450d837503ae29e4068806f1b4621a452241d7897229ec56e81d714f901be53d8375009a01bc81a4055800a29dc1898a7f0f4a11bc02a8a6716c22a0a02ac31314fe028c4f4800514ee14e453d846f0a1618840268055140511be5ea8a828393001453b831314fe150c0e48a5687f7079c6f0873d18c10dde3d89252851f25848e940a394f62a0c00287250e560e7452b8a8106ee0c4c53f80af08de0a3c3a188ef118223940fa8af7140629dc05183fb0f2a17e42508cd3007e2912051c0050e4a1cac1ce8a5715020ddc1898a7f015e11bc147874311de23044728af7140629dc0518a4519a617e41fd8794897f2d843ca446f94f601345414377800a29dc18987a514fd0a3e0028a77062629fc2a68551051d0da61898a7f015e1d02172c2d3053d09fe5b0905c8483291458889ae83af36dc201817702b3056400a41c9800a29dc1898a7f0a9a02cc6ad8a4481fb05dc07e406f929e29f2026c005062601bc02681c914360dfc1208c6104fe0e740eb89af05ba42a41228c91193212dc0f4917b0e4e41447a183d083af001453b804d150209fc2e085c3073a072450d824103ae27a41bf8c61139a0c4c31680af14fe01bc5b080b312720ddc3a188e717662ec406081c30fd602447f488c284ff0c4c53f81c914360dfc1208c61139a1a940eb89e9000a01bc5b080b3009a2a0431680af0e8623bc46088e717622dec53385f914ee2b9c6728181148a09fc4d78eb314ae1c9c53c81c31d6d09fe63082dd1bea33d4122905b064212dc632877a84830c4c002804d0392286c1bf864c839300140268a81062629fc0378b61016618b4057874311ce122c4f481d7176207220ebc313000a0134540862d015e01bc5b08a670bf229fc1bc8bb5017a1cac1b48a56809b090403781d7009a0a9c64c8692809b0c4c53f800514ee079c4e6827f009a0b5c6ab89ae809b079c4e6831314fe001453b804d00de2d8453389e9174a23b45f286a503ee070c0d3427f83ae0c4c53f800514ee1ea4026806f16c2299c2fc82a1017a0da413f41d7800a01bc1bf878904a629f2026c06f062629fc17289cd03ce37fc51882cd08de26bc4b484b9009a327c0eb42e5862629fc16582419bfe28c2037c005062629fc03781e7139a0b9412082cb1502346c51842e5a0ba286c1898a7f05ca346c51887a709b6102e39289e885cb01bc0f389cd000a29dc1898a7f150218b417288e70e823b141d08a5685cb2a0482e8a1b1762122c4f4892703930c4c0028a810c5a28c4688872b073901be82e8a1b000a29dc1898a7f0f4a01bc5188d1b196e2a044f480af0916239c25f874080df417450d800514ee0c4c53f87a509b627a43929178809b30ac0374005862629fc0e48a310b0e1e9c00289e909b6286c541905d062629fc0e48a310f4e00144f48a0304ae0134160814b87921d02049c2e50891001653d80050b0e3cfc5228725150211241898a7f039228c43d3814b16ce239c61a8093009b00142c3831314fe1a8c2058a7a800b01344f4800505ed13fe33a8c57208a131a026c005150201340d3c72114f1013602681c914620c4c53f82c102961e9c533853320a6239c5bd88f10fc240145d98c3509b600142d0862b00ca24e42ab87eb0b9613fc4128f8a809b069c50181c914620c4c53f82c102961e9c533853320a6239c5bd88f10fc24014476887d186a16840328939009a153c53c80d115f225941f28f8b139a2e046f3805914f6025462684950d6a29122a7c00505131c8454041a7839228c41898a7f0582052c3d38a670a9e414a002c31314fe052c53385330b42072451887a709ce18ac49c80af0e86239c4788b7b0fc2401484681a713d2111c0028c5f0511069e0a581c9146211240d382e5140515e602c826d0ced153e4728af711d509fe3918a56829709fc52b8727062629fc068858715062fb4540814b20ba286a13fca5714061c9c53c81c914620b943918a8082970724518862b04fe052c4e645198e5627a2237c31314fe0adc16582c1140627340d689e8875f070c80d419183220c7a17bc7251501091616e89228337089417b88db08de3be412241018f760d845dc83af03360402256c7bb0f0e195c0cd892a8943299c501831314fe01944d785ed1a1a37ca1fdc31314fe01941ba8d8514350e861898a7f0d3e0dde3938a78839314c454140af815e15e428c831314fe072450182bb135e02bc15b8a31007e29143518b6711ce30d42508a7901270f8c36980930cf5072612080af062629fc1fd8377039229e41d082cf0bae2732227c04719990e864d780af04820fec1bb81c914f2175c1fd844f04810dde1898a7f0a66151c2a58a67148a153c4d741c987f61d9c1d08149143602bc1898a7f03920b3c4e68267062629fc03289390d2e1b4c5a9873f0b8a171c47388e5186a2ec448884e914f6)) (q (ReplayFast.packedGroup 6 0x49c441e4013805a1e5c32b90fc8013006c6ca8009026a004c2af81368027466c23e801b1b2a002409780631652006c6ca8009025e018c09a8595012e12a437e40098012006c05c847d0b46365418c801d0d8d0026016801b0172024c23e85a300122a6434b85a717261c340be919b0b262b5409d8a650422004c5fd8d36817300b400d8d9501720c7411285591d4502e6016801b1b2a35e405f813d003636546bc80bf01721514078816701d102e600d8d951af202fc6f480b924ae1efc061806302c6497404640c3844a092c36440b9805a006c6bc8d95017e219c05c83210e1e0a6c00e80c3044a023c365808d08f64a0205fc02d003641ac05f847504222d1c2e784ec817300b400d8d79012636540ab9149069602fc05c8ad50421055e016801b1b2a0d2409ec3511e9a0d4c23a85450ab213b2078cb47080611ec76f40e9803636542018c170b3d030e00d8093001227dc54c86971ec902e692b85a3166e11d48c64081805a2a8a038c6950d02079c51a869d0c8e28aa016c71f0f3600b2034d05511b500b638e80e900d2030c05c80810e321c6c2288169005a36947ad86d30d322154481851b118e04f44e480f10ff60ab4532815700e106265b08bd481d315241e78a5d0e4605a441f8169031201bc37685ad00d202e404089ef14da122c45e900a80d301a438e80e9148200b40b480c3017207241bd88db05022f544298a4c850303a452541c981d21c74520802d1cb605a2074c0c300d21ed40748071900a01c2074c71f0e3a01a438d80e90d7a1ecc0e4871901e1072638c8169195200b44e44189831201a2078c0b9039205a2074c0c30f6a1ecc05c871f01e203a42b18f070eba36a438c82a919ee07260168da5073d03c606182f5246103a6311871f0f660f1c5d780b9010200b40748a55135627940788cb0831324cc0614157818602e404087970f7a1ed409240f18916227a061c1c9072203c45178157134e14ec140807101861c7c182873313c21cd4049801b000a237480f415780d206240e4828b14563ffc38e87ad02ae28b2145c01b0e320e4407881c9145e14dc262879b07ce1c7c4f080b9010205a415a8c5b1e15072607881c90e3205a401683da83930a040388451055602e404081c9108a0a2a0e4c71f0172020414084510646257c42880b901021cd43b1840a83131c7405c828117be06240e4816883132f7c00d8449000903c638e80f100d2062438e801b000a0fdc3d68169089300b451680b901021d8c38f8391005a16b44f2857b1391102e037801b01250a0638e80f101720a0438c8169005a1f2a1f0c01b00090f6e38e8a54879f00b41e3c71902d10e46034879b07221bb405c87ad0a360e861fb8cfe87231e6c0b4802d0e3a2962119cd01150907263d683da8207098c3f740b98a361e6c119871f0e3a1c640b4802d00d2489c51680b900de1d7c1ce81c900e2279412b8339055601240818a5c86df20842c781a9078e1f42081c1031ca23d621b4ca2d0b5228ca189ca3514d63ec452442f7844e0074364429b82ce0dba0e4c71d03910a260d881911ad109065d888c483931c640b4802d039228b4119d25500d107260e4871902d200b47ad89c9017201bc3af8db883af29a45358a550a06202452141c983ae072403441d782d200b41408a5c83931eb4682418585560e52098c0811449024e0348aaa80df0014541405585823fe2026c69d0e1a1c2c62b83e3133232b41198de703863a0c3f384c52339001653d8939062629fc0028a7700aa28c43d4806f0e161c3c04989e9058201340e488e7176604c453c84db104a075c4e68823110e29f434b8c35030a119436386d108ce19ca0ebc1c31322044c13b814d0855061602a8a31062629fc0028a770f52024c4f484db009a01bc412813114f21a5c16081c911ce30d45d9855711e21f843858939030a075c52283910fd610ac5d583e1092d075e04989e9039223940fa805514620c4c53f800514ee1ea426d8a1b00de1c3403286b51b462b34344838114ce02cc2048fa90f29061604989e9039223c43f0831314fe015451882c1000a29dc3d4893909860e443f54131809a0a22057c32106b20e5c24181870fd5024e17b804d94f601bc3b38f35009a280c02a8a31015e024c4f440af80aa28c419c80af062629fc0028a770f5204c45f98742826301bc3b38f35000a29dc1898a7f0a8615342a880b30482295a087c0d71cea14ac21081851cda0a9c6c9810f053604c44b841c9862629fc02a8a310582001453b87a9131a2e943a1874114ae299c2a683a1148a27344ab8a7a834f01fc78e40fb98421d02068cb2d12d2035c30e8dfa80df01bc4f480d10891037e388866900b1034603780d101be102c54040df800a342c057831319fa29fa068c51900df2a0c53d806f062629fc02a8a31058201345018257079210a2037c06f034e2a02051c3cf15b901be037805514620c4c53f82c10e4e037c53c406f8ece0c4c53f800514ee015451887a914ae0e742a185f080ab028c4f4805515020c4c002862d14fe02bc53d806f03921d0c473848b14363034541406f94fa29ec03780a313d201545408313000a18b453f80af03ae2a0c30f80b30e86239c2458a1b14ce01340be81770bf2100c56e840908d6134a037ca8314f201545408313000a18b4068836911ce028c4f480fb0386) (ReplayFast.packedGroup 6 0x30ca0ecc02d03b10436016810c842b00b410a4467805a11b2209c02d0825039e01680e688af00b45984451805a2aca225c02d1c2d11260168b42888700b48bc440b805a15f2201c02d20990f6e0169170879f00b486c43c7805a41b21cfc02d15850e760169026872300b47794307805a0c1a1a9c02d1e1d0d4601690e2869b00b48784323805a4372109c02d04250c7e0168c9c862f00b45ff4067805a019a182c02d1e750c0e0168f4485fb00b46fc42fb805a25aa17cc02d1bf90bde01682fa85eb00b417e42b5805a1f02156c02d13ad0aae0168a8a854f00b44a6429b805a28ea145c02d05f10a260168a0c850300b45544279805a1f1a12fc02d149d091e0168a70845700b45584211805a15fa107c02d0b0508360168a60841700b44f941c9805a26e20d8c02d1539068601686be832300b454a417d805a1b0a0b9c02d156d020e041858e82e327d42d689ea82d300b410a81a30395059e20b825e80fb01f4344415f96c2419c3ca415989ba35420abcc3d0a41052634e83e31a6d041632e865f1c5d03f624588e681c700b47c48a0d060628ea030c061151902e659588e911b62d8405c40bf805a006c0028a7109ba11540048aa91c42162205cc479096a474c295401380261e5c6824013954a006c1bf801301c60a2464882a9017238d40048081017e00b400d80050a2e2f5c5a181b70b5a2a22009d05d005a02e4009837f054e03f404082a10552079c5a1874111ce2ec471a801b000a260c54488c5154903f601687970342260c5be401386fe0a9c00d801306fe03f415340e39bd6038c28440138362004c22b831e81fb04140f640b98e521c9c0a48c1b023a0dfc05c8aa50036001400480fd11b63e1c311905d018617e44c190a91a16163412388ac81fb0dfc05c82a7029235a407e905c829302e41bf82a11a0a0e8c06141059862030a05cc37f003602e40c88316817302e41bf801b01c737ac115805d02e502e682e801b06fe0a24648817b16c2038c16e80c280d7006c002800914c60e747b74013862e056418f4009801201ac6a24009805a055c0048f35029202e400986c916c2260c36384b7020e089423980630a4237741a687c6802702e436380091e6a05240ab815f00de1d7c5b08a7313061fb42fc8105152e004c38684b7020e03341c0817102ce05a447388e516f607d454f802d155201bc0ed84090d121a4c0be8a0f18261f1a0bec02d155201bc1438df303d626ec10586b5041a294408880a9054905a6016815700123cd43cb806f0ebe2aa45b0898301660414914873e82cf1e3479a415f801202e4009814902b71b240cd86c682af00240ab87951e69055e016800902923cd4037875f20ba283c5548375147a0adc0828a970e1e1c0c3c58afb005a1e5c037875f15922aa2082c00901721b1c0a48f35020a0e0446d84b500de1d7c0ab905d00262b7454f4105801204120abc0091e6a052405c8b6113061b1c25b81070702041608280c31e6904160048f3502ae2d84082415780123cd46068148820b00b4004806f0ebe2aa40a48f3501721b2400986c703362e744fa80e9141e0ac44c184b70166041c066813b1bba0c848358473020904ee0168b7c820b1c3c3a188e717661b3413c40e986ea0a1c82e8d0517ae304c6358648817300b4009800900de1d7c55481491e6a02e44c786e51bca03a41a68531181a1fb42fc813b0d022d84322915d1f3637744ec89f5020a066c083905b0d4a0b1425c8a511cae055a09dc02d00123cd4037875f017237940a480e9181a14c45be87ed131e004c09d4157873a1d6209dc02d141e2aa45b08add14e602cc20484b903b6041c419812711de2e743a182b113e903a60048f3500de1d7c05c8de5029204ec074413d965642cc56e413b805a02fc55486a30d4a29444ec8089018503a60048f35029202fc016806f0ebe2aa486c8a0f012e28f205fc37f018502e601686d1001201bc3af8aa902923cd491480b906fe41746828797018600b40048f35029201bc3af8a9715521c2c3818bd70c8a1fb44fa9011132230c45b080bd0166112c03040b9805a0024037875f155248a454b86d102923cd450780bf01d204ec46d80b902aa04f415889f5173a05dc3ca413d805a0024037875f15523cd409e856882ab00b43cb8d8316f904f6016870b11ce30d4339800900de1d7c5548af511de230447281f515ee2dec539895102923cd438787030a6230343f68dbb016605dc0ed901f09be427c5ce80c513ea110c0de81c50f8a3bec717413b8012052479a80f19656236a074c00900de1d7c50780bf1e6a12fc368800900de1d7c50780bf1e6a02e45e1802d001201bc3af8a7300da2aa4914801302923cd43f680b316fa1cfc47688e51a7a07d40ed8409153e303434482070d6a29447268700817300b4004806f0ebe283c55492290171030e016878d0ace1e5205fc02d001201bc3af8aa92452052479a8375017328f486c809680c300b45548a7300c2407a04bc70f0e060adc57d90ce8027002400c8149044e083c6258b47095e3cd44a78375012e1b1417b892f02be004c037875f11d2127c7a689f5064228f411d8a0f0e06240204bc02d001201bc3af81491e6a08ec5078aa9129e0dd451e82b7168e00641138c4b096a12bc10788e90e1e1c0c41e815b02aa004c04b8de5076623644ec40978012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55e26c862b02ae09e4105800507c2175c2d486b282af082c2a684d913c21ea431580050d461d1c4768d3d0f16055c3688c8e80ff18ac26c820b07c201fc4fa827908d6278c848843c88d71364105862b000a0f8403f817113ea191c4f6827913de1ab4766407f8e2a1364105862b000a27843d489ef07c21adc47388e511de2dec4f881f511821c844f686bd13c61c8c4f2869b0a8616a427a83dd00fe0cb41fb8acd08361ad4349840f1e0a1df4364432d8b52082c2a187a90d3618ac4f3832d08d63a5c5a7840d013e1ff443a46bd8e4227b426c89e1041618ac00286b711ce2dec1f0857f0d651ade105898d0d671c8c4f246b180ca25ba350c5a902911a0e2d984d71762222c48d45518a661cfc2d98ad88a6f138473244d98a62154417d820b13d613642e689e30a6e150c58889e48aa3082c29889eb09b217344f187a50d4201941f086830e7e0aa409c841113de1a542a8804103a2255c39389e7065a27942d486b11b46064c6e486891016102456846b187e200d46738e068d531e3c46d469f93d6082c2a18ece89b31aa429889eb0416136429b85430a9a279458889e289b31a7c4fa853113d6082c3d288e717620f8446286d9001205c43ba823511de23041c5891d0d62136435985f90d3e27d44738bb10a6227ac10587a512fa30344ef46b18d3e27d400488e7176214c44f5820b0f4a0f840b887750d6227b45bd86a113ba0aec35b814d0c663b3a35bc53113d60f8434f817104161e944fa88e71762231436c80090eea239457b86a113ba0e2c032891d1b0a40f2359c8ef11820f84298869f02e227ac10587a513ea239c5d888c50db200243ba823511ca2bdc61186a113ba0e2c032891d1b2218e481e8e3905763612354c8ef118223940fa88e71762308c35089dd0a6227ac1c5820b123a0f844f380b3065a11343d2869f001227d40b888c51b221dd411a8e368d4314c435046a79b92236a350c379041627ac3d286a90d4215444f686b10e7e1a9c3a046b187c2239c34f8bb1122a27d2354c20b13d61e941c5891d07c2279c059832d09ba1aa447388e518461a7c5d8888b03ea00244fa81710b12076c6c888c50eea0f0c244903d08d222045b246a9841627ac3d2873f0d2a1a944f78c4d137d1a8635089e31dd627ba353c537055239b2350c20b13d60de41f0869f13ea370421e469f96162f4a341c743041519fe1548ff1027119e626b8fbf0d210ace3ab828905660ab233bc1e90d15188634e8d5289330fe446d401b803628da248c5fb0931012e02584908a6b14d443d40838e2a020a302c713157d17d61b886208b3b135c2ce45ed801217b22b8c0090ae1056e474815a8b47182430245858b0a17d200ac5850029005e2c2801688ff161423f406f8b4601ba2cdc59b00dd167e2cf806e8cdb44d40374137826e01ba335cd4b00dd11de23b806e825304a4037412f825e01ba09ac13500dd176e2ed806e8c2f185c03746078c0e01ba301c60300dd1806300806e8ba7174c03745d18ba201ba2e7c5cf00dd11ee23d806e8c27184c037447d88fa01ba23ac47500dd194e3d0876700122baa327c76700123742326c76700121dd2323c767001233f21d1cc4f0fc60e8c92941058e260412322c7a120b112662d48498892b00845bc44918922125200fc01f249518fe7be8b7e81071c3c04146318f4222c2148c56f052108161d182048c5b1a847e5462185ba33d21dbc75f076d187e0128c728c3b0c8c86a46198a7643ba152c585054917ce354828088b71e8422d45f18ebe1a0a02fc05f1b5d0d561aa82808aaf0b042ab45ed8c7e08322b8c571026117ae8fb819082d305a411541498a8e05222efc0211601175e351875887770eec3e244d38f3e134a1d9c6810765170e5f581b081631aec05845c1804a3f122d8c0231f4916963ce85f08b4339cc14045959d620a022c9ce130125059e30e81668113101404442458e7a09122c7c6b51e190ffe01183fe89570b4c8c1401d803a12aa2b5c56b0f45101635a84048937126c66145878d7648922c1c2e70c3100d635680348aff16a46bf43f98aba0fe20cdc227033515f639681908af72d2c153450d8a1a0a222b4c6970125159e73382888ac720c4153446d88da0f3a2afcb570419156686582808aa33c9c105454fa22a091a184c3090535152691482808a8b475c140453b8dc206c229bd1c9041514868bb825e8a372edc1534519a212064228bd1750419144e8c081308a1338ac04944eda292024a21cc4390555033e06782ac82db2e6c153407187e23de202dc5f9017a38a200dc00500361e5c652816c80370aa41268e27000a278416389a7229230e451781e700e232445098503145611c4473848b1d5228f2002ce27049a0aa427682c1058e28cc4d38a3703ce112c2818a2b00b623940fa8c39145e28fc00d80051142076a281c0411d5913b68a484ed13c6389c12682a913de1ad42028d9a89db140c27689e68a07278416689a11c4e093415480d71782470a276c9eb0a9a142c19689ef07fa23942e643fd8a16389c032824d055207d41fe8513017a2f021fec3fd0036452226dc5a500dd0b264ec8a3d059226ea269c5bd1d7912860e58216805b00b4373424d805a0932208c02d082111560168454892f00b44474473805a2182028c02d00a10e9e01683a688df00b4744446d805a) (ReplayFast.packedGroup 6 0x44404788ff09ee16a403742c384ce0b14067429f858e26d214bc5d10b350a3e2d3900d0ba104de09b859e84c7173c2e98062847b0abc0e440a58332029211dce750a4a2b8c14741fb802e00540ff41cd8b7e027430f84fa821f043c0e3c6170c26236a0dcc2c3039106be2cd912100dd02be0a9800316c21c940d7844308661c945b0844317ae11b4004817307c24174697872b0da6064451a89b314b60ca405741af82a62a7a0b8c5fb1d2e38a40ed900b1ae2137c21e415380061c940a9415f92d2108c0af869282a7000c0a987291c69055e1aa89ba82a7000c36886c702a605c4682837f02b62f8c0ab41718d8e094c392815784f2110c62c8b610c91054e36886c90d8e0f842988aff0e76260c004846d0186236c82e9285096a11e46fb8229035e1a54349872b00f208bc11e81e7052e057c3118285011e07fc394800703b2054c14085a10592298c54b806511ca17cc02c82650b6a17020a9c029014502be16685b30fb1028e3698a35032245fc3aa402986521dbc14d8b531469000e00189eb005227c4051873b00f61b44363847911b501ee051807b00e6136410589bf0d4a35b428388e7176202bc06140a382a601ec4fa89f1005200644f786d10da61b1c05189ec82a701cc26c89dd00f6002410589bf0d4a35b428388e515ee239c5d889f51c4e00a41dc89e100ca24741f08153036d01ee0018e6a80e735b44f780290772000c4f584d913c2082c032891d07c201cc34986890766079c34a898313da09344ee8bed0e8201ec00489f511ce23940db8bb115ee054e2db85b90ee60cec3f78263051901ce6b689ef0052000c4f584d90416019420a841f0842278c4f381530f5e27d42f488e7176201cc626824d13ba3fec4ef893b018501ce105802913de10544f1842113ce14f40f984d913c21abc34389ed00e63404154824d1922277a0a9c20b005227bc20a89e30842279c29e81f31ada13640a986af13da17a403d807311ce239412683fd176202bc6e941539d9a27ba014c4d900522c2c061402980521c844f640f18bf21a0a014c20b09b227843d3800313d61a5c03d802901e22b2447388ed176234f45f281530e02055c57f891d00123e844fa4157937e10ec0fd4153841613644f087a7005203c456488e515ee239c5d8807b000627ac4f7806503e6054c4ee81710c16055c79f89e30a8e27945d685a3017a24ec64989de82e301ec26c89e1041624741f089e709ba14f429989e502e21c8c4fa41718f4e2b244738bb1186a1a5c032875f0c8e1dcc2db85b90676013c3f9886d105236740e388fb0cbe22320abc0031f6a27aa0a9c00313d627bc10581e7015e0a7c17089a10aa614fc4f1861513cd02be00189eb09b227841bf80ae81e327bc26c89e104160aa41268e27059a366c4d084050fca0f7a014c07b04161a5c26c89e10f4e000c4f589ef0e7e239c5d880290552093471381e71b363244057c96913be2fbc84989f4805300a4039407f8b4603c203dc00313d61b4c57f89f480e70f8410584d913c21e9c34b873f11ce2ec400189eb15fe00244fa864716d6340436985b70b72277c4728af711ce30d41058697000627ac03289830faa41744ee402987c2082c26c89e10f4e1a5c39f88e515ee23b45f28d3d000627ac03281f3203607ec03d89f115fe00244fa80730c8e1b4c1b283a90e2616e4014828d00f208ec4ee407b89b2278400189eb0cba2bfc039c20b0f4e1a5c39f88ed1a7a239c5d88c35123a00244fa86d30e0219cc21b8644800727bc26c89e10416019448e83e10c561ea4002807f02ae278c19689ed00e61a5435a8741137e239c47688e511de23c461a8bb11a7a2f940fa88c10fc224544fa81710622279c05984dd203e076c20489f10d2641a480d81b900f6000c32e84df111a19cc3b186d113be056c0e6828706fe0c6419080af12163b6203dc1db0f5201ec31d8701164610aa03dc1db00ca407c3d484c3081a21c43e68b0700f63b440c385af177a054a1e2cf0503d61b2436780190dd212dc23f431193de055c4f1807309b2082c315800513c21ea434a874111ca2bdc35a807f00ca106c20789dd164a159417dc6290a4d05c64f7815713c601cc26c820b0c5600144f087a90d2a1d044728af70d6a01fc03285f9197e106c20789dd164a1594314852880e727bc0ab89e300e62b3465f407393de055c4f184d9041618ac00289e10f520f8403989dd05f6279c059874311ca23bc0fa88c103b6113420489a10622010423589e50ade118425e81710c6d0c464f781570622278a17dc9ef02ae2b344f14073865a27b44f7815713c61364105862b000a27843d4807311ce1d0c62282fb0a3a26fa039c9ef02ae01fc26c820b0c5600144f083e1111601cc0b8c17113de055c4f184d9041618ac00289e107c22b3435b868913ce2394204877e80e70a1c4f1820b0f5218ac0328cc713423ad44f380b309ba1d0c47288ef03ea230480f81db0c6e032c0c3843d00060f141e180c7102e162c400876300e510f626e840d10e221d44418803018e3b442c5848508d10cb64f7815713c61364105862b000a27843d4806507c21c9c4f2869f09ae1a6c2d4898d11ce23944778b7b03ea230427a843d1dd6279c27084df06590c4618889f088d7082c4ab804107ea279a21ec15713c627bc7758cbe82af27c40ab85f91d41)) (q (ReplayFast.packedGroup 6 0x11ec23e8475166e236c83583ee80e306742ba8070847b11d403140a992320bba046c0a90119087610e82ae803b007401a41598ce619ec32f82310b6104e6123821302b100d601a8139047a082a00ec01d0a1109be61a8bb104de19ea088c60909f9017e0ce856102221bac02f432d986a2dec66a8ea484830a0412f82ab0276115418b84c50b5a0904306424b849a01cc24b401d803a092c228807304be1464126832d06c714c4155432d892e0a041f086d10bb9092e125802c862313742d4852f1d3e13dc05e8b88849701cc126850904961ec4164424b80e60aa41268411003a142412582ab07c210b401a820b04ae0a9c28c86d100120a0409d89150b5a240c47e8907112a10fc43288c1065a0c442b785650a2e0d561238213017e11540a18d5e865b0a041f082ab0592245447e804107560c0443280bf08ca243c0d886b50bdd0c46020929f06021bdc812430192ae06c2164c4730361092e020819d0f6e15d412581110cfa0b2490380a4859306743dd892b0f0a301448c80a48223067408886f080e700d4039841082231eec12586f5094a04420e8c4d719ba150c2d48c3e80bf17943dd811100be1294031401d806a104400e8073856201ca038c04119c24a7c0e88087082a01c2157c0d511b5007600e850881ab035403dc565253d00761268497049a01ec201803504160abc0e486d105520074155813b05922d84126807b08061e52164c28107c2231448388c1120610fc44a85ad001200d410582570cc2091c10984dd1aa21c9c2488516803b06743db801d11b6260c9118657094a133a03dc6d1006a1044126850907c201ec1588257055e072424b800905020b2430787b7049625ec28b85b30f220dd4098832f18761de2125c24f04962342164c03500f60ac414082af03920a9c12683e107160aac09d88c5120e230416485ad04be402c1238237041a156c17981b0846f13142d688c5120e23044818895120a150426b921d0c66190c31e827304e208dc71c42c9806a01ec158806d20b606c210ec0410d76132c2ba8ce11c3a2272080c6af247d00de23d86c6806b142414480350a4227740808a050b9a23bc46088e7176213143d2854d058e2484126838b07c200dc0048a0f0b5a193c79988c50c7a1b6471c40378e4200da0f0c063025e167a0d0c26302c711ec037c6030b3500de2848289006a148428c83e1006e283c0378a050b9a239c5bd857f0e5d01be298824c806f0f8414480370a3200d4290813913ba0934154876702c628140ce87b707620dd4037832f13f1058e3af854d0b5a2d4a058c4750b3500de01b8321006a14841448519049a06840808a050f4a17344738bb102c60d3c05881890a1102c64fc80b1051200d429089dd140a173447788c111ca07d4473888b058e09341c5854f0eee238450883e109ba076c3588b5108121644016846503e100de01b8a0881631d8c39b4037816214640808a05006a1484144854d006e0c8434e87a50b9a131447388ed176221f40b1844507c61cba0ccc9190b460bba080c1010499058e0048dab141d04062988a1081630c8428c8411049a0aa410281e1049e0e9403783630162079410e88371eda00b2058c24d0a320c84037834f06c608a47b68a0a814b046437d865480df00d429082890d3a002450787990da61dcc4818905184634f4238873f15e21c042a7852d140a12f448c8658806b14241448139014a104401a806f016500d61448139014a28141f08101141e16b4004824d006a06640c9841100822d4c28c85870d7602c403186a9141104061448139006a06040528a050f4a1c842b3872f07c20a2412685430b52337447788c10c7217e45ea40358512029450287a507c200d4047810102c6145c26b85430b5213dc5bd88e719ba1c842b341638e4604061f08289014a28143d280350012283c2d681010e4e14645a98b110165040650283e1141e16b4004808f05121e944ee84110a2e23fc26b854309ee2d4c44a8519120634743ba8a0913f20c840448318806b0294502841105523384296856f0aca145c2a787770b5200d2052c41100820a2412682a9033a15d4164811b014a13340808a110f6e19fc1d8824f02c641ac1b642c9827215d42848139079a0932088c7bb0bca196a052c57505521044020824d033a2f440bc902500df255c5044035851204e4032851708220aa426a80a5006a1a5439f88e711ca23bc5bd81f5118213dc74f8f0915ce023c05e84310302202c2904035851201bc05283d3051204e4032851708220aa46748521008211742048f09060210fc419808f117e23bc573873f0302159c504880b0832074401a86a6814b0a2409c80650a2e104486d8ca71a4e1a544488b7b081207d445e8e9f0c6e02f425e84350a42010422e828902721044020824d0552159c05281d1141101be25e85170f4a01bc29085e911de2304088406f8a2e12f43d28539059222fc611873f0d2e146403789748593145c088cd7107c21422037c7a50c56339c25e84110272010400282a90a72074403780a5022101be29c850b0c56019405e899d05920ac43bb8e9f087e22fc6b886370b4e01ba164c41100e701cc4fb40a580820fc405280b0822301040e8862b19ce12f42c384d51c0e029403184a30992236c164819316f6044445e88ff1ae201ba164c62b19ce236c26881930946) (ReplayFast.packedGroup 6 0x1940a183a914660da451a92150afe3a9c27a83cd1f161a5c51583dd0f92255c00f89c487531d0c4728af7094a01940e88385a51a0a3450341d18e86239c5d98c3500ca3e2c0d3888d04ae28142b385a90aae05fa0a1c74311de230447281f511ce222c5bd806509ee07440d38a3306d20f9c517857f028616220e8c8ef118223940fa88e716f62a142488a6a834f1c4c3a188e717662dec03283cd00aa3e2c32e81878bbe09ec06fc66301bd00ee002844b094a28b44ff8a5b0abe025c00182570e86239457b88e700ca223401d8d85142d00ee1f080030e86239457b88ef118229644738bb304ae01541c28a5511da2f9459581a722de00ec0c385af0c79069e6d1843480771d0c4728af714b2239c5d988f10fc223b443e916f148200ec36a868e8077095c02a80650fd61fbc7948fe90fd2069c12b811303a200ec3348444870b17ec1c283a9020913fe225874289fb124454244f780ca1d0c47388e511de2dec445888d03ea230412b8a05085e280219ac1c5066a235223fcaff014100666d681eb003211fa22bc3e10b52064412f845708a215fc26287df112e2dec44a887d117a343c222863d081220340f886d508ca1fda276c543150d139647788c111ca07d4473888b16f610bc536443d945e10be2d484f509ee01942fd81db0d6235c474b84df085e10f20b8c5a900ca05c450c41238246162a189c5a909ae13d451a82b70d3601941898a6b085a17ec226838509be12d429b44d591e21f844728af711da34f44738c350d2e1c0415b8065051a1c4c27f44d18812372a266ca590f5228b2264c21706021cfa263c4b7056e121225bc9ff0a86281225ac5bb11f1028605080508047176c0584021804a00840118fed123912962bd891c82db05b449a44a38d2a31342244485945a150c519447789ae16d490d428f8b4e179414784f5045e0f742ef4471826a181c2cf446d856e27f434e8a0688d729744f78c091369118680384c688773abc32540a18e42028221bc2b714210e46300852281430284550427589961182050c27508420282141c55d0d2a05cc20d828283ef1a545668172814307dc54c8a2901261c8c237869714ea2994299873f11ca2bdc51f827507222a84049869714ea2994299873f11ce2ecc2fe89db12b602821c8ca29012628fc1ef8a1083ef07dc39284ec83ef1c8c2378a99147e2a9c13a80930d2e29d453285330e7e23c43f088e511da2f944738b7b072210dc5088aa105fe024c34b853312aa1d9c14b85fd079a276c0fb900509de41a40e18346886f2bdc5bd8c350126255417f85330ece0a5c1e6828d071e40247db8713068e08c472e421f9bde087c11081d51d310e7e14d82bf073e0c0c0e48eaf055910d64e48e51203510c632e85de8843246479f440589aa0a6c44a88391042095c1448eaf0392026c15f8fab0cde187a13ac27501250ff62cf80ed026a236a1f8cc3516f622348d28b4c84eb1c8413a872308de28fc5298a6516ce28a447887e1235202821efc065222109d62378aa714a61c8c54c81a50e4629945b388f10fc2239c5bd8c350a8e1a8c51f8955052e0f3426b86211f221c944fb84ed001602547f4899904ea0e3a1e6c4d707ca3d1a1acca911dde1a4c0f3817c852f22dc16085d1052e11d423e835900c604dc09786c4813316d404c43cb8c020a5a1d9c4b515b90ec622a824707c20ab40338c4d0d261ad420483171b950c2e12c84e506150ea62d58efe874b1a4c0f2817d0d110af600182a9003a0af40338c90870b061c2d780ca8583181c30188da80370b0400d43118ec60e12180c4490b1e05ca164c0bd0d610ace51f89bd142228a47e98a74854737dc367406f88ee01ba148c9bd059a28fa138ca3f0596276a0f1c1e30795092e15988ab053508de0f483ca83a3095c13d40ed88f6166a06ac28103a22a3203ac349006e2cdc46d8135063101ce23e86c6803b01cc20880750602007201ac19301a9007611b82a9049a104401a807500e6024c00e80a502760aac1f082810a2e16cc004820b054e03ac1c582470426115411580ed0c6609c43ba8cf11762060444f831081db2dec44a88bd01d902961f08041033a15d43db8ce10496029481281650b0a18442668e3e849715d40ce8ce104960a8a00ec073012601d401a8411049a1c9c00e87b716220a4200ec07301260f8411b8281055600d403a801d0a32245447e8865162202fc04084650d8d092e0b2807a846f093403984970a1101ee2b280411a0601ea03ac509049600b6016824d00e601d43cb82c90a1101d628480730502093403a8375046e1464369853107c212fc120423780e606c4126850900ea0dd4039801d08221abc04086c70f2a2d8403e40758a1209342988073050214241d28191075209341b180750db6082c1f0825f054e00d4075838b0556090440382370a2d0d8e140820b02620cbc1f08b7106c501d6039820b02620cbc03a824d06c601cc1058131091622f41f0825f006a03ac126838b0b5a402c12388070a2e135c2d684c5120620e444a820b0262122c45e82a70a823b2c32183ab9c7218f203ac4110d5e0f84039820b003a09340da82730d0a1c9c1e985310a2e0aac2de80750d210ea603981b0874b01cc284824d041604c414086d304be1a6424588d30a62325c155436d8ac202a2177c8db0c0e166a157c8e90d8e))) (q (q (ReplayFast.packedGroup 6 0x2c0d2860516ee1ad476480c713b5002e00584f880bf1c8c5328023154e012c00f872513ee022c00e874511ce2dec23b8a99079a23b45f28bb3186a28444aa87bb069e02843c386d100be276c0e18eb9109a3a945a4405f94ca012c26b801f0e4a27dc6d1805f034a3d044de410987c61884005c00b012a3fa2045c28308a1012e00f85d10796180402584751e7e133c1b084ac810b17fc16387e51379012e2e8816280472a84391801f0f761c940118a750c4627dc553808b009617fc16381e70bfa31844de873d033a1a4c25c84b11ea2195c48785e4809728a400f8a990d2e27dc53280650e8a239c4778c3516f62ecc0258e9d079a02144ed81c31d72031a045c01f06e2426c2f2808a818f2ecc4fb895500ca28a406c83111d023f6c446408b803e1eec47b808b02120b740a04085986a27dc54c8a6512aa00342fe8b1b1452036418881a5017a0214446404b803e1a5c4fb89550f7618ac3b385d1052e28a406c804b1d3a09a40e189651d023ae42e587eb21be3fa40638674810b02147f4800a8213007c58d87bb069e0dc484d878704a236f4495404b83ce2c6c63086930e7a326407640238e4a1c8c032801f07161d9c00e80230b4e17442f280c5045e25545328a1114ea2a644fb869704ae1d1469690df11ce027404a83e50b8218fc3f98f8b10ae1d8c1a240238e4a0074391801f0f76012c553895514ca284453a8623153227dc2b4874511ce30d401180c90e160c441a780a10f0e368c36887dd13b503263a288e511ce2dec23b83cd15ee222c5d98c3504ae019444685990cba04140e286d704ee09ec75c867b065613cc3e88042804715a43a288ed17ca239c5d98c3512aa10b414b8a291d3a008c6d182690386259474088928047008c00f40c78da219c472a8786818b135c6ed40a1803e0d3c1b987870632049c49540238c0e008c2cf8841025224aa025c725003a1c8c00f87bb0c5601943b384510e8a239c4768c3516f621f44aa8a65142229d43118a9913ee06945298257194e13e47d5814f012a012c0058fe9111a19cc36886d70f0e172c1a7831080af155458285a311b500f6474823a80771f3440080c918f9007e39080a10e4a1c8c23f801f00760aac106822b000606c42a0825f07c2135c0c8829b054e103c1cf895705120ab42248257038633b40e18c3516f62ecc4b281cd10de09ec75c87eb09e204aa01dc01f03620284391801f041a11fc155844b05361c94001803b057a007418182bf019e07247578457010100ee050847f003e1c8c392800307c20aac10685a90896064414d803b105a210c42e8879113e22f4469803d081e091c22a900b1f9e015c12f81c91d5e112202bc2ab0b52112c14d824708aa402c7e7825f03923abc78982ac807b0f84106844b03220a6c01e869508a2112434c895700ab135c15585a90512095c02a82a7048e084c22a8f691ae2407c28781c9097a130c0628409008211741e98d8d1122226c4328b8d066a1fbc3f5810510e6203c38b840d0ec60f0c0914055813a0cdc5bf403d85120aac1f0820d0b52135c0c8803d155e1c1402a84c30daa1c0202ac18500aa097c4ab83af055901561f1862d098a1f7c6ba403d8512095c109828c80770f8415585a909ae064414d82a716f62ecc23b83cd242a15fc76484f50392097c02b83dd00760a1c75782ad08923eec3f3880110e2103c01e824708aa07f441581f5018e1034288403b8322015c5d9828904ae0cd42e0865f0fe9007e23f80a10e4a1c8c002801f007608ac0b4840f207e112c3a088ed17ca2a1c2a1843514b500ee01d8a3700762a4402a847f0e4a001401d801f0142000c1f0844b09fe239c5bd83cd08ee2d6426b88ed17ca2ecc61a828702e604242d492150afe3a9c5a489d304aa1392021c813110a010a084c4d71f2e155c04b40558e46297401dc01f050e1c9423f800501420f8439180550076042451a8a850896263447388e511de2dec44581f5118210bc2078a6a821300ec39180a1003e1c9423f876700aa0a1c002800307c2112c3a188e711ca23bc5bd888b03ea23040848a3306d234a42bf8a2b1d6a10f2084c4a300060f84002844b0e86239c5bd8477079a2d6447788c111ca07d44458bb3186a0a1c2ab87eb0fae203c44080970ec63e5c2d4869b09ea118c1ee81090bf241743ca815f02e1025e3a188e716f611dc61a8065034e3e2c212825d0b8215e202cc26d00b100ee391801f08fe00ec52d4055881e188a01dc7230e4a001426680a10e8623940fa88ed17ca29641f0803b0d2610240ed840f14a900ee0f38434803f1c9423f800500ca028400187230ece007c296822b090a072c25b825700aa150c542842911ca2bdc01d8a8680ab000c12b81cb090a08ac296844b000a01942af90cf11ca2bdc52e803b88360bea00fc44b000a000c1f084a5003e2a442258a5d146e135c0b981d1012e282200fc00508961d0c472806507c2007c26b89ff0e2a2c3200fc00508961d0c4738bb316f630d4252800307c200ec23b801f0ec63e5c2d48ea709ea015451a80570d2e243202ac3e10006015450380650e86239457b8fdc828716a427a80650bf6076c80584df096a38f202ac7431f2e239c5bd85a909ea3a9c34d870f0e1611dc5d983cd07ba015c02a85df0e861fc4472401f800a112c3a188e716f611dc4768be5094a) (ReplayFast.packedGroup 6 0x1b4c106820b00960f842d987711206225441c80c108921144298829b00b2072475789570512091c10989950cc61012060c00b001200140c882810da6083402583e10b661dc448188c70416030438287091fce19d459090370a620f6a060c00b00120014140819104161b4c106804b07c216cc3b88903108a14c414d8949055a02745578288813b002c004828107c216cc2fe840f04be382412340598b66135c04d89870cde13ea025c0050125010e00582810da6082c1a0809d07da119c00682ac806b070c7458eb90b8100b619f81c51f3d00160218a5d00862a44005804302e600b409d804b01820164002801d058603241f085b3019e239c2508cdd0e7e04ac01a822a819f002c004813b1a55032600582e280b3002c0258173027613b402c40c180162a7c021c009001600b409d804313ca296c531855f0a02030400e80cf05860b1415887e5215608ac2458f608183002c0218a6314b600b452c86470b5a025e1f08a648087002c004802d0276010c54b8bc7150a27b42a185a5146a03040058009152e2f1c54285430b4a28d409d8ec51316239c2b88bb10d1a2a6410080f11819010e005802d0276012c0218097000a030600e82c3001a15c424588e702be128204bc00b008600b40a780968087002c016804b0276010c00e82c3058e26ec3f285fd0191010e005802d027615242ca88e7151a25440258043012f0f841714043801201942cc888b17662dec61a854309ae16a434d8477079a3a9c69b817f16420f7472e8f9d0fa20cac021404b801600244fa89eb0b7a150c5a9402d805a296c005800914c627942808a2d0a622992016c00b005a025c54b89ed1c96006c548800b001228d454b83cf040216cc3ec85a508921a8c299804a812f00b404b816907c2000c00d80c082d300244f781090a0228fa04bc02d02e2000c00d81690012002c1f084d7079e152451e874111ce30d45d98557012e151c2a2861514a105c601689f701b205a634b80090016006c1e780590a8e14043238a2b0612117c02640c1829e0422016c531005902160058aa4805b2a8454c800b018227dc1ce8169005a0b0c00680850012114478c88e70192122c697920d04dd0326005800908a23c64473835f00ca294428f90e9065a18840648f8b0daa1b5c21841698016030422889f7073a03640968058818327dc0af80c11531012e0258a6a82bf00742fe82c28183030402680d9029f16cc32340c1a37627dc005839d01b21a5c02cc74311ce2dec5d98bb10182053c61a802100b1053e389814e80b300243a188e700ca166402c414f8e22197c32e82db030d050e00483410b8e027492c412580120d043ec814f1ec904260058a9e81b3002c55640c980120fc202cc0090e7e239c5d88f8d186a1be436e87eb1cf6109412e85c100b2420a034c59b08fa04da026c6011e7d00260058008805f197c33a401f848e1374155820d04563982005c01f0016125c049400b8e4a1c8400f800b1bfe002c57f802f0e460322017c00b000601341618449003e0f841c5818917aa02cc2fc86ff11ce23944778b7b03ea2304034802f1512282c53787231672146c26e8a5f243a16a426e87a502861b5c71b402f858602cc37f8a890f4a0364389928d04ae00ba06cc2c30792282a034c01f17aa1ec41f08cdb078a01a2026c00b009a37fc00f404d8e4601340058aff0193002c543801d02e61e943a088e711ca07d447788c1128a2dec3d2801d003e000c3d883e100ca0e2c49680b30c460ddc4af8a5d019229ac50f84fd162903265bd85a9079a18fc3d285a9242a487406480cb14d9032671c832b14410136391801d0016007c00183e10a6206245ea86230bf2013406480d90d6a0422091c14314d50426059804d0f4a1d0c50587a5016623940fa8a5f14de25cc02083f481b3007405987a503ae29343d2874311de23042628d7114bd032600f8bd50f623b341bb8cdb0d6a236c25c83a51c2101360598a85140a24f452c8f9714d21a5c064400b8e4a1c845538a990d2e002c54783530e46299466e88e711162ecc61a819702d2057c4fb895500ca007c1c58767009a276c09282c30826070c09188f720c624342d4811d16da29d2026ca990d2e002c54783530e46299466e88e716f6065c0af89f702e2048c06c81090d2e3374476887d11ce2dec61a8955003e0134550921107f629d20b8c57f021304245294169954e002c54789f706a626f476e88e716f61c8c532921517660b1c0af8a990d2e048c514841318f205a4084c5fd1541013634b804d091e1094719810882d32994476887d11ce2dec61a8a9912aa0694529848f1bcd057e54c869713ee002c1a983c711ca2bdc00e8147a03a2842097c4c5028d04ae4d889eb124a2962093c73d1c1d048667d895d0d920a8c0fc4035824e00d409041278aca2b3a091c01f06e223dc43b819b025e0d6a067c9ab058e2792063c1c707f9028623e84da80e311f47f583d08017002c3918a650a6629d42a589bd0a8e294c29683f90151017e8b980ce8097255c524400b8e42002a011c2f100e1002e550872314ca007c55387250046012c26b800b0fb60fec210928a8017008c553804b00160c4402f85e50f0a3602005c72314ca008c553804b0e4a27dc045801d0e8a239c5bd847715320f345d98c351422095c26b895500ca3e2c446828f00be)) (q (ReplayFast.packedGroup 6 0x242d24345801615c219fc00924b10cde0048c26866b002c2a4432d80161512195c00b0a750c5600590568623002430e430d80161862185c00b08850c1e005836a85f7002c1e742e380121bba170c00b07390b6e0048306858b002c8a742b5801638d2158c0091d7d0a8e0058be68277002c09d429780162dca147c0091b650a0e0048e088503002445c427b80122daa13cc00b114909de0048b5284e70024799426f80124052136c0091f1d09560048da084a300247d0423b80122ba2113c00b07e507f6005896283ef002441041d78012358a0e8c00b12a1073600582b4838f00242c641ab801216220d3c00b141d066e0058280832f002c51e4189801627d20c3c00b04f1061600589ba82ff002c531415780162a32097c00b14a1044e0058a7281f7002c2fb40f180162a5a048c0090ee10216004877280ff002c4ec40798016289a02cc0211522002c010805900f20f8454f8a870b5a191a03cc00b05c6016601080590006002c0048065153e05cc29d87410a02239451b8af70f6e2b045578a0880b32a84010c00b004204ec0058021073a00be0058531079d008601783e1004201e4542807f00b21a54228868912ae1024059848d14d501660058009004200bc02c83e1152e01e454285ad00061f640db8321065e392c3688a1f06ea056c18c407f80160024010802f07c22a5c03c8a850b5a000c22489d10e821f640db81ef11ce392c6328a1f1116303423285f916c2162426e8a6a80f3002c0108a97005e019400285311c9601e403f87410e861a5422881f70a5a15f46ac86891b46010420a845880ff00240058a970a62392c001800511ce23945d8848b15ee1dcc50f8c65011a01fc7a88359070901e651a844901f6274202cca9300430024017800307c2019400284e70d2e2b2447388e5186a2ec45d98af70042016428086d30c8e01542458f33122a270c3b985a70fde1fac190886b010a28cc5708a89181a0dd46db8079001a2abc5024079939e070c4c88e8b1b3a3fa41e9842d012201e4705817d13621a2c12281ea810b1fac56488e515ee239c5d98c350d2e01942988a1300fe02144e280cf155e27ea067c1e719220b841c6408d8016368c1c080c2810b070c4c88e8b0e263fa41e981130122023c37189a680b3002c34b8ac911ce30d45d98021005e000c002808d151a016404280cf01e201dc528854d025d05565b08d3e81e3002c5468ac911ca07d457b83e100ca29cc0ed840902a9033e004800b151a2b2447281f511da239c427869707c21b5436b80cf07ee01dc207827914a2283c1c5825701e21c4427181570616289c0b8cb611819055e0de81aa81e3002412b854d109e2ecc0328f8b084a19743338913023e0c32067c00b00121b443638465151a0f840328a73019e13742fd81db0cce1024446869318e2095c0f3844080b3002c04686971592239c61a8bb3004223940fa8af7005e000c1f08065000a139c4ec8e5f01e23a2c0ab840f141e05a4403805882d334945b1415780162a3447788c111ca07d453985590bf6076c84f840907761a24216817c81e3002c0018aa51cbe0f8436886c70d921194067840f1e0a1a2c0c1817c819f002c0048a8d111630d434b806514e6156426e85fb03b63e2c2c485910b5e3b442158fe9248a1f22046c00b1592239457b88ed17ca00bc0018065000a033c0428531147a0554078808d175a103c05e8d60811b002c528840911ca07d457b88e7109e000c1f0806514e63d4426e853d0d9e372c28a85f9017a1e540ab8a2720ba24ec5a383152202107c0464157801209645ca40f1801617f4078415580161a4c0f380f1955e283a067c00b13b2397c80d402f8016002400289f7155a2a6434b86d30c8e2b2447388ed176234f43b98341173e00240058aad1592239c2458a2917623ccc4728af7176630d44aa869700ca0b8c32385a70a0228fc36987eb005e276c0068aaf142100be4aa81c31d1626441e987131fd2044c048802e80b3002c0ab405580121b642db81b680970d7448c88db0a4a344c1138ab4808711c401ac03711b500be4de808f0dc5001600281b100160024002819105021b4c106820b054e016409d82ab0b7a134c3b8825f120623f44638895087e2194017801d073e012c1f084d7242a072463182ad0892070c3fd8e8b1d6a19d422a822b048e3b2410c402f80160024002819105021b4c02c813b041a0aac2de8771120e2304481843f108a2254269825f0416012c1f09215039200bc14d8949055a1ad44ab8eaf04560152017c00b0012001402c82ab041a064414086d3027616f43b88903112a082c02583e1242a241c46088fd10ca10fc269825f054e0e2c01a828904ae00bc224895706a900be004800b05020a2412b81430da60aac2de8771120e230448184d304be0a9c016802f055a255c22a91c1048d00d6004800b000a0164155820d03220a04369813b0b7a1dc4481820b0096010c63182ad089200b4017c839118e070c017803480b3002c002828100b20074067839d06460de40aa40cf80b200742518059000a033c02580c18f6e0302067c00b00120074002819105021b4c106820b05360f6c181839f0ca60afc156825f01ce240c0e48ad7118e22543f282730ce6091c38891a280b3002c002828100b21e5c1ce8323018311cc04040598016002400281910502) (ReplayFast.packedGroup 6 0x4ec39382150e86239c47288ef16f62ec4445848b03ea2304775807b136207b452c421d918a02442d98a58825703241bc84d900be09bc10e80b300b6032426c83e10276017c01087430d021c9c47388e511de2dec5d8888b091607d4460807b087204aa10ec0c9081e017a02dc0c909b204ec02f805b003a08740598227844e281412b813b0166445a10ec05f00b60074010821d01d6032426c83e102760a7c252874311ce2dec5d8888b09160f9413982a1148e1a8c393805514b21fac31984d70b66203c147809108ca346454442a1803a1d0c4738bb109b209cc1f083e511de230424584a5071616b446286d916c238e431e84c5181a285214fc52d05e5016e02f80c909b20de402d826f98c20b0a02dc05f0192103c05984d907c204ec032874311ce239424581f5044e287453490a900b63032113c3e10e86239c5d888ef118223940fa848b11162dec010872700f5087606484d907c204ec02f842d0436007401086610e4e3bac05986230e86129447388e511de2dec5d8888b091607d446083e504e601ec5028a6914b20a4c1a985b309ea013c1e092608437032426c805f18c60b0c010816b8d5a2f34122407b87ca16b42f888c50c9a1b6403d8b83126101ee02787eb1112203c0b580cb14a9017e084879900be01ec00e8bd715410296300843280f727bc02f806515422f5c504825700f62bec07b407b80be016403d8aa117ae28241ba87b70412087410d90e10e4e29740f689b505e2029210dc1f304ae29b426e874100aa09bc09288e711ca2ec457b821b064208b44c289b48437086c1ff8084843b01ec02f8aa106ea3e120f6c4d70681077e139829305c62c1a03dc9ef00f601645108a6d0916239c829873880f701ec1a680f79cfe274a03dc05900be03dc4af8a2106b2122c473874121c21c9c03d846a81ef016402f8a2106b2096424588e70e8243840ef872708d501ee178819d043a01ea02fc10901ee032426c81ed00be2a1a095ca590b6604aa065c0650012407c72180ca80bf017c02c83e1027626d42e188e716f6485439c41ed8192136407b829f150e016406484d907c203dc09d89b50b86239c5bd848b242a0ec451040f782122a1c1c580eb01ee07b406484d907c2104409d85ad128a28244e982571cfe1a940f7812511de01543a98a21118205c45368e39019507b607b80c903da089c54341ed86f20b740098c91129e07b2113c0f701921364161837907c20b7409d822701661d0c47388e5091607d450c82c90541089e1bc8c7a81ef0424543822705fe032426c83e101ee007402c813b0b5a0f9c252874311ce2ec41f288c50be2193436c804f0fae222440a83b102d71d0c473888b16f6019426b869b02d613d41f6c28f077f0efc23443e7803a01642a183b18e4e0392113c0c901ee2a1c26c801d0276089c1a68742844f01642a1873881ef0bc409d80c907c213641bc8c6901ee0ec400990a91bea45ec46d879508f217e436386d1044e001407286230dca457408e8de50b66024447e8865038d0ec608480b302760ec454385ad0cc20194393862314ba28842458d1d2426227c45e8903112a124453643b1827605cc39f88e71762122c1d0ca1f122a28720dcd1730372082a1c2d27f06f72ec434881c2858b16b452c40bb979e0b1450b89a509ae02ea1a6c8e7091628821a0c5b301750816049820513ed070e0e189e4804f0df401342fd94ea0bf4532431f94da297417ec5330b660d3a16cc10914ba28dc4da85b30a960d3a14cce8100fd081606c8a2914ca29d42458298837f066c2d6820b054e04c41a6848b0056265c7918903117a06fc71c88950969070e0bf848b142d01de238816311b500b609d83e7000a00b40e1845102e601dc2518212838700b402c82ab07ce0644002819b07c2082c36989151206231c3fd82ad07e2097c0e1831f0bfa084a0e1c077036100b61f383e100b20aac0c8819b000a245448188fd087e2194016869508a20bf40b98077017e11940408ecd030e243c10286ce805b01640c883e703361b4c105802d05360e141568081030e066c36983e103620e841fb808d001505a624383bd168a0b62016c05901020164002819104160f9c0d8819b0da60aac1f08915120600b448388c111fa219421f88c70b5a0a9c273816908aa091c05f800b19a2119448786cf03fa120c10281c307da36741a08f36840b091c23983e105560ab41d88c710d6a368c14484151ab20dec114844d07de0724020820482d306c40cd819107c224544818845081e0a240b4825f07e324544828d3d10d10f9e02c8092844f089c705424196be30c2004c00916d904e600481388017002c12040d5801603521b1c00b06c5029600580a487cb00244e14029801200a21e9c0090cf10f460048682879f00242a840bf801602fa009c00b002501ae005806a8187002c0614061801601821b7c00906dd0a9600582a48797002c93843c980121ae21e3c0090c610f1600586aa878700243464265801209920dbc009036d0efe00483be8777002424a4219801208621d7c009230d0ea600486f8874b0024322439d8012134a1c6c0090e6101260048048870b00242f04377801210921b9c0090fb10dae005845e86d3002c2ce43618016147a1aec00b0c350d6e005864086b3002c889429380120a4a1aac00b0bd90d4e0049012869f)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec36880070176043c17a8027006a2a9a016c0010036016401582fb005a1a9435189c514561c9c516804b13f6255c51783831426023451f404b8002006c02c802b00ae00b6000802b0036016417d874111ce2ec42458a13007600b4025836b012228fc3688a3901831b1c06188e9076624ea016c001125200b400d82fb024a1d044738bb104e600ec51682930fae205402788890916222c5bd806500960dac26b80c1145e22641f6831a818300ac000840f147d02ee340802a81070bec0a5403b800200ea016c0010056006c02c825713f600b402bc6a50d022712016c00104b2097412d87151252006c17d874111ce2dec5d8888b04e600b4516829305c61fbc3eb87d1102a012c1b58691010609ac1de84fa80970004581402b83620424025802b0002015c1268aa113de0f8417d833914ba0b645fb85b312060dcc1a78c230d2a4384296854301ee04cc54380410176288459588db082e09d205dc00100ae2a844f78a0900560bec1f0804b14ba2fdc481884507bd01ee0c38c3c80af015c0d8405f8002030a02bc109009600ac55089ef07c20c7c55089ef00560ce4025800100360f8417d8a5d05b22fdc2d9890306e6308c87080f70346182c219404b800227bc01dc01b005b1c9c02c402b946e0006000802b003a00b403d805f18c60ab412181b8805b00ac00e8001041601ec025805f007602ec3408057005902ee22a82ab03360f842d6813b04be0c5c00584c50da2020478586c70262056c074405780f6012c015816b0039012e03d8001055604ec015801d0336064402f83e10b5a245448188fd120e231c43288c10076091c05f900b18c6066c0c886d3000a139c10582ad089205a4745403b8056103c00e402d83720ab2015c00100be01ec0608001010201ec016805f07c200040cd82ab0b5a04ec01d80bb041a00ac60685f907a222f4669825f0d5a3bac72c8213019a041c0bb83a2805700040cd813b00761c2410580bb041a050c383807b00be00b41f082ab0b5a0a9c1c5813106c6122c197802b0096240c45e8057012a2254070825f1dd638b41098455045606fc03340e18b5a13142a086430c7a13d471c818b07aa06ec24e403b80be01ec01683e10002066c15585ad027602ec106803b181a17e41e8889f117a334c12f86ad1dd61a24123822b09a100ee02f83e1000202ec10684d700f600b4330819b055616b409d820b054e04c41b1848b065e484c015804b1206210c44f88bd00ae06a404a88950922091c775840f04be0a242a084f507aa00ea05dc727005901ee00081b080df0d2c6ec405f8002024a02dc60104c602c40f04057813616f4326833f12061c5444a813e80970964197833e80030004298805a80430d443a1838511ce0cbc0e181ed1349000606c82e100be0004010801d13ee29d40af82c314a600342f480fd145100e630184cb0471008e11781c50bc609f40b0867a80430004170805b0c56017c032838b00421984011803913ee26f44aa8a7513b614fc4bb86a503de239c47288ef14522dec5d881f5185e09cc0258a651f6607b40ef8fab01360ea414985a71036013c0b8818f10da294c07a83e901c202f41dc84df06e2364c2fc8136807327dc01c802300020b84032895514ea276c26e8e7f0d4a07bc473805516f62ec4445827307ca013c3eb8889102a012c53285330b6618cc348831b051e09ac1df404b80be1c9c010403993ee016c011805f05c2276c35281ef145200e450882e10046276c8f18e7e80730b740ce8c4f048a17d4827906b03d2173c037917a804727dc011805f00020b844de8a7512ee239c472848b15ee28a40068576804727dc02f80010042016c011868105c201945298a1114ea095c57d85e88003000400e8039058627da01cc05f00b61a0402b8004800327dc05d807b0002017c01082e100b618ac1c589bd01c225545298a1103da1a8c2a9825714ca1d0402a81250aaa239c4778bb1185e09cc583881b031e012c4ed803901f1012e02d82e1000201ec05d89bd03da29942aa805f0042038452986a30e82239c2458a290b461abc0258aa681f303e405e89190a4902ee4fb82e100be016c010807b0e4e0134086874311ca2bdc000814680f727dc02f805b00423bac05d800105c201944aa8a5314221a8c12b874100aa04944738bb11116122c139804f0fae222440a807b14ca135c2d985471a6e0fb4743410182020db205dc05b0ac2017c054c391084602a203dc561033100064fb805f00b6008403d82e1000202ec4de81ed14c902ee02f805700b5000602f805b004201ec34082e10c560e2c0268cab0e82239c4778bb1185e02ec393810d0002294c09583a903be206c4ed8171831e06ca095c05f1e42008205dc9bd00f71a0475a844e80b7019409d805b031201ec00e81a704ae02ec0598d648177016c0c4807b034e095c02f801d0042055c0328eeb025e2bec2e6407b80b6055c0c4813b00be01ec0c282c71dba00844738b7b01920f8490a872702fd01ee02f805b02ae06240e8813b00ca0e2c075821b025e15342e688e711ca23bc5d981f5118203241f08379081e044c2fd901f11c239c477d80bd1c7242a403c8bcb0531016e09d805f0192136402d812b003a01ec17c8227027604ac00e805b00be032426c807b05f21d0c473848b00420f843938171017501ee00e802107c2) (ReplayFast.packedGroup 6 0x2bdc15980010d6a0104176821f0d91028600280f501f100a6014800500720c8c04d85fd08921d044738bb117d20c42014caa7000a00e4191809b01f217f4014864b11ce2ec40704029813617f4002803906461b4469780a103b200a405140a18002026c01b80f9000a00e419182d71d5e248c32580ef11ce0e1c5d881750622169c2cf4039803a1e64000809b0072028401f800503b20f8407f85310e8623940fa80f3019903fe000803f03b20f8420d895701fe37c429880cc81ff0f842988693019a03f678286f281e7165c36989b314d6113450340a180060f840a980a1000a2f5c0ec813b019902861f080890086001409d80b3019900e600e8001014200e436882e1013603f401f800503b21d0c4738bb101e503f604d803901421b4417085fd089206dc2d9800514c9028655380010e52000400282e10136019407e803f03b21d0c4728af7014203e607c809a81fb000401c83cb0136001436882e105a617f42248741036e239c2d38bb1010a0c8407e80f9046e07e41428fad035e021c23d84aa81fb0004169812119f60a1423d81ae81f30134064403980722a9a07bc449036d03d654c814f14c903ce5f48090814328a453a89bd192a284201cc039013600140ec82e10e86239457b80a100ca3c7c51440a18002026c01c85fd000a00c439482e1089203d2018c00105a600dc39e84ab05ca383c0a081e911b600c40bd80a080730004170866505d2003c6fa8cfb000a03dc00e84491be203cc000866505d233ec170800f089237c40db85a70072032207bc09b05c20bac82d8695006e03d693980f397d206da074c36b0b661b02070cd55145103460e08342819b1d0c060cbbb0439026e04d81088177001452e409b80021ca404d40af9a02296a04dc00515420f8452e85b30c8e2a4204ac5b314b90226000803f001e090a041c74117760ac2033cbb10619017e000813b18b202f4543800307c2231435880af07890166000813b07c200fc002821d0da237c41228d170615015e18883a10b5a08cc519404b949224545234049854a04ba021c0d1000100ee50c8a13142e1e741e7402d836e424c1b5402b8002067417485610231008e0b68930803b1ca4000401b8b8e0ccc326400780061a448dc8632800b1cac000400384ce000600080030536001c00282bd0125001600180010416001c18182ad003a00ac14d82bf03921f941cf825f03360f6c153813104b2006c1f08681000a064422886d30ca6002c48188fd0ada231c41c8b69004600b438286750ce6322c0de83d7023e0b6a016c0010056000c1058007073e006c1f08303055a007414d82bf03921f940cd868103221b4c005800508a2096432989031072231c1ed856d004623f45b4824709ba019c15381f704da020432e86931ea207f4241811f1ab9006e0018092800f000c0cd800107b60a6c10582a705f6024c1f0802d0512095c00d82ff0076083426b86910b66050c48188fd12120cdc02488650fc2026c04a80430c56001c1098397031a206440e880f08c60dba003c043000600ec106820b00020bec016828903360a6c04983e10b660cdc04d81c9011e0f6c34889090fc2001c0158eeb0ac2040414580472092046a021c00105f6000c0cd83db01260f8401d820d0d22241c4608903087e22540038661041600b414482570556010c123821309220f4a021c003055600040c3803b041a066c04983e10036001c1ed802b1dd603cc12f893b1ba6141201dc727000d00b600180930096006e001819b00020f6c14d820b05f6107409840078006066c00083db0536082c0c8865312121f8417d838e8007001c00189f6800f000400d800700760bec0168043034e095c19691168087001c01d817f0002006c17d802d0226065c06c8043009601e2021c0ff20a500b6003800100360164015802d0d463bac097402d800e00b40d382570002006c041402d800e00ac20780d880432bdc0328278800f000400d805900560bec01680070076008402186a50d46015c02f88e70e86192c1af80890185017e1f083390056000417d8bb106f62fdc4e4808d1481015e19c8a6514ea28442999053088e0d4c12b825511ce050c5d983ff1329010e016803b000e0ce4000801b00b200ac17d874106e6239c5d8823b0da2010c1f085b306f6030452f4043805a000417d801b0e82239c5d8823b0da22ecc19c83730b4e008401d8007039a032453282fd14222a9c12b8035006e48b4303819505de488c9028656804300ec0168001003600ac17d804300421a8c5298a4107c207b42d989a9053e0d3a010c043005600ec003802d0672000400d805905f61d041b988e7176208ec368802107c216cc1bd8a5f11d204f2010c5a714ca008455385b3018d010e015800100363bac02c402194a628441ab8a28800f00b400380430076008417e804b86fe017a010c03b0086001c01683390002006c01582fb070a0dec010835f11ce10ea021c007005a0ce4000801b00b200ac01d80430d023bac65540438056000417d83730b66103c532400787c2001c02186a513b5010e015800100361a0402c40078076001c1f0802d0672000400d82fb0e820dcc47385a7176208ec368804b0192010c553404b80020bec00d8204800f0f84000801b00b2001c35280bb13b5001e1f0802b005a000400d805905f61d044738bb10916)) (q (ReplayFast.packedGroup 6 0x2ec446084c500360eaa030c0c10e7d017e2d6827680570004394802918c60cac015800500be0d440148c6302e60de439f88e71786019a02fc02906f212fa015c001000600a40088c59017a318c14381f307160f8403280eb001e035c168884b17ae438409d80b300561cfc47388e516f62ec40fa80231442018401b821d1222193436c8333160d00ae0008c5901ae2f5c059813b18c6003c87080bd03e60f8403287270e7e239c4728bb103ea017c0304029802200ac0148270816302c451640298056004401480b680f3159c34b886280532a840158028808b271c15c89fc807341944e4402b803a00ac0088079005600442758011055200ac0648449000a0b842f38cfb01b229d454c8a650da60f3c55381a108f6243a015c011005630a406c80010e520004001800f000a07cc170845114522a645328a53034a1b4c2a38bf901e609dc47383330b8a30d40ac402b81b2000400282e115421ca401581d901ea085c4738b7b03ce01148d78c1d00220aa41fd81e304522a9c01c847b0d9d03d6000810b183900ae0008003000a1ca414380c903e60e2c00880eb001e179c168884b01b20b84228835f0e7e239c5bd8023176230d40158a751532299452983af234e244458340f38e7e2eec04240318002058c23d85d30b9e00c426d402d88da00b2055c0ab000103a603f82b9034d03860d382bb0309012602480f081bb01fc167818481b7143415b8308818b065c15b81a6816f10dc51f40b5a09614cc18480b185962722053c9b3059a28d2051c9b5059a28da04dc197059601fa043c9d1059e26ca03cc9db059e26f2039c9ff057626aa010c9cf059e26c2008c01100e6006617d85310275004600e801101e22b244728079013601cc00c80110041006600180f103a201940a98087025e1a743a088ed11ca23c469e8be503ea1f8420781130a7a00640cb80a100fe13bc68388cf064e0c941ca84c10fae207c16f40a180020f8426e81e7188602f4644401998c60062043c0030002054c07883e103a20194216858f00fe0a5c7ba88e711da23944788b7b111634f40fa87e1081e044c26e82650032065c380838f072a4024192808701421184002817e814313742fd81db0c6a071c06d81aa810f0004395832c803300041f08c59003202f4358815680e7004406c407181d2024200cc0010f6e01ca008c0010e5200640088071000a0f8422887991be2020e31281b680e70b4c1bc8cb7076a3752038c011154d00b6515869d1469004600c8011005a114401d874111ce2ec418885b3000a012c057836a8097144c50a8a17115e287a023cb75014d00b6016801908a200ec3a088ef118223940fa88e717622dec008800506be03140238531009600dc10e83550292048c2cb404791ce2dec1af8038805b000400c8451013600ec3a088e717620044016817d00e2011c298872b0d1603f410e4047800a011a038c0010cee02dc5da8d0901b900b604d801908a200ec3a088e515ee239c5d88c35002201940f983fb000a00ac0238531006e3614016404781ea004201dc2e1005f00bc182403994ca069411f8a74806f16cc162401187c2004451482e1003211443a088e7176228fc6808a98805734bc01b402996820002008c3e105c20064228874111ca2bdc4738bb1186a026c00880290da2029c0428091064205442d3803902fa001401d8a2906622a6453281a514ea2844149802a80770004169867703f20a1403e81ae8073000400183e105c20064228874111ce2ec401486d1012202140a88c3503e61cac54c8a65034a0a4c0ac403780060244042815108a2285450b8a1f05260f8c0ac402980220f84170801908a21d044728af711ce2ec45bd8c35013600a4002802314522a6453281a514ea284448882930da6006c015c1050ce5004600083e105c20064228874111da21f44738bb10136004436883cb0122169c0028037007218040b1859f0056347c255403987c2032201bc00107c20b8436880910b4e00140428321079600cc06486010b3e02c4018c0b50b050046000809b07c20b8400c84510e8223b443e802900221cac06486010056167c2d38647153100b63238a0680571804023809b07c200ac0ec88590a561024016402b80020ba42b0819d1dc600aa008c00101360f84170801908a21d044738bb105ce001401880110b4e458c19080c90c02173c2e982630b0600e412781d503a6021c0228fd9229a0882008c03707c20324300859f0162004436440398002428c0318583049e074c0ff403180e2126c203401180e6004403182230cda236a008c07302520044335402d94a6276c0d28ef7137900a600082d3006200dc67d401980021ca401c809b00520f8400280190892157c4ab85b301de2eec1884019800a00b400c8df100520f8401c8323010606dc1ae85b300760daa016c0010072006419180290602028200cc02907c200e404d8019005a001407788e717620c442d9836b0abe27fc01dcf99142d00b60018001013600e4014801907c20c8c0a983010e82239c5d88005005a00ea00cc3e10836103c1fb8957030607c40c38f050c161b243ca849f003102866c4808280532a9c00280a1007203bc01480e10146112436985ea81c30014050803901de239c5d8832301c103be19187430e820c242af84290a6629aa051c6d1014200a401c809b11ca) (ReplayFast.packedGroup 6 0x1b6436d8a65147e0a04229403d803a004401b80ad0086008400183e1005618ac00d82fb01ae01141008a3f14ea25542c9853311ce10040798c3516f62ec41288321085a326c0be8aa7011e19dc01a809f0001008600e80210d2e0802010c021003a07cc1f0802b00360bec032803d008a080451f80b7142229d478d81b70a66239c47285c50b8e09ec61a8af70fa901160028096807b007401e4021806e004401f801d000600141f0802b00360bec281802101420d7c1be873f01ae239c5d880910b4e01dc5534037808a00dc015801b05f600140258209012a02440db890301b61752025c01b00220824025805386fe030a025c005008a00dc015801b05f629d41e78a5c808b00740b94037803a00da01ec3e124e500de3698a90805700740018561000a00ac01b803d008a012c02980e88097011401e8037000a006c17d895708a2016c04881b71206308c39f91a1056e012a02dc02b000a00f4001856100a716cc1798a64808b00f401b802b000a000c045842100a100f6015800500360bec01b803d012a05cc02281b6807b0014015803702e6014415a86d10006158400892730c1600f2028c62f0b66135c00d82fb0da61b6436d8941146a281c1ec90cf056e00e4473888b00cd00de00180110086026c013857300a500ae00185610152004400d8003006602941f082fb02e600ac05b81b68057000c1f0801b039a180400885610b4e00ac2388651095e236a019c6d1056a360402d4003803a030400280d100360bec05e80b3000600cc03c80cc8007032c00d81870b2e000c34a8ecd00a1000e00280c1006e02f4059835501a2006c17d8cdd11ce2394477827716f607d44608003140d03a600d82fb115603da06fc6d3178d035e3688035056902b61be80ac80cf006c17d80eb1d0e053402787ef11121fe43c980668197007400280c101a202f4059801b05f605cc39f89450066239c47288ef0b2e2ec444581f51182032a068c01b030e004468280508197006c17d801105fe16b41e288c50012032c32685fb09ba051440a8235035612243eb40c180360f8402840bd8036061c61e80508007000c18940b58006054a000c1dd000102c65ce8000815f07fc000400f801e0002056cf930001029e8c780008147310c00040a1835a000204fcf830001026e64280008113000c1a340879faa000203acbb5000101ce169800080e30a1400040678006027a02fc349000101660e7800080af0b9c000404985aa0002021c2d7000100fe17680008067112c10e8903184600fc3a0402d80061714079815102b213a494883e307ba13cc06f823113fa040c1bb402b8c02166a010c695189a160200dc0010e52004400d802900420362014c00105d20d241f08b9d06ea403c4ae8b3f050a0eb4056819303f5008654c80010036112400880c9052a199439582e114ca008410b88e7186a011c529844904ee171c0018b7b186a469c1f1838b00220bfc36980f31d4a03440ac40218002004400d82950cca04b200dc00100221cac1a4800f01ca006c078812f00420f841ba80290181008606c801b8002004439580e5001e0d241c5801b07c20dd401080298f6e08b2010c5b308a2004417f813b03961284030827711ce1b6436d8941000f2dec5d880068037000400780110e56039400d812d0b6609dc54c401b954e00445508001069200cc03a401180021ca401580110036008405382fb000a1a5c369802903b2028a015c021003600440cb82cd030900a600d802907c21764038402180021ca4000801b00520f8400880211156026c17d8005016216cc1888903184613245fc80b50086468416589c68043006c01483e1002200840628049005a0bec2f586d3000a00ac03891a112060adc611804b93fe2fe44fe40498022006c01080c500520f8417d80790bd61b4c00280711206308c39f80db12ae01165628a36807f131c03040218002006c014806500421cac2b5803f06be0bec10b88e503ea00ac08980a1021100ae00d82fb042e239c5d8845100520f84025831100560daa01fc0010052163c0848001003600a417d858f02e61cac1f0803f0e7e239c5d8831100e216cc317403f80420004395856b0052163c0ae402b98aa02ba010c01b00520f842258021000a12844738b7b1762015c02440218002006c225802907c2010c2c780b306021cfc4738bb100ae042200dc0010e5200a40158011003638641bc8bc3007e0044015801b010e037401483e100420be402f403f805200ac008801b1c320de45e180110056006c04380291c3203741f082a9004216b413b80b3042a0fac093401b80021ca400d40398e7e2eec326401b800200ac01483e10022006c14b80e918b2090c00280bd01ae055c19681130d6220cc477813b0e7d006e015802907c20044002801b0486022401c80450b66151c13b8e688037000400280eb0716016401f801a80b30004014800501d60e2c62c80d7016604ec00d84c911ce2ec402c402b803a00a41f080110056019c070800500e616cc84b80f504ee19f41a840f58022019c015909700520f84070800500e616cc10a827680cf00043948001001e001401483e100ce03c40bf812f0a62030626b813b0d42055a033c001001e03ac002838b005214c400dc45100520f8409d81cb068a00dc250806106aa09dc47388ef0db21b6c2cb89411492))) (q (q (ReplayFast.packedGroup 6 0x5fc2a5873f11de230447281f5000e0f840ab807b01aa16a474b8112800f0364000c003002200ac00083e1000a07640038df10026005c29882fb01c6020a00bc13b00c1001e001802b000a076400083e1007600dc012873f006228b449889ab14b60d5447388ed11ca0b342d68c35176234f45f28af7000e272474a83a4800f000c0ec80f3067a24c44d582cd07c2015419d87ef104e0c8400881f3000e033c02589fe800f004402281f300ca2cac13f89ff216623ec0aa400185c22a9c001802b000a07640248003005600140ec873f11ce2ec400080910b4e008a000c0070036000c002801700420bdc1cc801101ae04d4023837306420e246ee86c5044a01a400084db02ca08f2010c011000600ac0ec873f11ce2ec401080f301220c842d3802d00ee00446ee8107004e05f472c402d80d203b476f8db6804f00440018ddd020e00d423d84b3097207f4254840a80430044001802b03b2035c09a837d06320c8402380388037005c001802b000a076439f88e503ea239c5d8801b004e299200dc01100be000c0398e52802f00ac0088003000a076439f88e71762005c028802b00060764008803301ae00bc06f838d026a106c1908c250631005e15780c70da2006a003c003005600140ec873f11ce2ec401082b1078605440038017039a00b403288e5152637c407181f315ee30d452f85c5142228fc19d87d48043000c015800503b20124008802b000a000c0ec873f11ce2ec402680910b4e0082026c011005601140038003000a076439f88e71762005c0e6802d01c6035c09a804706e60c841c48ddd0632089403484db02f2098c23a847d015603ea023c5a700ee037a022c05903ca46d2016c1e70022000c05180a106fa236c0a085fd0d2641541088f510962319426d819f0439001e00b8003005600140ec873f11ce23940fa8bb100220e2c072800d000e2a9c013c01100060abc36880910b4e16f41fe80770c4e17e4864835b1be626c200bc1f3000600ac00281d90e7e239c5d88027002e0f0c5498be9000600ac00281d90e7e239c5d883c31be230d40238315009a00b452f40178006005c015800503b20114024c02514c9011601580110006076439f88e71762255c028802f8056000c0ec80110066035c06f820f026a185c1c68525064205e418c4017802e2a9a013c02b0022012405180a1004e236c21190d080572a840178aa107c200ac0018005006e0e640188095079100c631780250da600c201bc3e1000600dc298862f008900c600188b280570014015805707c2000c17d80bb0b6600940188350804b135c2d9801105fe1cfc00380391a6e239c19e833b004a2dec5d8888b0c660244249804f0fae222440a88e3051d00c600180310a96038c32389b280af004401b80e4808b0854030403787160f84001853102760854003402b953600ac2378005000601141a88a5d006e16cc02b40378e7e239c5d8803680af00442d385bd00ee2a1a022c02b08de0014001829114ba1d044738bb1008a00ac237800305221d044738bb1002249cc028c0910b4e031a022c5b3006f49cc0484031802201240138003042a1264086402b95360b840088003000a00ac1a880e50716001c06480770582098c0188b3700dd001e39f88e7176216cc003809080572a6c17080178022005c00280e5000649cc01585b3185206da015c0110006031c61485a7036d001e26b85b300220bfc39f80391a6e239c11a80250926001a00bc05700be009c053824106e2021c8d587e301a6005c25380c680470044010c0770191006e2d380908007000c00d801d0669006e00e80030042006c06282fb01e21d0447388ed11e22dec5f287e1004601fc015811301b20f84002817f065a0d9c834801b0006065c0e882fb00220bfc27790090111008e00d82fb00060084062874111ce2dec07881a7032e07440088023006e00ac08984dd02120364002817f065a0d9c046812f06c215fc7c884d48057006c00180110056042461e81870ac200f6305811112761e5201bc023007e006c17d8003004203143a088e716f6004436882b5005600dc0848005011a1b1c0bf832d01860da43648f51011e0c3c1018070806f00ac00882b50da202e4363402b80060362011c00307c20362010c0110006006c02980d8800700740118037000a000c010802b00360bec2af80790b6603bc5dd8090806f00740018037003600442248451011a49ca011c003006e006c00e80430892140c22840038042006c17d8023000a00f41e78a2d008a27fc15b81b70b72158c02a90cf11ce2ec4042833b0fae207c47887e1000618ac07584808097433c4738bb1010a0cec4728af7186a0adc03288fb051900f60228023004200ac00d82fb145e280452a82b70079011601180210056006c17d801100a6001453283cf14e900f62d981b6804700740108011005600dc3698023007a137436d86d900360bec9398941146a281c00282b7219e18bc02888e70b6614cc046888b00ce1d5201ec01d14d5008e01b80b5003a49ca010c02100461a9413440238042000c00283e1005618ac00d82fb01d600f4455811711ce23b44788b7b176234f43f08023008a06dc042815100960a4c6418a3e80970544516836506761722022c02b0006001400d82fb004200f408b88e716f6008c47887e1176222ac1f0862b01d6) (ReplayFast.packedGroup 5 0x52004c013105e0016000800303221b4c01d801307c2001c002820d0b66024448487e1120e230447e8865120a34f4481843f108a225426b82ff001e112415580090512002c14d807b04961c041238455003e08ac109838f098632cc78a84e104c20cec1dd400b801a001c009800f00be0dd46068ddd1b6e081a004c00d00020aac1f0840f1a0a091c0c38009023a02c2003c003000200340098191001e0ab4098800702fa1a2c00585310536340448487e112a60a24207807d2139002e001800104be0644155839d000a0832003c003000204c400981910da6003c22482ad0076001c298829b1a020ca448289091a7a1f843808953097a0a240058c6d0391002e0018001001a1cec298829b007615d402180c31306236c20c84bb08f20e4c3498c9f03020a740578114800f00040018007085a04c400983e103221b4c00782ad055624542d6890311fa225421f8865000a083426b80110512116c14d8017048e084c22a800b003e08ac65984e10431005e001800d0002004c0c886d307c20aac2d68131001e0ab448a88fd10ca0044144845b053611cc002820d09ae00ec20d818303e23c1423286c9076e0f2c24f85f900c624bc3ca824908060e6c0f5807102ce46c2008c001001a103c1858253017e1e240c3846500ea32640f8400f803a000c000800d00260f8401d81910022001410684d70b66003c12f839d03ae0a0c155852d007a091a007c001001a004c0088005041a0644007808c8023000c000800d0322004c1f08011007604c4002820d09ae16cc0488903118e2254422801704be1144073839d03ae0a0c75284fb055614b40ec8247036a023c2988111007e182c038830700ba0a8a00bc003001a0004009803b013a0a2435a89571b463b34123821300da003c14d80c3030e3f4c6c2816f03920aa4020857523e9003e00680010006004c01d809d12ae084c12383e10a62003c15585350391004e00080928023000c00086d3003a0642006c0010361002e0008289048e06441f082ab00160044006800f039100460018001048e0644369828907c20aac09d85ad001a04e40e48029074d003600189151b7e1132003c001054d000e0cd8001803a000c224800080070074003800108a2000c008808d1b46017c6ee8c0c800f00742138000800700740b98001803a001c00c8003000206140088013059a03740708197001a0422009c001000a05fc0038003030a152c39f88f10fc20f8407888e716f60f34008888b0036065c009862b002e074417f80210dae135402981a68043065c0e88089071d006e0588531181a04742fc806a802f135c2a580988027000c0008185000a)) (q (ReplayFast.packedGroup 1 0x3c0098007001224ec00186930d1610640be4003800600040c88013000a14c414d800f0012001c1bf824b078e0c841c083e11e0a07ac364831d0796) (ReplayFast.packedGroup 0 0x300020202001c01d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h23 h55 h56 h122
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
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
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z4067,Z979,Z979⟩,Z1742,Z2409⟩,⟨⟨(R u1 Z379 1),Z3661,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u122 Z1308 122),Z4138,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1901 u69 69),Z2580⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,Z1434,(R u122 Z2159 122),(R u56 (R Z2885 u24 24) 56)⟩,⟨⟨Z739,Z3984,Z739,Z739⟩,Z1576,Z2274,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3477,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1003,(R Z4084 u51 51),Z1003,Z1003⟩,Z1786,Z2429⟩,⟨⟨Z443,Z3719,Z443,Z443⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z4157 u51 51) u63 63),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2663⟩,⟨⟨Z599,Z3909,Z599,Z599⟩,Z1481,Z2214,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z789,Z4016,Z789,Z789⟩,Z1623,(R Z2326 u125 125),(R u56 Z3279 56)⟩⟩,⟨⟨⟨Z187,Z3572,Z187,Z187⟩,⟨(R u70 Z1095 70),Z4102,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1823,Z2464⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,Z1388,(R u56 Z2023 56),(R Z2695 u120 120)⟩,⟨⟨(R u6 Z635 6),Z3925,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1500,Z2234,(R Z3074 u58 58)⟩,⟨⟨Z858,Z4033,Z858,Z858⟩,(R u1 Z1650 1),Z2343,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3617,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u57 Z1231 57),Z4120,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1850,Z2541⟩,⟨⟨Z521,Z3840,Z521,Z521⟩,Z1409,(R u57 Z2080 57),(R Z2778 u53 53)⟩,⟨⟨(R u70 Z674 70),Z3950,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1522,Z2256,(R u57 Z3112 57)⟩,⟨⟨Z896,Z4050,Z896,Z896⟩,Z1705,Z2367,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z4071 u51 51),Z985,Z985⟩,Z1746,Z2413⟩,⟨⟨(R u65 Z399 65),Z3670,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1332,(R Z4142 u53 53),Z1332,Z1332⟩,(R u6 Z1915 6),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z562,Z3879,Z562,Z562⟩,(R (R Z1452 u21 21) u31 31),(R Z2165 u105 105),(R u57 Z2922 57)⟩,⟨⟨Z758,Z3992,Z758,Z758⟩,(R Z1585 u87 87),Z2297,Z3247⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3495,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1051 u69 69) u87 87),(R Z4089 u63 63),(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1797,Z2434⟩,⟨⟨Z451,Z3733,Z451,Z451⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R u70 Z1950 70),Z2667⟩,⟨⟨Z610,Z3913,Z610,Z610⟩,Z1485,(R Z2221 u123 123),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u1 Z802 1),Z4020,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1629,Z2330,Z3283⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3579,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,Z2473⟩,⟨⟨(R (R Z496 u3 3) u15 15),Z3780,(R (R Z496 u3 3) u15 15),(R (R Z496 u3 3) u15 15)⟩,Z1392,Z2038,(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R u6 Z647 6),(R Z3929 u53 53),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1508,Z2238,(R u122 Z3089 122)⟩,⟨⟨Z868,Z4037,Z868,Z868⟩,Z1661,Z2351,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3632,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1274,Z4124,Z1274,Z1274⟩,(R (R (R Z1875 u5 5) u39 39) u53 53),Z2551⟩,⟨⟨Z526,Z3860,Z526,Z526⟩,Z1413,Z2122,Z2787⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,Z1530,Z2260,Z3166⟩,⟨⟨Z939,Z4054,Z939,Z939⟩,Z1716,Z2372,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R Z4076 u63 63),Z992,Z992⟩,Z1773,Z2418⟩,⟨⟨Z424,Z3707,Z424,Z424⟩,⟨(R Z1346 u19 19),(R Z4147 u51 51),(R Z1346 u19 19),(R Z1346 u19 19)⟩,(R u6 Z1923 6),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z574,Z3900,Z574,Z574⟩,Z1457,Z2192,(R u57 Z2926 57)⟩,⟨⟨Z766,Z4000,Z766,Z766⟩,(R Z1610 u31 31),Z2302,(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3515,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1801,Z2446⟩,⟨⟨Z463,Z3746,Z463,Z463⟩,Z1379,(R u71 Z1991 71),Z2681⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1490,Z2225,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z830 65),Z4024,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1636,Z2334,Z3294⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3593,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1212 u87 87) u120 120),Z4111,(R (R Z1212 u87 87) u120 120),(R (R Z1212 u87 87) u120 120)⟩,Z1835,Z2482⟩,⟨⟨Z504,Z3823,Z504,Z504⟩,Z1396,(R Z2061 u120 120),Z2753⟩,⟨⟨(R u6 Z653 6),Z3935,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1512,Z2242,(R u122 Z3093 122)⟩,⟨⟨Z875,Z4041,Z875,Z875⟩,(R (R Z1687 u105 105) u113 113),Z2358,Z3321⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3644,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1281,Z4129,Z1281,Z1281⟩,Z1883,Z2560⟩,⟨⟨Z534,Z3864,Z534,Z534⟩,Z1418,Z2132,(R Z2800 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3966,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1561,Z2265,(R Z3179 u58 58)⟩,⟨⟨(R Z950 u87 87),(R Z4058 u53 53),(R Z950 u87 87),(R Z950 u87 87)⟩,Z1722,Z2378,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z4080,Z999,Z999⟩,Z1778,Z2422⟩,⟨⟨Z434,Z3713,Z434,Z434⟩,⟨Z1354,(R Z4152 u63 63),Z1354,Z1354⟩,(R u70 Z1935 70),(R u56 Z2659 56)⟩,⟨⟨Z578,Z3905,Z578,Z578⟩,(R (R Z1477 u89 89) u125 125),Z2196,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z777,Z4010,Z777,Z777⟩,Z1617,Z2317,(R u56 Z3275 56)⟩⟩,⟨⟨⟨Z161,Z3566,Z161,Z161⟩,⟨(R u70 Z1086 70),(R Z4097 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1815,Z2458⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,Z1384,(R u71 Z2002 71),Z2688⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1494,Z2229,Z3058⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,Z1640,Z2339,Z3302⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3613,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u57 Z1223 57),Z4115,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1846,Z2486⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,Z1405,(R u57 Z2072 57),(R u56 Z2767 56)⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1517,Z2252,Z3097⟩,⟨⟨Z886,Z4046,Z886,Z886⟩,Z1698,Z2362,Z3331⟩⟩,⟨⟨⟨Z368,Z3653,Z368,Z368⟩,⟨(R Z1292 u58 58),Z4133,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R Z2566 u58 58)⟩,⟨⟨Z552,Z3870,Z552,Z552⟩,Z1423,(R Z2141 u58 58),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z729 71),Z3976,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1567,Z2269,(R Z3183 u58 58)⟩,⟨⟨(R Z975 u19 19),Z4063,(R Z975 u19 19),(R Z975 u19 19)⟩,Z1730,Z2382,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z981,Z4068,Z981,Z981⟩,Z1743,Z2410⟩,⟨⟨(R u1 Z385 1),Z3663,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u122 Z1315 122),(R Z4139 u63 63),(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1905,(R u122 Z2581 122)⟩,⟨⟨Z558,Z3876,Z558,Z558⟩,(R (R Z1449 u21 21) u31 31),(R u122 Z2160 122),(R u57 Z2919 57)⟩,⟨⟨Z751,Z3986,Z751,Z751⟩,Z1579,Z2275,Z3198⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3479,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1037,(R Z4085 u53 53),Z1037,Z1037⟩,Z1789,Z2430⟩,⟨⟨Z446,Z3721,Z446,Z446⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4159 u53 53),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),(R u56 Z2664 56)⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3910,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1482,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z790,Z4017,Z790,Z790⟩,Z1626,(R (R Z2327 u105 105) u125 125),Z3280⟩⟩,⟨⟨⟨Z188,Z3574,Z188,Z188⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1824,Z2467⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,Z1389,(R u56 Z2025 56),(R Z2699 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1502,Z2235,(R Z3075 u58 58)⟩,⟨⟨Z860,Z4034,Z860,Z860⟩,(R u1 Z1653 1),Z2345,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3619,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u57 Z1232 57),Z4121,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1851,Z2545⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,Z1410,(R u57 Z2081 57),Z2784⟩,⟨⟨(R u70 Z676 70),Z3952,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1523,Z2257,(R u57 Z3124 57)⟩,⟨⟨Z926,Z4051,Z926,Z926⟩,Z1707,Z2368,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z4072 u53 53),Z986,Z986⟩,Z1748,Z2414⟩,⟨⟨(R u65 Z405 65),Z3672,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1343 u19 19) u31 31),Z4144,(R (R Z1343 u19 19) u31 31),(R (R Z1343 u19 19) u31 31)⟩,(R u6 Z1918 6),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z563,Z3881,Z563,Z563⟩,(R Z1453 u21 21),Z2170,(R u57 Z2923 57)⟩,⟨⟨(R (R Z760 u8 8) u15 15),Z3994,(R (R Z760 u8 8) u15 15),(R (R Z760 u8 8) u15 15)⟩,Z1587,Z2298,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1053 u69 69) u87 87),Z4090,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1798,Z2435⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,⟨Z1376,(R Z4166 u63 63),Z1376,Z1376⟩,(R u70 Z1951 70),Z2675⟩,⟨⟨Z612,Z3914,Z612,Z612⟩,Z1486,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z814 u19 19) u21 21),Z4021,(R (R Z814 u19 19) u21 21),(R (R Z814 u19 19) u21 21)⟩,Z1633,Z2331,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3582,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u70 Z1103 70),(R Z4107 u51 51),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1828,Z2475⟩,⟨⟨(R (R Z500 u3 3) u15 15),Z3782,(R (R Z500 u3 3) u15 15),(R (R Z500 u3 3) u15 15)⟩,Z1393,Z2042,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u6 Z648 6),(R Z3930 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1509,Z2239,(R u122 Z3090 122)⟩,⟨⟨Z870,Z4038,Z870,Z870⟩,(R u65 Z1670 65),Z2353,Z3318⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3635,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1275,Z4125,Z1275,Z1275⟩,Z1879,Z2553⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,Z1414,Z2126,Z2788⟩,⟨⟨(R u71 Z714 71),Z3960,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1531,Z2261,Z3168⟩,⟨⟨(R Z945 u87 87),Z4055,(R Z945 u87 87),(R Z945 u87 87)⟩,Z1718,Z2374,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z4077,Z995,Z995⟩,Z1774,Z2419⟩,⟨⟨Z425,Z3708,Z425,Z425⟩,⟨(R (R Z1347 u19 19) u31 31),(R Z4148 u53 53),(R (R Z1347 u19 19) u31 31),(R (R Z1347 u19 19) u31 31)⟩,(R u6 Z1924 6),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z575,Z3902,Z575,Z575⟩,Z1462,Z2193,(R u57 Z2927 57)⟩,⟨⟨Z771,Z4002,Z771,Z771⟩,(R (R Z1611 u24 24) u31 31),Z2304,(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1076 6),Z4094,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1804,Z2448⟩,⟨⟨Z468,Z3749,Z468,Z468⟩,Z1380,(R u71 Z1993 71),Z2682⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1491,Z2226,(R u57 Z3015 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4025,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1637,Z2335,Z3296⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3596,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1213 u87 87) u120 120),(R Z4112 u63 63),(R (R Z1213 u87 87) u120 120),(R (R Z1213 u87 87) u120 120)⟩,Z1837,Z2483⟩,⟨⟨Z506,Z3827,Z506,Z506⟩,Z1402,(R Z2063 u120 120),(R u56 Z2764 56)⟩,⟨⟨Z656,Z3936,Z656,Z656⟩,Z1513,Z2243,(R u122 Z3094 122)⟩,⟨⟨Z876,(R Z4042 u51 51),Z876,Z876⟩,Z1693,Z2359,Z3323⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3645,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1283,Z4130,Z1283,Z1283⟩,Z1884,(R Z2562 u58 58)⟩,⟨⟨Z537,Z3865,Z537,Z537⟩,Z1419,Z2135,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z723 71),(R Z3968 u51 51),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1563,Z2266,(R Z3180 u58 58)⟩,⟨⟨Z951,Z4060,Z951,Z951⟩,Z1724,Z2379,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1000,Z4081,Z1000,Z1000⟩,Z1780,Z2424⟩,⟨⟨Z437,Z3715,Z437,Z437⟩,⟨Z1356,(R (R Z4153 u51 51) u53 53),Z1356,Z1356⟩,(R u70 Z1938 70),(R u56 Z2660 56)⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,(R Z1478 u125 125),Z2201,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z781,Z4012,Z781,Z781⟩,Z1620,(R (R Z2323 u105 105) u125 125),Z3276⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3568,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R u70 Z1089 70),Z4099,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1817,Z2460⟩,⟨⟨Z473,Z3758,Z473,Z473⟩,Z1385,(R Z2005 u119 119),Z2689⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1496,Z2230,Z3059⟩,⟨⟨Z850,Z4030,Z850,Z850⟩,(R u1 Z1644 1),Z2340,Z3306⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3614,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1847,Z2487⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,Z1406,(R u57 Z2074 57),(R u56 Z2768 56)⟩,⟨⟨(R u70 Z668 70),Z3944,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1518,Z2253,Z3098⟩,⟨⟨Z892,(R Z4047 u63 63),Z892,Z892⟩,Z1699,Z2363,Z3333⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3654,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1293 u58 58),(R Z4134 u51 51),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R Z2567 u58 58)⟩,⟨⟨Z553,Z3871,Z553,Z553⟩,Z1426,(R Z2142 u58 58),(R u56 (R u55 Z2860 55) 56)⟩,⟨⟨(R u71 Z730 71),(R Z3978 u63 63),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1570,Z2270,(R Z3184 u58 58)⟩,⟨⟨(R (R Z976 u19 19) u24 24),Z4064,(R (R Z976 u19 19) u24 24),(R (R Z976 u19 19) u24 24)⟩,Z1731,Z2383,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,Z4069,Z983,Z983⟩,Z1744,Z2411⟩,⟨⟨Z391,Z3665,Z391,Z391⟩,⟨(R Z1316 u89 89),Z4140,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1909 6),(R Z2590 u113 113)⟩,⟨⟨Z559,Z3877,Z559,Z559⟩,(R (R Z1450 u21 21) u31 31),Z2161,(R u57 Z2920 57)⟩,⟨⟨Z752,Z3988,Z752,Z752⟩,(R Z1581 u87 87),Z2276,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3483,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1794,Z2431⟩,⟨⟨Z448,Z3722,Z448,Z448⟩,⟨(R Z1373 u123 123),(R Z4160 u53 53),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),(R u56 Z2665 56)⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3911,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1483,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,Z1627,(R (R Z2328 u105 105) u125 125),(R u56 Z3281 56)⟩⟩,⟨⟨⟨Z189,Z3575,Z189,Z189⟩,⟨(R u70 Z1099 70),Z4104,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1825,Z2470⟩,⟨⟨Z490,Z3776,Z490,Z490⟩,Z1390,(R u56 Z2028 56),Z2736⟩,⟨⟨(R u6 Z641 6),(R Z3927 u51 51),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1505,Z2236,(R Z3076 u58 58)⟩,⟨⟨Z863,Z4035,Z863,Z863⟩,(R u1 Z1656 1),Z2346,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3620,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u57 Z1234 57),(R Z4122 u63 63),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2547⟩,⟨⟨Z524,Z3858,Z524,Z524⟩,Z1411,(R u57 Z2083 57),Z2785⟩,⟨⟨(R u70 Z677 70),Z3954,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1528,Z2258,(R (R Z3129 u53 53) u63 63)⟩,⟨⟨Z928,Z4052,Z928,Z928⟩,Z1710,Z2369,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z987,Z4074,Z987,Z987⟩,(R (R (R Z1769 u3 3) u39 39) u51 51),Z2415⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3674,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R (R Z1344 u19 19) u31 31),Z4145,(R (R Z1344 u19 19) u31 31),(R (R Z1344 u19 19) u31 31)⟩,(R u6 Z1920 6),(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z564,Z3896,Z564,Z564⟩,(R (R Z1454 u21 21) u31 31),Z2188,(R u57 Z2924 57)⟩,⟨⟨(R (R Z761 u8 8) u15 15),Z3996,(R (R Z761 u8 8) u15 15),(R (R Z761 u8 8) u15 15)⟩,(R (R Z1608 u24 24) u31 31),Z2299,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1056 u69 69) u87 87),Z4091,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,Z1799,Z2437⟩,⟨⟨Z459,Z3737,Z459,Z459⟩,⟨Z1377,(R Z4167 u63 63),Z1377,Z1377⟩,Z1952,Z2676⟩,⟨⟨Z613,Z3915,Z613,Z613⟩,Z1487,Z2223,(R u122 Z2998 122)⟩,⟨⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1634,Z2332,Z3291⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3589,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1105,(R Z4108 u53 53),Z1105,Z1105⟩,Z1831,Z2478⟩,⟨⟨Z501,Z3783,Z501,Z501⟩,Z1394,Z2048,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3933,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1510,Z2240,(R u122 Z3091 122)⟩,⟨⟨Z872,Z4039,Z872,Z872⟩,(R u65 Z1673 65),Z2356,Z3319⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1277,(R Z4126 u51 51),Z1277,Z1277⟩,Z1880,Z2554⟩,⟨⟨Z528,Z3862,Z528,Z528⟩,Z1415,Z2128,Z2796⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1532,Z2262,Z3174⟩,⟨⟨(R Z947 u87 87),Z4056,(R Z947 u87 87),(R Z947 u87 87)⟩,Z1720,Z2376,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,Z4078,Z996,Z996⟩,Z1775,Z2420⟩,⟨⟨Z431,Z3710,Z431,Z431⟩,⟨(R (R Z1348 u19 19) u31 31),Z4150,(R (R Z1348 u19 19) u31 31),(R (R Z1348 u19 19) u31 31)⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,Z1468,Z2194,(R u57 Z2928 57)⟩,⟨⟨Z772,(R Z4004 u51 51),Z772,Z772⟩,(R (R Z1612 u24 24) u31 31),Z2306,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1077 6),Z4095,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1805,Z2450⟩,⟨⟨Z469,Z3750,Z469,Z469⟩,Z1381,(R u71 Z1997 71),Z2683⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,Z1492,Z2227,Z3052⟩,⟨⟨Z845,(R Z4026 u51 51),Z845,Z845⟩,Z1638,Z2336,Z3297⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3602,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1214 u87 87) u120 120),Z4113,(R (R Z1214 u87 87) u120 120),(R (R Z1214 u87 87) u120 120)⟩,Z1839,Z2484⟩,⟨⟨Z507,Z3828,Z507,Z507⟩,Z1403,(R u57 Z2067 57),(R u56 Z2765 56)⟩,⟨⟨(R u70 Z661 70),(R Z3937 u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1514,Z2250,Z3095⟩,⟨⟨Z882,(R Z4043 u53 53),Z882,Z882⟩,Z1695,Z2360,Z3325⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3651,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1286,(R Z4131 u63 63),Z1286,Z1286⟩,Z1886,(R Z2563 u58 58)⟩,⟨⟨Z550,Z3866,Z550,Z550⟩,Z1420,(R Z2138 u58 58),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z726 71),(R Z3970 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1564,Z2267,(R Z3181 u58 58)⟩,⟨⟨(R (R Z972 u19 19) u24 24),Z4061,(R (R Z972 u19 19) u24 24),(R (R Z972 u19 19) u24 24)⟩,Z1725,Z2380,Z3380⟩⟩⟩,⟨⟨⟨⟨Z35,Z3471,Z35,Z35⟩,⟨Z1001,Z4082,Z1001,Z1001⟩,Z1783,Z2425⟩,⟨⟨Z440,Z3716,Z440,Z440⟩,⟨Z1365,(R Z4155 u51 51),Z1365,Z1365⟩,(R u70 Z1940 70),Z2661⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),Z2203,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z784,(R Z4014 u63 63),Z784,Z784⟩,Z1621,(R Z2324 u105 105),Z3277⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3569,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u70 Z1091 70),Z4100,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1820,Z2461⟩,⟨⟨Z474,Z3759,Z474,Z474⟩,Z1386,Z2011,Z2693⟩,⟨⟨(R Z630 u69 69),Z3923,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1497,Z2231,Z3070⟩,⟨⟨Z854,(R Z4031 u63 63),Z854,Z854⟩,(R u1 Z1647 1),Z2341,Z3309⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3615,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u57 Z1226 57),(R Z4117 u51 51),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1848,(R u57 Z2496 57)⟩,⟨⟨Z516,Z3835,Z516,Z516⟩,Z1407,(R u57 Z2076 57),Z2770⟩,⟨⟨(R u70 Z670 70),Z3946,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1519,Z2254,(R Z3103 u123 123)⟩,⟨⟨Z894,Z4048,Z894,Z894⟩,Z1701,Z2365,Z3335⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3656,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1294 u58 58),(R Z4135 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R u122 Z2578 122)⟩,⟨⟨Z554,Z3873,Z554,Z554⟩,Z1427,(R Z2143 u58 58),(R u56 (R u55 Z2862 55) 56)⟩,⟨⟨(R u71 Z732 71),Z3980,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1572,Z2272,(R u122 Z3195 122)⟩,⟨⟨(R Z977 u24 24),Z4065,(R Z977 u24 24),(R Z977 u24 24)⟩,Z1733,(R (R (R Z2406 u15 15) u39 39) u63 63),Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3433,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z984,Z4070,Z984,Z984⟩,Z1745,Z2412⟩,⟨⟨(R u65 Z396 65),Z3668,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1322,(R Z4141 u51 51),Z1322,Z1322⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨Z560,Z3878,Z560,Z560⟩,(R Z1451 u31 31),(R u122 Z2163 122),(R u57 Z2921 57)⟩,⟨⟨Z755,Z3990,Z755,Z755⟩,(R Z1584 u87 87),Z2279,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3491,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,Z1795,Z2433⟩,⟨⟨Z450,Z3724,Z450,Z450⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R Z4161 u53 53) u63 63),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),(R u56 Z2666 56)⟩,⟨⟨Z609,Z3912,Z609,Z609⟩,Z1484,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u1 Z800 1),Z4019,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1628,Z2329,(R u56 Z3282 56)⟩⟩,⟨⟨⟨Z190,Z3578,Z190,Z190⟩,⟨(R u70 Z1100 70),Z4105,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2471⟩,⟨⟨(R (R Z495 u3 3) u15 15),Z3778,(R (R Z495 u3 3) u15 15),(R (R Z495 u3 3) u15 15)⟩,Z1391,(R (R Z2033 u8 8) u39 39),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R u6 Z644 6),(R Z3928 u51 51),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1506,Z2237,(R Z3078 u58 58)⟩,⟨⟨Z866,Z4036,Z866,Z866⟩,(R u1 Z1659 1),Z2348,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3623,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,(R (R Z1874 u5 5) u39 39),Z2548⟩,⟨⟨Z525,Z3859,Z525,Z525⟩,Z1412,Z2117,Z2786⟩,⟨⟨(R u70 Z679 70),Z3956,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1529,Z2259,Z3158⟩,⟨⟨Z933,Z4053,Z933,Z933⟩,Z1715,Z2371,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z4075,Z990,Z990⟩,(R (R (R Z1772 u3 3) u39 39) u51 51),Z2416⟩,⟨⟨Z421,Z3696,Z421,Z421⟩,⟨(R Z1345 u31 31),(R Z4146 u63 63),(R Z1345 u31 31),(R Z1345 u31 31)⟩,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z569,Z3898,Z569,Z569⟩,Z1456,Z2191,(R u57 Z2925 57)⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z3998,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,(R (R Z1609 u24 24) u31 31),Z2301,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3512,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4092,Z1057,Z1057⟩,Z1800,Z2444⟩,⟨⟨Z460,Z3739,Z460,Z460⟩,Z1378,(R u71 Z1988 71),Z2677⟩,⟨⟨Z616,Z3916,Z616,Z616⟩,Z1488,Z2224,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1635,Z2333,Z3293⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u8 8),Z3591,(R (R u6 (R Z264 u5 5) 6) u8 8),(R (R u6 (R Z264 u5 5) 6) u8 8)⟩,⟨Z1200,Z4110,Z1200,Z1200⟩,Z1833,Z2480⟩,⟨⟨Z503,Z3816,Z503,Z503⟩,Z1395,(R Z2060 u120 120),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3934,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1511,Z2241,(R u122 Z3092 122)⟩,⟨⟨Z873,Z4040,Z873,Z873⟩,(R u65 Z1679 65),Z2357,Z3320⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),Z3642,(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R u71 (R Z314 u69 69) 71) u87 87)⟩,⟨Z1280,(R Z4127 u53 53),Z1280,Z1280⟩,Z1881,Z2557⟩,⟨⟨Z533,Z3863,Z533,Z533⟩,Z1416,Z2130,Z2797⟩,⟨⟨(R u71 Z720 71),Z3964,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1533,Z2264,Z3178⟩,⟨⟨(R Z949 u87 87),(R Z4057 u51 51),(R Z949 u87 87),(R Z949 u87 87)⟩,Z1721,Z2377,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4079,Z998,Z998⟩,Z1777,Z2421⟩,⟨⟨Z433,Z3712,Z433,Z433⟩,⟨Z1353,Z4151,Z1353,Z1353⟩,Z1926,(R u56 Z2658 56)⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,(R (R Z1476 u89 89) u125 125),Z2195,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z775,(R Z4006 u53 53),Z775,Z775⟩,(R Z1613 u24 24),Z2311,Z3264⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨(R (R Z1079 u21 21) u24 24),(R Z4096 u51 51),(R (R Z1079 u21 21) u24 24),(R (R Z1079 u21 21) u24 24)⟩,Z1812,Z2456⟩,⟨⟨Z471,Z3756,Z471,Z471⟩,Z1382,(R u71 Z1999 71),Z2687⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,Z1493,Z2228,Z3057⟩,⟨⟨Z847,(R Z4027 u53 53),Z847,Z847⟩,Z1639,Z2337,Z3300⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3603,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u57 Z1220 57),Z4114,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1841,Z2485⟩,⟨⟨Z510,Z3829,Z510,Z510⟩,Z1404,(R u57 Z2070 57),(R u56 Z2766 56)⟩,⟨⟨(R u70 Z664 70),(R Z3938 u63 63),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1516,Z2251,Z3096⟩,⟨⟨Z884,Z4045,Z884,Z884⟩,Z1696,Z2361,Z3327⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3652,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1291 u58 58),Z4132,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R Z2565 u58 58)⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,Z1421,(R Z2140 u58 58),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1566,Z2268,Z3182⟩,⟨⟨(R (R Z973 u19 19) u24 24),(R Z4062 u63 63),(R (R Z973 u19 19) u24 24),(R (R Z973 u19 19) u24 24)⟩,Z1727,Z2381,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,Z1784,Z2427⟩,⟨⟨Z442,Z3718,Z442,Z442⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4156 u51 51),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2662⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,(R (R Z1480 u89 89) u125 125),Z2205,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z786,Z4015,Z786,Z786⟩,Z1622,(R (R Z2325 u105 105) u125 125),(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3570,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R u70 Z1093 70),(R Z4101 u63 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1821,Z2462⟩,⟨⟨Z477,Z3760,Z477,Z477⟩,Z1387,Z2022,(R Z2694 u120 120)⟩,⟨⟨Z633,Z3924,Z633,Z633⟩,Z1499,Z2233,(R Z3073 u58 58)⟩,⟨⟨Z856,Z4032,Z856,Z856⟩,(R u1 Z1649 1),Z2342,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3616,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u57 Z1229 57),(R Z4118 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1849,(R u57 Z2497 57)⟩,⟨⟨Z519,Z3837,Z519,Z519⟩,Z1408,(R u57 Z2078 57),Z2771⟩,⟨⟨(R u70 Z673 70),Z3948,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1520,Z2255,(R u57 Z3111 57)⟩,⟨⟨Z895,Z4049,Z895,Z895⟩,Z1704,Z2366,Z3337⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3658,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1295 u58 58),Z4137,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),Z2579⟩,⟨⟨Z555,Z3874,Z555,Z555⟩,Z1428,(R u122 Z2155 122),(R u56 Z2871 56)⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,Z1573,Z2273,(R u122 Z3196 122)⟩,⟨⟨Z978,Z4066,Z978,Z978⟩,Z1741,(R (R (R Z2408 u15 15) u39 39) u63 63),Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
