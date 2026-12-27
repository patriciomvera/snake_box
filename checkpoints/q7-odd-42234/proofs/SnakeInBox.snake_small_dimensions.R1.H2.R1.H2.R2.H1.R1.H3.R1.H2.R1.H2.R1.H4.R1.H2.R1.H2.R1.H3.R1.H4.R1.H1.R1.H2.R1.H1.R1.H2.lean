import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s1206618 : Store4 := (node (node (node (node (node (lf 548883) (lf 1515577) (lf 121510733455517) (lf 3277083)) (node (lf 119307817394325) (lf 9445602264933595545760) (lf 1612345847780524070) (lf 3539301)) (node (lf 1008911880453062808) (lf 129207314800843) (lf 909419) (lf 128654940913716)) (node (lf 12684992683) (lf 121510599237829) (lf 140754468831420) (lf 12684992683))) (node (node (lf 1679517) (lf 12416524441) (lf 778331) (lf 3522869)) (node (lf 1286173) (lf 55531042054213) (lf 16175145129) (lf 3391859)) (node (lf 125905424130211) (lf 15906513101) (lf 132507057660081) (lf 131954281152576)) (node (lf 11879702699) (lf 6510288981) (lf 8657838145) (lf 11879702699))) (node (node (lf 84672462880915) (lf 139100905971885) (lf 123710025113761) (lf 3375433)) (node (lf 14832345237) (lf 1026937276964864197) (lf 68727060930661) (lf 3383707)) (node (lf 385063) (lf 13893198023) (lf 811059) (lf 125358956118106)) (node (lf 132504104607919) (lf 14564270233) (lf 3187075) (lf 132504104607919))) (node (node (lf 954848893111279762) (lf 12886466718) (lf 7181459523) (lf 3473751)) (node (lf 12819095703) (lf 128107132035269) (lf 132507057823949) (lf 1376296)) (node (lf 8560118009301034123400) (lf 132506252353737) (lf 15638143161) (lf 8560118009301034123400)) (node (lf 93089501971846011145191444) (lf 53332555817045) (lf 3293453) (lf 93089501971846011145191444)))) (node (node (node (lf 1597603) (lf 4362543145) (lf 139103322218701) (lf 3375401)) (node (lf 6789122479188201341064) (lf 5033730115) (lf 7047258185) (lf 3457383)) (node (lf 11208532131) (lf 7315497035) (lf 132507192090799) (lf 1638472)) (node (lf 15906250925) (lf 120960776315028) (lf 8657952863) (lf 15906250925))) (node (node (lf 148439304618014) (lf 68723839311925) (lf 778271) (lf 3473719)) (node (lf 6241394717) (lf 125907571876035) (lf 1925227) (lf 3539315)) (node (lf 125905692598437) (lf 8707854109071898132676) (lf 9445818464107210014928) (lf 123158724870216)) (node (lf 12819226795) (lf 6510288921) (lf 70926084087873) (lf 12819226795))) (node (node (lf 46732801155093) (lf 1135012671898681500) (lf 8302034753247350751392) (lf 3178833)) (node (lf 6375612447) (lf 5302198343) (lf 68726792429613) (lf 3506559)) (node (lf 11678310562) (lf 16040714439) (lf 8389566549) (lf 131956428636256)) (node (lf 864788446912544936) (lf 104576584825608357357961290) (lf 3350935) (lf 864788446912544936))) (node (node (lf 2080579607) (lf 35738356260913) (lf 107598678076773038304280612) (lf 3391835)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 139104127590605) (lf 123156577386536)) (node (lf 129204227498147) (lf 696403) (lf 8389615707) (lf 129204227498147)) (node (lf 93091568025196665124454420) (lf 68725987057749) (lf 3244303) (lf 93091568025196665124454420)))) (node (node (node (lf 145140367032329) (lf 35737953542169) (lf 8265136760400524181660) (lf 3309867)) (node (lf 7969822190145161560200) (lf 13624713411) (lf 7047028777) (lf 3342701)) (node (lf 55528894275619) (lf 7315497029) (lf 131407344681134) (lf 1867876)) (node (lf 8707709976289488486564) (lf 6376071239) (lf 1720445433782452286) (lf 8707709976289488486564))) (node (node (lf 13825851550) (lf 68723570810909) (lf 1843297) (lf 3277117)) (node (lf 10805813403) (lf 117111747322053) (lf 130857723322570) (lf 3219847)) (node (lf 1026915284316102818) (lf 5302214727) (lf 9445818463007429755056) (lf 138551887888456)) (node (lf 16040583343) (lf 123709622493385) (lf 141304224686305) (lf 16040583343))) (node (node (lf 117108257235091) (lf 4362592303) (lf 9445746396616225063072) (lf 3391829)) (node (lf 6375858207) (lf 13826064583) (lf 132507057873101) (lf 1245208)) (node (lf 89464347826477860678582280) (lf 62127843418185) (lf 7852433461) (lf 138553766936676)) (node (lf 1080969475564863656) (lf 121510733373595) (lf 3514795) (lf 1080969475564863656))) (node (node (lf 253975) (lf 106115691421881) (lf 128108474179749) (lf 3408225)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 138549740404776)) (node (lf 128654538793122) (lf 745555) (lf 2072701) (lf 128654538793122)) (node (lf 103366442524820) (lf 68725718556749) (lf 3178773) (lf 103366442524820)))) (node (node (node (lf 13423149193) (lf 12416622761) (lf 6510338139) (lf 3391797)) (node (lf 120407060603027) (lf 46734143692867) (lf 132506789388457) (lf 3441009)) (node (lf 10773132750418941878306) (lf 14832738507) (lf 111225898279995991730552880) (lf 116561118134336)) (node (lf 7449485359) (lf 1540282755513466902) (lf 8658067553) (lf 7449485359))) (node (node (lf 82814444134824463330082835) (lf 106115557138589) (lf 123710025212121) (lf 3547567)) (node (lf 10805813397) (lf 954875284611965122) (lf 1941613) (lf 3441021)) (node (lf 2751782947) (lf 7449862223) (lf 1007715) (lf 128657088397396)) (node (lf 11215908654132681343016) (lf 14564368537) (lf 17248952513) (lf 11215908654132681343016))) (node (node (lf 99516339658901) (lf 4362592287) (lf 6778806307) (lf 3539285)) (node (lf 14966595743) (lf 48933166948361) (lf 130307900350637) (lf 123155503644696)) (node (lf 6789194545579406164104) (lf 132505178595529) (lf 1908921) (lf 6789194545579406164104)) (node (lf 417827) (lf 999920078253801626) (lf 3178765) (lf 417827))) (node (node (lf 18143619768341) (lf 106115557171361) (lf 129757741613220) (lf 3375461)) (node (lf 864779649745649816) (lf 12175328519692063703115) (lf 7584211051) (lf 116560312827956)) (node (lf 4094009381) (lf 46734814781461) (lf 114852675792889672658288700) (lf 4094009381)) (node (lf 1396149973103820838) (lf 139103322218715) (lf 3490073) (lf 1396149973103820838))))) (node (node (node (node (lf 141841429446674) (lf 4362543157) (lf 139103053766861) (lf 3522851)) (node (lf 101715094446217) (lf 9445602264933595480224) (lf 1612349146718060582) (lf 3359079)) (node (lf 2617548835) (lf 129207314768067) (lf 909391) (lf 131953475846196)) (node (lf 15906218155) (lf 119311307415701) (lf 140754468700348) (lf 15906218155))) (node (node (lf 1679533) (lf 864792845361676440) (lf 6376087631) (lf 3359031)) (node (lf 1946378261) (lf 55531042086981) (lf 132506789159081) (lf 3424627)) (node (lf 99517413499043) (lf 14832738501) (lf 141303419314385) (lf 138551351017536)) (node (lf 11879702695) (lf 5973385289) (lf 70926889525345) (lf 11879702695))) (node (node (lf 1220629) (lf 139100905971869) (lf 141302345490593) (lf 3490121)) (node (lf 14832607389) (lf 1630279) (lf 62129722662957) (lf 3408255)) (node (lf 96218610196643) (lf 14966972619) (lf 679987) (lf 128657491050586)) (node (lf 106114751766697) (lf 1008925627771322520) (lf 3195139) (lf 106114751766697))) (node (node (lf 954862087519248530) (lf 105565935485086) (lf 7181459491) (lf 3490135)) (node (lf 14966579351) (lf 114912455598217) (lf 132507057823917) (lf 109962437656616)) (node (lf 8560118009301034107016) (lf 1008921229322191048) (lf 140753059381432) (lf 8560118009301034107016)) (node (lf 93091568025198314593337380) (lf 51133398294605) (lf 3326221) (lf 93091568025198314593337380)))) (node (node (node (lf 13020446866) (lf 4362543129) (lf 139103322218653) (lf 3408169)) (node (lf 7969714099905612644488) (lf 6644359235) (lf 7047258153) (lf 3506535)) (node (lf 11476967587) (lf 5436448837) (lf 131957436268750) (lf 1736788)) (node (lf 12684992677) (lf 118761551593620) (lf 1720445434587889758) (lf 12684992677))) (node (node (lf 1433759) (lf 68723839311917) (lf 123710025195727) (lf 3506487)) (node (lf 4093878293) (lf 117111747289283) (lf 61030211084363) (lf 3252619)) (node (lf 125906229469349) (lf 5436465227) (lf 9445818464107210014896) (lf 125357748158536)) (node (lf 16040452267) (lf 5973286937) (lf 17249050865) (lf 16040452267))) (node (node (lf 46732801187861) (lf 1135012671898615964) (lf 9445746397716005191840) (lf 3260753)) (node (lf 4228112411) (lf 598087) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 26940786663461) (lf 16040845519) (lf 8389566517) (lf 138553498501216)) (node (lf 1080961229026328744) (lf 104576584825608357357961242) (lf 3416479) (lf 1080961229026328744))) (node (node (lf 2080579607) (lf 35738356162593) (lf 107598678058756990325784612) (lf 3440987)) (node (lf 53328528777241) (lf 7969930299079227113608) (lf 139104127590573) (lf 125355600674856)) (node (lf 129204361715875) (lf 6107603027) (lf 1007723) (lf 129204361715875)) (node (lf 93091568025198314593222676) (lf 53332555767837) (lf 3293455) (lf 93091568025198314593222676)))) (node (node (node (lf 110512261243017) (lf 31339638497305) (lf 9298167940976408625308) (lf 3178801)) (node (lf 1270031589472165906) (lf 13624729795) (lf 62129454227497) (lf 3285391)) (node (lf 55528357437477) (lf 7315628109) (lf 1974385) (lf 1917034)) (node (lf 1433647) (lf 5973270551) (lf 1720442135247568958) (lf 1433647))) (node (node (lf 1543675923) (lf 11658630518499183001628) (lf 53332690051153) (lf 3350935)) (node (lf 10537361557) (lf 125907840344261) (lf 130857723322538) (lf 3375485)) (node (lf 1026919682631049378) (lf 6375989323) (lf 1007733) (lf 119860995244116)) (node (lf 8781505959783715651750) (lf 15101272277) (lf 141304224686273) (lf 8781505959783715651750))) (node (node (lf 99516339626131) (lf 4362592287) (lf 827491) (lf 3424597)) (node (lf 10805829787) (lf 13826056386) (lf 132507057873069) (lf 109961363914776)) (node (lf 89464347826477860678565896) (lf 62128917192777) (lf 2105577) (lf 131957099724906)) (node (lf 434227) (lf 122060556427466) (lf 3547567) (lf 434227))) (node (node (lf 10604445847) (lf 106115691421857) (lf 129757943210180) (lf 3440993)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 9298226494919463764140) (lf 1474612)) (node (lf 3288703013) (lf 680003) (lf 70926889492573) (lf 3288703013)) (node (lf 101167217803412) (lf 68725718556701) (lf 3277077) (lf 101167217803412)))) (node (node (node (lf 630829) (lf 12416622745) (lf 794719) (lf 3424565)) (node (lf 120407194820755) (lf 55531042021443) (lf 15638241481) (lf 3457393)) (node (lf 10773348923201055662114) (lf 15906480331) (lf 132507192074417) (lf 123158187999296)) (node (lf 4228243495) (lf 1540279456575832086) (lf 8658067521) (lf 4228243495))) (node (node (lf 10134659219) (lf 139101174472885) (lf 123710025212065) (lf 3391811)) (node (lf 12684894365) (lf 1026932878649893058) (lf 62129722712165) (lf 3473789)) (node (lf 3154452519) (lf 14027448523) (lf 1007699) (lf 131955623329876)) (node (lf 11216124835161333678124) (lf 15101272265) (lf 17248821441) (lf 11216124835161333678124))) (node (node (lf 117108525703317) (lf 516143) (lf 876643) (lf 3359063)) (node (lf 10671579287) (lf 99135754527527676485877828) (lf 139104127639757) (lf 131951596797976)) (node (lf 8560118009301034123428) (lf 123709085556937) (lf 1777849) (lf 8560118009301034123428)) (node (lf 417811) (lf 120960977551514) (lf 3195149) (lf 417811))) (node (node (lf 84628054252196339615170568) (lf 106115557105825) (lf 7449894951) (lf 3391845)) (node (lf 1008894837821505688) (lf 120410416455883) (lf 7584211051) (lf 119858847760436)) (node (lf 7315365933) (lf 102762974726248130400632900) (lf 141304224653533) (lf 7315365933)) (node (lf 1396149973103820822) (lf 123709890977949) (lf 3522841) (lf 1396149973103820822))))) (node (node (node (node (lf 1335443) (lf 3825639465) (lf 139103053766813) (lf 3227941)) (node (lf 119309428007061) (lf 9445602264933327044768) (lf 1908841) (lf 3408231)) (node (lf 3422871587) (lf 981897982156300482) (lf 909359) (lf 138550545711156)) (node (lf 11879686309) (lf 121510330671253) (lf 139104060407996) (lf 11879686309))) (node (node (lf 13691617436) (lf 1548349) (lf 6376087583) (lf 3408183)) (node (lf 4093878299) (lf 11953940561512800755778) (lf 15638012073) (lf 3473779)) (node (lf 125906229436579) (lf 15906480325) (lf 132506789224625) (lf 116561655005256)) (node (lf 12819243183) (lf 5973385241) (lf 70926889525313) (lf 12819243183))) (node (node (lf 46732801122323) (lf 864795044384964764) (lf 123709622460577) (lf 3162443)) (node (lf 2214846491) (lf 4899528771) (lf 68727060930605) (lf 3441023)) (node (lf 11275657378) (lf 16040714443) (lf 13651140117477859147826) (lf 125359358771296)) (node (lf 132504104607917) (lf 1794139) (lf 3219847) (lf 132504104607917))) (node (node (lf 1237015) (lf 12819218590) (lf 59930162520133) (lf 3539287)) (node (lf 14966841503) (lf 128107668906181) (lf 139104396091597) (lf 116559507521576)) (node (lf 1342130966160048171) (lf 1080978823360118984) (lf 1024123) (lf 1342130966160048171)) (node (lf 93091568025198314593337364) (lf 68725718605909) (lf 3162383) (lf 93091568025198314593337364)))) (node (node (node (lf 1122313) (lf 3825541145) (lf 139103053717709) (lf 3457321)) (node (lf 7969822186296669536392) (lf 97322144410151951708749891) (lf 7584161865) (lf 3539303)) (node (lf 93469629776035) (lf 6241787981) (lf 131957436268718) (lf 1785946)) (node (lf 15906218149) (lf 120960574849172) (lf 1720445434587889726) (lf 15906218149))) (node (node (lf 1695903) (lf 68723839311901) (lf 123710025195679) (lf 3522871)) (node (lf 6241361941) (lf 125907840311491) (lf 59930565173323) (lf 3449251)) (node (lf 125906229502117) (lf 6376005711) (lf 9445818464107209818288) (lf 128656283091016)) (node (lf 12819226791) (lf 53332287332425) (lf 17249050849) (lf 12819226791))) (node (node (lf 10182836931263069331474) (lf 1135011022027194524) (lf 9445746397716005126304) (lf 3342673)) (node (lf 4228112407) (lf 581699) (lf 132507057873125) (lf 92369177608216)) (node (lf 89464347826477860678582308) (lf 1712209) (lf 7852564565) (lf 128658162139236)) (node (lf 1080969475564880044) (lf 104576584816600607743361050) (lf 3449251) (lf 1080969475564880044))) (node (node (lf 204823) (lf 96718788228421268288241712) (lf 130307766132933) (lf 3318163)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 9298240007368016167116) (lf 128654135607336)) (node (lf 95669055742114) (lf 5704933443) (lf 1007707) (lf 95669055742114)) (node (lf 103915996881045) (lf 68725987057741) (lf 3326223) (lf 103915996881045)))) (node (node (node (lf 11275534473) (lf 12953526453) (lf 1826911) (lf 3211569)) (node (lf 1270064574955225115) (lf 111063963566275) (lf 57731139051561) (lf 3375473)) (node (lf 55528894308389) (lf 14027432139) (lf 111225898279995991999184976) (lf 1966192)) (node (lf 3288719399) (lf 6376022087) (lf 2105473) (lf 3288719399))) (node (node (lf 1812111379) (lf 11658900736126696652828) (lf 106390194929471084095537232) (lf 3440961)) (node (lf 12684861595) (lf 125908377215173) (lf 129758144315562) (lf 3391869)) (node (lf 1368103) (lf 6375989319) (lf 958563) (lf 123159530176596)) (node (lf 1450033) (lf 14564368585) (lf 141304224555201) (lf 1450033))) (node (node (lf 117108525670547) (lf 532543) (lf 7181475939) (lf 3473749)) (node (lf 10805829783) (lf 44535120453701) (lf 139104127639781) (lf 116558433779736)) (node (lf 97318121808009) (lf 12396644407632502292552) (lf 2105561) (lf 138554169589866)) (node (lf 3557187619) (lf 999920078253801626) (lf 3383707) (lf 3557187619))) (node (node (lf 10604437650) (lf 141300197744829) (lf 129757943210148) (lf 3490145)) (node (lf 123708011454621) (lf 12175256455500821782594) (lf 9298240007367613317292) (lf 105565196386356)) (node (lf 4094042157) (lf 679955) (lf 114852675792889672658419804) (lf 4094042157)) (node (lf 103366241058964) (lf 123709890978005) (lf 3375385) (lf 103366241058964)))) (node (node (node (lf 147339658756124) (lf 12953526441) (lf 6510338079) (lf 3473717)) (node (lf 86871888846994) (lf 46734412161093) (lf 15638241449) (lf 3482023)) (node (lf 95119098552483) (lf 14027432133) (lf 141303419347177) (lf 125357211287616)) (node (lf 7449468967) (lf 1540282755513368598) (lf 8657969249) (lf 7449468967))) (node (node (lf 10403094675) (lf 139101174472877) (lf 123710025179345) (lf 3178821)) (node (lf 14832378013) (lf 1026937276696404162) (lf 68727060930667) (lf 3506557)) (node (lf 335911) (lf 14966989007) (lf 1007667) (lf 138552693194836)) (node (lf 97318524526761) (lf 123709622395033) (lf 1157563658807279808) (lf 97318524526761))) (node (node (lf 117110136316053) (lf 516127) (lf 811075) (lf 3408215)) (node (lf 12819095707) (lf 99135754527523827993837576) (lf 139104127639725) (lf 138548666662936)) (node (lf 8560081976655523119240) (lf 132505178579145) (lf 17248887001) (lf 8560081976655523119240)) (node (lf 1482805) (lf 122060489179290) (lf 3244301) (lf 1482805))) (node (node (lf 84628054252200188107210760) (lf 7121298999747529801888) (lf 1612349146718289990) (lf 3424613)) (node (lf 1008911880453079196) (lf 129207314784459) (lf 925807) (lf 123157382692916)) (node (lf 11879686315) (lf 102762974726248130400632852) (lf 141304224522429) (lf 11879686315)) (node (lf 1396146674166186006) (lf 121510733455565) (lf 3162395) (lf 1396146674166186006))))) (node (node (node (node (lf 1597587) (lf 3825639449) (lf 139103322218709) (lf 3309861)) (node (lf 101715631349897) (lf 9445602263833815416992) (lf 7584161893) (lf 3424615)) (node (lf 87650737709102135901454371) (lf 1053955576194228418) (lf 132507192090831) (lf 1572928)) (node (lf 12685025453) (lf 120960776315076) (lf 1153060608667254972) (lf 12685025453))) (node (node (lf 647199) (lf 35738221977645) (lf 778319) (lf 3424567)) (node (lf 4093911069) (lf 117111478853827) (lf 1080992018976014504) (lf 3506547)) (node (lf 99517413531813) (lf 15906611405) (lf 141303419117745) (lf 119860189937736)) (node (lf 16040468655) (lf 6510288969) (lf 70926889394241) (lf 16040468655))) (node (node (lf 46731190542357) (lf 1135012671898681516) (lf 9445746397716005191888) (lf 3342667)) (node (lf 4228128799) (lf 4899528771) (lf 68726792429645) (lf 3473791)) (node (lf 11678318759) (lf 14966972615) (lf 8389566565) (lf 128657893703776)) (node (lf 132504104607913) (lf 52233044189211) (lf 3227907) (lf 132504104607913))) (node (node (lf 1677910035) (lf 1581121) (lf 107598678076773038304280644) (lf 3359067)) (node (lf 53328528793625) (lf 128107668971721) (lf 139104396091565) (lf 119858042454056)) (node (lf 129204361732267) (lf 1080987069898670284) (lf 8389615723) (lf 129204361732267)) (node (lf 93091568007182266614972436) (lf 51133398294557) (lf 3211535) (lf 93091568007182266614972436)))) (node (node (node (lf 40134926082057) (lf 35737953542185) (lf 139103053717661) (lf 3522857)) (node (lf 7969822190145161576584) (lf 13356277955) (lf 7584161833) (lf 3391851)) (node (lf 1351717) (lf 6241755205) (lf 131957436039342) (lf 1835104)) (node (lf 15906349229) (lf 5973368903) (lf 1720445434587758654) (lf 15906349229))) (node (node (lf 1695919) (lf 68723570810925) (lf 123160269275294) (lf 3178813)) (node (lf 6241624093) (lf 125908377182403) (lf 109412288176133265261609034) (lf 3187075)) (node (lf 810742502202319010) (lf 7449747535) (lf 9445818464106941382832) (lf 131954818023496)) (node (lf 16040452263) (lf 53332287332377) (lf 17249050817) (lf 16040452263))) (node (node (lf 99516071190675) (lf 1564735) (lf 9445746397715736690848) (lf 3375445)) (node (lf 6375596055) (lf 647239) (lf 139104396091627) (lf 98966247473176)) (node (lf 89464347826474012186542088) (lf 53331750395977) (lf 7852564533) (lf 131956697071716)) (node (lf 1080969475564880040) (lf 122610379350219) (lf 3482023) (lf 1080969475564880040))) (node (node (lf 188435) (lf 96718788228421268288241696) (lf 130307766132901) (lf 3375457)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 9298240007368016167084) (lf 131952670539816)) (node (lf 128654404575394) (lf 5704933395) (lf 8255266907) (lf 128654404575394)) (node (lf 103366442524836) (lf 68725987057693) (lf 3522835) (lf 103366442524836)))) (node (node (node (lf 13423018121) (lf 101716973658265) (lf 6510338139) (lf 3375413)) (node (lf 120407194837147) (lf 1613893) (lf 16175145189) (lf 3408241)) (node (lf 55528894341157) (lf 13758980293) (lf 111225898279995991999184944) (lf 2064508)) (node (lf 4228259887) (lf 1540282755513466950) (lf 8658067569) (lf 4228259887))) (node (node (lf 3422724115) (lf 106115557138605) (lf 106390194929471084095537184) (lf 3522881)) (node (lf 14832345243) (lf 125908377247941) (lf 130857655943338) (lf 3416479)) (node (lf 2751782947) (lf 7449731143) (lf 958515) (lf 125358553464916)) (node (lf 62126769446953) (lf 119311307448473) (lf 17248952545) (lf 62126769446953))) (node (node (lf 117110136283283) (lf 4362592303) (lf 6778806339) (lf 3490133)) (node (lf 12819112095) (lf 40136939708425) (lf 130307900350669) (lf 119856968712216)) (node (lf 101716705222793) (lf 12396716465226540220488) (lf 1908953) (lf 138554572243056)) (node (lf 3557187603) (lf 122060556427418) (lf 3178761) (lf 3557187603))) (node (node (lf 1253401) (lf 106115557171377) (lf 127558718357668) (lf 3514795)) (node (lf 123708011454617) (lf 12175328513094859710530) (lf 1957999) (lf 109963242962996)) (node (lf 7315267629) (lf 1744981) (lf 114852675792889672658419772) (lf 7315267629)) (node (lf 846777897163456660) (lf 123709890977997) (lf 3408153) (lf 846777897163456660)))) (node (node (node (lf 1417373) (lf 12953526425) (lf 6510338079) (lf 3506485)) (node (lf 119857371906203) (lf 55530505183301) (lf 16175145161) (lf 3359091)) (node (lf 99517145063587) (lf 14832771277) (lf 132507057856721) (lf 128655746220096)) (node (lf 7449600047) (lf 1777753) (lf 8657969217) (lf 7449600047))) (node (node (lf 10403111059) (lf 139101174472861) (lf 123710025179297) (lf 3342661)) (node (lf 12684861589) (lf 1026937276964839618) (lf 68726792478821) (lf 3359103)) (node (lf 319523) (lf 16040730831) (lf 811091) (lf 123159932829786)) (node (lf 106114751783085) (lf 15101272217) (lf 3162371) (lf 106114751783085))) (node (node (lf 117110136348821) (lf 12886466734) (lf 811043) (lf 3424599)) (node (lf 14966579355) (lf 119311039013061) (lf 139104396091621) (lf 98967321215016)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 17248886969) (lf 8560118005452542083208)) (node (lf 33538661834773) (lf 1810525) (lf 3260685) (lf 33538661834773))) (node (node (lf 101715094462601) (lf 9445602264933595545776) (lf 1612349146718289958) (lf 3457381)) (node (lf 1008911880453079192) (lf 120410416439491) (lf 7584211023) (lf 125356405981236)) (node (lf 11611234469) (lf 102762974708232082422267924) (lf 140754468831452) (lf 11611234469)) (node (lf 1396149973103722518) (lf 139103053766869) (lf 3244315) (lf 1396149973103722518))))))
set_option maxRecDepth 524288 in
private def p1206618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1952402c45310a51fa624487e88fbf153440245b38b661f7a1f7c54b07dd188e2a3862290f7088443d4867890e219a439c22110e51e162b28784895f159c257487582fe21d2183c317060d226e0be81cc91330c041e9489786960cf429748958a560cfc298489385aa145230dc6ad0c351a3e35b868e912302c4140488f88362202446c4d709620c5c239488b89a2134c01245e58bca00a21f7c3ef046215e2444c25d083e163a2f0c01d0cda1782443c567097a15da442c52b064214ba413c59706a6209c3fa488381b20a12440c1d300da081c0fe8809073921fe2b285768b87170c00145c5803a171430a487d8a86196a43dc4a510f30f042b14877807a02cc0314875821604ca35fc6bf0a2d21ce00983c1011d21c63ca865a90df04fc22f847e90db14042c5486981a602c407d482590d211f2341c8250d0521ae1b8873290d314fc1cd47bb8a2e15dc35a869689df0acc23944e389c61eea276c4ed004613ba433c45309fa11fa400c493100120ae1ff858304c30f5c1e9818f016a1e0c012425f84c200ac12f40a78d7219cc1f78579014e10da34ec25d0852163a344c06d07560e6a343c4830d0e1a24356869d0d8a18a4415858c90cb103c206802490c71024205802490c30084011824490bf0e843fe485d83e607bc05f806090b70c841b148598b4e20ea3f4c4530fd11a8635085448fff125c38843ad875a0dac3ff4857816a009242ac5510a9e1cda2b7c2a10ade119c3bc86a48d5f02d41ed45e58d5e1792183c291060d214e23e867108cd214605f87a8900f151440383968cab0dec32a846a909f21041cb484d83a61dda425c567097e15d23fac5650fe921262b285748ca71ab4329467d8d5a19f2423c8470d8d20a62b284c10f6620a42ba462d8c7218b2423c77d08f921162b5858c90870e5c23e88418efa198241fc4870f6620342c7483d901a162a41dc2290a9615e234dc69d0d351e6618284b48caf195c3cc81e4906b12ec41a483989fa0b2c3e0858a906f01b4105865b04aa20240fd483588aa11a2419c54103f120c60fd878103f117a62f480288f571eac21b46758cee19d2417c0ed0cb610dc416c7bf0cdd20ae29e81f890531e4c35948278a2a1afe35f88258d821a52411c50f0961208602e8090903f1f242bc481d8f92162a40dc043052e0e2a3fdc56b0ff520660a58516902f01240f34815827a11fa409c3ad06a610d22e5c13d0a8a11fc2e586a0902307e4407c6c50c4f1ab4313480d8d8a202e35686868a6f153408a81e30a6e1e3a404c6630cee18aa403c65d0d6e1a82402c36905960a841cb877306f5200e2a887ec8cb701b41cc45d58c9e01b42ea865b073120060db85168fff0a841bd47fd86d20dea3fdc4fb0b151f1e2d087c68ff30da41be463787f2160a2e9c5d30c6d1fde280847c8feb106c2c545cd8b9a19f23f9c3530a291fc6280847e8d630a7c2334623897e15da2fac6230d8217d216bc39b05ae01ea2e1c6b10b851dae3b580288fdf01b40fe460d809218322ecc5d900391fb61b485c180920df22dfc5c10b7d1fae16583968fd30a84233865506f51916357864484930a4418b82be848f092400f82468f4b16cc3f3879f09ca1e923f3c5830b02103c3d4479f847e1e7a3f2c7e5081213a42bf47e58f4e15fc2c0840b0f3d13ce1938025081613ca3f1c32305711f8619182be8fbb1f6427484eb0fb91f7e3ec84e709ca1f763b780250fb708fc2c147d98afe160411e876e8faf122424586e28edf10143b747d5868a0cec29743bd877a113a3e9c56d0f891f4629881a70a511f3e25c84728f9b062c01247cb8cf213f42ea86bf0b251f260f586b28f8f106c3e2c2550b1d1f0e20d87af0f831e541cb465f8d5a197a3dfc6c10cb519c63c98678893304ac24c84748bdb090c12085ec865f0b2c23e432d865a0cba2f6c4e50049172601485c90bd9194632886b70ce11ef6281858a8f77138401247b98476160a307c5d30c1d1ede0f586788f6b19fc3c747a989ca1ea23d9c4fd08a611f23d8c45309011ebe20d858e8f5b162c3d5c1eb0cdd1dc60d680308c5f1dc435f432f865e162a11ac62f0469186635b86188cf71adc33d47a989ce00922fcc6770bf117f635785fc8673163c19c858c8c1b0da41bf45cf8b9e18323d3c4eb00491e96206857e8d6b1adc35a45cb8b961a123d1c3f507ad179e2f38505005118862e986208f4308740e381608f3f08f401245d18ba2195a33fc37f0cab19fc34e86548f3b079c3cdc6570f3319dc30f461d8d6e194229bc7790c3907ae36086be83c3078429b81ea8c871744321479789aa16023cac65f0d5a1b123c9c6c10d051e4619180248f1f1534150846a8f1b114c234478b846e00922b7c56f06d615123c1c3190f051e2623b8475064a138c012478788ee11d419282b8895f115425f84ae8f0b152c114859b0aed1e0e18d857e8f0301c4037877a8eff18a43bec69d0d111dee09f81410ebf1d7c00147798b9e19fa3bbc06d03f51dd609e81f88ee7196c3b8c5d50c9d1d9600181170ec91dbe20180248edb12cc25b818f063600923b5c5e70bb700742e2c5c50bb516fe2df80028ed30c0c25a476780061d9600e85bf0d5e17623b1c6c10c45136e26e84db00491d8611485768ebf00a42e186b10bcd1d762f380288b9b173435c475b852212c23acc05d0715) (ReplayFast.packedGroup 6 0x1ec2fa81fc91df04f4440c2cb11011e6e2dc849f0ac5097608a84950f35033e12e81fb019e163a262c22f098901a612e806903f523b6229880691d707cc13881f485eb0a2417a48dd8c5a07f2318c071073108ce2e3863104650c3627c845b0b950c2e185830d0ff9229e12a81f888cb1ad42ba861d0cc611941bd48938aca20ea22bc45708b216fa3cdc2a10aa21e3c0f3853f0f3517ee165845b0bf520b61d2883690270da43f5882d1025214e1d080ed0fda1946328843680d7120403588a690330a8c14d87668ee70e841b4865b0ee617023c8c45b10851d961a183da8ec3063442945fb89f211f226cc4d909ae00922e7c05d03e109ae2a5876082a30e6c420848080fb04f403682cb0922003c34486610cca173c2fd862d02a201f413581fe8ebf127c179469f859a0b3c3af46978482090c01246578b0215fc12082430f2119262c0857f08ea030c3e6461586d20e94024865706fd181e14782d28bc30d842284577825611d2249c49308aa13ec2338433900219ec34b43558a82078a1a8c0d901f10cb646e8466853f136426b81ef03e602fc01241b9863200920cdc1110ec9065e2a3822f099215da0cac45903aa198a068c5970aca13042a38453090e13f40ca858d0b1603440cb819b08fa201434f868510160c3c33d86b50d321e342bb8515015e05e42ec832d0bc9066e2cb84fd0aca06542c681970b16121c22984c10a8e066c34c86970cfa1ad43c684670aea15dc18780af02f20b520cdc5650b2e13f40ca858b066a066c2c6819701a2121c22984c10a8e14542f286490372119c3bc86bb0aea0c34219835483730cd4185841b06a9065627e848708a6165c2b284c10a8e1b1436186c70cfa202c35a869b0f1a119c43388190aea15dc28b817902060c3c0ca80af0bb6178430a860703721e1408c419b89fa121c22985970aca13042a3819b0b161b14363867d0d36224c233419b833613f424384530b2e159426085470d321a5c34a867d0d6a07ac3c684670aea15dc2c68179053e02bc0cb82d58bb623aa0cdc4fd090e114c2cb85650982151c28a851706a20b5423386790ef207ac35d858d0aea15dc0cb88eb015e05d42ed419789fa121c2cb84c10336065c43386830a2d23ae19a80d10eb923a60fd819b03f90b161b982c50735108e21187bc91cf0dac1e548e5838a14b2471c5d10bdd23861fa8388906b124c41a48d59016197c1d588d4906b045441a479b8f360dfa3edc4fd0b1519de2dd867708161f6a11ec829081608f246fc04306fd23763bc85de91b704540a747a789d21e9a11ec829105608f443148d988b6198a326c01d0c99235e25d846691ab0b2c469c47d0a7e0e5a262c4c50aed206643384c110321e3203cc6c50d92194c32f86750ff201e4454413988be04e423f48d185220c5c15d48c991920b6a465c2c51195233e1ff8388919b186c0f2484788ea11e424d82b88593140c16488470f79232e1b9839691931efc32048c786d20e5a460c8c107a523162668472918704bc25a48c181be0f6a45fc4d50b0922f618985da87db1df424141138992044a03cc079086d0d3e1f6834e91770ad41c348b986de01141be48b78efa177a3e0c4270f821ef245ac2a30ed522ce2c1858109d61dba458c41b115122be14b8476915b22b426d87d8833b06640ce814c915b10143ed48ab82d212ca454c369073109862c182610afd20ae26d85808d5f0ffc2c1857f031e20ac35784d509d2009405a80bf07b60e341a183068d5f0ffc2c1857f031e20ac35780bf004a1e0c1ed803d0f651abe0c783ff07120e341da83250576009414886ae86f3079c29f837908d51e76024879d0b810db61b6836f0b7d17061d785c0903719ec30c846b1036079a453c13b02721d7a1a7c34f0869229609e87de914719142ec428b87420da436286c90ca6197c14585ea8f5b13f43d688129143228439a83a30e5122861d083a70e49227e3ca858a913b0b2c421489b843e158a31ec45b0a02198c361858a8b8b17140dd440f9052103c20684db0f3e1602145c675072e10d4145837d06f6011416a830b0c7920a62bf8583047e136a31ec2a50c7a117c2df47f58cc61b0a3f8c783052a0c94191857e8fd315b4386473f8836108439f4347867a0d1c17847e580da0e7225bc88b0961060e0178343096e060c0b647df88b61fc23d9c0df01391b0622984bf08cd1ade3e287068d531aa43a984bf0e9d1ab61a5850f0d5700ac21746a9897a13043a641cb871603041c3417d839606240be84b28d4b001435246a780420272097c10b025d1a9602b86a383e607c40c581308d430c0c14a41838962060c25b412f82fe04ba089c1130f191a7e2cb88288adf15342b746938a9a1fa233bc5b50fc919b61d187de8cd316643fa4667890e1eca311c5670c4518ce0d0889a803b18cc00e40298cda00a22e3c6930b8d192e349864a80071aac00146058d5618122f5c6ad0bd5198e35b86a0851b1adc146463b8d6e19a22f1c6c10bc518e63608666820f18e408340398c7200e22fdc6390bf5180e33b86628a8b1aa42a245ef8d4e15122f5c6a30a89178e34f85448bbf1a942a2428d8c760a32083c603020d00e62f78038805317ac014401d8bc600722eec5dd0039171e2ef801c8007171c0014853864e0092414c487105115be22a856e8a6f125429b46558a9a)) (q (ReplayFast.packedGroup 6 0x80c0e9858d0d8a1b0c365861b0c4e1ad42e981f903f620ec135816503ca23d4056831300651ee611d81ef0b021ee40c6832709e120f6280883d0fbd22ee08f81ee915b160c2f6857e8f270054175416b82d600c2291c523089504de10481d9026e229a3b1c5470a961bfa340c34b006108ce0bd82328aef10041fe8024882f0dc420b87ea88ef02ec2e7445588aa24ca19bc12b0aee11dc192891c84d3095439042358f261d8c4b2854103f9079e225844f063e0d920f1c18f031a07da0cec4db096505d62a4859912910336102813d0916114c2a7811508d619e434087930ec6183c3108945090207e40fe819d029a078c0f38337019a05d413480ab0bca08d241bc3a70fd514f62cf82550b2114ee29e853b083620da0b6c4b5096206ac0b647618806101434b882a87630ec42bf44278b5e22b2185c6c50ce6106c2b286690b320fa42a48889084e141421a80a70af221243ae830b02f6176a0e5c2b5117611cc23b81cb0ec125a61c3857f0b060c943cf49298efa1b1c345860309fa0e9c2ce841b12521faa4b3c41b1071259609e84910901125610e85b90929254e16583ab0bf621041ce49478a021c02251c4a312a5245e48b86628c9b12e41a6852885370fa420d866d07420da42b286c50d861b24329865f0d6a19d43fe87f9072e21242bc829b054602ac16784c90c99055e4a38157002920762b2881d1091258e2b288490f921f124b0c44101ea222c29645678ace20744254589885600c22b9c2a107460da422982cb091215cc32e86850fd6162423e45738cf61874233857306f5257e24f836107761e6c223821f043a00543af82f1051e1f824aec2a105961224402495b86d20e8c34948ed893e0eec17448a98e2204543704831803e104a260c71509821c4206dc489090e1cba01fc3dd07a6036c01f80b70139194606d803f0139184627c83dd07a602dc18f841289f30cec18a836684a309241ee83d3016e0c8c2094107875e03b432885c081ff03f407f80b900260232014c20303a60e841b4848708a623b42a285df0cc618b416782cd0c421df432e825104a622a42f4802900de1e040018611128a044427c810703c518b61b483a1100e151416782cd0c5a20c2464c3a106d2121c16582a106a623243f549598776129417449538026058249bc1af00610c36247830c80fb0eac03e44938976124a496c20b126d21362ce8952906b081c426450d8a9e20d2285c50b005e143240dc54f1035245e2a0891688cb153423248f78a8e24b22d2c5a511ed01f6104807c90a7154442944938b3e124a3cec5510f3918f62b5863c8ee715443b949078a8e1b0240bc551102d13162a584c4832b153c0ca45c18aa217020c1c34b03051fde22d87f68227122c089484b8a8e212a2fdc48d0bf521162808844844f152411344238ada108a449c59b112522e62a888b88217042c483495791621cf242ec005024a2172478c54b11e125562d7857e92a7106c3fd49518aca1f1a4a7c06511612536024820703c9237646e868c929716e444d445983a607f2081c459020611a240fc81f0b1925261f48848928f1d7c30382f0928b114c23f48b1874222c24a1c547097e11543118469044a043c0f7494184120954229848b027a11fc346877d0c5a1b1c453853d0b191f4e2d084190fa524fe267857e82b305240ac493d86e210843f5493b85962092116c549045a0fce1f98578853b15241f8829d06f524e62a486c50d86194c35a837b0f9f15d414b87ce926f09543bb493586060f4a073c0e7086d24ce25f84688c9b19341ab492d898224b423349318efa1b1c334489d86d222720f0c22503c124be07687aa925b1de435d857492570dc43fa88fe925314ec2c5403b8122023c01d8074924f01741c4492585e2181c1794923914a1c4a48ec1f303de02fc48e492183e607bc23a8477123f02fc192891d831e0092035c7930f7e234c1cb839d0a0614fc1b9837500d5234e3c987bf11a5246e10c821b0029246600a82ec90070e9440146b1864e030c01243b189b6090c2c143558cfa186c1aa846a86730d841d884468333151c26386b08227151c08940ef8b72066414080ef004906662dc81c504fd031e2c68339018e06643ae49178ece076400147658eca0f5a476c1d30a9e23b248ac1d3040607e21aac53506a9244e17287e292230c9415d490f8ada10842c5490d876e022a182c3170609242e05a809c92130904432490782fe05b2098c1f103ea08640984905885209642c8429b883610d20cdc2a30536066a481c39b066a0e620cec13b033a11fa11ec5b504790976024825c8cff0eec3cd44958942158a12ec54f092a0a8433f825c884f109c3de490186e2240212ec11504ba15043c7490188420e623b5c2590ed523fe2b684210b1d23f61b88417073123ee1f487fc91f30f4c064c34b0961031e06380c90b1d23de2a581b704521eea47ac1050206078a3b3c1db06de198a019c0330ecd23662b388d891e70e9432d426d8a920f942b48578844f0dac1f2837c82cb089c0f1817304d9041e083822702c900e6022803891e308a412a81d304061b14365861b0c4e174c0f181f902961fb6114859b04d9187e0e9820304a601c40fd461581aa01d22fcc29b00050b5e1b483a50092154430a81e50c2e187c3df85f905ad17561b58551074a1fb421085d48beb) (ReplayFast.packedGroup 6 0x23ae1e980df07b522ae455800a91031fac39846a583a61bca06fc0df12f5185604886a50c2a0232360c7110d821c4a15dc8d105760c8c1e9484b87fe1f8241ac3f50fc11f761e98955005a0c1a138c71110961c4a131c4fd0a021d4a12fc497093e0aea123c3010a1d07de07080308353098c19181f708e206a44c3824704e2127424d884700320fd41c2825f04ca038406b88eb0d03022c21cc70f0dc21bcc38486d1027a106c1d38880848f00244d78246856b0f3c258834b0a1d09c61c08912848f001c181898c835307dc238826306460f7c127829712de105407282b505520abc4cc8497093a00644bc842b07f610ec1fc8439006200940d481a503221f74340824704e21c5401d859710691f76063825e8e9316bc3ee47218e421d242cf871a8e4316742d08720932f0fec012498f934615d24b7c263056a001c148898c917b22f44c7468193521c2c4d287fd0c9e07ac4228712856b07dc131868107ea0ad44bc48d780da1b42340c1f708e2098c191884684eb043400541f784c607dc46b80e5079e09d44b786810eb525be0fb826311ae0f3c13a80e512de0ffc19187cb057525be3f080091359235e131899713660ffc3e5c49f13011d8e020800a83ef098c3e583f511ae098c3e5857707fe0e141fa832307be093c14b848513360a9c24f84a511ea1d8c12f8215018e1a940fb812300151d8e3b1896e9337098c4cbc32311a226c415d498393061d2c2d087229307166c2cc871a92df25c438987110e2e12fc4b748e58b72239244cc6a913051f2e13182490fc2001c44c87cb07f20f7446bc0e513351f2e131832305820a5c4da841512e21fb41ef824f090a127c48489970eae1f2c46b49978d5225c43f6824f132e25ba4dac263136709243f089b1800e263644c83dc92df24242ba86b90d6619f40f5846712de16324c1c67b0d6a15d446b4899816e037404e4263930626341318987135a261c44c49af81ca26b60c180309133226401843d5862e0f5415c495587a60f5c468897b05ca0e22139c5bb04e50f56011816c84eb06c4258426384be098c2bf82750b09098e1ea895504c526ae1d9897884c7097c1ea826308e209940178307092e12741ed897b11d626a44b8830c935326a439e85510e0926a62a585490df10c3637981d30e2625d4370830d0e29248e49186e0862f0c5c14882b8934f13f438a49a587461c223fbc80d0fed268e38984bd0e2926864ba87070e121b8403e86d087ab00b418383d4933f049c4a4426384c626344aac26512aa267c1d9838912f61d924cfc98d13370994017842e8ec71d8c4cd48a991521bca41ac7550e0a1b742808835101e164a4cec8d50d89266e3a8854f0e092556017830707a5085e10b81f085c30b8418e83628b0f0da4421426384920f542c3899b12aa098a4cdc24907aa0a5c242899b0d4e00c41e9842b093e24ca4cdc24907b52656165826e8b0f264c124802f00560f6c1e986a705ca265412f842f0b6a161c139c27308a126662b58712932b09241ed89951301265e2cb871492f700f44bd49958056127c35348f591ea1d5c2ce874a91af1d443aa88d70ead24ce484897f12651a9e15e82c1000e1a9a4c9c2e1063a0b024c8c0210046092a4c7c7570b3e1c8a4c1c973131a00c40d48771130611c408649538e621d543ab89530db923be377872f11de1b6a4a9c06d12a5263607280dd07ad260e4c3802b1306263417280050eca25ec1c4498d8056002400282bb004202743b249858a9e11aa354c6a9130a1d4222ac54708a9124e20a87ed131a22f43a887550de21d5c2498722917b165c45e498d92e224243a6858f0d8a19f423386a9130b1d5425d87568e9b1bac3a68845101a22924c1c9850936260a4c5c5650e2d26262c7858d09fa25aa4c3c1b1035212ca4c1c009057e092401089828fdb1fb43a8854d0e79261600482b900420c5c4c1c98307ab039406e83d49307001404e83da93031c5c4bfc71112fb034438a497b816602724bcc485092e1c24389870f0e2a0b2c49487f692ef023404780b900c51cee1b4873a92eb0da43854973805e00b413246ed8cfa202c38089090ec61bb2380c74d0e560b2c3fb46ed88d6241c38081150dd925c62b2856b0ea925be280874c9177086445d45fb8e6217ec3ab4949843207ba402c6a90ea61d3c4a485010a8e2012066c1d3019925b620d874a92d7106c3a445fb8eaa1d2c49485fa8f231d4c4a485010f212526165872e92671d5c3aa87510e7a1d2c25d854d08ce1ede3db884c9213114c22d874c91eb165c2cc8748917b166c390480789f6209a3f7c41b0e891fb62a385490e6d1b6636c86d507521cd236cc3a1074a1b623c5c13d0fdd190e19384b0896f009417e84b685b70b2c1b482db0c8617ba120c24109ce16023b2c765060e0f6a3c3c3ff116615fc26a87a7016a02fc365c76507b60c1c1c64635804a031c13543bd86c20ef22f6c1210f0d169625e85a48867143425d84328baf14bc29481890391174e30285dc88f70c0c0b640118bae00421e6c01505e107360b0815f030a07321a8c12d123a11e2137c369100d09ae02c81f082ef0f941e640c784721e2a019c59b0aca095423d845d006502a6114859b0aca18d435c86c50fda09bc3c2883b02ee031c05488bc82cb11441a88446815b1f9c2f68581121215fa019c2290a96))) (q (q (ReplayFast.packedGroup 6 0xc8c12f83f507fe15dc1c283df03521d6c3b481ab09ee141c28d818102fe00c406982af03ea037a0e2c453065d037e38b856510b21f244c640c981620c8c0e282ad019206a415a82e105820afc25280de85c303240588323038a0ab415a81a908e2127406f8846856b23d415c872081bf00242ca83cf07f20fec215843b0b1222f401282bd0a16037a156c497093e0b020e2c0b107ea0ffc2bb80c90b2a0f3c0d4898311ea1aac0e2833d05c210bc47280d90a220a0c0c084b4837f1c2438788130e15032606480b1064606fc1fc83ff0d560ab416084a5056a0ae4249c4330aa6195a224c8550df2153437f42b98b5e1f62156c0b1037e0fe435580c9082a121424e82b504c626644da858a837f03240588323037e0ab435582b9057e0ad435442b9855a06fc064848504ea0a9c24982ad04ea0a9c0df80c9090a1d6c27b87150e1e1c5c38484c1104d0abe141855f04f90ab60df80c901620f3c20a83df052e12141fa85890fda06ac48489710d7e226436141bf819202c41e78323093606fc35684b104d21aa415c4269855e09d20dfc49d019202c41e78415090a10ac15e8971136a1afa06fc1bf050605140c081b2819302c424b8323093e0b041ff8577070a128420a8297090a032404b86ec819302c424b8323093e0b041fa83ff070a0e04250801904be1054242875b019213dc21780e301b2022c4c68709133a1b42058c275000e0a4406f80b107a507461d9844881bf16141ed88c1121502c606f82750522174c0d485f5005e00ac21787230bea0a44003829703a2264c15684a50e9a12141ed80b104d10ab601586a683a317d401782910012001c15482ad06ca07443a6c74d117907460178365093a12144b8874d082a1afc362880b0a160f6c3d9801f02de07440d981350fbd1d361ed80b18b761ecc3a980b10ac21142391c5f5005600bc21782af0e9917d62c485f50d53121414b8933055225e22fac589055e0a9c24284938e2e1aa438987150e12201c3874269892617d42d280d104d1037e13a8291093e125c00380df058200843d983da81bf155c13a82910ba6125c06f46ed92e21c5c37686c50e451d4e44887b28e9f166c38346a78d4e0f6a3a6c3b301bd1b4e1d183a50da5148e39589950e6d112629184488e4726c42c5458785960e8c2c345378df20454372452d845214da1a5c3690fd50cf619e834b0a59174e46087dd0ba51c06395874f0e0224a43a2471d8e5a1d1c3a9826312520cba35fc2630b1513ee3fd84fb0d7d1c16396875312ce1d1a2fac71d04aa1d32042c1f5010a07ba15ec4b10356143a13ac055057a212c13a40cd8e22033437044338e261c5438886e10de61c1c27d8432857b0af402a87050be91aae01786aa8e0b127c468825f0646155c3434703936a1b6e4d8898c8d0f23ac1c445f580aa26022d2c7510eae1bc439183d589fa250204bc559012e062c0f8438391a223aa15ec0550f960af216ac9b30d71015602a82d50aa61e1a16ac05509361f8c13ac5530afd015624d849d092e12141ea805507ea05aa12dc25b05a905ae38486e10e1e1c541658929027a13f4241416584aa1a1a04bc55903e501561ea82b70936127424b8471090a05940b5805507060c1c1c4405586861a943ee83650712010c04b83d7082a01542ca88f508a203dc13a85970e621bc438285a50db909d639787030db60eac47740558fba025c1eb801900aa10bc06c80e30872087c04740558fba025c1eb841500860d942dd893708a203d407b80250062015413a84f7044a1c5c35285650b161b1430d85f50a96079410286e08beb1bdc46a86ce8b4b04f4007820500da0eac2fa430791d61d94183802d12f50e0e24d89aa82d7125c24e83d502ca11c424d82b702d625c424287170dc21c5437987070e2613f42d2416b82d60d0e1dc83b3087105ae3ee8389012e0f5c1b280190aa615640b5842f01b2038c047843882d71f7449b8451017203e4028816b001505961ea82b708e2059410a80c703dd05961ea849702ca0d0c4608990868706ac3ee882282cb11c424b849b07aa0adc24e848502ca0c1c0168343067626e41c1856103e526e61c4892700be03e422489b784c626d44c649918eca25ec2ab838882cb0c041b285570aa615641c4892703de017c04b824b02ca0f5c0c086ad09650f5624d849708e2211c3f183d5132126d636289b39016248a4c8c97109360c5c3f1849d092e11c44c889b509360c5c238821511d607ca4c8c971093a125c4c889b3136b26a418649b391d607d2449c6f311261c1a42cc70f0de62164383496f92de1bca292c525050926c62808712935f12f428b499b93361c4a3efc7df0e2526b638b870f134b0fa438549a3934e162a4cdc7fb0e29263638b88f98cd21c3a3eec30111f109d60b381bf032105ae0b5827481930c040644097812e25ea1eac31705720f5425884b50356008400287dd005a143a49bc937085a025c1eb4937860210ac1e94275896624dc13a496f84521c1a448c0b51121255639a88370e49174e0d580308233174c08c48ab80de1a7a3eec09d02d60d2c1ec405583560bf445584b302ce01520d5c4b1035612d20a1c1670016050c08640978056143c04b40df8fba1d9406f83888b1310b42c4491384aa1c1a455c16b0965026e0b484b4812f025c04d88ab0049015601280550015) (ReplayFast.packedGroup 6 0x15dc063891d0286026c123824a80af0af402b81270aed097e35082ff05a103ee04c8003094e0ed412f84ed00aa09d40e882af070e23d41fe857704e20854063855303de061413f828701ae03ea138c71112fa169212fc003094e097c02a82b109ea06342ac891c84bf000c25383b503a20abc1c3838b002a0ff42bb80570ab2097c0f7891d0302070c14a84b505d60c04169425f831a048c14a800a83a30fd41d98386816f031c1b6828081331c5c04c806b09360ab40018485016e126c2ac85530aae0b840dd83d3088e0cec18a8364816f25c447a88a1016e098c12f81d108b612f4258811083a31c7429f8704816f228439d896b0f210266001805300d501ce4ba86e10da20b2c09e86891082120a029c49d0936006415685590aae02dc170829f08f204940b6830105fa0744012802b00160db4029809900760106039804082230444154881c83a3143c225406b8e2e25fc001c717092e000c0e8806b0e22260c4c584a1093e114c37087090e1e0b2c20d82710d6d066602e821b07721852035c4970e22000c0e884c9093e01ac3844097901e07fa035c45304ce000c0e8898b0942125c28984850dc21c3c25882cb074e106c28280970de622a403586d107721a94102896502eb206c342406b88360e9c1658453001e084c03586790d6618240cc811307de17140a9409785961b8404b86d112ca21043f2409780ba0ee449380970aed000e24b87ed0006125c388849f0e1615cc3844003892e1c4424f81750982125c3f6898b09421214229800309521b8438589750e121c1c37988a905960e8c1508329041e08a432a87c106aa0fc417a44a982ea262c24b87ed0982000c229849f0942006424286e10e1625d43848707027a01f416582a10746054424086d100ca1a1410d83bf011a187446f400388a6127c0c884a9094212141e286e10e1625d438482cb07461f0426e86f300061a144b244dd842a031c26e40e18b6e127c2508019043e03dc1df808f089e00ec070852489bb0a840f881ef0086043c3da44c98b321c3a260c7ff093e115225fc2cb0f85115638587090e1e26b42574271901a25920bac71708aa147402a85b70aba165424b8175070e0f7c13886b303d61b6a22ac4550e2d0b9e19782e70d09115638983c5090a127c4b88455092e1c4448480af0a0212c2057c7290222166405744b1865e1df436388f882eb125c24f870b090a1c443848713054212fc48387790d7605d438744af883619b222ac45507ea0ecc22383870a3e015222ac497093e121424941d187ea1e8c1d981d108aa0e22249c7ed121226c43848717065e1a1433d86c10e160a84388447d89d2100c2bf43cf8f021ec2025c37d00960f3a17fc02d000e0bfc04e83dc88f722fc1eb818b10ad11c60dd83d68897112c259424b8eda0604125446f85fa190a236c32707a5034e069803088ab034c4bd444b821611e221dc88b03510fee38489750fd509d600f827487e71da400543cf808a066a19fc6c50c4e24b20e1c4f906ce0cfc25841bd8ede15ec0e1827e833b137431981bd033a12d41a2850e876f16d431b43798ec20ec21b6c0b9017607c21adc3f706b6111a1afc5b10c6d0ce628f83390f510b1e0e9856b08a6045410288a5058e1a121a8c1c10a12258219ec3ff0fce24fc2bf87a910a202d4365430f887e03dc3c942c78cf618641bc866282f315ac436411188361ca2057c72d0a02162c05787f680070a84229867b0d6a1e3c0bc8197060604442ec85dd0c8a0db417c866303ae000c163828c83230d7c1874169801211ea08ec11d02d2064219cc0bb08990bd62b286b90152095e12b82f48663140c167847c8653044c2e6822a861f134402a830e84571324115887e827704ec2828944861f134417e83f7065102562fe85bf012a00e2181c23107e50bd6116876a82f30a8c2638466815f15ac2c586c30d1e1ad4362867d0ace11544838623095e0c3c0bc80af0662228c17a42e78cf61ad44a142e587ea0ce2170c02306a10b56280871e857b015c1c642b5856a04b43b788be856b062c26a81250d2e0bf40b640b786060a5449a83dd016e1362157c3b70eb10a7e237829e84eb017c13a42ad88da0152154c72507d21ca2153c13d114a074c3bf88a6852b0c0c14a84b106920af213ac5770719073e22682e7089506ee1fb899683530c0428384b082e3179430981ba81bf062c2bb40c98a02210a058c0231061018e10a86a280ab018c15c80c901be02c4191805505820afc25282ad04920f741fc8405000e0ad404e802d057a124a031c0df01620c8c02a82c1094a0ab415f800705ca264c12480c907be121412883dd07f6027401680d3057a113c2ca871705aa09c202ac0b103520fe406f805505520324202829107ba194419182ad05721274003809d0056073c00480d3005a1dbc23882bd02e2064434b80630032155c340426984be1c5a0d4c0b10646032406f805505220aa4156849d000e0f7c0d4848507ba02dc04e8025082600b406982bd04d216ec0f385610502061c1424269933222f438b82d5131e097e2a4870a83eb155c2a981e6810b1a5c0424127824e07ca06fc0c9016209a41fa80df056a0ffc20083df052e121413a800705220a9c1ee809d005a0af448489710bf6201447b870081bf02c425083f507fe12143818497093e234406483dd0162)) (q (ReplayFast.packedGroup 6 0x123c09e820910662052078c0030b6e03c410989a1047304ac10c892084270efc10d8562837715944d486a512ea1c1c3798255040602a431385eb006624520c2c4cd08e611d418b88c281e708842b140f18b6e0eec1b08563089e111c07880f303761e2427181850a6106b60d6871683ef13342398475062e04b4092816c824313342398475062e04a4090816c83570c5c085c1ab021612d20d6c005000615944c1870b0e1e26b40b4c41b074225d449c86b682af260c2b2870f135a224c20d86b303d61ada07cc10f115d0016002871681670e8c1b484530165034e2dd83bf11350016002897e810f0924174829306820b4a002c0050b6e034c385808712be085410e821f0e2225d437986e10da21c243698168810f1fb400280d30e160804001871112ea1c1c22980f9077e086c11080870de61a94370852d0e1103e638380030da203e438483bb01e103e61d282a1059601f434486e10cba086430e860d0de5021e2db8361077a111c043875f05e20a3c41a40f18b6e0d842278447017a06ec07c802d0056055c298852f09a61442069c0050b6e000c2b183bb077e005c38587110da225d43848453059612240698707073e03c4370806d027a0542069c5b70ac60eec38483bf0da2005c1cf84890596114c036868900fa054432e86e1026a19ec069815e82d3084c12e40f1838e05840b18109029206bc0d6852f088a0a1206ec4530c4a18a431386630efa1b141b9837506621ec434e877a816722dc05940d3821e1e3a05ac48d0e5500160028980816317ac0544005800a1c3a04ec8cd0151001638b80050a261fb44c1809d0e15001600280610162080410e821f0e1e1c2c38b83e901a502c6058870e81670da422985df0ef20a8424481c505b6119c27b864c8163000c002806107ae0f4c05889a50e2d02c62dc8563004202c41e081c710d21f541438285016a037412687710316056a030c5b9000608542b183d707a602cc07880c705fa0c6c18a806081670f0c01e81f1018e0bf418d835d00c30bec2948531034e144201ec03d01660182078c1f1010225ec06e8280800b1c3c28980050b721fb42ca80f0800b0014289870f13061fb4078c70b0e2e0276388870705362542010c4550e2100161ef87ed004200141008215043a087c06980638e8a1cd437e86e90e8e122c1634005800600140e3803f02d2104a01fc327007d00160018563073e0084484897107be1fb400286a50162124c3eb87ef0a450016001802100d6104c1938319063e0f742948531034e1444016897b013a00140314021800600840e3821d01e205a606180bd050d03c64458413007f0c7c2984021800600841ef803f0162080410f870f01a71a9438589750de622a43ce86d08163158c1e0870f0d4a1c2c4ba86e10de622a436882050f3900fe0108003003200fc10f8438807f02c42b183c301e2104c21d84b7063214241ee803f01a621dc04440f181e2030c0608281050e02244b981c103ed008600180b1042a158c128802107820054035888b082610ec0b4835d05a60bb2035c239018207c2010c39f042a02c41ef8019078618d401084d1063211bc21d81ab07ba00fc27b80d30112010c3f6870b00d61c3a154c4910dd501ae1b487f90c9e07ac3df866912da2202001c00300d61abc1ff855d07120f5c1c380b300aa136c18342958df21bfc4ad86f6839f100c3b78697031a1602035c00300d6073c2d683f90c6e15fc3d3824b816a0f5a0e7c00300d61d2424b8721093a126c2428715114213f437087090e1e1c1c165841b06a606dc46986950a3103ee459847d0d2d01ae00180fb00d616b41fc86370afe0ce40c7815910c2091427880b501760f642268301039e0d920acc63707f21e7c3c183d281af0a1c4b980d70ee101ae242806b094a1284125871480d703ec0018159093e0a5438882a9084e01aa154c6f30e261b8438787b70a190a7e471837a852b056424f871482b3000c25385ab02b20d7c1fc83390afd056600184a70b5612140ac871084eb1c3c2d0870682b3114c450815907be25d4384870f127e0b2c20d89b11085097e39a85a10e3105663858709095e1c3a07dc003090a09c40ac80fb094a050e029814304bd09c62d683f90c6e15fc34b831b08d9097e0f387008287050c1bc85ad04971c440f3c4fd0e12079c3874247883623220f3c929038903ee0018053094e03ec38a81e303ce01ae390806a83cf16b41dd863706b61a5a0f1c0530b5e05ae10a87b882cf1ce4458874682cb1c44370870f0e261c1c20d81b7097613ea0acc0030287014c38a40fb8006014c1bc84270b2a01ce38a806b8e221b841ea870680a716ac120876f1159000e035849d09360ab4001848500a607440b5405380a601ac24e849b0032000c24280fb00e6050c45e871509fa1bcc37087090e0e081409e82cb02c901ce24287150e1213f403941438b760efc07b821f03ce00b401d4127916e0cba07dc8a111ea1c5438789ad083606fa057c4fd0ead026e43a81670c66056204cc4530e21015e2dd827e80a7026402b82ad03a21274001848500a626da02bc0fb0432129404c8003090a015c4b884ed00aa074447a8909078a1c0438e85fb04c60b9c057405784321294001805711a20aec02a83d3055613d41c281e280af129410c800304ea097c02b800b023e22ec2ab838707fa) (ReplayFast.packedGroup 6 0x4fc45541bd8782004c2528347085e038c06c887280c7000c0de841503ba1c5c385870f0e0e16ac030855107421c440e286d100c60fec384865d05421224336867b08ce0f7c25c857e838b1c3c38585a10aa216ac0ee885307be24fc352818480ff0a84066406380c2127c03f806280c316ac24b8060838712742b141bd8ae207740ab411b8aa22532022c5510bb217742df8605008a07940f4820f0235045e26181170f1906262cd818883770e84185417f8a8e05fa0dbc551058d06ae2b6892a825f166c09741a98912071208ec3a10239041e1b581068073075c01c419d8b62090443188ac831b154414541898aca095a0bfc599053502ce2a680b282ef0e9c25f4165859e1f020adc441061d038607080d282b30da44164153827a08d20a3c59b12c5050e2a6895c8277110c1a8412f8a8e08aa094c48b0275048e1c28306823b152447d41078ad205da074c3a90a7500e61b7803881b70e8c1a540d7874e105a05ac36111d902561ff8386810f0a441824085831e1ac2041c4d508e900a60748436801b106c0bc4005899a06a2001c005000616b406b400381060014014800d0e2a000c027870b0e1e1c241238710809f135423981ab08e900360148083000a000c00683790136013c0028029084e020c36c87150e1e25d438386d109fa106c438853c801b001401484270106000c04384d508e611d4159810f0386025404283c10e2a04bc25984b509ee0d1430382f1001a1c3c38386e1083606dc29e81eb0de6083c247860902a5025626a847308ea043c14b84270e421b64385870f12ea1c1c36886f30836012410885510c1a041c32c83df0c42078445f4087800a00a421380830e42000c043808500e5021e0028029084e0252027c21b010e1dbc2be857b03e207bc027817f02460fca04dc4d5056a11d2042c08509aa11cc23a82b302521dbc23d408584420f04009887b084e021c20184050ede15f42bd819d023a070c04d82f3049212d2014c0830006001404285950b5a050c0a3821b13321c5401483370e1e1c4c370841b027a036a014c003000a020c04285ad0286051c38a8029016a021e1e083d309f2021a0a3c005010a16b42ca86a50e161bcc2a881848287001404285ad01061b6438789750e2a1b44389841b10e22132078c31b09e102d60a18487016900a60148085000a15ec3b7800301e20436096847481e300a40428005010615f43b785ad0b5e267c0864029800a1dbc042857b0b5a16bc0418003005203c438a87130e0e1bcc3708203091e0a9a093c70b0aa21bca078c12908e900a622489990e161c4438787070de61c5420d8028810b001406b808481b7123c41e40d787f209c431b857f031e05641258244810b001413080050006100c20280850f4e1922042c0050806020c00180f101ae086c0e780850ac5035e4cc844901b6035c18640db8e4210cc43d87150e22036c0f340f1800a100c04180f1039e1a5c4a481e3021b1c843888715090e0592078c083000a000c04a80d70892266418640d78ede0ae40c4818d08061e7c10e81bd01ae056a04ac6a50129020e00280030b56049c030807f899e16ac2c0893f0ede06043b483f90376061c44a82d30a5614240c5884b01e221ec1e081470ac60bbc03f8083096a04341e8876281e316ac49f80530d4a0fe40784127800a16ac09383f90c6e15fc12587a8824f00142d980530b56000c093822f03760184031c87b00c6112448483c10ac6080435289990e161c1c20d82550c5908be2d582608377100c202876f0f5216040c3813880c7112403141398a6222541b14127800a014c35280f18b660256385870f12ea1c1c368841b1059018623e84df0c9100f601e8491091a1bba01ec72f091e1b8a008c71304721b8412a8491136a2112002c005000603c4008821500c216ec0698563077600f406383f707a60c5c18d8472807b07bc0f8812d007a11c2030c003000a0044078821500c223d404a873d0e961d5c4b680af07420da44c5858b10721b1439886530cbe202c4ab873d06d21d2c1d08397059a0b0c3ab81dd0cb601bc36e83c1066e184437882e9091e205409c82970a6a16fc42f837f0be20fac026409580060014030828e80f704944904061800600140788011042a018403584e308260c8c2394011935203c400281bb0e2e004400180d30b761a941e285650e160da437987150da213f42cb83a5040e01b403d87090776158c10e86e1091e04f422c86250c5218ac313861d0d6a1df430186c51006131418188250cb616341f8825a80f701b410383a50b2e13f41b4848d10720b2c16b812708521a24117823108ba117c32e8665012a187414e85d88023000c008806981a6133409081a908e60eec1b0860704a20f32008c00301a61a9438589750de61c4c36888d9074a0124103806d0bee189432e807b00d223a422c839b1206179409e82cb002106ee38b8005000606ec147c56511ea1c2c387825d87420da41f48939134e19a20c2c70f12ea061438941bb81e2001400181bb049b1a942668475021e048412686d10e161c3c4d689750de6081c3ce42518b7212540e382df0a6109361e0894a83771a944d4870f12ea1c4c2cc8185883618f2078c0f10e2d04860908184835b0efc07940f1800a06b40dd80f1117a159400187070e2a13f412a858d0d8a189c40582390dc2)))) (q (q (q (ReplayFast.packedGroup 6 0x165c3ed87bb0d8a12f432f8178818f031c0be8189034a261c14380f509b10626140827f01ea069c0d084d9096505f6132850f02fa09fa063c0c7046e0bf426b816c8307034c10f80f7077e00ec24e801880c3087c07b806082f31ce406d872c8237074c08d4169901620520b2c48b036d057e103881682af14c429481a7039104ce099800c82a30bc4177831d06cd050e38386e112821c4209dc91303f504ae4d389130b21008624e82190041048619282c0823b20442c6411191c6170207dc6530bd60dec0ed81d90bf103ce165896481df127411c40eb893621e2058c497118900ce0e98203006602c2072c3eb01d610da058c56503a6095410180b081b30eec24d85628137000c216842b042a16ec24b80b70ac607dc21f843d0136070414281b10a5d026e2888265013502be0e0850902760a1c0638191110901861df803a8023000c21686f312ea1c2c3838061015e1c5c4c58011082a1c1c2cd871509fa162c362865f01b61c2424d83bb0c4e23cc368821b0426110c01d80d900261504370813d0412229a06cc80b066e1b8424788148023000c03080af0e2e166c2158497016e1c240fb801080c3000c385842b082a1c4422980d900a60fe42d6857f0e2a160c1d884b909fa167c34b899904aa01840a18325064220fc37087090586256206cc71108a61c5c4c5859b12fe02dc38480db0cda122432e865f07e20b2435a86c5025e06242c740b7893e01ea057c5ad01f501ee2db83bb06c2158c48d892480c70fa430e86b50f9e0472010c12b00f600360b1815f03460522002c063008a1bcc10a8021038a14fc29c8003082a114c22d86ab001a1cf43a587510eaa0e8400288f50d5a02bc0e7858b09361b1403d888d0cbe060c063842f01ca036413e817d0cb606f436e4005842a0012006c04500c6008400681c511ea116c229853f0a6a14e4385870f0e22000c35686ab082a0e8405b871509fa20e4382825d02220ab425c844a816f126c12e400d808a018c01086f308a6071429f85390006105438789ad001a1c42002c4cd000a125c239842f03ee0acc07280c701dd008600184150de601a401081bf0e1500860348003082a25d43878717135a1594010800d8b321c2c1d085b9042a125c2b18939001a19a42c7871309ee093c26681f701360b7c23940218e161c3c1d087170aca25d42cc81650a92144c20a8711004205fc24f81410cd21a740ab86d10a0a17a4370806d0cb604f424581510cba0b3448b409b892e16e410a852909c202dc27140698e92109c0f1406380d214fc29c8003082a0114229845b0de61c2c38787070e221c4c1d080630e2a16a427e88390b161c2424d809b0e2e26b449c4069808a1bcc385870f07421c1c4ba8003082a018c38a85a909fa09542c886c50cbe202c458865b07f60e5c36882cf059a06f43c086e1091e11fa031c70b0e1e1c1c00184150a26014c38b89ad0b4e159435b817f0e22125c0b44061890e20043418814808b000c20a81dd00c610b421580610a721504385803108a6116c22e845f0e221c4c0908717008a16ec034871509fa165c2c586c50c4e197c06d87090776126c0ad80d30ac61b8436882010f1501a624b8068808b1c4438981210e2e1c2c0ee870701e6166c38a84fd0b161b14361861b0d6a0112090c3f90b5a13542bf40458b3e08a43c2822d10761314189804481e703cc090415b843a12942b141218e22125c0908712827f1e5406d40338066229a079c4cd027d03c625080f280c3000c031842b085a10544ba870b006201842dd817907f21d2421382b90b660edc38889b10972063c3cf814301e20c94190815b0e1105e6385855103ba262c0bc870905960e8c352826e82f3262c38b870b0aa225d40c687150b2e13f42c580a18d8a074c2f5406183261c2c0ee83c50e0e05e41fc85ad0afe160c0c78245014202ec0eb870901b619843be80610e2a13f40f3406189721c2c03084cf0e2226c40a141d7897216b42a881dd077607842288715069a167c27e81e91332135438884870a2a1a6434a867d101607ac23381170662241445a41798e0e064c2a887171316166c0f7870905960e8c06d826f02ca197432f81d503ae1874362829d0b1e05e412c85c90eba191c2e182f905320a320f7c7070e2e166c4c5855103ba07bc38a84fd03d3162c0f486c483df1c1c38b898b0aa2077409f84b90f0a1ae40f4c6a50bd5056e21583bb08a209cc13c8563094a056c1ed82d3000e1d4a0f3c48d065d07861dd85e0831b063424f83bb06c2125400a8924831b034c07b821f077e05042508019007504fe2db849f06c21f42031c00300c6150429c841503ba114c22d813f038a1c2c38787110e261c5c4d68599031a162c27e8715092e09320e7c53f0a721d5c41c873082af16e410e81c7112e10bc0728882827f114c29f841503ba1c2c38787070e220e840ab813f0e29055e03081570e2d07163a4842712110616297885b0a55018e0018063038a105438585510e2a1c3c2ce81bf084e074c0c241bf8e2a1c3c2ce84fd07420da438b89ad131625fc33481bf093624e20e2c1dd0b6626a420a871712ea1c2c38789ad074215943b986d102820fec32e81d30cc5050610f83c10f35018e001841500c625d438a870b0e1e1c1c1d0813f89fa074c12a82030a7a1b14313865f0c3e07e40fd83970282) (ReplayFast.packedGroup 6 0x68448984f70b261b1432f8653043206842bf840d007a100c0e584090e7e1e0c2c080c307be0e643f5839700ca0b0c3f8800b00861fe412f872503ea1c62005c1a703e6042c08f81550a22002c0448040817316ac0e5873f07be04640ff8277038e09ec2b187e90e220e7c352803d08a617bc2e886030e160df4021839f118e0e6416180650172050448c40b981720f0a092c5ab0afe160406182250232009434b879f030e244c35285310a5613dc092840707f20d8401e81cb0fd202643628593024e114c331868503521c22093c4210e8102663528098821b04340a4851100121e62092c5ab0a5613dc3528913023204e409284110e7e0ed42b1838b0402010c3f485930d8a186c313812702561c440c186cf125a1bd2093c6a50eea1b7c0c186ea824b16ac19e80048233137c24b85ab026104360d781a30a5501ae2d7823b105201ac415403d807a069202cc5ad035900f638585510de609a4092803d043608ec0f880590f4e0682027c49b021900f6489819b024e144c39085330006262439f86c50cbe00f424d88a107f500f60cd81270a26000c39f812502320434027826301de049c289870b0a6a00f444e870882332284086c10d0232090c0a84125824e066c092870f083614cc28987211226075a092c19b0b5e1d24092870f0e7e049c289859d03aa266a0cdc5ad033607ec12187a6824f1c5409381a58e161534388412784d2069409341ff818609120d2c4df092e0694239412589aa0ec43cb8657018604920fdc5810b0613ac431410d89d604320d9c33f0b19054610d826a80d708540354119893606ca08bc535065e203448740ff8b5a15fa050c0a10f8902361dc821b00ba0232003c3c1002612944bb8873000e03fc01682d302a10416082848708a615341f183e70206206408c846a8207121c08b84c30205046608281d3023107e627e890e83eb1cd41ef887b0daa1b640e5882e82bf074c0af41618fd2162a03dc4a10772005c03d816083b3198c32e80ae82b3074c0fa825f0e7e072c0ec86d102b21c6a0fac73f0fd2075435b419f8b16067c2c740c9884203220f2c2150b76158a0efc4d5026315fc23983230c91027e2c1840b1055026604c85ea808300b404f8040803f007c0608130836f1ef428183350905065626d858482d31b142a0816882df213c24141459202108444f412d86e215b42108838822b045440d412b893e00ea03ec16f0a7e01f2084c1d30259041e20d81e481c312843d0406d827a08140e9806d028a202422c409d8a96095410181d301390366203838880770ee4009887b044200ec016802b124a149c251807b8212058a029c6b702561fa4029898a809b034c07b80e100c200b40fa40378776126c1b085b700f6036401782151236175c1a482f0803b16ec1dd815a80031ad430e856906d609b42ba837b02f602ac18885d90b8e00742f9863f0d22041c000804d03be06540db86628003000401b84650549041e30e836b06f60c442b4863b05420a642658195009a00dc01a8663095a041a0cac61d06f60c4445c81950b7d07de2b48001006a041c473833305ed07be2b284fd0b4612341d381e9083614fc41c40e3855a0742047c0e3011d07a6498832e83cf0ecc47041e5875207920e0c66b0d720f240e083ca83cb25440f1c6c50c4e197c0edc87d12590766368873f0db21c2c383870d0b420f8441741d78f5e0756362865f015d073e46b81fe83970da443541c58e9e1c5a0e0c565109215e418480a5046506fe38a86670e2106f6489858c837315ac2b687428307153c0f2417380da0ea447e4051877201420a5c80b0cbe189c1d5818282071e3428b810302e6052c08c41b788ae11842654195832a075426584630cc50276114809c836b1c3c379888f0da106ce01287a709dd024624d83b50395017e02f821b077211dc04841a58b56195a0d0c23b0b5e16020cdc5ad0b0215fc2048696831f150c0ed81d90736063c34f4183891a060a0c9c19b06fd05b635b87c9112504b61088255125a02a631380a8824b136423c812d024a06e40b6411b8da2046c3794109821205220c8c77d1029063e20e8630831b0e8438741898e1206a43884183859601b434482c5127614fc2a1837509fe12043bb82530ef502e600c8088807702e401d417d8c0e05420bcc3df071102e607e80b9017a0e220bac45303a6259408a817480a301441c5416f816e150c03e4145816e0b2c29f8688816f0b2c09e820d00da23744b240af8e1625d447986d081370db407e406986460b0202bc0d30b760eec178815b0029011636987fc8063095408e40118b6e12840d64003800a00c4022800300221bcc21585bb042a01a405b80d9130100c600280570b6e011400180110de61054215842d042a026c385870900621c441d1848908a602bc4d8889c81eb1f5c154872a81e71cac07986ea818f159440f4057800a011400886f300ae01a44c04057800a011400886f3042a16ec001842d085610543a48183002e2174010803d0e16031c4cc82630b12254c07a8145036a015c12785930d8a197c405836902f223cc45286cc828b098c1b486d30f22165c3ed86c50d8e197c34d89af02f103d6385854904c6142c4cc803d028a089411b816f01ea06d40d9824f0b261b14361865f0d6a0da436981790f22165c44340f58a92098c1b486d30f22)) (q (ReplayFast.packedGroup 6 0x61c041816300262342056c7170b7a070c4bf40ab877201d424a87170e2a25fc24e809101a6017a015c02b0005028e10781d304aa04f43ba811d0c5214e40c8409f8fd210644d140078e1610c4110894f000d00d64c58999006a1fa41fc80fe806b136c2d6809f017e1fa40f38002804f0dac1bb803d07c20df42b4857901560dec2ba831102f6176432285fd07960f2401a82890126009c06580c5095610dc33781eb0b21009e1b5856907960f240fb8093004e0bda014c70b07ca0dac289803d0d721acc35e86530cbe18e433a822706f60a5c15082a30e1210841e583c9006a028c056870f005210d4049832b06ae192c30040ad816a0b0c1cb40a584ce0f941b581dd0af215d42638233015602941be864f0c72108447340a98e1a1054172409b883e039a000c61d0002089a04cc707011f099c0e2859f011b002c38a401b8036040a045c54d01f502262a68192810f15940b640418406010201dc1410075018e2a480628097002c02540858b3a1eb2040c20b029501fe2a88110803f03440bf40158b3e007a004c009002901ee1d780e480eb109c011402987c200a2030c7170da21bcc38683e50ba9017e38481ef0e1d0176210813f11fd016e02d84010711013610f80f700c2023c026405180ba086c00c805f00a2066415b85cf0f9a07ca028c08d04360ee441080d500a201d2035c1d308a60814245811480d3122c09e860b0c4a1a14361814d019e04a40db817080cb04f4102848b11b5012e03587b8808302a448a403f8772008c1ff88cf00b60652018c4a1043a12542dc81c7076a01ec0178184805708641dc805d124e085c06f81f28047000c35780230aaa0252012c0bf031607b412240238d5e048c2aa88ce803f13f40184015893a17b2005c0230e1a0094020800b0942046424f8019003e06642108014804b009401f80230016127c25081190f4a00f439b87250e661b9422982cb12ca1a14345860301ae1cd411e819d0d4a00aa00fc5ab003e02b4020c70b004b002c24f87090082012c012803f0046002c24f84850b56067439f83771142019422982cb0cda03241ef83b10e8d01961bb803d07c20eb432787bf07f5012e08c87110de6002c25082a1023215c4066403f807e0dac020c0230e1900fe38580230016127c2508019090a04643d2803f077206641b880150e821c9c37386fb072a08140ba403f8046002c24f84a1005b150c29f83710e4e1b9c05b86d6805724240dc8662804b046438840158016127c38481190e2216ac00584a10046009400a82cb08a625943704015802a1df4363868b0c06114c35288370e1e101c49f81b90bbe244c2a789470b25009608c87110232002c250849f0e121c2c2b8807f0de5008e2d5833d0005007e005849f0942046438486d10d4a1c4422980b70dc100561b8870c8017007c00587a90b5600542c180bb10a208fc45684cf097204640118389076a0d0a011c6a51212244c4cc803d0006072c2f586630bbe1b143428779007e078407a870901e611a40598536803f002c26785ab002a266445686a50232139c2c18851004600f44848003039617ac36287a9047e244c00f8059007d007e00584cf0b5600544cc88ad0d4a0464273858310a2008c01e89090006072c2a28621044a007a011c389076a0e342ad83b9002e24440048132803f046c3854015802a002c3d480c109ce21943b78119099e13cc042801f038e244c0dc81cb007a046401289090081007e08c800b099e139c279876f10ca072c00a85210f52030404283df0972007c0f8891b042a156c0e4802f124a019200fc9090e7e072c01e83df0d4a06e401686630bbe17bc450829501ea148c32e87790ba20cb4234804b12a9005600587a90182139c432876f0232133c279808507be139425c81cb004600ac00f815103e200940328009002a156c15f875e805716ac011852f0016139c432876f0232133c27987a9018202f4042802b0396242401e80690a2206c4141808680831a94040402b83961cfc08c8909007a16ac01589990d4a22842f7860307f5008e00584e710ca1dbc0e58119099e13cc3d483df097216ac011804100c901a60e58909007a01a4143808680d3072c484803d00d2087c043c9990d4a244c040c7f5007d01a6111897305050196450870b0e221a4c38440418016139c432876f0396046426784f30e7e24243d480c1010a16ac1ac802b0082007c0a881f1001200542ad82d305dd01060e5873f005900fe39f85930a021c7c3a387d30e8500b6484803d13321a942f585ef0d8a180c057814112261c3c2c9858f0b420b52015c03d10f6266401286a503b1009610c81f08047072c279873f1212030405e808507be0a5c09087e105be0b8c0048563003e009401180f102b21bca012c03d02821b643528999053e1c2a011c909007a088c04580650d4a244c4cc80990bde1b1430185930a02059a005c1190b5615fc2c080c30016195c19180250f3e06040c581870d4a244c298852b112a13dc011833d0702101c1c2873f010e04342b18139096a080417189990a22164c0ae802b0d8a088c07e8627121a019409d4023864601a400183610821002e2d5857f0b02030c09280230f0600fc2048403081a0c7c29481a7017206840ab82190ac60e7c005809b020200b40408511021607ca005c5ab0afe100c3f484090e7e) (ReplayFast.packedGroup 6 0x8c386401f800e006c2ca80910e121c5400f870f006a16ec01287070da213f40de80810d89007e00380910e2a00ac3838013003d006e00380910e1212742b180ef073e0ecc1dc870f0da2005c165801d036a1c1c09a802b01c21c52008c5a70b52009a003c01b0e22001c0058717002216640e2870f07661254370802f0da200a437981e5093e1c241d58038805f0ecc24a8141003300640264029840a04f41d988d708b201ac3124011800e002c38b801b005e1c3c1d985b70052128424a80110ac61c1c368821902121bca014c007005e1c3c2db801b0766002c38b87110dc204f40148039093e00c401985630e0e244c36288f10402189c379821b039d00e6388801b0766114c38482cb12ca1a2c301893d0e1a23840e883f5070500a638886e10916006c017870f0766001c22980290d8a00cc38482cb0756259436886850d1a014433d860f0de622a403282d9130900ce003802f0e1e16dc00d83b30016262c388803112261adc47f80a8806316dc24f856304020d8409e848b00161c5c2a3898b0282015c0f288d705861bcc35280dd08b100a609e848b00161c5c2a3898b08a6202c3d8839107260b2c1c780290e1217ac3cd82150d4900be388800700161c5c2a3898b0036106c017870900621b84245813d0076202c01c87b107520e3c1c986d1006600a201dc01b000e00bc38480310dc20ed420d800b13161c5c28987110d721b143e386b70f36080410a86f30d4a22a4035819700d100e609e848b0836002c4c586270cbe202c094803902821c1c014813700e201bc34f87b0807304f436888d7041a063c0fe4031893e0ed4218800b0e2e125401d8707020e1b42017c41b000e002c4c5871108a6122416583a7059200bc32f880b073a232c1e7402f800e002c38b87110912114c0f4850509ee262c20d82c9074e0b2c2188547003619cc36280a7069e1adc44480310eba1b842ed89650ce2044a014c13d0e0e244c35b8209012d001e38a897f09fa1c5c003870d00361abc2d6870f0b2a01d438381430046007e368801d81d21f1c1d4841b03c5001e4bf87170e2a13f4388848700360f14003839f003a1c3c20c801f0b3a05842d7840f0d8a1b1c389880b0d3612ec49187f302b61c2200fc97f0e2e001c1cf801d0e1e1c1c04783c5013e1b1432f871509fa050c00981730da1007600d84070b5a03641c38583123e15fa003c56d12fe1c5c38a84fd0036001c387801d0e0e023c00f88d70289007e383808f004a050a00ec5ad080e0ecc4b440078ada25fc38b871509fa1c44243801b083216742c586c50d8e202c34d80070b5e103c38984bb0fe61c241da815b1245001e2b684190e2a13f42ce858b0d8a197c3138707000e076c36840078e2a25fc38b84fd0b3a001c0a1401b803e1b4438583a500061c343f4801f0e2200f438586d1005e00741b584530072006c005803f0e2e1c1c1f280290aea08b409784c70bba176c04586c50846014c0de84250bcd006e00e86d10e160dac01e871108a61c544bf848709fa1c5c2d680550e0e06f41ea86c50d861b1c33e8653101617ac3b3869b10ce21bc082837d06f6011c00d881880730dac22986f30d4a010c02485eb0bc615141f283e70d8a193c30b871702be002c04489a300ce0f1c01c401d8da21c2c01e87110b2a023c383804b0e2a25fc2438717047a1c4c25d80550de61a940b2856f0dc200743844055847a05aa025c36b0e22114c005871707ca00fc37986a50086178c1cf8617092a22a40af403f842a19fc01f40438de61a9402485e30c9e0df2017c70f005e16742cc8026805f1c3c1f08419075e00bc133836b08a6010c4448423033e268c2f4800b01161c5c35c80a503821a9403f4043875e10641f0836b0d8a1b0c364808b0c761d9c33a85ff11ce01ec04d8092805f1c3c3838275125e1ada00fc7110e16000c386802f0e120f04210803d00861c1c04787e906d6114c3e280a10de6086c00f87170016001c039401f8e2225fc00f849f0e1e16dc2b140438e1a0dac38887e9006600fe017870880671c44229821f02821c544bf848709fa1c5c2d7804b10f61a942e586e0805f108422984890cda161c1f284fd004f023438b40058862009c005849702821c5c4c5894b0e120ee4002873f0e16166406d80630cb9009e38a802f0e16000c38683e1043e10c42ce84fd0fd21064042858b0e121b1436180eb0ca61ad431d818d0b5e009c38b402f8e2a0244015c59d0e1210c402f83a70e2e04b403a870c8027001c38b80250e1e1c1c38a85a900461c341108419013e02b436286c3073e0ee432986b50c76009c38540078e0e023c012870f00461c34005809f0d8a197c00980d70e120244027800680271c1c04780230e1a0094387800b013e1b14405871509fa1c440df8867058604d401282210312004c1e084a505de05f401781cc804b1c1c011870d006a004438a808f09fa009438b85ad00b206f443d849d0d8a202c0c440258e0e023c0088571004a00f438583e50e2a25fc27e891301de25bc0634025802222f438b8715006a1c1c4bf84fd012206f407787090d8a1bcc24681170c4e0dc40194023800600ac1dc86f301561c1c0118717004a079c021809c804b1bcc38b8707011e1c3c04e841b008605e404340238772016c1108023007e0ffc04a88cf0d0e136c012824500aa))) (q (q (ReplayFast.packedGroup 4 0x23c02e40098e12003c38580030e1a0dac01e800700121c5400584970e2e0f9400680d311ae1b4400b83a305960e6c32e86610c3a1df40228803052e1bcc05880210e261b8422d8964801b001c007870f000a0f0c003870f000a002438a85b9092e12542b182150871002601280070012034c1df849d0031002638482cb001e1c2c001870d06d6001c36880170d12006c32e849d001208740108619001a1bcc087815e80371c2436886e10596123409e86890cc213f41f6400f80361b8400787070046001c048870900a201f4368400f8046006c370800f0e2a123c09e8007003e02443688709004e0ecc0f280e309fa1c3401682cb075610840b74027800e02440078715004b00ac387402380361b8400787150de60074383801f0da2008c003401f8036001c1dc800501220064387401d89fa123c2cf80a2801f00743798007092e006c370813d01221c24028849105961b4446b820d001e0eac0a986090c82053c07c82dc803b002c38b8007092e006c370813d003a007c368802380da0244384401f8772252a00ec7071226010200dc01b04321a9437982210da20874383801f0e2a007438780351226167c27e81b2803f1b44383800b02121c5a00dc00701221c2400d8595003e002c2dc85b70e2e262c38389130e1e041c0bb86d106e2) (ReplayFast.packedGroup 3 0xc386803d0e7e167403c81f8800b001c004849b0016034c002870e801700241e080010a26001c24d87070026003400580150de6086c02785bd0ac50056370801d00010036007800308421c32005c7070002144c00986e1041204f4247803509fa023c3e28169002900060038009001e000c386870b007a1c5400584210e2e262c1f2800d00ee050438380990d6e051c04386c30972000424c803703190036007870b0da2003438780030e1a002c38b8421015e197432f861d0d6a06ea006c00f00061c34385800b0e2e0f94003800909360eec2db85630baa1bcc10c8036801300243838709001e000c386870b1226)) (q (ReplayFast.packedGroup 2 0x10643d5809e801b002c38380050da20004003803509fa023c0068913037a082c36286271016004c07786e08027123c3ba8541102900360058707011e000400286d1001e000c386870b0de6200c31781f88017001400380090936003c001870b00160eec33b81e500c1002e007870b000a1b4438783af0002) (q (ReplayFast.packedGroup 1 0x41f283e10e2e1c3c2d681df0cee1c4c383845b011e066c48986a5035500060008513001e000c386870b000a1b440058707001a1c3c1d780ed0022) (ReplayFast.packedGroup 0 0x1c007803d0e16000c38680090936))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1206618 : (runProg 6 (evenMask 217) (s1206618,get4 s1206618 0) p1206618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h29 h60 h93 h123
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3911 u29 29) u93 93)
  have u66 := (R (R Z3912 u29 29) u93 93)
  have u3 := (R (R Z3951 u29 29) u93 93)
  have u67 := (R (R Z3952 u29 29) u93 93)
  have u8 := (R (R Z3987 u29 29) u93 93)
  have u72 := (R (R Z3988 u29 29) u93 93)
  have u124 := (R (R (R Z4087 u29 29) u60 60) u93 93)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4063 u29 29) u91 91) u93 93)
  have u43 := (R (R (R Z4080 u29 29) u93 93) u107 107)
  have u51 := (R (R (R Z4084 u29 29) u93 93) u115 115)
  have u63 := (R (R (R Z4089 u29 29) u93 93) u127 127)
  have good : Claims4 f s1206618 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1375,Z2362,Z3446⟩,⟨Z566,Z1636,(R (R u51 Z2618 51) u59 59),Z3783⟩,⟨(R Z791 u72 72),Z1892,(R u63 (R u51 Z2817 51) 63),Z4058⟩,⟨(R u70 Z1091 70),Z2154,(R (R Z3206 u122 122) u125 125),(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z278 70),(R u124 Z1421 124),(R u63 (R u43 Z2394 43) 63),Z3570⟩,⟨Z633,Z1707,(R u124 Z2691 124),Z3835⟩,⟨Z875,(R u70 Z1947 70),Z2901,Z4098⟩,⟨(R u71 Z1139 71),(R u43 Z2224 43),(R u63 Z3274 63),(R u71 Z1139 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1525,Z2470,Z3652⟩,⟨(R u70 Z677 70),(R Z1745 u66 66),Z2764,Z3881⟩,⟨(R u51 (R u27 Z916 27) 51),(R u71 Z1997 71),(R u57 Z2927 57),Z4133⟩,⟨Z1198,(R u124 Z2269 124),Z3318,Z1198⟩⟩,⟨⟨(R Z469 u66 66),(R (R (R Z1583 u91 91) u93 93) u127 127),(R u57 Z2505 57),Z3721⟩,⟨(R u71 Z729 71),Z1837,Z2791,(R (R Z4034 u29 29) u93 93)⟩,⟨Z1002,Z2054,(R u124 Z3098 124),Z1002⟩,⟨Z1290,Z2330,Z3378,Z1290⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u27 Z1380 27),Z2369,Z3508⟩,⟨Z574,(R u1 Z1647 1),(R u51 Z2650 51),Z3789⟩,⟨(R u65 Z821 65),(R u6 Z1915 6),Z2836,(R (R Z4078 u29 29) u93 93)⟩,⟨(R u70 Z1099 70),(R (R Z2166 u105 105) u122 122),(R u63 Z3219 63),(R u70 Z1099 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1494,(R u63 (R u43 Z2401 43) 63),Z3577⟩,⟨(R u6 Z648 6),Z1722,Z2700,Z3841⟩,⟨Z884,Z1952,Z2906,Z4105⟩,⟨(R u71 Z1150 71),(R u43 Z2230 43),Z3284,(R u71 Z1150 71)⟩⟩,⟨⟨Z437,(R Z1530 u93 93),Z2483,Z3689⟩,⟨(R u7 Z695 7),(R u51 Z1752 51),Z2771,Z3885⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R u71 Z2003 71),(R u57 Z2952 57),Z4143⟩,⟨(R Z1210 u72 72),Z2297,Z3328,(R Z1210 u72 72)⟩⟩,⟨⟨(R u27 Z480 27),Z1589,Z2563,Z3735⟩,⟨Z749,Z1846,Z2796,Z4040⟩,⟨Z1037,(R u57 (R u43 Z2067 43) 57),(R u57 Z3111 57),Z1037⟩,⟨Z1294,Z2341,Z3385,Z1294⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1387,Z2377,Z3524⟩,⟨Z579,(R u65 Z1673 65),(R u51 Z2657 51),Z3817⟩,⟨Z854,(R u6 Z1924 6),(R (R Z2858 u115 115) u127 127),(R (R Z4083 u29 29) u93 93)⟩,⟨Z1105,(R u43 Z2175 43),(R u63 (R Z3236 u59 59) 63),Z1105⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1500,Z2435,Z3602⟩,⟨(R u70 Z661 70),Z1730,(R (R Z2747 u113 113) u125 125),Z3868⟩,⟨(R Z894 u66 66),(R u7 Z1971 7),Z2911,Z4111⟩,⟨(R u71 Z1156 71),Z2260,Z3304,(R u71 Z1156 71)⟩⟩,⟨⟨Z451,(R u27 Z1539 27),Z2487,Z3708⟩,⟨(R u7 Z706 7),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2782,(R (R Z4018 u29 29) u93 93)⟩,⟨Z976,Z2023,(R u57 Z2956 57),Z4151⟩,⟨(R Z1215 u72 72),Z2311,Z3337,(R Z1215 u72 72)⟩⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z1614,Z2583,Z3759⟩,⟨Z777,Z1850,Z2802,Z4046⟩,⟨(R (R Z1056 u69 69) u93 93),(R u57 (R u43 Z2076 43) 57),Z3158,(R (R Z1056 u69 69) u93 93)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2346,Z3412,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u124 Z1416 124),(R u63 Z2385 63),Z3564⟩,⟨Z613,Z1695,Z2686,Z3828⟩,⟨(R Z866 u2 2),(R u70 Z1940 70),Z2884,Z4091⟩,⟨(R u7 Z1120 7),(R (R u43 Z2193 43) u59 59),(R u63 Z3267 63),(R u7 Z1120 7)⟩⟩,⟨⟨Z391,Z1519,Z2462,Z3620⟩,⟨(R u70 Z670 70),(R Z1741 u66 66),Z2753,Z3876⟩,⟨(R u51 Z902 51),(R u7 Z1978 7),(R u57 Z2923 57),Z4118⟩,⟨(R Z1184 u8 8),(R u124 Z2265 124),(R u124 Z3308 124),(R Z1184 u8 8)⟩⟩,⟨⟨Z459,(R u63 Z1544 63),(R u57 Z2497 57),Z3715⟩,⟨(R u71 Z721 71),Z1814,Z2786,Z4024⟩,⟨Z998,Z2043,(R u124 (R u123 Z3087 123) 124),Z998⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z2326 u125 125),Z3372,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨Z528,Z1625,(R (R Z2592 u113 113) u122 122),Z3775⟩,⟨(R Z786 u72 72),(R Z1876 u5 5),(R u51 Z2807 51),Z4052⟩,⟨(R u6 Z1074 6),Z2126,Z3181,(R u6 Z1074 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z2358,Z3437,(R (R u27 Z1344 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u27 Z1376 27),Z2363,Z3486⟩,⟨Z567,Z1637,(R (R u51 Z2619 51) u59 59),Z3784⟩,⟨(R u1 Z795 1),Z1895,(R u63 (R u51 Z2823 51) 63),Z4059⟩,⟨(R u70 Z1093 70),Z2158,(R (R Z3207 u122 122) u125 125),(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1422 u91 91),(R u63 Z2396 63),Z3572⟩,⟨(R u6 Z638 6),Z1710,Z2692,Z3837⟩,⟨Z876,(R u70 Z1949 70),Z2902,Z4100⟩,⟨(R u71 Z1142 71),(R u43 Z2225 43),Z3278,(R u71 Z1142 71)⟩⟩,⟨⟨Z421,Z1526,Z2471,Z3658⟩,⟨(R u70 Z679 70),Z1746,Z2766,Z3882⟩,⟨Z925,(R u71 Z1999 71),(R u57 Z2928 57),Z4135⟩,⟨Z1200,(R Z2271 u107 107),Z3319,Z1200⟩⟩,⟨⟨(R Z472 u66 66),(R (R Z1584 u93 93) u127 127),(R u57 Z2506 57),Z3722⟩,⟨(R u71 Z730 71),Z1838,Z2792,Z4036⟩,⟨Z1003,(R Z2059 u72 72),(R u124 (R Z3104 u122 122) 124),Z1003⟩,⟨Z1291,Z2334,Z3380,Z1291⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u27 Z1381 27),Z2371,Z3509⟩,⟨Z575,(R u1 Z1656 1),(R u51 Z2651 51),Z3791⟩,⟨(R u65 Z824 65),(R u6 Z1918 6),(R (R Z2853 u115 115) u127 127),(R (R Z4079 u29 29) u93 93)⟩,⟨(R u70 Z1100 70),(R (R Z2167 u105 105) u122 122),(R u63 (R Z3232 u59 59) 63),(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1496,Z2410,Z3578⟩,⟨(R u6 Z650 6),Z1724,Z2703,Z3854⟩,⟨Z886,(R u7 Z1962 7),Z2907,Z4106⟩,⟨(R u71 Z1152 71),(R u43 Z2232 43),(R u124 Z3301 124),(R u71 Z1152 71)⟩⟩,⟨⟨Z440,(R Z1531 u93 93),Z2484,Z3692⟩,⟨(R u7 Z700 7),(R u51 (R u43 Z1754 43) 51),Z2776,Z3886⟩,⟨Z952,(R u71 Z2004 71),(R u57 Z2953 57),Z4145⟩,⟨(R Z1212 u72 72),Z2299,Z3331,(R Z1212 u72 72)⟩⟩,⟨⟨(R u43 Z481 43),Z1595,Z2565,Z3737⟩,⟨Z752,Z1847,Z2797,Z4041⟩,⟨Z1043,(R u57 Z2070 57),(R u63 (R u57 Z3116 57) 63),Z1043⟩,⟨Z1295,Z2342,Z3388,Z1295⟩⟩⟩,⟨⟨⟨Z187,Z1389,Z2381,Z3545⟩,⟨(R (R Z601 u5 5) u29 29),(R u65 Z1679 65),Z2660,Z3823⟩,⟨Z858,(R u6 Z1925 6),Z2859,(R (R Z4085 u29 29) u93 93)⟩,⟨Z1110,(R u43 Z2179 43),(R u63 (R Z3237 u59 59) 63),Z1110⟩⟩,⟨⟨(R u1 Z370 1),(R Z1502 u29 29),Z2437,Z3613⟩,⟨(R u70 Z664 70),Z1731,(R (R Z2748 u113 113) u125 125),Z3873⟩,⟨(R Z896 u66 66),(R u7 Z1973 7),(R u57 Z2915 57),Z4114⟩,⟨Z1158,(R u124 Z2261 124),Z3305,Z1158⟩⟩,⟨⟨Z453,(R u27 Z1540 27),(R u57 (R u51 Z2490 51) 57),Z3710⟩,⟨(R u71 Z714 71),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2783,Z4020⟩,⟨Z977,Z2028,(R u124 (R u123 Z3083 123) 124),Z4158⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R Z2323 u105 105) u125 125),Z3339,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1616,(R (R Z2588 u113 113) u122 122),Z3760⟩,⟨Z778,Z1851,Z2804,(R (R Z4049 u29 29) u93 93)⟩,⟨(R u6 Z1069 6),(R u57 (R u43 Z2078 43) 57),Z3172,(R u6 Z1069 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2348,Z3417,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u124 Z1417 124),(R u63 (R u43 Z2388 43) 63),Z3566⟩,⟨Z619,Z1701,(R u124 Z2687 124),Z3829⟩,⟨(R Z868 u2 2),(R u70 Z1941 70),Z2892,Z4094⟩,⟨(R u7 Z1127 7),(R (R u43 Z2194 43) u59 59),(R u63 Z3268 63),(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z396 65),Z1520,Z2465,Z3623⟩,⟨(R u70 Z673 70),(R Z1742 u66 66),Z2754,Z3877⟩,⟨(R u51 Z905 51),(R u71 Z1988 71),(R u57 Z2924 57),Z4119⟩,⟨(R Z1187 u8 8),(R u124 Z2266 124),(R u124 Z3309 124),(R Z1187 u8 8)⟩⟩,⟨⟨Z460,(R u63 (R u27 Z1552 27) 63),(R u57 (R u51 Z2499 51) 57),Z3716⟩,⟨(R u71 Z723 71),Z1820,Z2787,Z4028⟩,⟨Z999,Z2048,(R u124 (R u123 Z3088 123) 124),Z999⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z2327 u105 105) u125 125),Z3373,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨Z551,Z1627,(R u51 Z2607 51),Z3776⟩,⟨(R Z787 u72 72),Z1880,(R u63 Z2808 63),Z4054⟩,⟨(R u6 Z1077 6),Z2138,Z3198,(R u6 Z1077 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z2359,Z3439,(R (R u27 Z1345 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u27 Z1377 27),Z2365,Z3491⟩,⟨Z569,Z1638,Z2647,Z3786⟩,⟨(R u1 Z806 1),(R Z1900 u69 69),(R u63 (R u51 Z2824 51) 63),Z4061⟩,⟨(R u70 Z1095 70),Z2161,(R (R Z3209 u122 122) u125 125),(R u70 Z1095 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1481,(R u63 Z2398 63),Z3574⟩,⟨(R u6 Z641 6),(R Z1716 u2 2),(R u124 Z2693 124),Z3839⟩,⟨Z880,(R u70 Z1950 70),Z2904,Z4102⟩,⟨(R u71 Z1144 71),(R u43 Z2227 43),Z3279,(R u71 Z1144 71)⟩⟩,⟨⟨Z431,(R Z1528 u93 93),Z2479,Z3661⟩,⟨(R u7 Z688 7),(R u43 Z1748 43),Z2768,Z3883⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u71 Z2000 71),(R (R u57 Z2929 57) u59 59),Z4140⟩,⟨Z1204,Z2276,Z3320,Z1204⟩⟩,⟨⟨Z474,(R (R (R Z1586 u91 91) u93 93) u127 127),Z2547,Z3724⟩,⟨(R u71 Z732 71),Z1839,Z2793,Z4037⟩,⟨(R (R Z1028 u5 5) u29 29),(R Z2060 u72 72),(R u63 (R u57 Z3106 57) 63),(R (R Z1028 u5 5) u29 29)⟩,⟨Z1292,Z2335,Z3382,Z1292⟩⟩⟩,⟨⟨⟨Z141,(R u27 Z1383 27),Z2372,Z3512⟩,⟨Z577,Z1661,(R u51 Z2653 51),Z3792⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1920 6),(R (R Z2854 u115 115) u127 127),(R (R Z4081 u29 29) u93 93)⟩,⟨(R u70 Z1102 70),(R (R Z2168 u105 105) u122 122),(R u63 (R Z3233 u59 59) 63),(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1497,Z2412,Z3579⟩,⟨(R u6 Z651 6),Z1725,Z2706,Z3861⟩,⟨Z889,(R u7 Z1967 7),Z2909,Z4108⟩,⟨(R u71 Z1153 71),Z2234,(R u124 Z3302 124),(R u71 Z1153 71)⟩⟩,⟨⟨(R Z442 u2 2),(R Z1532 u93 93),Z2485,Z3696⟩,⟨(R u7 Z703 7),(R u51 (R u43 Z1760 43) 51),Z2780,Z4015⟩,⟨Z973,Z2011,(R u57 Z2954 57),Z4148⟩,⟨(R Z1213 u72 72),Z2301,Z3333,(R Z1213 u72 72)⟩⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z1609,Z2579,Z3756⟩,⟨Z758,Z1848,Z2800,Z4043⟩,⟨(R (R Z1051 u69 69) u93 93),(R u57 Z2072 57),(R u63 (R u57 Z3117 57) 63),(R (R Z1051 u69 69) u93 93)⟩,⟨Z1312,Z2343,Z3390,Z1312⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u124 Z1414 124),Z2382,Z3546⟩,⟨(R (R Z604 u5 5) u29 29),(R (R Z1687 u105 105) u113 113),Z2663,Z3826⟩,⟨Z860,(R u70 Z1935 70),Z2880,(R (R Z4086 u29 29) u93 93)⟩,⟨(R u7 Z1116 7),(R u43 Z2181 43),Z3264,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1505 u29 29),Z2456,Z3616⟩,⟨(R u70 Z667 70),Z1733,(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨Z898,(R u7 Z1976 7),(R u57 Z2916 57),Z4115⟩,⟨Z1163,(R u124 Z2263 124),Z3306,Z1163⟩⟩,⟨⟨Z454,(R u63 (R u27 Z1541 27) 63),(R u57 Z2493 57),Z3712⟩,⟨(R u71 Z717 71),Z1800,Z2784,Z4021⟩,⟨Z989,(R Z2033 u8 8),(R u124 (R u123 Z3084 123) 124),Z4160⟩,⟨(R u57 Z1225 57),(R Z2324 u105 105),Z3341,(R u57 Z1225 57)⟩⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1617,(R (R Z2589 u113 113) u122 122),Z3762⟩,⟨Z781,(R Z1874 u5 5),Z2805,Z4050⟩,⟨(R u6 Z1071 6),(R u57 (R u43 Z2080 43) 57),Z3179,(R u6 Z1071 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2356,Z3432,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u124 Z1419 124),(R u43 Z2389 43),Z3568⟩,⟨(R (R Z627 u69 69) u93 93),Z1704,(R u124 Z2688 124),Z3830⟩,⟨Z872,(R u70 Z1944 70),Z2896,Z4095⟩,⟨(R u7 Z1129 7),(R (R u43 Z2195 43) u59 59),(R u63 Z3272 63),(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z399 65),Z1522,Z2466,Z3632⟩,⟨(R u70 Z674 70),(R Z1743 u66 66),Z2755,Z3878⟩,⟨(R u51 (R u27 Z907 27) 51),(R u71 Z1993 71),(R u57 Z2925 57),Z4121⟩,⟨Z1190,Z2267,(R Z3314 u127 127),Z1190⟩⟩,⟨⟨Z463,(R u63 (R u27 Z1553 27) 63),(R u57 (R u51 Z2502 51) 57),Z3718⟩,⟨(R u71 Z726 71),Z1823,Z2788,Z4030⟩,⟨Z1000,Z2049,(R u124 Z3095 124),Z1000⟩,⟨Z1269,(R (R Z2328 u105 105) u125 125),Z3375,Z1269⟩⟩,⟨⟨Z552,Z1634,(R (R u51 Z2615 51) u59 59),Z3778⟩,⟨(R Z789 u72 72),Z1886,(R u63 (R u51 Z2811 51) 63),Z4055⟩,⟨(R u70 Z1086 70),Z2140,Z3200,(R u70 Z1086 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z2360,Z3441,(R (R u27 Z1346 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u27 Z1378 27),Z2367,Z3495⟩,⟨Z570,Z1639,(R u51 Z2648 51),Z3787⟩,⟨Z814,(R Z1901 u69 69),Z2835,(R (R Z4077 u29 29) u93 93)⟩,⟨(R u70 Z1097 70),(R (R Z2164 u105 105) u122 122),(R Z3210 u122 122),(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 Z296 7),Z1492,(R u63 (R u43 Z2399 43) 63),Z3575⟩,⟨(R u6 Z647 6),Z1721,(R Z2696 u115 115),Z3840⟩,⟨Z882,(R u70 Z1951 70),Z2905,Z4104⟩,⟨(R u71 Z1146 71),(R u43 Z2228 43),Z3280,(R u71 Z1146 71)⟩⟩,⟨⟨Z434,(R Z1529 u93 93),Z2482,Z3670⟩,⟨(R u7 Z694 7),(R u51 Z1749 51),Z2770,Z3884⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R u71 Z2002 71),(R u57 Z2951 57),Z4142⟩,⟨Z1207,Z2280,Z3321,Z1207⟩⟩,⟨⟨(R u27 Z477 27),Z1587,Z2562,Z3733⟩,⟨Z746,Z1842,Z2794,Z4039⟩,⟨Z1034,(R Z2061 u72 72),(R u57 Z3110 57),Z1034⟩,⟨Z1293,Z2336,Z3384,Z1293⟩⟩⟩,⟨⟨⟨Z161,Z1386,Z2374,Z3515⟩,⟨Z578,(R u65 Z1670 65),(R u51 Z2654 51),Z3803⟩,⟨Z845,(R u6 Z1923 6),(R (R Z2857 u115 115) u127 127),(R (R Z4082 u29 29) u93 93)⟩,⟨(R u70 Z1103 70),(R u43 Z2172 43),(R u63 (R Z3234 u59 59) 63),(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1499,(R (R Z2433 u107 107) u127 127),Z3598⟩,⟨(R u6 Z653 6),Z1727,Z2721,Z3866⟩,⟨(R Z892 u66 66),(R u7 Z1968 7),Z2910,Z4109⟩,⟨(R u71 Z1155 71),Z2236,(R u124 Z3303 124),(R u71 Z1155 71)⟩⟩,⟨⟨Z450,Z1534,Z2486,Z3707⟩,⟨(R u7 Z704 7),(R u51 (R u43 Z1763 43) 51),Z2781,Z4016⟩,⟨Z975,Z2022,(R u57 Z2955 57),Z4149⟩,⟨(R Z1214 u72 72),Z2304,Z3335,(R Z1214 u72 72)⟩⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z1610,Z2580,Z3758⟩,⟨Z768,Z1849,Z2801,Z4044⟩,⟨(R (R Z1055 u69 69) u93 93),(R u57 Z2074 57),(R u57 Z3122 57),(R (R Z1055 u69 69) u93 93)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2345,Z3410,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1415,(R u43 Z2383 43),Z3563⟩,⟨Z610,Z1693,(R u124 Z2684 124),Z3827⟩,⟨Z863,(R u70 Z1938 70),Z2881,(R (R Z4088 u29 29) u93 93)⟩,⟨(R u7 Z1118 7),(R (R u43 Z2191 43) u59 59),(R u63 Z3266 63),(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z376 1),Z1518,Z2458,Z3619⟩,⟨(R u70 Z668 70),Z1736,(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨(R u27 Z900 27),(R u7 Z1977 7),(R u57 Z2918 57),Z4116⟩,⟨Z1181,Z2264,(R u124 Z3307 124),Z1181⟩⟩,⟨⟨Z457,(R u63 Z1543 63),(R u57 Z2496 57),Z3713⟩,⟨(R u71 Z720 71),Z1803,Z2785,Z4023⟩,⟨Z994,(R Z2034 u8 8),(R u124 (R u123 Z3086 123) 124),Z4163⟩,⟨(R u57 Z1226 57),(R (R Z2325 u105 105) u125 125),Z3351,(R u57 Z1226 57)⟩⟩,⟨⟨Z527,Z1624,(R (R Z2591 u113 113) u122 122),Z3763⟩,⟨Z784,(R Z1875 u5 5),Z2806,Z4051⟩,⟨(R u6 Z1073 6),Z2117,Z3180,(R u6 Z1073 6)⟩,⟨(R Z1321 u122 122),Z2357,Z3433,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u124 Z1420 124),(R u63 Z2392 63),Z3569⟩,⟨(R (R Z630 u69 69) u93 93),Z1705,(R u124 Z2690 124),Z3833⟩,⟨Z873,(R u70 Z1946 70),Z2897,Z4097⟩,⟨(R u7 Z1130 7),Z2223,(R u63 Z3273 63),(R u7 Z1130 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1523,Z2468,Z3641⟩,⟨(R u70 Z676 70),(R Z1744 u66 66),Z2758,Z3880⟩,⟨(R u51 (R u27 Z913 27) 51),(R u71 Z1994 71),(R u57 Z2926 57),Z4132⟩,⟨Z1191,(R u124 Z2268 124),Z3317,Z1191⟩⟩,⟨⟨Z466,(R (R (R Z1582 u91 91) u93 93) u127 127),(R u57 (R u51 Z2503 51) 57),Z3719⟩,⟨(R u71 Z727 71),Z1836,Z2790,Z4032⟩,⟨Z1001,Z2051,(R u124 Z3096 124),Z1001⟩,⟨Z1275,Z2329,Z3376,Z1275⟩⟩,⟨⟨Z561,Z1635,(R (R u51 Z2616 51) u59 59),Z3780⟩,⟨(R Z790 u72 72),Z1889,(R u51 Z2812 51),Z4056⟩,⟨(R u70 Z1089 70),Z2141,(R (R Z3205 u122 122) u125 125),(R u70 Z1089 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z2361,Z3445,(R (R u27 Z1347 27) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1206618 ok1206618)
