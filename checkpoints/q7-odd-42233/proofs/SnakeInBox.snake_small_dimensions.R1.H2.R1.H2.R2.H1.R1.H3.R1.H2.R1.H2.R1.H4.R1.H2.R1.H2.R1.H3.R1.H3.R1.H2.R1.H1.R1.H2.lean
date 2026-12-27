import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1105937) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 128106595131529) (lf 132507057823917)) (node (node (lf 270353) (lf 2080913) (lf 270353) (lf 270353)) (lf 12685090997) (lf 1531272257522401300) (lf 140754602934462)) (node (node (lf 7969822190145161576596) (lf 15302344804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738221977645) (lf 120960977551514) (lf 3211553)) (node (node (lf 55528088969251) (lf 16913317990) (lf 55528088969251) (lf 55528088969251)) (lf 13624713411) (lf 9445746396616225063072) (lf 3424613))) (node (node (node (lf 303109) (lf 14362402902) (lf 303109) (lf 303109)) (lf 15906250925) (lf 6241755205) (lf 141303419347177)) (node (node (lf 46730922074131) (lf 98967321215016) (lf 46730922074131) (lf 46730922074131)) (lf 104465886920854) (lf 122610110881943) (lf 141304358904001)) (node (node (lf 6241361941) (lf 17047224384) (lf 6241361941) (lf 6241361941)) (lf 139101174472877) (lf 139103322218701) (lf 3375413)) (node (lf 125906229469349) (lf 117111747289283) (lf 15571148998) (lf 3473785))) (node (node (node (lf 79790579942186610048679940) (lf 2080903) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226795) (lf 647239) (lf 2072757)) (node (node (lf 47832447000599) (lf 12483723316) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 66526426882073) (lf 3350935)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 140202833862815) (lf 3547567)) (node (lf 100616656707747) (lf 98530627489893313900199942) (lf 62129454227529) (lf 11275378728))) (node (node (node (lf 1679533) (lf 14362484822) (lf 1679533) (lf 1679533)) (lf 106114751766697) (lf 123709085573321) (lf 141303956185273)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 119311441666201) (lf 3326221)) (node (node (lf 87046200935750735069642768) (lf 16644784248) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 96718788228421268019740704) (lf 106390194929471084095537184) (lf 3473749)) (node (lf 57727649128487) (lf 8486466157489704943750) (lf 136904835915977) (lf 1785989)))) (node (node (node (node (lf 1335429) (lf 12080021511) (lf 1335429) (lf 1335429)) (lf 95669055742114) (lf 7969930299079227113608) (lf 1135039063399366828)) (node (node (lf 1319057) (lf 12483493912) (lf 1319057) (lf 1319057)) (lf 1499191) (lf 14564368533) (lf 70926621089889)) (node (node (lf 1269787) (lf 2064570) (lf 1269787) (lf 1269787)) (lf 106115557187765) (lf 53332555767837) (lf 3195173)) (node (node (lf 29140078370853) (lf 17047617648) (lf 29140078370853) (lf 29140078370853)) (lf 46734143692867) (lf 1603338648727093284) (lf 3359079))) (node (node (node (lf 1351813) (lf 15033491552) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 15906480331) (lf 1153054011597586640)) (node (node (lf 46732801155093) (lf 109962437656616) (lf 46732801155093) (lf 46732801155093)) (lf 31339772813337) (lf 118761685827734) (lf 141304224555201)) (node (node (lf 12684861595) (lf 123158724870216) (lf 12684861595) (lf 12684861595)) (lf 9298023808193998979228) (lf 9298167940976408625308) (lf 3522869)) (node (lf 8412526040113757855876) (lf 8412634141899923931268) (lf 127558852591782) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 12080021521) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 14966989007) (lf 1135043460841767092)) (node (node (lf 84022336846697872777953286) (lf 117659824472116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279021593) (lf 66526426865737) (lf 3514795)) (node (node (lf 12819095707) (lf 14631485526) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 140202699612367) (lf 3342661)) (node (lf 127005875314855) (lf 118210990497987) (lf 57731139051561) (lf 12214902838))) (node (node (node (lf 1302673) (lf 15033573472) (lf 1302673) (lf 1302673)) (lf 7084346957107568115856) (lf 132505178579145) (lf 17249050861)) (node (node (lf 48930482233367) (lf 125356540198966) (lf 48930482233367) (lf 48930482233367)) (lf 9150449853405433594008) (lf 123709622493337) (lf 3260687)) (node (node (lf 8264866511433774596240) (lf 126458870415456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197744801) (lf 123710025212121) (lf 3490135)) (node (lf 128104447402149) (lf 99135754527523827993837576) (lf 132506789388489) (lf 15301910628)))) (node (node (node (node (lf 1597575) (lf 1523719) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 8560262142083443753096) (lf 925775)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 1396146674501730326) (lf 990910679573102740) (lf 141304359002361)) (node (node (lf 120409073868947) (lf 117660629778496) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 139103322218715) (lf 3227943)) (node (lf 88253503491431971867082756) (lf 46734412161093) (lf 15638241445) (lf 3441009))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (lf 401455) (lf 14832738501) (lf 1153054011328954544)) (node (node (lf 117110136316053) (lf 123156577386536) (lf 117110136316053) (lf 117110136316053)) (lf 66524816023607) (lf 53332287348821) (lf 9482770504547611443392)) (node (node (lf 12684861589) (lf 136352864600136) (lf 12684861589) (lf 12684861589)) (lf 106115691405495) (lf 123710025195735) (lf 3522871)) (node (lf 30239724216359) (lf 1630279) (lf 66527500755045) (lf 1089543))) (node (node (node (lf 9887797121271134814212) (lf 1523857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 999913480378728646) (lf 1693423836756377656)) (node (node (lf 118208171548823) (lf 126455917625396) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297269) (lf 53332287234073) (lf 3211529)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (lf 7084410014100092207262) (lf 8265145767599913156766) (lf 3342663)) (node (lf 127005875364007) (lf 127008023060679) (lf 66527500509225) (lf 12885991488))) (node (node (node (lf 1433735) (lf 15436226662) (lf 1433735) (lf 1433735)) (lf 8855301943827363070096) (lf 8855446076609906966672) (lf 141304224522429)) (node (node (lf 84628054252200188107194376) (lf 16912924726) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399583387) (lf 9150593986187843240136) (lf 3522835)) (node (node (lf 2617548835) (lf 17047486560) (lf 2617548835) (lf 2617548835)) (lf 9445602264933595545776) (lf 141302345490593) (lf 3375457)) (node (lf 128105521160357) (lf 110514274869385) (lf 132506789159081) (lf 16107217008)))) (node (node (node (node (lf 873787397950718084) (lf 13422878792) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 113263389532354) (lf 843823)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 104465954168998) (lf 1540282755513507862) (lf 141304358969585)) (node (node (lf 2214830101) (lf 126456722931776) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 121510733455517) (lf 3522857)) (node (lf 125905424130211) (lf 97926090784102505085681668) (lf 7047274535) (lf 3375481))) (node (node (node (lf 1237127) (lf 16644104312) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 1695823) (lf 2040021)) (node (node (lf 30238247673875) (lf 136350717116456) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542169) (lf 53332287348809) (lf 3195139)) (node (node (lf 4228112407) (lf 14631469140) (lf 4228112407) (lf 4228112407)) (lf 106115691372719) (lf 123710025162959) (lf 3350935)) (node (lf 56628540137507) (lf 56630687899719) (lf 66527500755017) (lf 1187973))) (node (node (node (lf 1286277) (lf 13422960712) (lf 1286277) (lf 1286277)) (lf 132503030849709) (lf 53331750395977) (lf 17249018073)) (node (node (lf 6715326495144419672198) (lf 17047126068) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107875993) (lf 119311441764553) (lf 3195149)) (node (node (lf 53328528777241) (lf 15034171488) (lf 53328528777241) (lf 53328528777241)) (lf 35738356260897) (lf 53332690051105) (lf 3211601)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 128108608659625) (lf 14228168788))) (node (node (node (lf 1695919) (lf 16644186232) (lf 1695919) (lf 1695919)) (lf 11363464596172608667668) (lf 51132995510293) (lf 141304358756543)) (node (node (lf 119309428007063) (lf 14228602964) (lf 119309428007063) (lf 119309428007063)) (lf 855787295844155546) (lf 122610245001371) (lf 3375385)) (node (node (lf 11476983971) (lf 16913301604) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 8302034753247350751392) (lf 3490145)) (node (lf 8560118009301034123428) (lf 128107668906183) (lf 9150634525732254580904) (lf 2064517))))) (node (node (node (node (node (lf 548899) (lf 1187975) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 128107668971721) (lf 139104396091597)) (node (node (lf 401425) (lf 92369177608216) (lf 401425) (lf 401425)) (lf 103915996881045) (lf 14832836821) (lf 140754602934462)) (node (node (lf 7969822186296669536392) (lf 15436562534) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221977629) (lf 122060489179290) (lf 3244321)) (node (node (lf 29140078338083) (lf 17047535718) (lf 29140078338083) (lf 29140078338083)) (lf 13624729795) (lf 1876069) (lf 3457381))) (node (node (node (lf 565253) (lf 1785863) (lf 565253) (lf 565253)) (lf 12684992677) (lf 14027432139) (lf 132507057856721)) (node (node (lf 46731190509587) (lf 100066832859176) (lf 46731190509587) (lf 46731190509587)) (lf 1515577) (lf 122609976533143) (lf 141304358772929)) (node (node (lf 6241624093) (lf 116561655005256) (lf 6241624093) (lf 6241624093)) (lf 139101174472861) (lf 139103322218653) (lf 3391797)) (node (lf 8412490009117514285188) (lf 117111747322053) (lf 15571148966) (lf 3506553))) (node (node (node (lf 79791760533807327459983364) (lf 10201735192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 778319) (lf 1876181)) (node (node (lf 47830836371475) (lf 105565196386356) (lf 47830836371475) (lf 47830836371475)) (lf 35737953443865) (lf 53332287332425) (lf 3416479)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 122610245099727) (lf 3391811)) (node (lf 127004935774371) (lf 98531217785703672605851654) (lf 62129454227497) (lf 12080021509))) (node (node (node (lf 918828892453732484) (lf 1785873) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030833321) (lf 132505178595529) (lf 141303956054201)) (node (node (lf 18143619768341) (lf 117659958689846) (lf 18143619768341) (lf 18143619768341)) (lf 101716973658265) (lf 136903762043033) (lf 3162383)) (node (node (lf 106113677893785) (lf 2064602) (lf 106113677893785) (lf 106113677893785)) (lf 96718788228420168508112928) (lf 106390194929471084095471648) (lf 3490133)) (node (lf 89464347826477860678582308) (lf 1646665) (lf 136904835915945) (lf 15033171973)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (lf 102266259734699) (lf 8560226109437932765320) (lf 1080994217999302828)) (node (node (lf 1450129) (lf 105563317338136) (lf 1450129) (lf 1450129)) (lf 34638307581975) (lf 14832804037) (lf 70926621089857)) (node (node (lf 155033153011739) (lf 2080954) (lf 155033153011739) (lf 155033153011739)) (lf 106115557187757) (lf 1567305453124812828) (lf 3227941)) (node (node (lf 55528357437477) (lf 16913465464) (lf 55528357437477) (lf 55528357437477)) (lf 55530236715075) (lf 1603338648727093284) (lf 3457383))) (node (node (node (lf 1613957) (lf 15301640199) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 14027432133) (lf 1153054011597586608)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 66524279136309) (lf 999917878962077846) (lf 141303956119745)) (node (node (lf 14832345243) (lf 125357748158536) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 1826911) (lf 3359031)) (node (lf 1368103) (lf 8412670170696942895236) (lf 15503769766) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 12080783412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446959) (lf 13893198023) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 14631206964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719541) (lf 48933972287513) (lf 3547567)) (node (node (lf 14966579355) (lf 123159664394326) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 140202699612319) (lf 3162439)) (node (lf 100617059360931) (lf 127007083520195) (lf 66528037642313) (lf 1523717))) (node (node (node (lf 1433745) (lf 15301640209) (lf 1433745) (lf 1433745)) (lf 8855234388183685070992) (lf 132506252353741) (lf 17249050845)) (node (node (lf 84628054252200188107210772) (lf 126456051843126) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405299277976) (lf 119311307448473) (lf 3293455)) (node (node (lf 8265006124671624773776) (lf 131956428636256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197728441) (lf 141302345490653) (lf 3277149)) (node (lf 128105521160359) (lf 99135754527527676485877768) (lf 132506789388457) (lf 15435874309)))) (node (node (node (node (lf 1335443) (lf 1523847) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 120410416455883) (lf 925743)) (node (node (lf 1234000593027235859) (lf 14630977560) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11437260579666835849238) (lf 1761367) (lf 141304359002353)) (node (node (lf 837756402579759250) (lf 14631305280) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 123709890977949) (lf 3309863)) (node (lf 88255274378863047984037892) (lf 55530505183301) (lf 128108474179749) (lf 3457393))) (node (node (node (lf 319495) (lf 16107044871) (lf 319495) (lf 319495)) (lf 4228243495) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 6641530511650192507012) (lf 125355600674856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136297) (lf 48934106603593) (lf 9482761497348356702400)) (node (node (lf 14832607389) (lf 16913072200) (lf 14832607389) (lf 14832607389)) (lf 106115691405487) (lf 123710025195727) (lf 3178813)) (node (lf 56628003282983) (lf 47833655337027) (lf 57731273498697) (lf 1106053))) (node (node (node (lf 1286289) (lf 12885426193) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 1712209) (lf 1693419987324829752)) (node (node (lf 118209782161559) (lf 131953475846196) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719529) (lf 66526963769369) (lf 3227913)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 9371810785588483047582) (lf 9371954918370892693662) (lf 3408201)) (node (lf 6715398561535624495238) (lf 118211393151171) (lf 132506789404901) (lf 13422362629))) (node (node (node (lf 1695879) (lf 16107044881) (lf 1695879) (lf 1695879)) (lf 1482805) (lf 8855446076609906933904) (lf 16980484285)) (node (node (lf 101715094462613) (lf 17047142454) (lf 101715094462613) (lf 101715094462613)) (lf 105015911211163) (lf 9150593986187843240088) (lf 3162391)) (node (node (lf 159431736459299) (lf 126459138850916) (lf 159431736459299) (lf 159431736459299)) (lf 9445602264933595480224) (lf 141302345474265) (lf 3408225)) (node (lf 128105521225897) (lf 119311039013063) (lf 136904835670185) (lf 16643981317)))) (node (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 1679437) (lf 1974385)) (node (node (lf 84672462880915) (lf 136349643374616) (lf 84672462880915) (lf 84672462880915)) (lf 104465954168982) (lf 1540279456911376406) (lf 141304358969569)) (node (node (lf 4093911069) (lf 131954281152576) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 139103053766861) (lf 3178801)) (node (lf 99517413499043) (lf 112713432342723) (lf 6912794663) (lf 3408249))) (node (node (node (lf 1368199) (lf 2064391) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 5436465223) (lf 2039989)) (node (node (lf 47830433718291) (lf 16912810024) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 66526963769431) (lf 3219847)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 140202833862871) (lf 3408193)) (node (lf 56628540203047) (lf 47834057990211) (lf 66527500754985) (lf 10200743941))) (node (node (node (lf 1417349) (lf 14227767313) (lf 1417349) (lf 1417349)) (lf 106114751783081) (lf 62128917192781) (lf 17249018041)) (node (node (lf 7895918115861830975622) (lf 12483739702) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297257) (lf 119311441764505) (lf 3244301)) (node (node (lf 53330676293661) (lf 15302606948) (lf 53330676293661) (lf 53330676293661)) (lf 35738221944865) (lf 53332689952801) (lf 3342673)) (node (lf 1384489) (lf 7896134315035445444742) (lf 136905372803303) (lf 14362001413))) (node (node (node (lf 927837191354318982) (lf 2064401) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674337476644) (lf 1531274456747122756) (lf 17181958366)) (node (node (lf 88520954912905) (lf 14362820694) (lf 88520954912905) (lf 88520954912905)) (lf 103366643761306) (lf 122060556427466) (lf 3408153)) (node (node (lf 93469629776035) (lf 17047519332) (lf 93469629776035) (lf 93469629776035)) (lf 4765294659) (lf 9445746397716005191840) (lf 3514795)) (node (lf 8560081976655523119240) (lf 119310502125705) (lf 9150666052578913616040) (lf 2080773))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201653272) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 119311039013001) (lf 139104396091565)) (node (node (lf 663569) (lf 98966247473176) (lf 663569) (lf 663569)) (lf 12685058197) (lf 121510599237781) (lf 17114579134)) (node (node (lf 7969822190145161576584) (lf 16107651184) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1423172670715166748) (lf 1810525) (lf 3277089)) (node (node (lf 55528357404707) (lf 136355548954736) (lf 55528357404707) (lf 55528357404707)) (lf 111063963566275) (lf 195720049893444) (lf 3506533))) (node (node (node (lf 1122437) (lf 1785991) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 13758980293) (lf 141303419314385)) (node (node (lf 46732801122323) (lf 12483625000) (lf 46732801122323) (lf 46732801122323)) (lf 35737953558581) (lf 122060287959238) (lf 141304224686305)) (node (node (lf 10805813403) (lf 117661166649416) (lf 10805813403) (lf 10805813403)) (lf 7084401006900703232156) (lf 8265136760400524181660) (lf 3473717)) (node (lf 8412526037914533249156) (lf 125908377215173) (lf 127558852591782) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 11274616849) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 855780697969082534) (lf 14027448523) (lf 1876149)) (node (node (lf 47832446984211) (lf 109963242962996) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 66526963769429) (lf 3449251)) (node (node (lf 14966595743) (lf 16913170516) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 140202699612375) (lf 3457347)) (node (lf 100617059377319) (lf 98531217821735768159698950) (lf 66527500738633) (lf 12080685108))) (node (node (node (lf 385055) (lf 1786001) (lf 385055) (lf 385055)) (lf 132504104607917) (lf 132506252353743) (lf 136904835801273)) (node (node (lf 31337759301653) (lf 14631223350) (lf 31337759301653) (lf 31337759301653)) (lf 106115288604825) (lf 123709622493385) (lf 3211535)) (node (node (lf 123708011454617) (lf 2080986) (lf 123708011454617) (lf 123708011454617)) (lf 106115691421881) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877828) (lf 128108608430249) (lf 15033475168)))) (node (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (lf 102266125508770) (lf 8560262138234951729288) (lf 1135037413527748780)) (node (node (lf 1712273) (lf 109961363914776) (lf 1712273) (lf 1712273)) (lf 1396149973103861798) (lf 121510330671253) (lf 70926620958785)) (node (node (lf 120409073885339) (lf 109964048269376) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 123709890978005) (lf 3162407)) (node (node (lf 55528894308389) (lf 17047683192) (lf 55528894308389) (lf 55528894308389)) (lf 46734412128323) (lf 195719848296484) (lf 3285391))) (node (node (node (lf 1105927) (lf 15301927012) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 14832771277) (lf 1085497268139327664)) (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558569) (lf 122060220711062) (lf 141303419248833)) (node (node (lf 10805813397) (lf 126457259802696) (lf 10805813397) (lf 10805813397)) (lf 35738356211759) (lf 53332690001999) (lf 3408183)) (node (lf 30239321546787) (lf 8412670172895966150788) (lf 1908841) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 12215001142) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416605737) (lf 14966972619) (lf 1693423836756508760)) (node (node (lf 100615582834835) (lf 123157382692916) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974313) (lf 66526426865689) (lf 3383707)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 140202699579599) (lf 3227975)) (node (lf 127005338427555) (lf 118211393167559) (lf 66528037642281) (lf 1523845))) (node (node (node (lf 1695889) (lf 15302008932) (lf 1695889) (lf 1695889)) (lf 8855301943827497320592) (lf 132506252353737) (lf 17249050813)) (node (node (lf 84628054252196339615170568) (lf 131953610063926) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105016045559979) (lf 136904298930377) (lf 3326223)) (node (node (lf 8265006124671624741008) (lf 136354475212896) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 141300197728433) (lf 123710025179297) (lf 3342685)) (node (lf 128104447402121) (lf 99135754527527676485861384) (lf 136904835899593) (lf 15436128358)))) (node (node (node (node (lf 1597587) (lf 12886007872) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 120410282221763) (lf 7584145455)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 105015777091735) (lf 52232641372183) (lf 141304359002337)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 121510733455565) (lf 3375401)) (node (lf 95119098552483) (lf 55531042054213) (lf 1062977070777794724) (lf 3482023))) (node (node (node (lf 581639) (lf 16107233392) (lf 581639) (lf 581639)) (lf 385063) (lf 15906611405) (lf 2072825)) (node (node (lf 7822230220957683957892) (lf 126455112319016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279136281) (lf 66526426882133) (lf 3162371)) (node (node (lf 1302559) (lf 17047289928) (lf 1302559) (lf 1302559)) (lf 106115691405471) (lf 140202833862875) (lf 3195197)) (node (lf 56628540153895) (lf 56629748359235) (lf 57731273498665) (lf 1187845))) (node (node (node (lf 1417361) (lf 12886089792) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 53331750412361) (lf 13872528070709319761976)) (node (node (lf 118209782145171) (lf 136351522422836) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 66526426767385) (lf 3260681)) (node (node (lf 53328528793625) (lf 16913186902) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 1843297) (lf 3424585)) (node (lf 8486285992611741450374) (lf 127007486173379) (lf 136904835916005) (lf 13422862408))) (node (node (node (lf 1433759) (lf 16107315312) (lf 1433759) (lf 1433759)) (lf 31339638464533) (lf 8855446076609772716176) (lf 16980353213)) (node (node (lf 119307280507029) (lf 12886425664) (lf 119307280507029) (lf 119307280507029)) (lf 104466222637226) (lf 9150593986187708924056) (lf 3211543)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 9445602264933327044768) (lf 141302345441441) (lf 3440993)) (node (lf 128104984289417) (lf 128107132035271) (lf 9150666052579048063176) (lf 16644087928)))) (node (node (node (node (lf 73733) (lf 14228185172) (lf 73733) (lf 73733)) (lf 15906218155) (lf 5436448837) (lf 7583965233)) (node (node (lf 1220629) (lf 16912678936) (lf 1220629) (lf 1220629)) (lf 101167352037526) (lf 12617996333166656798742) (lf 141304358969537)) (node (node (lf 6241394717) (lf 136352327729216) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 139103053766813) (lf 3211569)) (node (lf 99517413531813) (lf 117111478853827) (lf 1612345848116068390) (lf 3424633))) (node (node (node (lf 1630343) (lf 2064519) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 6376005711) (lf 2072805)) (node (node (lf 30238650343447) (lf 17047027752) (lf 30238650343447) (lf 30238650343447)) (lf 31339638497305) (lf 53332287348761) (lf 3227907)) (node (node (lf 6375858207) (lf 125358553464916) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 123710025162911) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 56630687883331) (lf 57731273269289) (lf 10201636888))) (node (node (node (lf 1417373) (lf 14228267092) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 62128917192777) (lf 16711884985)) (node (node (lf 7896026205551489900678) (lf 105565330604086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297241) (lf 123709622509769) (lf 3260685)) (node (node (lf 53330676293657) (lf 15436824678) (lf 53330676293657) (lf 53330676293657)) (lf 96718788228421268288241712) (lf 53332555735073) (lf 3375445)) (node (lf 26940786663461) (lf 8486430125394151096454) (lf 132506789404873) (lf 14362386518))) (node (node (node (lf 1187857) (lf 2064529) (lf 1187857) (lf 1187857)) (lf 1387141674337476628) (lf 12544200349672429617172) (lf 17181958334)) (node (node (lf 6789122479188201341064) (lf 1786042) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466155389082) (lf 122060556427418) (lf 3490073)) (node (node (lf 1351717) (lf 131956831289446) (lf 1351717) (lf 1351717)) (lf 177026070249539) (lf 9445746397716005126304) (lf 3375461)) (node (lf 8560118005452542083208) (lf 128107132035269) (lf 139104396091621) (lf 2080901))))) (node (node (node (node (node (lf 1204357) (lf 11275395112) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 8560262142083443769540) (lf 1135039063399366860)) (node (node (lf 1187977) (lf 100065759117336) (lf 1187977) (lf 1187977)) (lf 846777897163456660) (lf 14564368581) (lf 2105473)) (node (node (lf 7969822190145161560200) (lf 16644522104) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1423171020843745308) (lf 53332555767885) (lf 3391779)) (node (node (lf 55528894275619) (lf 16913399920) (lf 55528894275619) (lf 55528894275619)) (lf 1613893) (lf 195720049893412) (lf 3539301))) (node (node (node (lf 1220741) (lf 15033171975) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 14832738507) (lf 141303419314353)) (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 31339772813353) (lf 122060287959190) (lf 141304224686273)) (node (node (lf 10537361557) (lf 14631370824) (lf 10537361557) (lf 10537361557)) (lf 9298010295745849426076) (lf 9298154428528259072156) (lf 3506485)) (node (lf 8412526040113556504708) (lf 7822338331541218279556) (lf 127558852591782) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 11275477032) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 14027448519) (lf 1745077)) (node (node (lf 47832447049751) (lf 116560312827956) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 53332287332377) (lf 3482023)) (node (node (lf 10671579287) (lf 17047388244) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 122610245099679) (lf 3490115)) (node (lf 127005338443943) (lf 113812943986883) (lf 66527500738601) (lf 12214255621))) (node (node (node (lf 9961593105864873607174) (lf 15033171985) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 123709085556937) (lf 1153058409375531192)) (node (node (lf 18143619768329) (lf 123157516910646) (lf 18143619768329) (lf 18143619768329)) (lf 9150449853405433594024) (lf 136904298930389) (lf 3244303)) (node (node (lf 7084274890716363292816) (lf 125359358771296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197744825) (lf 106390194929469984315408416) (lf 3408215)) (node (lf 89464347826477860678565896) (lf 99135164195684672269221896) (lf 136905372803301) (lf 15301640197)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 8560262142083443769480) (lf 925799)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 1396149973103861782) (lf 14295802005) (lf 70926084087873)) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 123709890977997) (lf 3211559)) (node (node (lf 55528894341157) (lf 2081020) (lf 55528894341157) (lf 55528894341157)) (lf 55531042021443) (lf 15638241477) (lf 3408241))) (node (node (node (lf 73735) (lf 15435874311) (lf 73735) (lf 73735)) (lf 4228259887) (lf 15906513101) (lf 1153054011597390000)) (node (node (lf 117108525703317) (lf 14631108648) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558553) (lf 1777753) (lf 9482770506747171569856)) (node (node (lf 12684894365) (lf 131954818023496) (lf 12684894365) (lf 12684894365)) (lf 35738356211743) (lf 53332690001951) (lf 3506487)) (node (lf 56627600613411) (lf 8412670172896167501956) (lf 62129454243941) (lf 1105925))) (node (node (node (lf 368669) (lf 1523729) (lf 368669) (lf 368669)) (lf 62126769446957) (lf 14966972615) (lf 1693423836756508728)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974297) (lf 66526963769417) (lf 3178761)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 140202699579551) (lf 3260743)) (node (lf 127005875298467) (lf 127007486189767) (lf 62129453998121) (lf 12885426181))) (node (node (node (lf 1302663) (lf 15435874321) (lf 1302663) (lf 1302663)) (lf 8855301943827497287824) (lf 8265082710607389065360) (lf 141304224653533)) (node (node (lf 84628054252200188107210760) (lf 136351656640566) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105016045559963) (lf 123709622395033) (lf 3490067)) (node (node (lf 8265006124671490523280) (lf 16913268832) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 141300197728417) (lf 123710025113761) (lf 3318163)) (node (lf 128104984289445) (lf 128106595147973) (lf 136905372803273) (lf 16107044869)))) (node (node (node (node (lf 1597603) (lf 13422362631) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 120410416439491) (lf 843855)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 1540282755513507910) (lf 141304359002305)) (node (node (lf 6241361947) (lf 125357211287616) (lf 6241361947) (lf 6241361947)) (lf 139100906021037) (lf 139103053766869) (lf 3457321)) (node (lf 99517145063587) (lf 55531042086981) (lf 1892455) (lf 3252619))) (node (node (node (lf 1122439) (lf 16643981319) (lf 1122439) (lf 1122439)) (lf 516143) (lf 8707854109071898132676) (lf 2040037)) (node (node (lf 1237015) (lf 131952670539816) (lf 1237015) (lf 1237015)) (lf 35737953542185) (lf 48934106603545) (lf 3187075)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 140200686117051) (lf 123710025195679) (lf 3277117)) (node (lf 30239724199971) (lf 47834058006599) (lf 66528037642343) (lf 1089553))) (node (node (node (lf 1679505) (lf 13422362641) (lf 1679505) (lf 1679505)) (lf 97318524526761) (lf 62128917192783) (lf 17249018089)) (node (node (lf 118209782210711) (lf 16912908340) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184567) (lf 123709622509781) (lf 3178765)) (node (node (lf 53330676293663) (lf 17047404630) (lf 53330676293663) (lf 53330676293663)) (lf 35738356260913) (lf 53332690051153) (lf 3457353)) (node (lf 8486322024707362447494) (lf 127008023044291) (lf 128108608659657) (lf 14227767301))) (node (node (node (lf 1695903) (lf 16643981329) (lf 1695903) (lf 1695903)) (lf 33538661720085) (lf 1744981) (lf 1153060608667254972)) (node (node (lf 101715631349911) (lf 13423296584) (lf 101715631349911) (lf 101715631349911)) (lf 104466222637210) (lf 122610379350171) (lf 3277079)) (node (node (lf 11476967587) (lf 136354743648356) (lf 11476967587) (lf 11476967587)) (lf 9445602263833815416992) (lf 9445746397716005191888) (lf 3473761)) (node (lf 6789194545579406164104) (lf 114912455614601) (lf 9150666052579048063144) (lf 2064389)))) (node (node (node (node (lf 172037) (lf 14362001415) (lf 172037) (lf 172037)) (lf 12685025453) (lf 6241787981) (lf 13577380161131920359472)) (node (node (lf 29138736029715) (lf 17046896664) (lf 29138736029715) (lf 29138736029715)) (lf 855785096552431766) (lf 1540282755446259734) (lf 141304358904033)) (node (node (lf 4093878293) (lf 16913006656) (lf 4093878293) (lf 4093878293)) (lf 139101174472885) (lf 139103322218709) (lf 3309873)) (node (lf 125905692598437) (lf 125907571876035) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 2080775) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 6375989319) (lf 2072789)) (node (node (lf 47830836387863) (lf 100067638165556) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119913) (lf 66526426882121) (lf 3285391)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 140202833862863) (lf 3522881)) (node (lf 96218610196643) (lf 56630687948871) (lf 66528037642341) (lf 11274616837))) (node (node (node (lf 1679517) (lf 14362001425) (lf 1679517) (lf 1679517)) (lf 132504104607919) (lf 101553901283135817486237712) (lf 141303956185305)) (node (node (lf 7896026205551422750854) (lf 109963377180726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288703145) (lf 123709622509721) (lf 3293453)) (node (node (lf 87045020344130017658339344) (lf 16107913328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 96718788228421268288241696) (lf 106390194929471084095537232) (lf 3391829)) (node (lf 26940786663433) (lf 8486466157489772093574) (lf 132506789404841) (lf 1785861))) (node (node (node (lf 139273) (lf 2080785) (lf 139273) (lf 139273)) (lf 1387139475112755220) (lf 1531274456747122708) (lf 140754602934462)) (node (node (lf 7969714099905612644488) (lf 15033909344) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 999920078253801626) (lf 3195163)) (node (node (lf 29139809902627) (lf 136354877866086) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 9445746397715736690848) (lf 3391845)) (node (lf 8560118009301034123400) (lf 128107668906181) (lf 132507057823949) (lf 1187847))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x288c4fa87c30042007c13f87230d861e6c327865114f21f6c25d87e314de1fbc2df8a7494f31a1c51189f50f86008400f827f0e461b0c3cd864f0ca202dc50187e3099e1f4c4f987eb14ef16c453ac6430fcd29ce010801f04fd29c6010801f1416194250dca230042007c50d85ad0b6210441d287e694db04142b884a69437282c32749f58d0e288c26b87bb0046007c4fa84af0ca21e6c3d086c30d8e1d7c3ab84810fae13a427587e30fa6286c53687fa93eb1a1c5118023003e27d4328879b0d861d7c2408a1494db1fbc34987f693eb1a1c51184d70f7602dc53687db096a12ec25f87d70fc61f4c0588a6f0fde29c40818101008e05944fa4a719446135c3dd82e105c627d63e789f50f7d29be34f87fa94db288c05b86470fae29ae2628a6994021f8a533ca050f3527d6010801d0b9a094432789f503cd288e51187f294cb06ac14e4a478d9a1d9424b46fd8f5a1d9226bc0b7148e1fcc37e80c10f8e135c16082c714c71f0c3e78a6194961fea26bc4d70042007c52a87c304fe1c9c36487631452297e52d87d694bb0cf433e4a5b8c7e1fda52ac6410fed1cd63d487348dfb291c3f980b70dfa0a8c15a82c71493296c3e34a258d0e19f237ec0b709ae291c3f987db0dfa1f3c52486510d0e1fec512867c9493008c010801f0f361b0c391875f04fe12043e18a158c8e1f5a37ec6fd0ca21a343fd8a150fc51bf6011801f003a1e6c3d186c30d921d7c37e848101e21f5c0ae8a1f94061f8a50dc023003a172c50d46ed836a287a360c0670d821bb2523c4d7016e29541518a470f8e292452dca570f9d29663af87ab0ee5295e52187ca94ab18ec3e180230042007c31c87d704fe28e639386c90ec6120250dc45d07d9135e26b84c1096e28e226bc0b70fb6286c3f984d70ff5286e3ed80b71435294e08882fc94a317fc03147198d961c6251cca390fe5291e1548a469437286c3fd4a4f8fc6280c3eb4a4d804600842c546058c061812525c33d1439292615c8a478c761f0a522c3b90b39290e198829a948307242d14a3f8a9a19ea51ec5b1144128ee121807a8d8b1b143ba47338e660c1251cc6390fad28de3d58722946b14c42534a338f561dfa302c60500c51c564e3871494631dec37e4a1b895e18e43eb84c714361f8a517c6c50f3928b63ce879f0e79135e26684d30fae135c3f146ff8f521bfa515c30f05ed28a6011801f0901289e24087d68e2f1b1c38b4a25866e1f2a511c6350fed288632287e6943f16ec50c4a1d85960a6a26bc4d7143714ec2534a19804200740f2865313eb27d438b4a1786821a0a50ac53b0ca2284e343867a9423143427e47298d961ca2507c32100c52836010801f0ca6282e3cd87ab0e4609fa504c2cd0539281e36487628f0712043b0c7830f2a1d82502c7ab0ebd280e26b8a01894e14ec3fd49ff8f121e624fec0230042162c4fdc9e90ca527e63ce879f0f2127de2a284ac93eb1e543d047118f2e1c424f9c3d113ad169e011801f0b4e0f443cd89d70d861f5c3af848093e30efc221849693df1b9c3a6c7970e99169e2d386530fe5279e16589bc93af136425449d58bba18c24e0c9e70e4526f618f83768b4f0f442f085a6935f0a9c0da827f0b3a1c843c4c7ad0f1126b61ca858a933b1a6433d491590d220a43f2895912de25c44d789bd0cf61a5c3488693122a25b44b589d5022213ec31e89ad133a1a144b3879b06560d1c4eb85bf0d86239c20b877f0032161c0be89c093ab26f44d784fd12b126f64ac89ef09f204444b8882910d227541a485450a5625bc3f2863d0c7e18d433e896712da1a4c336899d12d60bd43cd85bf040e08e436180190efe16141c389bc93df25c4414886912b227541a4896f0cfa19b417b49ed84060be24ebc34b069201ea4d7c96f12b2146c43487e50a3a018c18b882913ae0bd417b8203021e26ba4ebc95910d225c4414834913aa275a4f5c6930cf5275e4b789d712e127a63bf89e78f561e6a4f2c0c7018a27824f1c7950f1527860dc81bb135326a400249af935e01ea4efc34b0a9e1a124eec11109f9276e363878293b3030414749d3893211fc4e9876493af19ac33d49d58a96152403d49d38d9a1d724e6c005031e27324e8c51b00c51b9637286d980a21aee35d86d88d6b1ad400249cf800a273602886b50f4e1b5a4e5c28d13931e644e3c7ad0e5527162df858693871a4433d49c18d160ac44cf87990d9a1cac14681ab02f526fe348867c937b252c49d84b50b7e26f424b87650d9a1e6432686530d0e1a2c1518371122926f61d883849377087417a49b986120bda4dbc3d10949267632088cd0c6a25b434b899d057624524dac395125126ce1e389b1882e0e124d7c97112b215244d6c67b0d0a19ac4d5c2f309f926a603386b90f521b924d3c6e500cd269604e809a9347071403d80870112210c16c8104933b1a54343869312d626944b486910d2e24544ce89a3129526962db864e93471a1c32785ad0b9624a44d0c3d10b41267e2df864e933b267415d86411199267634384930c7e2644328499b857623724ccc2c51145265e4cb894b099e24924cbc4bb097e24a24cac99311ba0aec45f499385560ac446145af932625dc4bf85af1309264e4c989730b6e25d24c9c5b10b7e25f24c8c991132624dc25d893a9327131425a894a9323250c4a984b112d9) (q (ReplayFast.packedGroup 6 0x14d42a2841909e20e0c2f285a094370aec3294a1590fa285418788508daf1b5c0284633811a022c2d685bf0c65285643e8a150f8e220250cc9d710b12856045808906e61a5c4404a0f866e0dca506c1ff03922132500c0a908fd27f62f282c9108d275e2e286b7872a161235ac6b70d6927461dc849693471f3c42647d38fa61e8a319c63310e91f8e2df88748fa7281c23f47cf867a0dd23e3c33710a11efe1c0842507591eee0e481fe8eaf0c8c50746ed839a168a363c2d305311a0e21883a68b9f10c41d645a78b4e173c45485c31255173e2e785c11165169e2d389748b670af401f80f08b4f24bc2e488b68ae315c449685c9116915c62d985b51151135e28e89d086770cfc3414339867a19fa00fca23016e0cec3df87570f9e15c400f41a1879e168200fca2306761efc00f81a10e461b0c3cd86530b8e0ce43f341a1834229cc3e143398c7a1fda00fca23003e295a0d0c4d7003e1f6c51181a1141228520d0c33b0f7e135c4fe87eb0b5a191c3eb8a23003e1f6c4d1875d0d9a1d9426b81a10672168226bc7570f9e135c3dd82e1003e1f6c51180b7096a12ec3eb87e302ca275a00fc7570f9e0cec3df8a23016e007c2b8c2b3057e1f1c53087c2803f288c19d87bf0ae21f4c2e88a01003e194a2b8ca0106761efc51185a70f860afc2b88a1a8b4f1d5c3e7833b0f7e288c05b8a210ae21d5c3e78a0106761efc05b8a0d144602dc3768a190fd606ac2d3401f94460cec3df85d11402135c3dd80b70046007c00e86c694430acc506ca610f8d280651180b71442293c3e9475786761efc51182c5141a1f4c2e887570fb612fc5048a5e8eaf288c3ab868d0fc628043fd475794aa288c19d87bf141a1f4c2e882c509ae1eec05b8023003e007432a86c78f361e8436186c70ebe1d5c1f483b1144e136c2544a55941a1f4c51180b7149f13242678a4e941b0cec3df8a23058a068452a87c3141a1f6c5318a6914b61a3434587d70fc61fbc3fb8a0908da16b42e387e70bfa18a2534c2c514e1298e5118a0d14af1f6c25a8a5e941b288c52a87c306761efc16285711442283251cca0b0ca9288652d87d7016e135c3dd84e114d6288a4feca230b7627f45104a1d8bba168a2b8c33b0f7e288c2d685bb13421faa19dca23016e0cec151857093af02c427481008677288c52a87c306761f6c010801f13ad28263298a6713450cee51184d70f7602dc19d84af09be1f8c5048a1d0ae329542b84a1d867612bc26b87bb09b61f5c011801f14aa1f0c51c8a72940314ec509433b816e28040d08a2314aa1f0c19d82bb055628743e7433b94b61f5c5118a550f861f8c19d87d3099e29cc39386c90ec628a2504ca2309ae1eec15182e305ca1f0c50487ce947b099c1b849f585760f263468650867729543e183c90fb627d451180b714b61f5c4d187630d921c9c51e87cf14e60aac19d4a3d8042007c15d827e943f27a43264a1d8f8e29743fd4a1b941a288a501c1c70b4527d65118021003e0a8c4ebc27f0e4e1b243b18a5f134712d451443c994aa1f0c26b87bb008e068451180b70f6a1ebc27089f5020a040c09683c90fae12a425383d1079a05143f5807b14061f3c0b2825b0fc613144eb89a3055628324ebc7b5003616b42d885b713ae08043f387ef033e11a40314a038f6a02dc26b87bb09c2011c4fa8105020604b4253814506aa28040b549d78b5a16dc3f7825d0c610f2605b84d70f76011c27089f50206041452a87c314461ed43d7801b13e6275c05687eb079a0f242538019028a01ec0df8a030f9e059412d87e303fe17c41fa829d0fde1f1c34482ab1435280e26b87bb016e138408284a7028a040c09687b506aa280c0b549f589ae1eec2708a2314aa1f0c05b82a305ca1f3c4fa87d714d21314504c68d14e127d6151802114aa1f0c511801f09ae1eec13f87230d861e6c17287cf016e27cc3f589f50c9e1a3450f49f594ee288a19cc3b1092e14ac33d87fa8343288c05b89f503421efc15982bf058a298c3e341a1944627d415180b70ae2288c50e87d706721a1c514875f0d861e6c3268a6d144627d41518339143a1f5c3438a290ebe1b0c3cd864d14121f1c15887cf0b5a135c3dd8047147a08040d087e70b7e295a51ec2670c8a1fbc2df87e69413288c05b8a09039228f43f54a6d8fa617145104a578fde1a843fd4a498f2a1d5a2b8c5710f85287653780b713ea0a8c511857185760aac524433b94ae1f1a19cc9f5144602dc3da87af095e15c43eb84c5096a13243f187db0fa629b43df82b3057e0b143e387c30f9e287419d833900f614e41e684aa94db288c2b887d709921f4c25a87db098a1f8c25789f50546135c3dd80b7008e29b22b8c4af13ea288c26b87bb0ae21f6c25d84bf0fc61f4c53c804714e929e61518a2309ae1eec05b81050206059405887cf05761f0a2b8c9f5144615c453ac7bf057e29be32387c28ae302dc25784a9094e113c4fa82a31446135c3dd87b50f5e29bc2b8853d020201ec05887c305760aac3e789a38f8e0ce44d1829e94df02dc25784a9094e113c4fa82a31446135c3dd87b50f5e006c3f184cf0fa60f240238105020604b40a280b1015a05ac03d87c300320da40df82ab053e1f1a4fac687144602dc010801f13ea1f0c13f87230d861e6c32884af14de1f5c26284b50fc628043ed4a6f8d0e) (ReplayFast.packedGroup 6 0x26439f4a858d12131419c885502ba159c22e8a8510b116de2e585b710b11f4e25c87d2954b070c2d14aa389aa19524f3c09d0546041a2dbc08d010e16b42db89e7081d1e4e3ca8792954311741f24a9f8c9a299c23d4a9d851e279414646c385462864361884a8dcf1b9c03346c98a4e022c04486c910960c7c3e3837295370ee424d4527858e0ad41608855109a149c4254a99811a022c2d6863095270b043284a0d8592283442343398d2e0ce23bcc77b0ef12a3600a81110e7d2a2e204885894e70b8c34247718d3a022c044833d05ae0dd228fc6fd0ee10b8e43e8a7305c601b403485170a3e1542539ca7311012a262f188468f9f022c04486970f9d2a161e88a708d8b1a2426785cb0a4a1b1432645258d121174267855e85c7015c02982e3110214ec2a2852494971314326466f811a022c318866f0c5927be2ed863093cf0f4443849d393de019a4dec0a904fd268e26187d388ba157a364c4cd01521f4c32946c38116022415182b1137a21522e8c0d3020915ae26682c70ca1149e045808913cd0b8e440805700a60b8c29485350a4d0b8e17182ed150915a634b87c70cf90b8e42e88610a0a022404385690ad60b8c39785d110f2215425a86cd0d921e6c361875f08fe027407f884301521d8e320884a8d9b022404382a3058e041442146c9811a022c54645d1950a2a6442e88610e5e21e425a82e30a561414045808900ae014c2e888430d9a220429a89a30a4e194c525884b0152274c23f80c10ec62134364833d0e4e0dcc17f827c949716b4046808b01120c7c1bb82df108e18c454446cd896a1e643cd86cd0d861d943af8a8708fe2134054884b14962202542ca9910ba21843978879096a0b8c295850500da01a44348553152621542e8884313462a143cc879b0d9a1b0c3b2875f150e11fc42680a91496212a4d1c08b01120a8c15a89a2950b023404586530ca216b43448a8a8ba312d40468089010e041407f82e505460274423847f0eba1d7c36686c30eca1e6c24b8653076216b42e88a84952712d404480870d1a2a4a54cc85d10c21cbc43c84b505c614ac2828089010e01b4034805700a61a1c2b588690aa614a434b885515272a4c421810501fe0a8c04e8a978fa61942549c2c702ba19442b086c58d8a1e72397c63510f9127e0c6858a85c72174295850500ae014c24f88690a520b8c2f6c63510f10b8e43084b1016e0234044808713a6126404e876505c61b34425875d0f3202a423d89f510860e1c42a810705ca0a8c54b449f816e2174430852b0a0a02340458089010e15ac549884b093e21e425a849913a61d9404e80a90d9a210c3ae8799020e11ec15183870ca616b420888590b962a2a24fc85d0a0a14ac2b58a93109602dc430849f108612dc05489d2893f022404380530f72127c06682dd016a041a24fc0b710ba21840468089010e01a440180570f72213406f8015012a041c1518a990e5e1b243b48499093e12cc1d88859081e17b41d6840895330a3c195867d11012a4e54982e3152b18ec43c42e3816e21840468089010e01a440184b509321d94366875d0f3211ec1c38a9501ba041c15182e3152d2a561c38861096a2a5400a80cd10862a6442c83950c8a21b254cc08d010e01b44018411081216b41f089fd0ca52a5e32988470b5a17442088858952b022404380691006036c06f82cf020d2a4e05b8861013a18ec43c84b513a52a4624c8a8f8dfa1e62546c6530ca216b43458a8b8c6221d2544c5cd10e92a1e0608498950b103c42c4a8381821b343b284988e431c8413e4a818a6a15f253fc39508f529f6045808705b61eea390c6fd0e4129ee0aa8564941b022c04382a3056a283253cca1f0b0d29de4f4858694eb073c2d5473f8832140a365c6cb0e7d29ce2a2886494e3183c4384a6f8d1e117430f4a6d8b62193235fc0510dba1afc39b830694d7142423f4a6993ae21724e4c9c9051d298e1cb858494c30234045863094bf16fc2c24a5b827626a252bc0050e1e1ae63d486b88dcb1b940334a55811a022c02b80550e4618343164a4f842a08441b14a2781820a42511c157065e0d82510c69310f92866045808905760aac4d18854942b02a4240477f82ba1592319c34710a10bb6257887d0c6a190431e8879109621b450a885505760bb431988710b62194c3cd86c30efe288450c8846944316c450dc18d0b0d286644084af10fa1904425863510f2285442a82bb0c7a21b4176863310e216c4329879b0d861dfc31f885d011a022c30788750d2618c42f88a188c6718d443c863d10da18cc2d685bf10ea2204391c08d01161a4c31846338c7a21b431f885d0c82212c31a88790576022c04386530f321e6c36686c30e561dfc2c3817d031a211c31981fb0bca2862319c06b00aa06ac0e181c904122134146832b05ea2142176c88110fa18d443c8641109618f44368a1510aa0aec17f805500a60c94257866d0ce618cc50d879b0d861c8c3cc86cd0eca1cac33a87ff0f6a01f440187b9144221c4511832b05da0bbc1a3884d051e0a3413e827b016e06ac04e817d10ca026c0bd84fd003215141bc886113e22792511c87d0cda19f2510c87d0c6a21e4320884b0c7a21b431f8a1510aa0aec17f805500a60c94257866d0ce618cc50d879b0d861c8c33a806d00ae09ec0c68865108e19f417784fd0a02))) (q (ReplayFast.packedGroup 6 0x1fe43d347978fca1e5a3cac7f50f291e363fe878c8ef71f543bd476f8f8a1dba3b4c7bd0ed11d3e3f6874e8e8f1fa43a347458f821d123a1c7cd0e851d063f087408f730cc4515407b8f7201ea39cc7b70e7100de0128036805b1ec4016470d80361c32402c02915651ece11c8ac8809b00940264049804a0122025c0250095007603f801c808301fc020404580fe011200ec02f003901060178040808b00bc022407b8f6601ea008c01100f5003e007807a801b003403d4019906a0062400c82100311ebe40e80188f57205400c47a9901e00623d3c83d00311e5e41480188f2b20e400c478d908200623bdc81900311dbe40580188ed3201400c474f906200623a3c82d00311d1640380188e87204c00c4741904a006239cc801003101c6038801880df01bc00c403d807a006201dc03b003100de01b8018805b00b400c470d8f5e0062039c073003100e601c801880a31ce402840678ede019a36ec78d0db91af63c686bc8e171e343a746d58f1a1b52002c79700091c263cb870a8da71e5c36947078f521c22379c7a70e191bc63d386f28dd71eac37541738f5605ca049c74101251ba63bd86e88dc31dec37046ef8ef61da21bec7950e8a0df2375c74306f91ba63a3837c82e71c1c0b940938de2024a370c6ef0125019e37580668dbb1ba403340518dc2014236dc6db00a11af636e8050800b1af40024acf856a2b3a24ec4bf0939279601889e493c300cc4f0472b80221caa54cc5b5143528663498a9886771a8419d4a09854628624fac4b514110f1625d89f4819700c40654255810609520afc08102bd0586040816084a7020c1294191804206420c9c0210325032601880c8837b00cc0de43c1806a0f021e1c03507890e6601a83c28087008c1cc401d803a010a020c01d0081117e042845e808b00740224ab384322aca564c08b15911e7e046879e8d0700ac3414a7d8bc629f22e7c02b0b9d11ce046847287c300f41f043db807a0f6a1efc03d07bd0f7601e83dc875700ac1d5404d806e013223ac08d08e911be046846e88e3023423840b3804e02ca05ac027016909ae045826a84d3022c134426f811609ba138c08b04e1059e044816682db02240b64049806e01220b7c08902dd012e01b804a82d302240b440d98072036206dc03901b5037601c80dc83af00ec0eb41d38076074a06fc03901bd0e9e01583a684db022c13641a9805206a20b5c08902d5076601d81d883ab00ec0ea43ad80560eb21d4c02b07510ebe01583ae834f00a40d341a38052068a0d2c02903492aa60448aa8956b009c55a42e3884a0b8a3dfc02b0f7d2b3e26080c113921942566c197033a0822565c4c1150d2b2610b826c958f04cc2948ac580c20ca20b1c16306ed2b0e02381069583080c1224abf827e0bda2dbc5b700cd2af629d867e957714ac340471d846e08d414646df80a21dbc36f442f8c5610bc31846b98d72001235dc25300a21aec38e4ab9845e08b41464ab78c1e24fa55ac097024e02d2559c177034d2ac602380fc955f0bd411f8208955b05e417a4aab8a8a1a12539c3b114e52aa609f812502d127fe2ce89ff0c992a1609282f694e7114c20446678be6199a528c54d0d091826356846d0c6118063008a508c0f181c03086088e971e9c3a54a3b83920a624f3c05f00ba182a24ec5b907721934547849c90071944291c9c104f51486290852300c51f1e29685650876125a192c05f00c20c923d6c5b10c9e27fc2ce479f885e11ba3cec6990cf91d962a2867a8ebf00ec51d46e3869219f2364c82500f519be41c807a8b6f1e9c37142e387021062072c6850cf60cdc35940e38e5e21e443686c901c616b42df866f10e9038e171872f10f22194288886910e2279c2db851710ba124c4c8808d010e14145258a9f10061e6c3ce8799070e0e5442184f30f561e7c3d68859081210443af873d0eca0ec42f285dd08fe126c423887501c60304072884d11020ce4342885506561f1a4f3c689110227ac43a48038b6e219428b885d09261cbc288899110d221e40468089010e14145258a9f0f361e641c383950f561eb442c875f0eca11fc04e82ed081203fc1d88a728f9f06243c5c30104f51b2643285170e5e16dc24985110a0a0b8c43c886913220bb436446c38d2e0a8c36187cf10991d8623d87610b151b2643685b110ba022c044808700d2014c3dc805711021e2c343868d10aa1b2442189e710062a141d687bf002a140c0898337061e0dca401c80314e702dc24d49e78ece1d943d587ad0ebe1e6423f89e70ca5200e044808701fe041404e82d505c20b94426884b14e6211a3c5c5b10b2e124c3ff808d010e01f4034805310061ed40368a6d153e1e843cc8387072a0e3c3ca87ad150a21643c58765081227c42ce849b07c206ac05b89e5002a0e0c426850302262a9e1a382a09517094430f4a85811a021c1d883b915151e063cf87808b6f16dc43c887d05c6270c4404a73831a26ba3e3c25106c11d563cf87548b6f21842db88808e631d0439845b78b6e21d417189eb10f91cfe42180d3109916de17685b68e5700541eb80d9095916de43e88810a0a0b8c432851110d2145c42e85b70d12292c3ce879f0eea1e643d6872b094a129c05b873f01a621343e3885505620a3c1958a728f8f1a5c3e3867e8e7f01a4401806d00ae210c54280d9002a) (q (ReplayFast.packedGroup 6 0x1c743bd838f0bca10341d8849b092e110c0628a5a8ad72ed43d34141804e00940038103020e050406f43598056009c24840e78016002400380e70f4d077e59f86b881cf2dbc3e887c9054a002c0048007178a1e540ef87e514022cc431f87d9015213342b587a31462039c19583590ffa03ac34a80c1157a1f82073c63d0fd21f2431f87d901522dbc3e882a5001600240038bc50f2a077c3f28a010ad61e6c51b827f031a1f043d286cb0f32271c3d08a49099a09cc07082e9004a00a4147828d016e03040d587e103fa07dc2d6824706c2039c3a08531146a12b426e83b115e61f52598c00b0012001c5988bb294031a1c50087fc95272e04371807b06962eba500c00b0012001c3a086f98a6a19ea25ec00b0012001c31f87a683bf002c0048007178a1e543e4827316de038417487d1054a009401484d30d1a057454987990f461e944e38a310d961e9c25e828d06c206ac12381f70e8a077c07880a9176512f6003800900161e9c3fe832b0c7e1f6425e87e115561d0225ec7c9018212f45b787d102ba0a943db801b015203ac37d86f9140a28dc4e386fd140209f41478b410932126c283850916870c045a14bc58016002400386350f4d2dbe5b787fc8e4f02a43934bc3831a17244d64bc183121b625dfc44b0b552ef61728b3697772a3c24d4bb98b7e2ede31e87e8947b1a9c51e4bb5800e002c0048bb38c7e1eba59bc027004a2cda5b7c00b0012001c3d3869716de19f25d8c0c7093103b602280ec975f150433f4bad866e2eae18782f49753136c06c4b7b816e034c5bd4ba785822cc25d2c6970cf52e8e25a847e9743183c3a74b9f8d2a19ea5cec41d083e11ea08ecb9b06be047408c847e9737048c08f847e973306ac02d8025005208ac0d881bb04da1f043f685e503f52e5e2a28740972b096c1224b9388a6187a5c8c5350cfd2e3e22e85668f17063c3c54b8d8016002400385350e8103a60a980b7004e009425780e901fe1ef25c5c47904fd2e26004800700161e9a5c3c46d08212e162e3818d170729dc3274b818a7e27aa5b3cb6316ce05aa5bfcb710fc12df605b815301f92dee59787dc8e4f0634393827e96f3016c012802903fa080411d826c96ef14ac19c87fc893f0e5424f4b7584a2078a5b9c1b503c52dc6013802515f52d3630780188e4312dc0548721150d268e0c685c304a22d3439e835c8a3f274428f89a296df0cdc3e64b6d95ee063c0c38b6b81562da61cb838f139d15b6226850082df05bc0b3856d16cf050c33f4b6581fa2d8e0a2816a96c31a3c3e94b5f831e161a5aec5ef08212d6e1de83bf13512d6659e898896af12dc50a4b5586fe0f825a9c60f1311086e17e821b06512d4617b821b05f92d3e519878e969b1e042c34b4b828a059a5a4c869001e00343cb4b4789fa140c099842700c527360c389cc968700d436c8b42968b051c06c4b43887e04f44d34b41851e08cc1484b3f8766126a59ec60f13052cee2e3864e9673003c0088038966f05940834b35810a01fc1f68856966711ac2c048178c7e205a598c4cd01522a4c4e0c9c104f92cbe25a8498965b16fc4594b2b814a0012594c1650af52c9e1f7837f07512c962e18a1a95d72bac0c6886a964700d4018849a964301443ad49b789ba26da58fc4e103652c761c0842507512c6e1dc83e496331b4c36d4b178766125a58ac15b0242158236ec6dd02c1116e042845a8e0b1c1427d4b13897211743e9811d0ac92c4601f83e88e0b052c280415f82be1b7636e8704961f159420f8560961b07442d54ad1824e025c05948178c8625e2017c035005e2b4440b4b0b87220fb2584c84b001a0044007876e960f12ec4ab4b05827a14b44d34b038b6a162a580c00f0e892bfe007879495fb024424c4afb81a6040a57cc9430c8625da57bc0a508fd2bd62208496814713142db89a715b62a5c23d8397071e1b5c05186b895e70e541f44af18bba2682577c395153d028626285b7134e2b6c54b80a701421b5c1c686b895b32b6c56c47278e4e28c45038725149202a4263803f072a29fc2d9855d07d92bb600e81e495d701fc04181e695d308c411a81e295cf1314328879b140a2b9a23ec5b7134e1b5c56d839708f92b9e2db86e7134e1b5c56d838d000a2b960528a96871b0e3423d4ae382ae0d7a570c0ab04f92b7e008800d00752b7622682e295b7142428386d895af141c56b4ad9898e28020d9c0d3094d06be0d981af13512b5e22c855e95ab034c14d4a47948e1e62569c4550dc92b4622e83ea9593021404085648d9321943644ab38a0e0e5c23d4a2b94560b1415d88a09457229c15f88c29147228c15982bf117d228e45082ab1145220e2a6854f0021116e22d84570dc921064bd85c7117920f60e685aa907317742d04835807a00e42544473889211ca418c44f07c120b6039806f0aa520a60a780da904b209441484cf09aa2252414c92909a62232412c96d11361344498481987461022409c819102520860a780de903b170c2e68976809b021c02642af903a228c1578882903b0b0c1568886903320644a584c11129206625d84d3112120563cb84bb0fc1204e4b68953097a226a407c8cd119212ec46a480b80be044a403c03d007616aa400c15d05860d8a3fcc18b0b0d00663f880188fc31f7440047af8fb21eba3d5c7d10f551ea63e487a88f4f) (ReplayFast.packedGroup 6 0x2dbc3e882a5004e00941968ab916820d8405b8b8083771f2400087dd022e1f940058009000e1e5425d8b6f0fa21a3415286510f461de43cc86fd138e039c3de8273097a1f640dd81db05ce1ae437f832d03620a3237fcb6f0fa21f2415280010fba045c3f284bb0d1a19443cd8a370f9e16243cc89c7146a1e8c3bc8a050f6e1ec400d89a715ce2b6c36c81ad173a0a341e1855e8d7312ec01380250a5a1f1c5be8b2e8377000408b84bd09e21f243ee87e500160024003879509762dbc3e8868d054a19443cc86fd138e1f0435c832d051a06ac0dd8b990fda1e9c37f86f78a5627aa35cc7c116de1f443e482a500021f7408b87e500160024003879509761a34328879b146e12f43ec858909e21e644e38a350f4a1b2c37e874300b6009401486b9051e0a3406281ab0dea1bdc0b881b904f61fb417f85e50f4e07ec37f852b13d61ecc136834905e91bfe2f285a9892e0ec42d446f7897619443cc86fd0f6e1ec400d8ae70a5a125c5ad83bb14ae06f237ac30104f61b56108835c8d73000408b84bd09e22dbc3e887c9054a1f743f2800b0012001c3ca84bb0d1a19443cc86fd06560f0c24b83b10d721d3c33e800b0012001c3d3800b0012001c3498b4c8d73002c00480070bca1d04342854b0a9201ec1f3c1c70b510f0e195852b0d09042e5b787d10f920a9400087dd022e1f9425d868d0ca21e6c51b85890f32271c51a87a50d961bf450287b70f62006c148849909362c1429686ff0dce042c3a68093071a11ec1bd89e107310e363db801b0ab22b6c1808193949e09ea090c4bb0f6e006c13e819308fd024e0528092809f013c181827d06c604845c78254871305ac09f82f70c7e0ca20f0c15302d6050c09f81e0848f1a3425d830302b628b2000c7cd001600240038001048e043c3a042478002091c1a587fc848f000403a805b0012082417e41e196de1f443e482a500160024003835f05fe2bca000c0010ff9064e1808ada8003002c0048007172e0002074c2f701971a44194400194262e245b7811700b205ac0748b870002270c3fa400196de1f44181830101ce1ef431f87d9022e1f943e482a504e61edc01380250036192c26280010ca21e843cc8a49138e0a3c14680b703c203fc07e84e105ce1f540ed84ad076218f43f4839507ca0fa422c8b19008100063258493022e1f9407387bd0f922dbc3e882a504e61edc013802500361314328879b0f421e643d187a5140a28dc52489c70ef21b2c147828d06c202dc0ab80ff01fa138417387d503b6032c00080a515ca120413f8507072a1b6c384819281971edc3d8801b01961bd437b8adb0db21b54385845915ae0e441c680410d720f9c0dc843f078503a65c48b6f022e01640b58b870926045c3f280e70f7a1f245b787d1054a1edc01380250016002400d8007048e0a3c05b80ff095e138c26d87950fb219443cd87a5146e1b2c13d827d06be0d7407482110122055c56d86f50195091e3f2800b0012001c39887a50c6a1e5432884c5176503a608b87e516de1f443e482a506be055c1ae849301ce1ef41398027004a002c0048007016e03a407f80fd09c6138426d82e70f2a1f543ec81db0ca22b943cd8799019628dc4e386f504f60a34383821102e207845778192822f002c00480070f4e1ff4003800b0012045c3f0853b173d045e08b87fd171a058634d867a822f12f43ec87c90926155407387bd16de1f44152800b0012001c3ca84b5022e13bc3ea87fd1616194c3cd87990f4a28dc4e386cb0b1228d41c4832d15722a4c0b087010e061b4c1234a938016002400383610d0e1a2c3f887a715261d0a51ac2a5065e031c147438996de1f443e482a5097a1f640058009000e1e5425a849301ce1ef408b84ef0ffa2c2c32987990dfa1e8452487d50f6e1ec41c489a7076e125c21e83e5072a28d21c4cb6f0fa21f2415284bd0fb2002c00480070f2a12d424980e70f7a045c27787fd1616194c3cd8a370b121e6437e87a114921f543db87b10036091c36786d30b6e0edc24b849b087a03141f2839107121b6c35c8301030609ea2c4c30315c1091e25a86530f36281451987b70016002400d8007048e0c043d386d90722120413b8589176d2c2e3ea800b0b5a16e42e587ed0fe216841ed853f083f1a7c33d4247896a194c3cd87a1146e292413e827b014a1edc3d8801b048e1ae40bf818300822c2a123c7b700360e241d9847b07ca0fa420f8bc10081077e3d8801b051605c40ef41e1848e06ac01280290b5a07840fd87c0945b1944516835e96171b645ce8b0a970f0cac3424b8182a603fa59fc653151e2742598c4930016002400380df028e0534579c2f70e85045e0058009000e045c51ac7e9028318f43d3411784e62dbc07387bd0926050417384bd0016002400387950fa2160c3248a35022e1a1c34587f114b71ff454987cc822f12f43ec84b50f922dbc3e882a50ca21e6c51981170b0d28d60058009000e2ee42e287f114021dea08bc4bd022e1f62500c02b004a17c45c341178f922dbc3e882a5096a19443cd8187031e1e6437e89c714661e943db87b10016002400d800714021d3c4f885850e3a0e5c1c78a9d065e1b9c4d380050db2029457280c5022e024a500c18716de1f443e482a5096a19443cc86fd138e1e6c51987b70f6200ac012800b0012006c00389d70b0a)))) (q (q (ReplayFast.packedGroup 6 0x120202cc00700160024000802900b20b343b782cb0fa20b6c3ca82d90ed212f43ec81410fd207740ed8a6d0f361e8c5188a37015202fc2c48a330b622a5c2c281410fd21edc00d8397072a1b6435e86d10ed60114078815d0a1502ee3db87b100361b5c36c86b50da202ec07640bf8602063c13c40598dfe1f740058009000e1d1416587d102821fa4015802500b21f94136847703c21e5453687a10f321e8c52486fd0ef206bc3b484f302ba0e343bd80bf092e29cc2b240bf8016001c00481410fd21d1437f87dd04da07843ca8a6d0f4229240d78769071a1dec23b805909e6165c01580250a561ff405f83b1081210342fb86250cf5078637f87dd04da01643f2800b0012001c3a282cb0fa200a400082d105ba1dbc3b480a902ba1ecc37d87670ee616cc3bd83590f4e1ff40f0869115750d66014802b004a125c2b283b108a61024332840a84db001c00580090ad501660058009000e01643a041af82821fa40058009000e1d1401481dd035e000202cc1410fd2002c00480070e8a0b2c01481dd00020d643ec8059035f0b741678795170a1dba02cc6ff0fba05043f4800b0012001c3a285b5005200043b4805905a21e54536879b146602fc13686e9035e06042c346e98c2a1ff43f884e78a6a107a136c1410fd2002c00480070052000402c82d10f2a29b437f87dd0f321bf41368498893f09340c581e284db14ac000800b0012001c3fe87010d0906be3db87b1003609b205fc6ff0fba05043f4800b0012001c3a28a6d0f321bf44f887a303ba1edc3d8801b09361eb405f80bb035e0e3c37440598016001c00487690dfe1f743a282cb005205043f4876f05d61ecc3a9838d0ef613b402c438d8b6a0ee41ca8b1080b30b2c3e8800b0012001c3a2876f0f661e3c3a9802905d61bfc3ee81410fd216d42cb849f003209445c98059005600940058411081219841f0883100ee0e3224fc02b004a127c5ae43598a1a0d6427384e90c8e0baa37fc6ff0ff91ece0a087e90e9b28cc54c46ff8dfe1f34000834715551bfe0058009000e1d02165c1410fd200a40ee80010016002400382d705960b4c3ca876f170a1d12136c0bf01762d6a014cb6f005101ee32a879b1466286a014c0290e9a1f52014c7d1001600240038bc50f2a00a4136801916f21d140ee81410fd216fc32a87a10f261e6437e80010ffa1ecc3ee87c70762126c37f80b70fda0a6c1e7807a8f8f002c0048007003209440a087e90b7e00ac01287c68f67002c0048007003209440a087e90b7e00ac01287b30f8f2e4c20547b382821fa4000800b0012001c1d883cd07a201ec3a7829903561eb2136c26d0f9901ee03d80008e9b002c0048007178a1e5425e87d903ba05043f485c50caa1c2e3cd8a3313ad1bfe0ee81410fd2000424d87ad016e299224fc1410fd2114c23687d5072a2c6a136c00117121ff41a380e78d2619f202dc15d01d500a60058009000e039c0ee800b0012001c5e287950b5a19543cd8a3302821fa425e87d900521fc402d87c10be21bfa02dc5ad02821fa40058009000e016c3bd85dd15321d3a02dc141093e1fa2014c1dd001600240038bc50f2a16b432a879b146605043f4802914361d12014c61b001600240038ba10002016c012802904d91c261a3867c8e07055c3724701868e1d0a0eec007001600240ee856a89c700042718b7083bb07745e287f48dff1adc3ea41dd83ba0a8c0a087e9000200940148a6d0fda1bfc3e081c903fa16b432646ff82821fa42e3864c83bb002c00480070dfe1c043de87990dfa0a8c00081dd0016002400387a700021c0c5bb8b7a8e070a6c00047018016002400382c101cd09b60e48a3b04da07da37fc7d10576039e07387c48283002c0048007028109b611e826c8d730b540698a428cbb12d4328407b869a0d3c03d43c38d0e00040058009000e1a2c3d58a5d0ff90e360b3857e83ab090c0ea43898f5600043fe8233867a08b634b867c83c300041a387cc83bf1a8452e41dd867a1ff20ddc4af0016002400387dd102a13045de87bc832708cc116835c82a707742c341438f3604865028a7e822f159c21e845e821719043e240e9896e2a1a000c0010f8a002c004800701cf19043d340018ffa2dbc1398117000e002c0048743021603a407387bd004e009400080ff0cba03f2065c5490cf50006085800700021f741398b6f00b6016406f8821029a2cc4065867e81d3016c02c816b028604fc0748b668217001c00580090e861f2400087dd022e1f9407387bd16de1f44152827300b6016401380250f2a12ec34686510f321e944e386cb03760784195810b0f5e04841c480fe824306ec003800b0012042c3d7835916de00043ee827300b6016459886750651042e003800b00122dbc3e881170fca1e5434687c900021f7425d82a50ca21e644e387a50d9606ec0f086b90dfa1e6c51b8a050f6e1ec400d858902a60a4424c849b02162c14090838d014a11ec0ef8391168609ea0a9c0010fba001c00580090e862dbc3e881170fca1e5434687c909760a943288799138e1e9436581bb03c20cac35c8a350f461de437e879b146e039c3de87b70f6201640138025003602dc07f83c302a605ac09f87c70ac20bdc4d382ff03262b6a0f0c7c9022e039c3de8b6f0fa20a9402c8027004a0a3c05b81e101fd1ae63e480e70f7a) (q (ReplayFast.packedGroup 6 0x1c442688755145e0fac403803f151221e2363c1e110d21a243978878859b028442c82cd10f229f442388810ee221540f0886909a206ac2d185db10ea1a3c3d88776859b0b3436388550356076c050864b10a21b9c187887c8dcf22042c187690d4217ec2d146c781422164166803f11021f642e281e110d213440d5815d0d1a2a8c3d18a310dce03ba166c847035622041668855067a1b1a166c06d00d601a442382cd161222043ec80a110b217140f0886909a206ac0ae868d15461e8c5188633054202dc07580a910ba1fc631f887c859b22040d582cd0c660a623ecc2a305920b1c4238855067a28ea050c1ab01422134398c7f110f21f640f088691102287443a87f110f2134c40387990dfa16ac3fe86e7816e18cc15040a18356287443a81e110d21c4437380a10e621e943fa880789a61a2405d46e78356030437340a18e2202823fec3b107a2126c43047ed870e1042388c2a9056a2a5442540a18356287443a859703c221a45a087fd10ba131c3f888790fda1a2405d879b0f32281437e80a10dcf21841e885aa814305c40f08869098e1ffc03e87b5165e00ac29786e701421c440c581bc8ffb287443a87fd0fe221e40f088690d12023404382ed0b660e1c20885e5108e20060c6864710951ff63f687f590f21fc62f085a28fdb287443a81e110d2134c34487c88fd302dc06089f310c11c56148871503c91f96207837f07591dde2e4815d04a211742b287770f2629ba0eac0db03a91b360f088690c9e193425784bb0d991f8e1628b3a8e6b1cd44d343dd87060f723eec4db094d07860f0887c8fb327f450640958112021c0298107020a025405a44e38496138a3eac08d011627ba39fc44315e90786440873f00d601a403681e080ab015402b85830c151cfe28888648d9b0ac436682c70e7e21823e8ca1f13ad1f362e283950f811f262df8a788f8f05f453c47c5854207ac14d47c18c9a27a42c547bd82220bea3dbcb2108bd1ece3ac845e8f0714ac3c147b18a56270c43e46b78b821ada3c1c4fb0d911dce08885008ed71bf44e847698116022450741e183c21b223abc089010e0b3c0824741820e041404a80de8e77103c5aa84108e4b099c31547018f32271c14880c501820a3409c87a10e2e0ee438e8b5b0b6e06043678aec8dff132453f41d5853a075414d431386220c4c03146fb8b7e1932374c4350266018a355c46d09ca15da333c5df1405199634b8605867e19f2300c84d001e003400887a88b67267c4f48a5e8adb15b427e456f896202ac2918a5908fd15ae152828c8a47056c28485608a4304c405941e18d2a0782276ca190fc5138e12786e486f70dec24b400180022d1a26bc001167112f60008ade80e30004038443f800220b2037c00100dd00e6000803880e70004039403b800200ea219c001106900f6000803c87870004403438d800218021c4c0010a410d66000860485bb00043ab42db8002135a031c00100c50b5e054815d017e03c456c86d1008909b61d884b5011a021c502826d090221641c382cb85da1022136ca0509020e54126c86d0c7a21f20f0c08d01122a020eecb6d08fd06ee21983a8835f13ac07f414181221ad2085c129022503b615585230c9d01ee1cb838f139900ae24d843f093100962c387f9004900a60c580258302273a005c18d04fd002616983311475001e0c3827e800300045c4800b0012001c5e2879507861fc4343802514b61f92013ca67090100965c4800100160024003868d0711006e05481ae800300040058009000e006c01487c5004a0b4416787950ed2133432387ae804b00a43e2801b095e0004013802500160024003863b0c8e1e543ec84cd096a1ef457d87e08053006c257800b0012001c01582a301da1fd408587bd0c721f64014807b0ef61f9459b87d1056e1f0450085f316f1042e08587dd01da1fd40058009000e12dc31c87ae821703b43fa82a3095e002c00480070c72138c3ec8769005201ec15e82b90ef61f943e087ab0d56199a076c2a3095e000401380250016002400382bb057e0b043d587c10f7a2bec0dd402b803612bc000802b004e00940058009000e09b45e287950992133426284b50ef61ef43f287e101a603fc07687ed07a212ac2b7840881db05043f4800b0012001c5e28795003609b426687bd000212bc25a87e116e20b643a285c70c9e1ecc3cd407b8002002c0048007098e12c43de87e105ba138a014c4af0002002c0048007099612cc5bf87bc8037001c005800902821fa4000802900361ef4167876f05b21d1416e879503ba171c03d401b8016002400387a70036042a05dc5bf0ca901662ef8a408037002c00480070ad605043f4802903ba00040058009000e02a400d87ab05ae0b4c3ca87450b8e063451c401b815205043f4827301c201643f6802903ba00ac012800b0012001c1aa801b060202fc3928a3713b61cec3cd80bb0e8a0bac1268801035e1f943bd84ed0bc2104423680ed003106be1ca87831785006e00d8355005209cc07081db178a0baa076c141164a1fa200dc0590fda07743e080bb0f361e8c518801a8177002c0048007000200a416d879503ba194200dc7c1015205043f487b70056009400580090036001c51b827f0b12061c0768397072a0e3c36c877b01761b442f287e1008a0f44078840d02ba13743f240ed940a) (ReplayFast.packedGroup 6 0x108c23842538f7e140c27d812b086214a2127c1c50531016e05482b900b505b60b5816d025a011c081424d8cfa18d433d8151049a07fc2a48962849b1b8c484424b9302183c4c34235879a12920ffc04f001e004400687a683cb011c0ff40d781ae129a043c04f010d00a615e802883c30aa44ec41a3856e268a014c5c90e4d0086010802880f7008403d41a1806a2d6a0c8c4c90f9905de15f8b8482e30aa4390415f8102057a0aac2b70f9d038e2da87f881c3112c1ee40bb81322d12050c04f001e0034008874e812b013c007800d00221eaa046c1a10117013c0068011001e0f0a044c04f0ebd021e00784bc80fb223c31f889c809f013c126406d854a09ea035c9f90ca901a61a3829880ab0054089405387ca155c4e8404f90fa18d443e804f1086014c02a863f05da025202bc17703450156320887c80a721e402a888100a621f434b88550d0e1b343cd8a33009e210c035806900da015c42682cf05b22c2450d884680af21f43b1828910f20154440805310fa1a5c42a86870d9a1a4c43a858304e60b9c3f8885d05da01f442c80570bca29c202bc08d010e015c0b8407d8e1621e202ac879110213b443e405390f2014c2d685bf01c1014e43e887902aa21643208053108e18fc42e806d00d601a458480a110ea078443486891102282426281e480a71904027884300a60b940c8888100da01ac0348b091412078443480a110ea1a24327879b146e21542c180e30b12015433b82ff04fa078443484c514661ffc03e87b5014a0224045807b14f1022e502847a811311e42c24053910201b403580690c822c2450481e110d2028443a86890112014c31f885d011613143cd80ba845f070414c408b91020274036806b00d22c24504804f1086217404a84e101ea218414e81ab039221c413687ac80a70274036806b00d22c24045808700a6193c3cd8a3704fe05f410081f70bca18fc0ec801301690226440806d00d601a43208b091412078443480a110ea1a2402788430112021c5588107016e12bc27080bb10c21e6437e84990a5619ec44041e5831a29dc05d415590f2078443484cf014221d4344863f0fa22172050c1e110d2028443888810e46177442c84cf0bbe211c0f2879b146605520f2c64100d601a40368b091412194a050c1e110d2028426281918c7e2172050c5970b06038c0278843011a021c0c8879b0f421e6451989e30dfa079442c8585070e0bb42048411076202842f8859d108e2a640da884b109a034c3ab41e583221e6c519863f14d1064644081e110d2194c32686c30d1a2152070ca6110e9013e43e819101c2276c3d0804f10e20784434863510f2134c2d885270ca5064607089db0f42013c440858303c221a4343887d0d261a442d7887909a61932070c0e110f905661af8363045e0952077c3370cf9038631f80e110ea21f402788710c6a21e42d8808d010e03bc42c858505da0e1c20885f1108e2a643b140ef90ba21f431a89d710f103860278a7081430ec4035806900da21841f0849707061e0a027c1e110d2028442c815910f203842f285dd108e21d416488070f3628cc027887901de0642027c1e110d2056443c80a110b203842f288470592177443a88070f32271c02783d10b3e21843988a27109906460468087059503be43a838714bd03860ac80ef014221640708583032105660ac863b109506460f0808d010e015c2d089a1079613cc1d6841082b303bc05088591102160c0f08869011a021c0c888790582056442385e514aa21d42df88070f3628cc2c282ed0fd906462c1808d010e015c2f082ed02e31f942084159857a078443480ef10ba131c2e3815393f6286a077c0a110b222040f08869011a022c035806900da18e443c84d301de1cc43ec81c9108e171c3238b091436276c3d088070caa21d434389d481df18e443c80a110b2013c42687110fd203bc3cc89c7052103be38881e110d2134c046808b100e194c32888750b5a1a1c31840bd8d2e0d42050c87d0bda220443e80a10ad22152050c1e110d2028443a868908ba057426880ef058e2a8c3d187790aca14ac2b387a50d961e644e387a10f26220402787ff00fa187c221824b049e1a14195835f0246054c42682930ad60c1c05e873482a7078443480a110ea1a2422e815d09a203bc1638aa30f461de42b2852b110218cc34240a19102288444080a110f203bc0f0886909a2013c046808b0c62177c42382c9007e27ec32987a10e2e054c0f241558b0e054e4eb880110b903be44085c50b8221e443a80a18d321f52027c1ab009e16b42d1404f859a213438881e110d2028442c84d1035616ac2d183b1009e177c2ed884710f206b40d8803f0ca61e843d18a4914620fac1f4845508b20e2c0aa815301dd05563ff807d0f6a02f405c89a882a7078443484d10ca61e6c51987ff00fa1ed40aa8159134e1fe436c404f835616ac1d885a3059a213438881e110d2028442c84d10b2e160c03e87b510ea1174373873d0eea1e440a988790bf61a2440381db0f361e845198a3714920f941c987c90c3e05c41088235037a1c3c37987070db21c6c0c88159009e094a0b8c1710b0d054e43a86e70f22028442c81ab0b560ec42d185e3108e0784434887508ba134401f83eb0ea628cc36381530c3d1b9e0f088690142216422e81ab0b560ec42d182cd109a))) (q (q (ReplayFast.packedGroup 6 0x15b4209844b088a044c02e8127024a18fc43283ff08020e9425285790c8e18e446b867b0d0e21a4105833d0d6617dc1b38ac310261cb4519898b10db25e452f898684171a1c10585ad0be21a840d4835102f60a5c0d78813131625e440788ba90d3004c2d685dd14ea037c0d788130e5a28cc482898b14be25e2432c0170b1e0ea2096c0270c9904160818105025a02d2430c90510bb183c48147719282234c50a8898867b0cf43b848598c7a263a425c58f0d5e01dc3df8013002e0eb402f87f582261402357c58f0d5e1fd400b884b0bde0ea4212884d10a9212e3fa86af0c7e212c42ac63f131d212e2b6810d00f201dc00b85ad068e15244268413089611141d483ff080217742f884a503ae212c428c69f0aed212e009834701be005c1d4833705e60cac1c3816b0c8e123c46b817b0cf606bc0be868710261cb44258a330b1625dc45988e911461ca2357c7f5002e1abc2f785e707551abe2c787f5002e0e1c2d683ad0f7e0eac030842b0bba17c43574847908e2362426c54909f51abe03c850109f60bcc2a185330a9226443578807900e05ea357c1d7066209a4357862f0c821a1c42380a2909725fc45a880f12e5211e4c688bd12f6203e0c687c08d5f09a4357862e823f25e441d887b130222ec478811f11ad1fd640787f5108718d44c7480f8b1e203a41ac98b105b25e446b81771175203e407863f0fea263a40ac971160e2632407c7f5002e0e1c1d687bf0756017c1ff840100260cac2d684fb0a02150c29982ef1322251c4c786410cee02d405186870d620da41b38331020e202644f872d140a2852403c1a90c82263a3ffc953129a297c4a847f5802e15243fa87ff0c6e005c2a487f50ffe18e42a487bf09f51fd627d84130fe91ffe2c787ff05de15b23ffc7ff019520064c3898b0d1225ba396c72d0f361934477889b03c2254a3fec7fd11a91ffe2a48337068e01dc00b80130d6613ec209844b088a1efc1d4856d09ca1294323848f08020bcc086857901be018c0b3810305ce07cc0f882288ffb22fc46988cf132616ca3fac63f0fe3163c1d647ed862607920a3c1470132037a1e4c4c507911fa626284b512e214c44ab47e5858216e432947b58a7a14e4380c00f0f691ab63568b3288830b6c190851d0a221ee4198810f06e20dcc16a8168878306d42208799138e1c04148828d0e3a0f0409c89d28fc315b417185008bb316842d585d903a51f662e582c504a201ae34584cf00d629ba251c5d90b45033606682ea81ab074415080d5094620f23eac4d904691f460e282a08f9f0d341a780108f87071414f47238bca1c8a397c01107a61cba06ac2a101aa1f0c01c47cd899a132444647c387ae16aa3dbc23d0c5d1ed600680110f191ec6490868b13111eae008800d001e1f823c4c9e90d6d1e0e0e8834d05311dc6359867a8e5f1cbc2564769850e03f4097816a8aeb013408180fd0aea13c23b1c3470d091d7e2d882ab0ca50c7625a8bbb0de50a760e4829c8637189c3108228858f0c7418d8062856b0ad444582b1110d0ad616382b511b91d5e2c08b4b0aed1d56511845a8ea716ac2d185d707b50c36186830b00c51d3e2eb808c8e870c6418b80628e6b0d1c034868505420b644144733889e16aa398c33105311b5610a86d48b771cc445985bb12e51cc62d885c711691ba64bc85c71175013e02786e88003013c00044d7809e135a007c04f001d0036027800c8023013c008472f809e220a1c6c04f07190e26027838886b3013c1ac42dd809e0b7216dc04f05b5012602780488097013c0254063809e018a394c5bb036a272c32747278b622d7a391c3cf0b491c860278087001a0044007871b807a1692388ca1d0b420f3c044470f8b6216122e8c2d90ba11c1e02785190a2a018a379c4b50c991b9e25f8a9a8d9b0b6456a46c7809e004457f466f809e15242a5866e8d87055436c4313809e0c4a319c55f162a1eda2dac4a5095a138406c427f809e018c16d841509f509ee02780111601084e0958306823f0a9c0da85b5031a162c3be87870f12271c38c87290b3a0a341488ae903c609ec13f84410272084c1ab811f0b6e1cca2f6c4b913a117262df8b828ad3013c007800d00221d0a293c1b50b7a167206ac0d505410c1e0a3830689e7174c2d144ed8bae168a211c1250af9079608682fa8147028c46c41818be20792068c6ad0e49028e05180d10a92232a051c0a311ae27ac16540a391ae028c5d288c28147028c068c0d116120d2446040d186962302051c8d713d6234c19580790cf61a5446680d10846235431f88c70c7a233c2df847114961e9436587a10e2e1e6c5028a3308720d5442487c310121f2435b88c5079e16842d585e5035628ac4508251093e06041b0861302ae028a261c1650afd0346466842311aa12bc269880f099e129c44284a5118a03441e68b0888e32364343867b11b2130c238842311aa2364461868d119a14d446544c3944a236225ec2590c5d11c619b88c086ef09941bb445594ce194a211c63b0c6a235a1f8c1510b461684227808887d305d45ca81a887cb24040c688a487bb140c27d812b02250d7e02e8528860f026408942ed925a17041ca84c315410b36027800d09ad0b2e469860f11a10b261f883f7086d093631a824d0d32092a15ec42708310aa610382f48527183c4c0426d888a) (ReplayFast.packedGroup 6 0x25544c089d11265052e2f9890a812f052c04b49e989f618fc3df44d7801a135c04382a0939b25b444d84c71285264e4c9899b117d0ea658e83a9086213ea3e7c18d11ad17ce00f80e71211173e28b85ce8b17097c31744ab8a92152c0ff447587721eb2219c979126626044c5895507720ad43d641d58d26242200fc58f003d04ae18b898e803f007c245858b13d21f3c1c081d5003e10c41d785ef0be6210c00b8349066e0d14137850302560bcc1778063045218ec0d241d58b1e162c4f487cf06fe0e0400f843103aa10cc2868517073a11d42554433803e10c41d783ff0ada07544f4837f0702162c28283870b5a1f3c5038511139a10cc4fe8a0193220d9c3b049fd93fa0ccc008854308a127f616d831706a6090425284f705f510ce1a183310866276c4c88760939b0d244fe44ab8956263c1a48a088ec327342c289ce8957263c1a2c3490a92004214ac8e90556233a0eac01f03aa145c2c589e907020dfc3e7898f069228040088625089219ea0eaca070b16007c16d851d0a2210c41d785f10bba10041ff856d13d20dfc1c083870f9e1d8418b8a010b5a283c2558353002e00541a2816b0c8202d414a82eb03a9283e120823d0f6e08a4343817d131a28364bd8971128e13143e04a0988a20042503c58b13d20e041bf856d131e28061a4834b13fb00442a484508f9f05443e744ab88660d4c0a68151095510ce1a284a50a86003c21949fb8a2e263a4fcc96f13161a3448f49f38f32271c4aa88d711e2078444e49e9803e122c4f449ef8a8a12924f4c01f13c3163c2e749db92e22624347892093ab144c031458b8b1e162a448c4cd096a22424e9c96d130a1a3c48e49c988aa11ea261c6a3098522d625a8a9e8d17247c4c5868b130d0abe51582af1239162e00f858b0a2e24223e7c07702920b8c281458b803e0e1c3df85cf002a272448485030b5a162c485476184ca22d22c5c1510a220b6c28285450a9200443e78241047a0cfc33a8641045205f405186351322266c2c589430ec225da2c5c6530f3628cc502858b08f624f24e7c93d153e25da4e6c78513b6281c3d0864d08f6250a4e5ca5f12cd272609581490225007e2c7801e90e3277443884fa889b00342268772897f248c25f8936935312fc25a892290f3251c49a84b312ad21a649f860f12810d4648c860f12350a5607f8295020d082e03c8350803f007c434820b0fc20444438863f10f2263c1a489a890e30b8c1c0807290d3007c404c63f12111abe1f288c0887f23cc15588d88867150c008800d08650da61f780db86fe0f6a04cc09901b50d9648089070b662412094c3fd085611ba00fc7bf0252272c434865702521efc4e584fb10d219e4320801f0d5e082c19583870b5a27244a3887106620d943548369014614040888ab5087e00442a181471322202408083ff09e120263438808887f0eac21f83ff086521c627d88690cf21a1c438872c939304a43df89cb09f621a433c86870a56190400f86af04161a9c31386a5139a0de400885010a860bcc177810d014627241cd85f100c6069411449c993220e1c2d683af0836273c4c887fb124226344ab8983126a0aec4e4849c939f16b42ef8846939b1efc1d583ff0a020444219843e90d321a433b49cb803e263c3df86af135321340ff401f82521efc357820b06560e1c03c833306920d0c28084fb02220bbc0388379131e190433b863501461a1c4cd81270d0e14ac25c83870b5a1a942a989a9016e007c25484af07fe0ebc20d898d1393193c3cd87a10f4628cc5248779166a0246018897b128e25c449087c116be148c0c386d70d6a0244096499b933623bc152891c9337264c4cd49a9928e25c44c688f31392292a4d1c6f309922492094c1291346242a1b3c98912e21a244c6436586ce0d9433b49a38f7e1abc426850110170044006880b075922d6353862e82531efc280890909f604a4485472d92ae263419289e90de50c964bd898914be2632094c075067e19e402ac6770c820c9409480550759049e4c6872d11b1025e04b8126911b261c48f868f12dd22162c2897891072514525896e8adb0ff421583ae89730fbc1bf83aa841712e4105856d10f2003c1a488548973082c43c800f0972164c044800f048205ea440c98510fb183c4bf487982a2052427e475784a2245a25cc56d09722152396c97b131223cc15585b28973082c25c823d0482090c03a856d002e004c19583870b5a0b8c3f084fb0226049c09286790a6a151402f863f01be0ea41ff840107fa03fc31786470c72028c409817b10021cb40be8a330b16205a2b6c20b0ada1d5c2c98879001e043c0a882e309fd21e61218875840e05ea403c3490696003a3abc56d0416005c1c383ad0f7e0eac02f806108560ffc20084fb02a2003c044820706921d5c2f988068eaf0544007834306920ccc10380890026263c32080b502f606a40f885f110e2154c06f81030eae1a1c43248718a62140435882ef0ced2196432898c90d30bbc280486592f624844c488f3056216ca425c8bd0fc624822b6c58f0ad9195645186548feb228c327456d802e0eb43df805f0ad91fa63f489468adb15b4357c151029213fa2b6c0130fe912e61a7834d001d082e425820b10a9049e0938112867b265c4988953097225b2105c84b0d5e01e403b801306560e1c2d6854909f6)) (q (ReplayFast.packedGroup 6 0xe04280810d131e151429a87050a920044094858f0a560dfc00f85ad0b162d8c21985dd0bbe0cf402685ab035608fc0e88147007e13c417a8649050a03fc4c5864d0f321bf44aa88f11596227201fc5dd0bbe01341c385ad08ee0e8417a831305ce123c2438107055e00fc326879b0f3228cc4e38585129a23a451388968867163c29583870b5a10cc4c8876902fa1e5c1cd898b11061ea63cc86fd0be51e5e031820304b208a418986488867163c2c58b63073a0e842fc806304ae080c12281ab03d607b40e28147091e03f42194795847608a23b8c2ff04511dbe0e282448983268c32644498c9a292c1fec4c9125107a610181e904510ace15882b3114d0eae0088269075500fe01f88ee87571124317429f84b60ff2060c0c10c6a0304140c01f131e09c632b867c83e31a64371412b931e14d440040c180aa0a042c7829f018209c4343812b15ba1c140f88677062e0c3c31f83ab0ada17c40d48a1900f209a431742718182163c0f882710be218fc1d543fd837e0912138c1f1025609c42c78281070e16b431f82a7931a1fa442341f184e2263a095c27100aa0a7c00f812a83df28ac32740c184e2015414f858f0182007c2fb85f507fa07c4343898f0cee0c5c187863f054e276c3df8a1b0a66140400782f1037e09140f7817a83e3163c1388055053e0a0400f83870b5a04ac56e8705131e07c431f82f5155a251c40288750a861cb20f8c055003e0a04060858f053e09c40958add0a02043400985f50b5a1c144c7831700c60e8c05a830f05e20bfc29583ef08020ffc2fb8387098205ac0e087150a8612a400780bb037e2b0c0f888748e2b264404b41c183820a640f8817a8983004c05a852b0b5a14cc298800f013206fc0a3824503e6041425b8167012d04ae09582a684e30a7c2c78055003e130408782710e2a17c458e884d001e081c0df825d04891c561388055053e163c0608281003e17e41fe8a1501ce130408683870956081c17a858b0652096412281cb023d162e350858a84e30154260810d021e0a7c009858f01820a0400f83870b5a17dc2fa83ff08020fbc4f786850a56152429a800f040e0bd417f8715062e2eb4031816b074602d44c88099028e025c07f8471133609c44e94097828e1ff44fe80ff012e250c477817182e2254a04bc64f0f3628143b88097174e16cc44b47158982043c3428549001e06fc086886d0746018c0ca880e853f01544388add0ee61e3402a858f003e21c456e87730f2a0a043b7829f0e2a01c407384aa8e2b21c456e87730f2a1d1c1c380190f1a16cc29a86890f2d109646c8947174e227a153c4fb09fa10940868062853f00e401d82a305560a7c3d4422d821e0bf2060c055003e163c43285dd07560ea41168854807f254c46a88b912622be444d818d054e00fc0608714845b177458e87730cfa21342a2869306d208b4255486580aa007c43287e1021e04444fa88548257081409582f493eb1a142a2854906d2173a432c58f00aa0a0400f8387075a0eac3df84b900c217943b9870509f606a44fa878d147214cc4c785ab14ea2ab418789db10c928e643a81cd001d27d62a485ce901f08140bd47458f2a1dbc3a3880f0e8907a60f482448f9f1f3c45d49e193ea1f5a140c64713c20a041ff858f07550a06320858f07560a042f785e104950a063208281131d28660078875047618ba184c00f039621d2140c58f003e015451c85ad070e19043b98a3b07561e9c20084b9109a28644f7800f040e0bd418489f909f61da40be82808ed325e44c887c113150a0618489f90a56003c4c888750396037c14282810ed2262c4788955110622745418798947728e43208a3b131d21d643a800e90a314d44284a3b8a6a13ea51cc58f0f7d0156484863500a91a6e34d8b90945b193432788250546264c06981b316c60402512c6870d0128864a288b512a9287e45686f31155014e4a384c50c9a1e6437e87a11492255c45a83b900a521e629884fa827304e44d340f3853203cc150476b810e0b3414f475d9306251c49a887912ae12043b5875c943714dc27f813f0af9224646c82bb124101562c78054898313f4280854905c507de02582e903ed12de2608953128612dc44d44c1912224dc260888e9433152c50ac01f0d0923ae476860f11d51b0e36189a693d30b9c07e49cb9592219a4e0c37106e60b9455447578eae22ca2e7c08b045b20f41e140559212173c02a807705c61c120a5c9c10c9d015648485cf13d2015429a890a80ab24242e789e90296007c02a85f70c7e1efc280890b070e15242a28099144a08b2138c9910ca61e6c5198a050ee21a244e5422d8c8208b40e9417182e2226a0e9c9fd06c9025e2d9893c80ab242431f80551212173c4f4814b003e0e1c1d683ab0f7e12e402f83ff0bca14040898307002612a42a980790b56074c14d82a306ce0d9202ac9090b9e27a40a5801f0a9215141718501012e18fc1b48387075a0eac405805f00c20ffc20085e50cca0c1c02a827102d620f434380ff041a09140e88641055e0d92443c2ab0582221a26bc94511ae285444e41af832a05ea081c1af02060b940b5409989ae071414c82a105b20262507c1c70b5521b61c387bf09f614d44008991131619343cd8a3310d9281e29884a493fb266c3fe40cd85420a640668038812f13ec04b85008be7) (ReplayFast.packedGroup 6 0x17ac42c86430c8a123c1ff84a90d0e1a8456384a106560d1c02a44a987fe1b8c06584a9158e0cdc34284f70a960bf400782088953032c25088070dc6082417d84f70cf5128617b84f70d09123e273835e8917122c4c0893307722552245c7a113c6260445d89330a4e23c2243c2fd048a043c00741d38222074c4ee4433822227745a882f70a061c1c1ff8133084e14a2215c9b300e50c2e1858aad101d100e2be84030af5105e00686c687ff143c4ea43fd81c212b21d6c64d143e193c4d182bf118d0eae20b80728703105c008435f80c20d7a05ac0b5098a0ff20e9c503084e0c4c094c2f705f609041044055930222ec4c5891f11e20b14394403f84460ca200fc1d3003e00fc218848b0251007e02a801f0d0a0e021d3c011021e140a1c0c03f131e145c28881d300aa10c428283870b5a163c59383af07fe17742528a0085bf1e043ba4261894a137c39541d383a618d413041d38702163c01f843100aa098428883af07fe2c9c282801f070e16b40e989ef132228943b041d392160e042c787bf007e10c41d6805504c2140c08782db062e15b4593801f03a509861c0858f00aa007c130898f0d36094a130c3810b1e00fc21883ad002a0ebc1ff856d0f7e2c9c02a8505003e0e1c2d682530a06144c4c783a704c2044c09f857f0d0e0a02130c01f007e10c41c0858f00aa094c593898f074e144c03183af07fe15b428283870b5a10ac2fb83ab0d460c34261826106e212dc15182df1316115426b442b8d3e1a02200c04d13d1074e0e982f487df24ec22e892287571a2c14043a7957a15cc4f74381803e0e0402a868487371e844f18955126629144c042858a2e092a0e9c203141104a62ea85e1075d015602a8687003e19f4142405580aa00fc27b801f0252074c2a285430a8e0e6c1ff83ef0bc212a4166890b0496109416d439b8736074c2a385430a8a00fc27b8431003e0e9c008898f08560b6a1cdc03f0a2e0eac0e9437f861a0be20e9c055003e0a144df8285003e015434d8129007e14ac28283870b5a163c1bf85e1110a1e143bc81d286ff04a41254285807e13dc00f898f05b62d4448541d392de24cc4aa87d3130d04a602a801f0f3a00fc02a85e7086217bc4fd83ae80ab04a42a2801f007e13dc14282db03a60152094c129007e0a14288801f06fe1a1c33e836686ff00fc14285110736264428283870b5a1d84094803f050a144416d839b00aa0dfc2958505003e0e1c2d68593073e10042a4854b002210cc33e85ab0ce208fc3ca4433932210cc4b6894312a625fc4c2851f126110ce43488b512a2252c362892483a7074c215c90b084b0c5c4f641298252100601f828505b613dc00f8400825300fc142851105b601542a4854b0d2604a425e80108803242c18b82f6850b0a141d5c545131d0a1601f839b00aa14141c385ad131e152c1428280873700fc28b8909003e07b401f438193f600fa140ca211315015601f801f00aa10c43f881ed89ee2d4438341a5840a0bf201fc03f0c6a06920e9c5430a8e00420d2c281007d030617a823906e100fe0608381007e13ea029c2eb053500fe060837f0702005400f8387007e014c2808705021619dc31f86870b1e19040d2890b0a92151434b880b03da16ac0e881d283db17dc04c81d2834b1a4c48540b59246133c49d409191c2289c4474053921200fe060837f0702007c2808705021a00fc2c7863f0ada014c3438677062e0c3c031839b0cfa024404bc7b11319024604980910bbe0eaa048c093012217e2049c98d12e21a3449040918d0e14cc008825d0c5d014e06083810a02043401f8641002a18fc05a858f0e0a14ac1bf8017003e0e1c2d680530a92151429a801101ce02443328a0f0b562d8c2fd81a5047e08ec0e883ff08020e6c38a877100c5024607385f50bee0e6c031831704ae07a2029c0c10702140401f863f0b1e1904382837f002e007c1c3809100c20e6c02985f501260bfc1878425021a2d8c2fd85f5002a02d404b8543141e004204bc5fb0bea14ac2d68553132213c439981c903da025a212c03f0b1e014c1c3863f128e16b4298872c854f08fc2d54053807e163c31f8641070e16b402985df054d106e463818d11550eae35283ab0c5e08ec2d54093955e16aa048c0c107021404086803f0c7e163c382801f070e16b403183af062e0bd410180110a860244396894681231774029c0c1070200fc2c786410e0a0de400f83870b5a10cc20d842b07360e842fc809105fe0c3c02980110126154c4c684870d9a1092243c52b1326193c3cd87a314661de443f87fb107e251c4bd88d9124225c450687e90a462d7c0c386db1656052a049c25d0d4a18ba029c5430a66263449a898300a625c2048c0c108660e841cd841b00c20e04280810d007e163c32081090e0a005c00f867705ea082403c898d0d4a154c3538015016a17e42d680910f8a1b3405b84a1104a28b43d18a31128e2364490897100b6227a048c6a50d4e14ac1bc83870b5a264c327879b0f461e94519877910fe1fec41f894712f623644908971141a1fa4048852316be061c36d8093000910ce01f858f0c820e1c2d6863f075e17c4153403f81820e04382803f131e0a1609585490a6a00444fc81290b1500fe06083810e0a0dfc2d6898f0a921514008858f007e21b41ce85f5020f283c2fd403f8182))))) (q (q (q (ReplayFast.packedGroup 6 0x186c2d6837d132219343cd87990f4628cc51b86fd0ef2139c1f083e30be228ac3fb898112f2247c4a2896f11ae255425e88bb0b0a002c5af89f108f218ca1f0c5910c990df604282b30a8a14ac349869f07c2100c19e87a885670214349869f03aa0df42c9864705660ffc4bc80850f42278c2f883e30ec61a4c2d687f7107621ec4c0891f12aa23c445d82b1036a16741de83c087ff1d8c4ef8aab07fe0d2416683cd0b6a004c4ee835f03a5164e042869306fa100e2f8882c87fb0cac02a437d810a1a4c1be86470b250df604281d50ec61a4c2d689930c9e1e6c20180850d2616b40ea876313260df44ee84fd09f6043c07083fd12f2149e293864e87fb0ff4252876317510df6042869306fa164e15985918f36100e519856c86fb189c042869f0d26075420183e10c8e1e644e3837d0f41149e3fb887b130224cc478895507171e844f183b90b3a185c3cc86fd0f3628cc3738585071627921bec6930ec61a144c9832b06920d2c4bc87f7107621ec4c0893303fe23c44aa83b908722a741c5837c88071c1c04289df15561d8c19583490c8e17e42d689930c9e1e644e38085123e23c446b828f0ad602dc0d583fd094e12b4397850309b604440fb81950079075604281d50df2242420185f10c82020a201c08503aa242431f85ad098619343cc86fd0eca100c29585268acf25cc4e8894c8a4f240c47d89d111ed100e04281d50cf505be236853508062144277816f024a13f2285c34d0cf9130e3b2899083ab075404243e18b5a193419e85f10c8e07ba159c69f0b5a193432783e1095e02d418c89910be2130c0d982b311c10ff61ff83fc8107020c480448f867e123a26bc34b0eca19ec065852b068a134e00687ab014227443bd43418682152c34043e187c21932261c64d0c9e292c4c882b30a8a130a220c0a500f502164c1808516a5108e2c3807b0b0909d6327879b140a28cc2e48585031e0e5c03d805104ea2bda1f0c319111e292c44a431989a6133449d4315882610541f0427980a209d63b6850a83830aac147408590b216b44c6897b010a14ac4c781c10be209e4133863f0d4e19043f488d904ea14c42a185470e02242c13fc30f0666270417b4275926a251c1ca898312ae1d744e887670dde28cc3d189ad04ea194a13cc98f0c7e07042f88935131e021442c897b130626342d6894704f225c4049870b149509e63f4852b0c8214c44488b3f12ad070642c898d010a263c45e897b130616b432088d9057e09e431f87e88243185c4f2408590b225ec4c1898d0242263c31f8947038225c4262827f0be2099c49a890b0c82236431f89470d4e0c3c2b3850508820214479427f931a263c31f8947038225c4262864111b221644bd89830b5a22f415f82798ca61d343cd41c1931e04843538423061e242a090c90b04f20bfc4c7892110b226344c185ad062e1d0c18c831505b609fc30188d91122277400f878d10aa0484343809308d6149c0008577086e17e417882ef021e12bc20981c11432194c479817d0f3628dc03641218e86180c00f898d062a2244490897b128e04844b88319062e09fc16d89dd0f1a1d0c30186a508d6149c0008437126a043c209819102fa28621dac6d70db216dc3ac815709ad09e64c78591012625c4490898d1306216432088910c7e048646c85ad12f62634327879b14662d7c51b883f0ff621fc4a38a63098a048428486d704f217c449a83950322061c09680a5076a1ad213cc8d912f622f4423818d171504864c684c50b5a193c3cd8a3312f6298c46c8a37140a20fc3fd887f02422bdc13c45918d4a108a13cc9350be222f4423818d071e09e4012458f840a066c18d45678cee159c1ac44238a2219dc311842306b115fe0f2810d0483090417b44238a22108c27e43eb84060bd20a1c011169102160a1875e80ff021403f885f07720faa1dac3b50dd515ee03984188aeb01041f6456d92f226044998945072a1c3a260c7ed00c512fe26084bf0c99159e08684fc8ac7148c289c55f0db210ec3ac85128a4f1444352846d0afa19dc2bb812f09de13f408781668a3f014436c875b134e117c53d4513934e117c0ab8562810723040bb88a48103020404183608a1f003413d44e79396216c262886689af117c2b344c391ce2c7c44a44bd94c62512019c0350066167210cc6d90d7e2b8c4d340578432015a25bc30f0ced09e6055830304f104fe277813f024a059a254c46d09ba15da021c05106f61d2402144a18a1a1aaa200c7cd111e135449143ff895a0fe425343ad918a0aac46f430b918e0aac47041d788321dca098c5e90bd621642c183ff0c861644322813106920d1c1a581d7095207fc2508549135605ea098c01f0b5a1a142a4854b061604c400788750dc6081c55686a105fa05c60868328826315242a283df0a9612dc09886a10dc6113400887a682630bfc29a85450a9214ac194805f021a04c409782fd0a02082420c823f002a05c415080b7131625544fc833d15220eb20b8c52b104210040b8848b93f2122c1d644b785ea0bdc104811109f20e6e1c28070861714d42a2854907be152c295806116a211bc0888ab509f20e143d3820502f60c2c1848a1905ea06ac17388210aea0bfc1cd817191aa23bc0b88af8873727e41cd83ac895311344ee44a1875607fa247c25f04890eae1d5884c87ff) (q (ReplayFast.packedGroup 6 0x13e41c247478476168a260c23f0b45066e0cd84c08e67233c4a688e903c2225a00dc8d3128225d444c88b7003624ba1eac3d50b4102460488936836b04440da89dc8e5f017c562413386be14a410481330f790bee28d82db0e86081417d41b5836a2a32396c0890b451cae1ca89328e37097c2f4403b80761c6a17ccac705f11ca61ea89b08073004400780388e2b01e403b838109f508b62d181cd02f208b4390471187061682387c44b0b411c2e29a8160890f112c2034171890e0bd417e821f02e11c1620a84368ae3244446e80e91115134e2b8892b09a625ca375c94512f224cc46b88bb00362272373c3eb00c51b3e10e832905f51b36235862888a300340078b4d014100e601e8039095910b621684508483090417d4029921a222c45389170052230a355c1a703b1131e25284a70d560f342634223894a129c07082228d8f259c4b586b71251131e05d82bd8a060af427e42b9898e0ae2361c343049d0a96152828e8d5712942538383044702ec28141a9844606a234dc4a501c213ea194c2270651015e56680568cff1a7407741298626018c08681288ce318f44c04633810e0b34553860083131b3c36b801d0312079a311c54b069619fa301c4e30d960d822ffc1570ac917de4b9860f12e912f61a488070696004425e424d86920d2c04a41fd8c6a09344c741d9840207f411d81d88b27164c48345ef85b21f0a2f4c6310f3e18aa2dec00d002216f22f3c00d0022003c3bd45bd801e1eba2c9c6351211108e57b84228b2302ac53544d1896a0772081c04702050fa61f481a685af13442c840d5869a035215cc2b905ad086604082188a3f2b2428f41dd804607722adc68f0ab5040e275810284ff096c13f43e9900a0fa22c8c68f0eed09861eb826081830ccc060458f896a2722035c5cb00d515be284856e8037132c00d44d589aa1f92259c5dd0e21091e15d8246868b12cc4e8415182a20d122b6c5b10ca5159e139899a8a7714ec3da404f844e013a2adc211149e156c30f4563815614245d145278a5e055c2b044d795661c9c4f886d70c3216da105c20b0d09134e2de88b28987270c48444bf8eaa2a2a25ec00d0e8d122e1ca893480870034021445582ea00ea226c4b508aa2e8a220c9050d1223fa109c4fb0426140a201c0ab0881016e47f88f9118223d402d888887c324043e489048783253c3078950841701dc10543b5869e1a12159c4210b0904c626f80d8810b0f344f74025804a021431e898a810b00942f585e9010a16b4159863d078214ac2a4854b0a8a14d44cb86430c9a1e6437e83b5026217fc1c6810d0e120f841a482f706260c3424543e1801e004426943b58c7a0ed21e0c085004a17ac1598763076a1a04195833700a90ed6310813086fb0d2c219806e8567009431e890883ab104c03141b5884e140a012c085004a075415981b50cde0c461a480e6836b1a4c33f8349069606d2159c025131509ee188858e83ab009448341b58196105a0b7c535173d009604280250d4203bc0ea41398ad20cfc07340e3866e1a02019c6a10cf50096012864112f202140ea80e30a6a1d8c09c80250c8200cc3b285ad04f617e41f1816f0a0a06d4140c945096a25520dac64d0f42278c3fb883b10f6260448f8945117623c414082b1036a0e3c1e0859c84f7021409c80250c8200cc3b285ad0be20f8203fc86f00fe215a071c08503aa04e4012864100661d942d684c30c9a1e6c3cc87a314661bf43bc827b0be20acc38489790a56272c4aa87f71076260448f894512de22ec25e88f10932148c30c80e313e2031c37242b384f617c40198139004a09cc3208979010a16b426187650c9a1e9436587990dfa1e6c5028a3312aa1fdc41d887b1302247c4a2896f117612f4162861901c627c4340832b023a086213dc5ad010a04e401984c30c9a1e6c51980250c8215b2019c647004b021409c876503aa16b4159837d0a5615242a58535098619343cd87990f4628dc37e877909ce100c1f185f1004a25cc459891712ce25344678619093227c401985050dc61134021c00f00221d1a019c93d0a4620ac3f389cf0ac2157c09b841d0d85009630d8535098614ac515864d0f3628dc2a58549004a1414371844d1612003c008827b031a1ebc5c58744804b28ac32687a30ef2139c3cc86fd0f3628cc1da89e1004a20bc468893f123225a40508b5f14c608ac2b18496804b28ac4f0864d0f461de427387990dfa1e844f1879b140a28cc019804314c62e8c45a89f115fa0e3c48a85610abe046422f80250eb222845af86d88087243c49d88c7083622ac2b0855f16be2c0c0ad841d00850ed64a7893712961f6c40f8911115a298c291861901c6185c1da44038b5a021409c82b306fa14d4261864d0f321bf42a5854903aa1b8c33e800f09ad0f862c884be86fb021409c867a85670acc2f8863f10590ace04281390eca18fc0ea85ad06fa14d4159437d810a04e43b2863f0b5a0cf4326837d0a561ea21bec5ad010a04e431f876503aa0ace4bc891f11ae0aec3b18526827302142d686930d3e0acc295854506fa09cc32389910c9a1e6c3cc87a30f4a28cc37e87790d96139c1f085f10fee20ec4c08979123e25144b78955097a22ec2918499058a18644f880e30db204e410c43e18b5a26441f043ff8ace24aa1bec0850566151429586930d3e) (ReplayFast.packedGroup 6 0x151429a833d0a9615240908289068e026431984d306fe11bc194806286ff0e1c1d0872f060e1d12090c07d0c7218fc2a285350241017632185350a8a18e4323815100fa009431f854907be152c1bf82890c660e6c237836d00ba0ca612c832887370184397836886ff14d42a286390c8e01f431f8121867a14ac4ca86510f421e643d189e30dfa1de44e5812086db1524031860d021a18b431485010cf2106417e82390ae10da62a4854b060e0d24120811106d10ca62f4862d0cf20ca44dd436985ee0bd427c839b041104864c087f712aa24cc47883b90b72127458b81210b390c6e1318201044a18b2183c00f040e201c17a42a980fa092a0a8c64302a201f4430415180fa0a1403e82a90a9615240a88349100e02840068b4c855319f415483870d0e18e403e85af0a8a14d419e88810c9a1e6c51985850bed0aa603e854b0a920aa42b88450855318e431f85350d66181c2a286470d0e01f42fa84730a920f7c18382a904820bf41b6836b047e20140fc8834855313e4088843700e20c341544307870a13e420a830d05ed01f631f890900fa151432d876313be022c1ec84ad094a136c05d848309f9076e31c81da820f041c2d042b5856a1942153c5cb1255096e12d8650852b17044bb425b875a171414a41ef8f461de449989cb0fee20ec4b78955123e15842af852702b6116456941e98d4218120f0c0150706167c28082450226017410641bb931619543d18779130e25bc292893280fb01f440440ff91e225e446b87cf01d901f60dd81e90cb603fc342834b0cf61a7c19b863913d6096c28c816b0d0e0cac3b185df009a16b423b86470906028c173898b0e8207bc3cc89c711e225540f0807c80231ca4008425b89f613f44ee810d05de0bcc1c0808b0896104c2d5806308aa0c6a0f4c5490a9607a428b81ff03db0d240f641e98a96152432f81bb0c7e07a40ff863f0dc601c435081110ee6090420c86470e5d07a60dd80ff02a215c433e86270c4218940f484f907060a9c17e41e9803e0e1428084370b3e043456080628377190c07f86390bf606ec32d81e90a1a284427d89dd021e0e041e1865f03862efa0f4c6390376076e31f80e48377190c2a480ff0c7217ec0ed8369003e06ec507857083b703fc31c85fb03b614d419e854b0a92197c29585ad03d219bc2b88633008600340a185e70f56006439c870d005a117434487c90d8a19343cd87a10f321e8c3238a330f26271c3bc8b090566187c58985650556063c55c86110e061aea0f4c0ff0c7217ec2a481c703d20f6c2d541e98c7214d41a4867d040603fc2fd8473141e0e0c280810d0c7e181c3598437061a096c0f4806284071c1c28a851709ee080c1bf86b281ff03fc32183070a92036e06d85a0860f196c1d48b1d07aa0e9a07fc63901fe1d8c18389eb0cf61a14343869f0d420cf419585a30c8e028c0d58567131619443cc89c711e215ac48f430781fe0c1c32d850d0d222842183c0ff0cb60c1c28b84fd0d2313ec087870f0e410c1e31c80e501ff15242a585350c860c1c07f87210d421a4c33c86470d1f13043a382fd05ea0434194872f08de18b233fc5c50b8e22a2183c3070c7e19fc19b853508e6181c0f885710e22130421b830d05e919fe19b81ec860f18e431f83068cc725dc49589670fb222ca330c251090a1e44537893102ee231232bc98512ea234c0bb88b68bab25dc49586c512cd12163c08a2f0b0e1fd40c688d4860f15242a585350d6603fa109c21308320af402f830683e315240f8437d802a04441be80dd13ba121404d424f8a92152c33c824f0ed515c62a4854b002100de0068011006d0d06307891885a31a7430242718d3a0d020f8c3db0b41073e47d88f911b603a444441338ae2243a01dc8430076152c07ec34b0d0900ee42181fd0076176c34c81f101961c8201dc84303fa09c438580fd05120d1c0e7803b002a044409982f70a9219f431986910f060b440eb41cf868e073c03485d50b4500ee421827101fa0d1c14481fd0076198c2a486330f061756330867c807709c407e8289108607f401d85490c6607442d142718cfe210a07ec84303fa195c2a2854901fa178432f85d5001a0d24138465f802e1d3400745d59086195c2a280df03fa03f42f085e3009a17542d685490e161a3c1a4867d0d22197c330863b0ed11db6454818d11891a3e00881430b7a025402185e70a1e006422e868f0dd71adc5a78a8a81fb210c32b854903fa08b407e800d06920be62608a52845b201c11640fd8c6e210c32b854903fa03f434880ff8dc61c8207ec70b1086195c2a2876d01be15240fe8721069201c42d0867d0706168c260863b038e013407f80fd0dd503fe17c850081fb043455a80ff16c603f23b6c8430cae15240fe87210cb301c41e585a08caf1c2c421865b0266196432b867a8cc707f42ea870b026607f4421865b0116210c0fe80730e52270c12941339086196c009811113ba00342818413138604ca32dc3490d09196631b863b0076003c0fe88430b420f6406f85a3038602344e186590cf503f633180fc81ff043455a816b01fd196602686590cb61da608286ea8077210c0fe803b07aa1cb4342470b8e16210a0ebc72f158e075a3b3c2db158d10c611f8a52875f10c41d7475d842e08223acc4f9082a0dfa3aac49712a11d361ed883c8e93))) (q (ReplayFast.packedGroup 6 0xec41e781a50faa0b9c04e80df020106964c589790b76235c4c087cf117626bc478403789f613f44ee810f070205c40078419007a00dc234881882e3118c243410380aa1364263408b82d613ac04540f3802e18fc0f540ed838e011c0fd40b38bba0092057ca2b0ca1005e3238017015e15242a5800d03da2022057c549002e152c0068809002a017431f805502221dcc1a482f7083211a4214858b0e5d00fe2ee85a4802f191c2a585490c7e07fc02a8017073a18fc038803f0e0e13dc4848349034900fe02e81e9002e01541ce80710c7e00fc4844099869a072c150403f8fc201541d283870a96152431f8349060e0434103803f02e228e40e581bf023d005e2a585490c7e07fc321863f002e2422045c10305ce040200bc1ed00ba07a400b880880a707e44028244802f18e431f898b00ba18e402a85490a9602bc248808b004a15142758829095e0d2431f852b002e09045a882fd05fe1cbc1038805047e0db41508453080a0ba415a81d90f4616ec3bc80ed12ce225c3bf8916802f151402a80af092213ac41483490a96152431c80170132014a00bc05500ba15242a580af0922022c2a284eb095e0d2431f82b50f32271c00b8071040e05c40d5812a802f0154275863905d213e402e80250c7e005c1c283f307f620b418d86aa8117022c41c8383016502be0578ad10a420902057c3490c7e02bc079821b048103ce05784890a9615242a2805d0c7e015431c84f9016600944c580f300e220c4183840d05fe00fc023830901ff16ec07f40ed8f9e03b2079c6390c7e262c27c8385076215141a4863f0a961524159809901e616ec51581ab03990ace1d8863f056620b2164c84915d62112159c99500ba18e40128545015e12241a4863f0a92015412e80470e7611a4030803f03f606ac4c087ad102d073632787a113c616744c040b3816628740e68070832b09743b7412b92aa227446b88f10582289a07dc34d0fa1022e2e783c307f21bb202ec0550c720174343863f02562004345850d09ca28440ca84fb0aee118417184910c8e2b4202ec05d0a1a14d4321863f09f6181c04582e3003e1c3c125408b8c7e242402e863f049614d4508810f00aa139428684910c8e2b4427d865b0022022c20c8461079e15e407d8408811714d432d841301150a7e22583830579017602e8808850b0d241f541db80aa1364275801306f9017602e81da81db235c07688f08407183c4b9405d8c8601720a8cacb11e1017631c815100ba145c2a5854903fe017428b89090c720d24101867c833f108420e855e81bb179450140b387960e1202ec05d101102b646985bf119d017602e854b0a9218fc0ff405d8c8e0a141a4805d061a01862bf86e680bb0d2433e82850c7201742d7863f0a96151402a8061074602cc2808415062a0da417e82ff06d6081c11f8071015a204c326879b146e235c14c80dd134a221c13e40ad815a13ac24840b386920a1403083e900aa0e8c33e863f033e152c2a284f9022202cc1c2836900e20bc414f882c81670e8c21b805f07ea0b241f9849101660ca417a836b05661b0c4164329847e08e40fd882c85670dac1b78740850b18e431f834904b71acc33e405d8c7e0d242a5854900aa18e433e86b304b60a1420c830d00b90a16359806107d228e4038811114a6090411f823906d607dc416425b873a0f2c2d58385047e1d620fbc5e503f1067e31f860680bb1dcc183807080ab01745098054832b13a4594407d86921a0202ac05d00aa18fc03e841f0495015631c805502a318fc4c540558c8e054428b890900aa0654036c337155501560a88517121201740a8870700fa145c0ca825b0ec618e44c0896f1266247c46b84cf0b720aec329879b0f421e6451b8717138e23c40fb828502fa25e4036819f00aa22ec1ab8b72850b247c46b82bb1266133c03e89810b72194c3cc89c70f8e07de478807d11ae247c31c8aab065601542b581c104c606ac05b87dd03ed096e31c80e4833b098c0ce8200832b054428b890900fa01740a8819503de0a1212cc111036a140c222862d042e087c3de41958c720cf40a8851704b20d1c323807d0c86265432889810fee21ec4aa893311e225e4154838a82a3017403e84fb09fa038431f81510d3612b426d80bb0ec624220a8c63f1212054402e819503df1a8407141958c7218fc323805d09f607bc27e810f021a277403e876304b2265419582f303fe104c1d5806300aa06540bd81ab04b50aa62d885b91255096e4c08955126611d440b425980ba1a120f7c63f00ba07ae32d890882a318fc154407f8c9a1e84524807f0f461de43c9879b14661fac417892d129e25a44be897308ba1b14589861f0aca0acc308812182ae138a02ec07d0c7215242a5853502a218fc02e85190e0e145423781ef0d0e27e40ff826502420cfc2c5804f071a08741b885f903d6123a0f7c63f0c72262c0a8807d0c72009429a854900ba1c1c0f786a104ca17a20f7c15100fa18e401285350a92017428a846f0e0e083c28c85050c7e151419e852b095608ac12c85e90c5a19e4027838d043a089412281ef0c9a19442dd82a3038a096c15a80b1050d017631f89090c7e152c2a481ff00ba1a1c371405d8c7e18e402e898a82431a8438d405d82a2017435080ee80bb017456e87e10ee6190c323810d02a201f431c80250c7e) (q (ReplayFast.packedGroup 6 0x1fcc4c883e30d6e01543be87851466141c28486fd0ef21e3c08384968117002c00d808b120a16fc32289008117002c00d89050016006c2a288fb0016006c47a800b0036018400b85451322193429587a30ef2139c322808a820b041447f410788ba0edc53781210ac9041647b87d91149022e32687990dfa2cbc24b83b116461e6c5028a290f461de43d08793146623fc291822b12020f8435b8a5f14c623dc1c780f3114a0084545818b0186116a030c01711f1006e1a4867d0c821aca005c06111021514030801b07c6005c295800b011618f44c3410193ca03761df8a050ade28d406281a1134e05cc0c18adb0db22e742af408b802e1514030852b00360f8c005860f0ce1002e4c885af10c219343d1877909ce1e6437e89c70f3628dc5028a3304560d24045894110661fbc4b589511236234c4ba897d0eaa158c559849913e20aec5af85130a3e02dc36b800b113216dc45b85ef146a23b2045c2cb0c9a1e8c3bc84e7156e080c1e080898f9219343cd8a33149a2d7c52f87990dfa28145918b2f080624542b1807b0186184423e406180c2241c030801b002e15142a58549011613b4044867d0c7a1aca045c08b120a16fc480408b920a14ac4c888c10c9a1e6437e808b0bca071c2d283b1092e23ea045c90107ca1f22030c01b002e15144c8852b069219f4359863d00c2261446a8953123a25dc06e881d0115037606e88b881172c940c682b704a21df43c386fd0e32078c0d58497076216aa030c3490036152403085ad045a0be432c4061802e006c1f18545132208ac295864d0f361e643d18a33140a28dc37e877909ce01844a088330fde25ac48d88d312ea1d54559859105762d7c1d88513001603cc45b400b831a002c23c87c080c3005c2958545132219343d1877909ce0d2433e86b30036022c030810081e717941f34061802e14ac2a280f30a1219343cc86fd0f3628cc1a4854900c208b432c808f14a608fc2d283b1020a125c3ff4105892e0412030c0170a56151407985090a0e0f8c2f28061145619343cc86fd0f421c5c3cd8a0514661ffc52f89e10932125c41588cf11661d5c24080b707622d5c0c4809d014a041c088809a820f20f43a285ab06f206ac35a817f03c501861a4867d070e0d243368061050a0fd41b441018f321bf43cd8a33129600dc2f281c70b5103ce326879b1466231c49e8b2501ba22aa045c0170a5615144c8864d0f461de427387990dfa1e6c5028349003615243b0808b045a19640478a53047e16941d880f30202158423f84970232041640f88c9129a040e03d87c88203209c4b3894b119a13443e440f38f321bf424b89368117006c1a4867d0d66151400b89910ec20e1c295864d0f461de43cd8a330bca00dc2af845300c30184334808a806f259c4668b251161006e01b8861002e15144c8854b0a9214ac00d850501e618f4359867d0a16090c39684a30b5a06ea079c055012216b450185a68123264432687610f361e8c519877900ba139c2af80910c9a1e6c51980ff0d8a03cc46240ff925e275c4ba40f38c9a1e84524879b140a1754362802f14f21344492409187de250202ac931130a25b44a9891d12ee250c5b082df0d6d006e01b8909006e006c02a86790c7a15242a2854b020e0f6c1c180150a02044c08589e70ced006e31e8545140601342a5801709e214ac2d385a303e206ac0e8801501be0b9c082801a80ab18f42a485450a96197c01b801708e614ac2fd81c70122007c2d583db03c20e0c38282570a02018c0928054812317ec0e3852b13ce2d8c02a824500ff087410640558bf616b4278899103e607d43c18741120e19343cc86fd039d00de1a4867d0d66018401b805480c30b6c27b842480ab1acc03085450d6611cc1a48017132214ac27c86690c7a015444085af086e19341c3879b0f3228cc37e87ff06a20ffc03f886914be0d144974037806e0d2433e86b3098219b417a401b80360244498896d123a25dc45c82d71135024615789910c9a1e6c3cc8a33138e1bf404881330cc61adc3b687c8806f0d2412d83490cfa11cc01b801f0117015421b84f900c319b4120405d8d8e24ea02ac74300c100de1a486690cf9005e02a805d002e14d434f84a0802f005c343867b002e152c2a4863f0c7227e4343867d067e07fa00bc647002e18fc01b890903de017201bc80900aa00dc31c805d0c7e005c059876301e61464383848d01fa0404045810301fd04063b1805d0c7e01540808349059a1f540a380df0d9e0962080c76308662aac06f40f3802e1d8c02a8037074a0e1c31c805d0c7e02cc27d82e308961c3c23187d501e603fe40986850656262c4f982b481e713ac2078047023d012614f8502806f202400b805d0c8607bc31c805500ba02cc00b80370ec603fc080810301e618fc07e804881ff017431f805503b605c2024c81305d21c1c05981ff08c60124131862d044a04ac0fc40498092102c1e783c7007a08144c580ff05fe0ff417a403780aa017431c80b3002e03cc01b84d9095e13f4086810f13ba13ec080863f0ec61a140ff82f308c6104c1d5844b00c6102c02481af025706ac4c582b50f32271c0954101802e18e402a805d016613ac0b880fd020105c60da811102e2140a080c01700ba015431c80b301e613ac01b87630a3218fc275816b03fe118c2088407008e) (ReplayFast.packedGroup 6 0xb442e401990de25cc5318018805b0d2400fc00b0d09006e2b184d6803325a44b988d10a5e14b45af85630dc9003e005865b0cca23d400b849300161a1412180750cb6005400789eb1322006c00f890700f2124c1218753069a0cac11588db0a5a14bc15883c90f361e643d28a050dfa1b2c5148b23023a02044d383c90f4a1b2c3d087930f36281448289010b7e2acc36c855b14f1005600a80190b55007e249800b002e264434282430cb601d403c85ab0e5a0ec42d684970dde1e8c32689068037002c32d88fe80330e0c1ee400f8016196c030400b802e15242a5800b001e00ec2b4400f8a96152400581ff001615242a58019014219bc0a1801b002e15242a585bd0a8a1eac258800f0ae2003439c870d005a14ac300864116120aac32887990dfa2cbc00b85bd096218043208b09055619443cc80c70f3628142c886fd146618f426b80428033002c2a4854b028607fc2a585490032006e14486330ad100662a585490ad2152c2a48571001a003c00b85bd0cde15143d584b1003e006400d809500431a5c077401f810e003c006803d002e16f4320803f0c7a179c3908043072a16b42ef87448037152c2a485450f56180400b85bd0a5612c415886510f321bf43d187790a461e6c5198571001a003c01e8739005a180459780c5001e1c842ec85ad00861f2435b8a6314be179c1bd85e50042143a005c00b05a2002c00d86651315006e2a2800b067e007c00d80e712a9006e2a2801f00360f0200fc5450036005c4c8800b067e08ac295801f01ce1a8412f802503be10bc315863108a6251402f82a300a6194202fc37106ea0c341638227025e0c9a029c3550f321e8c37e8779165e2c8c24b898112de23c41df855f0aca2a1c063850902bd007e00d824b0cca002a00dc545001619944aa800b0cca242400586651316006c005833f03d2152400f865d0de60a8c2d6822d00be19645298111047e08e43c189b909da014c451405f8b5a280c2d385a303a21914451401f8036005c005866503d215144c8833f06aa14ac3cc86fd092e0ec441e805f003e196421885a4803f14ac3cc86fd092e0ec407985d70c0e007c416883d13720444041405f932225bc3cc86fd092e0ec45918b2f0f461de4115898712662c4c22e83b70aca04dc586815102bd006e00b800b0cca2512005c00b003607f43ce804f8bb60fc200dc545003623ec027801b1211013e2a280170036164c00589910d26190428589950ca2005c295800b0a8a264403f801b0b26190447c808b07c6186c3cd87990f461de4273890311fe23d431e86fd092e0efc5918a05145228cc11588c10a4603b4480401b80160c444c5800b062215144aa801700160c441a4808b07c6151403f80251322186c2a5852b0132013c32289450036197437982a30b76097405982b501be011c0c0819d040208fc0df812905ea017c1418b6480370d244a2879b0f421e643d18a33140a1c5c37e87791452125c5978b2309ce02dc115891f130225bc4bc8523077e16c4531801b11e203ec14d82a111760a8c16781ab093e147c44e401b8b620efc06280c7134e068400d86d88133005c00583110a8a26444a28099015e19741518995049e1c2204cc07f0a8a002c18880170a56186c4c889450f36281451487990dfa125c59187a30ef2139c48a8b2f016e0ec44e38a3301160f8c11588d7123e26042b783bf077a03b44bc8099020223c204cc5490692026408382a100e208fc1cf874905f903b62d88a6316be014436c875b134e117c2ff408b811619044c5808b002e19042a2807f132214ac32287a90c9a036e154892d0b8a25ca045c08b1212002c03f80250a921a4c2f4823d01cd022e00583111316002c18885450a92255408380170a56151403f808b1322036c057865d0166265206dc00b002e0c442a2807f13221e6437e85450a5617ca059c1c50e69022e4a1893b126e243c49f8923118e0f143cc86fd0bd901fe005854b0a9201fc2e986ed0e5a039c04586450cb2041c484408b80fe19142a4854b001601fc2e9872d01ce1a3c484407f801601fc320808b01661bb432c8909009f0d240888a5305ee08e418984690c5a013c2148772811701fc320890900160d24073897900160d24073854512aa005c2a285490016199c1a480e7128a152c32f899101da036c4c5867f011503b600b85450a92002c1a480e7128a1b8c2a5865f132216b4310801f1316022e29584490f321bf45978497016e0ec4041811101360274395812c810701c42d58385047e13e417e407f8016152404580b30dda1964083807f0106241a03fc6ed04ba071c079810b01da07ec0fb82e907ee0d340ca807f0c59042e40281a7048a089433c862a820f005400b83490222039c0eb82408117005c00586670116005c47c8907120223dc357819081170d2407386488017005c005803b120a002c00b81fd0c6e041c01d89010116170c4524107801618dc00b803b120a041c00b800b007607f42a2863b021623fc25888fa8217042c2f0852b11ea23ec460890101160f944528587056e09443be87870dfa1c640f181ab0b51042e04588f711ea23fc48088a508ba1baa083c017001600ec47c408b8bc6280a00dc18514f1002e005801b0c82261a00dc01b00161904149401b8016006c045890680ab26144bb894312a624744b68877106e)))) (q (q (ReplayFast.packedGroup 6 0x11c1e7846304a6102a01bc01713220054017891f0c9a1e644e3805f00161a14195803709e6010e0d588f10ad600f632288d6806f002c342834b0c9a1e6c51989790b0a0e542598932805f0054359800b0cf500560058ba50029006634b80e2802b005400589eb0032241200ac01510ba006600c802d80161d8a00cc00b003200b44f58984805b005443e80198032002c01689eb12a100b600c8015002e264401788db005a23fc48180370cba1e6c3cc8a33140a28dc37e8a290062014c320884f118218f447a858909ae2402017c019001600bc4f588ec805f00bc01bc641132900be0058015003200bc00b8991005a245432e8799138e1bf4018803713d6246c2cc89eb0b5e1a14195856b0c8a234a01bc65d0f321bf401480530f3628145148a330c3200dc42986410c7a269c461807f122d00de4f58873006a190446940358cba1e6437e802900a61e6c5028a290f4a1b2c3d18779138e1e844f18a370ac6020c01a81b905161bd45734035940a28a42ce849501b900be4f5897c805b002c00b89eb128100a61df802e8033005442e861b002a0f04320863d002e264430d80150b5e2adc1a08017132a19443cc86fd006224544f0800f001600a421c802d046e0062016c2030ca21e9436580810f36281408e8a330f92298c01686d500ca14bc0448218805303f430780a0802b002c5d2800b13d600544828015120e005447a803500520054005800f076a1d3c08281c9094500d601480171322003c005803505761a141a7801713d600dc3208a2b1612233c056803d0c9a1e2446240378c82231a01ac029002a002c0078037076a15a2018c0350062126c40f4037802e005400589eb0b2e10e4342832b006d00f60e48722806f264432887a50d9602043cc86fd0f36281451988f911fe1f2c40888fb12020d941f08ab3023a00b435b838f0daa014429787510732125a014c63d005100ae2db86b5018a00aa014c015001627ac48280150052241a017c52d092d00a600b801511f223d401482b111b500a600b8991001e002c10585690d0a240419581350b7e00a447d802d8ca21e9436587c90daa1e6c51985bf149a298c04087990dfa281408e86d90c261cfc4d34029806a00c418e881e803f23143fe8395119d005600587630c7a002c4f5801f069600540168017001e0cac0148991005e21cc41987ef12d625444c2891b12ea22dc01e87e30b8e1e6c3cc87a51466281437e86cb14c6047439f865704e600dc36a8a78806f086435f824906b900be00f834b002a00b4195808b005e25b448e89770c26190445c825111de0ab441b87f311aa12140d1873d0f220c0418184be805f190400589eb003e0d2c00a802d0116005c4c8800f065600a432687a50d961e644e387a10e2e1e6c51b8a05146626541648037005e010c4a6882b11d21f9c48b88b3119e10e408e8a350c26055414681ad15cd00be045864d0f421c5c4ca82c90f3628cc195802f132a19343cc89c70f3628144f5826f0f9216cc0be8387009a27740888505152e027404d80b7051e238c40684d1117d01361e7842b0b5605e433d86690cd619b411484fb03ca0752017c34b16122c94287402d801e179404640299322250c2de890f1282238449e82b10f92267c3cc89c70c82231c20d856b03561c8a00ac641002a007c1a5832b001627ac00b8991001e01ac014898512ea24bc2e280908053005c007800b13d6007c195834b00d61c8421c8991010e00a43f9883710ee25b44a9891d126225dc46a802d00aa1adc2b387610a5e1e1c28485070ab2180a014c087002e003c00589eb003e0cac1a5806b0e4202540b584f1132219343cd87a10f3228cc52489c700ba00bc047804d05ce1d040144095821a147438784fe8053021c01487330d6e1984454408f810e19343d286cb0f32271c3cd8a05132a0d2c39083d5002e0cac04a8aa500e613f4281829f011e14142d28761035602cc47489170ad6233a035c943128224f42df806a802b190400a40df872a04b200ac00b13d616b400b801f06960cac4c8800f00d60054048c9850c9a1e6c51980fe802b005c007800b13d6007c195834b0b5a01ac2fd8991012a13f428182fb0a0a0b6c28d83810ec2083c20c857b004600540168439011e265432680910f361e843d28a0514921b2c01780b3129a21ac48b892b023a14bc30983910dc902ce1ca890d10ae231408e8102812b0d2c0888099082e265404a40998cf6026403981c30b56112c057c66b09f5026600b8715075e004204ac34b097a179c1ca85b280d726444a187d710b6206c49d89370b7a243c4a088e1127a248c18588c70c9a10e42d982470f3201ac1c989c7146a138a045c81d165a22e2043c08b052a24c2016c931072a25da00ac93b136a259a007c017001e002c01d84c2801f003c0168906801f00b4484800b13d600b4482802d10ba003c016807500f2002c00b86850486005410989f7094e0f44257863d120a23e4045864d0f3628cc02e808b010e292a045c5bf054d021e3cd8a3311ee1adc480400f805a003c47d4083863a166c148407f94c62d7c2b186d880c319343cd8a0514522e6c36b821514f1017e00b894480a714bc5d8400f801e002c0f5403d85622662007c00b13d6003a00cc60f0c9a1e6437e8b230f3628145148a3310de25cc46880190111003e0168905001e) (q (ReplayFast.packedGroup 6 0x85c117820880b7046c091805a811b02340008842811b18d44b1408b868e23f2044c54f0a9a18140264015802a242a043c38906420dda042c165010713bc2c040818d5219da03fc8cb0002236203ec53f0a82013203bc44f029e013202bc07700ad01ce5198a05084501c651f867d06960d24026404983560122016c02d139901be200889b1286132c498406d866a0132035c4ad094e0f4427a4065879e20e2030c21704d5017e02381b301a617440a2816c80bb153c2a6804c80b712ec2b0405780f20d4a02ac07300e201bc026405389aa009e0548026809f099c2f88608809b1c0400086c880930cac2b5401f803e1972021c2b1079100f6053847e80770274058847f128d00e6431800110fd00de0008958806b1d1c3184033870600c63878418805f12044a3402b92c600044c740258aa200042a9401f951e2cba00ac00111f9003e000898d0002262400a8001131e18f41b3863f0c8214c42aa852b0ff620fc43f897b128e1fa44ab843f11b216fc329879b0f3228cc5028a370dfa0c942c38a6316be12641c78403030e003c00ccb9b04f90056000898f0c7a005200bc05312ad0056000898d0002263c00c80170029006600089890c7e19042aa80010ff620fc43f897b128e1fa421f88d9024e16fc37d87c904ea1e6c2018a051736052a00bc0010c7e26240008017000200642a1854712f625c44a3870114961e6c5198325001a0f440098b2501e622f200cc52b132219343cd87990f4628cc50286fd0ef2139c4c8883f11e625ec4b8894712ae0c943e48499018a004c2b1807a802f16fc4bd4015800226240008b3c8027190446c400d928e122c4bd4001800214d40b0800c802308841138372801f09e436b814117450036009800d0df20002006c0010d3e1a544c3829300021a5448480010d2a003400b80150022043c08881ff07b2003a00bc0010a6a1d8a00ac687002e000434a894512aa1a8c48f88f1056219743d286cb0f32271c3cd8a0514660a0434f8987107621ec00685350aaa1a14195834b023a07fc21c828f051a276406381ab003222ec39184a30029006612881b10dba0d8200ac9330d6e25e2009c013131500360068909002705bc000400d801a000429a807c8023000429a84fd009215cc252400f800214d44fb81310949003600086950a6a07aa005c75f0f361e645198a050dfa1c9c2b18ab30052014c372400180021a1c005800d03fa032c00781ff0a9609c44ce888c801f1a1c302867d111a013c4ce400d8016003448484ab000227e434380e2801b000400589f90d0e1812005c63500021a1c33d800d001615242a581390016164c2208000801b002c47a800111fe1a34483400b802e00ec00086870196188c07786870cfa0d2412684170d1a050a000c00b0002005c01d89088017000400589c280030004483800b0ec600044c58001002a003c00589eb0c7a261400689f713be21f420b80cb005e02ec33584fc801b261443e83d907ae105c08782bc8003000400c89088003002c3b1801500da00540058001001a129425789f7016e0064555832b0c8a028c4ca86510f32271c0e088f0801b00640068015001e002c00b83cd08960f641e984471556039427d8503066e00941af8683021a007c1c685950c5a06641344001802a01b400a800b000212944fb80170032094c0068077001e19244d8801f0026036407c80f50022104c21684fa80230c4c14380570335000600080170032003400a800f00160ec41e6844b07a6111c05a8aab01ca13ec2818337004a0d7c08682f3003e14a421a862d04d219240cb817b0356260415489fe8003005c00a80190016094c0068077001e29441ec80cb00220cdc4fb84a501ca007c00985ab02ea03642d0864901f203d413d828705de000200fc00f0016005c03989dd06be08240e987670f79006631e8017001a005400589eb006216bc00c8339003e19ec057844b13ee129405b80d3095e193432087a31462016a00fc00b0ec600660068015001601dc00780190cf602f455540198062003403b80150016006400f83cd0b6a27743358764803f005c27a82228033003400a801909c2021200cc00b003200544f580310b5e005c05a88eb0c9a1e6c3d08799146629244e3886900660cac01589f7016e0704320801e8057005c00589eb00ba0ec4015860f01fd00ce55580148063003400a8a5107b227dc01882970b5500c600a800b001a0f644fb80cb0d2e01dc007820b005e036433589dc805f0f6425289f713d601dc06784e1013217ec2d0402d8632223c2628894805725f41768972801b002c0078015001a2aac0a68149009227da006c00d0071005600a802f0059001636d86d7000a00ac0628b40805f2424005803301c900b600a898b002a2424016801512aa0054478801713220054017805f123e00dc005898100621a1419582b10cba1e644e3864511ae16642b54031856219743cc86fd12de21ec0188619006a00f201bc91f11e20ac432e87990dfa00c43cd8a0514521e943658a331302002c43d896f12f200a402985b114c618644d385b700fe0184342832b023a0d7410c821114f100be00a8909002a2554005802f0d0a0cac00a805f006e01342798645132a19743cc89c70086247a026c00f00161a141a585ad0e4216b400586850656005c47889790dd22b3c2e2889d1266) (ReplayFast.packedGroup 6 0xee046803a80d3023404b4067811a01ba016c08d00590176046809280930234192403f811a033201bc08d05d5006e02e8ba48003000400d402580362592010c2bb0f15006e4b18089119601a43cd8a0514660084489808d12c201f44ac868d11fa1f7c045895b004a257c31f8693127201c42628949156600dc00d89270b8a0e540c883b316be12040c380a4806f02344b0807d12b2022446588fd004a257c4b1869300e2252431f8939098a01a43cc86fd0dee125a00dc021122602344b0807d12b2022446588fd004a257c4b1869300e2252431f8939098a022c4ad80690f321bf44e3879b140a28cc3ef83b10216239451a801b12ba039c024803e804b022c4ad89630112232c03487a50d961e8c3bc879b146602344b0802112260aec03e89590d1a1f7c04d861300ce026401b80d9016e1844078860f02ae25742b280250c3a288c47240b7811a258403e895912c6131408e40378112232c4b180690f3628cc59288af011a25840108913057601f44ac868d0b661e8c3bc8393033e183c49380370196257204cc9630112232c034879b146e02344b0802112260aec2c4811c80cf0264045895b011a2584010891312c602244658069088614ac309879b146627140c38b250f32271c47e80670e26183c3b181bd11ca2e1c2b5409992c6022446580690f32271c010891311fa14ac09d813d0ec60a94472408b8c7a258a044c64112c501de06e87b280d302344b0802112260aec03e89590792047200eca7f015e00741ad81e680bb199402e402192c623f4010896480b71a8404486a1142e033a012c9630236046403e80c7004a022c02d82a100ee16aa02dc07d12b202dc08f82cf1126057413981c9115e06ac045808d12c21a340348119018e00dc4a4852b0fbe039c4af81110b9a09443d087a30f4a1c5c3bc86cb01322c3c1b18a4f00b603fa08fc1c9115e06ac045808d12c201f44ac80690232031c4a488cb078a1e8438b80e712be173412881e3031a18f44ad40b7811602344b0807d12b21a340348119018e2524295829b016e007c08ec63f127101a6151811d115e072403488fc823b02344b082c5023708cc48941198ec623f2088c07d12b202344b08689133e0f24088895a80fb258c4b2807d173d02fe23c80bf020501f64b1896500fa1a5433e407d80fa25941a488fc80db0ccc036407d80fa259208bc4670109044e19780f48223190c49c410b868e19f434989628213256c000897a81ab0b940b140c781aa0172055c5390469029605280ab018d02ce13385df0166168207cc97b0b66262203ac2bf031a282c59d4037806612ec01b864b1029009603c80750049020616e8080812b02544c640c781f20362050c0f101b100e601c80c7014101ce063803900e5041e063803916d1001606380390009002e06380390015006e06380390035041601c80c70805040e01c8278820300e415c40ff80721afa03dc0c7007201ea07ec039018e134207dc03915b503e606386b481eb031c01c89a681e300e406385b681df031c01c86c080cf031c01c806681db00e435e40e580721b7a028c03900a1038e01c86da81bb00e436c40d980721b5a06bc62f0f6e09a201dc03b12f5033e3508a3f06760132065c5e51341031e4118001107d030e4d48925099224da05ec5f10e4902ce2f484470c6102c62e28652815f045c2b040ad92e213144a340a78bd61c9204ec5df0e49011e21f803c808b023445e82bf131900f6046898c807726341b389890b7e19343cd8a33131e25c44e2858502fa0114023809d11b221544c68367131216fc326800f131e1e6c502831f0076227c01e8946813b26342df864d0f36281443f883f03ba0272023c509013900ee170803b050d01164c4898d06ce16fc326879b146616144c78045072e0272022c98d131216fc1b3864d0f3628cc2c28387138a1e8c51887990dfa1e843c98a05131e003c1aa897110fe1fec41f80ad031a063c45e80a70dae1b6c229845d08ae1d2c3698935008a18fc4a3838f080601ec23f85570aba02bc4ab860f130617941e8840b008e227c16080f0815f125c24c80c30732185423e40ad8026263a007c98f06ce2634007863d12f5003e4908989002616fc43f883f0576193c2d985c90f3628dc4b2800f04fa18fc2018946801f003c04ec63f128d00ce4ab80011291003e000858308ee00341cb8395070e186c1aa87b10c960bfc43f87fb107e190446c889106020c0c0bb800f133e172445e879b0f4601ec04e860f140a28dc51889710d6209b44c184c505721794572889f0a0a011c33b840b085200ca007c0010b0611dc0068397072a186c1aa87b10c960bfc43f87fb107e09cc180830302ee0aec45e899f0b921e6c3d1827700f6281451b8a31015a25c435884c505722b9444f85050cee279c27d850116c6003c0848ab505b21b8405b8ab0815b000443f87fb0aaa144443c82791746255a04ec5550b7e000430d83550f6221fc3fd8303057609e44cf85c90f3609dc3078a05089a11fc4c18957095e0272053c61f042208c435d40a38a7a035a050cba308f62bdc5b5409d87a2281a00cc0ab0031026e0c789c480bf0b64270805e801712d40054053899a014a014c4b100510156088805481330b0c5ba409580022582048c4cd015204b2047c4b5148e1972030c33117560c3c060837100c2))) (q (q (ReplayFast.packedGroup 6 0x322001c0010c7a00f4007803500ba18fc490894712e225ec2628003012e010c53688f300b2260a001c7a30ef21e6c519863f128e00d44b884c512f624843fd800f0c36017400985230c8201c446c8003130616c45318b5f01ca037438f8005003a22f4003889f002e23cc02f89d71269005e3d286cb0c36186412a8a230c2e03d2003c7a314621e6c51b8a05098a02a406f8100800b251c3cd8a330ff613143d187790a4616c45318b5f0f321bf430d8957068a00a403b85650c32041a001c64111b200d4038863f128e24844b884c50f461de402e80130a4625ec0078003000a171402b4005928e13144bd879b140a2acc3fd8a370042037436880e50e3e1e9436587a11492186c00e88bd00b223cc0028041019624d400686ff0322037c1f682770aba0562002c7a314621e6c51b84c502ba018c4de807b0121000e2cb864111b200d4038863f128e24844b884c50f461de402e80130a461e6437e879b146e2814519897b0ff6003c4ab8ab3011e008406c874b003e02342e2805911e6005c0028003030e001c1cc80bf0abe11e42c640058f3628dc01080dd0f3201c437e89c7000a0eec38e80f4803f251c262897b0f36281455987a30ef2148c3fd8a3712ae0084047801f0f321bf430d801d117a0164479801701d2008c0c38a788047255c06287fb0f3628dc01080dd01b21e9436587990dfa271c5028947000a008c1dd802f0f8203d405c8277032615aa009c7a50d961e8c518879b146e2814519863f128e00d44b884c512f624843fd800f0c36017400989830b62298c320807111b216445af803701ca037400e871f0da222f401f89350202227c01c895700be23cc30c82551446185c07840398f3628cc2d884c516be298c30c87a30ef21e6437e852f005203bc07a81070eb603ec05740138f3628cc4bd803512e218fc4a389210ff6003c30d805d0072016404680ff117a1fe4009801d898a1e6c5028ab30f461de43d087170b2201d40c6805101c602a43e088030eb61b4c00e40398c7e251c01a8971098a25ec3cd8a0515661e8c3bc87a10e2e28dc49087fb001e186c02e88f3056200e432088d90b22008402880e30eb61b4c03485c700ea063405487c11006007623c801c80d300fc02bcaf1126900fe3d08a490f36281426285c5072a1bfc04885570ae900e649088f3056218fc4a3803512e213144bd879b140a2acc3d286cb0f321bf44e38a370ff601744ab80170a5a190403f85910042036406e80f101ee2ae42b58361036e156401c403794c601e2007c00f006b00f431e863f128e00d4034803f095e12d42648957126a00dc00a403f802a25ec01f89830b6218fc4a38641012623642b6879b1466281451b8a6316be01a432088d9012618fc4a389210ff600d42aa8057001a03cc23d403f802a01a401f8034806f028c352846d012a01341a1807d0b0200dc1ac8673150901f61c4867507d501e65af80d880af026c35280250cee1d0c23580b701f202ac01b804c807f1904352863f013602dc02c80250cee0c5c3a18079035211ac366830900fa035c2cf84b9007e033c21b4025816e026c1ac867301ce090404f8024806b00f401a801480ab13240584035806a01a402b80550069015e352809b014a022401284a901c203ac25684df0175015603486a50136029405b802504c2039c02a805708d615dc2be84df02cd00d631e803501fa18fc3208471008e1fec490894712f6255c4798983096a16c42b6879b0f3228cc51b89c70dfa1c9c531858913e2186451a80a0806b0054061803500d103f606180690c7e1fec490894712f6255c47984b5056219443cd87991466281451b89c70dfa005401a8641130623642d889f1146a298c30c8b5f0032028201ac5dd08da1a940328035016e013207cc5770afa04fc01240b78136034c05b80248187155431f8641008e030c49a87fb1242251c4bd800d12ae23642e2858f0ca61e6c5198a3716be298c079c589020501a631e806881d7029425240bf887610f4047409f81560132034c09f00d202fc01e898912f6190446c8177117a2cf41e889b701e614ea05fc5550c7e190401e80690ff624844a3898912f6255c46c80930b7e03e432785c9072e04143cd844d146e162405f40c9820603f205cc6f101e20cb4064409f813e00f2044c0a50136022204fc63d0c8201a431f8071001a03e2031c09f017203aa02bc0630e86081417a80a500ae106404440ff92420b1445e40f7865a044a068c5df01a103b62848507060a03b439b40d58d52026c33b408384ce0d64353832301a9011e0008046806f1a94236862f0d4a11b43db825d047611b4352864105420a6401b80f7010501f6586804c80f301e4232862f0c52087c2ef8268806301f401284270061033607f80cc81830cc417a873101820dc4556875c819b033403140c78d4e12da04cc0c70132013204ec6a70139041e0ad81570141037e2e280de804b13f4012405580aa009207fc51d0049039e086802481a7043c01240cf882a0092066c51b0049031e2a38024816f14dc01240ab8a660092052c5310049026e28880248133150c01240878d52021a011c023020d025e425803c81170b64045409589ba02aa049c89100790236420803c8117034c14e408989f6009203ec503004901c6000889080df023404a400f811a003a035c08d00d5) (ReplayFast.packedGroup 4 0x1fec46c897b128e227c4c182c1015216c42b6879b146628dc0398b5f01da09f200dc0030d4e02f200bc009002e001200cc005003618fc00c401b8006059404182e509be021c356808080330014001804f0012005e009806f11b224d44a3800d113e014c4c1401380b6000a007c003061e0302004c63f019600240018005001e020c04e400f8006099c2ef800f0bbe199c2d0809907ae01ac05d8030801318fc001801b128e000c00d897b000a000c027801300ce002413385df001e011c00d88d9126a003444f802700a9004e001808301a10046001830f00da0dca007c2d30116012c3dd40098006006c01e4005800200f4000863d000a18fc056803a800b18f400240078d720052002c0050c7e251c266889f099224d400a8003061e0594354809b01aa045c042860b08c201b400840058c7a2d644bd89890b7e002400280030d52190446c800f000e194a007c0450582022c44f400996b225ec4c485bf0c7e0014320804711b2194c3cd8a3300922c9400680cb117900160028b58800f2624001879b14662c9448588bd05a60182002c641000a26244bd85bf11b2000c35480070ca60a8c030890a800f1e6c5198b251216002445e400593121904023863f0aaa1fec4a3895712f623642df86530f3628cc5028a37009227145318b5f0032)) (q (ReplayFast.packedGroup 3 0x5400186a7061e0cc43dc800f01ce034c16a835902d2031c1b982650199001e001800500120014003800b8002005c4854007800e00cc0068003000a099c35380010c82042401e87fb12e223cc31f88d9128e242c13f80110016004c4c1400b8c32002a006c005001a005200bc003061e009406a401380ca02ca008c003061e00440368abf0099003600182d3061e0cc451e4007800a1904003800300131a9c2fe80a6800f18fc00c8009000a004c00186a7002e020c05e803d128e003405a80db000e00f400180470ca61e6c502847b0a0a031c00a401780320024002801300060d54016801700360d6408a8971007a) (ReplayFast.packedGroup 1 0x5600140058641000200f431e863f000202b40008003008e001c4bd88d9117a02340a94003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h21 h37 h49 h53 h54 h122 h181
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u55 := (R (R (R u53 (R (R (R Z2723 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u61 := (R (R (R u53 (R (R (R Z2725 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3941,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,Z1841,Z2792⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4014 u63 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u122 Z1308 122),(R (R Z2141 u41 41) u58 58),(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z576,(R Z4083 u29 29),Z576,Z576⟩,Z1492,(R (R Z2327 u105 105) u125 125),Z3470⟩,⟨⟨Z849,(R Z4156 u62 62),Z849,Z849⟩,(R u65 Z1673 65),Z2487,Z3778⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3960,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1099 70),(R u6 Z1923 6),Z2896⟩,⟨⟨Z425,Z4032,Z425,Z425⟩,(R (R Z1374 u89 89) u123 123),Z2203,Z3299⟩,⟨⟨(R u6 Z651 6),(R Z4101 u63 63),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1522,Z2369,Z3563⟩,⟨Z886,Z1724,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3862⟩⟩,⟨⟨⟨Z162,(R Z3978 u63 63),Z162,Z162⟩,(R u71 Z1150 71),(R u55 (R u7 Z1977 7) 55),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z484,(R Z4049 u29 29),Z484,Z484⟩,Z1391,Z2233,Z3328⟩,⟨⟨(R u71 Z717 71),Z4119,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1570,Z2418,Z3620⟩,⟨Z926,Z1768,Z2659,Z3906⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3996,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1200,Z2042,Z3096⟩,⟨⟨Z527,Z4066,Z527,Z527⟩,Z1413,Z2258,Z3380⟩,⟨⟨Z761,(R Z4137 u45 45),Z761,Z761⟩,Z1612,Z2458,Z3712⟩,⟨Z958,Z1798,Z2681,(R Z3922 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1053 u69 69) u117 117),Z1847,(R Z2801 u117 117)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4018 u29 29),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1322,(R u122 Z2159 122),Z3281⟩,⟨⟨Z580,(R (R Z4088 u29 29) u62 62),Z580,Z580⟩,Z1508,Z2342,Z3489⟩,⟨⟨Z856,(R Z4164 u63 63),Z856,Z856⟩,Z1695,(R (R Z2564 u49 49) u54 54),Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3964,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,(R u70 Z1941 70),(R Z2906 u119 119)⟩,⟨⟨Z437,Z4036,Z437,Z437⟩,Z1378,(R (R Z2220 u105 105) u123 123),Z3306⟩,⟨⟨(R u70 Z667 70),Z4105,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1533,Z2381,Z3570⟩,⟨Z897,Z1742,(R (R Z2645 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨Z188,Z3983,Z188,Z188⟩,Z1168,(R u71 Z1993 71),(R u122 Z2998 122)⟩,⟨⟨Z495,Z4053,Z495,Z495⟩,Z1395,Z2237,Z3337⟩,⟨⟨(R u71 Z726 71),(R Z4123 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1575,Z2422,Z3641⟩,⟨Z933,Z1774,Z2663,Z3910⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4000,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1210,Z2049,(R u122 Z3195 122)⟩,⟨⟨Z534,Z4070,Z534,Z534⟩,Z1424,Z2262,Z3386⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,Z1623,Z2462,Z3722⟩,⟨Z981,Z1823,Z2685,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3951 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1069 6),Z1851,(R u55 (R u53 Z2809 53) 55)⟩,⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1346 u25 25) u59 59),(R Z2165 u105 105),Z3291⟩,⟨⟨Z625,Z4092,Z625,Z625⟩,Z1512,Z2358,Z3501⟩,⟨Z866,Z1704,(R u122 Z2582 122),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u55 (R u7 Z1120 7) 55),(R u70 Z1949 70),(R Z2910 u119 119)⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,Z1382,Z2224,Z3315⟩,⟨⟨(R u70 Z676 70),Z4110,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1561,Z2409,Z3579⟩,⟨Z903,Z1746,Z2649,Z3897⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3988 u29 29),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R Z2005 u119 119),(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z507,Z4057,Z507,Z507⟩,Z1405,Z2241,Z3352⟩,⟨⟨(R u71 Z732 71),Z4128,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1581,Z2430,Z3651⟩,⟨Z942,Z1780,Z2667,Z3914⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4004,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1215,Z2061,Z3200⟩,⟨⟨Z553,(R Z4075 u62 62),Z553,Z553⟩,Z1462,Z2270,Z3410⟩,⟨⟨(R u1 Z795 1),(R Z4146 u63 63),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1635,Z2471,Z3758⟩,⟨Z992,Z1829,Z2692,Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),(R (R Z1901 u69 69) u117 117),(R u55 (R u53 Z2819 53) 55)⟩,⟨⟨(R u65 Z405 65),Z4028,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2193 u41 41) u59 59),Z3295⟩,⟨⟨(R u6 Z644 6),Z4096,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2362,Z3515⟩,⟨Z875,Z1715,(R u55 Z2601 55),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3974,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1139 71),Z1958,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z477,Z4045,Z477,Z477⟩,Z1387,Z2228,Z3319⟩,⟨⟨(R u7 Z703 7),(R Z4114 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1565,Z2413,Z3613⟩,⟨Z913,Z1754,Z2655,Z3902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3992,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1193,Z2022,(R u122 Z3090 122)⟩,⟨⟨Z521,(R Z4062 u63 63),Z521,Z521⟩,Z1409,Z2251,Z3373⟩,⟨⟨Z752,(R Z4132 u45 45),Z752,Z752⟩,Z1590,Z2439,Z3690⟩,⟨Z950,Z1789,Z2677,Z3918⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4010,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1290 u25 25),Z2135,Z3247⟩,⟨⟨Z563,(R Z4079 u29 29),Z563,Z563⟩,(R Z1478 u125 125),Z2317,Z3432⟩,⟨⟨(R u65 Z830 65),(R Z4151 u62 62),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,Z2483,Z3762⟩,⟨Z999,Z1833,Z2697,(R Z3936 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3942,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,Z1842,Z2793⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4015,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1312,(R u122 Z2155 122),(R (R Z3262 u119 119) u123 123)⟩,⟨⟨Z577,(R Z4084 u29 29),Z577,Z577⟩,Z1493,(R (R Z2328 u105 105) u125 125),Z3471⟩,⟨⟨Z850,(R Z4157 u63 63),Z850,Z850⟩,(R u65 Z1679 65),Z2541,Z3780⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3961 u45 45),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2897⟩,⟨⟨Z428,Z4033,Z428,Z428⟩,Z1375,Z2214,Z3300⟩,⟨⟨(R u6 Z653 6),Z4102,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1523,Z2371,Z3564⟩,⟨Z894,Z1730,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3863⟩⟩,⟨⟨⟨Z163,Z3980,Z163,Z163⟩,(R u71 Z1153 71),(R u55 (R u7 Z1978 7) 55),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z487,Z4050,Z487,Z487⟩,Z1392,Z2234,Z3331⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1571,Z2419,Z3623⟩,⟨Z928,Z1769,Z2660,Z3907⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3997 u45 45),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1202,Z2043,Z3097⟩,⟨⟨Z528,Z4067,Z528,Z528⟩,Z1415,Z2259,Z3382⟩,⟨⟨Z777,(R (R Z4138 u45 45) u62 62),Z777,Z777⟩,Z1613,Z2459,Z3713⟩,⟨Z973,Z1799,Z2682,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1054 u69 69) u117 117),Z1848,(R Z2802 u117 117)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4019,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1339,(R u122 Z2160 122),Z3282⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),(R (R Z4089 u29 29) u63 63),(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,Z1509,(R (R Z2353 u45 45) u62 62),Z3491⟩,⟨⟨Z858,(R Z4165 u62 62),Z858,Z858⟩,Z1696,(R (R Z2565 u49 49) u58 58),Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3965,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u70 Z1944 70),(R Z2907 u119 119)⟩,⟨⟨Z440,Z4037,Z440,Z440⟩,Z1379,(R Z2221 u123 123),Z3309⟩,⟨⟨(R u70 Z668 70),Z4106,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,Z2382,Z3572⟩,⟨Z898,Z1743,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3875⟩⟩,⟨⟨⟨Z189,Z3984,Z189,Z189⟩,Z1172,(R u71 Z1997 71),Z3052⟩,⟨⟨Z496,(R Z4054 u45 45),Z496,Z496⟩,Z1402,Z2238,Z3339⟩,⟨⟨(R u71 Z727 71),Z4124,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1576,Z2424,Z3642⟩,⟨Z935,Z1775,Z2664,(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4001,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1212,Z2051,(R u122 Z3196 122)⟩,⟨⟨Z550,Z4071,Z550,Z550⟩,Z1427,Z2264,Z3388⟩,⟨⟨Z789,Z4143,Z789,Z789⟩,Z1626,Z2464,Z3746⟩,⟨Z986,Z1824,Z2686,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3952 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),Z1880,(R u55 (R u53 Z2810 53) 55)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4023 u45 45),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1347 u59 59),Z2170,Z3292⟩,⟨⟨(R Z627 u69 69),(R Z4093 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2359,Z3505⟩,⟨Z868,Z1705,Z2583,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R u70 Z1950 70),Z2911⟩,⟨⟨Z468,Z4041,Z468,Z468⟩,Z1384,Z2225,Z3316⟩,⟨⟨(R u70 Z679 70),(R Z4111 u62 62),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1562,Z2410,Z3598⟩,⟨Z905,Z1748,Z2650,Z3898⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3989,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,Z2011,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z510,Z4059,Z510,Z510⟩,Z1406,Z2242,Z3353⟩,⟨⟨Z739,Z4129,Z739,Z739⟩,Z1585,Z2433,Z3653⟩,⟨Z945,Z1783,Z2674,Z3915⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4007,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1269,Z2062,(R u122 Z3202 122)⟩,⟨⟨Z556,(R Z4076 u63 63),Z556,Z556⟩,Z1468,Z2272,Z3422⟩,⟨⟨(R (R (R Z814 u21 21) u25 25) u49 49),Z4147,(R (R (R Z814 u21 21) u25 25) u49 49),(R (R (R Z814 u21 21) u25 25) u49 49)⟩,Z1637,Z2473,Z3759⟩,⟨Z995,Z1830,Z2693,Z3933⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,(R u70 Z1091 70),Z1905,Z2859⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4029,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2194 u41 41) u59 59),Z3296⟩,⟨⟨(R u6 Z647 6),Z4098,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1518,Z2363,Z3545⟩,⟨Z876,Z1720,(R u55 Z2613 55),Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3975 u62 62),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z478,(R Z4046 u62 62),Z478,Z478⟩,Z1388,Z2229,Z3320⟩,⟨⟨(R u7 Z704 7),Z4115,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1566,Z2414,Z3615⟩,⟨Z916,Z1757,Z2656,Z3903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3993,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1194,Z2025,(R u122 Z3091 122)⟩,⟨⟨Z522,(R Z4063 u29 29),Z522,Z522⟩,Z1410,Z2253,Z3375⟩,⟨⟨Z755,(R Z4133 u45 45),Z755,Z755⟩,Z1601,Z2444,Z3696⟩,⟨Z951,Z1794,Z2678,Z3919⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4011 u62 62),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2138 u41 41) u58 58),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨Z564,(R Z4080 u29 29),Z564,Z564⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3433⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4152 u63 63),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1644 1),Z2484,Z3763⟩,⟨Z1000,Z1834,Z2699,(R Z3937 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3944,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1035,Z1843,Z2794⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4016,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u122 Z1314 122),Z2156,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨Z578,(R Z4086 u29 29),Z578,Z578⟩,(R (R Z1505 u29 29) u62 62),Z2329,Z3472⟩,⟨⟨Z852,Z4162,Z852,Z852⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2562 u49 49) u54 54) u58 58),Z3782⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3962 u45 45),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2902⟩,⟨⟨Z431,(R Z4034 u29 29),Z431,Z431⟩,Z1376,(R (R Z2217 u105 105) u123 123),Z3304⟩,⟨⟨(R u70 Z661 70),Z4103,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1528,Z2377,Z3568⟩,⟨Z895,Z1733,(R (R Z2643 u113 113) u119 119),Z3864⟩⟩,⟨⟨⟨Z164,Z3981,Z164,Z164⟩,(R Z1158 u119 119),(R u71 Z1988 71),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z490,Z4051,Z490,Z490⟩,Z1393,Z2235,Z3333⟩,⟨⟨(R u71 Z721 71),(R Z4121 u62 62),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1572,Z2420,Z3627⟩,⟨Z929,Z1772,Z2661,Z3908⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3998 u45 45),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1204,Z2045,Z3098⟩,⟨⟨Z530,(R Z4068 u45 45),Z530,Z530⟩,Z1418,Z2260,Z3384⟩,⟨⟨Z784,(R (R Z4139 u45 45) u63 63),Z784,Z784⟩,Z1614,Z2460,Z3716⟩,⟨Z975,Z1820,Z2683,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1055 u69 69) u117 117),Z1849,(R Z2804 u117 117)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4020,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2161,Z3283⟩,⟨⟨Z616,Z4090,Z616,Z616⟩,Z1510,Z2356,Z3498⟩,⟨⟨Z860,(R Z4166 u63 63),Z860,Z860⟩,Z1698,(R (R (R Z2566 u49 49) u54 54) u58 58),Z3823⟩⟩,⟨⟨⟨Z88,Z3966,Z88,Z88⟩,(R u7 Z1116 7),(R u70 Z1946 70),(R Z2908 u119 119)⟩,⟨⟨Z451,Z4038,Z451,Z451⟩,Z1380,(R (R Z2222 u105 105) u123 123),Z3310⟩,⟨⟨(R u70 Z670 70),Z4107,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1539,Z2387,Z3574⟩,⟨Z900,Z1744,Z2647,Z3881⟩⟩,⟨⟨⟨Z190,Z3986,Z190,Z190⟩,Z1174,(R u71 Z1999 71),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z503,Z4055,Z503,Z503⟩,Z1403,Z2239,Z3341⟩,⟨⟨(R u71 Z729 71),Z4125,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1578,Z2425,Z3645⟩,⟨Z937,Z1777,Z2665,(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4002,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1213,Z2054,(R u122 Z3197 122)⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,Z1456,Z2266,Z3390⟩,⟨⟨Z790,Z4144,Z790,Z790⟩,Z1628,Z2468,Z3749⟩,⟨Z987,Z1825,Z2687,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1883,(R u55 Z2813 55)⟩,⟨⟨(R u65 Z396 65),Z4024,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1354,Z2188,Z3293⟩,⟨⟨Z633,Z4094,Z633,Z633⟩,Z1514,Z2360,Z3508⟩,⟨Z872,Z1707,(R Z2590 u113 113),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u55 (R u7 Z1129 7) 55),(R u70 Z1951 70),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z472,Z4042,Z472,Z472⟩,Z1385,Z2226,Z3317⟩,⟨⟨Z686,(R Z4112 u63 63),Z686,Z686⟩,Z1563,Z2411,Z3599⟩,⟨Z907,Z1749,Z2651,Z3900⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3990,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,Z2016,(R Z3078 u58 58)⟩,⟨⟨Z516,Z4060,Z516,Z516⟩,Z1407,Z2243,Z3355⟩,⟨⟨Z746,(R Z4130 u62 62),Z746,Z746⟩,Z1587,Z2435,Z3654⟩,⟨Z947,Z1784,Z2675,Z3916⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4008,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1283,Z2063,(R u122 Z3203 122)⟩,⟨⟨Z557,(R Z4077 u29 29),Z557,Z557⟩,(R (R Z1476 u89 89) u125 125),Z2275,Z3424⟩,⟨⟨(R u65 Z821 65),Z4149,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1638,Z2480,Z3760⟩,⟨Z996,Z1831,Z2694,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3958,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),(R u6 Z1918 6),(R u55 Z2869 55)⟩,⟨⟨Z421,(R Z4030 u62 62),Z421,Z421⟩,(R (R Z1372 u89 89) u123 123),(R Z2195 u59 59),Z3297⟩,⟨⟨(R u6 Z648 6),Z4099,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,Z2365,Z3546⟩,⟨Z882,Z1721,(R (R Z2618 u49 49) u59 59),Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3976 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z480,(R Z4047 u63 63),Z480,Z480⟩,Z1389,Z2230,Z3321⟩,⟨⟨(R u7 Z706 7),Z4116,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1567,Z2415,Z3616⟩,⟨Z921,Z1760,Z2657,Z3904⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3994,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,Z2028,(R u122 Z3094 122)⟩,⟨⟨Z525,Z4064,Z525,Z525⟩,Z1411,Z2254,Z3376⟩,⟨⟨Z758,(R Z4134 u45 45),Z758,Z758⟩,Z1609,Z2450,Z3707⟩,⟨Z952,Z1795,Z2679,Z3920⟩⟩,⟨⟨⟨Z315,(R Z4012 u62 62),Z315,Z315⟩,(R (R Z1292 u25 25) u58 58),(R Z2139 u41 41),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨Z574,(R (R Z4081 u29 29) u45 45),Z574,Z574⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3437⟩,⟨⟨Z845,Z4154,Z845,Z845⟩,(R (R (R Z1661 u37 37) u41 41) u49 49),Z2485,Z3775⟩,⟨Z1001,Z1837,Z2790,(R Z3938 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,Z1846,(R Z2800 u117 117)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4017,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1316 u89 89),(R u122 Z2157 122),Z3264⟩,⟨⟨Z579,(R Z4087 u29 29),Z579,Z579⟩,(R (R Z1506 u29 29) u62 62),Z2340,Z3479⟩,⟨⟨Z854,(R Z4163 u62 62),Z854,Z854⟩,Z1693,(R (R (R Z2563 u49 49) u54 54) u58 58),Z3783⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3963,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2903⟩,⟨⟨Z434,Z4035,Z434,Z434⟩,Z1377,(R (R Z2219 u105 105) u123 123),Z3305⟩,⟨⟨(R u70 Z664 70),(R Z4104 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1532,Z2380,Z3569⟩,⟨Z896,Z1741,(R (R Z2644 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨Z187,Z3982,Z187,Z187⟩,Z1163,(R u71 Z1991 71),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z493,Z4052,Z493,Z493⟩,Z1394,Z2236,Z3335⟩,⟨⟨(R u71 Z723 71),(R Z4122 u63 63),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,Z2421,Z3629⟩,⟨Z931,Z1773,Z2662,Z3909⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3999,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1207,Z2048,(R Z3103 u123 123)⟩,⟨⟨Z532,Z4069,Z532,Z532⟩,Z1423,Z2261,Z3385⟩,⟨⟨Z786,Z4140,Z786,Z786⟩,Z1620,Z2461,Z3718⟩,⟨Z977,Z1821,Z2684,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,Z1850,(R u55 (R u53 Z2807 53) 55)⟩,⟨⟨Z368,Z4021,Z368,Z368⟩,(R (R Z1345 u25 25) u59 59),(R u122 Z2163 122),Z3284⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,Z1511,Z2357,Z3500⟩,⟨⟨Z863,(R (R Z4167 u62 62) u63 63),Z863,Z863⟩,Z1701,(R u122 Z2581 122),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3967,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R Z2909 u119 119)⟩,⟨⟨Z460,(R Z4039 u45 45),Z460,Z460⟩,Z1381,Z2223,Z3313⟩,⟨⟨(R u70 Z673 70),Z4109,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1540,Z2389,Z3578⟩,⟨Z902,Z1745,Z2648,Z3896⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3987 u29 29),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1178,(R u71 Z2002 71),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z504,Z4056,Z504,Z504⟩,Z1404,Z2240,Z3351⟩,⟨⟨(R u71 Z730 71),Z4126,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1579,Z2427,Z3647⟩,⟨Z939,Z1778,Z2666,Z3913⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4003,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1214,Z2059,Z3198⟩,⟨⟨Z552,Z4074,Z552,Z552⟩,Z1457,Z2267,Z3408⟩,⟨⟨Z791,(R Z4145 u62 62),Z791,Z791⟩,Z1629,Z2470,Z3756⟩,⟨Z990,Z1828,Z2690,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3955,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),Z1889,(R u55 (R u53 Z2818 53) 55)⟩,⟨⟨(R u65 Z399 65),Z4025,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1365,(R (R Z2191 u41 41) u59 59),Z3294⟩,⟨⟨(R u6 Z642 6),Z4095,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1516,Z2361,Z3512⟩,⟨Z873,Z1710,Z2594,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u55 (R u7 Z1130 7) 55),Z1952,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z474,Z4044,Z474,Z474⟩,Z1386,Z2227,Z3318⟩,⟨⟨(R u7 Z691 7),Z4113,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1564,Z2412,Z3602⟩,⟨Z909,Z1751,Z2652,Z3901⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3991,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1190,Z2019,(R u122 Z3089 122)⟩,⟨⟨Z519,(R Z4061 u62 62),Z519,Z519⟩,Z1408,Z2250,Z3372⟩,⟨⟨Z749,(R Z4131 u63 63),Z749,Z749⟩,Z1589,Z2437,Z3656⟩,⟨Z949,Z1786,Z2676,Z3917⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4009,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1286,Z2117,(R Z3208 u125 125)⟩,⟨⟨Z559,(R Z4078 u29 29),Z559,Z559⟩,(R (R Z1477 u89 89) u125 125),Z2306,Z3427⟩,⟨⟨(R u65 Z824 65),Z4150,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1639,Z2482,Z3761⟩,⟨Z998,Z1832,Z2695,(R Z3935 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3959,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),(R u6 Z1920 6),(R Z2885 u54 54)⟩,⟨⟨Z424,(R Z4031 u63 63),Z424,Z424⟩,(R Z1373 u123 123),(R (R Z2196 u41 41) u59 59),Z3298⟩,⟨⟨(R u6 Z650 6),(R Z4100 u62 62),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1520,Z2367,Z3550⟩,⟨Z884,Z1722,Z2630,Z3861⟩⟩,⟨⟨⟨Z161,(R Z3977 u63 63),Z161,Z161⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z481,Z4048,Z481,Z481⟩,Z1390,Z2231,Z3324⟩,⟨⟨(R u71 Z714 71),Z4117,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1569,Z2416,Z3619⟩,⟨Z925,Z1763,Z2658,Z3905⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3995,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1198,Z2034,Z3095⟩,⟨⟨Z526,Z4065,Z526,Z526⟩,Z1412,Z2256,Z3378⟩,⟨⟨Z760,(R Z4136 u45 45),Z760,Z760⟩,Z1610,Z2456,Z3708⟩,⟨Z957,Z1797,Z2680,(R Z3921 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4013 u63 63),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2140 u41 41) u58 58),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z575,(R Z4082 u29 29),Z575,Z575⟩,Z1481,(R Z2326 u125 125),Z3443⟩,⟨⟨Z847,Z4155,Z847,Z847⟩,(R u65 Z1670 65),Z2486,Z3776⟩,⟨Z1002,Z1839,Z2791,Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
