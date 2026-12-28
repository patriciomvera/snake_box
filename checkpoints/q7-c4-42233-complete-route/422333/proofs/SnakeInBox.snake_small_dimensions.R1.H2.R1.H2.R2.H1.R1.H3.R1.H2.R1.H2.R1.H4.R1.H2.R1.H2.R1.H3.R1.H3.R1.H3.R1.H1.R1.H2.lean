import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2368195 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 66524279136309) (lf 9150593986187843141784) (lf 17249067249)) (node (lf 46732801155093) (lf 9371806279240076607646) (lf 123710025162911) (lf 3408215)) (node (lf 10537361557) (lf 129207314768067) (lf 13429788191944845393964) (lf 14227767303)) (node (lf 1400875) (lf 121510330671253) (lf 2023607) (lf 131953610063926))) (node (node (lf 188423) (lf 136901614280857) (lf 9224371956933029675162) (lf 3326211)) (node (lf 47832447000599) (lf 13624713411) (lf 106390194929471083827036192) (lf 3391851)) (node (lf 14966595743) (lf 8707854109071898132676) (lf 16980484269) (lf 12080021521)) (node (lf 11611234469) (lf 9076798002144061571270) (lf 17114816731) (lf 138551887888456))) (node (node (lf 1679517) (lf 1548349) (lf 139103322218715) (lf 3424531)) (node (lf 18143619768329) (lf 47834058006599) (lf 15906414757) (lf 3449251)) (node (lf 15100813465) (lf 1712209) (lf 9372026984762365821102) (lf 16644186232)) (node (lf 12819226795) (lf 66526426882073) (lf 1153060609606910172) (lf 123159932829786))) (node (node (lf 270353) (lf 139100905971869) (lf 9298154428528259072156) (lf 3440955)) (node (lf 87421711769747) (lf 99135754527527676485861384) (lf 1630363545496281162) (lf 14362001413)) (node (lf 12282290339) (lf 14430150867) (lf 2056403) (lf 109963242962996)) (node (lf 103366442524836) (lf 136904298930391) (lf 70927023841401) (lf 139654620758136)))) (node (node (node (lf 1335443) (lf 12416639157) (lf 52232909840411) (lf 17249050873)) (node (lf 117108525670547) (lf 12819308705) (lf 122610245099679) (lf 3391835)) (node (lf 14832378013) (lf 5436448843) (lf 132507057873069) (lf 14630469639)) (node (lf 102816082665643) (lf 990909030104334484) (lf 8121032761) (lf 116560715481146))) (node (node (lf 1237127) (lf 16711622809) (lf 1810525) (lf 3383707)) (node (lf 118207768879251) (lf 945866985711370435) (lf 123710025179345) (lf 3342701)) (node (lf 12819095703) (lf 5302214727) (lf 69826572574799) (lf 12483436602)) (node (lf 15906250925) (lf 9076798002144061472918) (lf 16846119099) (lf 128657088397396))) (node (node (lf 1302673) (lf 16980091067) (lf 121510733455517) (lf 3162395)) (node (lf 84628054252200188107210760) (lf 13490512067) (lf 1605796) (lf 3359103)) (node (lf 11476983971) (lf 62128917192777) (lf 111225898279995991999184944) (lf 17046839422)) (node (lf 16040583343) (lf 66526426865737) (lf 1153060608667254972) (lf 139652607492186))) (node (node (lf 1450129) (lf 69823216705567) (lf 69825498701915) (lf 3547567)) (node (lf 120409073885339) (lf 972891882211803272) (lf 138004750246123) (lf 16643981317)) (node (lf 1499303) (lf 14698602707) (lf 991285) (lf 123157382692916)) (node (lf 1499191) (lf 136903762043033) (lf 70927023808609) (lf 1499191)))) (node (node (node (lf 73733) (lf 16711622839) (lf 122610379350227) (lf 17249018097)) (node (lf 117110136348821) (lf 1153025970829459632) (lf 140202699579551) (lf 3318163)) (node (lf 8117414157133615939732) (lf 14832738507) (lf 139104127639757) (lf 16107044871)) (node (lf 129205167055019) (lf 1540282755513507862) (lf 140754200477880) (lf 131953878499386))) (node (node (lf 9740205138888510980100) (lf 1414163272302936090) (lf 53332555816989) (lf 3244301)) (node (lf 118208171532435) (lf 117111747289283) (lf 141302345474265) (lf 3441009)) (node (lf 53328528793625) (lf 14966989007) (lf 17114734831) (lf 14362001425)) (node (lf 3288719403) (lf 48934106603593) (lf 141304224768221) (lf 139652204838996))) (node (node (lf 1433735) (lf 139100906021037) (lf 139103322218709) (lf 3211569)) (node (lf 6789122479188201341064) (lf 13893165251) (lf 16510730406) (lf 3473791)) (node (lf 1351843) (lf 132506252353743) (lf 1153054011731837136) (lf 116558433779736)) (node (lf 1450159) (lf 53332287234073) (lf 1720445434923302974) (lf 138553498501216))) (node (node (lf 1812127763) (lf 12819325103) (lf 69825364451415) (lf 3424585)) (node (lf 837756402579759250) (lf 58829979607107) (lf 1126030764565946538) (lf 1187847)) (node (lf 11208532105) (lf 14698569875) (lf 17114800375) (lf 138550545711156)) (node (lf 1396149973036613654) (lf 136903762026697) (lf 70926889525345) (lf 1396149973036613654)))) (node (node (node (lf 1220741) (lf 12416622745) (lf 121510733373595) (lf 3162371)) (node (lf 7822230220957885309060) (lf 1153024871049330848) (lf 9371950412022486253726) (lf 3473761)) (node (lf 6375858207) (lf 15906513101) (lf 16175177901) (lf 16912539772)) (node (lf 1417261) (lf 135804653084887) (lf 17114833147) (lf 117661166649416))) (node (node (lf 1286289) (lf 1126004373065261210) (lf 68725987057693) (lf 3211535)) (node (lf 7896026202252887867526) (lf 14295834821) (lf 9445746397716005191840) (lf 3252619)) (node (lf 15100813471) (lf 16040714443) (lf 16040943823) (lf 15033573472)) (node (lf 7449600047) (lf 66526963769431) (lf 141304224653533) (lf 131955757547606))) (node (node (lf 1695919) (lf 16980091061) (lf 139103053717709) (lf 3506487)) (node (lf 1269787) (lf 1646665) (lf 66528037642313) (lf 12080021509)) (node (lf 1417381) (lf 8265082710607389065360) (lf 1153054011731607728) (lf 136349643374616)) (node (lf 1974449) (lf 119311441764553) (lf 9445881521099734106302) (lf 136355548954736))) (node (node (lf 10403111059) (lf 12819292319) (lf 140202833862875) (lf 3342667)) (node (lf 4093878299) (lf 120410282221763) (lf 1941613) (lf 12080701492)) (node (lf 96768164659336) (lf 121510330785941) (lf 2089207) (lf 117659958689846)) (node (lf 1107986675685179542) (lf 123709622395033) (lf 141304359002337) (lf 1107986675685179542))))) (node (node (node (node (lf 1204359) (lf 66524279136281) (lf 9150593986187708924056) (lf 17249067233)) (node (lf 83418980840616371454885892) (lf 12819341489) (lf 140202833862815) (lf 3424599)) (node (lf 12684861595) (lf 981897982156300482) (lf 16175177963) (lf 14228185172)) (node (lf 58827831877675) (lf 990910679573217476) (lf 16577650871) (lf 136351656640566))) (node (node (lf 319495) (lf 1515673) (lf 9224371956933029609626) (lf 3350935)) (node (lf 47830836371475) (lf 14161584323) (lf 106390194929469984315408416) (lf 3441003)) (node (lf 10671579287) (lf 1695823) (lf 9298240007368015970476) (lf 12080783412)) (node (lf 12684992683) (lf 8191327264458147414166) (lf 17114816699) (lf 117661971955796))) (node (node (lf 1679533) (lf 12685107381) (lf 123709890977949) (lf 3178773)) (node (lf 31338296188951) (lf 12027628456416746422278) (lf 1933508) (lf 3187075)) (node (lf 8264866511433774596240) (lf 53331750395977) (lf 1974385) (lf 16912449553)) (node (lf 16040452267) (lf 53332287332425) (lf 1153060609606910140) (lf 131956025983066))) (node (node (lf 663569) (lf 1564735) (lf 9298167940976408625308) (lf 3522875)) (node (lf 120407194837147) (lf 7969930299079227113608) (lf 1630363545496281130) (lf 14362386518)) (node (lf 1368227) (lf 14698586323) (lf 16779231442) (lf 116560312827956)) (node (lf 103366442524820) (lf 123709622509721) (lf 70927023841393) (lf 139654889193596)))) (node (node (node (lf 1597587) (lf 101717107974297) (lf 1558297154291458122) (lf 141304224686305)) (node (lf 117110136283283) (lf 17248542897) (lf 140202699612367) (lf 3440987)) (node (lf 12684861589) (lf 5167996997) (lf 16980484331) (lf 14630838362)) (node (lf 102815948431523) (lf 990910679573102740) (lf 13872528070709319761976) (lf 117660227125306))) (node (node (lf 1368199) (lf 1531963) (lf 53332555817045) (lf 3178761)) (node (lf 100615985504407) (lf 1613893) (lf 141302345490649) (lf 3285391)) (node (lf 14966579351) (lf 6375989323) (lf 69826572574767) (lf 13422960712)) (node (lf 12684992677) (lf 9076798001593970114710) (lf 9372081034554964132026) (lf 131955623329876))) (node (node (lf 1433745) (lf 103916399665325) (lf 139103053766861) (lf 3178785)) (node (lf 84628054252200188107194376) (lf 118211393167559) (lf 15839297700) (lf 3383707)) (node (lf 93469629776035) (lf 101553310987325458780586000) (lf 111225898279995991998988336) (lf 98966247473176)) (node (lf 1450033) (lf 48933972287513) (lf 2089087) (lf 128657893703776))) (node (node (lf 1712273) (lf 69823216672799) (lf 69825498701911) (lf 3178821)) (node (lf 102815008776339) (lf 1663051) (lf 138004616011947) (lf 16644087928)) (node (lf 11745419427) (lf 14430134467) (lf 1024085) (lf 128654940913716)) (node (lf 1396149973103861798) (lf 123709622493385) (lf 70927023743073) (lf 1396149973103861798)))) (node (node (node (lf 172037) (lf 12416639129) (lf 138003676373211) (lf 17249018081)) (node (lf 6641530511650192507012) (lf 1153025970829459616) (lf 8265145767599913156766) (lf 3375457)) (node (lf 1302559) (lf 15906480331) (lf 139104127639725) (lf 16643981319)) (node (lf 129205167022243) (lf 1540279456911376406) (lf 1153058410315055288) (lf 136351925076026))) (node (node (lf 13490135177) (lf 1414164371814563866) (lf 53332555767885) (lf 3260685)) (node (lf 118209782145171) (lf 13758931139) (lf 123709622460577) (lf 3457393)) (node (lf 10625473221738958618640) (lf 16040730831) (lf 16175194319) (lf 14362484822)) (node (lf 3288719399) (lf 66526426882133) (lf 139105067180253) (lf 119861129461846))) (node (node (lf 1695879) (lf 139100906021021) (lf 123709890928797) (lf 3375413)) (node (lf 7969822190145161576596) (lf 14430036163) (lf 15973531814) (lf 3506559)) (node (lf 11611185315) (lf 123709085556937) (lf 1153054011731837104) (lf 117657945423896)) (node (lf 16174686383) (lf 66526963769369) (lf 1720444884026638398) (lf 139653010145376))) (node (node (lf 1234000593027235859) (lf 12819325087) (lf 69825364418639) (lf 3490121)) (node (lf 981871590655615122) (lf 12175256455500821782594) (lf 1071986469458493610) (lf 1187975)) (node (lf 11879620745) (lf 1744981) (lf 2040055) (lf 139650057355316)) (node (lf 855785096552431766) (lf 119311307448473) (lf 70926621089889) (lf 855785096552431766)))) (node (node (node (lf 1351813) (lf 16711622837) (lf 122610245066907) (lf 3187075)) (node (lf 1237015) (lf 1597507) (lf 1843297) (lf 3490145)) (node (lf 10805829787) (lf 14832738501) (lf 139104396091597) (lf 17046683655)) (node (lf 3288703019) (lf 122610110881943) (lf 16980599019) (lf 123158724870216))) (node (node (lf 1417361) (lf 9224227824150619963546) (lf 105181121517887267174711324) (lf 3260687)) (node (lf 7896026205551489900678) (lf 14295867589) (lf 9445746397716005126304) (lf 3375481)) (node (lf 10805813401) (lf 14966972615) (lf 16040943791) (lf 15704662122)) (node (lf 11879702699) (lf 53332287348761) (lf 141304224653501) (lf 136353804124246))) (node (node (lf 927837191354318982) (lf 16980091053) (lf 139103053717661) (lf 3522871)) (node (lf 50031738724379) (lf 99135164195684672269221896) (lf 1925227) (lf 12080685108)) (node (lf 1482917) (lf 8855378520966094717072) (lf 1153054011597390000) (lf 138548666662936)) (node (lf 11363464596172608667668) (lf 136903762043093) (lf 9445881521099733975230) (lf 138554572243056))) (node (node (lf 14161240211) (lf 17114325175) (lf 123710025195679) (lf 3490127)) (node (lf 4093911069) (lf 129207314784459) (lf 68727060930667) (lf 12214255623)) (node (lf 101166211170440) (lf 121510599237829) (lf 17114783959) (lf 119858981978166)) (node (lf 1107989974220062870) (lf 136904298930329) (lf 17249067261) (lf 1107989974220062870))))) (node (node (node (node (lf 1335431) (lf 66524279119897) (lf 1794139) (lf 141304224751857)) (node (lf 86321931657363) (lf 12819341473) (lf 122610245099727) (lf 3490135)) (node (lf 14832345243) (lf 1053955576194228418) (lf 139104396091627) (lf 14362001415)) (node (lf 58827831894059) (lf 990910679573217428) (lf 2039929) (lf 138550679928886))) (node (node (lf 581639) (lf 2039993) (lf 9224362949183415074970) (lf 3449251)) (node (lf 47832447049751) (lf 13624729795) (lf 123710025212121) (lf 3457387)) (node (lf 12819095707) (lf 6376005711) (lf 1957999) (lf 12214255633)) (node (lf 15906218155) (lf 9076798002144061571222) (lf 16846250203) (lf 119860995244116))) (node (node (lf 918828892453732484) (lf 12685107373) (lf 121510733455565) (lf 3375385)) (node (lf 31338296188937) (lf 12027664488512300269574) (lf 1933476) (lf 3219847)) (node (lf 11208532131) (lf 62127843418185) (lf 62129856913489) (lf 16912621692)) (node (lf 12819226791) (lf 66526963769429) (lf 1153060609606779068) (lf 136354072559706))) (node (node (lf 1187977) (lf 69823216705591) (lf 1826911) (lf 3309887)) (node (lf 102814874558611) (lf 936859236700815496) (lf 13355938164705535279146) (lf 14630821978)) (node (lf 12282355879) (lf 14295916739) (lf 1024121) (lf 117659824472116)) (node (lf 101167217803412) (lf 136903762043081) (lf 70927023841377) (lf 101167217803412)))) (node (node (node (lf 1597603) (lf 136901614297269) (lf 1558297154291458074) (lf 17249050865)) (node (lf 117108525703317) (lf 12685090977) (lf 140202699612319) (lf 3490139)) (node (lf 14832345237) (lf 6241755211) (lf 15906726093) (lf 15033171975)) (node (lf 129205167038635) (lf 1761367) (lf 141303956054201) (lf 123157785346106))) (node (node (lf 1630343) (lf 1414164371881812010) (lf 53332555817037) (lf 3178765)) (node (lf 118208171548823) (lf 11953868503918561476612) (lf 123710025179297) (lf 3375473)) (node (lf 14966841503) (lf 100949364644900102929465414) (lf 16175194347) (lf 14227767313)) (node (lf 15906218149) (lf 1777753) (lf 2072701) (lf 136353669906516))) (node (node (lf 1695889) (lf 103916399665309) (lf 139103053766813) (lf 3211553)) (node (lf 119307280507017) (lf 13893181639) (lf 16040648871) (lf 3408255)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 111225898279995991730552880) (lf 100065759117336)) (node (lf 62125695688749) (lf 66526426865689) (lf 1720445434923434078) (lf 131956428636256))) (node (node (lf 1204243) (lf 11732412989545260630046) (lf 53332690001951) (lf 3342663)) (node (lf 120409073901723) (lf 58829979623499) (lf 130307900137643) (lf 16912449541)) (node (lf 12282290339) (lf 14430134419) (lf 1024053) (lf 131953475846196)) (node (lf 1396149973103861782) (lf 136904298930389) (lf 70926889590897) (lf 1396149973103861782)))) (node (node (node (lf 565253) (lf 16711622839) (lf 122610379350171) (lf 17248952545)) (node (lf 7822122132367603810436) (lf 1153025970829394080) (lf 9371954918371161129118) (lf 3408225)) (node (lf 2214846487) (lf 14027432133) (lf 16980517101) (lf 16644104312)) (node (lf 837765199746654370) (lf 12617996333166656798742) (lf 136905708208312) (lf 138550948364346))) (node (node (lf 7379382255801213173892) (lf 855787295844155546) (lf 53332555767837) (lf 3326221)) (node (lf 6715326495144419672198) (lf 14295802051) (lf 9445746397716005191888) (lf 3482023)) (node (lf 10625756950164884652048) (lf 13893198023) (lf 16175194287) (lf 14630920282)) (node (lf 4228259887) (lf 48934106603545) (lf 139105067180221) (lf 123159664394326))) (node (node (lf 1433759) (lf 12685058221) (lf 139103322218701) (lf 3359031)) (node (lf 7969822190145161576584) (lf 14430101703) (lf 16510402726) (lf 1187845)) (node (lf 12148056227) (lf 132505178579145) (lf 1085498367919390896) (lf 123155503644696)) (node (lf 1450157) (lf 66526426767385) (lf 140204578824383) (lf 136355146301546))) (node (node (lf 10134659219) (lf 17114325179) (lf 123710025195735) (lf 3162443)) (node (lf 981886983952629915) (lf 12175328513094859710530) (lf 1126029664986939562) (lf 10200743943)) (node (lf 12416491657) (lf 121510599237843) (lf 16712130775) (lf 109963377180726)) (node (lf 1107989974287311014) (lf 136903762026649) (lf 141304359002361) (lf 1107989974287311014)))) (node (node (node (lf 1613957) (lf 12416622745) (lf 9224371956933029675210) (lf 3219847)) (node (lf 17044108140563) (lf 5033746499) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 10805829783) (lf 15906480325) (lf 139104396091565) (lf 10200743953)) (node (lf 4094042157) (lf 135804250415255) (lf 16980599003) (lf 131954818023496))) (node (node (lf 1679505) (lf 1126003273486385306) (lf 123709890978005) (lf 3293455)) (node (lf 7896026205551422750854) (lf 7822338331541218279556) (lf 9445746397715736690848) (lf 3408249)) (node (lf 123705863938201) (lf 16040714439) (lf 17114718415) (lf 16107315312)) (node (lf 12819243183) (lf 66526426882121) (lf 141304224522429) (lf 138552827412566))) (node (node (lf 1187857) (lf 16980091037) (lf 8265136760400524181660) (lf 3359035)) (node (lf 50031738707987) (lf 99135754527523827993837576) (lf 59930564976683) (lf 14227767301)) (node (lf 12148121765) (lf 8855446076609906966672) (lf 2056439) (lf 100067638165556)) (node (lf 103916265447589) (lf 119311441764505) (lf 9408965512754617893054) (lf 139654083887216))) (node (node (lf 945840594210685075) (lf 17114325167) (lf 123710025162959) (lf 3178833)) (node (lf 6241394717) (lf 120410416439491) (lf 62129722712141) (lf 12482723847)) (node (lf 101166882275464) (lf 121510599237781) (lf 17114783927) (lf 123157516910646)) (node (lf 1515577) (lf 136903761928345) (lf 141304358969585) (lf 1515577))))) (node (node (node (node (lf 1597575) (lf 12416639157) (lf 51133398212635) (lf 141304224751841)) (node (lf 117108257235091) (lf 12819308721) (lf 140202699612375) (lf 3539287)) (node (lf 10805813397) (lf 1053962173398221003) (lf 132507057873101) (lf 14362402902)) (node (lf 58827831861283) (lf 972894631594852500) (lf 8121032793) (lf 139650191573046))) (node (node (lf 1122439) (lf 16711622809) (lf 9224371956382669815962) (lf 3514795)) (node (lf 87421443301523) (lf 14161600707) (lf 141302345490653) (lf 3539307)) (node (lf 14966579355) (lf 7449747535) (lf 69826572574827) (lf 12215001142)) (node (lf 11879686309) (lf 9076770979996205891734) (lf 16846250171) (lf 123159530176596))) (node (node (lf 9961593105864873607174) (lf 12685107357) (lf 139103053766869) (lf 3424537)) (node (lf 84628054252196339615170568) (lf 118210990497987) (lf 15839297700) (lf 3416479)) (node (lf 11476967587) (lf 62128917192781) (lf 111225898279995991999184976) (lf 17046683665)) (node (lf 16040452263) (lf 53332287332377) (lf 1139548160517701820) (lf 138553095848026))) (node (node (lf 1319057) (lf 69823216705583) (lf 53332690034775) (lf 3350935)) (node (lf 120407060603027) (lf 972891882211819656) (lf 1630363545428901930) (lf 15033171973)) (node (lf 1433767) (lf 14295916691) (lf 991317) (lf 119858847760436)) (node (lf 103366241058964) (lf 119311441666201) (lf 70927023808625) (lf 103366241058964)))) (node (node (node (lf 873787397950718084) (lf 1515703) (lf 1558297154224209946) (lf 17249050849)) (node (lf 117110136316053) (lf 855787295642878112) (lf 140202699579599) (lf 3342685)) (node (lf 14832607389) (lf 13758980293) (lf 15906726061) (lf 15704342535)) (node (lf 102816082649251) (lf 1540282755513507910) (lf 140754200477912) (lf 128655343566906))) (node (node (lf 9739988966106397196292) (lf 1414164371881811994) (lf 68725987057755) (lf 3195149)) (node (lf 118209782161559) (lf 13490495683) (lf 123710025113761) (lf 3408241)) (node (lf 8191210140627843104918) (lf 14027448523) (lf 140203907735787) (lf 14228267092)) (node (lf 15906349229) (lf 53332287348821) (lf 141304224768237) (lf 138552693194836))) (node (node (lf 1302663) (lf 139100906021045) (lf 123709890928845) (lf 3277089)) (node (lf 119309428007063) (lf 14430052551) (lf 16510730438) (lf 3441023)) (node (lf 12148056227) (lf 123709085573321) (lf 141303419347153) (lf 109961363914776)) (node (lf 1369121227842879504) (lf 66526963769417) (lf 1720445434923434046) (lf 136354475212896))) (node (node (lf 1543675923) (lf 12819325111) (lf 69825498701903) (lf 3375433)) (node (lf 120409073868947) (lf 58829979639883) (lf 1126030764565946570) (lf 16912523388)) (node (lf 12416508069) (lf 14698569923) (lf 696373) (lf 136351522422836)) (node (lf 1396146674501730326) (lf 123709622493337) (lf 70926889590881) (lf 1396146674501730326)))) (node (node (node (lf 1122437) (lf 1515701) (lf 121510733439131) (lf 9482770506747171700960)) (node (lf 7822230220957683957892) (lf 1153025970560958624) (lf 9371954918370892693662) (lf 3440993)) (node (lf 2080595991) (lf 14832771277) (lf 16175177933) (lf 16912449543)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 140754200232120) (lf 116561655005256))) (node (node (lf 9887797121271134814212) (lf 1126004373065261226) (lf 68725987057741) (lf 3162383)) (node (lf 7895918115861830975622) (lf 13758963909) (lf 8302034753247350751392) (lf 3506545)) (node (lf 10805829785) (lf 14966972619) (lf 17114718443) (lf 15033171985)) (node (lf 4228243499) (lf 53332287348809) (lf 139105067049149) (lf 128657222615126))) (node (node (lf 1695903) (lf 12685058205) (lf 139103322218653) (lf 3424567)) (node (lf 7969822190145161560200) (lf 7896134315035445444742) (lf 135255903748262) (lf 1187973)) (node (lf 12148121765) (lf 132506252353741) (lf 9445818464107209818288) (lf 131951596797976)) (node (lf 16174686381) (lf 123709622509781) (lf 9445881521099734106334) (lf 138554169589866))) (node (node (lf 10403094675) (lf 12819292335) (lf 123710025195727) (lf 3195211)) (node (lf 1286173) (lf 113813212455107) (lf 1126030764498567338) (lf 12080021511)) (node (lf 101166882275492) (lf 121510330785989) (lf 16712130743) (lf 116560447045686)) (node (lf 1107989974287310998) (lf 136904298930377) (lf 141304359002353) (lf 1107989974287310998)))) (node (node (node (lf 73735) (lf 16711622837) (lf 8191345281055680184474) (lf 3227907)) (node (lf 47830433718291) (lf 13356277955) (lf 106390194929471084095537184) (lf 3359083)) (node (lf 12819112095) (lf 15906611405) (lf 16980484301) (lf 10201735192)) (node (lf 7315267629) (lf 122609976533143) (lf 16980598971) (lf 136352864600136))) (node (node (lf 1417373) (lf 1126004372998013082) (lf 123709890977997) (lf 3326223)) (node (lf 1253401) (lf 1630279) (lf 9445746396616225063072) (lf 3424633)) (node (lf 15100813469) (lf 16040845519) (lf 17114718383) (lf 16643981329)) (node (lf 11745452199) (lf 48934106505241) (lf 139104127525053) (lf 139652339056726))) (node (node (lf 139273) (lf 139100905971885) (lf 9298167940976811278492) (lf 3391803)) (node (lf 10404368998033204142098) (lf 99135754527527676485877768) (lf 61030076604459) (lf 14228168788)) (node (lf 1368103) (lf 8855446076609906933904) (lf 2023635) (lf 102266661453876)) (node (lf 103915996881045) (lf 123709622509769) (lf 2105473) (lf 138555109113976))) (node (node (lf 1220629) (lf 17114325151) (lf 140202833862871) (lf 3359063)) (node (lf 10805813403) (lf 129207314800843) (lf 62129722712109) (lf 13422362631)) (node (lf 101166882259080) (lf 119311307415701) (lf 2023639) (lf 128655075131446)) (node (lf 31339772813337) (lf 8265118743802991411352) (lf 17249067257) (lf 31339772813337))))))
set_option maxRecDepth 524288 in
private def p2368195 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe43018463100a117a079c91112321d042b888230e7a245c4898745090e1ccc0798465085217fc13d87270ada1c8c43c83ad07ea0fc41f6871f0e561ce447983490c4a1a0a470c1fd044e23840f6427b8bfe01a4033827b1237084414b49199226243a411c9110c02208c488491792261d1448885df122e1d042f6873d104701ac0348822922f177c48889158ae2219a489c48701e60134024844708a2124a488c48701e601340248497087a1262434c57510d1121e07984870e8221762ba885c920b151c36486cb0d59121e2438905121f15943a2490d80ce01940fe820104061c8c38f83dd011e035a485c5650e8124261318296920f169c2b1490581e60134024844708a21252243c0f306c200f401c847f090e15ec22f88f78b32158a477c5f306920f3c24e44a58e4617ec47b441186c2158a079c03d007203cc208847f090e1172208c411094a18a439e48dd80d601a42ac85b90aa918a603580690a2a18342ad44a5807a00e4252845d082603cc1b48739082210a431487270b06158a314c7490e5e119447785eb00d2019c483872b120a1a4c31486c90ba2098c132860911b9241e0358065059e0f941734905878621de1a4849c894b03cc25284a7120221dc3a0490383d61b3c32bc6c10cad24062b3872e900f166c40345b78b6e167c0348067009601244138281052923fe12c829491f301a403381fd1041209e0348067104d1046079803d0072118c23a846081e7013402480f30822125a079c57911f203cc2b148fd8d0a23ee34e86588823129420848f9809a012401e8039082611842cc849891ef096410b829888231cbc477804d009200f401c8411094e125c2fa846288231cbc2088593009a01242b884970932110447ac56b0e891046397821f0ade1c8a079c04d009200f401c841108c2126422e85f9094a157c39785670b1e1d0203dc049007201ec07948f381420e42478c2e70e5523be2b387408a5f0284314867f0721141603580690a5e14142ab48cd80d2019410a88cc91db149c2e648eb86e203c2474c44708390df601e803906f9239e2ce84410b890df61be845c91cb16642e048e388d61732470c0a10e3d237e1a4854691bb0a5412487288cab167424c46458caa1b2c32248db8b3e08da3fec7fd008d236610f817e91ab01a4033820111a9235e03580690bee208a316c62d006d186e0b488c68c33186c30c48d58e4e09ec14b48d38306061c206840b01b6037417882ed0ff119d6361867491a30d8c21048658c1a2344421851b10c923462e285c308b62212467c2410531221e1ab8886919b05a40be484384ba210a465c319062a130a464c53502d61342463c20f03e9230e46188c588aa147c2e048c38a2617042e18457108522fe29a8558917722ec28f8521117d230639e85eb0e9122fe4008045117b09742e248bb8b82170c12d8800917316642ce87e108d21f1208ec11d02520a52400c44d100122de2f885eb0fbe16643f048b584f616642ed42cd859a133a459c1d90ab522c60ad81e490eb042418f8874915f096441d48ad856e1f9a455c15b02fd20161b18804915305b40fc48a782ba1312452c26510f9228e415838e91431b04341489f8ae61652312c625093922761f485750b29226e28585c6864f056c2624325864a0c9a44cc259109f085c427463f84860782311c0470c4618fa44bc3490941225610885770b21224e2bb82110b292246077823e911f145c022488d84b21712445c2b90985222628d855a910f145c2ad48858a3621d2441c3f10b29220613781f690ff05a4268487d88d6174229ec53d0bad21ee41e8692838b071402d46258c4a1a5a193c3270b9921e610d859290ef15d42c748758a3a0112412c57f104921ce1ed884090e3189435f46498d861922437c6090b21077e0ef84ca90db0e0c2b085c090d70aec022486987b6163a433c2250b21219622c85c090c715d41f088618c26163a42fc3db0b2921761ed885b844a165242cc21b0b21215e2ff859090ab167421048538bd211a42e84851840e07da427c1d90531213629284d09097096410b81e083e7083c0f948498602109a423c1d902f9211628a855a9087096c0224841843e165241fc6bb107b1b2c364483b82b6078241cc6bf0d821ac241bc15b106b0ae4264465d8c521972419c5fb0b81209616788248ce70ae417446278c4e19ca418c50b0b36170a417c3f10b1d20b62e9882b8d061b0436748298c221642413c207104120961b083d9074d208e29885589043096414c481f8b3217ec12c85c2903b15fc16784d490370aec1bf81e704ae0954022480d8622203240cc4c9098a0c7428c8044902f1324262831d0579203e19e880e902b14fc19e805a9027064c27b48118ae6158a34fc6cb0d3d203e0e4805a8bfb15c42fe85d6901b0c4c2e0480b81de1082404c0a103d9201e28584ee900b15e42b1480386e20dbc0074801889601123ffc4f109ee06bc18980448ffb18e4317c0370c3b187431746198c3200023fdc30109e91fe600080370c321b0c31645138a420112288c5130a2201123fbc24304711fd613285ce8fe70b3c1d047f18c72011a3f7c16309a91fb60b484d48fd7053c0f247e9811e0e1a3f3c15b09911f963f287b5079e1e623f2c3b9077a1e6a1e2c7e5078a1e8c1dc87a6878b0f141d987b48fcb1eb43dd83af0f9d) (q (ReplayFast.packedGroup 6 0x16fe02e84410c721d12258c36f0ac508362b9873b041a12c42ca8745043617da258c5a300ba01ac03284290882111c39c872f0b1e0ebc2ef85f50c0a1d2439e852708d6173436786c90d821b2c3418693071e0b8c15f88f0841b08343088039007a16fc10684b108c60dec01d8523098508362df8573007600f42c8820d0a4615cc01c86d7007a191c23183f70986131415e829f02de1352323c37b098508362b985910e8a017403580690ab214c43a4820d0e7218e621e856b0e5d08362d1806900d615642928745075a00e401e849b08d6179423185cd07ea15b4367871f0e461b04106868311e61c9a2dfc1b90b4601742208739075a1cec2b9804b009a1cf42df85df0bea1d242a0846b0a4e133c2e682bf114516fe02e84470e5e16742b980390dae1bcc2c8856f0e4608842de84c50b7e158c1b8809503cd16f60aa88030ac5168e2d187410b7a01742ce87330c5315d42bb46258d82191a2dec5bd0b461d043998039007a0f6c1f084628b7b1d142de85f78ada1c8a2dec5a30e821ccc2ba88408b6f1b0433845a38b46243a20bc3d9082d168e399857f0b4516c6334865a8b471ccc02e859d0aed15f62bf85628aef0da42b1454582a2052a282c05d088e240220bc57f082d117e2b9858e85c70edc43b42e182c61342067c06900ca085c45540bb87aa162a02ec05d017600f401c874501e601ac033845f097a03162b286130e8102ee05d860f018a1cac02e8039007a04c422e40c5817617ec17080bb0b7a1cd421480c50c1e1ce2062c7490e820f3c23485b681770b843a080c500ba1cd4079806b00ce00e401e8429097a1ce422e80cf0e7a17cc098872b09b20d2405d874908d215a417184c502b61c8a171c4f90a161cec293890511d904c603580650ce5033e0358069019d02ee0358067097a1ce40328599069a1ccc23383b90262162c35d80bb0d961cac33f82b905c6128e15f838e86ef1ad435942e18ae6017401c803d0b1e16c42dc860708ba0ddc26140c580ba00e401e8629018a1d0417084a30b3615cc261858f0c0e11741bbc3770ac5128e025804d0a8215e42fa858e85c3012c02685b90a1615042bc858e818b18a439e852500ba1cd4079806b00ce01940258039009a00f4214854509f216e428584bd0a821ce422e8579018a0b84174872a85c317cc2be83cf0692151c35886b30d821ad435f86990b1623bc28284670e6503162f9806700ca10a415582b907021cac2be83cf0692151c35886b30d821ad433886bf0d320b842c584a3018a07f406b871e8a8b18a439e852500ba1cd4079806b00ce00e401e85450e9215dc22e860f097915de2f3842908a21ce423485cd0d921b2c34988ef11161caa2a2c5990bf6170c12c84a58ad21c8a230c57b07410e761b083a0869b15ec2eb407b8b3613ba02ec07b0e8200f401c805d07da118439784b10ade0d321bec8a30b990dd647e81ec869b1c8c03480670436208203dc07b00b90bd60af84d484f7080c1028727104e1c8a098c1fd11aa23e4391407b8aca159c3a284510e5d017639a806700ca00e401e873908ba117c1be807b00ba03441fa87410ad2086439140bb8b321afc360869711de1cf42fb85310af2175a02ec73906ea0eb407984290e3e01743a083f107b61cac3998467017604c40dcc60500d601a442241318e92119c39e88c10692127434b869b0d821a7434186d311e623b4393873b0aee166c2b140bb8b3217d42b885db0b22098c1ed8733075a09ec39388f30d0a23ec470405d80ba1d2403480670ad2129202ec37b0e7210a4234805d07b21cac2b4872302621a6c34e86d3017504c603388ef0e7a183444c40bb8bd211a42b48723085217342e8852504c602ec34a86c70d12102c17588dd0e7a23b4403873a817701a403388ef0e7a183447f405d8e7211a42c2871f075a1ccc20082d901761b0434b86cf00b902ee03580650d060e3c15f82e480bb17a443e84690b9a06e4378805d093e12740988325008e18e431b86c50d8619dc33e80bb0d7a1aec36386cb0d1219fc205838f06120a741a688ed05e902ee2f4849d10fa098c2e6806900ce15a431287230e4e096410182950b1618342a2873c80f70eb402486f3013601ec3a484690daa168c1ce8733017615dc1c887410d0a1a7436986248dab11a41d6842907ba0fcc1fa87330e561d042f483910cfe1a14365869d0d261b4c47785cd0e7a149446e45a380f61d24234809b075a01ac034806700921bcc2d1873301760e44342869d0da618943a086d50bbe230410882970532098c2df85d30a4a155a36ac06900ce21f413186091235189603480670bd221f42b482630e460964103828e8b471d241ba83ad08520f641ed872b0e82168c2de85b78bd201a4033860d0e7a136447786970d361b0434e86bf0da6162c2e881fd04c60a3a2d1c7410ad21c8c2db8562819f14542ab407b86ea03cc214807b0e52033c1ce88f68a0b243428287268afb136446b873c819f033c2be85058bf622d2067c73308ce026c1d686f100d2019c02e80490de61b5405d83f307ea033c1c8872b0e821a0433f86c70d96197c344869311de1cf42fb85050e76234c2d188cf0459168e0348067121101ee2cc80f304ea01ec2bc85da890f1a7434d441786c21fca03dc579090e168c11c841700f6158a20bc4170ac5121e2de85a3007a) (ReplayFast.packedGroup 6 0x9d42ff85da921b0cdc2124909814207b432c863511e523fe0d681e0919f0f5c46748fb8a1e143402248f984be098402248f781d210920d1c239034608fa478c15b0a1e14340f081e502160112435c385070e043c43548e3800a001c01448e187aa0efc3dd45298576130a1abc357097d0df629482c106f9164e309859291bb0d8c21e838491af115c2e2452b897212fc198809284cf099c289c52b0b9d12f628f851281e712f4033806b01e612fa46ac451119f0d841c244bd80ce01ac25e48c38b3a22ea460c59b1062097434648b98ac20e1245bc36107b20e0a44dc363088e0e12334c59b1135193e2b98882893f0cd4182440d8c9e10721a3c43108190ab624f849d022a04cc1a382ac8ccf0edc1a482e301fa12821a2c34509fa151a206c0db0819193e09384248c6704cc319864e85bf040403b8018822f009400f82df0dfd037e3918003000e00143334071822e01c406f4437800a19a21a1c4370685131e15c84c68cff0ae41c1446f856a0e0a192c46f064918e62ce84470b8217141b186390cfd22d63b585270ed922ae2ce85c50b861484400489988d60e423e5c7cd0a4e1f2a409c58310250c96192849c911f167422688bc8243048414a4875800e000c015468f8a06131231cc25d1086203418e84250c720e2221dc0370d1e10ea33fc59d0b8a170433f842090370cdc15e463980ee18e221ac5270fe910ce21a84330c5d20561a483d10939204e05783a4885b10b41a1c34309391fe6465835887631fe43d383b10f351fe61d783b70f2d1f2641585cc8b2f089c2cb47c184ca07b23dfc6cd0b991ece19e82d68e6b15cc267471986ca0ad4154426984d2099c3fe40dd81ba1fe22c9c3f50b250b7e1a482de80c7018c03084a08e17166c385845b08b2144438ac8430b85198e39a8007000600143314593844e164a385c59b0b82171412e85108c4304cc156c6210c9d00060128329055a000433647078ece119c3b247038e061c1c3e084710f691c1e234846b0f651c0e3e987bf08ce1f2237cc8b90f9d1bce3e7842f0f891bbe198833b05cd14260c985088dd7024412b81e28dcb02841ca46e38576132a36fc1c3038e052a26bc16b09ad1b6e19d833705511b5e363878111da1dfa31cc12701e1006e00d86388d8f09942e846c180aa125a35cc053009e125a34ec69d0d571aac1e783d50ea91aae3cd83d30e9d1a763e7875907a21e7a0fbc387021a0e0a059c0b303ed1a46016802b09ad1a0e30686828d1b183c46146898bca238a007c6e3001d1a1636f86888cf71bbc34246698dd619ea333c6db0cd1198e372866680b715cc3f740278dae198a00bc017004d004602f80108063017c0184011803e0042018c01f0061001e003805a800b001402d40038006016a007c707001d1a26381800e8d0b1c64007467b8e2a003a334c6f9001d199e385800e8cc71bcc007405180a2003a027c04f001d00b6016800e805700ac007405380a6003a014c029001d00de33380368003199c00040478d22011a319c6ab0c65188635586208c3f1ae430f40738d8201ca32fc6c70d111906363865e8c7b19a4331432d8d3a0cb231dc69d0d1918d634e8684865b19ec19640738c8201ca023c63d008d18ce31d8046806f18d401b46318c6200da310c633006d000631080008c3f187c00046cb8b4e204a341c59f10e9007600e881a8a13169c341434b80ce1422162c5810ac504d6016881482670184099408380c204d2009c01301050b0e01282c4855b00941614015802a0ab2017c06306950046008802e8063004401846998c121b2a31bc2170d310d7e035863686bb17cc45b435b80d60d7a16bc02d05ad0d660358358812f01ac1ae409380d60d6a00cc0190125025600c8094806b006404b4027804e00d20a1c0670285203e016880e816b00a405a40b7805202da05cc029017102f601480bc8133006404c47fb8b4a1fea07fc06701fd0af618782bc90f30f0447948778066035243ac2490a120a62422c13b0531209e19f83310ab1208e2a983330ab51b2e2cf86ca90430bfc29c84ee8d6b177c43346a58d6a1a9240bc03301ad201e2ae8866900b20f447646a18d8e1a82284c5c310ea1712283c5070a1201122dec5bd008d200e2b287ae8fff051c11b47f38ae6219a394c55306321562378c1cb02fd1b5609082968d8702840ff81ef11fa0e5234dc69b044a085c3d685690ec51946167861d8afe133a0e7c1cf006e187432841b3836a06cc0f5469b8d8615cc34d46c38d86164434d46cb8492170a364c03301a11b0e361869a8d8b052411b46c38c121ebc34c856d0ec51afe05087508d7b20ac47946b387fa165234dc69b0f591ac62b0855d07490e8e2af83a287cb15d41f285948c37160430d40ff823603fc0a1469b8ad21d8c34cc15b0c7d1a5615b84c28d0708fc11b81030ffd146628c888e8cff10740d78103101a01121bac0a106ea0e4a33bc58110fd0e4e05083bf072519ce0e181968ce3116c22c80448cb7115422b80448c8f205c31cc01d099118de18c83588b7f054426241c5805607122dec6c30c6d0af61508304841b16fc106805d0b4a15cc01c803d0b7a18e402e85a50dae00f4223850b098612c415e45bd8b7e083402e85a50ae600e436b86f3007a04c439784630ade142c39185bd098918e623185f786c6158a098c3f10261))) (q (q (ReplayFast.packedGroup 6 0x1cbe00c880e808b0064022472b803200f40018007000a00b426947278032112422280448e470d841ee83868e3f06b40f344378032001c21b46638b4a13ba32ac0190ce2148a289c01902b6144a329c55f0c65093600c824c8a23006428884f087ef00642c081f909aa0fdc26846458c8a17b42f787cc8c8b1f3c2f887d8825f00642278453008902e605c812e8c67006415c867f098613240fb831f035a01122fac1510dbd177602a805905ae002c05b41238a7e177203cc12300f1168e101875c8a5f04b425d40b18162013a282c12900f912c613281f082cb0594463417b82c605ea1d7c3af08ce1272252c03f08c501e603c80f08933006400188e2887300640028007000619ea1fbc129101d05fe019817e85ef071c01ec01900790b362f58438855b07fc404424f80320404022420d80c60ab20e2c2f7129d0656030863282df145c2944001853a0002098c5730d6502ce2c180b281bf167c12740cf8b4a208202ec3d711a9016e0a38194809b0b34025c0190006001c0028690809300640e2403d800a21d2013c2490c89006600c872b007a1d04098872f009a012c02480cf004d00f6026804b0092033c0ed403b85720e2201cc26503d5006600c80390c12016a01cc7f30033016c00c816f0e461d04282827a803305bc3918741003200ec01e87490072130410683f70e7a1cec29184d90a4e096406f81fd03c100e63a0874900ba1ce42f4816f0e460f3c2b285670e8a1cbc12c89530b92183439e84d900721b3c438858b03fa20ea0dcc469085e127201cc2590cd200e20b7c5690e8100e602e87390e7600e421c873281bf017439c83cf09f2083439e83490be6151c41c858a80331f9c00c84a50e81006600c87330b462514397804b009201343f380278ade037a00cc7e705b20e342648027007600f4261820d07ee148c0258049009a037c0b782d700160a9c00c856f0e5d05be2b9804b009a135439a816f0a8217d42c8402780ba1ce4261820d0e7a0d241fb873b09f20e3416c87410be613640dc80270e92149c4828438804f00ec01e84c3041a0fdc29184c90af216642b1804d06ce0d9416b8027028a135221cc46b11d90fde285805a841b145402dc05b0e8900e61c685a300d21d2402e87390096012401c804d007a1cec476846908ca198c2ce836910aa10742e383050492002c07840698b3220ca032c2b50711016e03480650aca1d042b6872302b6236200cc04d041a00641c482b5004e0b5c02d401980720fdc1fa837f0fce00621fbc5730072227c420822900310f860af884c82c305840fa42a3801200d213dc5990bf622320e7c439039d07762fd85990b8903ce0058018818b0ebc44c406b8b5208da02ec05d0e8a0314035872f00ba1d1407983ed121505361b880ef0b521082035c8f500bb183c02e40678602107202ec0f3029a1d0402e827b0e3e0fbc480405d829a1d040ee87490caa01ac033805d0976119407983ad0a2a142c39e873b0bce23b436788710b16159c4aa41dd80ba16642e28049009601340a6874104b2076e2b480de837324043a0414d80d6019c02e84bb08ca03cc1d683e107da0fdc1fd871f037216642e282410b3215c40a681dd0b2105362c881fd05461cbc026804b0092037c0408733029a076c46686530a5e1c9a0eec1dd0547132432382a30ac506e607983e107ee1954035806700ba12ec024804d09321674025804d0372142c2a087350ae612c416b465580d6019c02e84bb01e6012402689570e820f842e088e50ca9255e4ab805d11c9255e02e806b00ce12ec0798049009a17042ce849907ae240202ec44100b9255639784d907d61caa2fcc5f90b89254e223805c817b1454193407581ae035403a80bc92a3023c1c2494f8a1a0acc277833d055125360ec8552849f093c11b494b8bce17324a4c5a7032613d2126c24b049a0112289c1e503c21314264810b063a06bc02241b5836a144a31dc63b0da5251e0e4828100ae15024a2c36107b60e0a4a1c31f021e01124a0c59f0b8a17041298884927f17142e48561127b0e2426081e69277059c268493984fe176a49bc5fb0b3214fc13e85d8916718344594935811e078a486c363121a234247cc10b0031006e00d88f891c7006c47144bd803612f247dc01b11f51c2e00d870a91e3006c478471580361c52435c01b10d522ae00d88aa90eb006c43a4639803618e2284c01b0a11014600d80508d73006c35c404f8036013a014c01b0051014e00d80528057006c015402d803600b21a5c01b06951a0e00d86828ce3006c33845198036146232dc01b0cb5230e00d88c28a0f006c283488580362212432c01b10c922ee00d88ba8d1b006c34648438036210a400c01b1001206600d8818808b006c022451180361442498c10f020a08ea187c4710b990c0e18783028d23006c348419583420652457c217115d24be2cc893085130964144892e9267085c14849318b3e0a020a1c109028524be08381e29183006c460492d88d61272472c5f911c9230630788c092570fdc22f49118b4e14ec488492988e223b2493c471072124961a88550924711c42e8492188ce0e4248fc41d067e13ba48ec5270b9d19162cf85c4818f031c32281ee9237184c3f9491986c60e2248bc6090fe5244e052839088e717fc3f942e388ce0b8a1bec47306f924460c884f0921f) (ReplayFast.packedGroup 6 0x5fe111817e9397142c26249c786de191a08dc59d0882046c2e048e78ab6208c1ac46bf8d7e1e8a447c15b0de1215e18d84c2901b15c442b46b384521aca1fdc61307f6165a400c2290b29108e2ce8801138e006a08dc8e708821674447873b101a0c6408d842293930514015499193221e224e3c51f0896170234fc69f0d59271613e827f086d054e290815309951ce639c85b902ba132a48cc919015212f40ef85c693870cf419c82a900a524e630189389353047c09480d4887f0dc421f499f882a26a214bc223052d202e180899e815300fc4054029815200a231cc0270c7127064c98918937f1da41e9874a937b023446e48eb87e62542090c12d024107060e082388847107447584228a3b147412d85c892b70914138829482c30d8c1c140b38b06083c0b080b312b526de12289b6841308243c149bb8446050414c4505887e141400149b98036171a4dbc5a5047208dc074818d008926d617d83208c17182c2e448d991b21d441ea879693671a9436847e987e60d8c3f447758ec208043ba49b18ec608043bb480b86c6024440549af86c610f43c749ad86c610541cc838291a31c9c4684987930e1702405c7270711118e1b78421083a03a417c8044887f03bc40581a30472109c393843f021e0c442314437800610da498c36f06e2013a221c93108c510fe21f844293570e0c1c4808f080126a60d1872685fb0bf400344a5808612924d3c36f000e03b421349a58f4e0d243cb4095849a025211dc245047525962f3896493470cfc2a049a188ee11ec003474d8b4a1d322ecc5790bb1267e1b7840d123e1d34003499d8ae2176a4cdc0ed047d26660288053009e25d24b3c7db0a4e1f8a3a9c193047d086612182188837106c11f46c18eee15ac3c243b180b21b0203bc05700ed07861d8879912ce1e8a04ac1e703c2088404a43c18ea623841e087988f1f0fbc4a846b78dae26643c746278c4e1ada4a0c9410fc1046e23d811b083d26664768790932f1f842b287e28237046c25d491f8b4a0bfc48f495b805200ac0f9454d8f1a11ac3c5419f8a9a067c2a343b387661eec3d683b50eb10ece1d987a307821d42031c0630e6d200e4ad88030fbd135e02584d70d211d3627781c309e9081610082050e99055e0ab81e0932b0ce415e4993883a2634212499184ca1dda4c7c59d11f6226c4c6c12700ed1d4e3a983bd0e9d262e3ca82650f090e862bf83a09313063427a49878e720944400473d8c121cf24c2c7d90bd61f3a221c4430089260602b8980879b15a42b3876287670f341d98752930716842fd873c837b07240de498180b20a024bfc24d03cd25f64b087de92f725e43d7856f0ee125e62b6856b0ec525de3f1856d0ee525d62a0804a92e70ef41d9879692e303c43f187df0bce1f6a45ac8b50ee525be12a81e69007159c401496d8f0e08043b9496b853e0b5a4b4c31506b1259e1e187b492cb17a43e645e38fba1f4c2f987e08aaf0dbc1b8805281e3155c3f085e30fb101de03b80f08be30dbc1b880508bc317c43f187db0bd61f422abc5e10aad25764ae89638aca25862b6876e92bf0e5c16b495d8fbe15a43b8495b8aca15ac3d6441f883e158421140f1820203c24a9c7e50f3e1eec1db87ce8bdf254c3f085ef0fc525662ce89578e76171a4aac255040e07822f7c5ef0fa5254e49a89530fbd24d62f085e90fa1086610c893492a717943e7494f843e07824a2c7e30f7a11ac3e849438fba1ee423587cc8be317c43ee85e50f9917c62f185f10fa525063dd846b0f9d242e12485c68c8b19143ed87df0be61f4229ec5790a7924162bf83a691af03a4085823c80cf16941b7806690170dc4405468d8c1e235c34643578c2a0d5a480c315063612fa47dc363121a0af421248f5888e0d8c40085c10a1612f4081810b121a109415e838891e3119c1dc838e91cb0fac3194723801e0f744a8453f8a7e24ea06ec08f0e45036e06d80dc910b221403444a78956129c1c148e385a600b246cc3cd07921d3a46ac2f709a9233625f847d0125231e39d85c88c37083c2f6c16907ef0fdc30d45578bda1f720dec1bd0aad126629d85390931230e16982d51183000c01643a987520434097809487530ea404a88bb808a0aec1c143a98082041c04984b68597082428942578596095a1d1c22505220a4c0ea81090089095e1d183a884ab095c12a80449157023402245f988a216642fc48998b3e158a446c57310dd21861f688608f6713443d984d4910b171443ac25d097921ae0b1814a8dc71b7c26845d98a7e17621bcc37904be098437143798ac2079c4328379097a171a432c09103cd091e0a984c4848b091c12280449087094c12880448ffb0bb43fe46e3808a12f4371400f86c2157c42184d506ca134419e82d706ce003c42ac2b9109b0544264484386c20d9c1b28163001d006600c8942907300644a048338032230200dc019003512f600c84bc9043006447d470b80321c2a40cc01911e11c5600c8714901f00644354801803222aa31cc0190c71142600c8508800b006400240038032000a003c019000d1a0e00c86828ce3006433845198032146232dc0190cb51d2600c88c28a0f00642834745803222123a0c01910c91cf600c88ba8d1b0064346473b8032210a39cc0191001007600c801c826b006409a47338032206200bc019002d)) (q (ReplayFast.packedGroup 6 0xa5a1e8c36308ca0f442b488af0ed61d7421d88ed09b2161c3678761114218cc1ec83f30eca23cc3a5443b86c60dcc2328123080a22bc3b586d90e421d743b488b511da1b3c36886d310e20ddc243843f08761d842c583ad0c6510fe1e7834911de151c25080fd074510ee10082030eea141c3a543d182460f44211c5690ee50f46223859d06c6096421185c7103623ec25e84c103ce03a44c943a389fa13fc21d431982be134a14bc2030b1509f630784410c7109d64ae89af0a09048e13a83a30b42048c2bc847904ea176c241828c84eb180c0914135826e0a5a091c5a1087e15542b881230a6e17fc2eb41238b4215542b8857704ea15540918559063215c4026813505ed09d62d0843f0aaa11342ac847b0aaa15c4091827504fa0dbc1b889cc84fb11ec2aa8571130609f421f85a1083a109c25283d101c6215c02245598bfe0e8a13ac00704e9155623d8983100512363c082010ed9122e07484bc89131ccc0ac804488db11b44894123887e1684091443f8912122c246843f0af2000c4cd453f934a1eaa29dc0190e3d081610285a30e9514e60ac81768a63088c43b450987221ef2283c3f30c6514162b287bd0eb621e43c242a985920aa202dc1bb00b506ae0d584c489ef087428944af9186133a13ec335057a130c4d38826824709f409144898af214fa23dc5790b4217da23bc363088e0e220d0c97f0496068411e444d8a6217f221fc48b091a001a21cc3f510010fde1b1899307090e8e2d0848b0a790c662ff85a1091a09fc4ce42d78a7624ea13ac2d705ed08560b4821507ed046e303811a829315cc2d4802d029212344874149805a16a42b985ff04ea0e8c48785d909160c64025c56b087100b6025814908f600b42448558883701540c84149805a18442b9804b08860bdc0a48497072e117a0a4c4430292001421f41498a6a074c45f8729095e256a016c04b005a03b409681490ea624c40a4835f8ae6241a0a4c04b005a04b407680550b52064402a80570a8215cc0a4402d8096106c226836f06e20da401686b906be125a226c41b009600b42d48573088615f424b402d8ae611dc14682f711aa11dc016843e8837012c2d48573088625d414681bf08362762221c33b067e133a0c8c987047d00b62d4853b032213dc4488301005910fe23d89a10006275a0dfc1bf038613421e3c6131255012e48d804a85a313342aa404b80960b442b98163139d04c6113813086bf0bfc29c86ca8317062c11e42d1809615cc19a804b0aae15cc1af85a9083a109c25280e901de011402982b305a20aa21afc5571131012e025857304e60a3617b80490e5e134211dc1c10a0902e60e48540812b13844d985ce809716a43148095078e10fc2b9804b0a66273c26782d102c6014a025c3c7087e16a42b986110096232400280ed047222542c88227051a02e2025c611078e10fc2b9804b13ae0dbc22184a504760bdc00382c903a614d41af44438b52107421080ed05ee0a94016404b887e16a422689110a5a141c025869101d217c442440958b52245c21f80950d8a01642528573139e14241e884c50986051418d8197088514262b985390a121cd416886908d8b025448b84a5087e16a436283d10ae6131426181c7053e0c6c01682450ffd1b1648b8573122214344db40958b5215cc0a6809513a2274c4cc85a913a605342b989cf066a272436289c709920adc122409593b20dbc0a689db13aa02544bd49dd8ad61f8a4edc9d913aa053422688d506de135e2b984d693b316a440849d7805600b426a49d58c12009a4e9c05900ae0dbc17e841c93a3053429c80670a12014a488c43f089a2444003899b800a135e01684d6838f135426781c70a812356284853b0009135e46a84d68f971f2c3e941498b5213440b5814913361caa17bc4d505ee133a04ac573012a05544cc49cd85ae2734323433586720cd426749c78b52053420e836f1392271a4e7c4d1067a13524e6c9c909a922462d48890907316a40e04463829a063c0c4846300a120a60c6882109e9209e36a84c30626011236ac4c9035a130a226c44d01da10fc3a9804e889b015402b86d4885705740f343d1863e148a188c225105108ee2d4805700aa03b4027842b032e0c4411d41c1838208f21e3c605104e20e4226874487870f0c3cb83c70e9d0f0e1e183d10ea10886110889c8133043404c49bd897a22a60ac84c4815f02bc45449039206173a1d1c2750bfe0924013844b0745269e02089a6812b1314264831d012a269e01f8522933f00fc0ae8732931f087c28949878346065a413c5a9130d1b56180842a8d0b1b3c45080c48ab3184411281d9104e125c09686d486bf15641af85528633000c00380050d09025e18c80969233167434648c583aa05640bf488986aa2222282c5a90a09108e21189188e73111c39c44638b52118a21fc5a9087d1a36307868d118a1cea2cbc3fd0b2d141607785049217167c48549198b3a246239cc98f02c1108e39c84228827104c4cf442b8b52269a0dcc5e503710ebe21583ae92730fbc4de4483890624e24c4c5a71311235e2d488d68e470e343914655863e1952091c579024514462cd85108a3b183428e4161888e058239ec59d0e791d4e2d38752878316141e0495f8676257a49bc5810fd923d62ce88f4860715e449b42a185420c0a00cc1af0031) (ReplayFast.packedGroup 6 0x26943cb84fb0f4e17ac29385430dba1cb447686cd0da21b4c3508377090e138c2a58537068606140cd81ce8b431ec43d385eb0a861e9425a8469100a1a4a2cbc9170f5915462cc868c86db11cc3d641ab88e2174a0c9c193035625ec12a81ab12f6056c0d5894f12f506ae0c986090b36142c41885c1021e06ac0224351805a1e220c9c19312f6143419341938c12120a065c00d0f6501be0c984c306da0a844a440138192032c037801280b715442a983510542016c2794591801a00244e484c48b0f1824433457786d615f21b6c56109e20ce427a436b86da0dac02743f587ea089c44f425184c609422acc22507c914de29b87a689231244001455587da0ea41c2846f0a7f0224027414d8492236a033c067029a013a25ac7b10f4e1e9429f81b886df0dbc424447f8b4e064c11e446186ce0d9442a804e878305ac37143a1874211f41cfc905073e0e82170c3c10f761d641df879e834b15541d681a502de267c02282e10c6614bc34e42e18aaa0d9c1b283610ab2013c3dd875902aa0efc23041a58aaa0b843ac81a506ce0d941b0804f11c20554230c8350f3d06962aa83ad0c661a7429783a902ba13241d685550c66118434e852f0752057415a85710a760694045886b009d11861d685550c661a742978821064d0ea609788ba85c315541d685590c661a741e0852f0ae2208429d808b05c211fc23088e305aa05541d484c900860e040498603096914ee1c2853b0ca915c626284c302ba0aec022452f8122114c1c242e1875a15542bf852f009e055417086df1346150419e83a08a5f003415a852e8ab30d9c1b28361009e0f040aa88348aab0ecc2aa855906da0dac027857f0fdd15661d9857f0aaa0eb41d383a105ef04ac22182f68aab0ecc16783cb91b21d643d683cb0f3d153e10b881880eb04ac03a45378a7e127229ac273000514be2bf88e3099e270c0e3440389a2273c2a043ab86e20dbc02743a587560e9416784028a0f15cc283451180a60c743f345078c1221620abc60f027214bc14940518a4e1f62027c04f00a1014e10b86eb04aa055a028c05300a2000a27ec7e10eb21f143c187930f7611c435e86c681c71694071842489cf05041fc853089cb14d4299800289af183c39d8292841b24a4369848708e21b3432f83470d42190429382650466083420384e6841b083427f84e2899b0fac33f44bb8142202447e8926894b248c4158926892f11c44518922892715fc43f80b302d224dc397812903f1121639389c084a7008401181ef0df5012e2cf804b097a115c12985c48907142c2cd84798b82130c18dc31b0e2910de1c18385063a093a153c7b3054e13520edc5f3112d001e2cc8740800b15e426a400388f210dc00380050006120c33d88af03b5120e23c8565086d11ee49384710f9111e60028003000e135a23ac451070903461d683bd01a1113615c86d50ce111061f584510cfd10fe01f818d0a210c5618a831b09750e7e2bf839f02560bda21dc44305ee04ac48240b3926e0b4c05943fd8abe0b9e048893c85cb11ac233878702461dea145c3ed11b90a0e36786570f81095e234881484a3167c421823882af055c02241458aba00340a287b282ff05a440e417d8a2a222a068c00f0705029e23e82568097167c2e185c104a2196a01ec335060900ae019822302ce00f41f9802a807b0b9c4d482c9118100ae015857904fe0a32015c8c5026e00cc111816700561cac13980d08057231409b803306aa05fc09a822302ce02e414582e5056e0114015817d05060344418827300961a6a015c03d014e00aa145c137044600cc266872f02fa09cc0ea80d0826f19dc49b82790e5d03460bf859700660d541118167050204dc09480d1009e0214168880282ff04d4019822302ce0a2c0be817f007a26a413f83fd07f2185c0ac82d1014e27241aac2c9055e0b92168c045097a1a5209ac0330446059c0ec884702fe00f40ac803303b2088c423817f05a204dc02280a713920b2415782e506aa04d414c8129021603421aac54f0985029e1118085014d0b460208355056e146416882e487a7124c0918496874707343ec835d0f9d0e5e09d881682cf059c0e8817c867722b412a432d8c02213a18cc05900aa07440be8049051d029e05381370d910b061f6861308bd09d61f8865284d7089444f41f188e211a43c583d70f1903f609180fd12e2177c3a441cd92ca178a07ec2750f0603f40d8c7ad0ade0f443b740fd82461f843ec84650faa23b436788a10fbe24641b98363088e0f4c1d680fd07b20fcc3dd88f30eb103f61d681230fc21f6423287d511da1b4c24386d106ee1b3435086cf0cae1f3c3ef859d0a4e1cfc37484050f3e0d2424e84a101fa0e8c2a5832d07621eec20089a3017e07c41608133039a06c4326862f061a13920f8c11304d6029424b81f106760c62196c123090a15fc1cb81c685831e7c389846502461eec20080bf032a0c8c1608497065a0bac20643d3888e16740b0889b0e7223ec4858101097909d613a87db115e0a5e2b4876c84eb119414b847504ea24644014275824609f43f187d711da1b3c4508274852f0a5c1e6c3cd07a3085c289429788ca048c1e887e30fae1e143e888ed0d9e1b44369887106ee121c4ae829709b220dc3d0429782461f8c29386ed0e860dcc202843f0f420ae43f4875b07a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f842cc851112f9022604f85cb0aba07a404480a50cee05a41fd85ed067a084c4b584c309d2100c05c85dd03f502963dd879f025a08ac3ec878304ca029415f80c101ea1f5429385cf0d9e195c45081c30b3a25f428984f703fa0db43ac41c38b961eec3cf85610f8a16ac2388393071e1d644a980ef88ea114404680ef097a0ea4093c247010d03d63dd859b0b4a1f1423889230d9e22841c7846f05c1030609682650f760eb406085a5092e1f12060c3ad025a09942e587bb0fb21f541cf85270b9e1dbc367865711420ab43ac83ef12820e3a052c12d04ca172c3dd86e90e261f642ae84d5099e1fbc0af852512061fd40fe86cf0da6144c32b84870ede12c4156809b014a1d6407a87d5038e25f406083230b3a0eb41f787c50f9e25041a48667041a12840c2819481eb166c4be40c1825a08ac2ae8561038e25f402b83350b3a1c64043838500fa116c07a40898fb207a43cf85cb025a15742b08209074e1e0c04480c108760e72060c7d90faa149c09687f50d9e195c13285cb0aba158416a82d30182134449d815f02c6000c0f580b103fa1ac428981270ede01f40ff80870eb103062b085410bea0304193804f0a7503062a085f500aa15843b7897d0b3a0304358849500ba14fc25e88a90751030604d802903da07fc3ac4089825a1e0c13287d90faa149c3cf85cb0aba15841d683d707ba1f3c3ac8349073e1dbc4be86f90dae07fc36786d31206195c2db848702be1f0440a84a109aa1344201842901820afc16981c301120b6c15584c3071214fc25e43a78cee0fec059833d01710e7e0ad87e7064e0dfc15d81e70b6a06bc29142098b3616943ef87c5073e0f5c1ee87cf0de61d6423488150ada1a4c3b7883d0a261b1c104439f86e2166c3ef855d05ae15841cf83a70d620b4c461812700fa013c4b0439f8aba0e7c24c84ae873f158402b839f01610dc60a88163098a13ac0a541e98ac207a41e087ba83d307a43ea85a50b9604b41158561071a18cc1d683f309fa222c274855d10fd0386070807c83d3172c2b083710f7607a4472894083d31f642b088ed0d9e22840f4878307c618ca0f4c12d03d21f142ce883712f907a60f4838d0b9608ac2b084050c660eb41f984fc88df13dc4ae441b842617b21fdc55d0fd90f8e1d6838f057e24da1e0c3d90c650dc61ec85610c6504b63c9859f02590dbe1e0840286cf0f8c409436586c612120edc6b50c8907361e781da81d703ac20d40ef86ca11ba045c585039901b61b2806c809f022c02740e581ca013a070c0e1009d03ae075804e810b02140274087810e013a05ac0ef009d01b61b3804e806b01b4027400b801600d2004c009016902de00480b68423084424942ff88a6233c08383fa851704fc295424582aa052a11dc54f0a16257404f83630b4a2042073c0e7009d02260b5854480cf143c41080e90c6e08ec0a483630e4e019c49c828b0aaa022447c847e825b18dc4ae406780ce208407485a50a1e04b211dc637038b142c4ae412d86c61c9c212890d09da08fc11e88d7120e04b4407839907a5019e41080e90a1a019c122847e80cf169441080e906de143c2858067038a013c00c810d06e208ea0e2c0670b52155c17f8427020a03bc02281c5009d16861c0842b0e4d0a4e0a083f9096d029e1ef80a6807f00fc4de4109863e0a4c1488109035201122bac38d0936119c2ba89428b2f166413d831f0b8507ce0b481f28a231444193457582461f0a29bc6cd0ba10e7e169839e8a0f04b414642e58efa0b943bc44b58886257c0e3414385320a4408f814288bf15cc420445585a6133a1ffc5c510ea17021fdc8cd09710f362ba858687870bbc3fe40c98c4a03221dac4550e750db6132880880fb01f4027431b86361702098c4510c15027e0988567013e200c2b7876f1096027c09885670ade056c3b743519366138a114c60f0b9108864c4843f06720a8204fc98f013e15d42c3897a82371d94383846b02461dca04fc1310ade263c3b282290e960ed44bd809f0a860d4444a84830eba0db4025875f07861dcc45a826504421194238811b0ecd0f0e1a8891486db04c42b7898f0eca08a43a58351112a1d74050897b09061dac04f876906da24543b9436d8d0a0b321a8c98f0c1225ea114c98f045222344bd43438c76102a110c82d11e502f62b98858813f04c404f856b0fb615bc3b685670a0e1f6204fc1310ad6159c05e809f0fbd02f605e81310ade159c3b782210c0a201a110c6050a2a11e20f0c8570e75073e27f818309c5064e23488ec82630f34000409f931e25ea000c7ad00021eac016c573062100063d6857303261ea41b687b10a4e00b43d18001059a1e9c3098859112a25ec39e804b0f4a26440d540018f5a00b43d1854306da1ec42b981930f521b4c24380010262089c1fd81e110de1e9c3d7846b096a073c1a840018d9e22843d6802d0f460db43d8800112f6182439e845f112a1e941d687770d7e249a000c7510d9a1a8436788a10f5a00b43d181930f520db43d885270ae61b7410d8859113e21bc30983ad0f5e1e9c1ff84fb08d60b6427184e1071e23cc1c886c10136027c4408001030e1e22016c7ad03261ea41b687b10a4e218c3d385eb0b2e25ec3d7821b044213ec1f28017078626942d0802d0f120d0c356883d0fea124c36043438bd6149c447854a839f) (ReplayFast.packedGroup 6 0xad436d800304860d8c2d4812304e20704209806b01d206240dd8045056226b41c183b1095612b414a406786c616a4033841d0e4e0ad436a406780ce003417e841905f2118c126827100d5019e00683630b522344213824b03820bf202ac7d50ed608043bf405180a21f52006c0ed00ae0d8c2d48273001a068c11f872711a210340958055060a03ac1898147098901562d480ed0472068c17d875301c60112006c5a9001a019c3fd880b031a1c9a006c00d04e603b402a85a9032109a62d483ab016a1092058c5610161096e3e787bb1282119c09187c484af126c12b40fb846208cc07d821284af150c3e7835d0111094e2ae83fe844f07ec068405f80be188200fc05f003e0f0a06dc01f00be036a10dc05f0865084e02f801f04d1065600f81948423007c30f41fb803e18620fcc01f00be1fc20fac05f003e16f20f6c01f00be188a023c01f00be011a01bc05f006d045e02f863081f3017c31740d180be18b2063c01f00be234a05ec1a711cd02de0fc80b703e901c6116823301f201c2030c3430d8d008623e84810005007e00f87130042159438b402382ba0bd42654021813e0184010888b00461c44306816f0e76009647385c903ae19c2011c0610e1a007c389809f0042222c37f83cf0be613642b481170dee19bc12c825f107a19a415b80690e1e1c240c9871a80430184386809f09f2145428587110e1e00842fd871b0a4e00943848363017a18cc01183ad018e20ac16640bd803e1c4c2f986ff079e136446f8627022d009628a87110a161c3c01085fb0e36149c00f871300c21c342f984f9004a11a447686cf0da222841bb88f100461bfc040c4d911bd008e04f800f07821c12010c01f0e26018438685150e2217cc28f873b0a161c3c04f85210ce2008c01088f5004e171438486fd0b321c6c23488ed0d9e195c258861b0df5018604f801f0e260084346860f04fa0d4c22885510ac21c24387871b11ca02042e485150a3e12f4388828b0bce149c1d683d700c1020604f868d0ac2239437f85510e360d4c387827d0e12114400f871300421cec12d825d02de0aec1d4871101a20f5c2f3852700c311ec382401f81021bfc1e380810dfe007c19185ff0dee07b42b78700803f020437f8573003e1bdc10d88590c9e0184380401f803e027a030c6090179007e00f87050e1a1c6c23580810dfe15cc011802507e210e444986f500c21bea063c021004a0e54490846b018d020600f87050ae602040fd83b7077e1c342c986f483f702040fd83f50de907ee239871b003e1c140fd846b0e1a0b0404041fb874e009400f870500461b0c10a86fa818f0e4c38d40bd8ad61c5a040c1fb0e01007e108801f079a1c5a00fc0810e121bec10981fd0ae611cc38d82530cb2121c00f858f0bbe18443888613044e156438686f50dfe10bc12b40818426086c39e87170ada1bda00fc21303fa008c00f8021075a0f6c1f4858d0e021bd40638081017a1bda109c213074f263c37b42138ae6217c44f889d0dea1c041d680810426008c00f802103fe031a109c2110df502be2c18213015d0d2e26381590ce103264b9879907921e8a031c11b0ed101861dd86c280bf0d2c39f8573067a017c1d3834b0e7e15cc39b85e5044a21bc3a1405f86961cfc02f898f0e41017e1a5873f00be0854392405f87b21cc41d385cb06961cfc2b9805f00c208941f183f510c2227c38e83ad00c602840ff80c90d2d0f8e2b7872c87b30f643a1834b0e7e15cc112885f0ad61cb21ecc34b0e7e15cc437834b044a1cfa1d3c747069611cc39f41318a2a1cec098435787b20ae423081f6869f16441b541e983b207a21a5c09f0ad21444390432d889e0d5a077c3ef01dd0a4e22883eb01c3118433f40ab8282083c1fc84e70066205c46280ab01c20114085810d0632000c1a786ef05250bde30082590b320d2c1964063875a1cdc3a3806308d60bdc39843a5842e18fa1cfc1d500890e762218506850707fc14186c68727048c38443538c1e1c2a17ac38106f60bd2180c57f07490ba626186d50a45077e2e4893f012212f2087c1c30572097c1c48091097a077c2e440e38756043c08580e3060201f215bc59d088e171a073c59d01ce14fc47d847681c30d4c15b82e8816302c4070435986b21ec4288891712ed0de6112864e86b3245c4ee429f813e15cc14f8473044a21bc1ac85110ee50d6614f856d0fc50c8e10d880c853f0a7c19189170fb50c8e04f85110b960c8a19ec61310cd0a7e2e58527122e1f5c14f83238ada22d214fc52506461f9c39a815b053e144432343238ae6086c2ca83f1013d0c5e3be87d30f961fd217bc3db013d0bd60f2815d101e078a0a4c5a9029215cc2fb42d581420afc17a84b084bf19c412f82d485b712f4048826112790b56338815d03ce19c40ae845b097a0e0426542d3904a105c167857f05ed08fe2d4823e855f232c04942ad891e12420e9c61509ca2494272800303a6154a155c31706b109e613b8279000509d62cd8740848f11843194209922e263c1048794816f04a405b420d8d9e22841c842098ada1d7a0fdc373013d07b613a882e83d70aec39d41e9910e145439d84c50b92056432d41c386f20554036412d904215c2093c08d097a130c15d82b5024e011207ac15110d5030615d80528113022404f40a58ac20abc15440898112)) (q (ReplayFast.packedGroup 6 0x17ec3b940438ad2001c00688af0eca027c385804309f212f428a845b0eda009c2f9875f008e1d840358465081211a43b985990af60d342ed85c50a4a098c1208081045e1974356406b8ad2027c22d801d0b3222f200ec76d0be61dac3b988b5003a23b2023c2b9116d010e00688af0ad2027c385876b006217242e1842908b219c42cc877308d217a424d8569013e222c2628761034e239c3b688ed10f623ba018c09f003707ac26140078936161404f838d000e006c021809f04be16ec018401b813e070c12f810f13560aec00d80310b91001e175809f001a119c00388a1072221c42b486d9008e019c3b985e900d61db444580790ec20c3421884d90b16020c292807b1169020e1a484d90bd2173436886d306ee121c0cf81cd022a030c02f407988ce027c445876105c61a4c41e88ed0b9a1dac292807a80d7011c24d809f00d301a439d860d0b92222c33881d711cd01a60b7809e80cf166404f85fb00d2170c22c873a809f13643b040478a3e1cec2b485150eda17cc285876b013e12f422d80f70a42147c27c86d9001a119c00388a1071e0a741948391008e1dcc45a89290d9a1b44320865f0d420ddc271808103021d8415c80130ebe167c11b823d04de093c3ae838b01420fcc3a5401385da073c06384070025011e04f845b03b9001e00684670ad2027c36788af000e12f4285851508b609743b5876d0be623b40ee8772800f0bac00684670d9e027c45786970cc215a4003824104921cec3af82bb08b20c8403483410ee617a449685cd080e1494118818109be13cc3b54007801a119c367809f115e1a5c3458569000e011c4458760800f15a436c800d013e1d04306800704ea167c2e487730ed61d7c21486710bd2174419282ed068e0664109404788ce15a43b685f305c610a403486690ee622d42e640438182008a018c4bd013e070c173402f811a044200ec6d106ee0202009c0d1042608cc0c2818703ea028c0fd400d85d60034009801d013e0d8c223859d084a107420685c1005e00c415d832108ee0584253833105be0f741e94031813e111c4ac402f813e26e415d8022803b004c00685690ece0074011c09f0386097c1c480910ae100762b487670026027c2b8800d013e15a43b382bb0036056c4324013801a15a404f80130ece005e12f81c305b500562608388802715942c282eb013e0d8c2ce8447083a08ec28a82c501f900362b28585013e25743e3812306c6004c011800d12e21464054852f09820072006c565013e16144ae8023135e1d6c175800d002600541b184cd0f42005c27c8123132e00c42e786cf0da221c41bb802f0fb6136405d854902b607f4378402f813e1614017895c806308ec3eb812305d600c404f402385d6003400980150aca08ec3eb85850246265c4ae809f126a008c018c96709be146428b8091015213044bf81e70f2a0904081822d083e19042328536804716140918997126a005427c809f12ba173c36786d111420ddc011802f8a32145c01740238b0a048c4cb89350aca1f4404f836312ba1f6c04087a1057223ac45b89450596141200ac56504761f5c27c85850246265c04f843d063e11243e889350a321f6c4b3891d0da20ddc04087a105720ba2009c585064e2572006c5850246265c2b2895d013e098c0098015001a262c10386eb0ae2027a006c363009e0034209874d123e000a00ac09f06c600542d4841d114e1c9a00ac263013e262c10386eb002a1574262885102ba01e4393841e802b0d8c20e80230e4d004e00a81230aca08ec3eb858512ba265c018851912ce1f6c27c8263013e0d8c4a586cd0d42138c0c0801300d6013c2d480190839004e2c28123132e159411d87d712ba00c428c89670fb6252c36788a104c6027c1b1898b008e019c021844506ca0e0c2ae8013075a214404d839b0a11019e29181ad12a9011e18e84c112a900c6018809e802b16144ae809f002a00c6020802f812202a4260896e802b119413185850246265c04f83630aca257428c8013083a109c21e80190b421c9c30b894501ba06a407f82948027098c091855d0b52262c103885100f2107c21e80190c2e0422008c5690aca23b4195891d04c6046404f8011036e07b40fc867905e624a403380b50a3e12f407b80df01f1004627c856511da0cac29385cb013e138c35086af0022099c0da85490a961364017867d0cea0bcc202892903e2019c2cf868d0e060b4c3cd40118a4e13e427186a10d5e1a9c31e86a30c4a15a42b288ed06560eb448e8119013e0dcc0fa81ed03f218ac321864b0cd619f43368679002a0bcc494840900ce02d416184bd01ee03e400884d90b1200bc018854b033a020c118801303e2167c346876909ee1d52008c0470cca07d433e862b09c61a8435786a70c7a1a8c43885b70b1615242a3819d005e08c416e826d0406004206fc181030607c442180df046a1d943b4810100b902d637383d70dc1019e3de83d70fa10056185801480a30a7c028403b88c200ea027c06701c616a402788fb016a053c1d2404f8b521c9c22284150496013a071c0670b52038c19b824301d61c9c2228415009f06840c5804e81d7019c13481550991038e1b185a90ac6003400180e3135a0e6441c838304961c9a071c00d0006019c1b18123076210f41c4804f031e05ac1224067801a0d8c2d480670ac6) (ReplayFast.packedGroup 6 0x10a43348241045a060427884f506720a84261400d805a1e4c007800d0eb201ac20285cb000e027c3ef895d00b6008c03c80610f0500b6006875900d6027c016821912b900b6003809f0a16010c03984290ce2102c21f865f0a4a1efa007c00d0eb2027c007802d12b9003e04f83610a16222c018400d80d610142e5809f017e00343ef850b0086222c007836105c201b401a84fc80db027c036850b00dd003e202806b001a1f7c285809f001e01cc22d86711052088441340738a16242a007c06b001a1f7c28580bf058a027c445800f10661a72007c5cb080a01ac05f800d0fbe142c021857d09f9003605f806b0b96027c2d68963034a00342af806d06c20554347897100e605b410380b6801b258c2d6806b080a172c04f807f01e217bc02d850302de14b40e9800d0486241c277800f00ae0a8203fc963058a02fc0d2857d00e71e0c05f84050b96001c3dd84fd11e6028434084a50cbe098c20780d90fed01ae03580730eb101e6214878f0de501ce2e584050b36169c3ef805b12ba027c05f832709d21f9c15a81a50b4e1574096809105ae0b2c1b884fd016212ba02dc5df01e217bc281852d098a016c261406b8b3611ba032c4bd00bb1cec11440258a2a18340b7873b02620092023c5fb013e019c25e845b1179010e2ef8478806f011c1ab84bd0695008e04782c504161fac036401f8aea1ee2009c3610061003604f812f08a61b541c0800c801f027c26186d507fa0112003c007013e008c021807909f2142c28a87d50fb201742ef85af001e007c15c84c102c600dc3c980130af216040a587e10f06060402883510869004e009809e806f008c03c809f003e0ae4007805d0b5e00dc009c411002500de0038043004601e428a84bd013e116c007801f02c613040a5818100ba16bc2ef850b0faa13e4175855f0af215fc47b87e10f761f140288351061d007e426800f804601742fd800700861f84003802300f2142c28a8051013e01b402e85af0b76177c02187d90faa12f422d84f905d6183c3e7803711da1b3c36686d30d42121c2718181001e1e4c11e809f00da040403280e4801f001c021802300f2142c3ea84f909c6027c25e801f00ba16bc2ef85150fb2116c175822b039e003c18682ed06121f1424e83ad07ed007e3ea845b05360bc407387c4801f008c03c84bd01ee001c02186e9022e142c3ea8187030a08ac04f806d00ba16bc22d852105d6003c108836507121f1403f808d003e036c039809d0eb1017603c8023097a027c22d80070086145428587d50a42147c27c86e911ea009c3e2879305e20bb403582b509820204041800f01361f8402884e30d4a1b4439d85c50112186c1d1878300ba09940d587ba8137166404d408382c6020c04dc73b0b89020e2ae859906dd020604f845b021614fc2e2816301ea15742cc81bf080501ae00380430046027c03c84bd08b6009c3c9851500d61dbc17584c90102042c04685c50eb215842cc808903ee1f841d1844107ae1e7c3dd81450c3614fc3c1871903fe099415f8374810301e401184bd013e116c264838902a201b203cc0070046010c03c8081013e222c26284c30576020c33884510179020e01180790986027c15d88c68103027c26182bb0636166404483a308a2231a03cc09f004601e403dc8a90ce101e604f802300f2006e00d85c6801f060c0c3800e80f3001c02185df00461834044406b915e008a021c917004500de3e7846508d21be447487c4806b1604036836102da0a9a016c08f043a22c2011c023005a0f444b140318abe004c036402d85d6008c04f8573087215b41128311067a216c441885f101a0eb41ac80110ec21d2c10a875d0ed21d943b6811b069223cc45086970d9e06e434487670a4a0a7c11d86628047001c00ec7df002f15cc4c7877110b6027c2b984390eb60eb41f683db005a076c10a878508e61ef405081ff0ae61f8c4a288f30d0e22842d886cf03de0f842e6401382c6032a008c15b08be087c3f3837f03c9003604f82bb04aa10ac0224007800e16144ae809f01821614003800c801f0aec15a8045006a03dc113400d8fce2572003c569013e001c00682b9001e0a4c3b4400f801e008a006c8af0019003e00b809e801b001c2b4809f0ed2114400e8229001a15a404f80070ed2114400e86690ed60bb417782f10bf21dcc36c800f09f212f428f851501ee1db445a85e70d1a183c145859f07ae00443af87650d9a11c423d86410cbe1a8400984e2803b21d4018400f800e15a404f801d0ec21da41de83d5001e03bc3a5401d875a161404f825f038625440d240078ad21614175809f0936001c1dc83cf003a254c355876104be1c8a00ec09f001e0eb42b482b90cfe0e1c338825f02a626fc3b28037010d001e2b4809f000e003c45787650782007201bc2c70e3100762b4800d115e1d84035801d08d201e200ec56905d60034457876100d6010c00e876b0b3613bc29280370c1a1db201bc5690ec2177c36c8565006e173403cc0670ee500de1a484d90da21b4c1bb84870a8e067c477842d0a0210c401b86a8803b15a400688af0ec201ac02185df0db2136c17782ed00f21dcc306876d003a23b427f84dd0d9a1b4c320848711de07342148407121603ec3af40798ad222bc3b0806700d7010c2b4800d115e13e4285851500d617ec00e406b88d2))) (q (q (ReplayFast.packedGroup 6 0xd407a801100a2001a036c49b011603742368078800f13e404f800701be01bc270852104ca1a9433880b70da202ec476405981aa010424d803509f2023c100848d00b203ec26c834901be142c00888b50a8e0186003806c80b308140a28061013d010604781fd008208043b480df0a3e0162020c041028b12f406f404181b207f402080df00b3016402b868d125e026a0a1c25d0101035628a80de80eb035403a84b8827f0974168400b8546002a09ac5330269023e04780ca8273183c32d84be826318340ec88b30a361d1439d808080bb0aec02e40e3821a049a023c61b008d03060ff807280a70a9424f4047813e014c27c80c1008e0074228852900b9030627c84c300a613e415d8131003a04e4060825501c903061f7807307ae022c1bd80cb03b202841d686151046154c2ad82bd095212cc14a829901c602540e481fd016a02dc001836d024a19640608635124d04e602984f9027e0aec09c8453091104e60e981390c2a12e40ec8120827f014c15d813104aa037a078c58102d2100a029c09f01e20074023801d02de014c07240f189f204fc00780c7003603c406c413f8ce213e44544115822a15f208cc10d0b86170408c873a825f049c4c6803a80ef206c15e80770245011e06784fb018d008e01180de8043008402340fd8bf603f2096c40508b904ae20283068077109401d4127883a00ea091c421007503a6074803a8237111c01d4119889600ea08bc2fb007504561b4803a821f0d8c01d410d8b3a00ea084c035062d041e020828a820706bc47f40ff84ee0592030c3f300c10036006809e81fb09642cb40fb8eea02f207cc9b1000103d64b680b48183107c01d4055813e037c1f980c08023004402a40f38022096a021c011008503c6008825681db0044180408980220222075c01105c1039e00883ca81cb00444b040e38022271201ac0110069038600883b281bf00444ae40dd8022254a06dc0110d39036600887ce81a3004437440cf80221f52065c0110f05031e00887d8817b00443cf40af80221002045c0110f7501fe008876e80e700443ac401784b2097c0ef4011931e245c00b801112f101b634f84e080d7050c2e44031815e01aa008c85d123615cc21c87f30bbe182400b85ff06b2004410a808a802301cc0188011041215cc36386cf0cae22842b687650ed21d2c1db82d50dc900c60368031017a1e5a036c47300620d6430d808b002208241e385730d6608942c3886707ca005c2ef856b00e61d4435f828300fe1d8a018c00500621e642b988730ec201b4304856d002d01b601888690f3100c6018800512361e6a018c21507ea022c008820900da126c2b98311044a193c018874f0142031c01d81230e7a0d642f08265041a1742063c57306220894327879d0022082449088a10d9e11cc1ac85eb1149030622680e080630edc1dd874e8023031c00880c707ea15cc48b87f3044a0c4423985df10be227c1ac81490062005c14f803b018215b43b240c1875a0854060808a818f1a6c05ec56b122e005a018c031017a142c34c40c3867e0ccc25b40c188f602842b6874a817b005c2b5869a8177126c05480b508d200ec39e859f08ca096c12483690b8e122c21040b784121e4a05ac3590fc102c62bf8454815f0c0c156406b8b3217ec181857900d502a62cc85fb110901ae2ed827f0a7a000a023c06b06cd00ee02387c5007615a43b340a38c2a07a204dc60f0e76135c148813f073d02561388534809b0764499403b807622bc3e3403b808e15943e2401982c6054404a828702f1001644582b908c218cc1f887e7038a215415c87e708c218cc1f886d5111602a432a803b01620134230863307e60ae43f3888b0daa02a432a803b05be215426482c9055203cc04d80b5003205c43398339046a001405c404d91160ae436a80a90caa00ec42a8461016e157405180af016e15741ce84610c660fcc15c87e711161b54054865500760b7c41382d1083e16ac2ea893b04fe013205bc0af05721f9c42a888b0daa02a432a803b08c218cc1f885630af216044a380b5016314fc05840b585721324164809b02e2134a051c041134e14fc2ce80a3055102be230863305721f9c36a83f1015e02c6168895c815f222c15c86d50152195401d88550992006429f8107013605d40b9828e81530ae43f384610c660fc4445851512b9028e19a83068033042c00c803a813b06fc0cb409b88c2239415c888b06aa0aa41978096812b05440bd409180820f5c17f408f8ad21d72045c08b0ad61ddc008856d0eb9022e48b87848107049c1c2408184462112035c0af06d500a60a0845107de0cb428e88ab00d5002e005802880ff0cec41d4079832a1282039c56d131e018a00fc01f0f9901be003809480db11ac23383590246011a030c08d00c101ae45c874080c3088c1cb405b875a1f942c282470789011e04f80110ece1fcc304856d0f8d00c61bc826b07b600c41af40438b3217ec2e185c5097a116c0d840358bc6022c4c2402d821a09840f1400d9066003412f82590cd1003601a870b0c1200b43f087cf0f8a11a400640358a16222c22380cf001e25641ad82bb136900b62c2895d004b142c4e584c302b20aec338873b0cd1008e2cc8046801f05f4012400d880a001c035800f005a1e4c006850b00860b143c182650d8e1b34320865f0816) (ReplayFast.packedGroup 6 0x764411820f04f20a44465873a80070bdc00140058c1a0064008400383b2183412c8217109e01341448683023e1d1401581d90c1a2224008873b00d500060018001016a02a403c81e10085000604f80070006022c0128005008e033c028861b07a2032c000800908e2002c307804b00b202dc03980eb04ca2422005c08b08e202f42e580c701b200d406e82cd069211ec1be86cf0da21b4c050865711420ddc243854b0cce06cc03640098b96001c0018025019e001405e861b07a20004065801300a2011c063810d0036046c00580d9006a02ec25e83490d9e1b4400f865706ee02dc00e80390a9602bc0af81cb0446023400a8176800f001c30681d90a2a22cc051800d00220022006c60d0a2a208c3fc4009800e028c28a85bf06d622cc30681d91046253400784e511521fe409f811d024203b2003c007013e0f5c013400780620084029809f06c2000c0658021006a02d42bf800300a2033c023806f04ca226405b40038006001c07e881f042e002408180448013000c003827b042e00b2003c023000722bc21188af013e0034012811b000e000c0028029003a005c09b8009019a07ca00bc00d023600940018007005200741d680350002010400b40298236043c086890b010612f41ee801e801b027c14b8007083600040128005000600d4014856900ae1d8436783cf10e200ea003c61b000d0026107816701e1001e1e8809f0042000c003805b000200d400280af00761aec41e80090b3e001400180350016004c29084bd0a3e195421b801f04a20032010c025013d001e04f857f005200840008003006a0d8401b80db00761aec41e800704c600bc0a88159013a013c234814d0d6d00be26284c90a42147c32a82b5007a226435b846508d2038a014c0030ad21da2010c50b0b3600ba00bc00902360f7400e4009800600d435b800905ca15341328006801304243c640038006005c1d680270d1a157407f800901560084064400981c205fc0734003802e0eb4013868d0c1e22bc0048141044600cc01484bf097200fc198800280530ed42d98028807f050430784bf09720cc41574033844605041d6860f019200fc01980548013005c1d680271066038400480e6804f1a342b0860f08a20a4c1c181070576019200bc09f0c361144307801706c20f5c1c1829305760244032401780360d4c3078451004e0a4c00b800100b2017402485e708450126000803b0d7620f42b4804880bb1f743c087910f721d5c13284ba80b31a342b080ee80af1dac0c9876880ab196c03a400987be1944167857f09aa0e840e3836b069e015c05380090a4212f432d813d0185014e33b80b3039203c2027c10d0229007e074801f07120e0c04680ae80931d943b9876b12521db2020c83f007715a42c5804f0ed90076087801d0709007e01d881b02450076086810f025e01dc1c1400d90a6248c3da400b898622a415d867112ad001e4b28853021e043408d80070e76174443e8465024e045c2be800a800f25942e88853023604342e3810f12ca1194235812702460c4c0038053001612f40808389132a1872005c01f123a1eda003c11b0cd10006006800b000e0004020801d0c1a07644a684c30262208c09a81e912d1010600680e48057183414289810502172415581bc80030034000807f000a15bc07c4001801a001c00580df0082000406c81410c1e00a41da873b1066094c26182b3062a12d4480401b821a1a32000c04101ea003406f80070092000401580c70bd6022400d402b81be0034024802b00010126006856f00fd010606f800700cd00be2df85768057001c03d40298c1e26ec2e481d50cb5003604f800d011e08040118029116a009406f4029800e003429281d90aa6183406f400d8b12027c06f8007001600340148068802304d44a6400d800e002c006836107ba22a43388082801b00ac07d808f0402008c3b9848d0bce1b64003800b017e1d941de802f0ed2018c1a485cd0d9e1b44369800d11420ddc243801108da067c2508667068a017a017c60f08a20fbc02e886c80570154005401983b21d1430681428017023c10280c100fd001e02c800b011e001c100802301aa22d2005c00b01f2006400280fa8033035416c808f000e080401180590022002c07c8773040a010427c81fd091a179c26c80190ed2018446f401982820fbc00c85210a3e024c09c401987de05044d38013075207540d785390daa0a3c0b182b5009204a404380d28017159c003400387ce00cc0a280ad01ae000c005810b0631001e06a80df011e01fc0ff8073008207f425e851f04ba001c00c860f08ae26ec0e8800302ae04a427380928033142c0118041000e02e413180f5011e01fc0ff8073097a04ec028825d018e13e401a80d9012e173c36786cd0da21b4c450864106ee121c00c80bd0692152c0e580810b7200ac2bf80b1051a13440928163010a0442015c0d9012a02dc047807f03fe01cc068808b01e6037449684a10056012425184d28057098c09d80f702260494099802f0c96193407c8649043603141d7819b00e10066047807f03fe01cc01980190055001e01180f50a16004404780510a3e031c0fe809b006a001c06c40ad815a051205dc4350b9a02ec05b414587ce14c2020c023008101e625e825d0085010602080598a16037a020c04101aa0164063808f0936)) (q (ReplayFast.packedGroup 1 0x428a88b30b7e183424181d91046253408c800d00062224002873b0256170c2e48561089a04b404c84e5014a041408e807c800f000428a88b30c1a) (ReplayFast.packedGroup 0 0x7a2037c00080a3000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368195 : (runProg 6 (evenMask 217) (s2368195,get4 s2368195 0) p2368195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h84 h89 h96 h114 h115
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2368195 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1379,Z2274,(R u96 Z3299 96)⟩,⟨Z437,Z1586,Z2415,Z3718⟩,⟨(R u70 Z664 70),Z1895,(R Z2778 u50 50),Z3957⟩,⟨Z1004,Z2161,(R u121 (R u115 Z3040 115) 121),Z4073⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1417,Z2325,Z3327⟩,⟨Z484,(R u65 Z1673 65),Z2460,Z3803⟩,⟨(R u71 Z721 71),Z1952,(R u114 Z2797 114),Z3983⟩,⟨(R u70 Z1089 70),Z2217,(R u121 Z3143 121),Z4111⟩⟩,⟨⟨(R u70 Z278 70),Z1481,Z2358,Z3405⟩,⟨Z532,Z1751,(R u114 Z2586 114),Z3861⟩,⟨(R u96 Z784 96),Z2011,Z2856,Z4010⟩,⟨(R u71 Z1150 71),Z2233,(R Z3205 u122 122),Z4132⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1526,Z2380,Z3593⟩,⟨Z607,Z1825,(R (R Z2721 u49 49) u61 61),Z3919⟩,⟨(R u84 Z926 84),(R u121 Z2093 121),(R u121 Z2940 121),Z4051⟩,⟨(R (R Z1317 u89 89) u122 122),Z2255,Z3265,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1403 84),Z2291,(R u96 Z3303 96)⟩,⟨Z454,(R u96 Z1619 96),Z2421,Z3735⟩,⟨(R u70 Z674 70),(R u6 Z1909 6),Z2783,Z3961⟩,⟨Z1032,(R Z2168 u122 122),(R u58 Z3067 58),Z4079⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1421 84),Z2329,Z3341⟩,⟨Z504,(R Z1687 u113 113),Z2466,Z3817⟩,⟨(R u71 Z729 71),(R u7 Z1971 7),Z2814,Z3988⟩,⟨(R u70 Z1099 70),Z2221,(R u121 Z3150 121),Z4118⟩⟩,⟨⟨(R u71 Z301 71),(R u96 Z1511 96),Z2362,Z3441⟩,⟨Z552,(R u115 Z1775 115),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3880⟩,⟨(R u65 Z830 65),Z2028,Z2881,Z4014⟩,⟨(R u71 Z1156 71),Z2237,(R Z3210 u122 122),Z4139⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1550,Z2385,Z3620⟩,⟨Z616,(R Z1851 u116 116),Z2728,Z3933⟩,⟨(R u115 (R u84 Z933 84) 115),(R u121 Z2102 121),(R u58 (R u57 Z2950 57) 58),Z4055⟩,⟨Z1322,Z2259,Z3270,Z1322⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1408 96),Z2303,(R u96 Z3308 96)⟩,⟨Z466,(R u96 Z1635 96),Z2427,Z3756⟩,⟨Z682,(R u70 Z1940 70),Z2787,Z3971⟩,⟨Z1045,(R (R Z2193 u41 41) u59 59),(R (R Z3100 u116 116) u122 122),Z4086⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z1453 u25 25) u61 61),Z2333,Z3375⟩,⟨Z513,Z1724,Z2473,Z3828⟩,⟨Z746,(R u71 Z1993 71),(R u115 Z2837 115),Z3995⟩,⟨(R u7 Z1113 7),Z2225,Z3187,Z4122⟩⟩,⟨⟨(R u71 Z309 71),Z1516,Z2367,Z3546⟩,⟨Z574,(R u115 Z1784 115),(R (R u115 (R Z2642 u113 113) 115) u116 116),Z3884⟩,⟨(R u114 (R u84 Z875 84) 114),Z2045,(R Z2906 u116 116),Z4021⟩,⟨(R u96 (R u84 Z1194 84) 96),Z2241,(R (R Z3234 u59 59) u61 61),Z4145⟩⟩,⟨⟨(R u1 Z379 1),(R u96 Z1562 96),Z2394,Z3654⟩,⟨(R Z627 u69 69),Z1869,(R Z2748 u113 113),Z3940⟩,⟨(R u84 Z980 84),(R u121 Z2109 121),(R u121 Z3026 121),Z4061⟩,⟨(R (R Z1348 u25 25) u59 59),Z2263,Z3278,(R (R Z1348 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1413 96),Z2311,Z3317⟩,⟨Z473,(R u96 Z1639 96),Z2434,Z3761⟩,⟨(R u7 Z706 7),(R u70 Z1947 70),(R u114 Z2792 114),Z3976⟩,⟨Z1057,Z2202,(R u121 Z3132 121),Z4103⟩⟩,⟨⟨(R u70 Z271 70),(R Z1477 u89 89),Z2345,Z3384⟩,⟨Z524,(R u114 Z1733 114),Z2484,Z3854⟩,⟨(R u96 Z775 96),(R u71 Z2000 71),(R u115 Z2844 115),Z4000⟩,⟨(R u7 Z1130 7),Z2229,Z3198,Z4128⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1520 96),Z2372,Z3578⟩,⟨Z580,Z1799,Z2664,Z3907⟩,⟨(R u114 (R u84 Z884 84) 114),Z2059,(R Z2910 u116 116),Z4029⟩,⟨(R u96 (R u84 Z1207 84) 96),Z2251,Z3259,Z4162⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1566 96),Z2411,Z3670⟩,⟨(R u6 Z641 6),Z1883,Z2753,Z3948⟩,⟨(R (R u84 Z1000 84) u116 116),Z2150,(R u121 (R u115 Z3036 115) 121),Z4067⟩,⟨(R Z1372 u89 89),Z2267,Z3293,(R Z1372 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1385,Z2275,(R u96 Z3300 96)⟩,⟨Z446,(R u96 Z1615 96),Z2418,Z3719⟩,⟨(R u70 Z667 70),(R Z1900 u69 69),(R u114 Z2780 114),Z3958⟩,⟨Z1013,(R Z2164 u122 122),(R u121 Z3041 121),Z4074⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 (R u84 Z1418 84) 96),Z2326,Z3328⟩,⟨Z487,(R u65 Z1675 65),Z2461,Z3805⟩,⟨(R u71 Z723 71),Z1958,Z2803,Z3984⟩,⟨(R u70 Z1091 70),Z2218,(R u121 Z3144 121),Z4113⟩⟩,⟨⟨(R u70 Z279 70),(R u96 Z1508 96),Z2359,Z3412⟩,⟨Z533,(R Z1769 u51 51),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3866⟩,⟨Z787,Z2022,Z2859,Z4011⟩,⟨(R u71 Z1152 71),Z2234,(R Z3206 u122 122),Z4136⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1534,Z2381,Z3596⟩,⟨Z610,Z1847,(R (R Z2722 u49 49) u61 61),Z3920⟩,⟨(R u115 (R u84 Z928 84) 115),(R u121 Z2096 121),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z4052⟩,⟨(R (R Z1318 u89 89) u122 122),Z2256,Z3266,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1404,(R (R Z2297 u41 41) u61 61),Z3304⟩,⟨Z457,(R u96 Z1622 96),Z2422,Z3737⟩,⟨(R u70 Z676 70),(R u6 Z1912 6),(R u114 Z2784 114),Z3962⟩,⟨Z1035,(R Z2169 u122 122),(R Z3077 u59 59),Z4080⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,Z2330,Z3351⟩,⟨Z506,Z1693,Z2467,Z3823⟩,⟨(R u71 Z730 71),(R u7 Z1973 7),Z2815,Z3992⟩,⟨(R u70 Z1100 70),Z2222,Z3155,Z4119⟩⟩,⟨⟨(R u71 Z302 71),Z1512,Z2363,Z3469⟩,⟨Z553,Z1777,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3881⟩,⟨(R (R Z840 u89 89) u113 113),Z2033,Z2883,Z4016⟩,⟨Z1163,Z2238,Z3211,Z4142⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1553,Z2388,Z3632⟩,⟨Z618,Z1852,Z2735,Z3934⟩,⟨(R u115 Z937 115),(R u121 Z2104 121),(R u58 (R u57 Z2952 57) 58),Z4058⟩,⟨(R (R Z1344 u25 25) u59 59),Z2260,Z3272,(R (R Z1344 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u84 Z1409 84),Z2305,(R u96 Z3309 96)⟩,⟨Z468,(R u96 Z1636 96),Z2430,Z3758⟩,⟨Z686,(R u70 Z1941 70),Z2788,Z3973⟩,⟨Z1048,(R (R Z2194 u41 41) u59 59),(R Z3101 u122 122),Z4087⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1454 u25 25) u61 61),Z2340,Z3376⟩,⟨Z516,(R u114 Z1725 114),Z2479,Z3829⟩,⟨(R Z760 u32 32),(R u71 Z1994 71),(R u115 Z2838 115),Z3996⟩,⟨(R u7 Z1116 7),Z2226,Z3192,Z4123⟩⟩,⟨⟨(R u71 Z310 71),Z1517,Z2368,Z3563⟩,⟨Z576,(R u115 Z1786 115),(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3885⟩,⟨(R u114 Z878 114),Z2048,(R Z2907 u116 116),Z4022⟩,⟨(R u96 Z1198 96),Z2242,(R (R Z3237 u59 59) u61 61),Z4146⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u96 Z1563 96),Z2399,Z3658⟩,⟨(R Z628 u69 69),(R Z1874 u5 5),(R Z2749 u113 113),Z3942⟩,⟨(R u84 Z989 84),Z2117,(R u121 (R u115 Z3027 115) 121),Z4062⟩,⟨(R Z1369 u89 89),Z2264,Z3281,(R Z1369 u89 89)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z1414 96),Z2315,Z3318⟩,⟨Z474,Z1640,Z2435,Z3762⟩,⟨(R u71 Z714 71),(R u70 Z1949 70),Z2793,Z3977⟩,⟨(R u6 Z1060 6),Z2203,(R u121 Z3136 121),Z4105⟩⟩,⟨⟨(R u70 Z272 70),Z1478,Z2354,Z3386⟩,⟨Z525,(R u114 Z1736 114),Z2485,Z3858⟩,⟨(R u96 Z777 96),(R u71 Z2002 71),(R u115 Z2845 115),Z4006⟩,⟨(R u71 Z1139 71),Z2230,Z3199,Z4129⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1522 96),Z2374,Z3579⟩,⟨Z590,Z1821,Z2700,Z3908⟩,⟨(R u114 (R u84 Z886 84) 114),Z2060,(R Z2911 u116 116),Z4030⟩,⟨(R Z1290 u25 25),Z2252,Z3260,Z4163⟩⟩,⟨⟨(R u65 Z412 65),(R u96 Z1567 96),Z2412,Z3686⟩,⟨(R u6 Z647 6),Z1886,Z2755,Z3949⟩,⟨(R (R u84 Z1001 84) u116 116),Z2154,(R u121 Z3037 121),Z4068⟩,⟨(R Z1374 u89 89),Z2268,(R u96 Z3294 96),(R Z1374 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1391,Z2276,Z3301⟩,⟨Z448,(R u96 Z1616 96),Z2419,Z3722⟩,⟨(R u70 Z668 70),(R Z1901 u69 69),Z2781,Z3959⟩,⟨Z1019,(R Z2166 u122 122),Z3052,Z4075⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 (R u84 Z1419 84) 96),Z2327,Z3333⟩,⟨Z493,(R u65 Z1679 65),Z2462,Z3806⟩,⟨(R u71 Z726 71),(R u7 Z1967 7),Z2806,Z3985⟩,⟨(R u70 Z1093 70),Z2219,(R u121 Z3148 121),Z4114⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z1509 96),Z2360,Z3432⟩,⟨Z544,(R Z1772 u51 51),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3868⟩,⟨(R u65 Z821 65),Z2023,Z2865,Z4012⟩,⟨(R u71 Z1153 71),Z2235,(R Z3207 u122 122),Z4137⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1547,Z2382,Z3611⟩,⟨Z612,(R Z1848 u116 116),(R Z2724 u61 61),Z3922⟩,⟨(R u84 Z929 84),(R u121 Z2098 121),(R u58 (R u57 Z2947 57) 58),Z4053⟩,⟨(R (R Z1319 u89 89) u122 122),Z2257,Z3267,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1405,(R (R Z2299 u41 41) u61 61),(R u96 Z3305 96)⟩,⟨Z460,(R u96 Z1625 96),Z2424,Z3739⟩,⟨(R u70 Z677 70),(R u6 Z1914 6),(R u114 Z2785 114),Z3963⟩,⟨Z1039,Z2170,Z3097,Z4082⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1450 u25 25) u61 61),Z2331,Z3372⟩,⟨Z507,(R Z1718 u50 50),Z2468,Z3826⟩,⟨(R u71 Z732 71),Z1979,(R u115 Z2833 115),Z3993⟩,⟨(R u70 Z1102 70),Z2223,Z3158,Z4120⟩⟩,⟨⟨(R u71 Z303 71),Z1513,Z2365,Z3470⟩,⟨Z562,(R u115 Z1778 115),(R u115 Z2639 115),Z3882⟩,⟨Z845,Z2034,Z2884,Z4017⟩,⟨Z1167,Z2239,(R (R Z3232 u59 59) u61 61),Z4143⟩⟩,⟨⟨Z368,(R Z1555 u32 32),Z2389,Z3651⟩,⟨Z622,Z1860,Z2736,Z3935⟩,⟨(R u115 Z939 115),(R u121 Z2106 121),(R u58 (R u57 Z2953 57) 58),Z4059⟩,⟨(R (R Z1345 u25 25) u59 59),Z2261,Z3275,(R (R Z1345 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u84 Z1410 84),Z2306,(R u96 Z3310 96)⟩,⟨Z469,(R u96 Z1637 96),Z2432,Z3759⟩,⟨(R u7 Z691 7),(R u70 Z1944 70),(R u114 Z2790 114),Z3974⟩,⟨(R Z1051 u69 69),(R Z2195 u59 59),(R (R Z3102 u116 116) u122 122),Z4088⟩⟩,⟨⟨Z189,(R Z1475 u89 89),Z2342,Z3380⟩,⟨Z521,(R u114 Z1727 114),Z2482,Z3830⟩,⟨(R Z763 u32 32),(R u71 Z1997 71),(R u115 Z2839 115),Z3998⟩,⟨(R u7 Z1118 7),Z2227,Z3193,Z4124⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1518 96),Z2369,Z3572⟩,⟨Z578,(R u115 Z1789 115),(R (R u115 (R Z2644 u113 113) 115) u116 116),Z3900⟩,⟨(R u114 Z880 114),Z2049,(R Z2908 u116 116),Z4024⟩,⟨(R u96 (R u84 Z1200 84) 96),Z2243,Z3252,Z4159⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1564 96),Z2409,Z3661⟩,⟨(R Z630 u69 69),(R Z1875 u5 5),(R Z2751 u113 113),Z3943⟩,⟨(R u84 Z991 84),Z2144,(R u121 Z3028 121),Z4065⟩,⟨(R Z1370 u89 89),Z2265,Z3291,(R Z1370 u89 89)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u84 Z1415 84),Z2323,Z3320⟩,⟨Z475,(R u1 Z1653 1),Z2456,Z3763⟩,⟨(R u71 Z717 71),(R u70 Z1950 70),Z2794,Z3979⟩,⟨(R u6 Z1071 6),Z2206,(R u121 Z3137 121),Z4109⟩⟩,⟨⟨(R u70 Z273 70),(R Z1479 u89 89),Z2356,Z3388⟩,⟨Z526,Z1741,Z2486,Z3859⟩,⟨Z778,(R u71 Z2003 71),(R u115 Z2849 115),Z4008⟩,⟨(R u71 Z1144 71),Z2231,Z3200,Z4130⟩⟩,⟨⟨Z315,(R u96 Z1523 96),Z2377,Z3589⟩,⟨Z599,Z1823,Z2710,Z3917⟩,⟨(R u114 Z889 114),Z2061,(R u121 Z2935 121),Z4048⟩,⟨Z1306,Z2253,Z3263,Z4164⟩⟩,⟨⟨(R Z417 u89 89),(R u96 Z1569 96),Z2413,Z3689⟩,⟨(R u6 Z648 6),Z1889,Z2756,Z3951⟩,⟨(R (R u84 Z1002 84) u116 116),Z2156,(R u121 Z3038 121),Z4069⟩,⟨Z1375,Z2269,Z3295,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z1402 96),Z2285,Z3302⟩,⟨Z451,(R u96 Z1618 96),Z2420,Z3724⟩,⟨(R u70 Z670 70),(R Z1902 u69 69),Z2782,Z3960⟩,⟨Z1022,(R Z2167 u122 122),(R u58 Z3066 58),Z4076⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1420 96),Z2328,Z3337⟩,⟨Z501,(R u65 Z1681 65),Z2464,Z3809⟩,⟨(R u71 Z727 71),(R u7 Z1968 7),Z2808,Z3986⟩,⟨(R u70 Z1095 70),Z2220,(R u121 Z3149 121),Z4115⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u96 Z1510 96),Z2361,Z3434⟩,⟨Z551,Z1774,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3875⟩,⟨(R u65 Z824 65),Z2025,Z2880,Z4013⟩,⟨(R u71 Z1155 71),Z2236,(R Z3209 u122 122),Z4138⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1549,Z2383,Z3613⟩,⟨Z613,(R Z1850 u116 116),(R (R Z2726 u49 49) u61 61),Z3923⟩,⟨(R u115 (R u84 Z931 84) 115),(R u121 Z2100 121),(R u58 (R u57 Z2949 57) 58),Z4054⟩,⟨(R (R Z1320 u89 89) u122 122),Z2258,Z3269,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 (R u84 Z1406 84) 96),(R (R Z2302 u41 41) u61 61),(R u96 Z3306 96)⟩,⟨Z463,(R u96 Z1634 96),Z2425,Z3749⟩,⟨(R u70 Z679 70),(R u70 Z1938 70),(R u114 Z2786 114),Z3969⟩,⟨Z1041,(R (R Z2191 u41 41) u59 59),(R (R Z3099 u116 116) u122 122),Z4085⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1451 u25 25) u61 61),Z2332,Z3373⟩,⟨Z510,(R u114 Z1722 114),Z2470,Z3827⟩,⟨Z735,(R u71 Z1988 71),Z2834,Z3994⟩,⟨(R u70 Z1103 70),Z2224,Z3186,Z4121⟩⟩,⟨⟨(R u71 Z308 71),Z1514,Z2366,Z3472⟩,⟨Z563,(R u115 Z1780 115),(R (R u115 (R Z2641 u113 113) 115) u116 116),Z3883⟩,⟨(R u84 Z873 84),Z2042,Z2899,Z4020⟩,⟨(R (R Z1184 u20 20) u32 32),Z2240,(R (R Z3233 u59 59) u61 61),Z4144⟩⟩,⟨⟨(R u1 Z370 1),(R u96 Z1561 96),Z2390,Z3652⟩,⟨Z625,Z1866,(R Z2747 u113 113),Z3936⟩,⟨(R u84 Z979 84),(R u121 Z2107 121),(R u58 (R u57 Z2956 57) 58),Z4060⟩,⟨(R (R Z1346 u25 25) u59 59),Z2262,Z3276,(R (R Z1346 u25 25) u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 (R u84 Z1412 84) 96),Z2309,Z3311⟩,⟨Z472,(R u96 Z1638 96),Z2433,Z3760⟩,⟨(R u7 Z697 7),(R u70 Z1946 70),(R u114 Z2791 114),Z3975⟩,⟨(R Z1053 u69 69),Z2201,(R (R Z3104 u116 116) u122 122),Z4102⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1476 u89 89),Z2343,Z3382⟩,⟨Z522,(R u114 Z1731 114),Z2483,Z3831⟩,⟨(R u96 Z771 96),(R u71 Z1999 71),(R u115 Z2843 115),Z3999⟩,⟨(R u7 Z1124 7),Z2228,Z3194,Z4127⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1519 96),Z2371,Z3575⟩,⟨Z579,Z1794,(R u115 (R Z2646 u113 113) 115),Z3902⟩,⟨(R u84 Z882 84),Z2051,Z2909,Z4028⟩,⟨(R u96 Z1204 96),Z2250,Z3258,Z4160⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1565 96),Z2410,Z3663⟩,⟨Z633,Z1879,(R Z2752 u113 113),Z3947⟩,⟨(R (R u84 Z999 84) u116 116),Z2148,(R u121 Z3029 121),Z4066⟩,⟨(R Z1371 u89 89),Z2266,Z3292,(R Z1371 u89 89)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1416 84),Z2324,Z3321⟩,⟨Z478,(R u65 Z1670 65),Z2458,Z3801⟩,⟨(R u71 Z720 71),(R u70 Z1951 70),(R u114 Z2796 114),Z3980⟩,⟨(R u6 Z1073 6),Z2214,(R u121 Z3138 121),Z4110⟩⟩,⟨⟨(R u70 Z277 70),(R Z1480 u89 89),Z2357,Z3390⟩,⟨Z527,Z1746,Z2487,Z3860⟩,⟨(R u96 Z781 96),(R u71 Z2004 71),(R u115 Z2850 115),Z4009⟩,⟨(R u71 Z1148 71),Z2232,Z3204,Z4131⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1525,Z2379,Z3591⟩,⟨(R Z602 u5 5),Z1824,Z2716,Z3918⟩,⟨Z898,Z2062,(R u121 Z2937 121),Z4049⟩,⟨Z1312,Z2254,Z3264,Z4165⟩⟩,⟨⟨Z421,(R u96 Z1570 96),Z2414,Z3716⟩,⟨(R u70 Z661 70),Z1892,Z2757,Z3955⟩,⟨(R (R u84 Z1003 84) u116 116),Z2158,(R u121 (R u115 Z3039 115) 121),Z4072⟩,⟨Z1378,Z2271,(R u96 Z3297 96),Z1378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368195 ok2368195)
