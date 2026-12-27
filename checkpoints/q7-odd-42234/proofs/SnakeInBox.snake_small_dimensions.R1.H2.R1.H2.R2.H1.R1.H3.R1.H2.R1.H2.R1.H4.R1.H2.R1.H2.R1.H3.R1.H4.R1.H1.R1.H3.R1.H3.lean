import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s1866827 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14020102025498287898684) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 15704580202) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377215173) (lf 123710025179345)) (node (node (lf 12013723795) (lf 141303419248833) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 131953475846196) (lf 62126769446957) (lf 62126769446957)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638710399003) (lf 15435874390) (lf 34638710399003) (lf 34638710399003)) (lf 9003002018649834406084) (lf 139104396091597)) (node (node (lf 8265006124671624773776) (lf 3539313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956063) (lf 68725718605853) (lf 9445818464107209818288))) (node (node (node (lf 1613957) (lf 141304358887647) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 14630469649) (lf 129205167038635) (lf 129205167038635)) (lf 1035941177416278150) (lf 15504007363)) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148170915) (lf 16912449590) (lf 12148170915) (lf 12148170915)) (lf 14027448523) (lf 136905372803241)) (node (node (lf 1946378261) (lf 3227975) (lf 1946378261) (lf 1946378261)) (node (lf 9224227824150620029082) (lf 128657893703776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 53332287332425) (lf 62129856897103)) (node (node (lf 29139809902627) (lf 1089553) (lf 29139809902627) (lf 29139809902627)) (lf 96718788228421268288241696) (lf 123709890928845) (lf 16712114389))) (node (node (node (lf 7379382255801213173892) (lf 70927023808625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 119310502109321) (lf 128108474179749)) (node (node (lf 30238650343447) (lf 3162391) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 119859653066816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 62128917192781) (lf 129207851638955)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 131957099724906) (lf 68723839311901) (lf 68723839311901)) (lf 1794139) (lf 140203773485263)) (node (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 69825498701915) (lf 2039929))) (node (node (node (lf 139273) (lf 141304359002305) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 128654135607336) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 1071984270166999206)) (node (node (lf 101715631349909) (lf 3506473) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136297) (lf 131954818023496) (lf 66524279136297) (lf 66524279136297)) (lf 14698569875) (lf 68727060930637)) (node (node (lf 53328528793625) (lf 3424613) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 122610245066907) (lf 111225898279995991999184976)) (node (node (lf 1035923583015338118) (lf 12080701492) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55530505150531) (lf 1008928926708908190) (lf 17114833147)))) (node (node (node (node (lf 1335443) (lf 141304224653501) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 17046683655) (lf 58827026571307) (lf 58827026571307)) (lf 8412670170696942895236) (lf 141302345441441)) (node (node (lf 7748434236364146507923) (lf 9482761497348356702400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 12482723894) (lf 97318524526761) (lf 97318524526761)) (lf 14027432133) (lf 132506789404873)) (node (node (lf 102814874558611) (lf 3309887) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559987) (lf 16912449622) (lf 105016045559987) (lf 105016045559987)) (lf 9003002017000365523092) (lf 9298240007368016167116)) (node (node (lf 2885984291) (lf 3219847) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 68725987057741) (lf 2007267))) (node (node (node (lf 319495) (lf 140204578693311) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 17046683665) (lf 129205167022243) (lf 129205167022243)) (lf 99135754527527676485877828) (lf 8634112179769926238370)) (node (node (lf 117110136283283) (lf 3195149) (lf 117110136283283) (lf 117110136283283)) (node (lf 837768498751226002) (lf 116560715481146) (lf 837768498751226002) (lf 837768498751226002)) (lf 13893198023) (lf 61030211084363)) (node (node (lf 85837127663781805736280084) (lf 3490121) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (lf 53332287234073) (lf 69826438324271)) (node (node (lf 55528357437477) (lf 11275378728) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421857) (lf 139103322218653) (lf 16980549813))) (node (node (node (lf 1679517) (lf 70926889590897) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 139648178307096) (lf 12685025453) (lf 12685025453)) (lf 8560226109437932765320) (lf 9003056068993060733092)) (node (node (lf 84023517438318590189256710) (lf 3424537) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857884217955877012) (lf 128655746220096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123709085573325) (lf 9224444023324234301610)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (node (lf 106115557187757) (lf 136355548954736) (lf 106115557187757) (lf 106115557187757)) (lf 52232909840411) (lf 9372026984762366017742)) (node (node (lf 8412526040113757855876) (lf 15436128358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5033730115) (lf 53332690001951) (lf 136905641238745))) (node (node (node (lf 1187977) (lf 141304358904033) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 139649252048936) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 1908841)) (node (node (lf 119309428007061) (lf 3260715) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524279119913) (lf 119860995244116) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456747122708) (lf 132507057873125)) (node (node (lf 53330676293661) (lf 3178857) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 9224371956933029675162) (lf 111225898279995991730552880)) (node (node (lf 89464347826477860678582308) (lf 12885426183) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042054213) (lf 53332690051161) (lf 17114816747)))) (node (node (node (node (lf 1089541) (lf 9445872513900345131228) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 12080021521) (lf 58827831894059) (lf 58827831894059)) (lf 47833655337027) (lf 9445746397716005126304)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766697) (lf 704566) (lf 106114751766697) (lf 106114751766697)) (lf 15906480325) (lf 128108608430249)) (node (node (lf 120407194820755) (lf 3473729) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648923) (lf 126458467762266) (lf 103916399648923) (lf 103916399648923)) (lf 53332287348821) (lf 9298226494919463764140)) (node (node (lf 15235063971) (lf 3441021) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 123709890977997) (lf 2056403))) (node (node (node (lf 1368199) (lf 1153061709118423230) (lf 1368199) (lf 1368199)) (node (lf 1053944579064422562) (lf 102264782405656) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119310502125765) (lf 1603340847951945764)) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387141674337476628) (lf 126456320278586) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 16040714439) (lf 1630362445917274154)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504365) (lf 136354743648356) (lf 33539064504365) (lf 33539064504365)) (lf 119311307448473) (lf 140203907735783)) (node (node (lf 99517145063587) (lf 1089590) (lf 99517145063587) (lf 99517145063587)) (lf 141300197744825) (lf 8265136760400524181660) (lf 991319))) (node (node (node (lf 9961593105864873607174) (lf 70926889525313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 105564391079976) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 131407277777123)) (node (node (lf 86871620378758) (lf 3277083) (lf 86871620378758) (lf 86871620378758)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (lf 8265082710607389065360) (lf 62129722712165)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (node (lf 103916399665309) (lf 139654620758136) (lf 103916399665309) (lf 103916399665309)) (lf 1558297154224209946) (lf 9372026984762097385646)) (node (node (lf 88859811084653856798556166) (lf 16912449541) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729795) (lf 123710025195727) (lf 141303956054201))) (node (node (node (lf 1204243) (lf 141304224751841) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 62129454243913)) (node (node (lf 7969822190145161576596) (lf 3211569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973658265) (lf 128657088397396) (lf 101716973658265) (lf 101716973658265)) (lf 119311307530437) (lf 139104127639781)) (node (node (lf 88521357631641) (lf 3457387) (lf 88521357631641) (lf 88521357631641)) (lf 1564735) (lf 1810525) (lf 132507192107217)) (node (node (lf 101716168335525) (lf 14228185172) (lf 101716168335525) (lf 101716168335525)) (lf 112713432342723) (lf 53332555735073) (lf 16846250171)))) (node (node (node (node (lf 565253) (lf 9335178535360133824700) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 12885426193) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 15772459235)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855234388183685070992) (lf 15435874358) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6376005711) (lf 136904835899593)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 53332287348809) (lf 69826572574827)) (node (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 1144019871287591070) (lf 139103053766869) (lf 1728691))) (node (node (node (lf 79791760533807327459983364) (lf 70927023841401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 10201251864) (lf 3288703013) (lf 3288703013)) (lf 119310502125705) (lf 128108474425541)) (node (node (lf 7822230220957885309060) (lf 3293455) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 139650460008506) (lf 99517816152213) (lf 99517816152213)) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (node (lf 35738221977645) (lf 131956831289446) (lf 35738221977645) (lf 35738221977645)) (lf 136903761928345) (lf 140203907735727)) (node (node (lf 125906229436579) (lf 13422862408) (lf 125906229436579) (lf 125906229436579)) (lf 106115557171361) (lf 9298167940976408625308) (lf 1040439))) (node (node (node (lf 1433759) (lf 70926084087873) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 119858042454056) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 131407143526599)) (node (node (lf 84628054252196339615170568) (lf 3162407) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136309) (lf 123158724870216) (lf 66524279136309) (lf 66524279136309)) (lf 14698586323) (lf 59930565189709)) (node (node (lf 14966841503) (lf 3514795) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 122610379350171) (lf 62129856913489)) (node (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 8338874188302428700867) (lf 140202833862815) (lf 1153058410180837560))) (node (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 123157382692916) (lf 62125695688745) (lf 62125695688745)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 1269787) (lf 3506485) (lf 1269787) (lf 1269787)) (node (lf 136902151184537) (lf 139652204838996) (lf 136902151184537) (lf 136902151184537)) (lf 121510599237781) (lf 139104127639725)) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211759) (lf 53332555816989) (lf 141303419347177)) (node (node (lf 101716705222821) (lf 15033491552) (lf 101716705222821) (lf 101716705222821)) (lf 125907840311491) (lf 106390194929471084095471648) (lf 1711438235534458940))))) (node (node (node (node (node (lf 1204359) (lf 139105067180253) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123400) (lf 16107233392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377247941) (lf 141302345490641)) (node (node (lf 14161207443) (lf 9482770506747171700928) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446953) (lf 136351522422836) (lf 62126769446953) (lf 62126769446953)) (lf 13758980293) (lf 128108608659657)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638576050203) (lf 15704342614) (lf 34638576050203) (lf 34638576050203)) (lf 8117540287063797563540) (lf 139104396091565)) (node (node (lf 8265006124671624741008) (lf 3252619) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 34638576148527) (lf 53332555767885) (lf 9445818464106941382832))) (node (node (node (lf 1105927) (lf 141304358887615) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 15033171985) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 15504007331)) (node (node (lf 99516071190675) (lf 3178761) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 17046683702) (lf 12148170899) (lf 12148170899)) (lf 14027448519) (lf 136904835670185)) (node (node (lf 4093878299) (lf 3408201) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150619963546) (lf 131956428636256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66526963769429) (lf 62129856897071)) (node (node (lf 55528088969251) (lf 10200743941) (lf 55528088969251) (lf 55528088969251)) (lf 96718788228421268019740704) (lf 139103322218709) (lf 16712114357))) (node (node (node (lf 7379454313395251101828) (lf 70927023743073) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 9003074085041039229124)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 123158187999296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 62128917192777) (lf 9224444023324234498250)) (node (node (lf 2214846491) (lf 3424599) (lf 2214846491) (lf 2214846491)) (node (lf 68723570810925) (lf 136355146301546) (lf 68723570810925) (lf 68723570810925)) (lf 52233044189259) (lf 140203773485231)) (node (node (lf 8412490009117514285188) (lf 15033171973) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9445602264933327044768) (lf 53332690034719) (lf 141303956283625))) (node (node (node (lf 270353) (lf 141304358969585) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 131952670539816) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 1044962122311188646)) (node (node (lf 119307817394325) (lf 3522857) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953542185) (lf 138551887888456) (lf 35737953542185) (lf 35737953542185)) (lf 981901281160872082) (lf 68727060930605)) (node (node (lf 53330676293663) (lf 3457381) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 122610245001371) (lf 111225898279995991999184944)) (node (node (lf 1384489) (lf 442375) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 1144037465621479582) (lf 16980599019)))) (node (node (node (node (lf 1597587) (lf 141304224522429) (lf 1597587) (lf 1597587)) (node (lf 58826892337187) (lf 17046757502) (lf 58826892337187) (lf 58826892337187)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 1220629) (lf 3162371) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 12885426230) (lf 106114751783085) (lf 106114751783085)) (lf 14832771277) (lf 132506789404841)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 17046683734) (lf 105016045559979) (lf 105016045559979)) (lf 9003002018649834291348) (lf 9298240007368016167084)) (node (node (lf 11208532131) (lf 3375485) (lf 11208532131) (lf 11208532131)) (lf 140200686117039) (lf 68725987057693) (lf 2007251))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 92369177608216) (lf 837765199746654370) (lf 837765199746654370)) (lf 99135754527523827993837576) (lf 1876069)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 12482953274) (lf 1482805) (lf 1482805)) (lf 14966972619) (lf 1630363545496281162)) (node (node (lf 10805813403) (lf 3539273) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026805) (lf 126459138850916) (lf 35738222026805) (lf 35738222026805)) (lf 136904298930389) (lf 132507192090855)) (node (node (lf 55528894308389) (lf 12080021509) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744829) (lf 139103053717709) (lf 16443547861))) (node (node (node (lf 1679533) (lf 70926889590881) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (lf 8560262138234951729288) (lf 9003074083391570215076)) (node (node (lf 84023517546408279781031942) (lf 3490073) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 131954281152576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709085573321) (lf 9224435015574619766954)) (node (node (lf 12819112095) (lf 3277149) (lf 12819112095) (lf 12819112095)) (node (lf 106115557187741) (lf 138554572243056) (lf 106115557187741) (lf 106115557187741)) (lf 1558297154291458122) (lf 9372026984762366017710)) (node (node (lf 1368103) (lf 15704563818) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 52232909938767) (lf 136905641238713))) (node (node (node (lf 1319057) (lf 141304358904001) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 12080037940) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 119309428072601) (lf 3309867) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953443865) (lf 123159530176596) (lf 35737953443865) (lf 35737953443865)) (lf 1531272257522401300) (lf 139104396091627)) (node (node (lf 53330676293657) (lf 3359083) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697948) (lf 9224371956933029609626) (lf 111225898279994892218925104)) (node (node (lf 89464347826474012186542088) (lf 12886007872) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042086981) (lf 53332690051153) (lf 17114816731)))) (node (node (node (node (lf 73733) (lf 9445872513900345131196) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 12080783412) (lf 58827831861283) (lf 58827831861283)) (lf 47834058006599) (lf 9445746397715736690848)) (node (node (lf 46731190509587) (lf 3227907) (lf 46731190509587) (lf 46731190509587)) (node (lf 132504104607917) (lf 14630469686) (lf 132504104607917) (lf 132504104607917)) (lf 15906611405) (lf 136905372803301)) (node (node (lf 120409073901723) (lf 3506497) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 128657491050586) (lf 103916399583387) (lf 103916399583387)) (lf 48934106603593) (lf 9298240007367613317292)) (node (node (lf 11476983971) (lf 3473789) (lf 11476983971) (lf 11476983971)) (lf 864796144299262110) (lf 139103322218715) (lf 2056371))) (node (node (node (lf 1630343) (lf 1153061708313116862) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 6641530511650192507012) (lf 3211535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1387139475112755220) (lf 128655343566906) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (lf 136903762026649) (lf 132507192058063)) (node (node (lf 125905424130211) (lf 12483338298) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744817) (lf 9298167940976811344028) (lf 991287))) (node (node (node (lf 1302663) (lf 70926889394241) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 109962437656616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 131407277777095)) (node (node (lf 86871553228934) (lf 3490077) (lf 86871553228934) (lf 86871553228934)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (lf 8855378520966094717072) (lf 68727060930667)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (node (lf 139100906021045) (lf 139654889193596) (lf 139100906021045) (lf 139100906021045)) (lf 122610379350227) (lf 9372022478413690945710)) (node (node (lf 88859811120685952352403462) (lf 16912523388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14161600707) (lf 140202833862875) (lf 136904835801273))) (node (node (node (lf 1543675923) (lf 141304224751809) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 116560312827956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 62129454243881)) (node (node (lf 7969822186296669536392) (lf 3391797) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614280873) (lf 131955623329876) (lf 136901614280873) (lf 136901614280873)) (lf 119311307530389) (lf 130307900350669)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244535) (lf 53332555817045) (lf 132507192107185)) (node (node (lf 101716705222823) (lf 704519) (lf 101716705222823) (lf 101716705222823)) (lf 117111478853827) (lf 106390194929471084095537232) (lf 16846119099)))) (node (node (node (node (lf 1122437) (lf 9445872510601273245884) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 13422362641) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 15369789635)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855301943827497320592) (lf 15704342582) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7449747535) (lf 136904835899561)) (node (node (lf 981886983952629915) (lf 3195205) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 102816351084699) (lf 139652607492186) (lf 102816351084699) (lf 102816351084699)) (lf 66526963769431) (lf 62129856929871)) (node (node (lf 15235113123) (lf 1105925) (lf 15235113123) (lf 15235113123)) (lf 1144019321196232862) (lf 121510733455517) (lf 1126034062429536434))) (node (node (node (lf 79791760605864921497911300) (lf 70927023841393) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 119311039013061) (lf 130307497681093)) (node (node (lf 1237015) (lf 3178773) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192783) (lf 131407411962059)) (node (node (lf 14832345237) (lf 3424597) (lf 14832345237) (lf 14832345237)) (node (lf 35738221977629) (lf 136354877866086) (lf 35738221977629) (lf 35738221977629)) (lf 1117015867454554312) (lf 140203773485287)) (node (node (lf 99517413531813) (lf 14228168788) (lf 99517413531813) (lf 99517413531813)) (lf 7121298999747529801888) (lf 1826911) (lf 843863))) (node (node (node (lf 1695903) (lf 141304359002361) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 123156577386536) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 131407143526567)) (node (node (lf 84628054252200188107210760) (lf 3408169) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558569) (lf 125357748158536) (lf 35737953558569) (lf 35737953558569)) (lf 14295916739) (lf 59930565189677)) (node (node (lf 8191210140627843104918) (lf 3539297) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 121510733439179) (lf 70926084202577)) (node (node (lf 783718705347707014) (lf 10201653272) (lf 783718705347707014) (lf 783718705347707014)) (lf 1613893) (lf 140202699612367) (lf 1121530463204868280))) (node (node (node (lf 12013707411) (lf 141303956250849) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 125356405981236) (lf 62126769446959) (lf 62126769446959)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 50031738724379) (lf 3522869) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614182553) (lf 14630469718) (lf 136901614182553) (lf 136901614182553)) (lf 119311307415701) (lf 139104396091621)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211743) (lf 51133398294605) (lf 141303419314353)) (node (node (lf 128104984289445) (lf 15301640199) (lf 128104984289445) (lf 128104984289445)) (lf 125908377182403) (lf 106390194929471083827036192) (lf 1711438235534327868))))) (node (node (node (node (node (lf 1335431) (lf 139105067180221) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034107016) (lf 16644104312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7822338331541218279556) (lf 123709890961617)) (node (node (lf 12013756563) (lf 9482770506746634698944) (lf 12013756563) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 138550545711156) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832738507) (lf 128108608659625)) (node (node (lf 102815008792731) (lf 3473723) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371881812010) (lf 16107044950) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 9003002018649834406036) (lf 139104127590605)) (node (node (lf 8265006124671490523280) (lf 3449251) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823216705591) (lf 68725987057749) (lf 9445818463007429755056))) (node (node (node (lf 73735) (lf 141304358756543) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 15033573472) (lf 129204361715875) (lf 129204361715875)) (lf 48933703852101) (lf 15772442819)) (node (node (lf 117108257235091) (lf 3227913) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (lf 14966989007) (lf 8855486620552901755048)) (node (node (lf 2214830101) (lf 3424585) (lf 2214830101) (lf 2214830101)) (node (lf 9224218816401005428890) (lf 136354475212896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 53332287332377) (lf 69826438324327)) (node (node (lf 55528894275619) (lf 10201636888) (lf 55528894275619) (lf 55528894275619)) (lf 96718788228420168508112928) (lf 123709890928797) (lf 16980549861))) (node (node (node (lf 9887797121271134814212) (lf 70927023743041) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 131951596797976) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443769540) (lf 9003074085041039229092)) (node (node (lf 47832447000599) (lf 3277079) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 125357211287616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 101553310987325458780586000) (lf 9224444023324234498218)) (node (node (lf 6375858207) (lf 3359067) (lf 6375858207) (lf 6375858207)) (node (lf 68723570810909) (lf 138554169589866) (lf 68723570810909) (lf 68723570810909)) (lf 52233044189211) (lf 140203773452495)) (node (node (lf 8412526037914533249156) (lf 15033475168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9445602263833815416992) (lf 53332690001999) (lf 141303956283609))) (node (node (node (lf 401425) (lf 141304358969569) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 136350717116456) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 101715094446217) (lf 3162411) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 139651399532616) (lf 35737953542169) (lf 35737953542169)) (lf 1744981) (lf 68726792429645)) (node (node (lf 35736342732825) (lf 3506533) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 9224371956933029675210) (lf 111225344864161882050265136)) (node (node (lf 31339370061861) (lf 1105974) (lf 31339370061861) (lf 31339370061861)) (lf 46734412161093) (lf 1144037465621381278) (lf 16980599003)))) (node (node (node (node (lf 1597603) (lf 139104664395965) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 10201735192) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172896167501956) (lf 8302034753247350751392)) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783081) (lf 13422362678) (lf 106114751783081) (lf 106114751783081)) (lf 15906513101) (lf 136904835915977)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (lf 12617996333166656798742) (lf 8855504637150434525356)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 140200686117023) (lf 105180088500219139439820828) (lf 2007219))) (node (node (node (lf 1122439) (lf 1153061709118554334) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 98966247473176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 99135754527527676485877768) (lf 59930162274341)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363464596172608667668) (lf 123157785346106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 1630363545496281130)) (node (node (lf 10537361557) (lf 3162443) (lf 10537361557) (lf 10537361557)) (node (lf 35738222026797) (lf 128658162139236) (lf 35738222026797) (lf 35738222026797)) (lf 123709622493337) (lf 140203907735787)) (node (node (lf 55528894341157) (lf 12080685108) (lf 55528894341157) (lf 55528894341157)) (lf 106115691389105) (lf 139103053717661) (lf 16443547829))) (node (node (node (lf 918828892453732484) (lf 70926889590849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 11274731560) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769480) (lf 9003074085041038983332)) (node (node (lf 87421443301523) (lf 3522841) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228325431) (lf 136352327729216) (lf 4228325431) (lf 4228325431)) (lf 132505178579145) (lf 9224444022773874507946)) (node (node (lf 14966595743) (lf 3318163) (lf 14966595743) (lf 14966595743)) (node (lf 139101174472891) (lf 139654083887216) (lf 139101174472891) (lf 139101174472891)) (lf 1558297154291458074) (lf 8855513644349823500462)) (node (node (lf 56627600613411) (lf 16107217008) (lf 56627600613411) (lf 56627600613411)) (lf 13624713411) (lf 69825364451415) (lf 141303956185305))) (node (node (node (lf 1450129) (lf 141304358772929) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 57731273498697)) (node (node (lf 6789122479188201341064) (lf 3457325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (lf 1531274456545656852) (lf 132507057873101)) (node (node (lf 87045020344130017658339344) (lf 3391851) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9298023808194401632412) (lf 9224362949183415074970) (lf 132507192107241)) (node (node (lf 89464347826477860678582280) (lf 13422362631) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 97926090784102505085681668) (lf 53332689952801) (lf 17114816699)))) (node (node (node (node (lf 172037) (lf 9445872513900345000124) (lf 172037) (lf 172037)) (node (lf 10994520702001000833058) (lf 442385) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 46732801122323) (lf 3326211) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607913) (lf 15033172022) (lf 132504104607913) (lf 132504104607913)) (lf 8707854109071898132676) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 3522881) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (lf 66526426882133) (lf 1957999)) (node (node (lf 12013854883) (lf 3506557) (lf 12013854883) (lf 12013854883)) (lf 1144019871287689390) (lf 123709890977949) (lf 1859795))) (node (node (node (lf 1122313) (lf 1148555359906676926) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 109961363914776) (lf 3288703019) (lf 3288703019)) (lf 110514274869385) (lf 1603338648727093284)) (node (node (lf 7822122132367603810436) (lf 3244303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 131953878499386) (lf 101716973740197) (lf 101716973740197)) (lf 8781650092566125297862) (lf 131407546245291)) (node (node (lf 12684894365) (lf 3244369) (lf 12684894365) (lf 12684894365)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (lf 136904298930377) (lf 132507192058031)) (node (node (lf 99517413499043) (lf 12885991488) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744801) (lf 9298167940976811278492) (lf 1040487))) (node (node (node (lf 1433735) (lf 70926621089889) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 131407277777063)) (node (node (lf 1253401) (lf 3277089) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 13422477384) (lf 31339772813353) (lf 31339772813353)) (lf 8855446076609906966672) (lf 62129722712109)) (node (node (lf 12819095703) (lf 3473761) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 122610379350219) (lf 1974385)) (node (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (lf 14161633475) (lf 123710025195679) (lf 1153058410180968664))) (node (node (node (lf 1812111379) (lf 141304224686305) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 12080300084) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 62129454227529)) (node (node (lf 7969822190145161576584) (lf 3424565) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614280857) (lf 136353669906516) (lf 136901614280857) (lf 136901614280857)) (lf 121510330785941) (lf 130307900350637)) (node (node (lf 123708011454623) (lf 3375473) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244527) (lf 53332555817037) (lf 141303419363561)) (node (node (lf 101716168335497) (lf 1106006) (lf 101716168335497) (lf 101716168335497)) (lf 125907571876035) (lf 106389051217826615441096736) (lf 2072701)))) (node (node (node (node (lf 1220741) (lf 2089087) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 704529) (lf 102815948431523) (lf 102815948431523)) (lf 127007486173379) (lf 15369789603)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497287824) (lf 16107044918) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6375989319) (lf 128108474212521)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 125359358771296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 53332287348761) (lf 62129856929839)) (node (node (lf 8338730055520019054755) (lf 1089543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 139103053766861) (lf 16980582645))) (node (node (node (lf 110512261243017) (lf 70927023841377) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307651620) (lf 123155503644696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 30238247673875) (lf 3227925) (lf 30238247673875) (lf 30238247673875)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 53331750395977) (lf 131407411962027)) (node (node (lf 14832607389) (lf 3473749) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311925) (lf 138553901154406) (lf 68723839311925) (lf 68723839311925)) (lf 1008925627771322520) (lf 131407411994831)) (node (node (lf 125906229469349) (lf 704517) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545776) (lf 53332690034775) (lf 843831))) (node (node (node (lf 1695919) (lf 141304359002353) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 125355600674856) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 84628054252200188107194376) (lf 3424553) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953558553) (lf 126457259802696) (lf 35737953558553) (lf 35737953558553)) (lf 14295916691) (lf 68727060930661)) (node (node (lf 1318945) (lf 3375461) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 121510733373595) (lf 70926084202545)) (node (node (lf 1035920284480454790) (lf 11275395112) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 46734143692867) (lf 140202699612319) (lf 1153058409375531192))) (node (node (node (lf 14161191059) (lf 141303956250817) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605737) (lf 126455917625396) (lf 35737416605737) (lf 35737416605737)) (lf 6241755205) (lf 108807751488355205487591464)) (node (node (lf 50031738740763) (lf 3408183) (lf 50031738740763) (lf 50031738740763)) (node (lf 864792845361676440) (lf 15033172054) (lf 864792845361676440) (lf 864792845361676440)) (lf 134705007206597) (lf 132507057823949)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956087) (lf 68725718605909) (lf 9445818464107210014928)) (node (node (lf 6789194545579406164104) (lf 15301927012) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 106390194929469984315408416) (lf 14020102025498287898684))))) (node (node (node (node (node (lf 1597575) (lf 141304224653533) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 16912539772) (lf 1400875) (lf 1400875)) (lf 8412634141899923931268) (lf 123709622460577)) (node (node (lf 14161240211) (lf 9482770504547611443392) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 139650057355316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906480331) (lf 136905372803303)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371881811994) (lf 16643981398) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 9002984002601856041108) (lf 139104127590573)) (node (node (lf 2617548835) (lf 3187075) (lf 2617548835) (lf 2617548835)) (lf 96114251527134608588390430) (lf 53332555767837) (lf 2056437))) (node (node (node (lf 188423) (lf 140204578824415) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 16912449553) (lf 129205167055019) (lf 129205167055019)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 117108525670547) (lf 3178765) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 109963645616186) (lf 12550824083) (lf 12550824083)) (lf 16040730831) (lf 1925227)) (node (node (lf 6241624093) (lf 3457353) (lf 6241624093) (lf 6241624093)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 48933972287513) (lf 69826438324303)) (node (node (lf 29140078370853) (lf 11274616837) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421881) (lf 139103322218701) (lf 16980549845))) (node (node (node (lf 1417373) (lf 70927023611969) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 7969930299079227113608) (lf 8707908163813707907236)) (node (node (lf 84022336846697872777953286) (lf 3408153) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 126456722931776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 101553901283135817486237712) (lf 8781713157805590528170)) (node (node (lf 10805829787) (lf 3391835) (lf 10805829787) (lf 10805829787)) (node (lf 106115557187765) (lf 139653681234026) (lf 106115557187765) (lf 106115557187765)) (lf 51133398212635) (lf 140203773452463)) (node (node (lf 8412526040113556504708) (lf 15301910628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 69825498701911) (lf 141303956283577))) (node (node (node (lf 663569) (lf 141304358969537) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 138549740404776) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 1071983720075411622)) (node (node (lf 119307280490633) (lf 3195179) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339638497305) (lf 14227783764) (lf 31339638497305) (lf 31339638497305)) (lf 1531274456747122756) (lf 68726792429613)) (node (node (lf 53328528777241) (lf 3539301) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 8191345281055680184474) (lf 111225898279995991998988336)) (node (node (lf 57727649128485) (lf 12483354682) (lf 57727649128485) (lf 57727649128485)) (lf 55530505183301) (lf 1843297) (lf 16980598971)))) (node (node (node (node (lf 873787397950718084) (lf 139104127525053) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 32438747488291) (lf 11274616849) (lf 32438747488291) (lf 32438747488291)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 29138736029715) (lf 3195139) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849705) (lf 14227767350) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648939) (lf 125358956118106) (lf 103916399648939) (lf 103916399648939)) (lf 1777753) (lf 9298240007368015970476)) (node (node (lf 12013838499) (lf 3416479) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 123709890978005) (lf 2056419))) (node (node (node (lf 1237127) (lf 1153061709118554302) (lf 1237127) (lf 1237127)) (node (lf 1053944579064430763) (lf 10200989720) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 99135754527527676485861384) (lf 1603340847951945796)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387141674337476644) (lf 125356808634426) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 12684861595) (lf 3195211) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311931) (lf 131956697071716) (lf 68723839311931) (lf 68723839311931)) (lf 136903762026697) (lf 132507192090799)) (node (node (lf 88255274378863047984037892) (lf 442373) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691389089) (lf 9298167940976811344076) (lf 16443416757))) (node (node (node (lf 647199) (lf 70926889525345) (lf 647199) (lf 647199)) (node (lf 15906218149) (lf 102265856147496) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 83573018345606) (lf 3162395) (lf 83573018345606) (lf 83573018345606)) (node (lf 11437260579666835849238) (lf 138551351017536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 132506252353741) (lf 1941613)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (node (lf 103916399665325) (lf 138555109113976) (lf 103916399665325) (lf 103916399665325)) (lf 1558296054712582170) (lf 9372026984762365821102)) (node (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (lf 15235326147) (lf 52232909938719) (lf 141303956185273))) (node (node (node (lf 1712273) (lf 141304224751857) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 105565196386356) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136902151184565) (lf 126458065109076) (lf 136902151184565) (lf 136902151184565)) (lf 12544200349672429617172) (lf 132507057873069)) (node (node (lf 87046200935750735069642768) (lf 3441003) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808193998979228) (lf 9224371956382669815962) (lf 141303419363565)) (node (node (lf 89464347826477860678565896) (lf 13422878792) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97926681079912863791333380) (lf 70925010313297) (lf 16846250203)))) (node (node (node (node (lf 303109) (lf 9445872513899808129212) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 1187894) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 15504023779)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 7084346957107568115856) (lf 15301640246) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1695823) (lf 132506789388457)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (lf 48934106603545) (lf 62129856929895)) (node (node (lf 15235080355) (lf 3539325) (lf 15235080355) (lf 15235080355)) (lf 1144019871287689374) (lf 121510733455565) (lf 1859763))) (node (node (node (lf 40134926082057) (lf 2105473) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251173) (lf 116558433779736) (lf 3020251173) (lf 3020251173)) (lf 119311039013063) (lf 1603340847750348836)) (node (node (lf 7822230220957683957892) (lf 3260687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 138550948364346) (lf 101716973740181) (lf 101716973740181)) (lf 1712209) (lf 130307900334251)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (node (lf 68723570860061) (lf 128658296356966) (lf 68723570860061) (lf 68723570860061)) (lf 136904298930329) (lf 140203907735759)) (node (node (lf 125905692565667) (lf 13422362629) (lf 125905692565667) (lf 125905692565667)) (lf 106115557171377) (lf 9298154428528259072156) (lf 1040471))) (node (node (node (lf 1695879) (lf 70926621089857) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 11274993704) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 128108608413863)) (node (node (lf 84628054252200188107210772) (lf 3178789) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772813337) (lf 119860189937736) (lf 31339772813337) (lf 31339772813337)) (lf 8855446076609772716176) (lf 68726792478821)) (node (node (lf 14966579351) (lf 3490145) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 138003676373211) (lf 62129856946225)) (node (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 15235375299) (lf 140202833862863) (lf 1153058410180968632))) (node (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 119858847760436) (lf 35737416622121) (lf 35737416622121)) (lf 6241755211) (lf 62129454227497)) (node (node (lf 7969822190145161560200) (lf 3473717) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136902151184553) (lf 138552693194836) (lf 136902151184553) (lf 136902151184553)) (lf 121510599237829) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 3408241) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 68725987057755) (lf 132507192074449)) (node (node (lf 128105521160359) (lf 15033171975) (lf 128105521160359) (lf 128105521160359)) (lf 117111747289283) (lf 106390194929471084095537184) (lf 1711438235534458972)))) (node (node (node (node (lf 1351813) (lf 141304358985919) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 1187926) (lf 129204227498147) (lf 129204227498147)) (lf 927851487757353094) (lf 15772475619)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 16643981366) (lf 12550840499) (lf 12550840499)) (lf 7449862223) (lf 136905372803273)) (node (node (lf 2214830107) (lf 3211591) (lf 2214830107) (lf 2214830107)) (node (lf 9224227824150620029098) (lf 126458870415456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 48934106505241) (lf 69826572574823)) (node (node (lf 1351717) (lf 1187845) (lf 1351717) (lf 1351717)) (lf 96718788228421268288241712) (lf 139103053766813) (lf 16712114405))) (node (node (node (lf 6198790635083801870468) (lf 70927023841345) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 134705812644037)) (node (node (lf 47830433718291) (lf 3277077) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702859460773) (lf 12885606464) (lf 134702859460773) (lf 134702859460773)) (lf 62127843418185) (lf 131407411765419)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311917) (lf 139653412798566) (lf 68723839311917) (lf 68723839311917)) (lf 1117012018828214424) (lf 131407411994799)) (node (node (lf 125906229502117) (lf 1089622) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 53332690034767) (lf 712759))) (node (node (node (lf 927837191354318982) (lf 141304359002337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 126455112319016) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 1071984270166999238)) (node (node (lf 101715094462601) (lf 3457321) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772715033) (lf 128656283091016) (lf 31339772715033) (lf 31339772715033)) (lf 14698569923) (lf 62129722662957)) (node (node (lf 35736342749209) (lf 3391845) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 122610245066955) (lf 62129856716849)) (node (node (lf 1035923583082487942) (lf 12080021511) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55530236715075) (lf 1144037465621479630) (lf 9445854496202495295672))) (node (node (node (lf 10403111059) (lf 141303956119745) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 128654940913716) (lf 62125695672361) (lf 62125695672361)) (lf 7315497029) (lf 132506789404901)) (node (node (lf 50031738707987) (lf 3424567) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 15301640278) (lf 1531963) (lf 1531963)) (lf 121510330671253) (lf 132507057823917)) (node (node (lf 8264866511433774596240) (lf 3506545) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956079) (lf 68725718605901) (lf 9445818464107210014896)) (node (node (lf 8560081976655523119240) (lf 15436144742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840344261) (lf 123710025212065) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p1866827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25cc462496389ce258c31a4d0190b6333a67fc9910ffd33f636b87f699f70a0c3b54cf98cd618ba67bc867072533d636e83e919e71fdc60384e69277261449d4cf18e7620b244bc761112e25da677c9630c5d33b642786750fee2d643184961930a2582464c985119133ae43387d899d321f45fe4ce785fa1f6a672c1910c5124964c2892499c71b041934ce1810a045a66fc16b0bf9217642e8731199d3376154879a99b73334488421384261ab2650c519194133660ea866099af186466ac7f10f35334e340866099a30cf43fd4ccf8fc220b2666c97d12f510a6261842899970a7c3cd4bcb8c2e06f43428648927f24fc5e582b089c7002400684e2916b22d4028495792b2255a664c6d30fed331e0058115190d3316368863099872e4c3564b758f3211b45ba831b0add263619a87fa912f225c4c687f699831fec0d58cbf932e23ec1574cbd8ea21b0a65dc29f064132e605780f6996f17dc3fd8cb597ca2542659c0f90a9932c619486cf102532be0458cae913b22744ab4caf87b6141a64dcc9b0f3532b60d586308d7b1af41934cab8d021d425dacbb500a132a62928ca782d617da652c09b0565328e2908ca1898617ca47fc98511fd327e0d582af17862eba64ec61f0d85227663d889d12fd326e004800b0c51326614181ec992f0d4c1c94c9585061d8a649c84f0fed32461f484e6991f138408b4c8d85e61f5a645c1610bf532263f285931029305e0b58c16990f11c42b74c858fc2217440849158fc2204244fc89f1229320e2c284e9180e1ffa640c7ed105d31fe261884f0ed52d665ac896098fb130c3b04c7b90b2130c3b5441187ce18ba1efc3df082210aa63cc6d70ffd31de2b883db0a1131d636b87f88db31b641f5862e98e71a1c43787d698e30ca41614c6f90b620425e0cbc11191287e50b87bf143d223e4c4888e916722cc0284b6f808a2dbc46c4c6d812e0ac2635c09b09d531a619583a0914f229c0224c678ff622664c8889911ea0ac2632c09b09d1318e1f4862e98c30fa433a809b111b2f44317488b911a222a62fc99517aa13a262ec09b0561316e36b8c5987d2315e3178c5592c6139a109c20d042615342a580fb01fe115c2298b7298a72f0c3184c51813606ac17382b2925b261c496436b879a120c205436986d6011c1b44c4f89b215a25ecc36117b1313624684890c85312e39a8c4983b21982622cc45188f169c3828810988b2fb440888130b522f62621c82d10620e345c84711892601342d487109883123c2024c3f891e102a619cc33187e294c33b8ada987f19ec33a8a5c987b1cd43c14c3398662cba61dc6170c9130e61b08814986f2044409835f16f530d6173803701b930ce570867914c52dee2cf8b7a9863106c32f4c2f8f2a141a4cfc99f13361d1c3a2805e985b1cc432f4c2b8d121982493c97d124d30a63678642984f09340264c258f460bd43eb4c238e5a2e3a610c9bd0f7e26ba4a1c9851285307e17a87a30fb1307614181ee89df006400a84ee98370a7c1a382c298330cd41834c17898617ea60ac7970d89304e5fb842e927324e44c78950980b30144de4c11822a0c9a37ec6fd0099303e1ae881491c7227c47148dd930a2372606cc090ff5302e200864297eb1c045fa4c0996b223d2603cb591275301606289ae980712c43c14c018e8a20b25ffc26d00bd2ff634387d497f723cc4864bf98f460bbc3ec48f3931e23ca5fbc92312bf263c4af4bf58e060132465c9591195233e4c388ce97e71a8c5e24bf18806013246fc32f0ff5226e44d88de97df11ac2b74bed8e0e01325f5c68f17d30bdc3eb44ef8b0a13ba5f3c731105d2f964c7898c97c7225c4c687fa97c321fc3ea4bdf85de1f5a5b3c7ed07122d9a5eec7e50ad123ee44f88fa97b70bdc14a820297b30d7c0264bd7931e23cc1594bd5913a24fa5e9c8730fb12f46275896392c625f449e4bcf85662f3649f8bcb92b223e25e4c923178f263c49c4bc58f460bcc3ed4bc396fe23da5e0c98512f124062bb87fa914322844804bbf90c22042470c92911c12ef634087d4925322744944bbb8de21f8c4094bb98a5e1f525dbc2ef10fa1f5a5dac8b51243260c49048e990f61f52468c8d112e623a25d9c335055d2ec6247804c975f0fa431a4bad90ca14dc3ec4b89890a2e225d5c25704292ea61e4847508b20fbc496898712312e9e324864509221bfc0264ba58c9219142488404972312c45c84ba38e8e12c402f4ba184521b325cfc6d10d592e760ea868f0cc52e6e39586cc97331e8c3cd4b978dae1aaa5cac6d7171a1aac5c9c98b12d726644b54b9184e2017a5c7c86310592e3619e883f0ff12e2e38b8b1e9713121c4084b878f320c442b44b8584320c8a5c1c73710ba20b25aecb5d00012e0608a856896ff226c4b14b7d8c3e1e6a5b8c001035a2dc25bdc59d00992de61ab8b6c96ef1b143668251090e0132459c8b311530114448c8911151222e445800096eb189423686ca96e700045b8c04511162dbe4c388a696db1be437b804c96d711ac2ed856496d31e9c40c4b67853e0d1c1904b658dba2d8e19e87f896c30fa456c4b5f88ce0f625aec051111e26244594b5b916601425acc89913212d5e1e783cd0d852d560ea86628a4706c4163451b815e141a28acb550a2a2b9c28d8aea8a2b148c28a8afc96ab2bd458385111649) (ReplayFast.packedGroup 6 0x1fe24f2c049022d278601980310ccd277636189b30e2526a60c689a893b706ac5d949d98aaa166c4d9804c93af02a44e9c2c7058a09340e149cf89b211b42328555080e14024e6c7a10a5e272e34687da93930b8c4e3c1ab055d27161b982db073d26ee23683d893731e8429789b58d321f6a4d9c6c3048a1b324d6c16b05d60e924d4c241038126963378d0893431444641499d90f231124cdc7f3198d26664288b64801f2734007498f937e27624c4c9bb1335261e4da8998930726c44c7497d93a626224b9c9c5130d25664e78982929b275c4be4949939625ca4a3c9b912b125164d6894c925f26944a449179392251a485c9c71289241e4d4892e80db26cc48b402d9342242a00dc01b0059008e4ce802280230044483401f803e30fa02fc25f00d9010e00d8042807f006c01f40418036010201cc061007100ee030803a8073009401c403b804a00ea003c00700bd0016002805e8007000c02f400f9406003a4ecc9f5001d266e4f8800e933327ac007498f93ca003a4c4ca07001d261e4fc800e93072814007497d9416003a4b9ca01001d25664f7800e929b2784007494993b6003a4a3c9ff001d25164fe800e925f2774007491793ce003a485c9d9001d015602a800e80a7014c00740338066003a018c031001d00b6016800e8047008c00749079336003a02bc057001d00be017800e8003242c0004051929a0142455c973115522564b988949127260c44948c39306230a45ec983117922964c188a49207262449748e79312239a472c98711c923664c388d89183261c46048ed931e251a469c98f120523364cc89449173245c48348b7922e2332094c959025122b64ac8948847b25f4476823c8253234c094405191720142455c8b700a101164558044912b22b40224001912a0002449c89300012e8631387f117411bfe3f886fe993f19e464f4ced8dba33b262cc66d18b1021e0428086998f13846634c438066310a60ac7f1182919c642786709a9f18646b64b758fde2dd268bc2fb1ab5303e3d48c0e9a270bec6a74d0b8f3e342a625c7a31a2531063118c4a974700cc5d140c9804e03225cdc61f17350a1e032828682db018c0b6416f80c605ba050c015014106be00b81ae8197009c06541d1805207420e9c02903a5105e015841687df00641f74ba980322ea21f6c01907d9131603384c497071f845c14b6b8fde2daa5cec623173900e60098038898f019c263403b802600ea04fc015013d2e1e3c98b8696fb1fa45be4c3f84823552611c8731ab92f2e1778d5080db01b46c6406f80de345a5d5c7e91845135e3d68bca8043008462044d5804230fa20fc033083d10860198420881300842044043805a010a269c06f09ad134603784d0853b01bc26a40b380de134a00ec01d016502d600e80b4816f007405b429980da0a6214bc06d052d05f6036829c80d701ac0be418380d6060a01fc02d007d06160358184808300b40204235846a2eaa0bfc06b02fd2e460198b9081a300bc06840cf805e033a0efc03103bd076e01881da81a700bc06944058042101205cc01d01710a6e036829a8393007c0e4418180d606020eec03103b9078601881e08817008420544078042101a206c0210819071e00f81c68387007c0e141c5803e07120e0c01f0381350e0358d429aaf00746ab4d038906340a1b5c02106d5351e34d8d469b1f06c40dd822c9b1b08fc14d4d8b82d60b941d04d89827a16e46c3c04b06dd361623585649b0711ac3654d8182f618526bfc4b3094a1e0a6bec77f094e1e126bdc78b0ac935763f3879d1ab935e6235861f0e7a1b0a6bbc46b096935d61e5866292e325f44b84d738396103c3314d71951e1ef45774be98f0e2fa24c2c2f71a8123d64c288f492db263c4b64d6f82560efa6b6c6f30d86120c32146ed8dda1bbc0264d6b84420c7a6b4c7a9102522c645880509acf09141164345812e0d1415848af808a25344574d658da61fe26b1c57715d1181e303878492f725ec4be895499370ca469f489199361d82447c88f00010a161428045112223c260acc15063d35865478d5f8f7e2b9a622c7a51889246e4c4891a9abb0d344094d5b8d46356629c87dc9aaf01e409680b69aab06340e34d53832a064c18f4d518f46306a6a7c03d0a7203d26a6c5770fed352e3df8a8e8c9b090418f46478c8e1e243264d4984520c7a6a3c79f0fb535163698af09a87051c095817e9a831e7c34d87d69a7f1d8c64dc7f90e172f944bb46ff864e0c7c0978b768dfb1bfc37e47098e12012c3854087810e326a69ec7ef0d8934ee33b8c949a7334d43dc8d378f7e2c2a69aca911a671edc5514d3195121efc5554d2f8f621ecc5484d2d967e1edc5804d2b8092011c3864d2989b2166440a8c4f072f1594128812f171201321cac39700b20e52693c5ad0b560132692c5a70b520132691c04900960d9a690c8630fa919c626187170ce21b4c3b04d1f8a22139a68ec2c7058604e405a4d1b8fd61fcc55c4d1995660cbc5644ba5974a00843244d17891a134268ac85319a1325e1ae8c969a271a846464c578a42315a5ffc03117fd344639c8d0f871e20ba147c28f0e721e0a686c5211921342e349864c9a1306ac6828cac87ab15a42b583d508e1341e097856c9163261c4584d0597860aba681c3cd08e1231600e80210a11031e02880c7116e)) (q (ReplayFast.packedGroup 6 0xfb2512ca25000a000c4b94e978f161e1c2b4856f027a12140264b71834a2dc224ec3430dce1fe2015c02b1152127274ac3350afa385a60dc2ed18353a4e3a288349d2318843118948893b1274747c14516b5023e04782b097e31414283813d17e1365e3c987971b2d00be0028007005d3a3639586609d17067c5d94e8987b61402030c06700c210bc50d4e8785261e02742c87f1b7d3a0e3d0879f15d93a0636e87609cff262c466854a917322e44cb4c5d85ca317273ec79d10e2168c28586150c1e129424487d5087a02ca73dc25106cd39e621983cb080d39de26c858f0a09331633b8cc49ceb16a440a4cc5835633125f6c70517d939ce4bb87609a0f1f8c6834e718da218ba6e2c6870fb512f62948dc482c3130c2948df9097a17ec2c581609cdf09fc3b54e6d8dc61fe2735ccb50fed39a620087ab0c85399e175816b074539961e68483080d398e71a850892971a0c4a54e61996a17f272fce2b131930be3cf852f0d321004617864889830f6c61d447f898211fc3b04e5d8f2a1422064c073019122ae3d384d90b3214120b7c8ab02dd396e04580f2936b14e44da4e598986294a72bc79f0c8a192c34c84049cab30244c64e5385ce3172728c50f0fb5393e4c68e4d996a17ca725c577131936a60338da89c930b9470649b58f3e26d24e5c5391395253e466894e9c8f0b9c63683311151374e1958dd282c305844594e4589460a72721c52f1c51235646a85649c83192c4d486ca9c7715e471d437786ee38fe1958d8a9c7b189c3cd4e3b81f6153223bc54d08ee154271cc037085538de71a856c91ab054c2b6416d82da22ae45588d49c6b04b403c801c9c6704b42844df391a624326e2c037085a37cc2174025805600946e289ec98db0ccc6364e31840e34f26b1c32f02d60e82509ca130006001c0028944981716146b1494b8c2e302a2c6c58d112a252a717c005120d38b600289589c5726544ab85f6897b162425e44b9897217ea602c5331471004e00a8013180a0362714c7ab08021402713c1a116e5389604a84e89c470ca440a4e218fca2054409870716f530d65918719164117c647c88cb17aa23dc493809b0a4a00dc1f48c91186a17c42174e1f87b6192270ec6190c89386e0c9822a9c1b0cac7064e138a72384a70ccad106e62a8a70bc93f09d130de3f28c3691a31444274463387d218ca10bcb050e322c0a081c10311a2085a70ac2f9145d384e34c87d498731f942cf8c3886630cc4708c1a7055d079e3b081e70ecd383e29c8dc29c1b026c6c58bfb0561382e313821f1a7938261998e07813a0ac2702c007000600c2701c037085d380630b867f0c8934a60d58632872f1f9440a8811072e15a2683cb6d102523163ce87e50b322054408825109b223146948d070de21c14026812f027215b42848dff8956340a683c79d0fca166440a881104a213644628d291a0e04e40268b890ada01e46aa4d0784a213643ce8599118a1f9428285090a5e1244203804d079a341a5ddc7a5177537f65e182b2979f026c5e78df69bf72b143408ac69bf3130c29485f29bef14946324df5813628aa6dcc7a71b7137ce1e384169be3130c38c8760995f257c4798635195e0aca0e7c1cf039a2d7225ec4bd0be537be3248643049e07026f6cc4d09a137ae141839e83a707bc0f6818703a537a614189ac9bcf2d042618ade9bcb005400b82b29bc71a043498dd109862ce26f0c93909cd377e1ed819f1875377609e85b09bb7076c6ecc00d03162e926ebcdd715d6144c56c4dd78a2214645694dd58d2619126e9c28305c60e7a6e8c6810d322b723efc2f90fbd373e258841e9b9b1efc54e4dcb8c2e1a0432f4dc989b60fec1ec4dbb8c2e190a196c6870fad09f60d4832d04fa08346dd4dc781fe2dca6dfc7a10a6636fa45ec8bd00893716261842c9b871a343ea4dc180ce018c2fd4db98fc636e42d685ab16da2f64409491d963a2bfc2de8b0e80030fbc000891c9b7f0be43ec4213919a25ac1094dbd966a1edc57f4dbb8db608f26dcc7e3102220541b08b6c9b6f2e241ec8491091e20426daca770b7a29d2174caeb15d216f457342e196061cec58042d985b20b841748a6a85b3292c16c8a4c9b670cac4e445cd9b6636d458685cd15f936d62e085c715f536ce5948b0b0b7a2c6a10dc21b0d9136c625284af089936be1b9832f073d36b65288677159536ae11486fe9b53130425d88b29b4f25643d989829b4b2a6c36b8a969b472ca42bb8b1a9b4305340bf4d9f8806192a6cec26b04de06726cdc1d90ccd366602e84ab1b2f1b344d9822a9b2b1a2432f4d9382ae03426c8cb210aee2c4a6c6c7b91adb1ed454c438586ee0e145454d519aa235765a386d71669356e38b86aa9aab054c08b4d518c5e2cd2684c6d70c5d331e317890a93ff27fc5a086d7165d320e26180370859311659f87bd154530fe02c85e48bc7189c150879a8bbf178c02d85de9717015c02985e496cb136c312879a9417055c0694a078c42197a502cb8b164101a616282cb0542070a021c0690085280e5008a4d05ba28aa500c2eb05b628ba4ffc6d30dba2cb24fecb1d0aee2c3a4fcca9713b629aa4fac9f10b6a14024f8c507027614024f7c2a309ba1e6a4ecca1f0b2e27624eec3cd07ee27724ebc7af00120a8c4eb49eb931a1fdc36e8a7a93cf0cd436e89db1812) (q (ReplayFast.packedGroup 6 0xb942e24fdd8dae31d43188329033e0b0a7edc18b03853f662a186aa93bb0fec4ee4fd78ea234f25d8c27b17613f5634087d69fa7138408a87f30ad1307633d803705d63072614c7f707b630a27e8c32f0ff13f3e05a82c89f9b126424f87609f9711b42b24fc984561b327e3c2830749206e1f486751119205e40d8787102d3f1608a83249f871b5c3184fc1867a0ac27d7c6dd1f5e18ba7dfc5851f7b1b4c6794fbb9e4a0e827dcc58519913ede1e7840a98c719d46314fb5822a15b27d9c6710b0a25dc5f28cc89f63130c1f487611d3218ba62cc5850a4231627d7cb7f13261fda7d6c3cf080d3eae1e78f5e9f53354c0ed4fa7810602043cd4fa5867a3c0203bc0f701ea01dc0694fa38f5e02bc2824c538cf206ac6298db29e7b1fa479e4fa18da21aaa7cfcdf306093e763f882290d953e5616382c302723e527cdc29f05863e661a7835100993e5e3d682a10c3a0b1c16186450c9204e42488f9584a201327c9c68f17893e4617982f5007d319628b8c649f1f09c41cd805b0e9d3e364288d3e98c71b446314f8b89c2137c4c14f89892604f40264f87909e279a7c2c5650ace1fcc0a3812b022d3e0e7bf87e70b5234945fa8f8186aa204a7bfc7e7102a20441ab8bf49efb1f8c5b6836510291b960eb866088231b942084f7b865a2a627bcc38d00b2278c50a89af105e20c438a85bb0bba054c2ec8a911a5e2a4c54a87bb153e15dc54c873b0e622a6c54e86d3109e1fdc4c9898b132a25c410989570d5a2a246508207151a0c9c34687970f1a0a941538f711306076c20c86629eef0e344184f7590c21f847b9c747071620ba7b8c86717d5285e50b80050006001c4c142cb90ee0a543c242c185961e341604f6f815e1ebc1624eb989b23ae46274a0d941a00140038003125d3db60b485870bed3dae3df8f669ed329f43de8a6a9ecf1ef45804f6587d222325d8c281116526c64d88bb09d5326c47544ead93623ab274bc9b11d2d3abe4d88eae805f26c40174bed93622fb237ac9b10de9341e4d88d069b7326c46dc4c279362309a5f8c9b117e10ee64d883b8872f26c41cb4e219362388261bc9b1186d38164d88e049b5726c46d54055936201524ecc9b113b1014e4d8805280af26c402b4031936200c2019c9b1006527864d889e09a4f26c469346fd93621bf2692c9b11a491bfe4d886fe8ddb26c43764d1d93623472388c9b10e212fd64d88bf4933b26c44ce4bd993622f625bdc9b116f52e9e4d88ba696ef26c45bb4b6d93622db25bcc9b116f13d8e48c83ee9ec304f409883229ebf12442034f5d8a6203ba7adc48308dd3d66124829a971726c45c54f57825e045a7aac23104a53d4e36e86309ea3090411543af8f520d741d78137026620547a7c79305893d3609b817e9e9704c408c4e8f89323a3a7a4c61f0e76199a7a3c2c505920bcc0e14f45929a1ee44c1491590be24527a1c33d10012dc61f583e316e12dce0d481a316e5035e06280d69e8314d46e14bd181362f4279fc6a10fb9395672a8bb29ddb1fc430f873f1dd93cf639d882e9e771dc43084f398f4e1e6a5e8c3e917a22eba78ec79d1e393cde337841507d238e279ac32b13493cce0b580d69e631e8429588650fb13cbe2c284e69e5b1e7443987d69e57159425986c29e530a0c19e8d3e9e4f0e7c3fc8f2597ca2432791c86317f93c862b8860a9e3f15f43fd4f1d90de2ff278dc57d09d13c6643d8bfc9c230a0c261876886730ce4708468b8d16198278bc85b06dd3c564868be519a13c4e13883989e23089c1c783269c4f069c7134e078676381a634c2d306e631a2787c68f0fb5171619e809b0b0a149470b44b98b8a12e2786c6a105f924fe04d8517127e3192785c7d90faa1a6c17e4f098fce2052783c8510dba20022f8c09b0be13c160d58cec9e0721f434f87dc975f06ac33c8bae9e0322643fc4e6d83b6199a393c72711610d0e1a18e6c9dff13642844efd85f22eb274ac09b1d293bee1a3831e9df3099414c4ef790c2310a77ac5bd19413bce42f8cce88f711e423d84e69de3174c4184eef8b7a3aca776c2270d893bae0b385fc9dd303cc0a480d29dcf21fc5fc4ee59252244a771c65f1dc3198c39a81da8be306ac2f882b29dbf0804102826105353b7617d87d89d831a1c7604edb8c221f3430649c58506271276cc1ab0cee0a0c4e7890f073d3b5e3df89829dab03dc079814903013b4e2888ed182d6319449c85f69d9f0fa40d589629d9b01741c94ecb8d1a107a764c7bd122d3b1e43389869d8b1e4c761c38910ce20c2760c7bb122d3afe35187da9d7b25dc5f288009d771e4c3cc8181028e3ad42b44eb9895615b275bc15107253ad60a68180937f287c026c04d136326c43df89be9d67216465041ad835a18c237ac6f50de60132758c7af05ea02bc1624eaf86c60d940264bb1902620441b183651761309e40988110c8a04f46134ead86aa0d5c693804d1d5712444084ea9918a166440a881106aa0d5c248804c9d4f0c8412183269d4b1e842854ea399760c941348d669d431eb40de86449d3f06ac4e74e898f2a3a243174e9d8cee1c643178e9b9a763a664af897682cb0d040b283a4939f258431844758fde136473b858f1c6a15a44e7856c8773168c3d08811102a094423a804d091a182c30a83b91cfb05340354475826a04e473e43ed88ea) (ReplayFast.packedGroup 6 0x433e3d2879f169d013650f878d0f0e0c7c1908221021a0132866c41b0cc9432e50f8e050006001c00280330cc943263988c2b0cbe106c5ff50c7943e166c2cb804ca18b02bc3d78135026e3dbc3cc8504a18709340e350c185ca023a85fca1f1d5e204c12782c89c5b287c0038e2ca17b1fbc36150bb8b7620c285cca1f1a4e1c3a85bc7950f12124424985089f2b287c0de87ad1d4219242488f94a16b0a0c0f688dd121e4062859c60f0c26122c0594f99943e3e62858c13d06d942be128824f058142b67928fd0a15702ac1768068a153161467e50a78c42188c48350a5943e1a3422484450a7200fa851ca1f16da1b1279dc76f1e7538be50f80071c5d42863858760a13f04c482d484ba13e21244258b22a13f2c944278b48909b21244268acaa13b1fb41c7831f04d620d284dc7970cc6281c2d2c26f03b5168650f85a10b4a0132115c6cb0d8609ac115406d943e0014001800700d9426636186c90c4e09a41154f7d943e3df44084e29943e100471486430c9227c4249824f00993cfe17b887d1e7d425e25483d108dd42563478660a1271d1c41a505b829e416a848c6d314fd423e33f8660a11b1a0c330508b821a0c9246cc8d911ad422619f8281073d421e0bd8612a10b1cdc4165083a0ea2a0c3d98a6aa103287c3bf877d0526133c6928bd9102d41fe2898cf4819b0334029507d883e197a83dc0b30c15240e39d8fea91cf1a1c83c44598f0e0cde5c782358e623faa049c84f0b0a33f44c98971173e2e5c4c588cd199a26444b089950dae3ebc36c86310ec21d8c1f18189046e12ec12b8da916b6239c481888f046a116407f80931c760cdc2f68128a0f305643c486610cbe12bc5ff507788da107a83ac7a320e741bc53a5071890a11c2837c7bf14d541b628885bd0be541ae55887bd151141a655781ab149d27e64fc8a4ca0cf0b4c1718a4ca0cb05541c950638f161e1c830c56f0aca04c408b505f808e16e282ecab50dba2aba82dc07f022d41665378a6b145a29b482bc2dd06e6358a214c67507d21484214402f943e000c017505595de29f458f8ac70b8a2902605cc0b15d615f4586505384460c7a828d04f0ade1594098848b0b71413e2508481053941361b5856f0aca04c424785b89da314947684f3381360b94799504b82720dba824c743105d411e50f8005000e000c4be50458d9e1b0c4ff503ba07640827f5d0211fd640ea821c03d040541061378e04a07f2a2c2e28a2ea0771ef45484e05943e3812649cc0b192540865808feb8f7e3d4e3dd8a9896e7213c5b945f185ce17c20e7c6d1039d1d2e3358f528db71b6c0d64749943e04b402645b38e9201743a545af8b5e01242d94fb18cea3ec276cc2e31db13ca636e8f8c96e719d47f545f18cf217c200bc01716e53a764288f2896e3005c5b841cf908a3a72014c029039d3cde28b8f369e8f1e8c7a34d6390a6358a0b6c06302d927761e789dca033214480c4f3585c63cd225cc51909710ce6171833886ef211c1bb4d99896636624ecc55713b13eae3d19020976f1e8c5db4f118fe23c42747c0671d1d384e3cf8e129b37188c6cd49ef8f5e27ba688c7ed1a213e763138f9c9af31fbc6bc494b8f56252a5dec79f17790fb61e483ec9b93186c6e44e1b84ce386a31dc63b1f553d460c68f509d23187c74847b18f761efc3d88a989ef3287c0028003000e245a3d8c7a30f421e7c3d8878b0f0e1efc54b8a8f14d640ec38a87450e8e1cec39888231056285c54d8a9d1ef20e440a88a8b1a6226644c8899312c223d44b88c631b662e5c5468a4d08a2345c2b78a2f15260b9428b8e94a0771e8c3df8a6b0f422a3c3cf8a9706e21ec43c38789207640fc1c68391029605640aa8a8b1a6220b45c7833d106e21943e387c5153a2a5436e8e49134228bc04580f0a07f40d45ff838b0cc22a2c347868d067a29345468c9f85c6327a81dc7a10f7e2a3c3cf8a970f621e1c3c4903b153a40fc416883710ca1f0c54a865f0b0a144420d903ca07f1efc54785d7095e176c54a865f18161444427868d207b33d4546503b8f0e1e245c78687095e197a81cca1f000a000c00389868f631efc3d89032986330c481a5037943e1d145d18bff0cc540d650f8003000e00144f0503395421e7454f4bff943e2ffa702c0051c0940c65a9902f8f6e2c22816c5390fb53c261a68f08a057161468f5029867a409e16982ae9aeb35d420246978d2e3a82812c2a50f35408e3d28810977f1f845df50218d262eda6f8c67b1be1407e41e87f6a03b138c3cd4e1f9c3e139a80dc3351e01406619789c4a02f218c69c501590a63d0a808c69b0f56404265fc33d197d2d5620f8b54a0270cd43fc50118a66403e17d87daa01b1fb43cd500b867a284a804c19503b5401e0c581da9fe33fc420f50058d021f6a3efc87d0fbd400e4338dbea003333467d4fff8f3a20427fecf2513893d9633c8f649a0b0b540d58d051a513fee0c681c29ff31ea41a988189fef0cf474f89910ff10a1e1d083a504b20a1a7fac389105d3fce3f08861181d3fc600681da9fdf1b147f6c19303b53fae1f485851f5d3fa63f5882c9fcf0cfc3fc4c2b8e6230aa7f2c7a11d4a141426d84069fc736fc5fc801c9fc3002c00e462d8cf200dc175816b0506130c2fd895312aa23744928ccd03de380c3168c7a9fbf1e842998dc48b8b)))) (q (q (ReplayFast.packedGroup 6 0x16c00487eb0bb6159475c845d095212b408b812d22de45c621f85050f4238b2682cb41156a2cbc5a58a63153a1b5c19a8d04a2df1fac26c800d080e187431f850522ca2cec3e6882ca2cb199c0ca879aa2c700348b1861d0c82459422e8e57080a1a0c59d516d85061c5c8b5c6d31a7d45a607980f5026602da520cb1f15622b1c53e8e3f14812cee6978b3b160d459e5798a8118d629128b2c58d00ba016c1cd91630c8218742c6805d00b6003400487eb0bb645842b281170f3201240238405086610f4341869d096a1d041179152967734bc3dd8b3aa2c7163402e805b001a0024205836b0092045c8b0839aa28b451457651618fd6176c2b5515f8c7e1e6a696cd2d226519c68aa914b1a5a2ca45728b47167e354474c8670a2bb2d3458285c71645456e311879aa2b31a048abcd2d1889455658487bb167934b63da8d2ca2a345445a6883d1645454641d9150a2a7077c0ce5151909e2ca28a7cb4d107e2b2a57acaf5169145365a987b516792bd65a18af51f7e2c928a5cb4d0f6a2ce28a4cb070b8e2c92443c81910220d3444351478b8a28fa2c6c58d1a7145162c28b1c8ef3331452a458d854a1fcc02e800d0bb638b42c6879f0c3a1a6432086810d361e6c0ef84d9033a101418c84830ad5163600685db0b1a38b41c482a50fe600248a28eb909b21e8418c830d021a15943cd845d095a06447d6882d0d461de28a2c00d1c5a10248a1c68d1fd54506428884f158544fe89f9141146e147457551418a22145c51e513f95fa2b9c2928a38a27b439c89dc89f12cd44e657e8ae7160a3efc5814f539ea62a422c6c7f32272117486d858ca2731fcc2b2856b0f160c3440c4855951a2a7454d8a990ce22a5232bc6570339212e4258b4b169e215459351379a5e2d3a845cb630fee2af47e5c585158538b66978a9f0f7e2c1a616c8d9152d163640c8b690c7e102a25fc43b0912101211dcd2f1c59049e3b187610ff21fdc25f8127047616320a7cf99211501fe0a7807f01a51b263c7868718591b1e364878f0d8d351e07b8d47008539d63f784df1f952e062708b80933b21e473a899ca2230014888513589b23ae4681856ca26734bc5a851298e7644a2898c7ad0f360a841518032a25f185c32f86670d0a076a896c57d1f793f360d98ba4921306ec1604387828a3f34028c05112120e1a895c12502d944a63f488349b8f185c342866081f703ec6e3512784da076a892c36b0891448e3118621130538a63d586170d0638a274dccc50da23a6a890ca671907291c5a58c83164d447e19a9013223b22e41834bbf977e20541b08beca23715cc6fb51198a0e27c400e51178d224332779c5d71de53ce63f08f389f4b1b4c7d250cd8e8a4332345c7310d15444e19e83a0a21f443c889492192420112424c849169944561318780a227056425982712223000c003894ca21f12cc0ac8271000944363c1877d04960a5a885c73110d620ca7c6c2831f19442609a806aa20f001c0018005131d032e03980ca92030cbc6b1890d17ca2402882c2030402091c14d51039a3a02d402381c2a2033d7c2844fe9848e0a62304c4a3083d09763d681b9058d046e07980ed0256060408d86091fd107463d58e28830f061c12e823703a1200e59587bb15fd1ca6249880310e61ca41e083bd026e0be44df824506460c7c6a18147054e164c08c47298926200c12589bf02623d84190825f054a0a64375822c85230bdc1de83bf052204dc4df47278e521c9a3bdc38d105d1de602e805b137e0464235877902fa1c2412947798ef61de4129435986b60d644df50fda1fa15a287fc4d9189e43f62b2810d08ca26fa46cc7bf15fd07460e888d9035d43ee3c887950d9a26cc70d50f989be138448b50f7984a307c29c86a497f70e7c5fd82ae9ad71fc41aa8d6a9cfb185473e860aa1eb14bc34f8d209c97214c72550f3902620442d58eae9bc315cc1f48de120d943c66628bc313b543be3468f2ca1cf216487350ed83661922875c8731b7143a637986811b96198484b81930d99439e1418e66a1cb205440890e38e023aba6e7c6611b9e198a870c52b10fe1f62112c2250009437e33386610d06107a86ec7911b3f1d1c41744f589ea0d8c1b28d9e89eb1e643c8878b0592437427a8bed103143763cc878b01620b221a5c34b069226fa86dc35721b30d544df50d7902a20441ab8bec9167114c4594d9f8f161e544df8bed1b3d43561aa8d269f0721d47c150d398ea1b5c66150d18f221e543a28835095e199a749c7910bae3a4a867cb470f6e2c0a7c4c21d063d287e50f8f889f23287c7c84f9b943e3e6a7c1ca1f1f053dfe50f8f7e9f2f287c7cb4ef7943e3bda4d8ca1f13613aa650f8ea89d5b287c7564e97943e3a5a757ca1f1d5d2fb650f8bec8deb287c37a4d07943e341a6dcca1f1b71309e50f8c2697e3287c5f843b9943e0ee21cbca1f072d388650f8e20918b287c4624c37943e30da6d5ca1f1b55001650f80048007287c0014007943e001a693ca1f1a4d1bf650f86fc9a4b287c69246ff943e1bfa376ca1f0dd91c4650f871097eb287c5fa499d943e2672621ca1f18852f6650f8bd896f7287c5bd4ba3943e2e8a5d3ca1f174d00fe50f803e8083287c0204b91943e2e425bbca1f16ed2db650f8b6c96f3287c5bc4f4b864a0c7c0a88f4a9663433c599879d1661) (ReplayFast.packedGroup 6 0x455c3f991a5238f285c8e2c7bd1ef1470e3f98b811156159271cc7f300ba09a413191971a063ed42b68055061a04341fc8e38a357000c2558fb58fe613847da441595be298459b8b03082a290a1cac39500da45648d54af9a0622d1c5a98af915ca2d3459f8fb3165146ae1ca9174a34f2a1c8df9012a2f70b0c16087931d7215b2269c4d3096921063a79034907320e45a98b4f10822d2a834c483079a10121cac39500da16341c591bd0c7218fc8348d09234e3e2a834c7eb237a41a48a7c5db23510e568d583949c73094c4df49a3a29e45ec4288ad0882b105471c40138026268a890d12115c5470655986d3156946fe5a386d3169946ae8de806d0c7218fc2c687eb23560fec26c91350f36021402a8392a3571fac8de806d0c7216341b883db235620942ed882b0ba6408c6818bff2312199c8df86930d323efc2b680f922aa35c48358905a2da241455d8ac9158e2b2c7d98ac2920b0cbc1838905199a3dac42a4fbf89be13844be8949131225cc4c7800f22da14447df51bfa35601b431c882b237a176c5ff91890cce2cea8dec05b1a0645ca8ddc32b060d2bd66978af4a35716343f591ab09be13848cb8053072546ae2b4856502a23b3468150698f3615a42b28085115531561c48d3880db315403687f30b1a44d408a88ab210634e43f9838f235522ae68183cd00ad01b662a908309b201b43f287a716d244d44088eb9075622ac21f8e650aca20941ca4c13a0d229b2534cadb165a297458e8df1165d27fe53487b715aa2bfc52b8b09160a2bf451c803713fe18bc2618c1294d32c2c5948ae514922d345348d51098614645fbcbf71c0546e626c85650ace1e1c75c8504a31310cc682515198a629a2841c05b231101b60368d389a0b0f2c20f406d98aa13642c6837107b619a43f5913501f2054475c91510b76176c41588250ba62ffc8d88d05000e000c03690471292242c08b86d70c5e01244ae8407114210fc28287af1832420a682c1511d720dc41ed866904c60e2c3c08d0507960f3c3339141a2aa45b4401914123672afc3dd8ac6a28327fc3178b7f13263f448354d0581f20f6c3348055010a38b43d08505010e143c21f85330fa61a3c4e991b31a0a2adc5998b45159e2a1453391b9169534168dd91411a0946ee540885114dd46ce8da8d0523662adc5998b45159e299c8dccae30da2314a8d9c9ff23662abc5278aa5236f0cf476c51b5950229ec5388a4b14f229bc3168a2ca36727fc88f51b1887a1224268515198aa1fac89a81511d7213642b28483079a45428d6c1c504a539b63478e6ca2ff148457e4c558b1a31548bf91aca35f1a1c8ab51ad9a721fcc1b59173235746948d4ca17234f1efc883517fa2fe31528d1c66722ad464e3e1879a98ab0dac8b9858d2326468c62a839b06d645cc8d289e50ada159c3c58825102131561b591730cd20e6c1b591a507b6279462a51a58bb61594684c4df09c2015a62ad1610ace001c00190470ba626244c78a251292242c288858518aa34228d1d19323461fac0a8839a93cb001c00189e50815468e3f5919306d6159c0ac839aa3432c7c8cec7bb15f9464e8c9858d2339467e3469156907320e45a8883b16913ae603c8eb8a33b0dac8cb856d00b229048a18e2ca3372d2c5678859164d46664c98fd095eb2bd45a7519789be138402a4e7196662d147388b4aa32b27fc3fc4d1b8fca1fac68d8d5d96a62b446ae8d5116b23f428c9c78f0d2a09b41388667230b1fac8ab4d519aa22d4a8b8cab7150a2b3c6d98a6694831024206800b13c9212621e848908190db6024804b06d91a5621983cb08111636424858d0d2a4624002838f0fe613641528a410f42456c8ab516f96a62d2c4228acea2c72b1419e8a7a934b2cd45438aa314d22cfc5688d5d05aa0cf44d24a419092163434a9189000a0e3c8ba48498b1a1a548c4800504c609a41388bff001a0dc433491710c3a19042008d3d033a45bc8c28d03054244d48b180f9025e04ac5b4841f1b362124349869b0a661f343e9852b078a4554520916da2824642520cf69232229043de8ab195162a2454d8a4d065e45b2520cab1148237cc60c5191953a462e3df8b049093462c0024839907221228c7cb09231b1efc550518b84e2003420f8d9b167546260ac8151189e159c3f78d02a30f0a0c562518589b200248b791351d7214143c4878d033945be3c7916ea2e346148b89156a30b09c48c284331b3546162c68271001a107c6cd517993fe45e45994c138a52304a8bad1331a5e1ee454f51718fd645c4313917ca2e31fac02c869509b200340049135022e3ae40249151a2e2101a34ac58d001a45d43f991510c3a19048c09185000a044c0ac85671a06119411484050d8a1a0c34a8750a30b0a941369183844606728c0c38f072200128a8d1750b1a00341b58409086645440ac800522ff0e3c69c517b9076453a8bccb450da22d2a8a8c56702260014138838f22f540c68a89030a2eb16348ba91790d3238b28bec27104d21b128bcc58d22ea10cc1b5917322f145ee6cd9156a2f300141388d9b1fd545de44f90e6a2eb003420484050c3a1904024848322c7458c8b9c15902a2159e2b387910ad5458e0028bff22c609a48b7c7930339458e004800517fe045c134856d0f32067275cc12d022d163602d858d00ba0e6c8b184d90b1a)) (q (ReplayFast.packedGroup 6 0x34b64338bf897df155441590bc969f1fbc1548ce117de000a4f2c4df13c92d363cd85e30546014a4f2c7ef001611b4841439b810e0e6c8ac89e4908b2d345a78b23108a2b0a5a7c843108e2b2a5a6cb29169a216456849e5873645d21d5c595137d0e6e043839b07960eac0ac863913c90e9e56a8afd16062c047d98b048737021c1cd915922ea0e6e036839b218e13dc27f859b010e10042c783ab02b2155c2a986410c7218fc412882b0bb646245ff866716761a6c3ec8043169e0e2c1d383ad000a3d525a7c1591d6a34b41c9455f969e47043fb43ab810e01b41d5800b09be0f342af856f0fd645646cc49a3934645ba6ccc55f0ade1fac8ba4b4f931a215e5408cc914fd0ece09d813d05910eae04383ab22b245d21d5c39b10ae3fac26c87eb1b0a01b486385990b1e021c32086390c7e1a043cd8b4f0716443c60083b30756094c0cc8230969f22241c98acd84e220b242bc0870cfe1a4c59d439b810e190431c806d00421a0c1cd484d833a01521cdc48f1cae2cea1cac86d210d08ee11d884d16922144566423b959e2d3c42b8b4a810f01b404387ef047605642aa839507362d5c6c1c4b3000d0e6e04387ef00da08ec2aa839502b2360c863855d091e0f6c33484071b320e6c2cc858f02b215c42ed8e0a9b331a7c88a4d83891e13547db800d1b32001a11dc23b1a7115763f7821f000a189c6c1423b80da021c3f7823b23a60fcc863859909fe163c27e843d088610fc2478e790ae20f6c33491cf0aba0e341c591d50e820014705d047000628948e4890a8abb13643f78e2d0d461a342ae827110460e4c83287d90296054407782fd0ade178c35d89ef00a5157686385990b36163c26c87ef0ae20dc4705882d106e1f3c2ae815502a2014c04489d70f2e34f410391551ed241ac8ecc3351173263445c83048abb1fbc0c0839301ee45f41ca805501a21e5c2ae8088a3af0cd41978a6ea3ab1fbc6bb8e0b105a411c0018837001e3ebc48551d386d6135400584df2105473e03680870fde08ec3968b8f222b1a2459d4f8f955e237c562423b891e1034732840709b2166c2b7800b04753a1e1ac82c096d709c488a4087810e3a1c8cf8e8716d601b42478e79010e3eb4203800d235e455c7c78e6ca38f471c5938847159d471e41f883d15853a1e043917496d701b42478e79010e09c41368b6b079e468a655c87d1d0d2dae036848f010e32ac203408780da2dac2cc84f70b1e13f426c848f0ae20f6c33487eb010e0564412882b0bb646245ff91b11c5a471c0038003208e0014512840712161a7c8e4c00f109e3eba8e3c7d904c60e2c3c091c7001600341f983cf0f36199c15482f30d49471e1ed8669080e1a8c3469155238b45e48b687f70b1a264448689610c5e2abc54b8ac5165e406452e4d2d8f3647144f780811a59471602a80d3054234b607782fc810f1fac5b584d900da021c00583cd2105021e5b584d90fd63614036859b09fa123c2038d2d221e38b4346839310ce20b4256856f010e045a2c6d1790b19443e6c28d030006420e2af856e9b0b016c0a88d030add34b60368b6b0fd616642cd858f09fa136402e805904e20e2c681856f022e20b4043868d0d122222406c80d1d5e3372655d19f22e92dae036848f06d61a5426a8fb7081a2dac8cf917516d7002c2af84df0fd615bc0ac89e59056176c5ff86671fd516364af8be50fee39c22afc1310477054408b406d8b1a01b43f789e5047618fc31c917d0abe0fec26c908319562dac8d58057239e1a4c3408751221e34f2655c4d90fde2dac4158d3d062a1e6a5b5c4d90fde313c18b8cd68abf08ec2af8b6b0d061a646964b6b96d605644f2806d0fde08ec31c917d0abe41a48e384b31956473a5b5c55f00da08ec31c864113ca39d45b5846520d2395c3418d2c8abf08ec31c863f13ca01b46c2882b238e34f42af910f862a335a7a2cf99059108ee8e2823b210627948e991c9235601b42c6910f07e63d12887d08309b21fbc73291c70ada12cc88783190d96187c3da8f78a38b08ec84191d3239201b42ed8a1723122ffc7a491c4a3a7279403687ef0b1a39d45c0898f1b0a1edc4a64d858b1a01b43f789e5170239d401980311e923faa11dc9e500da1fbc2c6836b22e63ed45b58d85238e20ac25980070812015c11d91d18d3e1a343a851c78fde42f43638795063215b26c2c27116ae01525b5c7ef0aca159c3ca83190d9527964f28b6b210601b43f7863922fa0e6c5b5908300da1fbc4f2863922fa16341fd8d851b32000c0198bff238d361626c87ef22fa36141cd4cab8d2632aa6c2cd85006200cc3f7856508d6471e7a491cd131d2dae03687ef13ca18e48be858d238e05646cc800716d61a640ac91cf800608ea8e3c06d0fde279431c917d0b1a39d45b586991c72369c6c2c7ef09c236140014e3982a2014c270856896d741a471c840493cb47242c6806d13ca420c1cd91c90b1a01b44f2908309b22dac5ff8007000600cc7a491c6a39b1eec7bc51cb89b215942b48e651d7210fc28251c980da1fbc8be90998c3e3faa4f2c7ef06d645cc1ca89e51a1215946cc84b31f6e012c84c49e586d61fbc4f280070ada102c3ca8e39809608aa1cac27104364262036c06d072a1fcc31c863f1c72136489a91bd862e1e6a71cc58d00da19041ca8e39237a38b4340869920d2) (q (ReplayFast.packedGroup 6 0x19a45e590871f6644cc1a3831f1af601541164d7b853e1fcc1a3831f17963ed43118d53031a437460d85d11af544ce348868907b6220c899843d0ba20afc48389491216003c0e7c1cf130d0afe14f87f30c4600140ec822321ba0c9c18f82bf0ac21e6a7d9c7f30816012c2e98fb30c1621b464d5087805e1a548434bcb822617542b34889a40a00bc4558fb5053e18fc31c864111121a4c340869b1cae01248fa91bd22ae2f2c3f98ff9053e0f6c3cd91cb1f7e077e74981df03393a4e189822320b2458474941df8fe6077c0c98d9d064e158441a520796722bbc59b916fa2de3ef28e5cfb51f3a3b228decef122ad222632086390c7e481401788ab1f6a1fcc7fc829f07b62cec70086830d0a1014024804b183622248ba51839f3a369a86ed18300093f3e8de91cb108122263f98669201a326c4448f3d190220c486e8fbf0e8a3a4e2ee800499373ed43f985d31d2615ac8948831106a424c08988370e2a0014717904720722524007822d05061b4c64d831e98370a7c1a38c1b1f9d42f685e913d0ea11d26320863f053e1fcc1ff8f99169a0c7c65d8749043a3b224c1c7bd130522ae14f87f309060dac7cc863f0c820c7c65d8b4d022a1d24110821d115530fe02e8c3e99c31e4c670511580aa015c0299114a40b2b1c69c4d1b8fde346a901ca9d149a374c545520189b23ba489a8d0300b63ae28ffc0b300b612948dc51fd95361ef459b4cbd8fde44f47958cbca2bf18e48af51fb8a6e3b9a563ce2d005e1fac7f586810d1a399420384090092123c26c87a119c23ba43cd85050ca21f344174a7d9656297c5638db314f947e65ac862ea33b46444278b1f109e4672558d06b15622b1c1b98a9895632ac41b987bb157d3b267648982982747e45578c13155a2aa44b18aaaa3f345fc8fc8aed15ee3ebc57951f9a3f245fc8fd8b3314ce2c2454281ab12c547ee8f989911276347c57f8faf160947e68bf91f91645258e2888962a3f32c9c58e8a5b14f22b0c17189e6a33725dc3b1517fa2da466a6ebcdd715aa45fc57351c9a3922c228fbcb4b0b0a2c8a8b7d16f167947d616482c305ea02d2670c7990ada23546704ef18fd6219477851f38ff6475c5568a6d1a2a2a928ead1d723aa29b28f8c7fb0fee34643698ab511be2b2a296c52d1f4547be5a28b211e5e2bc28f6c6d30ec542468488a80a3d724a44bf51a7a34e2ae270cce191571452655b8aad0b0a2aa25a8d14916a147a62ea8567028e1842795c7ef08d63caa8f3c28b04a52136112884ca3cb1fbc23585d10ac9213669e9041109a1d428f1cabd159e3cbc56151e18fd615a42b685db1a05477e3df8b00a3bb1efc58150598fd620d482c856aa3b728dc52a8de9157931ae5758a7918d628f28eac33d1549474e6f289aa9adf04bc6b751cf90420f027bccf790f7a3e2a8e5c7991b3a465a6e0cdc11445472657e858515cd470656583731539461e8c38a5ca37b40d46cd89e0a2df161458f513d8d8609ac36551159ef21ed4888421b8e86086a887cab5131a2a02843d175210744a430f8d791e7a17744108f491a7a099c81a4fb387b63eca82cc4ad1a051c7e3f5871f226a14142ee8eb89f670dac2b285d315eb212c50bc51515e90df6552837d15111ee63dc8a169dd315942b681531d71366607b89d71dd1354659a8b4716a635445ac8cfc887b10fc21e860a9b072a5c6d2862e969f3994203848f0ac922e60d58a848e4b000c08b471f8aca472c02d8d02810f3e3c3fd8cfd1a3101b682c8a78805f021c3f98e2d005e137c1e683cf1b0635dc036863f0d0236648ab455d8aba1c7c38c8b368abb2ce43928b4080db021c3f9802f1b06137c6bb83cf079a01b42ae84fd1b3234e2314c2ef0589157604387f3005e360c26f8d77079e0f34716806d091e103434f86a30d1a455c26f800d0fe60e3c1c48e0b02fa15bc0988319061a0c5c4df82530f361e8c0e2402f9c5a021c3f9806d091e3d54314802f0c7e18e432086810d36395c26c90c7061222e2017c62900da123c7168f55010e0f6c3348e790816101c2c7859b09fe16648638443087a1a8c346915706e20e3c1c48391169e06042ae8003144a00bc82390391c5e003c4858f5d0dba18bc89e8a0c8c5301b42478e2d1eaa021c3f986290c7e18e432086810d36395c26c90c722ae0c261c7838902fa0c243cd462980da123c7168f55010e15c41ed86690816101c26c84fd0b1e166486386a30d1a45e48ab83890c524554228916d0fee33964c8899312c225c43178b2d165e356c59546298fe60e3c1c4817d0c522fbc672879a97df0a7c5f746298fe60c243cd8629043a460412985db061a15ba7aac6930d3e101a7a2c26904c6094a6ccc4df0fe6382c6cc4d83879e0f3426f87f30d9645f45ab83190ade05646c14f0b8c5e2dfc4af899312ee1d8c5a58cfd1681382e1c785db000d36668de856e9b0b08843654d7782b236125f7c2a503892d3e2ed87411aed2d3614f8f4491731fcc8be82211a7a1b2c235875087372a6c3698a9c86130c541848252810f021c1cd915922ea0e6e1cd87ef010e18e48be86410c7e01b4247857117de279471686930d021a6c34c8e57008613642cd84ff09ee1664863879b169a22e41c6855d169d22e61b8839320ca0da40be814b04a603bc1038f0b106e3da4835915523ae22e25a6cb4d0726) (ReplayFast.packedGroup 6 0x1a4c34f84090f42220c152831f03361e6a026ce2d039e48143f9802f009a10cc5c085650ad243f45c381130626093420a8831106a1aec8c9441589063d5423592050a7e189c20a884c8a7f120c7aa846b00aa1d443d98d3c886700bc90288410a7e0134219836b805e481442081cf06d63ed43a487b38c3e44521b5c887005e48144208e2d039e1fcc255883906d639943d0868d0f661e6a443c02f240a210471681cf0c7e18e43408f2b0f66335a29fc04d1c5a073c90287f30d261a7c732856d06261b1c3968886809b38b40e792050fe603a401787b91112206429f8b810aca15a487e894500aa014c00d805712fa120c0868221009a0c7c60a87511de23b144188973130e3aec3e687cf00ee007449785050b8a26223a8c75123a21a0473248198f3a206229fc02f240a1fcc3dc853f086710cc34a8ec88a7f00bc90287f30f7238b40e7853f11563ed42b69115057e187c3d088b98d960c6c3cd48ab8fe6158c73283210d1a0a9c88a453f911200bc90287f30f7238b40e786390d023cac65e856306420c8c153822700a614fa444c02f240a1fcc3dc8e2d110e218c3968c80910f38b434992050d3e3994441cfb50d0e4452420c7f31f3a158c07548398f2e1fcc2b18ce28f730a946a447b3854e0c3c02a8fd68e931fcc2b683130d9503ae15280ea8d2b177415381151e2246aa32bc7f30aca15a4241810d137d15860898326886735e401790830866107a29fc7b9222112fe3d38eac896b12bc2598666882b188c86e81d90009073e90287f30f2a136427081cf057e10541b584b51f3a44f425f453b8f7a2a6a25fc05700a63de225ac4d9039e0afc8ab81cf09b2105420486a30d3e110c21f840b0096012415f878b240a1fcc074802f07b635ec6378ef10392136427080b70f321e543f9866922f233bc29d87cf10ce0dbc2c68181063e0c8431780f7040e15844ae8965227e20d44b58bd50e2a47bc5cf9166882b13640e782bf09c2481434c9069082a3e7425a4415839e136415f878b240a1fcc20a881110b6455a20ac795039e13643208e5700920afc90280e9005e12fc8ab84d909c202dc34c869b0d2619043cc879507b619a47788d7b1bae14ec3e687cf10ce06046a39155082a20dc29f9138882b375c20a8bc923dd14fe34987bb0a7d19363698cc31ac914fe577916f167114ee3f988311902176c6ce874c897f138425ac98321f10afe340868d0811073e0e78b3a83bf22e453341cf89b20afc205804b0d2a0dac424840909c21e2c90287f301d21a2434881c9096a204440c8837069a073c44381df1f3a25643d98f8a83bf2f2c2708795097e3f3c2e881de839f1364205804b01d2102434881c90d121a541b584e10f2a48140179083039e251448589e10a5b003c4838949130e1c5474d44b5896a45d225fc05500ae014c42044b5857e1364205804b08121a44344869506d6481401783db0cd2420c57a87990fe6174c64d886d10610afe2708da71676136434190690c8248140178f9d039e45d20fed1f715e5077e0ef87990f2a1fcc2b584b50626195a0efc7990f2a1fcc32a84b3033a0c4c2b541cf8f321e543f98d7b039e354c86890dc839f1e643ca87f31d260c9c0ce85610caa20d20cbc33d1ac906465a08ac91f8e2982075c229064d03a690287f3005e0a7c07487af01d6123c27f90c71f3219345a640eb81d21ebc26c9205053e1fcc71680eb032e10fc27d87d31cca101c163879b1f6a235402581910386015402b898f0d1e47320cbc197240a1fcc07484d91c5a03ac7fc87af053e0f6c33485051f4602a47f5868d0d0e1a3c8ad800f120e251c485897d12e624bc36e84c30a522fdc6634197a40a1fcc07484d91c5a03ac3d7829f005e0f6c2958e771de202a40cb86870d1e2e648ad8ee7120e3a44485800f039e25320cbc0e90f5e38b42958e77015202c40178ef109b214b490287f301d6077c7328407169e235424485d1222a01047fc829f0cd23e740028223063e0ca41a382bd057639f441b887b23261a948aa9179032e07f48a58275188a157469f41df853e0ff47cc89bf1f124452075c7af053e18e43cd40e9a40a1fcc01780e9091e13540108f990d0632ec08a874881d300bc90288ab053e1fcc3348ff91f6a222421f84bf0812101431f86390c8201240258c1b03be1a0433f86850a7614fc5e580e90652285c7978839110603ac4a68907001e25f44c3894905061c648b540eb853e03ac30885d1057d03ae07180eb04b93cbe64d900c942f3ed48c141dfa40a1fcc14f802f1156222421f84090c7e18e47da84050092190460d8ff907b6285c29d86930d3647d48e5879b1f7e077c8ab4a17911210fc20486410c7e481401788ab1f6a0a7c59d87d30a6e3472074c2c901d20b0a444d205005e22ac7da87f31ff20f6c3348889081610240248a170d3e1a8c34691bd19de3e747978329068e3ece8bc917f0b1a18bc5bf895f132625dc8ca8a67167a2d2c5a28acf0e2e34ea797c7a3053e0c7c0c691f496571614578458da2fe45e45958b33165e29745628b2d228a1c5c141858d233535ee08985dd20b133be4c4890b001e25f44b9898f0dba14446778f2e942f45d4444840916761a2490287f31ff235ec4258695005e0f6c8418a169af722242048b3b0d221a24205804b009248143f98ff9109200bc4558fb5053e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a21ec7a913610fc61aa8b84843b3a7c4c840e992ae328205bc2a5043a0c9a026c04d0016003426f83cd07960f3c71680e9087a02dc2b2856723861fac22185170ac610fc8cf87eb1482016c02c874f0cae0fc221fc3db07ea10fa2b1c5650fd63e1476d91591091145e22183cd09be15943f5800d2386002c7c283cf07960f6c33483fb07e60fdc28b86710d4a158c02d80590e9e39b22b1c669237214cc4ff45178a5647fc30643f987f22a12221c3cd09be15943439184887b1f9440c8fff0ada23548c983111ead02de21e804d079a0f3c0748e2d09be002c01780b71a72176c2ee80070886450c28b453f90ce0f0477c882e8a2f47846aa80491de21fac1ed8669081a1e8438f87cd0fa6367c29f91408887177426f91e10016355402480f91de20f343f5800d0c7e19041fa83fb0d021a6c8af91550cd20aa4221916d1ae241ac4828ab12381110e177835922f510fe3408af9206245343da8dd1163e2bbc290920687e339b435243a7a2f240c46de862f16fe264c8d387b71556404c53a42898ba2175400340b7887a01341e684df005e1fcc46a8563016e20dc81885db000e367c7f541f7963a213c59740b78ac601341e684df0fe615b408688d5087a16ec1e780e91c5a00bc0fb8eb51a72176c0038289016e1a3c7f540b7869245e41e7800b07b619a41d3843f08860fc434689bf0b1a3ecc10c862f06520c7c4b2895f053e2fbc5ea897700fe02dc8aa825301de415413a913f23221d8c38b91ee874f45e43348dd70d4a010c6cf87cd0f9e464c03b829f236a0e9c1fccae315ee299c5998b270be2291a1d3d08b1322258449d862f23c631ac8a38aec86931a047f54289879e0f2c1ed866907f60fcc3d083f722f21e6c4df829f06220c6c18982890d1e094c0cf9155100618bc4b3895f11f625dc7b48855205246ca0fbc563009a0f3426f87f30ada043446a843d079e03a4716802f07b634e42ed8867000e145c6cf83f903ee0d243518d611bae45541d387bb240d0d261fc800d038a1a941f8834883ef219c640826b07e60fdc80186a50696350c0fb4781952a1614547475196562c82338c68f0ce11d263df90328a2f0a7c1a382ef0a2d158e01785631c59195e34791568ac73bc469c431384321a943cd831117de094c13283128a2f0c7c12f83bc896b2b7c5308b0314fe2bc4521847517a10fe632083f906930d2c1a489be887b38b421e87e50a2d10f67168687009a00bc21e88370e9110f602683cd079e03a425a8e2d0d3e1a1c34984df001600bc1ed86690ac6195c20680491aaa478421e4657805e013471686870cae1f343a4d1570d2b1fac2ed85dd105e1ce400346579c5a1e84017804d0016137c1e683cf01d212d42b186870d260f6c334871f087b363421e45638d0e1a7c349887d0ac610340248d5523c2455a2b1cd8d0ac61f4c29f91e11889158e3d0871f22ad14fe6b78d548a2f21bc7ff40e98fde03a2289d1c716a62ca44298ad0896b01341e684df0fe638b446a91af0bb61aec00344758a26145c51a428d8fde44f20fbc1f7051a473a21ecd5d157107de14683bb03ee09ca219c26704d6199a204ca73035629521b5cb6907ee43621a4c21923cd0c4e1308666839f076c25a419b894a12cc3c040e989be2354795913d000d013601792050fe6073c716804d106e3ffc0748b810aca195c2418f55106240c40cd843d2386340c73282a50866087402e86410ea1066e902822109063d543f9802f134614fc1a487b881d348143f98e2d009a20dc7ff81cf005e03a46ff8fb511aa066c77885db06260a9421980050d7646748aa431392fa25cc4c7884f1d82003a0cdd2050fe6073c716804d106e3ffc0748dff1f6a066c1528748833725f44a6883b235e003a074c02f240a210402688371c5a03a47788695190225cc4be872d024f213c00740e9805e4814420804d1c5a03a4093836b134640c40cd88ab1f6a25f44a6883b001d066e0e791e5009a20dc71692050fe600bc31f86390d021a6485e90690906158c2958e7701660c8430a82a702663f8a093c8370d261a7c7aa8e65081212247da87a112fa253441f883d130e25cc2958d8108e9013671681cf240a1fcc1ed8669009a066c19481270aca15a48e18657170e11442418d03062610cc1aa824d1eaa01743a8917922aa33948ca47518c721a6c8a941278336013471681cf240a1fcc6ff8fb50ada0c44093879d1022216c4388b8b0e9310cc8ab4127a40a066c3f981cf009a37fc2b68311065238b4074802f024e10cc7f546bb90c63442219c2bf0f42456a20ad1dd1535088e8d78e2c824f37fc7da83db0cd225244a2805712fa049c4c78ec1001e088c8ca86d316b2331a093cdff1106049a0cdc04d1c5a073c90287f301d200bc40c819b2386195c1528f8883371fcc1ed8dff1f6a15b446a810d03363bc42ed8415054a414c00244158cd225244a2897d12e6263c760800f0da6088c4858cc71f5e2dfc2c2899313122d8c3d0898710ce400c00e8d430a0a1f4c1df42239292003c36980550cd21a0434d89170e9a241c38b8c811d3a3b1a0cdc7f31bfe235420a8127054a354c18f82230336001425784b32345049e6ff8fb507b619a42a08949002200b44be800f129a1c643699159222a331c346868f057e2dfc4af8947120e13944c989771be2049a20ac7f31bfe) (ReplayFast.packedGroup 6 0x2a545478a6b1bee28ba520cf4507251d3602d80590e9928964368f76942f052c0aa80f494173e3c3fb87fb20ba1b741978aca94030124249869493ff1fac1c88053074f13841d349bb890a15ba4d8cc4f1dfe054475c4983989e3ae477f463988d618e2182c32f17ca234c7e883050d9e38c24accae715fa42a4584494d800a001c48542938ab20a4a48bc7af1dfe274c16381b5218d1d463a88b44920f016c02e8737072620ca482c725000e321a45ccac51fa22aba455c087229245143a886d71fa22af48548ac281af05ac06b4889871e18fc02a4887a3ae1fe2441cbb300d90fc63d7804707e1174626f85d090ab2c248e48abf11be2aaa426c7eb0bba38e2424c3912302001c0018988908b2bf45848aab1ac62afa420cac311be2ab241cc09516e120662cc84d90fca205440883531d5e12442438ee91dfd203608a8056900711b402a47ef853a111a31cc9b30c711ece85790c68e9f08a40ce471f826604d416246e7854a0c9236dc26906411a562b28c8f0ad519c60038a2480cf1364338406380ce018c2fe46718f4e140224ec6db16b2127232bcaad131a29e231cc7ef0c7119064c4858512e5053e14f814f137d18fe31382a51b550e9e15383a68c73431c87f406580c601941d145ff800638ba2eac6e71fcd174631289ba848309047fd43ab87561e643c983ce8757257c5f2896d19fa3f745cb85710f0e1e2c1d545b383563f0a1e7c96d17ca33f41e78b968b2b3334355858d96822c846f387608ac70cbc7c6455581560b0228dc4d90a35145e28b90c71cc50fc626c80b107e1154e19a83048a7f25b43554517a18e313a27ec4fd15c5144e2388fb489fb2b4c2c28ad8851b0a348d244678bb64212206c2a71f890fc68638508816f0a7c08a80b717010f3e2b883ab88a215921d3c11517023a9c190856f218e0d2409e84850b710e163c68ea70f1a3a5c19043498b220eaa149cea7218d0a36233805683bb012c82f40b78ade12147cc804d99760c94134822c805f19a41ed804d0ae2123c7f58e2d0d021a34343868f03ba101c27e84f709fe16642c7800d005e1e4c3f587ef0fe640c405b828d074e40bc6a8428d85de274a05bc7eb20621fcc3f78d1b016e0e9c81740b7910a307c4ff402f809a123c7f58e2d0d0202dc0ee858f0b321a3c3438571005e0f6c334828d1a7244a44188835106e219c38a8292862747ac7014293a2f247145338b4b16662b3c1418f0a851b3fac716804d091e077426c84fd0d021a347d6879b1cca02dc2b78407001a163c2cc90c71cf21a3c343857107b619a445c831317de0c4418d91791cda0a2c12987150e8a09d48188d51051a1fdc7858b32851b26444c98961199a18bc534428b89be001c089856e85130e1470c422395d6130c569419b91ea40a205bc04d091e38b40cd80b703bb1a04346840c816f01342478e2d0336088c05b88370ab2155c2a9802f03ba3bc42ed85dd051a3edc206840b0d46002c006800705121e74145428d83ba176c2ee802f009a155c05b88371c5a3bc4247819b044615642a9863f0c72190434d8e5700160034003828905172dec40983f110190a262dc917f008e04dc09e853e83bb01342478e2d0336088c05b802f05120a2c7db840d08161a8c0ee428b9c5a02dc026848f0336088c144802f0c72190434d81dd1cad0a2681885631089077600688370aaa155c2c985950ba217fc14489a3137e42f42d981dc84471a4c34f840c833702dc716804d0aae123c01785990b1e066c41b86810d1a1a1c203843f2061066e026858f0b32431c2cd84f71c5a1e8405b88370ab2155c247802f03361f64111917f0baa400c17b8da10d4a0fcc9028219069608fc1e042238d2a3d520cdc04d0b1e166486380b7106e38b42aa8557091e00bc2899031051630fc149869f1f5a066c8d885e5195605343a983c104861b2a10cc34b064502de716804d0aae154c2478d39016e1e745bd885b10260d54563800b001a0f3c40640b79a7217742ed802f1c5a3bc4111804d0ab215542ab848f0ae20f6c33480b70b72011c09d8137027a08647db840d08161a8c34680070a7e0a342c691790c5e25945bf8bd513260d2460987a300d247c417a8af7227e139a1a4c58d22f218bc5bf899306420a7c7d9915510ae0cf467e8ac884330d2471640b79a72176c8c485dd005e38b47788223009a15642ab85bb091e15c41ed866909ee166c27f85d5016e1a343479083080e3eb402191790016001c21f874710ce199c75a81cb04ce282c07782190cae145c3174657955e29745998adb165e2b1454b8a3f140200dc85a451792ca2dfc4ab89930fee145a10cd17906460ca410c862f1859086e3df8a96843325945bf89571326200428b40b7844634e42ea804d218e13fc71687a10bba176c01785590aaa155c2a9848f0ae20f6c33480b7158e002c00683cf07e6001c3cd86a504360aa417981bb0cae0b0205bcea7016e0a9c3cb8d8504320fcc764421987b619a4203800704320c8c32bc32922f2455440191f91001175602690c7005e38b42ac85570aa61a048af83fb240a02dc1538ec88ac71e744398c368a2f2c9c5718b0919422d2a221c3c10f9e0eea145c04d0ab2155c01783fb218e481405b8ea7054e2e2a0eec28b078207741218272844738b4026848f005e3d5411188630d2910fe2ed85dd1b3e)) (q (ReplayFast.packedGroup 6 0x29846f383e906263842577cb2115de379c2fd505f96422d0456f8a430c5a298282cc6d11a75415616982db1495414e5358a9b15162a7474d8a4c8b272b2c2c98ac4993f327c5405049952e2a6c3688a9c86df09441b7503185221ca2817c7d5205b0be429e502785f226d27dfc7f31f7d403e4318c4a83232b24577819097ef2fdc5a55005963a26845994ffb8e1634ea2cfc0090b3e2dec0da8ec89ff309040e1824d08193f9e2ee89fe9faf01247eb4fe393422a827ebc0470e1d3f3e3dd8b1e816f0a7c3f980b7022a364c02682bb01113f2e02381bf174d3f1e34d82f31f2902ae14f8f991f360b140df80ab137d3f16753822c84f70de413d83a2979b0cf4322864307b6067c8158bcd204d3efe2ee839110613ede2c58589176139867308f428bd70cf442c83a5121a24445f28ccd1e8617ac3b34f1190b6387438290da82cf059c2fb488991120a9c08a8f109f670e3c1c890389f4b14e47cbc6a3201d11b6236828a91131fcc3a18227111218947c7c46d0d9921261c788489f1b07746224f8b8d3e40b2614c585178e2f94614902a99370814100826103c1321664d8c849f131efc54d4f8585e61a8c3eb4f7d996a328a7bcc16b1c553da67e88fcb0fed3d6e17b86a30fb93d5e02180768c0f0bdc3038f3e98bb2b1462e8a3e9eab0be43eb4f338f0601be037877e9e5f2acc5568ab72292213c3698e2b0fed3cae1c590489e070be429c8f029e171efc5514ec58006001c7624ef790c61ce44174ee58006001c00289469db70b945174d4185f63502762c005131136f66de8b0a97932b541958bc89aa321bc3ce86a11aa13a8e005800d0551127e246829c8933127c24c87668dbf02742c384e8835b1b7c0d64de18a223782316c5290c590ee643883b8832f21440cb47298e52308a623c7a91d890d6e1ad8ea2986f1fcc1d347e58f3a1f924cec755186d0ed63f183b490f31e9443c899d188e2f62440c73b0fd2219441685d30c3e175c417815917fe199c81a82690d9a45f4243909682c3213c0b043098fda0c2208dceb90235181e4408606969b21445a6490190a62402766c62321d11fbe00d87ee8c5b21643164e898f123a221dcc52b077137fe2888dfe86d71f9c1b5404d853e0132764c7a323e93b1e4288fa4901f188c8b24729901e1ca2762c04b217d3a8e02390aa984f0a7c75145578f4a309a149c55705250a2e3f9828a887f1fac21f4ec189fe480271cc1591c712f462938bd09d7b214484445258a4a3cca75dc00d21353ab62b9906c9d53220484046898d1243223f2c7e51d512fc63d58bf08ad71ea42b548898e862222512c5d9144930de3278c36870b1e1c1c2451b8f5e146a6c2c7f11b09053e3f9814e88cf1fac233428d8fd60a3274bc7eb234927964f28e749c170564705499d8f4a2672749c617211939f63d490f29cf3124c85c4e778fc6428a1dac7a91ef90ebe1da83ae9cab1f8477b44bf8fce12fa144c2ff051135be1ce8d6e836f18740db40678b32019a2c7c7a10b1d20663d488188e0b1f94382440d8fe610323dcc7f10f7103ae3f880ea9c6312bc20f425d85420972717c7a121e938863cf90049c3b1e947104e0d879a3d6a50fc251143d28063788a009bff02742c38e169bef1724644c1630bed1c863908b5a94031e9470e470d8f2a137c5d24695890e1c322c9cac3159237c455d44a18f3a1f942c98a0119123ffc12886951a4612841b34df18da23ec2423c8471da137463c28d7d09a136f655f884715f916762ce8a749b572a3c5358a951c1a28ba6d3c4870c8536760dc8f969b33123c3214d8190ce1f5a6bdc98d180e31926bcc53705f61f726b7ccef05ba28b26aec1b91749354e89e8f510d95354617d87d69a930bd44da4d47958e20d26a2ca3306e628ba68dc87f0a6e0be43ee4bdf8f462f7a303c295040608140c590c3038e0f14127860699df0b4c16b8a328b8b28fc5628b1d0b8a29ea672d14714f5338e2e48b5a98f32a945628ac923ae31e257ac78b0006001c8318af50092121408b8568956302d416282c706da2ac2663c24d137d02d603c812d0169330e249848b0f0916765558ae715fa2afc2ce8a38997b2abc5278a6d154a3a6c5594cab95fe29d455f8a571d362c0a64fca7b0da229fa61cca7b149634ec537459d90b239222b5c7e50b3a2dec757824f10251286097813507aa15ac25086108d2b32242c987e518722f645c4848d23d21a52500c79d0fca21c42c98c891ffe3abc243848d23d2280264dd0e31029323e3df8a98990f0b541738a2e982735146094c8396960a0c5938a4719063b944d64c6f8f7e2932635d17f156a298c0fe8a81159606ac1718e54989f0fa45704c4589261c4a61fc05300ae015448247ef8066015c3f74c378aba1c5c5a3458f89b2163c2958500983721447e84c1394aa158c55e4bf7960a2bcc4d08b2297df2bac4278af2929b000c4a64bcb815e0bd42998d989793295c55f8c9f14e92e2e0c58030970f257c5f28fdc970b13642cc87a7072d1c16382859d20452e0616a8a8296e3159484f856e969b0cbc75e8c949073027441c4b3b92d625d2595c32f1fa20dcc88e41b78f4a1c1c0db864a95f32ad45278c9515492bd6256847095df2c840b58a4281af2ab45528a891556035c5184ac780b63b32558c24d025e26fa081c39f0742095c0a1810294d3) (q (ReplayFast.packedGroup 6 0x34e405a81b501a6176c3f98feb22fe0afc3a3838f1112465c02a8a07190218841e8866104d6454c0eb804309fa043422e8d6089fb1fcc8aa856c821b04346ab91cb1d6a473222ecc3322f245fc8c88ce721c612d43c69075063e422c194899112c223d462e919b18c613f215fc0070ce23b14865894d1dca003c8af87151be23a420dacd39016a176c7f591a9029f1d1c02a8419140d02d68de8d390fe63fac3bc845d0e1a19a434786810d1a010c320800d0c460a9400282bf0e8a30048b78d01106a20dc3e187cd0f9e45e4384837101a6375c05a830d036a03d468e818b031a199c192840f0652053c6418ac5163a2cbc5968a5d147e461c6b28f251ccd053e7f5916f054a053c55e8af315e229541118af7170e25dc67d41b58e3e06020a7cfeb22de34e43a282a50c461fcc68e819f031606340da8667064a053c20784a309520ca424a8c830ae218cc5ac8800861b375c8bc804322d2171205acdd706e245e4021810d061a060407a80b5058a1716871919d096a19442e28aec8ca3194455e8a55236e29ca328d1cf09fa16146318b5920d919067f5868d0d0246f422e87f31a721de45af86210ca23a44007898712e6262402b890b128e34046eb885907d2411c3208fbc96bf46f422e8feb0fe634e43bc8b5f000e19c481a8ec520722534772800f0e2a1cec42c8df112912d7e69c87f31fd61d14684805716be3404826445d9fd61fcc69c87790012138408a8fd3000615bc3a2846b08ba34048be4779871e424a386cfeb238e188c69c87f3000a1d1488e9133106a30c40c587790f3e1c348744779a37a471c0028feb0c4634e43a2865f1862375c20787f3106a0dc488e81930316075460088371a0245bc89982a522f21de43d18d890ace0c942b88329189e0bd4163808b1e0e40145764f07a2f22fdc619913d157a29541118af71e0e476e3858cfaa27b45e45fb9165127a24ec5bf8927132244f44008c6315c5313e61991791a3a0b4464188011322265c49d889f23a2139c6278ac5165e461c1cf51d195d6476c5794c4fa39e313a641cacf14ce320c57151cf8fee33d44cb8ad91576294c8bb8a349b1304341868ec88ef3471c0028feb0c4634e43a280d3223a075461880430fe6064c680916f2266300415291bd0ef2339c6c4810d1aae472c0c091cd8fa203b26c4c7f30ace362419251cb821a355c0c080ee99cf14f46734779986645e402188370f1641d43e287c70aca45a42b890e3233a12d43fb899112c230b48cd8778a38f46f469c87f31fd647143ca86210c3e185c748800f130e25cc01980310036262402a8057129a216433287151be2251c8a284d50892122c14e51c5a2be47045c89093000d47063a2841d0cbd46f669c8ef10fe63fac2e988652373300487e45139b0e362428951b58da23b628d8c05900a60a9c7e251aba05a1f5a8d3c4af0966197a89ed13d15e146963fd86dd22c53f167e28326a347099413086608c07180430187d484d7099c1358660a33b46745404de79bce2cca8cfccab160946765798b2f148a298c5e88ae0a337258449d919b0c5d451e8a38af2a3370fa456a8c651469085e3db821688eb11d42734dad958a36b43174c5d98ba2bb2377c2210dde1b12319cfc30c65464e3cf90b8a3131e7c6f7499b8fe604544cd8fd2a307460c57b51859b120f546c3c0491b0d460e5938511161145f60ee85b9045a04f4206517b94ae3314581517585f2272a8b7c46b0e7a2e824ddc05d00b60e624cdc9bb133545ae26f84e122bd2e4689c8bff172219828b3c26d0ccd45966eb900509d213ac1f484fca00b401457f5161819e06140ad515f806200cc33151598fe615942b4811322720f4401951559b120c8a89ecb21168244f45964b5f883a2d7a8a9c29f173145364398beaa2971e0453446338c662b7a8a3c71915e130d661a8b288ac31fcc33081d90326158486545f18be22b0a8a2c7f31fa615948e180330036413c22442038fb610e41015141951e2a545468fb1152d44f62148adea273198c820865ea2231a3c20f8b9d2221445630b841f222a2e92899c4ad0952197a88ec6610962198a88acb8b0cc5369e2b383d50906369a888c41f0062198a87fc85112f2264464a8cc914c13b6e6b78eda975b0bd45d650e98ade045418b90e90f3543f61c8838f2351410e35182fb208530463f98c10a1f319cc64a50f5957e43ce3df8a8aa1d3186c30e80569af33f5c1b74c11854e304225ac4b51659181e43d86a10c0e35e402050e395ee2ccc5718a8514ce2f4452350dd941a17fc4a68ee51d8a2f44509424f849e071a86cc7bf161143460068deea1933c2c58550c38a6e3b7435287d4a17f010410250bda172190c24389bea173192412786429adb35b45514c6785a6319a7fdcaa115162a7452687811ff6200206fc7db01be113a85ac389106142ae4f5910ea14701240238712a13f124c387509b85ee21f435087d68e531e7443987291e11409630e90248db71b6c192508d891642263c2877d04ca0a5a2f8cabb1466294456285f114dd38f61528e3ca10f1614567444d889a112c244829ca10b05ac5154aef95de2b22841cb1d16462b646318b20a10338148825071954e293c3168a30a0db2b0c5918b271642065c53c506b845a0c8a831c56f20e215a26f3cb45150a2b3c5a58e9b14cd0c4e5a08adf1486) (ReplayFast.packedGroup 6 0x1a3c3eb8863104242040eb909513bf19943108e30818b3fac3f580c502271cc45c740c59b8a01044ef8a110a1e1fac26c87a11fd60c247988c4f1866044c8a989d7053e188474890a72246245c4b9800f128e263c497898712160a0c16d808b10b2130c01b80c50da21dac5e080d882271fac26c87a11fd60c2462785171426011c42d87cd13fe007408985711dfd37167988feb189e1e8426c853321fe3c3c4f885dd00863ad403b4309854a456a089c85b0e1220dc02387eb0ef20714089839110460c24865862100ad044e8bc87eb0ef220d438a87451bce044c003903910ae003a509cfeb0fd61de462784d918ba3efc5c28831105a46044cd894d000e40e42ff8a1322fe1c544a48e9b001d28467f587eb0ef23cc462787a109b21a3c3eb885b10c644140ea89ff0062284431091c10b3645624ffc4d900160a9c08a89ff01a23f4c27c808894231fac0188621238a0e44089c11322c1277e87f8f311fd61e8426c87eb1b8a3c3c3ed80670a0215c42cb89df22a63e6c4eb86210c46067c4b9800f128e25f4676890a93bf1e8426c8507011614042b88c3300ce313c8bf91791fd6193c88c82a7186e40341b889df22de2d2a4efc9df159e2c9c5338b451666291c54290e7227633124efcdfb1406203453c8a7513be26ac5088a2d14e229fc0b58529097218e453d480d867a203287fcf311fd6193c62787a109b21fac299851b1b8a3c3c3ed80670a02141c8bc917f008615c40459169142e20d438a8de721fe45be7448acaa1ff215c6fdcac31bf63d0e55d8a6f1e0a294242bcc3321fe258461c897717ca3d0c42b51698b9201da8b2c62d001d08c61b48517046246b261ccc330b1a1d843b18c39230e331472c8a5aa2ab29d47598a70a27b0b8c10e510f94b6295c7598a52a2072b3c5338b33156e2a1414181ab06562fea10ed01b1e862abc10e8a4e8a2f136428b50e98bb617740034e89953a2a04633c33d18cd22661e58b4e901b22647a1446b89b21fac235474b92c21d2a31cc95f17ca3a242b88cfc88d7176c3a0846b0c7215bc312880c9f6f000c003801a8b93060409981370a0912e6261895112ee12e42fd85fd18fe17247db505d952a2a345358a97149a130c36e8e9f12f233ea081c33d2226154c60c8169031201d408149eba21e3b0c4f5905ca1c719dc7d750d3801600341548b64a153136485447b3814a141a28dc53309b23e8c05782f50f6614cc3d082f50a3600bc3ed50a99dd21412845cafd20ff1efc54a506b8a5e2fca673c991132e23d444f8ce700d94016036833d073d33763d08cdc8d471e843514ff9985a3f9e36e91909fbb463c7bbcf77154a406c5374f779e0e3b0c32b4f079322265c47a889f1f8201b276ec53305f93b5e732863b0d8d3b0e443901514d918ee732863b0d9933762998edc87af1fac1c9882b02a215bc831800b001a0f5c66e4d9b8fd62e3c41785dd072531e6487899100da31e419e87fe9b1318ec0174d098fca019a673c33d055d1a8e29786a30fa932364869056989f219c7f58c4f18bb1fac2ed8c00989f1fac4338feb1ee62d7c8d44c1192be130c7394bb98f421a645dc4bf78e1200ba5c3ced7131d02d634380b496bf219c3f585dd1eed26261518b988dcb1cfc3724719883e44e2386c7a3191917163cf8ba52312070402584048a271c64581907f15bd128643884a0874f44cc1e89138870b440c4e941b58d9e190c8bc40a39fd61fcc69c80a300b617741c881131f7e3b0c41a91291de20e1441b885b10c61c541d381b5001a188c1528321064e0ca48c28207031a064c1a891610ac20bd4888841f058e198c04586690d020afc5788af721a62bb215fd17917ee164c8029165127a24ec5bf8ccd1322163464a8fdd14cd06d608983910bba016402d87f31fce3f1426f829f0ad246140ee906a814734e47f580a30d0e218c35d8467016b1cc486540a3816a028a05bc6210cc102d669c87f31fd6219c1c48ec31b3e453a051cd390fe63fac8de80b50b76176c05b868f0d021a346eb8641036a002c153811500063fe436d838f1112367c1948c11106e216c3e187cf040e144c8bc82c70116028c5fb85c522f2401432882bf20be2b22328cacf14ce2b8c593862d148d19060068005083e1d1c6cd41b59a7202d40698feb016e1a3434780430d0219a42ed85bb237a1fcc0da838f1112465c02a8d9f0c4220dc42d87cd0f9e454c8b4919121c612d427e85c595d62af452a8ad315da18b451b44fda2f217148b184fd16fe264c854906c8b8b35944c8896111ea13f462e8a7a89fb318c3198a53035629c20dac0070ce238147629039129a3b942ff800f0066130c42c8f4912921b44631810d9d3233ea05bcd39016a176c8de87f31fd606d4086800b09c20a9c08a80030db61d1c1c788891b3e0ca46088ea7106e216c103825f04ce09ac28986650f12185c20f82030ac202dc27e8af315e2295457b8aed23a219dc5c3890c8ac30bd44e544fda2f2045415384e1227e0344044808b200a10548c782bf98ea26444c9893b12e21ac42288fb50ae213a2101c2f3040506d631182a5000a46043a38560821b34e405a85db0fe63fac086861722be45ac89c9153000e2e8c1e5866103ae4622086cd39016a176c8de87f31fd606d4086885b057e11761c78d9e857f001c3389039057e2164007410da37a)))) (q (q (ReplayFast.packedGroup 6 0x23ac19488af02d20e82016c80d14fd008e4068a70802345fc3d0830905fa30cc8a980a90c423a44497890b001e00b40088023130e25cc4a3898f12fa33f40b5851d17ca12e2146cfeb0fd61de426c87a10612004c627850f0a661f443e98c5d1f7e2e14416899b238a25340039107207219c47728a0d22f245fc8238715133e3a44007802d004605ac1e786750971035e3f584d90f423fac184858f00260b4462780d700ce1404283917922fe15c4045828d0a360bec05283ab087e382c213897c887f1fac21f882f121614b44a244278bb6382c7d9880d12890eae61985590ae2313c8bf91790bba176c2dd801305a23fac3d084d90fd61f3c41288210526432c3cb826b06460ca41d5906d10022d2c5848ae316662a140ef8ca1195e25421d5c991132a23d44ab82b114f22a048aa8a6e851b13643d085010ab2431c28387eb1fd60c242c78c4f051a1a3c17987d5223220941538292851b1fac17e82b701520d3c36d85fe81af17742ed87eb09b21e847f583090b1e313c29987d10fa603143a3882b1746000c89c87970bfe0a4c7e282f31cc5031668790ca80273fac3d084d90fd6004c06286170d0238841fd879b09ee44d4042915f032a44746828662818b004c3d08feb038a3cc462784d90fd6399406b853309ee13ec89a88d501f203142b285db1a0a0a343eb88c517ed0a360e2804113fe30cc32085bb106e216c3e69179232244e4146879713a643d4845905d165641c455740c589b2004c73287eb0f423fac0e280d709ee235429980411e62313c18491c31d2e27fc68280c481af1f643ed885b17ed03163f584d90f423fac1848e65189e13dc7da85ff0e8e0e3c02a843f0f9a281a009c7a11fd6071426c87eb018a004c30b86812326190c3eb90c710b6142438784871dd1004e06287a11fd607147988c4f09b21fac6e280410026145c06b868f1e1e1f5c2878427106e216c02c91792322441410e87150cb61e6c8c782310ae214242b48e350572081413a8c2d075619d42cdca8d0adb1efc56a43ab8ec634fc4bb83ab1a3108c60438993132a265c6668957113e08c45618ac5157619d463e4231a11608c426187610bfa19d40b58a3e84632a3451a9057154d08763f5883502a2418c2b783d1140d035e3d08feb038a004c6e280c5189e136406b87d90fb6019c28089f10a0e20dc8bc91910ae2165c04590f5231e313c0438993132e333444f87a11fd6071461987eb189e145c79884d91406422c10e806d13ae08c42b684f980b21fac41a815120c615bc006862107a239b2118c7eb0c8224148308c3f0e8e424c31083d122cd035e3d08feb038a30cc0098dc5018a3cc462784d90fd6143c11885090aca26c40458451106220d441b885b0e2a45e48c8918f01ae2b0c5628abb1592130c1e78e7281af280c6168415079e3e8446389712332035a118c0c50f423fac0e28013084e016461987eb189e145c6e28f3109b215c42cc84f922f245fc8c890f504621f34418882d02a21c542b784510b36299c5a28b33192a2cec7d0459b9866021c4c98ccd12e232542c68b9714b908c68c7919122fe45e461980872116264c6668231122e1e5c80486610adb1c543b08c951cb108c64c98ccd132225848bf870922f205f41188c39001a188c38a907c884f1fac6278feb0a2e1e8426c89830b36165c21345178e8a351a213c7eb120a1d1c849882d04da1f343328b9107e3188420f41c590c60cb2009c7a1189e3fac6e280410bb617744ff85bb018a3cc426c8c3300261f640338501106e45e42b8919101d30a3404381c5132a2b0c55f80e915750716043908b132626544cb8ccd12ae227c887828318f62a3480c8aa680271e846278feb1b8a01042ed85dd13fe19042dd80c51e6207141f889d71aaa17fc02a801310b62062009cfeb0c421d1c12a850f189e13643f584270f9a367c136866707a2004a213c62109b20e9c009c56d0ae2431c11990f522fe30cc8c88a0300260a363288b328027021c8458991132a23244928957002600942fb85f302c605a46d441c59fd6176c2ee86410b76313c3d084d90fd60714146800b0006107c28b88c51b3e0da48bc870922fe29048c790c70a12022c2138aa5151628cc53782d72035145e7f58747189e1e8426c883710b61f341b487090cca099c1308253218e142404590f5084f46448bc8a03185a194482f8f07110e065c536428d8fd617fc15480550c421e6a062cfeb189e1e8426c87eb0612031430b86811c421e6c8a991930fae14cc1539189218e145c43188210082371c14685dd03ae4202062cfeb018a176c2ee84270d7602d2213cdc5018a28443d08c4f1fd601042ed85dd13fe1fac26c83091e62109c8a989d70c4201542ff44279b2617742ed8feb189e13643f58427054e045400180890db61d1c1c780a7105e3a9c78b44278fd613643d08feb0612071428785dd0b76313c2ff8747071e367c02a883710b61f3431083a7140e198413591a3081e072c2138e370a11109e3849179186615c486382530652320c4008991132626544b088dd199a255c577842715962c8c6538a44884f2f04317842715862aec6fc8a32884f280c8878cfb050633140f6842714e12f0658e8adb1bf228fa2ffc5dd0bb616ec874894d141a40e433885ff22ca3b92508c7a109b21f64280882505260a9c14f911893ff) (ReplayFast.packedGroup 6 0x9b420f866484eb016c10e423183be2d5402941df8c42188c02941999696299c64a8ace831f47c48c74103a2f22f944b680e9232a34645cb88b881d32d2c5a28fa11665035e4358f7281a323cc5f2808722e22cca062c74703ae1984036c3f10cc9015e55d8a8d138a294a018cca10da639aa009c7ab0c2e0fec81280130f35006e31091c080270a9c8af40119c5a1e84008852f1fd61a343ea885b10ca20dc26c8e29139a0b447178c4f0fd61504009801b0d4e187c39d8b7d0cbe198420c841b032a00c403d89ef0102141c28284350ae2431c4ec823322520dc45ff814b01de463c7fc90f500673ddc84589eb1316265c67388a1113e01b419e8d8b020628c200dc0131fd6313c3f580570a2e015c0088feb09b214bc71487a10d1a1f5442d8e2f22f2004c4328837139a0b4462787eb00660f6c1f98ec120c6006428280f90ae2431c00d8111000617243a3909306e22ffc332843501de4644062906b01a22b3c56290e314a103468c7808713162284068832f060d034655790e3149d0316384917906d2463c7a2855f18f2067c4cb88f519ce227c4418aa480371e8429784d90d1a273471487d5106e45e40198ec10a0a431c2b883f320c60064681870905a2006c830862322b606640c78195028e0a843318369086a094c077827521ea422c8c7855f132e227c0369005067a0e940b58d451461015e0088feb09b214bc71487a10d1a1f5442d8e2f22f2004c4328837139a313c3f585db0bba2084865803307e6015c02a862322b6065433040578f4214bc26c868d139a38a43ea883722f200cc76085050ab2172402b40b79b662f0c66240578f4214bc282857107b638a48bc868d0faa20dc4e682d100ae1e5c0448d930ac23e5c05b8b4b159e2a8455b8373220502de2af899112c223d46d680b713f22a2205bc7bf1a622bfc53a8db314ad015e865879b227219844f78081086a075c7ae82fc80670b4429787a109b2140428385710b2e022c14e844f1f2203947ee40138f4200442978feb0d1a1f544328e2f139a13643f58309002602dc3bc803300b61d1420d90cd1862281c0ed8797228a015c7cb81f5022a034422584ff011100ce26c899b003703141f9801b00661132062c4d90a02165c3f7829d0832111205bc0130fd613643d08feb06120044297868d0faa176c2ee88251042432c0a782a7022a0a4c89a850080cf2a8482a910280332dc423890630092416a008cfeb189e1e8426c87eb0022187c39d8013003a176c2ee8019206a34142198dcb0c761b1200ec73b0c3e1fac894851713ca107c7a4865f101e09b473640198022004c7f587a109b22df439d861f0fd6176c2ee89d90c8240d42848ee900f6200a009cfeb0f4213645be873b0c3e1fac71e8889054e11ac4f090e908d900467f58c4f0f4213643f580130022185c340879b003200741fd802d0a2e418c6828719010a198c02c9111201100b62ed85dd0e3100763d084d92326192486382b5031e142403d82a880331fac3d084d91fd6185c3cd868106123c448a982a722be0fec8c986490c86462486381f1202214243458fd7003900467f58c4f003200b400c801100263fac3d084d90fd603140338899169e002c00686210f363aec17982a880cf004c00880c5003239947f58c4f0f421fac2ed85dd1a0a44e40338fad226a42a402487d10e4a1d1c01140199fd61e8400c8f23002239940098feb09b21fac06280b70ef22d3c31091c1051502de0098011018a00643f584d90f423fac1848e650bb6177468280671f6a02da062c7cf005e1f9438440b78faa44e4410862100621992033c5970b323eb4384802f227100663f584d90f423fac18480111cca004c62785330fa214ac3e984f718ba3efc3f28fb52386341406291390e2a1d1c3988621129a40e43388ee5208e17fc8bc917f001e130c33a889105e6402a008cfeb189e004400c802d90c61a1c3988022803300442c780131fd6313c3d084d90fd6006403385010a0e45e4384917f0ae2431c045802d0a360bec0528369186602dc8ad8199031e094c0be805d00b2190205bc2a90f361884853898712fa44f44a2402d89b21e8400c85010b2e141c4f8801100263fac62787eb005a145c05b91191c6a002c83140b78f42136415b80a90f36456c3108c3e805b13643d080190a0215c403380110b1e004c7f58c4f0b76176c2ee802d0d1e0bcc3ea91191042002c001841f00cb075c332402da32245fc8bc8c3301d10066008858f00263fac62787a10fd6143c29987d10fa63174462917922fe464401187150e8e00642b891a90bba26c4418402398ba1fac416882f0bba0e4c13689df17210066118918e80233fac3f5801110c6119c34387311f7e0312008c7eb09b21e847f583090b1e004c1688c4f01ae1de414680670a02141c8bc917f0ae2022c008851b05f602946198a1303b61f3c00c8b4b159e2c9c5718a6716662a140ef84c319f632bc4bb401980322b2c5618f43158900667448857101a1c5405b8944802313643d0858f01ae0a3428090c70466141c0458571189e019c8bf917900260b447f587eb00220bcc88c8e35054e30dc2b7900d06e211448c7916f21ea008c0168065074219d400c43a1901a29e2032c80d14f5006626188970e3a0bfc67e86391f5e33b44c9890d00320f9c4b880650d62081c0c48215081a)) (q (ReplayFast.packedGroup 6 0x2a5c7d08a9c8bb717b43b445b98c860a3461d90b9213e06e48b5856488ff1b4c44b847f0976130c1f78ba912321abc10888b08b07190c85c909e89fb2b8c6f88b32896b1cc4435882c887f1e2431189d2884f0cac1ba82111f3e374a13ac69104ea1e5466c916a87570eac564441382d628d2145c003001d080e31181d52239031e8249140810b2bac5b08b1c801f3b143388007000a3b944a689491be2003a02ac7eb002a01640088e2d1fd61d1c051909304da031c02e808500aa157c7658f48810b3fac3a3805900ba1e548cb86610d1a190202ac05d002238b47f58747002a1fac849826d00b2028c06380651a022e3c8bc826307160dc400c906301f23ae402a868d172219943c487970c4634c487a808502372d2c5958a9c818b1efc55f408581021a34042918f1156447c5958997145e29ac44f8d6304060b444e94085a086272c2b082d12206447c5958a6a8103104c556405580b23ae402e8747212609b4032882d1a022e3c1c58641018a0a2c040805500861f0c3e780850236274c8c88d6107f213f425a4413964e2a545908ac3163a1b5c595440d8c2e423a1d5cabb18c62b121d3caa718c62aba182c7ad1995053e8279124818f002c310866709be0f4483040658c2e437a013c6810c2e44e200ac0150bba453a00ac0110fd6005444487431c5a3fac30f814f1dee3cf4433885b04d2196c0138dd70d2a460c346806504d6138436289890d9e221c4cb889f00e2144455f8a91160a406452b407195860c145914027802a38b40088feb04d2053c79e885b10ce1fac77b8889074e34c40138abf10aa2a445828a57065e3ff2013c3a70b7600544448e2d1fd61fac0a78ef71e7a219c32d8d3121e637341978feb04d2187c3a18255060a161446f8991132a265c49d894312ae227c8158dc11bee3acc2f985f707b6015c25b84bb214a05ac346840f00ca143403887bf004e031a182ca9514b60dcc1829018874f00547168feb029e3cf442d918e860b0c1448642698c3e1a3c372414f9fd6187c3a185dd0bb61fac136826917223d24366868d20ed00563f580151c5a3fac4338f72821b0f8c33b80171f8501963a3843f029d00562ed87eb002a1ce47168feb1dee218c343826d04c600b683c8bfd0cca3ccc21b8c3c802b4644716802d002a01940868aff0cee295a086cc6f0cee086a032c0110b7638b4051802d002a1fac2ed8feb00ca02043d18561227e35840868d930cd21d1c179870d084e216c27082a322f22ac4044808b21ea30b420a908b074e2a4451c895906e60b747928844874f1efc550832f1fc504363348aad154a2abc518867702d6293c797885b0e1901960408d61021a0194596410d8102160c6b04081818a30ca00ace2d005a00548c8402d80223fac3a385dd0bb61fac3cf86810c2e372c0168b910cc2367c0eb81d910b637bc8cb8d05086a10c43cd814f07fe3884040808500f60bf48f080ef026e16e200ac015082901965598ac914fe01941d58a6080cb0a0c19581ab05c6279c5fd8b4506e2216c6cf40158cb6004471680a31fd6176c3f580150f4601941d38dd680cb38b40088feb0fd6176c2ee80a30cb600543d185bb021a1a342b080651a62104c50e89f315fa2afc57f8a57152228e41b9840d21ce367c486885b17ca2562209d0f304361efc50a89e3152a2934517816b081a367c42d8aa111561614715440d8da20dc45c890e7081a243c489807112c2255c20940659c5a00447f5868d0e8e028c5f982f30e1a075c03284390402216c0cf9179185a18c45bf89931a6243d47e8918d10a90436062810d15fa2afc57f8ad514ae1b4463182830d3b3a6463d410da1e6086c36887bf151a2a545268c630986043200ac747002a143c6eb913f0bfe1a5434e8a75157e2bfc52b8a9106561b441b98ed88d3b144483f4695955a144455540158b7600542c1cd310756160a2c3ca7515fe295c4f38b088b0743d421483730f7e29d457f8a57065646d2214ca9714d602dc52643aba1ea1d1c0eb90950f123e941d583730f7e16721d5c74703ae42543c48fa5152a29ac1d5903f10b62a821d5cd171b3e28bc1b88e48802b031400a8a75157e2bfc5e48aaa802b0054030c7bf15190056879821b0da2318c1f4896512be22345ea892912ae25dc00a87bf192201844f18a950b06161c1d584288cb700446b043a78ac244fa016c7a300223fac3a380a30bba176c3f586810c2e196c6e58b91005a34146cf84df074e190c85c885b17323f5c84f8ce08bff3e5c0eb87892129031634780c488271b64318862f1eda17fa1d5c4c3082631ec1d585fa8cb7185c749868303b244e48cb8419226118e605d850c80cb1a4403245ff87c6005a2e4cb21163a29e46628a5a8b2f088c57942b7902a0adc408458fa1062baa2afc05900ba44a430f8b9088c311842b745598dba2a02296cb2f163a28fc52e9187135a2b1227fc69d21d912fe34186172171118625483d120c5045e024846100a6045a23ec6ab17264652236c617201911ae5a58a81066a2ad2233c7471fd510fe2068c48886711f423c85f2884f1a440eb814f0c461982206c6210c4601521f8c04301d90eae0b18bb087430bc47ca42b79a5639ea15ac2510d290aa63d384bf10290a4e59d8760851b185c8998d030c863f5c85e428b906a145c145862117210a2e41a83930a2e) (q (ReplayFast.packedGroup 6 0xdc402d8d7720a2418c23084490c424294331803d03ea1c348c8859d0f621f5a040c0111c5a028c007828b16be00543f5801910623fac416873122f243d438a815100b602042b881fd22e615a4228879509be13840818293222225dc6198198810300447168feb0fd6005400c882d0e62003c8bc828b10621c546eb80a316be43d40a0805b0a8211c41cb908b01021e543c5879909be13848888c33061a11448b981dd2162034415f819f01d222ac4c88993132a258449d8ccd12e2255c31984e70b1a018c59789fb15b60f7423f40e9a2f22ccc5a58fb115c503460e48de718d62cba040c0111c5a3fac3f58015003220b4398800f22f20a2c4188715014611c46eb839716be43d40a8864f0ade114404090750656031e8bc87150f620b8423e8b088103004471680a3051600543f58019106205442b4800f16be0774858856f08a2016c831800d1fd620b439891790e2a01541eb8313038601a6347870c8033003c00880191ac2422c2c2918e8033004471680a3001e0a2c5af886322f243d400c84e10f321e2c06388230e2a3fac034868d002a1fac6b080d10ac244fc8c8908b01022ac43e88f9105e6463c8f889911326265449d8ccd12ae139c1ed844f096e1d9c2fe8283210903460088e2d0146003c431801905162d7c87a84e10f16031c411871500d23fac00a87eb031e03e404089cb1f4a0b448c8919f1bce32f48f8899111ea1efc4fc408180b6033c8b0815b009204dc1ea4019801e38b41458b5f0022028c00a87eb003215c42b480f9010247246b08585231900667168863002a00443f5800f20a24134063806922f20a2c5af805b01463fac068801920c603e4088814703be014c87a821d22b62e643e387c51aae03c4074421da1ea1e34150818f8e2a45e40748fa52322379c65e8b2b08522a6a074cd31231e31e4595893b2295034638a868d10c6106431083d9088a114429c8103121a43d48458d31031e264c4b880e90c82415c5218b97147d031e71680111fd601a4346886305162d7c02d800f014600543f58835043a09d41b881510f2a1e2c3cc84df09c219845c59191018e15c48e4875122920f54024836d1d9243cc0498428818f464487a8d610d1a031c2b0913f007e34748c787d123e2264449d84e709d20f6c045844f05920db414e40c781a224346988093240629aa049d0550f7e161a034c00f1c5a218c8bc828b16be016c00880a31fd6015400a82b50e2a024c3ca878b0f32137c2708053083e444461980690ae245240fe822f0b26031c07c856708a2040c4bb8199833232542c28a5a818f164c0638080845f304c57b40698e2a028c8bc84710b26375c1cb8c331fd613e484580c7061a03e4228856703ba08bc85880690cc62e2c15f84fd8f7e467a15fc3b31d9107268bc84fc80d31c542c98c331bae45e43e78655033a0724034808b09d20afc49e832f199a066227ec8571bcd024e15a8715001e38b4431917905162d7c00880a3002a1fac0498571229215a446a80f908a2020414980c70b25024e0088e2d10c6003c8bc82b50e2a13e46eb828b16be05040518feb0c9e00543f58471072e164c84580c701f215bc228810312a2018c3df89bd13e60b845828aff15aa2c2433a809289f3450454e411b86e60b4c16740c7a2f2046c8bc80c7165613f45a2447195ee2bcc576859708e22b4a186c59322f2040c4bb81990b1a0cbc23e42b59c5a218c1458b5f00b6003c0088feb002a1fac41a837102aa08743ca878b0f32137c2709111083e010c333865f17161f343e78a171a3a0c3210ec05b1fd613e410e428b8ad60ad4716801101463fac02a80150fd6300441680b5000e001438a811705161e543468b908ad70ad471680110146015467b44718cea225a08bc00320c64184001811708e10e5e55a8aaf156e33d455342b59c5a00440518feb00aa00543f58831106a218c38a874517460a2c0018007000a3edc346915f029e1962007ce2d1fd600543f5885b1a0220c4600873b001e054415a879d0d02185c70e87051b4e287c2ab42b5801e00447168feb002a340439d87eb10b620c442e83970f32137c2708053056a15ac5bd83630b3d0ad63ce82b48ad738b47f580151a021cec007885d0e2a2d7c1cb84e109be014c3298b9d233e086c8cf87bf20a50e5e00a87eb1c5a216c418800f02a22d7c32980111fd6340439d8715180221743ce80a300aa0e5c6bb83d70ade15c45bd856b08a2413c1b18d690d9e0c4c7c290a48627375c14985932116165429e87d50cd21a3c61683130d5625bc49d8c910b35165617a8c25058219a40458dd709d224dc49e896b0b290a4e5788af315da165c569867505263e82007c653002238b47f580151a021cec38a87eb10b6300442e80a300aa000c70280051f6e009c007868d029e198c32cc79520c1194e7168feb002a340439d87eb10b63004418879d0cb22e8c32981510faa118426f841f08621f9425f8b7b1b4d1f960088e2d0146005472a87eb10b620c47f58d010e762e8c3ce815108c2300426f841f1c1e35841b8871510ba193c698908b0ed21c9215acfff102a0ad48b9472595162a7454b9049145e39245358f850e4a29323b4c6e511b203148c587150f7e0b842ce86d11f0a295c392cd3b19b6439a372c7bf14711a5669d8a4e8d23185c33f865e8caf195c59346419536) (ReplayFast.packedGroup 6 0x560088e2d1fd6003c4328c5d0fd6174c00c8113014622042508ef11d6e02d403380b5001e38b4778801101461fac2e988651fd600641c98eb700e20054416871518ba2204250811322f2196c063878b09be13843ea8535046230cc87a80932321031e00780111c5a028c2e98feb1102128405a8ef10fd6219400c83931d6e01c400a882d18ba044c32790630ade1184006862108a2198c0ed870d23ae031c1eb40b5801e38b43f585d31fd6044c8c88011001e38b47f588810146174c25087eb0226219441687151de200641c98eb700e20054334868f0d0202048bc868d21ea024e7e885631322298452e8a5312c2318a040c22f15e500563f58e2d001e174c432882d0e2a00447f58c5d0226028c44084a115522acc55a86d30102019c71680111fd6028c3f5800f0ba6044c432882d0e2a2aa44408ab3156a1b4c0408c5d155e00543c584df09c21f5429a83a7154e08c44af867512ee2be200ac0111c5a028c3f5800f0ba621944168aaf1fd6044c38a8aa911022acc55a86d301022a941e7856f12ee1144081847d0e1a0cf400a4081956a19a434786810d1a2be474c83a680e3003c71685d300223fac05188810942463a033c79f177a185c1468da70a6a15bc2c8834909be10148c940658d0a3a8202ac143023e05ba016c6d30db20434317402397ca47c2003c00f0ba61fac0038005022d00663a3882c802b475c536400f801e20dc3f580151c5a3fac62e8019004617745af811322fd008e0018007000a19c405a8127208d006641b8f731b3e1d1c136826322fe2e3c343802c802b003c41b8e2d1fd6317400a8b5f1eea46a200ac00f106e38b47f58c5d002a1fac00c86871e3a044c39880230bba366c4178bff04c630f421b86648033006400740538a1e370c6eb4033a116007642c91908033422c8c8885921e9005600880a31c59003e0088e2d1fd6006430f873b003a1a04330879f0fd600544168867001e028c02a805303b6064c0c586c518761b3c1ed8033157a2afc5618acf154a40ac6038f68806738b400e879f00223fac34080190e76372c051801522522794068841f0c3e198402a805303b6062c61d83db0fd6064c36286cf105a219c089800f006635246b0918f00ca45242c2807080cb358489f8cf2806738b400e879f00223fac34080190e76372c051801522522794068841f0c3e198402a805303b6062c61d84310fb60b441ed87eb03261b1437a86cf20122df487d855b105a219c1c9814b1d6e044c0078369027e022c8c7803300ca47248a491d700e2406c4d08a7280cb13b40cc4053802238b47f580190e7600746e580a3002a44a44f280d1083e01543f5882d10ce0e4c30f86810cc21e7c1b88113001e3e940ea919100a638e48b5898903ba167470d86c50d9e463c01987bf229500ce49d8991110e34c200ec0111c5a028c02a80151fd6006489487eb0e7620b4433800f02260e4c75b89e506e2187c00e868d0cc201948b98569109a11943cc84e103aa064c0c586c50d9e1c4c119804704a23b243c580a31fd61a9c2a091910102019c019914901261e02040cac3159e2a945458ac514a229bc16a8f868067019c01989cb05a202044c88ec30cad020647a8d31012627e2032c1dd1f1a386c69e401d801e004471687eb002a3fac00c873b105a219c051912913ca0dc430f86a7022601542a080d120ca0e4c20f814b1e92197c34787c30f9a1f3c73690090086007407a80090326062c87d8d610d8a347423286cf07f21c4c11985f121161614019ca030065006604080111c5a3fac00c86170d021e7c051800f0fd60054089805501a2041c5af80650ae21d446d380f901d22af48438ac281d307f48a4918f0f021b4c5954065802238b47f5800f0fd6005408980190f3e1a04040805501a2041c074861722d62d7c05180650d9e06d432283db033e06e40c88abd157e2b0c5678ac9159614447de4191a31e0e6c8f990910223066c4c84065802a38b47f5805500320204068810716be43d40088e2d1fd6003c3f58015022600643cf868101020154068810701d21e6430b916b0222019438a8b5f0282028c0cc918f0fee26444c98997127623d4666889f033a0cbc0e18d490b7244fc8c88a0303220f6c7de41c3a3220cbc0e18a91152a278c4d78a9b149a29ac17182830662109c6ff8da90ecd070e80c81b38f7e295a0cec617155a2aac544902b07b630ec2dc819f205229b20cccaf715522a3c5798a55031f0cbc80c8f250ff9044630b81d5036613fc322819d0922091438740658fd6005471680111fd6044c02a80190102041c07484e109be003c3cf8681051a185c41a806522e62e2c0ee909f0c89041e30b868118622e8c01340818fd600547168feb022603440088e2d1fd6006430b86810f3e015404080e909be138488a40e9802238b47f5800f00321e7c340828d0c2e00543f585650ade077484f81071b3226fa068c01101463fac3f58c5d10ce145a040c0070e310066716828b16be003c00880a31fd600543f58019106220b41b8808101a21e2c34687d705a21cc48bc90f51c1e422c8c887151ac203a48c788ab1326265c666889f02061c946b186e482071a5455740e98e621a343eb82d121ea383c845864f0e1a34c43b48daa81a338b40088feb01021a34051800f05162d7c00a87eb003220c4416873102a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142a34bc61f1d191a5651c8a5715aa2b9c5e88afe8d232c545828a81148a2c8c5a5851d0b7a05ac2bb8e2b19a11a164368f72886f10dc30546718df61a5a333cad100062b0232dce1b0d9919662d188148caf1e343ec46538f3e1a6c6c046418986213c2bb88968c7b0e24394442b8cf6226c4938c991ae610aa2f8c6450c8607c427b848f1ae9179630c86f10fc6408c32185e1891e155a2d4c7e9105d0d4e3f188150b52341a15fcac7105e12cc418424585de109a0c6c5dd048a156c0c6424586a61f9c6b4879d102a124c1d9829f0012091468389bf184e01e46234245808e04ec7a3418d86a61f9c6b4879d102a124c1d9829f1e96091469389bf057e04ec0c68f468bbb216c69c424184820b0a1d9c29f06a61f9c6b4881517762fb43838131076606e402645d39b9e0f4c33145b987b228e22d2ca9b18c62a5a2cfcbed0c7a15522cac84f0dba35322c9c16b0a5217f22c8c3631ad1163638b90f88b0f1e9437886191c8115a634285688adf092c14d456b8ae62f3a28bc7990f22145a2b4c6170cc5159e65882ae8acb1fa4416455b800634e22a0c6a117b5145e1c4832089db13b43ec44f985e60e9a276c7db0d422212191c5330f423e5a18ec3230f260c72063cf33018e4432037c27723461cd403744eb8fc23fcc03384d19a56045a250c6d51cdd11fe8568dae88e3185c6e584658b4a198a230c03f089d11161ae86fb10ee35a221bc13700d5109e3ce8bd2805f287c09e86250c96191424783cd005e26fc2db82430fc61b2a203c4db0f560fec2848a1f0c950fe6510800314510e162e385bd05532a8c0018a92847f1fb485a412382d2048c1d240b18fee2d646944087874e0bd417980b1051609d43438bb70f460f540438b1d16522a541548d21047e265428785bb12ae1efc1564087810e16ec69c823f874e0bcc1458687176e1e8c4318d210e62044c419878f0d921fb45638b9100b2443421b8f33018f13440258296810f34e41c2800315f61a1c3d18bb704ea0a2c05883a705ea0e141fc8d210a1e1cc443182f31a9a1b3c3bf877d096e17cc4a888ed0ff60ca42a5854d08a203e41fe8087053e1fb4192823f018d0ff63f48c9c87f33484287899512ae0ab21c2c3a705ea0e141ecc7bf145d0e163438bb721e614741ea83a705e602c41458687176e05ac2fb895117ca237c3df8aa31512218c39887ed0d760e1464043d7808e16d21eac81d1a710f3e05185cc874f1e8c1cbc1c51a710e4e6d18b5286d32bf4584857715f502c6058900f1a7102c62b8828b06d202c469c918f06ee422a1c2cb8f221a0e44252811e86ef000c1bb437d8c420f2c77143778aee0db2058c2750d0e2edc3d180151e3a21bc29790e50f2202c41b182bb100a3abc84484890a1102c63d1886f21ca1e4c3c888170e062fd438080b10a123d1c006840686db2a4c3df8afa86d30a2c69c85710f46000c43181c90fc232121a4c3e915190aa642087f719fa1b3c590861f0e561fc47768fef0cc10a2e34387a310f61c34145800d0c4234e443d86870e6219840ed826d04ee180c419428b8d0e21ec3868bb70f461f5429a828b05510c36192831f02a23c4a145c41f0c12017414542a98d0e21ec38682a906920da469c4293861a0a4a1b4c6870e621aec0ed866486931a1c43d870d05523b8c3c78bb71a721cc45c7882f0cca1764136839285531a1c31182a90cbd0a2670c828906f90c4e6d28aa0861b2c3c58c86d716250b2678d84eb056b2b8c1f48b3285272c3c5748a591eca2b5a13ac27505521a4213ad0170c2e1a1c3d18275037219241508fc7188200345db87d50862182420f828b8e66443213ad0170516185c3438bb70f461c343ea827508321074149852b1bda09dc154910c855b28e457e8ca7157d0a4e30b868705261984154c7311a710a4e14586870e1a09d420c8c250f461f5429e861703b6197413682770c0620cc69c428d959e15f455e428b8c2e1e8c343915f05463f1c80b87d504ea0a34297853505150a36304841f04ee076c88e428b8d0e185c8af82a31f8e405c13a87a30faa309429e843704ee076c6158d3884ef468c61e42758c2e3b843484265865e1ff212fc7bf15f9091e753904b064108ce3f385a3055108c60a38180845f2a542e08a9284572a545358a2f15160ddc544421d8a661e8426e87b2842b1e1c3c7886f00e2374440b87d7048e07e41db829683fb062c6e741df880214bc3d08e430a161e540458649033e0ab20eec1ab0cee1b744e741678af2059a0e4cc0b16322c9c2b98af683871a3c3eb419d9d6202bc4058eaf07fa3a920cdc157023d064620c83f5089105be3cb879907b1049e3c38f4e823f178400185e4822f124c2d8410780061784419410384ee0dd473340f79022123430a40e9894e12cc30940d181620bd429990c501ed031e14b825f04c60c7a038c0b50c86017413280710ef902d63218d7d0f0a01c621d8dec80cf0d744398d6880331ea443888131ffe169c75740158f3a31ca008c33d0506214478a839e801f2084411815a800f186437a864b037e06e41158485137d001610a86b080071fac00785d31c5a3fac089919100060014038885121e9001600a80038fd638b400785d310ca20b40088feb18ba006444080a316be310c00390410006001457a80270f2a1e643318f711dfa1a3486e82ef0709) (ReplayFast.packedGroup 6 0x4d63de8b10816b2c3c56b8a5914ee28ec36a8ae880e31a5453a401580e204d43ce886f052e43943eb80b517ea20541b087d5002a14e417e401590de1e743ea87d7026a02d45fa8297102a0d848728f7f0d9e00541ea82fd0a6e0edc5438b3515722b448a88ae4851f23d44e3408981122e1a09ac1351a7108ae1158aa2826b21bc3ce82971efe02d45fa8815026a0d8414783b688771efc53a428f851e3cec5c7428f8a8a180c14743b790de0afc21d4297816a1c0c375801510de1e743888d27076e1dcc69c882f199e122c3eb83ad04c6047c14b803b057d0ede69c80b50dd61c0c00a871110de0edc21dc43b046a122e4178159199d10ee8d4811f0e722e3a1f8ca7514ae3cd455f43b79afe2e0a0fcc3f10a7902d6437879d1022204c09e87d5016a26fc12487850c0a3744297855b004102d63ce886f0fae04f40258cc30b4e16ac24583b7211200ec6258366802b21bc3ce86930df6005405a878f0fae408c409813d04920edc4df848f0916342c0fc9088816b1bec349886f0f3a190c03885e1204501c63f08d38802b1bec349886f0efe005439a873922ad005637d886f0d2635f43bf87850f3a179400a878f0c2e1f5481187530c0a330c0018dd10a5e008200ac6fb10de1a4c6be877f0f0a1e742f28643189a155c3f080710faa1d4c21d80b50a56181400a426f84de09843bf45d98fda219c7fa45d794c6294c52e8a2b14aa29645338a6107d2149c89645c5a166012409b907a8b0f20c42b4c38d23511196232865e8aab22741a644d585e21552267ceef12f6211208bc815022e204a1b2c36509a90d4e1da8353143e0062209ca751b6a171c0018a86805f161c0174195832a1fba032c61705e606f40328205049606f476f4405801a18746ae435f88262aea165c617037a01945f688090aa9085617790ee80433ffc6ee8812802b0084165886f0d261f5c3ea86fb0f1e190c32287e7102e348c10a8405002a0f2c0f88568859721bc2e2852480431a4c43786fb1ffe204c0108bd906be123c2458d0b0c860b2c21ec61d0381008637d886f10263ffc34980211f060d5486d803b2119008637d886f1ffe04f43498d2306ce155c126861b0042342a038c6710df63eac43786930faa3f2c21e80b500e20a5a1d9c2a105462e1a1b1c4cf06c60d945f683b2899f1f8442f85d6887b21d46929089102e133c75743b39a4a2452003c3b30fc61bc41da8bbb087a04f400345d79ad220543838d248b8b185c34386fb0c8a21bc5db909b1d523d0439a90070fd50056358828b05fa00522a2c5d70bb111c62a2834c883b185c8c487d705fa383c23885c5083a3412423c4e32049211633d8e1090830bd429b8e20896712cc08f482b90e62612410c8650fa91ba630c86e91ba91bde1df83c504c60a62017c7e30c321bc45dd8fff027a26fc126802f1cad161e3f186f71ffe2e2424785868bb317648d442a7854e2e1a304c41f0c12300a40cc4af02ae46a2407c00d0c46373a406c7a10a5623a21c9cb5316522c6c1c988059a9a32d477a48038c32190c3228d531352383425686c4900308a430c8643098e38347ce47fd8fe2186471e8cd71bde0a9c1fd8b868143004c6f7407381b6037403980a08fd744743318dcf1a0a434230ac7770eea18540a6860a8efb0b8c0d58bd68a4b1a048d58bbc899b39fc3fb43e1911e0f844544439853e0c920ffc2fb03fe010421c844102dd131e3c887950d8a12b436544878d8a1b34243846e88e720b44178d1102b246a21e7c2830cee07a21ccc53305ea02bc07942918a661e8417c87da81833b4451c40bd864a0c7c0a883988077028c2d785dd2116358405185710b5e063414883cf04061a843aa879d03c61ff489f90f5017a2a4c5358a2f0fd629a404d8edb02d6348449b8941178e14f446688b712a2108c26680dd0bea00ec2398a9a817b15c405185af031a43d489f879d05fe35bc3df8afb14ea28e488d809b02d63b4449b89411b7a233445b88fb1a42149406e8e070a7a02f406084230076228c46781010a9911ce45289350a9611cc22a84c6899b1f9c375872d10261df426690da8ffb028c2d78d5104051fae5358a2f108e2a8a101c2031fd516c63df8b0514ea2afc42c8ed08407028c2d7879d0fce1a3c0e187d505f614f469c87eb040632044188d9f0e8a047c0a985b1054a1fbe271915a8b6316bc3f391b11f8a188420c87990cc636dc0fa85b121b60a740c884d59a56204a101c391071e46a43a28203222e300425784a5003644bc0fa84d508911fae347873b19e209a430f8f3d02b230c23f2c97b0be51f0e060833b17610f3e2dd80a30b5e1f9c1e78ccf106209c41c891a90b271d147f5434d90b2130c2c94291814616bc3ce834d184621cc249829117d61ece1c491568f17255c6fc4781869621cc81840a7814e2e1a3b4ce751fa62e1a3a8cc071e351c7e38f817e8e67022c15d8e5109d11b9e3f882290dcd13fe2bb8e7f1a990ea61d4910884e7137426d8b870f161e5420084fe844b46a40ec82250e7e09ca0e7c1cf2351196e30f873b0cb63d22395c61f00ba1cf47e446d98c3e121c84b86d88e532f7c392c8671a71138639d8d3883f707ec1e244df89c2137c5c34705952615cc54a470190e62f7a36cc6b30cbd1b560d582d5194a2f0c5d746b18a6e3c62285c7350e6646a2281c5030f16)) (q (ReplayFast.packedGroup 6 0xbdc035425990ca1fb43a8845d0a89001654b8a9b000a21f43d08f530d0e2fac196849f17be29341688a8d14d62a4433c85b312ce23ec4ed8d31071234ca100c5770a9900161008a8b06fe001417e8259152a214c0438f5284b325647f5400586fe0b441918a8b040228bc4f189af142a2a6c54b87550626078c35082f314d600144068a94800b0cf4429816b093a2d8c4c88993132e258447a89cf12e2227c31790c1034a362c14383a511de23c412c88e511160f841e48c6d00090dfe7f587a1072d0c8e19186690f420dfc29787da86ff0c8c54b87a1151a19b480b8f7a86472a2c54b8201145e0c4c1918a8d0cda2a644ac855b152a2a4c429852902d615dc6a6899512ae0e142fb432384022a5c19187a11c5e14bc551837f17fa36321bfc31305e629ac5458b8d132e227c41f8423067a28bc3aa887b152a362c3da837f0702078c4f18a1515362a5c3e0867d0ab625a45498727116211545ca43238cd21e8417e8a4d0cf219bc5468a990a5e1f5441b808684030c4c54b86151c5e3c0c5518a8b13360c8c17d82f5149a29ac19e820117190c8e7ef8a99064619bc526499b9e062a2c7178aa3107e1e847c5886985f60bd45268ff714d5185654b85330f420c4c546899b05f20bec17a8a8b149a29ac33c8c531d3e0cf47fb8d31132220dc429883f0ffe262454a89a50faa15c443486bb0c2a1cdc8d4499b9fbe3d4a079cadb14a62aec7fb8a708107020c03e80f293333eec3fd498f8a7a34b24c4c7a10a662ff24c3c8630fda1d44252847290d321a43f68d110a8a20b2189c7f513061efc189498396061b5c57f497d80062d4a435c3a71fd519fe2a28832871321ac3988389190109be398867f1c0221ac206826f200d205e367881681af1e1c3c4886b01ae1cc43bd8c308e23026c38849738c2e30a24acc7a10a563c624a6c34d085625524a4c27303a1251e340852f0802112c227841b0539126e3d0852b17c111e624d827b074a2d6c19f88a908f218ba4a2c37b02be0e8a2f1c5e30151226e2998fe08c8f19ec67d449f8f4214bc6e1443d83160702215c2eb006e185c44d842b1bbe307214ec401093e0a747348647009610f249ac8650fc20ee2497c8652185245e3d085330fb513d627a81b90231245604a82b29217151441849059e7a1fa4563826119e10f86318862f034a0f82475cf31023d23a642d87e1105d237e08c879a91b32c9c2618b4a91ab1a046f18b1e8973146425c409390a2024a30ed17f1ff511f6353847c8a2720ec28944cf90b2133a2ffc8531cc10046171801086fb00341be406d8bfe01b2151c73b05451456006861c80a7014c28a4845821e46c2335c859108906b633581ac8a470a8429144dd96ea0a9a1fec73b07f9046626d8118815302a45c3410982122e1a087c10f170d02960528b86822b04545c3407b80f62e1a03ec07d170d046626e8b8680f301e45c3408381062e1a005c00b023100260048118918f29642be8a54851b0a3456048c58ae6322245ccb19164e16f4584489d8b7a130c77a85fb0aee227245bcb010ce6295a088ca7716322a4c5608111202922ce5268a8d098633ea457cbef15ed15a63f488671e5620b441887410ad122ae3858c7e913b2c9c567816b148d226663e8c9515751a468bf86911595033e7d380ce9123190456a488f815a14cc077488985de219c37b488786e62402441ca031466294416f8a8a90eb2c2457d8ae718be353202bc057154d1d0e43287e9106220bc3a1854490df27bc5b28b8690db18343e8861084c70f1413183be8217042c5c3485f99ae0a9e15282a6873346a439e8c308293179c2de814922b90a8e30f89b30cb5098e1318fe8843b0a7c66a414980062c52069c0af05ea14cc3d0804301a232e41cc8149043a034c5e582a308063dbc66382c6843b0e6417a85331972052410e80d290bb39944ee8f5f0d85213616d884c86ab1f9c3ce85ad06aa2de46938ffe8b5b20542d68d06839f1f8430f873b1e7a220467885e109160e3c0e7811f09562e820bdc53705f23bf468d817b0f0e1a343478a251ead10765de8d410f3e1a0430b8e130a66309420e8dd90fd5215e29c868d0fb921563cf8fd4909b0cf4660456f981a0aba14dccbf19a109860ac8b90840330244e4414f8ae60fa433c8c5680bf0814100805f04c20a6c2b7804b0d96425c0a74809815e3b523c2c24f038e012c6e846718ce228bc53582e515150e1654a83851521075e3d0853305f63c3a036c68f00ba075c03690948f0319840f987828eff0f141de814b1e990a5e14b8a968a470bcc2914181830201da3a9c2fb03851d468dc88308d3b19ec14186d10d3a331236dc85b1e12308c1c484930f0108b619286db0459186e30d8d270e0e3e0239ac52119e902c633d83e9016107764cc81dd132102c636e80b08c3b1a6c30e471198161d4466844a79b0e35e472b443781d2129c21b46fb8df61c0e0a590b28df742cc2e2806a89a3134415b46eb8faa3c343ec46d5996a3c7a358cb4b159e291c593834d15c51a563a087432351187630e8fcc8ce335bc6778a6e8c371f9c86b460588aa22ca301cb0514722bf43168a568bc33cf467885a782b20afc08f43b9802a1e7429583b90fb1155e3da8aa2876f204c691802086c31eec52f4015802a1a1c7f5429794d629345478a2f17a22a3205ac0b51525) (q (ReplayFast.packedGroup 6 0xa5c04d81e2816f21940178018812300bc43288310f0e00666e18fea802f0a4c05b8865005e1e8c3ec82f305a220843348bad1dce03846988c2d01222a3450a89af149a2a2c5178037002e2a8400c8a8f050e2a6c00286a502f62a7432785450506214413b82551322264c4cb896111ba09f444f841103a605945b7428791023faa00cca91145e2a3428f800315260fa42be847518b624f454d892711023cdc54c401790ca00bc05b809115221e8c5d68a2f05262a3428f87d905e630b43f08015003224d414386cf002e2a3a048c0b7005e3b9c0628c2d10ca038401780b70f462eb43ec82f305263fac440828b1a620dcc16a87bf15aa28e45828b09160624d43688d610a4e024216ac865005e038405b87a30fb20bcc1688feb0516220469883130f7e0a5e52b8b050506214423f4293816e00bc3d1914310410a1e3d1835284ef1b7460d41e39a2e28e20bdc833158e1bea05bc0b71fd503de5808b0316121b5c1f840e18fda3204416838f0a8902de432802f016e03dc3ec82d11e823c6461680e103c60964698888114d62a6c54e842921e22a2c550817b126a0a5a07bc8650f0e0e0441740e190ca03dc3c3882f105a038483c40f7805e2084070c68f149902de05b80f7005e038441040f790ca1e1c417882d20f2038634781b2816f09646988881185a00bc43280f70f7e09dc53a80b70f0e1e7441688e701c102de12c8d31110200bc4328f191606038458287e11de6122c05b91a90d0a2afa13bc2d105aa41d43ec40f784b234c44408c2d005e2194474882f0f0e1f6478c82d120e61efc070cb09160a43c458140b581c203da017c349185a219429580b506e2070c6988feb11020a1c0348349005e1f846b080190d9e0a2c3d185350a1e0eac048c7e11866000c00b8ad515f62c0c5488a57160a0fa401b8c6312ba25944b3896b11422f54494889f09ce10bc2b888151fe60ca487a8307138a151c3ad8fa0802f30cc00187bf151a2a4c50a89e3153a29341f485a5006e22344b28967013202445ea892911c6139c1ef85710af6005c7f98c1d21e900be29583231a9621947f580b5005e0e2c2a2838d235230043c9828705de0d24440828b22f20c8c29a806918661e8c29b827701160b14163832907520d640cf84c90c2215c48c787ff132225841b142779fd60a1c145853510ca01a41a48c33110214ac287800305260b2449e8b7f04ee0d24295850f1fd6220429a8865050e01a40018293059224ec4c8893d16fe02d4017838b0a8a0e348d48c010f260bbc1459179064630cc3d1857d0ffe0ca4161819f06c718cc10d402f80062194287852b0a6e14d405a837103863fac4408287051601a41a4888321ea45e46988d61231e0cbc1f08851005e175c4868dea85431e8c15087ee86933fac143828b0f4622040e180b50a6a14ac43288550d02185c1b182ef080a2b1c5c88261069234140a5858310d90a1e05a82870f3a0e043df83239fd622041918b0887031ec454842878a6e16e47f58381038a0b443438015050e070c698852b0a6a14dc2878865000611745478a8d14d60e5c5e88a9688bb3fac1c08015110243643df832287030a1c7f588810a5614d4287919107560e0456a8ae7160629d457f809b0da2206a1c0c50f07010eae29b85b8870346443df8a8f151a41245358c61152d0a1e7f58881038602d429585350a6e21943cf88550c2e0e041d58ac705fa11748c782870b66464222ec6170d021e7c398868b1b9607c46828c3a8757185c340879f07162fac2b143819fd6185c340886510aa1e7c0e180b50a6a14dc3f0801510f22b1c17e8b9104c2052c1a4886d1a4a1c1c2f84349989a02ca13bc2b51ce100be5f2895f18360eac55e4007800e00ba05ac0b5038709647f540b59fd60d2422e82771a620e043a1852b0a6a14dc287886500060dfc3c787870b661f5c42a81c30cd211ac05a860114a629744638c5b14a918066438a2d05be29aa05ac0b50c0116ce3fa8d310a1e000c16887d30b661efc1cb46019496296452a8e95145516ce00181e308d602d4013c7eb0ac6017402c81d90e32009c24ec3cb1bdd02d624e867b03c602d42d98aed21e229ca2d9c57d18b629ec74a8a3e8ac7376c3f5449d95ae29c45698e95146911ae5898af1148629fc53082e71d290d261c087430f7e2a6c1c087bf08ba09dc69887430a5614d429b850f10ca000c3698feb06fe01a43c7834911b611ac4418d61151a2a4c5178a4d151615f433d80370ac6316c64c8715152e072c669446b85de2f7c42a8669152e2a3c546846b15250d264af8be518362a2c1778bdf10aa19a46c18a9706922a3a235c57d18b511761c087bb08ba323c1c0440580d21014232445d86fe1f848c6838086ff21941bf427784ee46421f0cb150afa1fd45708b4106262cbc1f48c5b09ce30cc49d8069132211ac3ff42779fd621943988be70cfe20cc343878f0c0209da1cbcaa1145e2a4c5478a4d1d2a1c345354381a0761d0c432832316121f841bfcd9f12150c8e12c8d31160614ac573800315f614d456a850f0afa0a1c1898aff07d2139c49e893b16fe264463187ff160a0cd41458a74850f09646988537147214ac573800315f614d456a850f10ca1e7c42a868105a23a5453a828b00d20bbc5828a57157e2a442158911203101ae43287d910421a9486185c52166) (ReplayFast.packedGroup 6 0x88c1428a430162005c8018d9116421cd457840b19682088c5898adf168e02c461a8d9104fa407a058cb4104462cb45308adf1d0a47ec8a38a7f0afa02c2142cb4104462cb438a828514fe0b9c4f38d310bb2433a142cb4104462c4c56f8285168e0a1c5908ee70a56451c2be8512850f15dc80f85c10f162652142c2231626005c6c88b210fee09f64ca89571dea2c0a111c84f10762c8400b8b46810b02148c7417b98da0f9c490408580560e74129868122f21a3c8a186691a72005c04289a7141e298c52c8a5314ba296c2ca8b73109e130c2bb8993132a29546768faf199a255c80183e7145605ec2948eea810b450c2cd8715005634e42ec8d31002e094c34091792286088c8c8871b0e3a09c451e900305f2072457580850b1e25945bf8bd51326139c3ff850f066a41d4675427184e20e7442784c30aee09f44fd8a3f2006324c5768991132a148449d89570be617f416485c3225509f62bb884f0b2a053c67689950356255c77a8ae7200630146968a2c84e3005c5868b0f14762dcc8018ae884471c548c8871b0e3a088c1b6425b8f7e2a4a111c6810bb234c411180170a1e14a46968259963a096453c42238c9e19a4031822284b30b9c8784223802e422a031c037109e130c2bb8cc9132226544928957085a380c0128ef51bf2018c1e38259082d06a62958ee6805700ac0afc0171a7100ae129868122f21a3c8a1866922fe00ac5a08b45165a2b7c5308b1315922c842ca84c323b500ae8bf82530d0245e434791430cd24644015815f164e296c58e8ac303ba29e20afc15f14ce29645298a510aee35344ca89571dde295a0afc15f044606a40798577161e1a7453b4223958215dc567415f82be2b145678abb1e0a29ba0afc28302be06a65998ae30d3a2a120afc0f3029322ac664407382922c12015d17f04a61a048bc91430d1e010c334871b0e3a00ac5938a5b15b22c745618073147a03440e4808521c501ce3478a5b05061a0458e8b0d13ee270c51182ab0cd20bac01b82230afa16042bf81a918ea0cfc44a88a9117e2d6c0af825b121e2444039900084b71a3c52d82eb128a2a52039c961119218bc2128072835300dc1758991132625844648ccd1f8618bc0d48cfa844700dc175828321c633f41f383e91322264c4cb89611192333444f8fc319f605940d4c1a9084a225445488bf16b6057c039402b808600ac5338a5914a62974528857716e6165452a899501a2255c1a68a2a805745fc8bc8043044627445138b1916662b8c567814f0986191c57b897912fe260406888dd124a255c44f8651148e307435890e70bd206a42bc857500564482111c2ab0086088c60585770b1616242c280d1144227045608ad7161e28ec261864705d605ac01b852912f225dc4648be50baa22f403942238086193c1118ac515822aec50c89e9029e16542618abd13222654068892512ae28cc77a8df9097a09662e18bb484470a0c111825905d615544f68ad7136e2b6c2ca89911326265c4b08ccd113e3f0c67d90e702ca06a46d4837b1165096651f8a3b146a1654261870b0c8d088e14187a300860bd40688c931322264c4b0893b199a33ec63d822315ae2b6c7e1819f1bae0b2404582c711660a7c16d847f1a61034617a853301a22022129c55d23220964001825284b3267459f4253a286464412c82530aba09c459f8b371622005c502884f0aee096c66442718e2e14ea12dc99512ae3bd4580425995ba1c5c56f42558fda0c12129cb3d16961c5c5a2423b8b12162c261896512be255c4bb84a11152338c0b0423989561b32116c6811b75078e3d4835d04c60b0a0e9c1750475070e07c854e837f1fb4116417d812606fc3d58bf10a0e0b141fd83b281271eac1638093058105ee3b0876b0472096c14241798b7a171c33341758fea268c00b916c82e7172c2e788b481d3100434c852f089e112c251829c81c31fcc05184d90f421e6a05bc7a30ac102ce153846c81271e5c20383b281232934546866b151502063f9832680df01bc063406b851e33fa017c1390639005e00b802f10ca2ef47f540198e461c8200bc02f10ca000c61680170e2a006403587a31dce2eb441087d90cd20bcc7f5888104b20a2c3a387451a6205f42a286fb10621e443f091790e1203a404891791a62020405980b7018a34c40499190816702048bc828d0afa024c58a40918b8a0384025809101663c82074c865002e3fac3a3854500d61e8c5d68019005e3b9c3a2828b0df620c43f0918e8123024405b40e1937e168430584890a0102de5458a9d169a2932048c0910ffe0cbc06240919322264c4b089710c6218bc0cf83db0a0e0aec12982070d5a4772035c017005e21940488787104e208403587390e6e1ddc8d4861302e605d4375406b816e219401780910f0e1f644108017104e1fa400c892f0d4a1d3417b843700d502de432802f01221e1c3ec8821002e209c00c87310e8e1d1434790b3235205cc0ba82fc8123006400b802f10ca3fac39887470e8a0dfc2a291a900b61c0a00cc0170032119c2a24019802e00bc4328091003221940178f5b00061e1c3d0879d1062289462182712352132c074860b072a05e401f85b7091e111a048c1c3016e41d43ce87a1002e024401788651a620a1c7f5864f0e621a348bc87dd05a246443d882e1157e2a445738b091d8e)))) (q (q (ReplayFast.packedGroup 6 0x372c20d90c9053b340413088e8806314bc71484010232062c61d402d8f821d22012c253232200ac38a80251a72000c018917f005a1e843cf8dd7039245e40a4918d0fee26444ca896112ae163c12d816d9dea01820a4cad516122b9c67a8afe805b009438a802b2322094c69c803122fe000c0b68b0315f62b5457e8a9116120da455f86d30986052453a802d008228e41a6895112aa2f9466685950c8e2bfc0328a5682932bf456a84c3157e0da45848b03032e0cf416989950ade05244ab819f1bae2b9c2f98fbd19ea130448e402d86d22c2457e8ad516060bd448b8dd7005a2b9c7de8cf507b6135c57f416d804a1c54015919104a634e4018918d2116018438a919104a6009469c8003005600c48bf90f3053a14640b685771dde25443df8be5073635320b6cb1302da1b4c0e4802d15d23ef467a83db161e30ec26b819f02210a768c880251a721c5401582530062463469c800304b61c54015919104a6009469c803122fe018414e907f0aee33247c4429d800626544ab825b20fe146444e416d96261b4c5868ad70986075c0698a5914ee191c385819682932c0c56a8afd16120da455f84c30da633244c98995199a255c323834d14ae075c51c403180061e7468087e104fa23a442d85bb06e205643eb811f05a2017424b84af234e0afc3328dcb0f2e188c0c681cb03b61d4c845850f00622c0c57f8a1d137a27cc56a8a39152229d455f86d1098619d442c816b0bf6254c4aa895b12c223fc666889f0c5e0b3c3b58d8b07ce1f0a018c50f07b2096c837803112b61efc5458a8d10b2305a018c89f0f7e2a2c546885902d6362c26183290bf6204c40a89511ace15c44768cb3064900b60e4802d15922afc55d8acf02f200c2016c1c91bae00b40a48af116262d145818cf51dea05b459641498392052452a8a5714b2299c7dc8cb51ddd052626182830cf605245848b1911723bbc4a8895511da33342a586a90c8d05263698148805b2b7c4f68a1b15a62b545298ad715c61c7438d8fbd0b7a1b4c7dc84cd1322262c4ca845708a6258449d88cd12ae13a42a68ead1eda231403a8759116200b47b142978da63532149c2eb006e19ec0b585290986232c494895701ba380c1a6808b18ed0a1633d865f0cc2103c0e58284851f085c86440258e2a00ac12980251a720a364338085205e3602042c787105e41e4416402584a6464410b802b0f4200947b882f717d62b945858f2d106e2d4c8df80848477185c75040858ab60e4a012c02b04a60a448c88025010a34e48458291047628e43df8e1484e319240c5918884770bbc168859b10ce2ef428787150bb234c430b86610396372c20787a1098608ec52b8a750cf600dc216892312562f9447181eb03da067c3ae87571876404c6828b0904b312bc680423b98de130c38a86170cc2072c207867b006e10b4491892b17ca238c0f581ed033e1d743ab8c3b1a0a12bc72a918f202641ba042c02b0f42018e6c08d38804b166c8c882170056018c5248a3d148628fc515800302f6009438e871b0da209c452340638b36018c6378a5680c700ac03180851a7102a63cb86230c4202a421f408582f641ca031cc3304a6193c8c882170e2a0aac0428b35163a2cb400185d9004a14a438e871b161e34c40318b32810b0aac845823b1a7200964398c3304a6193c8c88715004a34043f08f7511d22c0c2dd877b0e36021211dc1ab1866464410b823b231e15dc676423b87f208ec4be8b18847706ac1738715109e3e1c69885d9168e28244ea8b0b0e3a1c6c662823b19d9018e0318258851705ac2ff42878da6063a142c42d11c2326213ec79d10b61f52129d02123221c5c8fe419799a2065c6c8423385ca1c5419e816b22260e941b8875f106a16ec2fc4223817603e4044417b8f460bbc6c0416d92a21e7c4b9414f8c42188c05440b58f3a14ac43887d90b461f9c11986590772140c05a90da805700ac7f540b1953610a4545402b8d1a166c8c88d39002e1c54015885b0fc2122c680811f0d1a1a04347855b0162053c0c680d309d60afa0a7c669005634e438a88e910b61f842458d010b76193c34786810d1a005c08f805d092e02142ad825b0cd200ac69c80170d1e1a0438a88e910b61f842458d010b76193c346811f00ba125c042907f016205b454d9049149a2a5c535814f0d3a2a3c8018a8a82db19a40158d390e2a23a442d87e1091634042dd864f0d1e1a043468017023e017424b87bf010902c6334802b1a721c54474885b0fc2122c68085bb0c9e1a3c340868d002e047c02e8497010a02c483f8025882a30b463780170e2a216c3f0848b1a02047c2ad80250bb241cc34e90f4804b180438e84c30a32125c38a8d010b76216c3f0879d1a620afc1ce906f035633144ae896512ce23ec466892912ae238c157802506520ccc40a8571194217d43ae81ef006e28ec0b680fd0a9902c602e885b0fc2005c3ce818d06ca325c15f8da1102a204c44482ef02f50216021885b0fc2005c2ad879d143a26f456a8b0314ae2bec57f8afd15221b440a78ae7010a28e430182df157e1b6c69880b114ea3fcc73e8c9705de349c0bdc24b0efd02c629484c3198a25944b3892911f6380c25e833102f5021600b8afd15fe295c5e5900314ea1a7455f402b8ab6094c34091790d1e450c015808516822d145968adf14c2) (ReplayFast.packedGroup 6 0x276a137c349106e34e400b855b11a61fd4137836906d704d439d82998f760a621b2cb0d109e2c521a4cd39002e156c06188d317ca404c367831304de0d24433836486930d2436e8ac5163a392c58743659a722f9446980c320260c4c00b86cf120604d63f48135105909be3f4801710c609ba1b1cd390ab6030c4698be5066a1fd400b81c90ffe26343678313106e1fa41b18bab0e5a20bc1b881590aa6081c36286c70c4a12ac8d4846f09022daa1b1cfe703ed09be5d5872d026b20bc1b881590aa6047c10384ab0d8d030e2ad879f17ca0cd469c801701862c3454983630ffe263468a86cf106e213c5608985162a09bc09a436381862a4c69c80170fea1efc1b443599e7a15a4130d1a704c1030e69c8017018615dc84540c38f3e23cc5f283350ffe2634367883701863fac42a86810c8a0b447454353960a213c57e434995962c8c7258b1485332c7c4278b38820f0f0414c8ef900ba016408342d78556180452682d714550c1e0cf81ab060e296a191c6810c2e009a186ca37061a0b9c52a430d866a0ac45d982ab13b637d420443079e7e1a8417b82950a6614bc85f4305942a1efc50e42e5897616fc2f942df8c8642e438742d58b862312167c2c90fce43542d642c98fe220445bc8814814b029428342c1801a189c0bf42a186ca045a147c35d03c60b0c38f80591fd103060608a74851318643f18a010de2354c3218e0d07fe0fd402e8f5102fd07d619581f4817f186434c80bf0de239a2129c2530b29096e3f882a70f35094e3a5899084671b740d589650c6108c626d85050a0202b45b6836a842f156c2e6417d815e05f206dc16b05d6036a0fac28917f5070e1fd885e833305440044193853e21bc1148b770dcd05fe36286cb095a11ba05ec31f061a02f41368660825721fc4c240bf977202fc81388848187185c7f540bf977226e444282ef05ee00fc074407f818602fc5ae406d90e60bbc1ae83bd078a052c1d7817e805b0a4c4bf402b816e034a012c217004a005c5518217004a005c69b402584a6085c0158715004a00b45858afd00062bec0368b090f3a34043f0827d10b6383c2dd848b0a5e2a4451c811f15ce01748d390cd0ae6188c0ed80ef0e1a16c2036c02d042e2c2c012825300561c5403f806d152101fe0018afb0bb2219c0bd8d31093e02143eb805314ea2b9c8ba82d11d2a28e2036c02d15fa085c585800315f615dc8c8884f16061b4c38d871d004a094c0158715157e01b452b812b031e34c43f6820300fe198486686230c4246a41c8884480ff076c03f86230cbd01fe20c83b30836295c16d828300062bec2bb884f16061b4c4f98a1d0846076c8d4819302822d6c48d807f09ca00c457f829708fe438c4c58d3107da23343f6918103860c9a03fc003054211fc03f412b805a2afc0368a5705b646441418afd042e2c2c0018afb0aee213c58186d30fea0094129802b0e2a29d419e81dd002211fc57f856f06e234c430b8dcb1d2600c40cf87ed04063ea420c84a680db00b455f8afd042e2c2c0018afb0aee4644427802504a600ac38a812b0a723e5c17d803d00da1e2483a91050cbe30c463381d50832033472d412b957e2bf4585800315f615dc4278b030da61fd44f989bd143a28e40b582dd025641ac5738c93227e3ef44c88995132e21d41ed896112ae227c04c84d70bfa0ab457f875f0eb2170c23c412b85ba2bf40b5800315f615dc4278a75032e0cf44ca89971332255c44f8373046601fe3f68d30805b00b410b8f0a805b41fc03f802d04a646440158715000603bc09582fb0f7e2a2c5498a2f0aee07d2095c02b04a6009403f907f005a4644095802b04a601fc38a80ef21e504ae00189cd181604ac83a8fa5058104ae00189cd1816213c15581971322265449d89570f7e2a4c5478a690a22139c7568539007a0f6c25b844e81df219c0428f7080ff00b4012825300561c5403f80ef186a2b0c52d80030bb2219c0bd8b0d1a62127c04280531c1e29e43008aeb1d2a28f2077c55b232200b4427807f004a094c10b802b0e2a03bc2bb87bf15462a2c2ec886702f634c424f80850fae29ac5478d7b1c2903be58d8ac10bb2219c0bd8d31093e02147078a7718162ba46bd8a3a80ff31bc016919110a20094129802b0e2a0a0c147800304b602dc03f8a7916422a5483381dd0da611fc58e8d310f3e3a4c01887ed0406211c0ed407f84a6009412d80b7005a1fd48c8802b059e01fc36786d322f20e6c8488af10f3e185c5e6407f84b60b3c1298025016e14e40169191073a00ac38a82c9043606643cf86171b963a4c138807f1aae10d4077812b046106668c8802d051e000c64989911276302c42887f5004a094c015871504361e7c30b8dcb1d2609c420d841907b6347c0cc88490fda080c42382a71f890b2642881dd0cee41d416489ca859f00b48c888510fea0094129802b0e2a27340189179043619dc164c7bf10d1096e1478003005a41fc12d82c880631e840188e9284b715dc12d42c9a32200b483f87bf145e07d628e81f4858344fc3df81f484071fb402e8059023e1de20fac85115360e145178f79199100b638a802b04a600b4012918d058234e468087e104fa23a442d852f02b21f5c08f805d095e469c866801b094a188c0ed8f7103ea0afc22482031d56102a160c02504a6085c01587150c2e)) (q (ReplayFast.packedGroup 6 0x111e4318b8f018e1294886417d8a660bd40be444591d234e221fcad70b7a2b6221bc97b18f907de1098974833b41ac297801521ee07dc0ce42f190e636fc178443581222a7212ec0af1a4e202c12e43d782321422025c04b07ad0bc60368c0f0496349a12ec2f1121105f6057817d04ba0462214c3ff152910964d1801722fd105e39e86cc8827017402c8718881721cc17e440789861f9463e440594722afc60b8ad487ff2a5c5458a9d145e29341c2862d15190fe608f91a9159a20c20dbc5030a0e349c0db811887eb075408c43f195aa19ec58243eda32219ec2cd43e995b2296c33d8b2283ab075440740bf8c2e39a42d080bf1cf1024e0de8f9305e6135c27d809287cf02b409f43e1964a2c1c5a885bd00062c5a16cc2d914ca2e0454f424184821b12182c5ab1a4e2f64383881284d30ea41c7417384d20c140b9407f84d20c1403f401984d20c1400c43d3860a09a430243c7860a09a4713405584d20c1402a410d860a09a408643c5860a09a425c400184d200021e0c269060a2ec21dec30504d220e2028c30504d201421c3c269060a0e1a07dc269060a03ea109c269060a084a1dcc2691d1d0586134830502c10ece1828e46875f09a46d443ab84d2224a1d4c26911150e86134830511690e5e182826911610e561828894808b0c140224393860a22a21c7c305114d00a6182802882f32b0c0bc8abe856b3f0c15a438186261fda15acb3315ee0ad431a437b8fe23e7424282c0806700cc062436582a612ca1adca95151621644298a9d002a2a8217fc6cd0956121a150c0030f520d743f088610541078e1ae81e30dee0bfc3c9859085db0d743d482ed0fc221841ad8117102605dc17f436395d216f4575435b90ee1ea4222835b022d07de1d987990f1a14c40fb42ff878a092c37b42dd87661e643c681f7815e07da165c2f910ad0a7617c826f0f0e12d211dc2f51c421a04612884104ea185c3cf83a100ca135c11d81bd05961e4c14f80e720d21244857837f110a196c387426993e61efc4f1418b8f4a17920accae70ae62bf209ac41314f104461ae8d6881df181c0ac40ab86ca2a8202fcd39003f187c3478003002e1cec3f480ef0cc2075412c82dd053a075c17d8307232202ac3cf87a30222017c00f824f0d89044600180170392375c8c7836b029102ae05582dd053a0bec347861f0e7619840ea865f01de1fa413489cb1e1e062c3cc82fe81570b7414e868f0e760bec183919101de187c0eb82590006005c0e4865f0fd20d8c4e5837b1a9e02ac84b83fd0d9e0dfc0cf918f026a0444586437f8c920f2c5d241358d1e187c00180170e7603bc16e829d03ae09640e4836305f6272c6eb830723220dec3f48d4f0156197c84b83fd0d9e04d43fb899512ae05b4845413595fa2afc5488afb15ce29d46a682d3067a264409a856e86f7375c00181c9231e05246eb836a86c70b7414e868f0e760bec183919103ae187c12c826901de1fa400b80030f821e343cf87a3010a1f141b1837b15c62c245938b1915ee2cc446c8de086f7375c00181c90292000c0e4836b8f7e2a3c1b2d03d152d0d8e30f803d0732017c50b801f0dfd0c1e431808503890b76347861f0e7609640778017106e45fc0428905065a261c3c0429d8d1e187c39d8259231e000c1b685b9002e1a3c39d80ef053a0e145458a95152215dc0b5851d0bee25445f288ed0a9611446a686cf07f90a76347873b01de031400b825f0b720b7400b868f0e7603bc30f82690fd215dc3df829d060e0ab42dd912902260dc4582834d15aa0e641c889011a610c1e2bb87bf0d1e25444ad8be5113e334482b8a751a620bcc27c829f160a3e542ca8afe853b05ac16e868f0cc2075432f850f0a5244fc7c98ad5056229d420c833d13320a9c1b98d3084b3197c12c829c85ff187c39d86610cbe1fa400189050f8a1e6c6cb86d9212e1b140258e1a80bf00f402f42b18f42237a031c2f70d1e018a14cc73101090a563ca85d284df21f419640318d06127c018876f129502fe018873b017d07de1f9850683171e6c1e9841f095226cc39541758f1a127475d415985ee21f414a86a10a82312c102818b0f0904d649d819f1c3d030e71680c317ca0cd40ac87ff06261b3c1a488371a72005c469813506d60d4a09ac15917ca34e406183350ffe0c4c3678349106e005c469872d026905661a48d39002e0d8c3d0855b0186257c3fa82ab02b20da40fb817506ca15dc59185c90f763dc458f41f78186156c69c801713fa0d8c3d088f303ee400c84d82d71766276c183857714b107de3fa8d39002e156c19a88f306c60d2441b83690f4207dc04582b105a207143eb86a104dd07de1b18d39069220dc2b8829903ee1e443c78e2f0f4214247f58687065a1b2468284a300ba1e048864299846a34e2137c0c311e60aac3dd8a7c83ef34e400b8349106e0bfc5c785a7105d05662b88349106e34e400b83630f42030c46987e904de07dc0ba8e2f17561cb4376882f06e205642a982070c76047c25586cd0f2a189431380a70a1107de1378d390fd215c41a48837002e0d8c3d080c311a623cc19a82ab05fe15a480181f71c5e1cb484d882f0ef60dc486982d7023e154c7af82b10956081c0458e5d0d9907de3fa8d39002e156c1b4836320060d243d080c311e607dc1b285770532005c7b88a5b05ae) (q (ReplayFast.packedGroup 6 0x13413282830152156c2e68863004a0db41f08cc91326265c666889f0ece47b402a81030b8617b44de83f101ce04d46a48a3905d637a40b2833f075e09ec1c240e785060b8c2f54055809a099433d817907c21b4c6648993199a163425c82830932265c44f898b119a23d449d855b06da02a42e6886313862bf41f485cf01ce035405b89b5026a0e14168833d0022319c1d283790672049402a83d30a9d039e2ad836d15fa173c026826502f20f843698cc9132633342c684b90c2e23541418499132e227c3cf80a90b9a218c3fa803f08ce0bac0b280e7032f1004297844a81cf2bf44e18363227e139c23d83db098a19244988933033e0e5c1c9833f041208f2026c385009a032e3de84b8809b02a42ad85cd10c6032c032804d123901960de8064809b156c1b681970a861a3c0658bc505e61e8c05485cd070a007c0688863004a05e41f0862b0dae33f426489911a6224ec101829f009a0b0c1638f590e660814073804120d60ba2026c55b0b9a007c06886d706da02a44318025032e150c1f08cfd132625c43568207132a255c4c8896102f20e1431584c91a621fd438484510d1e032c5e2850f05e61e8c0cf81b1037618dc1ed804d1f321efc57e8b0519da2b548358fa50b5e06fc25b8494837f2bf466f8a38809b0a7c3f6804d046a0b120cbc0cb0152156c2e68385003e0344431802506da05e41f087f5032e06c40dd81bd22f21324698847d0fda080c14f83291b1e3d1c0df8235863e04b403c83910015065e06582f30f4602a42ad85cd070a007c0688863004a0db40bc83e10fea01948bc84c91a6211f414f8c7080cb1a3c5e287a300ca30ec04984410475032e2ad85cd003e02a4431919102f20f841b68135032e264447a838505a637947e09029132e227c4c98971067a034436980250d1e1efc355864d15fa11542298457046e06242e1809d15ce124451c816b068a0f041d2409d812a027413440a9819602a41f085bb09960e142ad85cd0982241c22c87d7066e1e3c11a88330f7a12e4043866105fa09b470780c6846b08d42e643378b76032c2ad83370b99132e2ad80cb0b76173426584c11a61132e2dd80cb0b9a0e141b680a902f20dcc22c87d705a20bec8458103120228e2065c0cb1a7112e658f81031601099652d810314ad025e2de85cf08ce29e404b83d28197000c1b684b90d4e00941328d31019605e41f083851fa22cac4c9854912e21aaa264c32f07c22cac2a4847c897316ec06884b90ab617343f48cf089730e84081903a87430e2c57e42658ab616ec2e680e11fd5034659081031605032e05485bb0d9e034459186d30dba2c8458e879f0c32191432180cb0c32156c2dd826481a31b3c05485bb00e61b4c36e810316062bfc068879f0c321914321855b04cb17343f4882d1aa61d0470641038b7a03de69c800306d903462dd8b0315fe032e3f880cb0b9a20c441683910e820fe2065c79f0146136426e8cd6815334e4054817907c21fd42dd800306da16f42bb85c30b7e12e469882650d0e1a7c350869317562c0456a8a5700862bfc1c0898301ee31644c8899715ce232444f80d10f7a28e4294803702060e84065426582f202a425c8d3100060db42bb85bd0cd20f842dd807309922b54261848b04ca1b4c36e8b03123a122481d4265a1420992264c68d207512e6001836d0b7a16ec070903a815305e425c80a90d0e4682260c7ed106220b41c8873707f102a657e8b231f9e16ec347868114b62c740ee8a7920ea02a40a7c5cd01c31fb43a840a9853e1a04346868f0146038426c8d89029e02a43e98506897334e40bc8d31065e2bf47e780030cd216ec343868f0d022c8c52d891d0506122c79443e187c212e40bc885315fa1efc1ad44b9897234e225dc7bd000912e61c585bb106e0f841a984b59fd6006e885801b02250eb63de838487171efc1c2401b8f0e1e3c1c5838d23521a1c364868904de006c1d6860887c334bc1f044ad913231f452944a9898631f48f5842e894f130c56e41b78f5606da052c63507b6029210fc5ab1a4e16643f1821f058112963c487950a090e8646183a0833736c40cd811f029a03d21dac8131a56045a150c7e1002e019c17883b50541059e2b488670fd205ec1778d2d06ca14bc3528f3d071a059c475436590ce005c5b3823f06ca1762251c6dd05063c9a250c5211d9d0ed63f180150f3a21cc177835d03c60ed409b8116893b1c542d4802489230bec48b448b8e2a1594012444f8bba01a2225d0b90c86113c2258c4d0e1d112e321844f08961bcc722423b8f3e1454245804104763faa247c01f1fd5105e30c879f0ffa046426d880104523fac36c84170e76121a245c1bd0d360bcc0328c9a891318643f4868108f311e4678447f8d0205ec30b89850f3e090c4138dcb19a638c41e5827084871e7c340817b177a185c4c28f730486158c0ed900904e213c48ad447984c23cf21b3c67b0da2304466242438c2e1a043f540a796da1be43ce8d270d46434c08c80a7220104f63ce8811102604f469183670042090c869817e88eb05bc15341fd853e3bea02cc05d00b2047a0b3c4ab095e0a8a06ec61703fa191206dce3b129e059a065c16b05d6036c06580dc88db084410683d288d70bdc3294467947616f451e445d909e101a143ca91157e2c2452b8b0306d20a1a224c8731b7d) (ReplayFast.packedGroup 6 0xc0cac195224d0606001861f0abe198489390090fdd020e69c805110c646444128823103e219c41b800306da422c2c287f50d021a3c3e787cd030a010c50b81650c3e06f44c889971276227c0b980831a620cbc80c80571a1a2972041c7792352020c85181808107187c1fe86c508d208a4041825a837b161478f87f71416068c19486cf053e09020ddc4ad0dba2b6c3358a5c82cb1a3c340802507021c2c0de40519a72422c2c284e50fea383c3a9805100de464442781bf211634e4707875300a201bc8c8884f0916038469885850376264c4ca8997199a255c44f81e519e206f461291d502ca015a0dec84f0379079642780030fea1fa40f241bd8cd21a040de41e58ea6383c1b6816d050d01be07087310d0e044c14e878f158e01ba028c7531c1e34e441481e50d0e0cb417c805083cb383c845858509ca1fd48c8884f03ca06fe29281be83cb422c8c8884f1c1e161427287f5083a06fe02980ab815605263df8148837b0c4c25641bb800647c40d88a0a8287161442786d51945040669c800306da422c2c2883710c63c7c7be9190800316144278f1f196e26444c58995127623344ab84ef09d2139c2a5854d05ca10cc65180750792050c1f780011232233c49683970202116c38e820f0c99068e3fa81d31a9a1fec68a855922c506165658ac516e62aea04fc9911316265449d88cd12ae13a42a68ca91eda01d404f41218cf21282080c075024204020b9ca8d1a1a2a5a0b2c019194505165358d1515150496218827080e7007c03940d990c61cc40428d2081a304cc0c2402782561a0424d8026812f2c0c5828a57035637f4662408d8f4214bc75f407f88de1b1a039c0030c3e1cec3f486610cbe106c20c848700ab099c7f64051802e1cc40898059088d013602c8834803334e4028879f02ca01cc02680e701a200641f085bb0006219c11f846b06da302c1748d3104ca33244c888f500fe04d419a8e53024a0be402a407f8032219c001805102ca0bbc5ef88550cd21a640de405181ce03440b280730da60094026801907c21fd43848d390006219c1b68c0b0b5e0ba448e8cc91322264c4b0893b12e21aac228805105de2fe45ef850f0cd2139c78d88970c620f6c04584b7033e12547434051803216ec0b283d51a72219c11f8d3101ce034403986d3004a000c02683e1181633244c989710d5a0834108836d0d5615242298455131622844c888f505d20e7409a8c19028a0144166839723a638241c7404d81ce00643d0809705de01341378fab097612e202ac4671471013669c80e701a201cc3698025012e1e8400c83e10006219c696817b20060db4287852f0cd206f47b8868104ca247402a81bb04fe09e42de85cf0b96119c21f817313860e5c03f896f1322013203fc03712c223244928fc308220f7c0d181e5071e01fc1d5808d01b106f61b680e701a201cc01284b90da61eec0ddc89115f9025e00c85bb0ab617344338097106220b41c6859307f1025e09a83e1003216ec2ad85cd10ce08fc698834912ee0cd440e836d0f42039c068839d012e0c4c48e90131322264c4b0897102ca01cc2458b9f198a11f410882650a923dc45f4911f097219a43de838682cb156c00c85bb0b9a219c25a4097803216ec2ad85cd10ce12d400c855b0b9a11ac1328867026a0f842dd823f1a620d244bb833506da1e8407380d100e6122c3698d651322264c4c588f512e2228409282d1055e0e140f387bd09722ef40b2838301ce03442ad836d003216ec2e68867047e34c409a91d306620f8480d900307721aac2298097076630120bcc3030d5d059660c85490d5504961f080190b76219c11f8d31066a039c06880731aca262c450899312e21b4c245846b04ca0d244bb881d073a360442a8669097234fc3de8d5b04f20e1c2a48c1881431e8418486170d020282073c5bb003202a62b48d3880ab0db42dd875509161d8c4bb8be512da01363fb8543172d00662ad80e700aa26444bc890f02f2013413280a90ab61734431807305060db41f085bb0742040c2e185bf0b2a26f448e82970fee1fec06886e30dc20d040d8838f07260e1425c88b7072e0b6c00c85db04f501562ad85cd009a16ec02a812502ca06c43dd84b8836318643cf87e90d021cec2af8dcb19a6353c84b86c31d9a076a0b2c0550ab617340b286a7075a0b820b2c7f50ab60da402a81250c3217343f480a910c601cc026826502f216ec41a8371002204d40b28329065e34c41c2829f213a0e443de91a909721a0466991331742449a0b2c0a90ab61734431807302f2013413287f506d201543f485bb106a0dc414183e1036205941cf41b197c62432092c55b0b9a01543f48179009a0994054886300e60a0c1f085bb123a1b7433b81250fee264c4cb8ccd113e34ec67d8715106a0dc41c58afd0bda0e8c0b2c2db070904962ad80e78fea0e2c1b440558152156c2e6886300e60134132836d02f20f8401280d10da6015448e8d3b12ee2f944b68fd90fed01ce0398b2280ab0344054855b0b9a218c01288f5009a09941b681790da601542b88c0b0aee150c0738135067a0b8c74e866903be0fa2073c7f50152156c2e68863009a09943cf817d007e039c334867307d212e4200852f0c2e112a073c04d04ca05e42ad80d10da602a42e68863004a0f8464a853f12ed015606886d302f2))))) (q (q (q (ReplayFast.packedGroup 6 0x187c02681950cc1000601e8d39000613943cf86810c2e00043f4873b091206c4412804c800334e4340800102f61fd413a81d30f3e008c272913f0032422c2c2805107b6139c5e3893b12a2264415691911f723e22028c7f503a6185c272913f0b0a06d43fb899512ae43d41568ca907b1000630b86810f3e00f469c908b09ca00044338bbd0a4a014442791910e623654092840c80a30004272879f1a72219c2928681004600f401f913f0032000c1b6908b0b0a41cc0288937178e24ec4668951132215342f98f1f131a03e425b83291a62064428b80b280a341cc272858500a100063cf862b007a008c272913f003234e4001836d211641cc17e90f5067a07140009190807b008c272913f1a72000c1b6908b007a11ac03090f510a641cc38885b880c309d4032403d9a72007c347802309ca44fc00c800306da422c2c287f5062600f415584f902f600940e9838109fe26444c9898b132a24ec4b888cd12ae13bc27484e721ea15341568f6d232210cc1e4809f00ea3e2410d88bb117e2e7c1d4820b072900f669c801f0046139489f80192116161401e90f510a633941c08991132a24ec47a895709d2139c5348ca9145a0ef4814403d9a72007c189803d0d1e008c001836d211616142728f7120ea035c8c88c93132224ec028ca6922361b9201ecd390d1e008c84584e50a7a03648c8806f211634e4001836d09ca006434780230a7a03647c9919108d641cc2cd90f5067a050a011cd390046020c346853901b201440308fa505f600f43c3819b106a424c3a291050cba1132041c867059501868458d3900461a3429c80d92322213c0398025016e1614030879f062632ac1c08993199a1efc5268a8b1a762a5a030c019211634e4011868d0a7203648c8884f00e6009405b800306da161403087950f2e188c310861719560e0428889911316265449d88cd12ae13a4815854d1d5a022c1ed80f9096e037c04440618046383c0308019211634e4346853901b246444278073016e0144001836d0b0a13943fa804d0e8a1d1c8d480ab08ca106442280cd1a6247548f98287131614444668cb70a9a057404140ab9a721fd4272805100461a3429c80d91c1e018402687450e8e46a400c908b2322213c03980b700060db42c284e306121e6c69891d523e6402414389911316198c2888943119a103c65b850d0a9a057405d808381f2003a026c003009a19840ed90092039018600c908b1a72008c346853901b246444278073004a02dc001836d09ca1fd43f68d3123aa0a1c28887bf00020e6c30e402380a234e427280f10046464443187310d0e01dc3a9828d10661e3c8d38059018d008e0788d3900060db484585850eaa213c01187ed0fd2018405580830ea647c4037899500ca255c0b68100815734e401187ed1a621fa4845884f0eaa03c4001836d0b0a1fd4030808323e20a1c4ca895702d9020e17c8d8080c313946eb908b109e16143fa86810155008e845884f0eaa03c40288d3900060db42c287f50106219c01186810d1e1f3c3e68165030a010c39d861f225206f42dd89911316265449d88cd12ae05cc2a58ca308a2294c1fe9045031e428c6988eb50c7e080c07a88191cd9008e69c80510046007c39d861f2252197c33091a7009a3fc2011cd390106219c845884f0eaa03c42c28023003206ec0378065020230a44a88ca300c1008e0788051004634e4272804d01e6185c6e58cd3200e0dfa011cd390106219c845884f0eaa03c4028858509ca1d143a391a901da05740a380191bae03cc65b85f70c2e0ca44a885631976008a076cd390e8e1d14021808310ce422c427875501e2000c2c284e50fea00646eb80f30c2e158c17a8d9d08ca076c2078d0506fe0a540da879b04aa1fdc15c8d31132203b414389430c7103ce037908a8107422c427875501e2014469c858509ca3cf44178753106242ec24e8dd709660534079841d062630cc04140f385f20f0c1df82491df103c60288d3921161e1c3cf8077010b4644037c84f00dd020e203859a80ef218c5f3406f8b0a06fa028c08300a21e7c69c908b0b0a01bc41b8863037e4642037c08309ca375c028879f0f0e1e2469c908b0b0a1fd4037868f04c2044c8c8884f015501be04184e51bae006402890750f3e1e1c69c908b0b0a010c03786870f961f248c88a17109e0fe403b874502ba397c65b8d31067a17640c2406f8f3e1e8c3c3878904c202140378cf10e2a40dc8c88c3306260e34427840701e5020e028879f0f4634e4001908b0b0a13943fa868d0a7201cc06c802506264644649884f132224ec04188571a2e0be43d88caa81071a3429c80d9232201cc3c4800310ce208c3e3865f0cc2106c5ff83910296055469880f11a260a1c04588d080a334e4001836d211616142728051106e218c433881f1046464404180b70d1a3e940398019004a065474986650cc20e04655840f08321e543cb86231322262c288893b12862334274850d0a9a022c11140839a720144431919110ce20dc001836d211616140418181037606fc0328101185225440b64101803234e44338abf15aa29d419e8100837f13946eb87f5015506ee2728dd70b0a1fd430b80aa8303020c69c805110c646444128823103e219c41b908b0b0a13940c08025037e198430b8c33030a0e0438581ba837f34e402884e5103e) (ReplayFast.packedGroup 6 0x19d40af8385000e28bc54a8a910a3a012c26180351fd60214550914d151605ac2fd8955199a1d54012904918f9023604285dd154102163aa8a910096057c54a8feb006a021454b808d00e63dc4699408d80022a3c3fa815f000e023435182f700e22212042c001151e3fac3478617010a2a342978948810b00045478feb012629ac3aa815f152a130c69c8007145e057c54a8a910a3a3fac01a8003003e3dc4549839b151615dc145404b82be3fac01a883717d60d6a022c0a30e0900e60af8a94806b1f043d0903300022a3a003c03514d600e45458007200634d201ac045006a1f3c00385330f4202bc28d817d15262a5c025802b01a62a6434f82dd033a2a741638aa11ada067c00b82531529012e003817d152e02bc02280350cd220dc29987a10d42148c54e81191f46141c2b8825d07b63ebc5504039873a011401a87cf106e001c29987a100721a6c350808d1e1e2a5c54e8a9902be2a540398aa110b6155a01cc045006a1f3c0038533007238847f54039949a00d40228a9700722a840ee8a9d10c646ba01ac0070a661e8401a87da807300e4022c0070a661e846df8cdd183e1f545458a4d14d600a40228a8d0d3e384c54e8a97010a077455083550095021654e8a9b004a3a6a025c0070a6634243d08045151a383c54c8e13152e307c5358cdd149a06ac6df8a8b0faa1a7c54e828302be00a433487d905a22a2402580b11e6a36cc3f090d30d9e23dc408813d16fe087c3ca80a4808b057c54a80071b7e00a42998c1f14d6337452687a10fb20b4454587d5008a2a8400a8a9d05063d4c3408a9703561a7454d83550fc6178402540459ea6001c2998c1f14d633745268dbf15161e843ea868723221a040ee8a968053057c1ad40078f822a3c0008aa102be40cc00a8a95153a001c0148a97008a1f643eb850f0a7219a45468a910f762a643a98a4d00ea210c1ad8aa30ab60bb43828ecf14d501d654780011542005454e815f152a130c5488de101ed011654780011542216c8ab8a8f00022a8442d8aa3106e00a40038015153a057c54a87c12066272c54684c30a42156c382822f0be624e40b94029951e000455080290073216c69a4029800e21547a94007951e00045508015153a057c54a87c1206626bc16882f505f20bec5358a8b06b62934141855b15261c1469c885b00722a5c7098007151a0094042867b0a4210d4340897912fe2a6449d88dd12ae389427386df05aa0b941f283dd078e00a40f44039951e0004550855b1526057c17c835b002a2a7454a8039151a130c6f08a9080732a3c0008aa1002a2a7417d8a4d0cee0bd453581ab1a721f8442d855b02be1c1417c8a8b06b60b4454a87c1206603544d784231c1e2a6403a803912c62a4201cc67703560a0c1f183eb013a236c48681ef0072228c45283a9122a025447b88f916fe06b4022812302d20cec094409d87d60f8c4af877d035a027203ac677035607341e788db12be23cc2b3863080972a2c53581f5151100d62ad815f05f6293417a8a6b05f22a2c0558aa100ea2a740ee8a9705062a4c19e87a10a661f5441b82d1152a22142bb87fb1322264c46e88f5199a02ec07481df006a03940258c2f017e067c54c867303dd02ee5458a4d153a0a0c3d08a8d012219ec63d80250d9e1fa420b8802815714cc13e8d38813f156c382408585f6293417c8a8b002a2a740af8a9509861e7404287d50a662a3c548855b15261c146f084cf152e062c0124085906e3d541ad4075802a2a840008a8f010629342998a930f421f7c48b87d51a422a2c16882f5106e21ec5518a6b152a08bc2bb81451316233414d807503562a5a03ac19f002a2a84545833d00022a3c3d089af0dd22a6c6c686171c022e9c367811d1e0215342a5807508ae114c1e340838d421242039cf53151a19d436e87550bce2a2c0008a8f0f421fd44d7807306da000c26c8885010628bc0b58085149a01a45358b6315222f941e2408589860a4c4bf8cfa8107000454781d701a629340ee8a6a80e7130c33a86dd0eaa179c5458001151e1e843fa85770b2a19044c98995004a33344ab8647069a3bbc5268a2f180a0bec00f84ec80e32a2c5178017152a05ac0018a930aee0d6c0008a8f152e38bc54e8595132a255c1c285f70a3a2a42037c14d1d6a060c0248133026e14cc7f2406597da02b40db406188a615ec2a540518fe208a43dc8d870581013643d86ea804f185c013403d94ea2bfc52b81dd157d00060af80008047066419240019fd634e4001836d211616142728023227e00f4000804d00a241cc87a885319ca1c44517884d14550146028804d0046139489f8d3900060db4030806523221cc4183838905a234c42dc8e9520e5019600080511a7201cc189804d00461394001836d211616146498991127629a43df8a39223629d2030c0510002008c69c908b09ca14f406c808480a30134000803d0046139489f908b0b0a1a1c346919100e2213c1b5404d804634e4272804d02f634b4346853c809b000401e802309ca44fc84585850fea0134343868d03a60ffc0a49190809b1e8c845804d010e214c062835a809b000401e802309ca44fc00c8d3900060db484585850fea074c02683811322262c4ca8961127623344ab84e909ce43d42a682ad19523db48c8807508663e2410d810d1455013600187e90e76)) (q (ReplayFast.packedGroup 6 0xc8201ac7ad19ad00c6152874e805b1a0c30b802d006a0742016c7ab080212fc341802d006200d428180bf1c5900d62978e2c806300c4716402d84e61eac20084bf0d0630ec016843d1d26185c73484f3006a100437e8771015a118201ac4f304e61004341802d0c2e39a401a8065008e38b201ac4f3011609cc34187ab080230ec01684d9033e185c7348039089600fc07289b5015a1bd401a403982be38b201ac2d9109644dc6978b49162e2c945a18a83052e3024159402d8f5a100408c81b9187500a630f87e908f1001e2b8857706da13642f18504800b3fac0af8045000e0e1401480050eaa34e40018035151600b4550885b00722a3c24f8071085100e65498a95008a29340038a2f0e0a3b446548a6b12a2256c0c688ed113e2a242a690e7060237a201acd3900062a4c0028029000e28bc5488a950a3a0e1401c8045149a00d44d7838d10ce3cf454d805d151e00043828aa10db62a2403a821514d6180453489370ad623340d381a10a961534030845701f501d654a8385000e28bc548851d0052001469c805d10ce00d4546852500ea2a5a02ec75510ce00e41c6849d1e7a000c5498045149a127c546867b00ba2a842bb839b080d0176433849f000601143fa87e10122090c1504047939a102c24f400580522a7400a8aa1010e34e400a8aa100022a3c01c8045006a001c43181c50e620bf43bd80850fd20012014ca9500522a7400a86871542000441e808d151e2a8c0028731010900a60148837152a00e40228755008e210c5508aa30fc20e34418814d00ba0bbc0f1405d952a210c5518039008e2a843f08029106e1dec39d8a9b071a20c40a68715006a1b6c544855b15261d541c28a91028201145268007145e26bc535860100962a5c34086170486127c54787050ad624fc0cf83290c8a1c1c083404b8cee1b44662895d12ce257c4b588cd042623ec4bb8b9f1f4238ec2f783310eca095c1e94039808a293401a8007135e012c54e8039106e00a40238aa102be156c54a83851526210c55187e107f21b6c3a28c0109562a2425782a31b962a6c0129049152e0a845358601035633144ae8967042623ec2b88e23055d011e41d884f1546005c54a403980722a3c000815f1542011c003805d14d6085429e824480bb2a4401c8a8f0002057c1c28007145e2a540238aa10ab61c14439804b153a01145268c6512822f1c47d895119462a343468c51152e185c69c87e107f21d1412c4039808e00e402cc725093d00e601c804b008e2a3402e8091008a2934003860114d62a7404e8a9713ce34c433d8a2f006e00d42f38529098608cc49489571c0610b41ed840f070a2a446fc80590aee187c1b684d90ba2096a04ec04b153a2a3402e8035008e009c54a84c3000e28bc29486170d0202440228a4d0c0229ac33d8037135e0e143f581cb04e20f6c1fd842f0e32248c4958927092e2f944718955068607b413c8160812329ac54e8045149a2a3433d8007145e00dc01a8aa102be21cc6dc8a95153600942948367152e1a0430b8bbd0fd609c41ed84f7080612a45ec881680bb011c02580451522017455087010ab61a041508d3280bb011c02e80738d021ca202ec04b008e2a440d48a95008a01640b38d3280b32a7454b86dd008a293433d80250f6e1904154404782be012c0168aa1008e2a3c02c868d0a5e09f469a40598096011403980070851011e039804b005a2a845458045000e10a4025868d01221f8c30f839900ba1cfc8d1826b172244e41128e770d9a1b1420c8059008e1b645bd84df02162f72048ca9d008a293454b8677152a001c517855b004a41243828c9512fe255c1c28ca880e7012c0168aa10d02185c69c825910b61f843a283f880e301140168aa1153a001c01f8071128e14bc27a8e2880e31a045458007145e2a540b58045149a00d45468529098610ac4aa83850bf500b654a8045000e220c5458a9d007e293401a8a2f0fea000454780710d02185c0cb8a8d006e14a4261894d050a15dc38a836d01221364016407180022a3c3fa8a95153a001c54b807300e2221424f404b802a1a1c2858aa100022a3c4ac8085000a0234043809500962a4204ac6870c3e21f41ac8d38811b187c54a883706b620f41ac8aa2810b00545508001151e1a1c022803504ea185c0188dcb081a09c41be8e31152209d4025887d003634e2025c045000e00d417e81c51a65011601a8007145e3fac0af8a9500960e14548851d008a2a7400a84f921362a845358a8b067a05ac65b857706da000c6994045810a2a840228a8d011a1774351408d9fd60214550808d089e29aa046ca8f006a3fac0428aa1229a2a2c548815f070a012c54a8007145e027c769404582be2a540038a2f006a3fac0428aa1229a2a2c0b58a910a3a0e14025868f0846130c2fd895312b624ec44f808d151e14f47c9827d14d20114115408d95220214550808d10b634ca046c007006a3fac0428aa1229a0234049867114d6185c347842307ea057c1c28a2f152a2a4428e804b09862a2c0b585fb12b6227c4a8896d11da1d544d787d70ab6062c5498a9b004a34e479c82590fc21d1430d83f915123a8c0a0832b1c7e0dd471d8dcf074a07c4140864507a61b3c0bc8550811b3fac347842303aa00d40428aa1229a057c04680690ab602543f1861f06aa029c09e4095952e) (q (ReplayFast.packedGroup 6 0x1e843f88b6506220a7c71e801f001a0fdc1f983fb0796093c01a8b6d0dda26fc125803d0a0a3f84024806505223a142218147009a002a032c29f001e03e400f815f106e463c073888500060db439d809d1316233410091a080931fc40068048807b1e843f88b65053e003c188801f0e2a003429585331a8600f4024c55b0091013625987688093002c0a98043906234e201ec041231e1f443e683bb040a41cc6198ebb232246cc01e8e9d06c100d600f800f020a00be34a8d38801f1e843f88e3d003e003401a8b65053e003c35a86b3063a094450f8b79005e0fdc1fd89bf04321c4c0e3813917361cbc3b787730eda14140f087d703fe3b72017c7a10a12140409c889a801f1e843f8800d003e00d45b2800f009200bc2838509008614ac026404380860b3a017c3f7005e26fa026c52f0f42156c3f88b65003e13dc2da846308ea12c4270842080931e843f8800d003e00d42ad800f16ca0a7c002808b1fc2057c3df87a10fe22d9414f8a75001a14cc024918f003e00141b48d390e5a1cec8018425015d012616782310087202c69382210639003e3d087f1001a007c01a8b65053e18940218139027602b4099831d0ab62da406782270d7e01241ed83f307f613ec0af918f06da34e41fe800f0aee3f3c1b440498f421fc4006801f006a2d9423a89f1096214ac297842123521cec03c40438f42003400f80350fe2010c1e686bf1ec21422021cd3907fa3faa007d18f06da1c541fe86950e5a003c32b87d50cd21a9417b9191084a012402189908093469404e404392c246840218993132a33344ab80491d021b7467c84a680932b1457f8eef15b5010e2ca81a3158900d63f882a70d7a096a017c797054e0f346c2401f805e00d418d82a70f2e1e84006863f0ab6089c11081190fe2007c3618b5708c60f4423489bf235227c42958533019e010c2ef815b026e04cc284404399021f345038fea803f00bc01a831b061e0a9c3cb87a1001a18fc2ad822702321fc405391a900860f2c00f80b511d201945b685df0a1202ac09980cf02b5007e01a82a700860f2c0178227014e46a4044831b053e1e5c3d0800d0c7e156c11081190fe201bc28485010a5614bc2998421019e3f84068815b0092177c03b8c81003e0134389406f806a0a9c02183cb005e089c05391a906360a7c3cb87a1001a18fc2ad822102321fc42d08493010226fc2978533026e1084067815b0bbe01dc640801f188a01363e68174808700bc11380a723521ae4044803506360c3c153829f0f2e1e84006863f0ab6088408c87f11b9205bc1f983f7137e02fc42e804d0b4213dc09b8043019e1bac0ad88630bbd010e0418043111e055c03f404d809a05c41f3404d8f42033c03786eb009a1414431813300f101be29584fb027e01bc03f40bf801a1112055c7a10a6608c2053c00d0fe2029c01786b9006a0a9c3cb800d0ab61fc46e4816f07e60fdc05587f510ba34e44318c808157463c0af801511d2177c26940a7895e01fa044c5d91a71020628089f509261214361407f906a34e203cc5df02b500d63f8800d0c7e4264158402f801a18fc3d087f1005e00d43cb8f8f054d00d63f88b65022a0202017c00d0c7e1e843f8807f005e2d9403c8326805f00d403f800d0c7e04643d087f10f2e0a7c15386cd079a14042998fe11c6a00ba01ac07f001a1fc47b080a701122db401a40898c7e1fc460a86c51f32436c1a587970c4a01e4123407f811201fc053c493090a1b1a03fc00d0fe202247b0807e8113003431f81190f421fc428285090a5e070c76b407f801a18fc08c87a10fe226fc03f825b1cee1bbc4ee85090a0e14ac2da407f801a1fc44df863f02321e5c30c8d6b018e00d60af85b4801b1e843f8800d062e0c640a88b65006a046408a80790562042466b80890156031c05f80a716da16ac4dd807e817f1fc40068319006a04643d0831716ca01e41588cd702a2022405580c70212045405f89bb002e16d422f90b70d8d031e3d084a50a1214bc76b40898fe2003418b80350562187c3d9403598aa003418c87a10fe238f426c831716ca189c0cc804902fe0544055848705fe26ec5d580a7018d00363d087f1011238f4114800d098e460469c400d98aa02243738b790fe208a4313800d006a156c1b78d3923021d0417f8bab018f428c7f5848f036102c61148a1f06f502263d087f101622d9418a862518aa031c04486cc818f02c423480bfa1fa34e205dc0a71a7102c63d081192132096a057cc672365029e3d0885b059d01f662a8088806b1e843f8829f16ca00d41a386290dce01f42f140358f421fc401a879502321b9c1a88193011302ac1c88d38806b1e843f8829f16ca38f410e80350bc602240aa80a7015602bc110830b1e8d02be3f884390d8e42dc7cc40ab8d2a3c4a053c7f10d8210e47cc848509061422028c36f00a1029652b8ad50cd62c1204fcbe51a9902766a687f914f20cf456140919ace35e418e408d8c3e1cec12c40858c4a1adc08483248047008c18f407b8a02226c284407586e631a46f991ba80e3115c229826880cb1e9c1678807182a088469340618fc221847ba8c010b0d01763d287e110c20c14023c7a50fc221845df4035853e00d2022c7b901d6054c0978008807f1ebc7cc84030c9606e415e83d6807304643d58049080614247f08e3500f6) (ReplayFast.packedGroup 6 0x14a456a403d8a3a28d201dc0070d320a2201ccf6b0009007e00f8fea8067463c0008d70803f007c00a8031003a057c0038d31157e2c140198a571a72216c3f085e1004a00e4015849f14720294002898106e645da01cc01f002a34e40af885b000e1f842f0802500622c0c55f801d160a21643d18ae70072158420e8ad51be22bfa01ccd3900060db4018815f02b21e8c00f885b00a62b9c00a80070fc217840128b030066295c55f801d160a216469889bd1472001415f837307f2439c0a0890f121a244449d896d199a139c27483db0132416457f822d0d9e00d6356846d0d5500ce227801f806200740af80071a62463c000803315aa2b9c55f80190056007c429832f14722c14294840512a2256c5f2889f04ee37a457f809314ad00ce05b918f000200c400e815f000e34c45738abf1472273424f801f05a222140028003110e0db2017d18f00023582015c1d70055007e00a801f10a6463a00fc015010e463a00ec15f003d004e0af83b7000f001c7f5400983f6098a003c01d0f42004c01780090d9e001c0168681045a0fec011c61701ba1fac20981da800f008c00486cf003a1e840038313231e1f9c2ee88128047001c00480230626463c3f386cf003a436c2d585dd1ffd008e00486cf005e004c00e87a10c2e00b4340822d0c8a0fec12680dd0381002600487ed1a7100260198681003a00b430b802f00261e840508119052a0764138840309e21f543ed800906960ec47d4400980661a0400e87a1005e004c0508617005a0a5413884f10faa100c02a84db023203743cc80350012057c003803910b63f5c6bc8022807302f486d8884806b00bc009801d0fe6136405040338066002669c8389001100ce0178013003a1e840038005004a00cc01a8d390db613f201ac01d006a127c392802f0066001c012801309fa001201ad18f000e00940af8013186634e4001836d006a166a019c55b0026007441b849f1866001c012815f000a0db42cd8d39006618f48c78035a3221904845402f82be00bc1b28d38805f34e4009818d231e000c1b68009084a007c0178007004a00148c880350da6105201ad191013e25dc0d983ed095900be00f818d00121094003802500060db48c78013003a00140168313013e25dc61681b3018a34ec8c84013803a001c00281d70d1e004c0c68f9301261c3483584f9231e143c29583130ab620dc00c8d3906ca097c1b6809f0aee46444a8802e802700743d08063002500be2f985f709860d7a009c02f0d1e00743d080350faa14ac009855b1a72002421280388027004c0048d38802700bc00e868f006a127c1fa81d51a72185c00e87a10faa14ac00387ed040603840098261234e047c1168153012100d60af855b106e00d401cc01d03ae00bc0038005231e0db4189809d132625c44c888f50ce234e400480250d2210ec6f287bf16062bfc55f8a390d562e7c19e9029068a023c11b81a500e100d600e868f005a07541fa90170c2e00bc347801d03ae1e8400388850fda02cc00991c1045a0b7c87e84931af200e2017c5dd000e156c00a8025003a02d43f381d70d1e1e84002861b093e1f54287801f005e1efc5818b0515fe2afc56a8859080a1b4433a843680631efc002402f8b76053a00fc25f00090076002800d0002463c0af879d1a721b6c42d80e10b76007c3a9825f0002463c0c680150146001487a801d06da15cc3df80c0803f34e40068001231e216c070879d02be1f9c36d8007002a0634051836d000a003c1da8357003e383c2cd908b004315cc3df8a7515fe048452b401f9d6a0bf46c980b90fae1f6434681f8801f107417e885480131fb434387310226218c35d8473130e44341838783095e07cc332400782be00248c78001000e00366af8004801300243ce800701461fc4002800b1a72216c8ef83fd17120082005c7bd00090026003879d0bba0b2401d8b7916da04c400487f1064a1ad469c85d9039e3faa004c00916da1e742ee82c902622de435a807d063900265b685dd00122de400587f11a7232046808315047243f2005c7f10f2e0212004c00701461e743f884e31c79001e05d800d0016046426c8045000e02a40074007801613640068119008a1fc4021800d001604643dc82290fe207f4017918f01ce13641b680eb01f204bc19484db003e1e8441b80090d9e1bb437a88850e7600c43fc898b119a4684003854c806320dc8c781190f321e84297853309e61f4429182c70ff230cc0cf8991132e258444f86310a590026006800b02321ee41a7918f09b203ac097800900b602c426d87990f2a1e8401f80310a5e13cc3e887cd083e148c1638fdb0cc63faa018c00d0016046407580f909b20db401780e71f3a11442a888ad132a1ee4097800900b638343ca80b1007e007c3d0850305760af43ed80310eea19548d091910b2a30b2017c00d0016046407584d90f7204bc00481470162011429580b50c1a183c43f800f1f3212342408f9c801f03ac3dc812f00a1002e3d087f11c7a002c007801f021e00ba005c00f001a1e843f88b650c4a0c6c00586cb079a00d47b08e32806b003c3d087f116ca0c6c312800b0d960f34231855b053e057c03d80bb0b69002e006800f0f421fc45b2831b00163d845b6849302be156c2da400b8f421fc45b2829f001e002c2848501025a226a005c6cf001e)))) (q (q (ReplayFast.packedGroup 5 0x1c69889a71496297452d82651456130c00b855b21d60db40128a610da2036c63e897712fe25b44ab8c8b0069005e0038d31231e34e41bb8e4e802300440188a56802300340078023002e43ac0af802521160014008836723b9005e011800d000e34c48c789e70dba29d40af8a791a72000c1b6809f0aee005a011cc2d0037003c392800f1fd61a043d0800d0846009c30b8985177a143c3f5800504e20f6c1fd80230d9e34e43df805d08fe301452b8afd231e006c245803707e246441a984a8803f01848c7401792a23bd2009c725001d00460188a74801b00142b68005002234e40069143001e219c009800f05f23562009c017001e004c8c780151e5a0b4417b801f1abe1efc57f8a390136025a00fc013231e02347f54017801e05ec21d400d801e34e400180110f3e409c34c817b000a004c8c7803b002e003421d4017802e003c2dd8061019500363cf800f1b020b440038017227e308400680050026463c023857108d6000c1b68d3104be00c451c8a571606026c88d8bcf1c2e24dc0d081a7066623342a5803f0a99004e0008d5e802300440188ad48023003c02c8fea801f0014062800f000a34e4018801101aa004c8c7800115ce075c7b3401180620074017801f000e34c40af8d390006464442c836d00220cac0028373001e28e42ce8d8b02d6243448980750186255c8c7885b0d4600f456a84710809004e42d879d001e28e43a98fea8023001400f843a801f34e400887a1005e007c00e800700060db48c8800b1fd6004c315802d0d02185c00787eb106e216c138918f07f647542bb80230d9e027c486895100ae3bd453a8049157d004e00280c51fd600bc00f80071a62057c001919106da00443d08005003a415442c8013135604d453d8a4b008a463c42d87e1039e009415b85710085004e01780071a62464400e8859000a0cac00989c50365004e7f580071a6200bc00f919100221e8400e890d1226030c4ab918f10b61f840e7849f004a467c15b81030ae232842cd40119fd634e4008918f10b6007c0078012802334e4001801106d9004e69c8003005e007c0af80070f3a216c3f08013039e1342008c00100222af2024c0071a620014169832b06e600bc00e80c30aee221c4cc88fd121a319c2b791d92322058c4e28ebd0312061c0d7811b11ae23040644045800a001c6988373003e47542514011800a001c6988373005e007c00e80010aee2bcc539801114a9010e5378a7b14fe327c0fb9058807f03fc038403d807a00fc51c403d8a3200f2017cfeb1a72218c0178989002a463c00f801d000e34c400290730f7e030c51c8c8d157d00be00a802e807f) (ReplayFast.packedGroup 4 0x22bc74186dd0cea404c3b08991004a258402f8cad14a9005e7f5800f10fa1a1c00b82991a71005e00b8feb00220034211800f04de40b467440179fd60034211800f002e1e7c0134017802200548c78001001e3fac3438d1b146e003400b8a55006e29cc17380071a62030c46d842315da1024186867903d623dc0e58b7f0d2e0ad45784017801a108c0078feb0d0e346c020812b01dd00462ad8feb001e1e84008883717d6006c00b801512b21a1c137918f05a2001469c8029062610ec002825f000e34c419a800506da15dc0d9806b1859005e0af8d39001e005c875800500363fac3d08011106e2fac6df864f00c216ec8c8908b08760034211802518660014011895f0f7e45ec57f4023801a0b5c61084c3000a0db40038d31124606cc8ee8c2d198a012c3df895d12ce013c07e8a39097a233447d84770766247a00bc0050022463c3df835280231e847f5800f00c6001421d8011002a463c00d87a11fd6003c04a8313000a09bc16880071a62404c4c888f5176630b40d581b2802346443d0800f00220b448708011001e005c53c8a5b05ce34e48018a3c802f0044168800d001e130c0118449084e180400b402380360034211800f000e34c48c780191a72000c1b690030aee00f472690aa802f14cc295850f003600342118c33001e)) (q (ReplayFast.packedGroup 3 0x1400081a9003212e400f800f000a00040d482168007003c00282ef10d50006007800505de000400a83a70065000669c800f000a00041ae870110e6156c008800702be0bbc3d187e10542045c0bb800909a90006008919102be00348c7800117de2bac57686dd15ce34e4001836d03922012008c00f000e0044392918f0002003c00282ef10aa35c2008c00f000a0bbc4398701048a0d74415859f03c6019c0718126800f057c002800d0846003c4c78d38800b057c69c800f1fd6001c7b88011001a108c0018323000a0db484580211abd001e00b80111fd6003421180071a621e7483a918f018600044bb8af30b2e) (q (ReplayFast.packedGroup 2 0x108c00287a30002000c01c80071a72219c2b48f7108fe059a003c039000a004c034801300120014000803900560034211801d007a000c012855b06da001c619800b231e45e42bb845d2321002e0028001007200ac001800f03520bbc3d1806d051e1e4c17881108013001401c8073001d001e2dd800b001e) (ReplayFast.packedGroup 0 0x716800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866827 : (runProg 6 (evenMask 217) (s1866827,get4 s1866827 0) p1866827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  intro h59 h91 h107
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866827 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3184 u58 58),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,Z3970,Z1001,Z1001⟩,Z1733,Z2466⟩,⟨⟨(R u65 Z408 65),Z3310,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1178,Z4059,Z1178,Z1178⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1431,(R Z4126 u107 107),Z1431,Z1431⟩,Z2164,Z2793⟩,⟨⟨Z789,Z3832,Z789,Z789⟩,Z1544,Z2339,Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3245,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z3997,Z1039,Z1039⟩,(R Z1797 u107 107),(R u121 Z2528 121)⟩,⟨⟨Z446,Z3341,Z446,Z446⟩,⟨(R u121 Z1251 121),(R Z4075 u91 91),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1988 71),Z2691⟩,⟨⟨(R u6 Z638 6),Z3645,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1477,Z4142,Z1477,Z1477⟩,Z2234,Z2812⟩,⟨⟨Z847,Z3901,Z847,Z847⟩,Z1610,Z2366,(R u121 Z2975 121)⟩⟩,⟨⟨⟨Z189,Z3269,Z189,Z189⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1840,Z2583⟩,⟨⟨Z480,Z3422,Z480,Z480⟩,⟨Z1316,Z4093,Z1316,Z1316⟩,Z2025,Z2745⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,⟨Z1497,Z4158,Z1497,Z1497⟩,Z2276,Z2846⟩,⟨⟨Z892,Z3921,Z892,Z892⟩,Z1637,Z2385,Z3052⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3294,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4043,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R Z2642 u123 123)⟩,⟨⟨Z565,Z3514,Z565,Z565⟩,⟨Z1384,Z4109,Z1384,Z1384⟩,(R u121 Z2109 121),Z2767⟩,⟨⟨Z746,Z3778,Z746,Z746⟩,Z1523,Z2315,Z2880⟩,⟨⟨(R Z950 u91 91),Z3948,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1699,(R Z2430 u107 107),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,Z3977,Z1008,Z1008⟩,Z1743,Z2480⟩,⟨⟨Z417,Z3316,Z417,Z417⟩,⟨Z1190,(R Z4063 u91 91),Z1190,Z1190⟩,(R u70 Z1944 70),Z2679⟩,⟨⟨Z612,Z3611,Z612,Z612⟩,⟨Z1455,(R Z4130 u107 107),Z1455,Z1455⟩,Z2168,Z2800⟩,⟨⟨(R u1 Z798 1),Z3868,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,Z2343,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3253,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,Z4013,Z1048,Z1048⟩,Z1820,Z2537⟩,⟨⟨Z457,Z3373,Z457,Z457⟩,⟨(R Z1263 u91 91),Z4079,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1997 71),Z2703⟩,⟨⟨Z656,Z3658,Z656,Z656⟩,⟨Z1481,Z4146,Z1481,Z1481⟩,Z2241,Z2821⟩,⟨⟨Z858,Z3906,Z858,Z858⟩,Z1616,Z2371,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3275,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z4031,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1848,Z2591⟩,⟨⟨Z496,Z3434,Z496,Z496⟩,⟨Z1320,Z4097,Z1320,Z1320⟩,Z2039,Z2750⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1509,Z4162,Z1509,Z1509⟩,Z2291,Z2853⟩,⟨⟨Z897,Z3928,Z897,Z897⟩,(R u1 Z1647 1),Z2389,Z3092⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3298,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4047,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,Z2647⟩,⟨⟨Z569,Z3522,Z569,Z569⟩,⟨Z1390,Z4114,Z1390,Z1390⟩,(R (R Z2140 u41 41) u58 58),Z2780⟩,⟨⟨Z755,Z3793,Z755,Z755⟩,Z1529,Z2325,Z2884⟩,⟨⟨Z973,Z3953,Z973,Z973⟩,Z1707,Z2436,(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3205,Z35,Z35⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,Z1748,Z2485⟩,⟨⟨Z425,Z3320,Z425,Z425⟩,⟨Z1200,(R (R Z4067 u91 91) u107 107),Z1200,Z1200⟩,(R u70 Z1950 70),Z2683⟩,⟨⟨Z619,Z3617,Z619,Z619⟩,⟨Z1460,Z4134,Z1460,Z1460⟩,Z2224,Z2804⟩,⟨⟨(R u65 Z828 65),Z3876,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1576,Z2357,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3260 u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1056 u69 69),Z4018,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1827,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z466,Z3382,Z466,Z466⟩,⟨(R (R Z1292 u25 25) u58 58),Z4084,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z2003 71),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1486,Z4150,Z1486,Z1486⟩,Z2264,Z2837⟩,⟨⟨Z873,(R Z3910 u91 91),Z873,Z873⟩,Z1620,Z2377,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3279,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4035,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,Z2621⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3446,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1375,Z4101,Z1375,Z1375⟩,Z2059,Z2754⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1513,Z4166,Z1513,Z1513⟩,(R (R Z2302 u41 41) u61 61),Z2857⟩,⟨⟨Z921,Z3935,Z921,Z921⟩,(R u65 Z1679 65),Z2410,Z3097⟩⟩,⟨⟨⟨Z368,Z3302,Z368,Z368⟩,⟨(R u71 Z1156 71),Z4051,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2653⟩,⟨⟨Z576,Z3546,Z576,Z576⟩,⟨Z1415,Z4118,Z1415,Z1415⟩,Z2145,Z2784⟩,⟨⟨Z766,Z3806,Z766,Z766⟩,Z1534,Z2329,Z2888⟩,⟨⟨Z979,Z3958,Z979,Z979⟩,Z1720,Z2450,(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3209,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z3989,Z1032,Z1032⟩,Z1775,(R u121 Z2519 121)⟩,⟨⟨Z434,Z3333,Z434,Z434⟩,⟨Z1212,(R Z4071 u91 91),Z1212,Z1212⟩,(R u7 Z1967 7),Z2687⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,Z2228,Z2808⟩,⟨⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1585 u91 91),Z2361,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z163,Z3265,Z163,Z163⟩,⟨(R u6 Z1069 6),(R Z4022 u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1834,Z2570⟩,⟨⟨Z473,Z3388,Z473,Z473⟩,⟨Z1303,Z4089,Z1303,Z1303⟩,Z2016,Z2736⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1492,Z4154,Z1492,Z1492⟩,Z2269,Z2841⟩,⟨⟨Z880,Z3916,Z880,Z880⟩,Z1625,Z2381,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3284,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4039,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),Z2632⟩,⟨⟨Z551,Z3498,Z551,Z551⟩,⟨Z1379,Z4105,Z1379,Z1379⟩,(R u121 Z2096 121),Z2759⟩,⟨⟨(R u71 Z732 71),Z3763,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2306,Z2865⟩,⟨⟨Z937,Z3941,Z937,Z937⟩,Z1687,Z2418,(R Z3101 u123 123)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3306,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4055,Z1170,Z1170⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨Z580,Z3569,Z580,Z580⟩,⟨Z1420,Z4122,Z1420,Z1420⟩,Z2156,Z2788⟩,⟨⟨Z781,Z3828,Z781,Z781⟩,Z1539,Z2333,Z2896⟩,⟨⟨Z988,Z3964,Z988,Z988⟩,Z1725,Z2459,(R (R Z3180 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3192,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z3972,Z1002,Z1002⟩,Z1736,Z2469⟩,⟨⟨(R u65 Z409 65),Z3312,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1181,Z4060,Z1181,Z1181⟩,(R u70 Z1938 70),Z2676⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1442,(R Z4127 u107 107),Z1442,Z1442⟩,Z2165,Z2794⟩,⟨⟨Z790,Z3854,Z790,Z790⟩,Z1545,Z2340,Z2910⟩⟩,⟨⟨⟨Z88,Z3246,Z88,Z88⟩,⟨Z1041,Z3999,Z1041,Z1041⟩,Z1799,(R u121 Z2529 121)⟩,⟨⟨Z450,Z3351,Z450,Z450⟩,⟨(R u121 Z1252 121),(R Z4076 u91 91),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1991 71),Z2693⟩,⟨⟨(R u6 Z641 6),Z3653,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1478,Z4143,Z1478,Z1478⟩,Z2235,Z2813⟩,⟨⟨Z849,Z3903,Z849,Z849⟩,Z1612,Z2367,(R u121 Z2976 121)⟩⟩,⟨⟨⟨Z190,Z3272,Z190,Z190⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,Z2588⟩,⟨⟨Z481,Z3425,Z481,Z481⟩,⟨Z1317,Z4094,Z1317,Z1317⟩,Z2028,Z2747⟩,⟨⟨(R u7 Z688 7),Z3719,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1499,Z4159,Z1499,Z1499⟩,Z2278,Z2847⟩,⟨⟨Z894,Z3923,Z894,Z894⟩,Z1638,Z2386,Z3089⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3295,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4044,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,(R Z2644 u123 123)⟩,⟨⟨Z566,Z3515,Z566,Z566⟩,⟨Z1386,Z4111,Z1386,Z1386⟩,(R Z2112 u107 107),Z2768⟩,⟨⟨Z749,Z3780,Z749,Z749⟩,Z1525,Z2317,Z2881⟩,⟨⟨Z951,(R Z3949 u91 91),Z951,Z951⟩,Z1701,(R Z2431 u107 107),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3200,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1011,Z3978,Z1011,Z1011⟩,Z1744,Z2482⟩,⟨⟨Z421,Z3317,Z421,Z421⟩,⟨Z1191,(R Z4064 u91 91),Z1191,Z1191⟩,(R u70 Z1946 70),Z2680⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨Z1456,(R Z4131 u107 107),Z1456,Z1456⟩,Z2169,Z2801⟩,⟨⟨(R u65 Z821 65),Z3873,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1569,Z2345,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3257,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1051 u69 69),Z4015,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1823,Z2541⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨Z1269,(R Z4080 u107 107),Z1269,Z1269⟩,(R u71 Z1999 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u70 Z661 70),Z3660,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1482,Z4147,Z1482,Z1482⟩,Z2261,Z2833⟩,⟨⟨Z860,Z3907,Z860,Z860⟩,Z1617,Z2372,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3276,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z4032,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1849,Z2592⟩,⟨⟨Z500,Z3437,Z500,Z500⟩,⟨Z1321,Z4098,Z1321,Z1321⟩,Z2042,Z2751⟩,⟨⟨(R u71 Z720 71),Z3746,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1510,Z4163,Z1510,Z1510⟩,(R (R Z2297 u41 41) u61 61),Z2854⟩,⟨⟨Z898,Z3930,Z898,Z898⟩,(R u65 Z1670 65),Z2393,Z3093⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3299,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),(R Z4048 u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2648⟩,⟨⟨Z572,Z3524,Z572,Z572⟩,⟨Z1392,Z4115,Z1392,Z1392⟩,(R (R Z2141 u41 41) u58 58),Z2781⟩,⟨⟨Z758,Z3801,Z758,Z758⟩,Z1530,Z2326,Z2885⟩,⟨⟨Z975,Z3954,Z975,Z975⟩,Z1710,Z2437,(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3206,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z3984,Z1022,Z1022⟩,Z1751,Z2486⟩,⟨⟨Z428,Z3321,Z428,Z428⟩,⟨Z1204,(R Z4068 u91 91),Z1204,Z1204⟩,(R u70 Z1951 70),Z2684⟩,⟨⟨Z622,Z3618,Z622,Z622⟩,⟨Z1462,Z4135,Z1462,Z1462⟩,Z2225,Z2805⟩,⟨⟨(R u65 Z830 65),Z3877,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1581 u91 91),Z2358,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3262 u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1057,Z4019,Z1057,Z1057⟩,Z1828,(R Z2564 u49 49)⟩,⟨⟨Z468,Z3384,Z468,Z468⟩,⟨(R (R Z1293 u25 25) u58 58),Z4085,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1487,Z4151,Z1487,Z1487⟩,Z2265,Z2838⟩,⟨⟨Z875,Z3912,Z875,Z875⟩,Z1622,Z2378,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3280,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4036,Z1105,Z1105⟩,Z1860,Z2626⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3456,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨Z1376,Z4102,Z1376,Z1376⟩,Z2060,Z2755⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1514,Z4167,Z1514,Z1514⟩,Z2303,Z2858⟩,⟨⟨Z924,Z3936,Z924,Z924⟩,(R u65 Z1681 65),Z2411,Z3098⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3303,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,Z4052,Z1158,Z1158⟩,(R u6 Z1909 6),Z2654⟩,⟨⟨Z577,Z3564,Z577,Z577⟩,⟨Z1416,Z4119,Z1416,Z1416⟩,Z2147,Z2785⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,Z1535,Z2330,Z2889⟩,⟨⟨Z982,(R Z3959 u107 107),Z982,Z982⟩,Z1721,Z2456,(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3210,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,Z3991,Z1034,Z1034⟩,Z1778,(R u121 Z2522 121)⟩,⟨⟨Z437,Z3335,Z437,Z437⟩,⟨Z1213,(R Z4072 u91 91),Z1213,Z1213⟩,(R u7 Z1968 7),Z2688⟩,⟨⟨(R Z630 u69 69),Z3633,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1471,Z4139,Z1471,Z1471⟩,Z2229,Z2809⟩,⟨⟨(R u65 Z837 65),Z3896,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1586 u91 91),Z2362,(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨⟨Z164,Z3266,Z164,Z164⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1836,Z2573⟩,⟨⟨Z474,Z3412,Z474,Z474⟩,⟨Z1307,Z4090,Z1307,Z1307⟩,Z2019,Z2738⟩,⟨⟨(R u70 Z677 70),Z3710,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1493,Z4155,Z1493,Z1493⟩,(R Z2270 u107 107),Z2843⟩,⟨⟨Z882,Z3918,Z882,Z882⟩,Z1634,Z2382,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3291,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z4040,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),Z2633⟩,⟨⟨Z552,Z3509,Z552,Z552⟩,⟨Z1380,Z4106,Z1380,Z1380⟩,(R u121 Z2098 121),Z2760⟩,⟨⟨Z735,Z3764,Z735,Z735⟩,Z1519,Z2307,Z2867⟩,⟨⟨(R Z945 u91 91),Z3944,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1693,Z2422,(R Z3102 u123 123)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3307,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1172,Z4056,Z1172,Z1172⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨Z590,Z3570,Z590,Z590⟩,⟨Z1421,(R Z4123 u107 107),Z1421,Z1421⟩,Z2158,Z2790⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,Z1540,Z2334,Z2903⟩,⟨⟨Z990,Z3965,Z990,Z990⟩,Z1727,Z2460,(R (R Z3181 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3193,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z3974,Z1003,Z1003⟩,Z1741,Z2472⟩,⟨⟨(R u65 Z411 65),Z3314,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1184,Z4061,Z1184,Z1184⟩,(R u70 Z1940 70),Z2677⟩,⟨⟨Z609,Z3594,Z609,Z609⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4128 u107 107),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2166,Z2796⟩,⟨⟨Z791,Z3861,Z791,Z791⟩,Z1547,Z2341,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3247,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1043,Z4000,Z1043,Z1043⟩,Z1810,(R u121 Z2531 121)⟩,⟨⟨Z451,Z3353,Z451,Z451⟩,⟨(R u121 Z1260 121),Z4077,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1993 71),Z2696⟩,⟨⟨(R u6 Z644 6),Z3654,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1479,Z4144,Z1479,Z1479⟩,Z2236,Z2817⟩,⟨⟨Z854,Z3904,Z854,Z854⟩,Z1613,Z2368,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3273,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),Z4028,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1846,Z2589⟩,⟨⟨Z484,Z3427,Z484,Z484⟩,⟨Z1318,Z4095,Z1318,Z1318⟩,Z2033,Z2748⟩,⟨⟨(R u7 Z706 7),Z3733,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1500,Z4160,Z1500,Z1500⟩,Z2280,Z2849⟩,⟨⟨Z895,Z3924,Z895,Z895⟩,Z1639,Z2387,Z3090⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3296,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4045,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,(R Z2645 u123 123)⟩,⟨⟨Z567,Z3517,Z567,Z567⟩,⟨Z1387,Z4112,Z1387,Z1387⟩,Z2117,Z2770⟩,⟨⟨Z751,Z3782,Z751,Z751⟩,Z1526,Z2323,Z2882⟩,⟨⟨Z962,(R Z3950 u91 91),Z962,Z962⟩,Z1704,(R Z2433 u107 107),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3203,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,Z3980,Z1013,Z1013⟩,Z1745,Z2483⟩,⟨⟨Z422,Z3318,Z422,Z422⟩,⟨Z1194,(R Z4065 u91 91),Z1194,Z1194⟩,(R u70 Z1947 70),Z2681⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,⟨Z1457,Z4132,Z1457,Z1457⟩,(R Z2192 u41 41),Z2802⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1570,Z2351,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3258 u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1053 u69 69),Z4016,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1824,Z2560⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨(R Z1290 u25 25),Z4082,(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u71 Z2000 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u70 Z664 70),Z3661,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1483,Z4148,Z1483,Z1483⟩,Z2262,Z2834⟩,⟨⟨Z863,Z3908,Z863,Z863⟩,Z1618,Z2374,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3277,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),(R Z4033 u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1850,Z2593⟩,⟨⟨Z501,Z3439,Z501,Z501⟩,⟨(R u59 Z1329 59),Z4099,(R u59 Z1329 59),(R u59 Z1329 59)⟩,Z2049,Z2752⟩,⟨⟨(R u71 Z721 71),Z3756,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1511,Z4164,Z1511,Z1511⟩,(R (R Z2299 u41 41) u61 61),Z2855⟩,⟨⟨Z902,Z3932,Z902,Z902⟩,(R u65 Z1673 65),Z2394,Z3095⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3300,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2650⟩,⟨⟨Z574,Z3531,Z574,Z574⟩,⟨Z1413,Z4116,Z1413,Z1413⟩,(R (R Z2142 u41 41) u58 58),Z2782⟩,⟨⟨Z760,Z3803,Z760,Z760⟩,Z1531,Z2327,Z2886⟩,⟨⟨Z976,Z3955,Z976,Z976⟩,Z1715,Z2444,(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3207,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1025 u5 5),(R Z3985 u91 91),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1754,Z2487⟩,⟨⟨Z431,Z3327,Z431,Z431⟩,⟨Z1207,(R Z4069 u91 91),Z1207,Z1207⟩,Z1952,Z2685⟩,⟨⟨Z625,Z3619,Z625,Z625⟩,⟨Z1465,Z4136,Z1465,Z1465⟩,Z2226,Z2806⟩,⟨⟨(R u65 Z832 65),Z3878,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1582 u91 91),Z2359,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z141,(R Z3263 u123 123),Z141,Z141⟩,⟨(R u6 Z1060 6),Z4020,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1829,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z469,Z3385,Z469,Z469⟩,⟨Z1297,Z4086,Z1297,Z1297⟩,Z2005,Z2730⟩,⟨⟨(R u70 Z673 70),Z3691,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1488,Z4152,Z1488,Z1488⟩,Z2266,Z2839⟩,⟨⟨Z876,Z3914,Z876,Z876⟩,Z1623,Z2379,(R u59 (R u57 Z3010 57) 59)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3281,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1866,Z2627⟩,⟨⟨Z527,Z3472,Z527,Z527⟩,⟨Z1377,(R Z4103 u107 107),Z1377,Z1377⟩,Z2061,Z2757⟩,⟨⟨(R u71 Z729 71),Z3761,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2304,Z2859⟩,⟨⟨Z928,Z3937,Z928,Z928⟩,(R u65 Z1684 65),Z2412,(R Z3099 u123 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3304,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,(R Z4053 u107 107),Z1163,Z1163⟩,(R u6 Z1912 6),Z2659⟩,⟨⟨Z578,Z3566,Z578,Z578⟩,⟨Z1417,Z4120,Z1417,Z1417⟩,Z2150,Z2786⟩,⟨⟨Z775,Z3826,Z775,Z775⟩,Z1536,Z2331,Z2890⟩,⟨⟨Z985,(R Z3960 u107 107),Z985,Z985⟩,Z1722,Z2457,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3211,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,(R Z3995 u107 107),Z1035,Z1035⟩,Z1784,(R u121 Z2523 121)⟩,⟨⟨Z440,Z3337,Z440,Z440⟩,⟨Z1214,(R Z4073 u91 91),Z1214,Z1214⟩,(R u7 Z1976 7),Z2689⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,⟨Z1475,Z4140,Z1475,Z1475⟩,Z2230,Z2810⟩,⟨⟨Z840,Z3897,Z840,Z840⟩,Z1587,Z2363,(R u121 Z2973 121)⟩⟩,⟨⟨⟨Z187,Z3267,Z187,Z187⟩,⟨Z1079,Z4024,Z1079,Z1079⟩,Z1837,Z2580⟩,⟨⟨Z477,Z3415,Z477,Z477⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,Z2022,Z2739⟩,⟨⟨(R u70 Z679 70),Z3712,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1494,Z4156,Z1494,Z1494⟩,(R Z2271 u107 107),Z2844⟩,⟨⟨Z886,(R Z3919 u107 107),Z886,Z886⟩,Z1635,Z2383,(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3292,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4041,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,Z2639⟩,⟨⟨Z553,Z3510,Z553,Z553⟩,⟨Z1381,Z4107,Z1381,Z1381⟩,(R u121 Z2100 121),Z2764⟩,⟨⟨Z739,Z3775,Z739,Z739⟩,Z1520,Z2311,Z2868⟩,⟨⟨(R Z948 u91 91),Z3946,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1695,Z2424,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3308,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1174,Z4057,Z1174,Z1174⟩,(R u6 Z1923 6),Z2672⟩,⟨⟨Z596,Z3574,Z596,Z596⟩,⟨(R Z1422 u91 91),(R Z4124 u107 107),(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2160,Z2791⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,Z1541,Z2335,Z2906⟩,⟨⟨Z998,Z3966,Z998,Z998⟩,Z1730,Z2461,(R Z3182 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z3976,Z1004,Z1004⟩,Z1742,Z2479⟩,⟨⟨(R u65 Z412 65),Z3315,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1186,Z4062,Z1186,Z1186⟩,(R u70 Z1941 70),Z2678⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4129 u107 107),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2167,Z2797⟩,⟨⟨(R u1 Z795 1),Z3866,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1559,Z2342,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3251,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1045,Z4011,Z1045,Z1045⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨Z454,Z3372,Z454,Z454⟩,⟨(R u121 Z1261 121),Z4078,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u6 Z653 6),Z3656,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1480,Z4145,Z1480,Z1480⟩,Z2238,Z2820⟩,⟨⟨Z856,Z3905,Z856,Z856⟩,Z1614,Z2369,(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3274,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1847,Z2590⟩,⟨⟨Z495,Z3433,Z495,Z495⟩,⟨Z1319,Z4096,Z1319,Z1319⟩,Z2034,Z2749⟩,⟨⟨(R u71 Z714 71),Z3735,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1508,Z4161,Z1508,Z1508⟩,Z2285,Z2850⟩,⟨⟨Z896,Z3926,Z896,Z896⟩,(R u1 Z1644 1),Z2388,Z3091⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3297,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4046,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,(R Z2646 u123 123)⟩,⟨⟨Z568,Z3519,Z568,Z568⟩,⟨Z1389,(R Z4113 u107 107),Z1389,Z1389⟩,(R (R Z2138 u41 41) u58 58),Z2771⟩,⟨⟨Z752,Z3783,Z752,Z752⟩,Z1528,Z2324,Z2883⟩,⟨⟨Z964,Z3952,Z964,Z964⟩,Z1705,Z2435,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3204,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1015,Z3981,Z1015,Z1015⟩,Z1746,Z2484⟩,⟨⟨Z424,Z3319,Z424,Z424⟩,⟨Z1196,(R Z4066 u91 91),Z1196,Z1196⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,⟨Z1459,Z4133,Z1459,Z1459⟩,Z2223,Z2803⟩,⟨⟨(R u65 Z826 65),Z3875,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1575,Z2356,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3259 u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1054 u69 69),(R Z4017 u91 91),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1825,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨(R (R Z1291 u25 25) u58 58),Z4083,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3663,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1485,Z4149,Z1485,Z1485⟩,Z2263,Z2836⟩,⟨⟨Z868,(R Z3909 u91 91),Z868,Z868⟩,Z1619,Z2376,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3278,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1102 70),Z4034,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1851,Z2594⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3441,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R Z1343 u25 25),Z4100,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z2051,Z2753⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1512,Z4165,Z1512,Z1512⟩,(R (R Z2301 u41 41) u61 61),Z2856⟩,⟨⟨Z905,Z3934,Z905,Z905⟩,(R u65 Z1676 65),Z2395,Z3096⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3301,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4050,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,⟨Z1414,Z4117,Z1414,Z1414⟩,(R Z2143 u58 58),Z2783⟩,⟨⟨Z761,Z3805,Z761,Z761⟩,Z1533,Z2328,Z2887⟩,⟨⟨Z977,Z3956,Z977,Z977⟩,Z1716,Z2449,(R u121 Z3148 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3208,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),(R Z3986 u91 91),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,(R u121 Z2516 121)⟩,⟨⟨Z433,Z3331,Z433,Z433⟩,⟨Z1210,(R Z4070 u91 91),Z1210,Z1210⟩,Z1958,Z2686⟩,⟨⟨(R Z627 u69 69),Z3620,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1466,Z4137,Z1466,Z1466⟩,Z2227,Z2807⟩,⟨⟨(R u65 Z834 65),Z3879,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1583 u91 91),Z2360,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z161,Z3264,Z161,Z161⟩,⟨(R u6 Z1063 6),Z4021,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1830,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z472,Z3386,Z472,Z472⟩,⟨Z1298,Z4088,Z1298,Z1298⟩,Z2011,Z2733⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1491,Z4153,Z1491,Z1491⟩,Z2268,Z2840⟩,⟨⟨Z878,Z3915,Z878,Z878⟩,Z1624,Z2380,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3282,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),(R Z4038 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,Z2630⟩,⟨⟨Z550,Z3488,Z550,Z550⟩,⟨Z1378,Z4104,Z1378,Z1378⟩,Z2063,Z2758⟩,⟨⟨(R u71 Z730 71),Z3762,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2305,Z2863⟩,⟨⟨Z931,Z3938,Z931,Z931⟩,(R u65 Z1685 65),Z2416,(R Z3100 u123 123)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4054,Z1168,Z1168⟩,(R u6 Z1914 6),Z2660⟩,⟨⟨Z579,Z3568,Z579,Z579⟩,⟨Z1419,Z4121,Z1419,Z1419⟩,Z2154,Z2787⟩,⟨⟨Z777,Z3827,Z777,Z777⟩,Z1538,Z2332,Z2891⟩,⟨⟨Z986,Z3963,Z986,Z986⟩,Z1724,Z2458,(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3241,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,(R Z3996 u107 107),Z1037,Z1037⟩,(R Z1794 u107 107),(R u121 Z2525 121)⟩,⟨⟨Z442,Z3339,Z442,Z442⟩,⟨(R u121 Z1249 121),(R Z4074 u91 91),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1978 7),Z2690⟩,⟨⟨(R u6 Z635 6),Z3644,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1476,Z4141,Z1476,Z1476⟩,Z2232,Z2811⟩,⟨⟨Z845,Z3900,Z845,Z845⟩,Z1609,Z2365,(R u121 Z2974 121)⟩⟩,⟨⟨⟨Z188,Z3268,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2581⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,⟨Z1313,(R Z4092 u107 107),Z1313,Z1313⟩,Z2023,Z2742⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,⟨Z1496,Z4157,Z1496,Z1496⟩,(R Z2273 u107 107),Z2845⟩,⟨⟨Z889,(R Z3920 u107 107),Z889,Z889⟩,Z1636,Z2384,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3293,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4042,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R Z2641 u123 123)⟩,⟨⟨Z561,Z3512,Z561,Z561⟩,⟨Z1383,Z4108,Z1383,Z1383⟩,(R u121 Z2107 121),Z2766⟩,⟨⟨Z745,Z3776,Z745,Z745⟩,Z1522,Z2313,Z2869⟩,⟨⟨(R Z949 u91 91),Z3947,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1696,(R Z2429 u107 107),Z3104⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3309,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1176,Z4058,Z1176,Z1176⟩,(R u6 Z1924 6),Z2674⟩,⟨⟨Z599,Z3575,Z599,Z599⟩,⟨Z1428,(R Z4125 u107 107),Z1428,Z1428⟩,Z2161,Z2792⟩,⟨⟨Z787,Z3831,Z787,Z787⟩,Z1543,Z2337,Z2907⟩,⟨⟨Z1000,Z3968,Z1000,Z1000⟩,Z1731,Z2465,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866827 ok1866827)
