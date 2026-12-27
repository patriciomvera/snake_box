import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s1047691 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8121147479) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 3539287) (lf 57728185999397) (lf 57728185999397)) (node (lf 140200686117039) (lf 131954281152576) (lf 140200686117039) (lf 140200686117039)) (lf 69825364418591)) (node (node (lf 270353) (lf 140754603065566) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 3187075) (lf 12819226795) (lf 12819226795)) (lf 47833655337027) (lf 131407277777063)) (node (node (lf 7969822190145161560200) (lf 3547567) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167352037526) (lf 12214919222) (lf 101167352037526) (lf 101167352037526)) (lf 14832738501) (lf 109412288176133265261609034)) (node (node (lf 106113677910169) (lf 3522861) (lf 106113677910169) (lf 106113677910169)) (node (lf 104466155389082) (lf 109961363914776) (lf 104466155389082) (lf 104466155389082)) (lf 12618104422856248573974) (lf 110620845065368920025317422))) (node (node (node (lf 73735) (lf 141303956185305) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 3490145) (lf 1400875) (lf 1400875)) (node (lf 35738356260913) (lf 15301640278) (lf 35738356260913) (lf 35738356260913)) (lf 141302345490653)) (node (node (lf 29139004497941) (lf 70926889590897) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 1105925) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 66527500755017)) (node (node (lf 2214830101) (lf 3293455) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023605) (lf 15704342535) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 59930565189677)) (node (node (lf 6644097059) (lf 3424567) (lf 6644097059) (lf 6644097059)) (node (lf 68723570810925) (lf 11275026472) (lf 68723570810925) (lf 68723570810925)) (lf 15101272217) (lf 8855513644349823500462))) (node (node (node (lf 630813) (lf 8523833403) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 3506535) (lf 7315267629) (lf 7315267629)) (node (lf 106115691323553) (lf 126458870415456) (lf 106115691323553) (lf 106115691323553)) (lf 6913024067)) (node (node (lf 84022336846697872777953286) (lf 141304358969537) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 12885991488) (lf 3959840787) (lf 3959840787)) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 1302559) (lf 3490073) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 12214255633) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 810742502202318980) (lf 3375425) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7084401006900703232156) (lf 126455917625396) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1810525) (lf 111225898279994892218925104))) (node (node (node (lf 385055) (lf 140754468831452) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 3506545) (lf 1433647) (lf 1433647)) (node (lf 6644392003) (lf 139653412798566) (lf 6644392003) (lf 6644392003)) (lf 129757943210180)) (node (node (lf 48929945329673) (lf 9482770506747171569856) (lf 48929945329673) (lf 48929945329673)) (node (lf 103366241058964) (lf 16643981317) (lf 103366241058964) (lf 103366241058964)) (lf 6241755211) (lf 132506789159081)) (node (node (lf 10671579287) (lf 3309861) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433495704) (lf 15436226662) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1810629) (lf 1957999)) (node (node (lf 88859811120685952352403462) (lf 3457353) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 136351656640566) (lf 34638576148527) (lf 34638576148527)) (lf 16980353229) (lf 958515)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523800631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678582308) (lf 3391835) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551866551) (lf 13422477384) (lf 140200551866551) (lf 140200551866551)) (lf 139652943691934)) (node (node (lf 1319057) (lf 140203706269886) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 3416479) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 1071984270166769830)) (node (node (lf 50031738740763) (lf 3227913) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558581) (lf 13422362631) (lf 35737953558581) (lf 35737953558581)) (lf 5436465227) (lf 130857723322570)) (node (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026781) (lf 125354526933016) (lf 35738222026781) (lf 35738222026781)) (lf 53332287348761) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 140754200363224) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 3228003) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 35738221944865) (lf 16643981398) (lf 35738221944865) (lf 35738221944865)) (lf 123709890896033)) (node (node (lf 10537345173) (lf 70926889525313) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607913) (lf 1089553) (lf 132504104607913) (lf 132504104607913)) (lf 44535120437257) (lf 62129454227529)) (node (node (lf 6241361941) (lf 3178773) (lf 6241361941) (lf 6241361941)) (node (lf 35737953443865) (lf 16643981319) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 62129722662989)) (node (node (lf 29139809902627) (lf 3178809) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472891) (lf 128654135607336) (lf 139101174472891) (lf 139101174472891)) (lf 136904298930377) (lf 1974385))) (node (node (node (lf 1417361) (lf 2072701) (lf 1417361) (lf 1417361)) (node (lf 90673421238059478307651620) (lf 3457387) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 141300197630113) (lf 138553498501216) (lf 141300197630113) (lf 141300197630113)) (lf 106993846205060452603936802)) (node (node (lf 86871620378758) (lf 141304224751857) (lf 86871620378758) (lf 86871620378758)) (node (lf 93089501971846011145191444) (lf 737285) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1663051) (lf 132506789404841)) (node (node (lf 6375612447) (lf 3244315) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703129) (lf 12886089792) (lf 106115288703129) (lf 106115288703129)) (lf 101553901350691461298487312) (lf 132507057823949)) (node (node (lf 25841275035683) (lf 3506497) (lf 25841275035683) (lf 25841275035683)) (node (lf 9298010295745849426076) (lf 138550545711156) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 68725718605901) (lf 141303419363561))) (node (node (node (lf 1302673) (lf 1153060608667254972) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 3424627) (lf 7449485359) (lf 7449485359)) (node (lf 55530505150531) (lf 136355548954736) (lf 55530505150531) (lf 55530505150531)) (lf 129757741613220)) (node (node (lf 84628054252196339615170568) (lf 3187075) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 30239992635415) (lf 17046683653) (lf 30239992635415) (lf 30239992635415)) (lf 7315529805) (lf 8855486620552901755048)) (node (node (lf 14966579351) (lf 3375401) (lf 14966579351) (lf 14966579351)) (node (lf 34638710399003) (lf 16107315312) (lf 34638710399003) (lf 34638710399003)) (lf 14832836757) (lf 62129856929839)) (node (node (lf 819750800968704134) (lf 3342667) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823216705567) (lf 12482986042) (lf 69823216705567) (lf 69823216705567)) (lf 53332690034775) (lf 1007715)))) (node (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 3178845) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551833759) (lf 126457259802696) (lf 140200551833759) (lf 140200551833759)) (lf 53332690018385)) (node (node (lf 1812111379) (lf 70927023841377) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 3539325) (lf 62125695688745) (lf 62125695688745)) (lf 98530627489893313900199942) (lf 1908841)) (node (node (lf 10604478619) (lf 3244301) (lf 10604478619) (lf 10604478619)) (node (lf 35737953558569) (lf 737287) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 130857655943338)) (node (node (lf 8265006124671624773776) (lf 3375413) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860085) (lf 136349643374616) (lf 68723570860085) (lf 68723570860085)) (lf 66526963769417) (lf 140203907735759))) (node (node (node (lf 40134926082057) (lf 1153058409375531192) (lf 40134926082057) (lf 40134926082057)) (node (lf 102266259734699) (lf 3424613) (lf 102266259734699) (lf 102266259734699)) (node (lf 96718788228421268288176160) (lf 15301640282) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 9445746397716005126304)) (node (node (lf 30238247673875) (lf 70926620958785) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 11274616837) (lf 3691421747) (lf 3691421747)) (lf 99135754527527676485877768) (lf 57731139051561)) (node (node (lf 14832345243) (lf 3293461) (lf 14832345243) (lf 14832345243)) (node (lf 94300641436780481776779288) (lf 17046683655) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040845519) (lf 68726792429645)) (node (node (lf 55528894308389) (lf 3506491) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021037) (lf 139649252048936) (lf 139100906021037) (lf 139100906021037)) (lf 1117015867454455960) (lf 70926084202545))) (node (node (node (lf 1679493) (lf 114852675792889672658419772) (lf 1679493) (lf 1679493)) (node (lf 15906218155) (lf 3285391) (lf 15906218155) (lf 15906218155)) (node (lf 9445602264933595480224) (lf 131956697071716) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 59930162274341)) (node (node (lf 13745439023113) (lf 141304224686273) (lf 13745439023113) (lf 13745439023113)) (node (lf 93091568025196665124454420) (lf 15301640197) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 50033081278531) (lf 136905372803301)) (node (node (lf 4228112407) (lf 3178785) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 1187926) (lf 136901614280857) (lf 136901614280857)) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 56628003282983) (lf 3195205) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356244527) (lf 109963377180726) (lf 35738356244527) (lf 35738356244527)) (lf 12839366271999406604316) (lf 9445818464107210014928))) (node (node (node (lf 1433735) (lf 115457138711704186634747966) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 3252619) (lf 4228243495) (lf 4228243495)) (node (lf 11953940561512599404548) (lf 139654620758136) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61029942616135)) (node (node (lf 119307817394327) (lf 3260675) (lf 119307817394327) (lf 119307817394327)) (node (lf 93696104703966975552176150) (lf 1187975) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 100344827939109294114947140) (lf 61030211084387)) (node (node (lf 53330676293663) (lf 3506473) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178124558541550665754) (lf 16912621692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 52232775720983) (lf 69826572574799)) (node (node (lf 26940786663461) (lf 3178833) (lf 26940786663461) (lf 26940786663461)) (node (lf 96114251527134608856825886) (lf 139650460008506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 69825498701903) (lf 8389599349)))) (node (node (node (node (lf 1220741) (lf 113643749955258445950812216) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 3375457) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588751483038) (lf 138551887888456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 106390194929471084095471648)) (node (node (lf 10109040946669330530323) (lf 70927023808577) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 62126769446957) (lf 3441023) (lf 62126769446957) (lf 62126769446957)) (lf 126457260597382) (lf 57731273498665)) (node (node (lf 2214830107) (lf 3162383) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136297) (lf 15301640199) (lf 66524279136297) (lf 66524279136297)) (lf 7449731143) (lf 62129722712141)) (node (node (lf 3422855203) (lf 3506485) (lf 3422855203) (lf 3422855203)) (node (lf 35738221977629) (lf 100066832859176) (lf 35738221977629) (lf 35738221977629)) (lf 12691900407449987498056) (lf 140203773485263))) (node (node (node (lf 110512261243017) (lf 8389615707) (lf 110512261243017) (lf 110512261243017)) (node (lf 3020251173) (lf 3359079) (lf 3020251173) (lf 3020251173)) (node (lf 106115691421873) (lf 16643981402) (lf 106115691421873) (lf 106115691421873)) (lf 7181475939)) (node (node (lf 47832447000599) (lf 141304359002337) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 12214255621) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 66527500509225)) (node (node (lf 12684861589) (lf 3277079) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297269) (lf 11274616849) (lf 136901614297269) (lf 136901614297269)) (lf 62127843434569) (lf 139104396091627)) (node (node (lf 88255274414894044026257412) (lf 3309885) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472877) (lf 12080300084) (lf 139101174472877) (lf 139101174472877)) (lf 12765696389844770185242) (lf 111225898279995991999184944))) (node (node (node (lf 918828892453732484) (lf 114852675792886373586534460) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992677) (lf 3408241) (lf 12684992677) (lf 12684992677)) (node (lf 5033730115) (lf 128658296356966) (lf 5033730115) (lf 5033730115)) (lf 107598678058756990325784612)) (node (node (lf 31338296188951) (lf 141303956119745) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163456660) (lf 15704342533) (lf 846777897163456660) (lf 846777897163456660)) (lf 13826097355) (lf 136904835899561)) (node (node (lf 10805829787) (lf 3457315) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 15033573472) (lf 136901614182553) (lf 136901614182553)) (lf 8855378520966094717072) (lf 8855504637150434525356)) (node (node (lf 56628540137507) (lf 3227975) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356211743) (lf 125356540198966) (lf 35738356211743) (lf 35738356211743)) (lf 16980386013) (lf 9445818464106941382832))) (node (node (node (lf 1695919) (lf 141304358887647) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 3449251) (lf 11879702699) (lf 11879702699)) (lf 15369609413) (lf 108203214782563847118798918)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015777091735) (lf 11275395112) (lf 105015777091735) (lf 105015777091735)) (lf 15906480331) (lf 59930565173291)) (node (node (lf 53330676293657) (lf 3244331) (lf 53330676293657) (lf 53330676293657)) (node (lf 104466222637226) (lf 98966247473176) (lf 104466222637226) (lf 104466222637226)) (lf 12617996333166656798742) (lf 69826438324303)) (node (node (lf 57727649128487) (lf 3408215) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117051) (lf 123158187999296) (lf 140200686117051) (lf 140200686117051)) (lf 52232909938719) (lf 8389566517))))) (node (node (node (node (node (lf 286739) (lf 8121147447) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 3178841) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117023) (lf 136352327729216) (lf 140200686117023) (lf 140200686117023)) (lf 140202833862863)) (node (node (lf 401425) (lf 140754603065534) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 3219847) (lf 16040452267) (lf 16040452267)) (lf 56629748359235) (lf 131407143297191)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 12483354682) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 109412288176133265261609002)) (node (node (lf 123708011454623) (lf 3440943) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 10201251864) (lf 1548349) (lf 1548349)) (lf 1777753) (lf 110621361578709332567638062))) (node (node (node (lf 188423) (lf 141303956185273) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 3514795) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738356260897) (lf 15435874390) (lf 35738356260897) (lf 35738356260897)) (lf 123710025212065)) (node (node (lf 10182728842672787832836) (lf 70926889590881) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132503030849705) (lf 1089543) (lf 132503030849705) (lf 132503030849705)) (lf 48933703852103) (lf 66527500754985)) (node (node (lf 4093911069) (lf 3326223) (lf 4093911069) (lf 4093911069)) (node (lf 31339638497305) (lf 15704580202) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3473719) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810909) (lf 123156577386536) (lf 68723570810909) (lf 68723570810909)) (lf 16711885001) (lf 9372026984762365821102))) (node (node (node (lf 630829) (lf 8255266907) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 3539303) (lf 4094009381) (lf 4094009381)) (node (lf 141300197744817) (lf 128657893703776) (lf 141300197744817) (lf 141300197744817)) (lf 6913024035)) (node (node (lf 84023517438318590189256710) (lf 141304358904033) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 13422862408) (lf 1482805) (lf 1482805)) (lf 8560262138234951729288) (lf 128108608659625)) (node (node (lf 2214846491) (lf 3522841) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 12215001142) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 1026915284316102788) (lf 3408193) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 9298023808194401697964) (lf 128654940913716) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332555817037) (lf 132507192107241))) (node (node (node (lf 647199) (lf 140754468831420) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 3539313) (lf 3288719403) (lf 3288719403)) (node (lf 1613893) (lf 131957099724906) (lf 1613893) (lf 1613893)) (lf 129757943210148)) (node (node (lf 48932092846101) (lf 9482770506746634698944) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 16644087928) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 136904835670185)) (node (node (lf 12819095707) (lf 3211559) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405299277976) (lf 15704342545) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1810581) (lf 62129856929895)) (node (node (lf 100617059377319) (lf 3162443) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148511) (lf 138550679928886) (lf 34638576148511) (lf 34638576148511)) (lf 16980353181) (lf 1007735)))) (node (node (node (node (lf 1097860) (lf 7986798679) (lf 1097860) (lf 1097860)) (node (lf 89464347790445215167578120) (lf 3440987) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551866543) (lf 13422510152) (lf 140200551866543) (lf 140200551866543)) (lf 1843297)) (node (node (lf 1450129) (lf 2105473) (lf 1450129) (lf 1450129)) (node (lf 26941189365801) (lf 3441021) (lf 26941189365801) (lf 26941189365801)) (lf 47834057990211) (lf 127558852591782)) (node (node (lf 50031738707987) (lf 3260681) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813353) (lf 13422878792) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 130857723322538)) (node (node (lf 123708011454617) (lf 3211569) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311931) (lf 126454038577176) (lf 68723839311931) (lf 68723839311931)) (lf 66526426882121) (lf 140203907735783))) (node (node (node (lf 1237127) (lf 140754200363192) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 3260771) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 96716463925156082222497824) (lf 16912449622) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 141302345474209)) (node (node (lf 12147957909) (lf 70926889394241) (lf 12147957909) (lf 12147957909)) (node (lf 7084346957107568115856) (lf 1187973) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 48933166948361) (lf 62129454227497)) (node (node (lf 6241624093) (lf 3195157) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023593) (lf 16644104312) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 62129722662957)) (node (node (lf 55528894275619) (lf 3359035) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665325) (lf 131952670539816) (lf 103916399665325) (lf 103916399665325)) (lf 123709622395033) (lf 62129856946281))) (node (node (node (lf 1679505) (lf 68727732019261) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 3309933) (lf 11879686315) (lf 11879686315)) (node (lf 7121298999747529801888) (lf 139653010145376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1876069)) (node (node (lf 100066162565254) (lf 141304224751841) (lf 100066162565254) (lf 100066162565254)) (node (lf 93091568025198314593337380) (lf 1089626) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 50032947060803) (lf 136904835915977)) (node (node (lf 2080595991) (lf 3277083) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 13422362641) (lf 136902151184565) (lf 136902151184565)) (lf 123709085573321) (lf 132507057823917)) (node (node (lf 30239321546787) (lf 3522881) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808193998979228) (lf 139650057355316) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 68725718605853) (lf 141303419347177))) (node (node (node (lf 1433745) (lf 2089087) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 3473779) (lf 3154468903) (lf 3154468903)) (node (lf 55530505183301) (lf 138554572243056) (lf 55530505183301) (lf 55530505183301)) (lf 1062977070777794724)) (node (node (lf 84628054252200188107210760) (lf 3195139) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638307581975) (lf 17046741118) (lf 34638307581975) (lf 34638307581975)) (lf 6241755205) (lf 9150666052579047833768)) (node (node (lf 1318945) (lf 3408169) (lf 1318945) (lf 1318945)) (node (lf 34638576115755) (lf 16643981329) (lf 34638576115755) (lf 34638576115755)) (lf 14832672917) (lf 69826572574823)) (node (node (lf 1035923583082487942) (lf 3457357) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 69823216672815) (lf 123157785346106) (lf 69823216672815) (lf 69823216672815)) (lf 69825498701915) (lf 1007667)))) (node (node (node (node (lf 303109) (lf 66527500640313) (lf 303109) (lf 303109)) (node (lf 128104984289447) (lf 3277149) (lf 128104984289447) (lf 128104984289447)) (node (lf 7084410014100092207262) (lf 128656283091016) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332555735073)) (node (node (lf 3422724115) (lf 70927023841345) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 3359103) (lf 62126769446959) (lf 62126769446959)) (lf 98531217785703672605851654) (lf 62129454243941)) (node (node (lf 12483526811) (lf 3260685) (lf 12483526811) (lf 12483526811)) (node (lf 35737953558553) (lf 1106010) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 1941613)) (node (node (lf 8265006124671490523280) (lf 3391797) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570860077) (lf 138548666662936) (lf 68723570860077) (lf 68723570860077)) (lf 53332287234073) (lf 140203907735727))) (node (node (node (lf 79790579942186610048679940) (lf 1153058409375531192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128654538801323) (lf 3457381) (lf 128654538801323) (lf 128654538801323)) (node (lf 96718788228421268019740704) (lf 15435874394) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9445746397715736690848)) (node (node (lf 47830433718291) (lf 70926084087873) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959857203) (lf 11275378728) (lf 3959857203) (lf 3959857203)) (lf 99135754527527676485861384) (lf 66528037642313)) (node (node (lf 10805813397) (lf 3162391) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719541) (lf 17046757502) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 68726792429613)) (node (node (lf 55528894341157) (lf 3522875) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021021) (lf 100067638165556) (lf 139100906021021) (lf 139100906021021)) (lf 52233044189211) (lf 62129722695761))) (node (node (node (lf 1417373) (lf 114852675792889672658288700) (lf 1417373) (lf 1417373)) (node (lf 11879686309) (lf 3309935) (lf 11879686309) (lf 11879686309)) (node (lf 9445602264933327044768) (lf 136354743648356) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 107598678076773038304280644)) (node (node (lf 31337759301653) (lf 141304224555201) (lf 31337759301653) (lf 31337759301653)) (node (lf 93091568025198314593222676) (lf 15301910628) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 58829979639883) (lf 132506789388489)) (node (node (lf 6375596055) (lf 3211553) (lf 6375596055) (lf 6375596055)) (node (lf 106115288604825) (lf 737297) (lf 106115288604825) (lf 106115288604825)) (lf 132506252353741) (lf 139104127590573)) (node (node (lf 56628540153895) (lf 3227973) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244511) (lf 12214517814) (lf 35738356244511) (lf 35738356244511)) (lf 12839492372788972978204) (lf 9445818464107210014896))) (node (node (node (lf 1695879) (lf 115457138711704186634616894) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 3375481) (lf 7449468967) (lf 7449468967)) (node (lf 13758963909) (lf 139654889193596) (lf 13758963909) (lf 13758963909)) (lf 61029808365639)) (node (node (lf 101715631349909) (lf 3293443) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123407757334) (lf 10200743943) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14027432139) (lf 61030211084363)) (node (node (lf 35736342732825) (lf 3522857) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178115550791936065562) (lf 17046683665) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 48934106488855) (lf 69826572574767)) (node (node (lf 31338833174565) (lf 3211601) (lf 31338833174565) (lf 31338833174565)) (node (lf 96114251522628260181950494) (lf 109964048269376) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 69825498701855) (lf 8121131109)))) (node (node (node (node (lf 1351813) (lf 113643491687329514818043960) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 3408225) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9371810785588483047582) (lf 139651399532616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106390194929471083827036192)) (node (node (lf 1220629) (lf 70927023743073) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 3473791) (lf 62126769446953) (lf 62126769446953)) (lf 126457663250566) (lf 66528037642343)) (node (node (lf 1946378261) (lf 3211535) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136281) (lf 15301927012) (lf 66524279136281) (lf 66524279136281)) (lf 7449862223) (lf 62129722712109)) (node (node (lf 6644080675) (lf 3522869) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311925) (lf 105564391079976) (lf 68723839311925) (lf 68723839311925)) (lf 12691900407449987383320) (lf 140203773485231))) (node (node (node (lf 6198790635083801870468) (lf 8389615675) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234859) (lf 3408231) (lf 7315234859) (lf 7315234859)) (node (lf 106115691421857) (lf 16912449626) (lf 106115691421857) (lf 106115691421857)) (lf 6778806339)) (node (node (lf 47830836371475) (lf 141304359002305) (lf 47830836371475) (lf 47830836371475)) (node (lf 3691405347) (lf 12214902838) (lf 3691405347) (lf 3691405347)) (lf 128107668971721) (lf 108807751488355205487820872)) (node (node (lf 14832345237) (lf 3375385) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719529) (lf 11275477032) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 132507057873069)) (node (node (lf 99517413531813) (lf 3162431) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 12080332852) (lf 139101174472861) (lf 139101174472861)) (lf 104576584825608357357895706) (lf 111225344864161882050265136))) (node (node (node (lf 253969) (lf 141304224653533) (lf 253969) (lf 253969)) (node (lf 15906218149) (lf 3441009) (lf 15906218149) (lf 15906218149)) (node (lf 6644342851) (lf 131956831289446) (lf 6644342851) (lf 6644342851)) (lf 107598678076771388835266596)) (node (node (lf 48930482233367) (lf 141303419248833) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366442524836) (lf 15704563818) (lf 103366442524836) (lf 103366442524836)) (lf 1679437) (lf 128108474212521)) (node (node (lf 10805829783) (lf 3178789) (lf 10805829783) (lf 10805829783)) (node (lf 7084382990303170461848) (lf 15301640209) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8855446076609906966672) (lf 9298240007368015970476)) (node (node (lf 56628540203047) (lf 3342663) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956087) (lf 126456051843126) (lf 69823350956087) (lf 69823350956087)) (lf 15101304989) (lf 9445818463007429755056))) (node (node (node (lf 927837191354318982) (lf 141304358887615) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 3473785) (lf 11879702695) (lf 11879702695)) (lf 1026932878649892996) (lf 108203214782563847118798886)) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 12080021511) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 61030076801099)) (node (node (lf 87045020344130017658339344) (lf 3260715) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 104466222637210) (lf 100065759117336) (lf 104466222637210) (lf 104466222637210)) (lf 12618104422856315822102) (lf 69826438324271)) (node (node (lf 31339370061861) (lf 3424599) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691372719) (lf 125357211287616) (lf 106115691372719) (lf 106115691372719)) (lf 69825364451407) (lf 7852564533))))) (node (node (node (node (node (lf 548883) (lf 8523800679) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 3227993) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309487) (lf 138551351017536) (lf 105015911309487) (lf 105015911309487)) (lf 140202833862815)) (node (node (lf 663569) (lf 140754602934462) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 3375485) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 130857454854342)) (node (node (lf 50031738724379) (lf 3178761) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465886920854) (lf 12885426183) (lf 104465886920854) (lf 104465886920854)) (lf 8707854109071898132676) (lf 109412288176132714901618730)) (node (node (lf 106113677893785) (lf 3457327) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 10201284632) (lf 35738222026805) (lf 35738222026805)) (lf 53332287348809) (lf 132507192090855))) (node (node (node (lf 319495) (lf 141303956054201) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 3539297) (lf 58827831894059) (lf 58827831894059)) (node (lf 35738356162593) (lf 15704342614) (lf 35738356162593) (lf 35738356162593)) (lf 123710025179297)) (node (node (lf 10182836931262867980292) (lf 70926889590849) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833321) (lf 1106053) (lf 132503030833321) (lf 132503030833321)) (lf 44535120453641) (lf 57731273269289)) (node (node (lf 6241394717) (lf 3490067) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119913) (lf 16107044871) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3506487) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 95509714830349899919622172) (lf 125355600674856) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14564270233) (lf 9372026984762097385646))) (node (node (node (lf 9887797121271134814212) (lf 8255266875) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 3309929) (lf 7315234853) (lf 7315234853)) (node (lf 106115557171361) (lf 131956428636256) (lf 106115557171361) (lf 106115557171361)) (lf 7181459523)) (node (node (lf 84023517546408279781031942) (lf 141304358904001) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661834789) (lf 704517) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443769480) (lf 136905372803303)) (node (node (lf 2214846487) (lf 3162395) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 12483436602) (lf 136901614297241) (lf 136901614297241)) (lf 101553310987325458780586000) (lf 139104127639725)) (node (node (lf 1026919682631049348) (lf 3440961) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 9298023808194401697948) (lf 131953475846196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 68725987057755) (lf 141303419363565))) (node (node (node (lf 647215) (lf 140754468700348) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 3359091) (lf 3288719399) (lf 3288719399)) (node (lf 42336097181763) (lf 136355146301546) (lf 42336097181763) (lf 42336097181763)) (lf 1062977070777794724)) (node (node (lf 31338296188937) (lf 9482770504547611443392) (lf 31338296188937) (lf 31338296188937)) (node (lf 34638307680295) (lf 16912449541) (lf 34638307680295) (lf 34638307680295)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 14966579355) (lf 3227943) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 15704662122) (lf 1531963) (lf 1531963)) (lf 1613973) (lf 69826572574827)) (node (node (lf 127005875314855) (lf 3195211) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705591) (lf 139650191573046) (lf 69823216705591) (lf 69823216705591)) (lf 1135030266232406172) (lf 974947)))) (node (node (node (node (lf 1089541) (lf 7986798647) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 3490139) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551866527) (lf 123158724870216) (lf 140200551866527) (lf 140200551866527)) (lf 53332690051161)) (node (node (lf 1712273) (lf 70927023841401) (lf 1712273) (lf 1712273)) (node (lf 62125695688749) (lf 3473789) (lf 62125695688749) (lf 62125695688749)) (lf 56630687883331) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 3178765) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772813337) (lf 704519) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 7084274890716363292816) (lf 3244337) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504365) (lf 128653061865496) (lf 33539064504365) (lf 33539064504365)) (lf 48934106505241) (lf 132507192058063))) (node (node (node (lf 1368199) (lf 140754200232120) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 3375461) (lf 129205167038635) (lf 129205167038635)) (node (lf 96718788228421268288241712) (lf 17046683734) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9445746397716005191888)) (node (node (lf 12147990677) (lf 70926621089889) (lf 12147990677) (lf 12147990677)) (node (lf 8855234388183685070992) (lf 10200743941) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 99135754527527676485877828) (lf 66527500738633)) (node (node (lf 10805813403) (lf 3227925) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023577) (lf 16912449543) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 68727060930637)) (node (node (lf 29140078370853) (lf 3391803) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665309) (lf 136350717116456) (lf 103916399665309) (lf 103916399665309)) (lf 136904298930329) (lf 62129856946257))) (node (node (node (lf 1286277) (lf 68726792364093) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 3162479) (lf 11611234469) (lf 11611234469)) (node (lf 9445602264933595545776) (lf 126459138850916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 57731139264549)) (node (node (lf 1253401) (lf 141304224751809) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 15033171973) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 58829040083011) (lf 136904835915945)) (node (node (lf 4228112411) (lf 3440927) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 13422960712) (lf 101716973658265) (lf 101716973658265)) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 56627600613411) (lf 3547567) (lf 56627600613411) (lf 56627600613411)) (node (lf 1564735) (lf 102266795671606) (lf 1564735) (lf 1564735)) (lf 68725987057741) (lf 132507057660081))) (node (node (node (lf 1695889) (lf 69826438225983) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 3506547) (lf 4228243499) (lf 4228243499)) (node (lf 11953832472922519257092) (lf 139654083887216) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1892455)) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 93696104730989123407855654) (lf 1187847) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315497029) (lf 9150666052578913616040)) (node (node (lf 35736342749209) (lf 3424553) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576115739) (lf 16644186232) (lf 34638576115739) (lf 34638576115739)) (lf 120960776175764) (lf 62129856897103)) (node (node (lf 1035927981531652230) (lf 3490125) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 69823216672799) (lf 128655343566906) (lf 69823216672799) (lf 69823216672799)) (lf 53332690001999) (lf 811059)))) (node (node (node (node (lf 565253) (lf 113643749955258445950943320) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 3342685) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371810785588751548590) (lf 131954818023496) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 106390194929471084095537232)) (node (node (lf 1812127763) (lf 70927023808625) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 3383707) (lf 35737416605737) (lf 35737416605737)) (lf 127007486189767) (lf 66527500755045)) (node (node (lf 12483543195) (lf 3293453) (lf 12483543195) (lf 12483543195)) (node (lf 66524816023607) (lf 15033171975) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 62129722712165)) (node (node (lf 2617548835) (lf 3424565) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 139648178307096) (lf 68723570860061) (lf 68723570860061)) (lf 66526963769369) (lf 140203773485287))) (node (node (node (lf 79791760533807327459983364) (lf 8523849851) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 3506533) (lf 1417261) (lf 1417261)) (node (lf 96718788228420168508112928) (lf 15704342618) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 9445746396616225063072)) (node (node (lf 30238650343447) (lf 141304359002361) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 12080021509) (lf 3557187619) (lf 3557187619)) (lf 119311039013063) (lf 66528037642281)) (node (node (lf 12684894365) (lf 3211543) (lf 12684894365) (lf 12684894365)) (node (lf 101717107974313) (lf 10200743953) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412365) (lf 110016382146554406048989228)) (node (node (lf 88253503491431971867082756) (lf 3178813) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138589) (lf 105565196386356) (lf 106115557138589) (lf 106115557138589)) (lf 12765696389844770185290) (lf 62129722499121))) (node (node (node (lf 1679517) (lf 114852675792889672121417788) (lf 1679517) (lf 1679517)) (node (lf 12685025453) (lf 3342703) (lf 12685025453) (lf 12685025453)) (node (lf 9445602263833815416992) (lf 138553766936676) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 107598678076773038304280612)) (node (node (lf 48929945346069) (lf 141303956250849) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916265447589) (lf 15435874309) (lf 103916265447589) (lf 103916265447589)) (lf 58829979607107) (lf 132506789388457)) (node (node (lf 6375858207) (lf 3277089) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184553) (lf 1187930) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353737) (lf 9298240007368016167116)) (node (node (lf 30239724199971) (lf 3342661) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823350956091) (lf 12214550582) (lf 69823350956091) (lf 69823350956091)) (lf 12839492374438441746460) (lf 8892402629997261095088))) (node (node (node (lf 1433759) (lf 115457138711701987074490430) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 3408249) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 61029808365607)) (node (node (lf 101715094446217) (lf 3326211) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730988573316399126) (lf 10201653272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 13758980293) (lf 61030211084331)) (node (node (lf 53328528777241) (lf 3162411) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124557991190806554) (lf 17046839422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 52232641372183) (lf 69826438324327)) (node (node (lf 57727112241189) (lf 3342673) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 12885606464) (lf 106115691405495) (lf 106115691405495)) (lf 52232909938767) (lf 8121131061)))) (node (node (node (node (lf 1613957) (lf 113643749955258445145505848) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 3440993) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9371806279240076607646) (lf 737366) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 106390194929469984315408416)) (node (node (lf 29138736029715) (lf 70927023743041) (lf 29138736029715) (lf 29138736029715)) (node (lf 91880723694654925561987088) (lf 3506559) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1646665) (lf 62129454243913)) (node (node (lf 4093878299) (lf 3244303) (lf 4093878299) (lf 4093878299)) (node (lf 35737953542185) (lf 15435874311) (lf 35737953542185) (lf 35737953542185)) (lf 100949364644900102929465414) (lf 68726792478821)) (node (node (lf 2886000675) (lf 3359031) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311917) (lf 109962437656616) (lf 68723839311917) (lf 68723839311917)) (lf 15101272265) (lf 140203773452495))) (node (node (node (lf 7379454313395251101828) (lf 8523833451) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288703013) (lf 3424615) (lf 3288703013) (lf 3288703013)) (node (lf 106115691389089) (lf 17046683738) (lf 106115691389089) (lf 106115691389089)) (lf 6778806307)) (node (node (lf 47832446984211) (lf 141304358969585) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 12483338298) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769540) (lf 132506789404901)) (node (node (lf 14832607389) (lf 3408153) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719513) (lf 12080021521) (lf 106115288719513) (lf 106115288719513)) (lf 53331750395977) (lf 139104127639781)) (node (node (lf 125906229469349) (lf 3277119) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100905971885) (lf 123157382692916) (lf 139100905971885) (lf 139100905971885)) (lf 12765696388745191309338) (lf 111225898279995991998988336))) (node (node (node (lf 385041) (lf 141304224522429) (lf 385041) (lf 385041)) (node (lf 15906349229) (lf 3457393) (lf 15906349229) (lf 15906349229)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (lf 107598678076773038304034852)) (node (node (lf 18143619751945) (lf 9482770506747171700960) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366442524820) (lf 16107044869) (lf 103366442524820) (lf 103366442524820)) (lf 5436448843) (lf 136905372803273)) (node (node (lf 12819112095) (lf 3195173) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405433594024) (lf 15302008932) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1810649) (lf 9298226494919463764140)) (node (node (lf 88858040197222780681601030) (lf 3375433) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956079) (lf 128655075131446) (lf 69823350956079) (lf 69823350956079)) (lf 139103322218701) (lf 974965))) (node (node (node (lf 1187857) (lf 141304358756543) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 3506553) (lf 12819243183) (lf 12819243183)) (lf 1630279) (lf 108203214755541699262988326)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954168998) (lf 12080701492) (lf 104465954168998) (lf 104465954168998)) (lf 14832771277) (lf 61030076801067)) (node (node (lf 87046200935750735069642768) (lf 3309867) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 855787295844155546) (lf 102264782405656) (lf 855787295844155546) (lf 855787295844155546)) (lf 12618104419557713690646) (lf 69826438291535)) (node (node (lf 26940786647049) (lf 3473751) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691372703) (lf 126456722931776) (lf 106115691372703) (lf 106115691372703)) (lf 69825364451359) (lf 8523817079))))) (node (node (node (node (node (lf 548899) (lf 8523800663) (lf 548899) (lf 548899)) (node (lf 89462576903014139050622984) (lf 3359067) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309471) (lf 139650862661696) (lf 105015911309471) (lf 105015911309471)) (lf 123160269275294)) (node (node (lf 1187977) (lf 1153061708313116862) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 3391869) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 130857454854310)) (node (node (lf 32437673615379) (lf 3211529) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515577) (lf 12886007872) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 131407546245291)) (node (node (lf 123705863938201) (lf 3506479) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026797) (lf 123155503644696) (lf 35738222026797) (lf 35738222026797)) (lf 66526963769431) (lf 140203907735787))) (node (node (node (lf 581639) (lf 136904835801273) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 3195235) (lf 58827831861283) (lf 58827831861283)) (node (lf 35738222010401) (lf 16107044950) (lf 35738222010401) (lf 35738222010401)) (lf 141302345474265)) (node (node (lf 99516339658901) (lf 70926889525345) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 1187845) (lf 132504104607917) (lf 132504104607917)) (lf 48933703852101) (lf 66528037642341)) (node (node (lf 4093878293) (lf 3522835) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 16107233392) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 68727060930661)) (node (node (lf 1351717) (lf 3522871) (lf 1351717) (lf 1351717)) (node (lf 106115557187765) (lf 126455112319016) (lf 106115557187765) (lf 106115557187765)) (lf 16711884953) (lf 9372022478413690945710))) (node (node (node (lf 1286289) (lf 8255135803) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 3391851) (lf 7315365933) (lf 7315365933)) (node (lf 141300197728441) (lf 136354475212896) (lf 141300197728441) (lf 141300197728441)) (lf 7181459491)) (node (node (lf 100615985504407) (lf 141304358772929) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538661720085) (lf 1089622) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 4228128799) (lf 3195163) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703145) (lf 12885426193) (lf 106115288703145) (lf 106115288703145)) (lf 101553901283135817486237712) (lf 139104396091621)) (node (node (lf 1368103) (lf 3473729) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 136351522422836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332555816989) (lf 132507192107217))) (node (node (node (lf 9961593105864873607174) (lf 139104060407996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 3391859) (lf 4228259887) (lf 4228259887)) (node (lf 55530236715075) (lf 139653681234026) (lf 55530236715075) (lf 55530236715075)) (lf 127558718357668)) (node (node (lf 84628054252200188107210772) (lf 3162371) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638307680279) (lf 16912523388) (lf 34638307680279) (lf 34638307680279)) (lf 6241787981) (lf 9150666052579048063144)) (node (node (lf 12819095703) (lf 3309863) (lf 12819095703) (lf 12819095703)) (node (lf 34638710399019) (lf 16107044881) (lf 34638710399019) (lf 34638710399019)) (lf 14832836805) (lf 62129856929871)) (node (node (lf 127005875364007) (lf 3244363) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705583) (lf 105565599039546) (lf 69823216705583) (lf 69823216705583)) (lf 1826911) (lf 974899)))) (node (node (node (node (lf 73733) (lf 7986667575) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 3539291) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551833775) (lf 125357748158536) (lf 140200551833775) (lf 140200551833775)) (lf 53332690051153)) (node (node (lf 1543675923) (lf 70927023841393) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 3506557) (lf 35737416622121) (lf 35737416622121)) (lf 56630687948871) (lf 130857387475110)) (node (node (lf 10404368998033204142098) (lf 3195149) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 1106006) (lf 66524279136309) (lf 66524279136309)) (lf 7449747535) (lf 129758144315562)) (node (node (lf 8264866511433774596240) (lf 3309873) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064504349) (lf 131951596797976) (lf 33539064504349) (lf 33539064504349)) (lf 66526426882073) (lf 132507192058031))) (node (node (node (lf 1630343) (lf 136904768684216) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 3391845) (lf 129205167055019) (lf 129205167055019)) (node (lf 96718788228421268288241696) (lf 15033172058) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 9445746397716005191840)) (node (node (lf 1237015) (lf 70926621089857) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 10201636888) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 99135754527523827993837576) (lf 66527500738601)) (node (node (lf 10537361557) (lf 3277077) (lf 10537361557) (lf 10537361557)) (node (lf 66524279021593) (lf 16912539772) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 68727060930605)) (node (node (lf 55528357437477) (lf 3440955) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021045) (lf 138549740404776) (lf 139100906021045) (lf 139100906021045)) (lf 136903761928345) (lf 62129856946225))) (node (node (node (lf 1417349) (lf 114852675792889672658419804) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 3244399) (lf 12684992683) (lf 12684992683)) (node (lf 9445602264933595545760) (lf 128658162139236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 59930162520101)) (node (node (lf 18143619768341) (lf 141304224686305) (lf 18143619768341) (lf 18143619768341)) (node (lf 93091568007182266614972436) (lf 15033475168) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 58829979623499) (lf 128108608430249)) (node (node (lf 6375596059) (lf 3490079) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280873) (lf 704529) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 30239724216359) (lf 3178821) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244535) (lf 105565330604086) (lf 35738356244535) (lf 35738356244535)) (lf 68725987057693) (lf 132506789224625))) (node (node (node (lf 1302663) (lf 115457138711704186634747998) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 3539315) (lf 7449468971) (lf 7449468971)) (node (lf 11953940559313576148996) (lf 138555109113976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 57731273482311)) (node (node (lf 84122774184073) (lf 3227907) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 1105937) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315628109) (lf 1925227)) (node (node (lf 53328528793625) (lf 3457321) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665770) (lf 16912449553) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 52232775721031) (lf 62129856897071)) (node (node (lf 1384489) (lf 3457359) (lf 1384489) (lf 1384489)) (node (lf 96111964126363120197550110) (lf 136351925076026) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 69825498701911) (lf 13651140118578578866226)))) (node (node (node (node (lf 1122437) (lf 113643749955258445950943288) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 3318163) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9371810785588751548574) (lf 136352864600136) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 106390194929471084095537184)) (node (node (lf 3422740499) (lf 70927023808609) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672361) (lf 3408255) (lf 62125695672361) (lf 62125695672361)) (lf 113263121064070) (lf 57731273498697)) (node (node (lf 1286173) (lf 3326221) (lf 1286173) (lf 1286173)) (node (lf 31339772715033) (lf 15033491552) (lf 31339772715033) (lf 31339772715033)) (lf 6375989319) (lf 68727060930667)) (node (node (lf 2885984291) (lf 3473717) (lf 2885984291) (lf 2885984291)) (node (lf 35738221977645) (lf 98967321215016) (lf 35738221977645) (lf 35738221977645)) (lf 66526426767385) (lf 131407411994831))) (node (node (node (lf 79791760605864921497911300) (lf 8389615723) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703019) (lf 3539301) (lf 3288703019) (lf 3288703019)) (node (lf 106115691421881) (lf 16107044954) (lf 106115691421881) (lf 106115691421881)) (lf 6913040483)) (node (node (lf 47830836387863) (lf 141304359002353) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 12080685108) (lf 3557187603) (lf 3557187603)) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 14832378013) (lf 3227927) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974297) (lf 10201735192) (lf 101717107974297) (lf 101717107974297)) (lf 53331750412361) (lf 132507057873125)) (node (node (lf 88255274378863047984037892) (lf 3277117) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472885) (lf 109963242962996) (lf 139101174472885) (lf 139101174472885)) (lf 12765570287955624935450) (lf 111225898279995991999184976))) (node (node (node (lf 1679533) (lf 114852565098911132447113276) (lf 1679533) (lf 1679533)) (node (lf 15906250925) (lf 3375473) (lf 15906250925) (lf 15906250925)) (node (lf 4765294659) (lf 139653278580836) (lf 4765294659) (lf 4765294659)) (lf 107598382910851810972958756)) (node (node (lf 18143619768329) (lf 141303956250817) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996881045) (lf 15436128358) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 86441664369572614550798358) (lf 3293473) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184537) (lf 15033171985) (lf 136902151184537) (lf 136902151184537)) (lf 8265082710607389065360) (lf 9298240007368016167084)) (node (node (lf 56628003266595) (lf 3211591) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738356211759) (lf 123157516910646) (lf 35738356211759) (lf 35738356211759)) (lf 15101305037) (lf 9445818464107209818288))) (node (node (node (lf 1695903) (lf 115457101795695841518534718) (lf 1695903) (lf 1695903)) (node (lf 91277957943850287122169894) (lf 3424633) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15369576645) (lf 56631493189671)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091751) (lf 11274616839) (lf 105015777091751) (lf 105015777091751)) (lf 14832738507) (lf 59930565173323)) (node (node (lf 53330676293661) (lf 3195179) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559979) (lf 92369177608216) (lf 105016045559979) (lf 105016045559979)) (lf 12618104422856315822150) (lf 61030076833839)) (node (node (lf 26940786663433) (lf 3359063) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405487) (lf 12885639232) (lf 106115691405487) (lf 106115691405487)) (lf 69825364451415) (lf 8389566565)))) (node (node (node (node (lf 1105927) (lf 113643749955257345633878072) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 3473761) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1581121) (lf 15033172054) (lf 1581121) (lf 1581121)) (lf 123710025212121)) (node (node (lf 29139004465171) (lf 70927023611969) (lf 29139004465171) (lf 29139004465171)) (node (lf 91882494582086001678942224) (lf 3539327) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120453701) (lf 62129454243881)) (node (node (lf 6241361947) (lf 3260687) (lf 6241361947) (lf 6241361947)) (node (lf 35737953542169) (lf 15436144742) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 59930565189709)) (node (node (lf 3422871587) (lf 3408183) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311901) (lf 11274993704) (lf 68723839311901) (lf 68723839311901)) (lf 16711950553) (lf 140203773452463))) (node (node (node (lf 368669) (lf 8523833435) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 3457383) (lf 4094042157) (lf 4094042157)) (node (lf 141300197744825) (lf 125359358771296) (lf 141300197744825) (lf 141300197744825)) (lf 7181492323)) (node (node (lf 47832447049751) (lf 141304358969569) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 12885426181) (lf 3959840803) (lf 3959840803)) (lf 7969930299079227113608) (lf 136904835916005)) (node (node (lf 8117414157133615939732) (lf 3424537) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 12080783412) (lf 136902151184567) (lf 136902151184567)) (lf 62127843418185) (lf 130307900350669)) (node (node (lf 125906229502117) (lf 3350935) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 125356405981236) (lf 139100905971869) (lf 139100905971869)) (lf 12765696389844702937114) (lf 111225898279995991730552880))) (node (node (node (lf 647185) (lf 139104127525053) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 3482023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6644359235) (lf 138553901154406) (lf 6644359235) (lf 6644359235)) (lf 130307497435301)) (node (node (lf 48930482233365) (lf 9482770506747171700928) (lf 48930482233365) (lf 48930482233365)) (node (lf 101167217803412) (lf 16107217008) (lf 101167217803412) (lf 101167217803412)) (lf 5167996997) (lf 136905372803241)) (node (node (lf 14966595743) (lf 3227941) (lf 14966595743) (lf 14966595743)) (node (lf 9150449853405433594008) (lf 15435874321) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1777861) (lf 9298240007367613317292)) (node (node (lf 88859811084653856798556166) (lf 3424585) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956063) (lf 131953610063926) (lf 69823350956063) (lf 69823350956063)) (lf 139103322218653) (lf 958563))) (node (node (node (lf 139273) (lf 140203773386943) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 3539321) (lf 11745452199) (lf 11745452199)) (lf 43435608825923) (lf 108203214782563847118569510)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168982) (lf 12214255623) (lf 104465954168982) (lf 104465954168982)) (lf 15906513101) (lf 58830516477995)) (node (node (lf 87046201075363972919820304) (lf 3457325) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103366643761306) (lf 105563317338136) (lf 103366643761306) (lf 103366643761306)) (lf 103367511432038939215052822) (lf 69826438291503)) (node (node (lf 57727649128485) (lf 3490135) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200686117047) (lf 128655746220096) (lf 140200686117047) (lf 140200686117047)) (lf 69825364418639) (lf 8121147495))))))
set_option maxRecDepth 524288 in
private def p1047691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a45b44e41900e202c5ba8b610d8a3902724c84505721fba723c7f30c721c54353865291d72a0c4754e458ece329e65380669c8711f42be4e41811a022c02580490f16338c3ae87d49c7f17644304e3d85620bba718c08b01120c841878e31169138ee05082cc9c730e142174e3789122d4271ac7ff103538ce19082b3070a324a671c08d011622dc671490d921a0112641cc8314ed328e1e6837891d323a46514e3196860ffc22949e38116022426a8b49109e215c446838307222dd422883f9168913561cd88a510a5089e11182270b7216d4082810b09aa133c65043c59502278a1e1c3c500a60f0a655c8d11c5e34b43a68caa9c5f219443185e31b1938b641a8853150a240c5498c8e9c570cec0f2821c9a5b0eec6964e2986760bf2712ce251ac317746b04e259aae3892713c1890bbe18ba712c86110c6177c69644f789ee136270cce191c4a2e743558c0e9c4b1adc3548ba49c470124025808d0eba1f6a70cce1918a138865b4889b16e9387e348801b003a2b0c3588e1d8cce2b4a70dc323006203b270ccc150d622eaa70bc90314ca1fba2a6c7910a9a1f6270ac3ff1109384e1a9818b01fd38466f989929b9b1b1c343499b9336373440b4e0f85521132706c7f5064222c46b34e0b99722052314c6290ad938262b584c69c0f20fc6f64e059532380e6c1881493c3297c4f04e01838e1a3a6ffc3e51b4137f6183882c9bf7240c4fb85769bf3347c5424df78f0e330a6fac903152636826f9ca8912d537c62f78dec9bdf2a545164ded90120f6c4394deb99ee15da6f4ca7913f5379e2c1882c9bcb2a544fb4de3815603f26f0cd9b0c29377e1a8882c9bbb0a6c1084ddb99a228b26ecc16b01fd375e03383ef1bab247c52889bc9ba71d3c1de88629b9f0efc1de8dce9ba3200431f869b1b2b122433c493392662a044a8450d8a1a36526e7c74d00b137364808a7e9b970e9c16d4dc9868e0aa422548f780ce23dc4914dc787220dc26e2ca39152a27726e1c3cd05fd3706402877d10dd1d263a480589b7f0edc4324973920225ca6deca7912d936ee68f8a2c9b7300540098d189b6f071c1824db58e8e36ce23b86609b1b1d346c64d3b87fe34ea6d8cc81132936be3b58dad8c6e19e26d5c4890cbb18dc33e46578cae1f7c32e4da9891215da6d3c3f505fd36960f286868ad315a416e4da388120dea6d0c5ef100e21ca6a2c01300221fd46a24d9f90de347c50c493d9b1e24f26cec28500f5366e47d8a1c9b331b444144d978d8a20a26cac50f10dd364e4da83a49b230d2c4164d8f9512264a517ca89145d36363a780589283288c4a04d8b99a228626c4c6dd1051361e23b86669b0b267454a89c09b0723ec53b4945950225126c0ca7714f227126bfc803114a35ea6bec8730a3621c26bdc7f1103135e6033810f123635de54189469aeb1fd440c4d738b4620ba6b8c3a906f535be46c8d5f867e357a6b6c33f05fd35ae2bb851910dd35a61d7837a9acf200440c4d65867220b26b1ca7b196219ea6b0c75110c1357e2cf882c9abb0ce417f4d5b8716214a4b7c8fd12dd35663f78991152a29926abc75300b135563668d5386aa20aa6a8c78b1105353e4298d4d94ea352e5448a869a9323e454388529a8f347c4c84d4585660b3a6a1c3f91929350647c8a3a9a7f225c69ec5eb10e534ee19982fe95432a84006800a9a2f345c4b74d398ec21a1a69bc343060134d6480899a9a670d54698c2a9043934be3a387da9a5b0ee402c4d2b866a0c02694c8cd1059349e68f89dc9a4b28cc4cb4d23912a1dac3ee88711a4329cc68fca95152534766688a729a3729dc53c8a5a9a3318dc32c4d1794be29ea68ac59f1051344e1e6830492cb29c44b242d3867e20aa164c2c90fc20b4a688c36f1a1f240c4d54d0d86660c02685c6c71a131e2c3464d0787fe0c12682c33f1059340e3698d0188ee131a67fc6bf105133f639e886299f7168c4144cf9891e15dc28d867899ef27ec67aca79153133ce1a58cf191ae20aa677c91d19db29c44ec4ceb8bb21d1c467886099d3202c2fa848f0aed339e2bb847d0d153396360868a99c71e2c3ec4cb7996e264a670c3b708a9337e19c830099bb23544144cdb876e218a66cc7f5103525ee528897a99af0acc1c882ca99ab223440b4cd39322334654a8a38999f18dc32a44f9917e16b441644f789ee13e2666c2630451332e31c87150e0533260d382e0998f2234662c7fd10e1330e45e888099831fe41cd889310a132fe1048a39197b2a544b444f989f2218265dc791116e220265cca2f196f2a2453a4caf817e02f46574cb585da19ec659c9a31963297c51f4caf83b2076c643cc87001128ce47e8a32995b02e41774cab8bc22182654c3b3192d329e48d88ed808a23b44874ca58ec619ea651c8e700113286004804511ce2a044864c9f9502239a64ec2ed14e6326e54a899c9933246454089f0992f1d143a18058992b0e9c1bd4c938fea0b2a648c69b1029323e40483e510e132363938c8b87362142644c80b0cf1321e03388eb1506246a642c91b00cd320e4278c8191f62a2a40fca9514e51f7640f87dd103931fe34d87ff102d31f63f986a7102d2c5e58b8acf001531ee63c8c1f0b22302263cc5870b16303263bcc7718a631743498c6898ef31dc626869b18a131de34a86a718b531d66108587187d) (ReplayFast.packedGroup 6 0x2cec5a681d31b553bce348880f0fe2205440b858b063239965a686e11675278e407808b01120c1c1a5834916da2cdc3f889e30b1e02e465e8d67070629cc2288903079a0fe44ce8e65168935264d58b4316e2023404580890092011c59f87f91a9221fc1fc87d90fae2d141e4871310760e4422a88571516278c47d8b6d14620d544138ecd9de62cea6a4c9ab16862cfc1588b710ff2203c045808908a611441838383197a2a144f1890316da26741aa835711062cec59b878b01722d840e982f0997b0234045885310b220dc3898b650f0e1f5a4f1c5e7150a240c65e8b5493572dc4045808907fe114c2288307067e0cf41c18b6d166e220c3f8858f0f0e359c5b28a75106e352247fc93b16e23c245a885e70b82022c0448049008e222c47f8b6d100222943f888a311422d245ac8b690c3e2d5441c89ab13c6240c50385b9020632f45a183ff08a23b3419983c89d9b01ac024888307021e1c1194cbd90721fc44008cbd1c95278e18387f1100202340458a73150a3b3459f89e30e261f6c3eb86910f0e206c5b2858b1def1c745a686d316b93b36183880106920d1c59b8b3b0b1e206c35c8ef71699392e5038a650b721fbc08182b105722cfc6a18b44997b0c1c3f88801011a022c73f87d91c961a4465e89f7169a240c2c58a73103539fe3c5878716c218fc5b24e4b860e1fc4400808d01161f643eb86910e2632f45a6858b10363a3453a8b3711f20d2454389e3167d32f636386d316c218dc5ae49ab9072179c046808b0112114c22a83cd10fe0fe41ff83830fae2d145a187130572215c54289031356281c532836f0b6a1fbc11086ff09921c445b248ff911601b403488ff197a20b247fc93b16e201b403488ff197b167c303493b80da01a42ec860691ff222c4148b5111fe203c4058b4316c20cfc3628e4b169123fe03680690c0e222c414869116a2179c2e0860b16aa23fc5a18d65067e0d141a18b3f16922cdc59d88a916d21b1436e86d116c22d345ae84890b1a18dc2bb89f713fa240c47e8a2d147e39fc77948ff90721a4444588ff169222a45b486df0d8a1b743688b3b16c22d345ae81d309121fdc31b867d147628fc47c88fd14ce27f43f78581056202e459f8ddf166d23fe41c8691060e107c1aa8d9106ae2cec59f8b370ff20ac405c8cbd16d223fc5a686cb0dae2d845ae81d30e4e0bc47668ece91ff02e41588aed154e01f42c680310af627dc4fc89ff120623e447f893b1412299c4d280e901d616d43f782f105de0274050814708c206840bf8f0b8012327e64f8950997b0ac434886c50dba1b445b08b4d16ba18dc0e9803103621fbc1068cbd14c93c2603680690c113c1e5ac8ee916993c163f88c7d0e4e320a781cd0116993c066688a849dff1edc77eca931df72a5452b4ef996862dd441a806b00d22d2420d8ded1526240c542885307060e2c7634ef7811a021c34886af098e11dc5ae4ef58156040274ac08d010e1a443568e949de7023404588290d221b143eb86d116c21c4c7678b5c9de3352c50d4eef8ad612fa776c7631dd718fc33c4ee9915a16443598ee51dcf366c40a4ee5915a150c2c886149bdf18dc18388b5067e10dc5a1886303a60ac43898edd1bde3b3a771c2b105953b861c1871310c53b7e1e688829db30f3476c87b89dbb267451c82ed0cf63b6e1e68ed98ec2220a76bc36105bd3a7e2ca8e9e9dab0d7405583609da705e459b4ed1901a2d0a767c7fb0362333a766cdef13393b2e046808b0fb2216c3ea4ec9811a022c46486c50fb13b1e1bd8b449cfb20f473e4ec583e21ee2677ccef00cd3b0e34886d70dc62d7459d86371d83074c33d4ebf8a8618526a0c1d30fde19ec6a08a669d7b22741ed8ded05da3aee54c8eb994f2268275bca991d6b29e451e4eb38e7a1c22758c7390f4d34be6978b5c9d5f20fc5038a65152616d43f7886f09921bec756c7610e122d92755c08b01120c1c18a8ce116913aa64ff8a2313493a9e4fc8a8914cd3a960e98b3a9d4702240438307065a03fc59b4ea190be114274fc32d02f2206430b8d9b9b3629da68cc6911a322d8436586bf0d8a2d345ae8b691bbb00c40d88ddc9a331a4423e808d010e12245a686d7097e2d7423181b11a313a364078e8c9d3b1a4435f86d116c22da40e98e9b8536083a74cc46308fa12fa74bc33f16913a562638b4c9d270224043806915e20324065833702013a466f28a729d1f01a402381109d1b02e42bd4e8b898a2d32744c06915e2032217cc089010e01a457880f902020be40654e87905a10dc0358069075e35942094e85811a022c3c387390fad3a0e1a7834b16762d244598e8185361ee23aec6dd0eba2d3273fc7610cf139f63b2886e9be3227c6f84dbb9b76195273dc5e70ec2220273cc33f168539de54a89909ceb0e0c4334e41869e20aa3aec04b0092192c3ae8b650c7202340458e230fae390436287611ce736545b04e0b9c161952738c6a70fba39be65c86549a7b0f5469e4e6d916e218a735c8b710c1240648089ca9cd317bc4374e6781722cda732c2b905dd32066408a309cc70ce416d4e619166150c3e04e5f8fe61ffc34a88149cbb20045a84e5b879a0f9422883a9168939663ba867a9caf1d8433d4e5595e22aac0054e518fe620dc7284e5385da07c42164e51914a393e38e88509c9b267454a893a9c97)) (q (ReplayFast.packedGroup 6 0x23f46a4882891fb066c2e085e716a224ec5b888ff0c3e2db40fa8b491cce15a45b488fd167e29945aa8e6710723784427872716b929960cd81f51692187c5b6856916d223fc5a885e70b822a14543890311f227dc50d8a6516b2167c6ef8e8d166d299630a86170a8605e45a68b370b46377a47ec691101e0e6c158830914ca2cec14d88fd059626444c9890311f227dc4b589c3041210b4175857a94cb203c36c86cd0dc62d745b08b4d0e4e122442c8dfb150923f6348880f036237cc5ae8b4d0d7e2d840e984890aee27dc4fe890311fa2a1451f88530fd219f20cdc5c10bce2d4449d8b7111fe187c5b681f51692399c407856916d2160c414882d060e3a6459b8ddf06b22cfc59d839b05620a6c6f98b4d0b0a2d5441c8853150a2a1c545890311f223ec5038a6513862654216843505960b345768aa700fa16e42da87ef029a11840cd81190122002464f817c9be71a4436586d716c22d740e98727036221641048df3150d3a66348858316a2203c30f8b6d0ad22da447f893b16e2179c2e0808d010e02e42c68b4d0d961b5c5b08b5d16aa1c9c31b8839109e2a14545890311f627dc51885811d32194a733c7f70ff22d7459f8de10b0620a46ef86d7166e16345a64de19a9220a44168ddf0dae1b641838b37169a2cec7468031140225cc74e4d498b4e167c59b8b59133b05e47468d490c2d07d6784861f16da15a45b488ff12762dc45a885e70b82230443f8b4303ea1fe459f8d910b06169c2d1859f166e2d345ac8e8d0a8637844fd41f59e12187c5b6887f168623042b48b6911fe24ec5b88b510bce17040fa83cd07f22d1441d82b9133a38ac4298b3f07060d2c777499d950a2a1c48188f9133a286c6d5882d0b06168c2cf8b4d1d7e2d626d5c80f060e0d5c73382ee83eb2d44784861f16da21fc5a1880f118215a45b488ff011602242298451060e0d2c1aa835707062cfc59d8b3711060ac405c87611b562a145438a8b120623e447d899d14b2265417882cb03a6069c0d881f503e22d845ae87b90d7e388e38986629b570e0c47f893b16e2170477b885290ff2304045808907fe0cfc229461f9e1201a4578887f1692388c30f8dab1686032469d4dab96a223fc2b48b6912762dc43f8887f1692388c749861f166e36ac539890313ee179c7464dab9002022c0438d8b102a0c6c19786910d362d0c6d58b3a9ddf022c044844b10fa115230fce2310fe2d2449d8b710fe22d44400856916d2179c2e08089010e02ac1a481010c3e16947834e938112021c2c1858f166e02ac1a481009c472cfc749887f16923c242e0893b16e223fc3f88e2314ea23e45438e2b168a0fe404580890c422d5422888391d470e0c4294e9380da01a43034e639dde03e2715c83b0722214a711c87f169224ec5b887f116a220042b48b6911fe3c2404580871b160c1c18783251c622d0c59d862116b2161c40a86910d3636ae7158b609b17200404680871ace31f440b85830b162d743488f0290ff24ec5b887f116a220042b48b6911fe21fc54388f914ea36ac59f83211ace31f46c54dab90fe2a1c47c8a7512762dc43f88b51100215a45b488ff0b82012c0238b550bca20e430f89ab1ace3c146c5c8170b162d743488f0d169926ae1968ea3166e02ac749487f92762dc43f8856916d223fc78485c100da012c3ae8b451356213c42987130e2e0e0c5b2887f1ab71364384487f90fe32f6747837a935724ec77b8b708ad301b4034856910ab1884303475d9076356a2b4c8ff12762dc47848b510bce1704046808b0092011c42a8b4913562d0c6d58b6d1b161a4436286d10dbe2d845ae8b3b0c6e1fdc2b48cbd150a2a2c48188fb147228c43ae878711061f5c2048713078e3b3c32a8b3f034e398a2b4c93b16e20e0c1cd8b3f067215a46b24d8b811a022c414882b0fb2160c2d385a30b3e0d0c3b0878b1cfe2cdc5a68b5916762d840bc84890d4a202c30b8d8b0cf136ae5b8808d011620043f88ef30ec21e2c3c38e7f16c22d9441b8dab0fb6388c389884f150e23e453a8f0d169a162c35088149e1b02340438477098e160c2d28d67065a2cda6d5c8370fe220043488dab13c53bce3f8808d01161f644f18a7511f22a1c65e838b168a3996204888293c71a444008815102e162c1958e64935717045a88f09127623fc42a8b4916e2179c046808b13562db43f889e30fb21f5c779871314ea23e4543884f1def20e45aa49e396e21fc440787610f161e1c73f8b6116ca20dc4f186911de636ae5398a75120623e451c8a870cf2213c2448ef693c72dc45b28837062a1fc4046808b010e1f6c7118713109e2a1c47c8a751afe160c2c58f029357203c5b889ab0ec21e2c3c38e7f16c22d944f18b3b0dbe20a42c185a70b46167c59b8b4d16b202e40bc84890c2e15fc6a4cde51431278e40781d313c620a42c185a70b46167c59b8b4d16b205e424486a50c2e362c33e49e3906e1a44368867b16ba28e43fb871d12062a1442749ab901e2dc4046808b0fb21f5c34886c50da21b7c36e871316c22d7459d8b4d03a61fdc31b83110912220c33e83cd147228fc48188fd150a268c42787eb05d921565b8808d011602244d58b43101e35244f1845308aa21fc1fc83830fb21f5c5a286910e2620ec42a8a85150e240c47c8a3914ea3bcc5b686c50da21b7c36e8b6116ba) (q (ReplayFast.packedGroup 6 0x35246808b4d0d66150c42a888116762dd42f58ee90fea3a5c33181bd167d3a5e389873d16ca1d9477f8e7c9a0302340438d009207023404589029a931a447108d4916c21b043618b4d10aa2cea710c7fd11022dd242ac08d011218cc5ac8591115a022c4408b75107e17ac7728a1d144229e45118a77153a1f74439830706560f3442a4d49811a02243198b5911022dd43d2c76b0f49207623e85768f4b1ffc456808d010e20fc2f5886f15322a5c5498a7915122a5451e8a0914323b945a68477097e11f433c863f0b6a2d942648eb28c4303942ae8b55033602340448d4916d218845b28843103a1a4436b86bf0db22d345b08b3b0c7e1d8c7528b590a863c0c416888116ea20145b486d7169a150c36c8b3b0d7e2d843488b751c4217ac4378a99153629e452f8a3d14ba1e943df8b4305363a5a781c88b116a23345ba8b49100a17ac437829b1def2a6c77ac7bf1ddf297c52e4ea5919618ca40ec55d1052216c77747a58d221b64375cea50cf51886036804b0e7a356a072c55d033601ac036881d01ca2db431086eb11f61e9435f8eef8ac2198247dc049008e01b445a8863105a221421b8e8707820ddc27b870e8dd701ac03687a30f4222d467f462180d601b442d873d19fe1e82072c81d16d21d842ae8b5503360234044808700d601b42e086210e26216c39e86330f461e845ac80e50dd62d3436084c68dd722b447d85430f6e297452f8a1f1dde3b92072c8ad0112021c2e0846308ee15ac5a688fb0b22150c3db8a5b14ba29e452f89df14ee287c25987dd0c3a03941838101166d188640e8b690ec22d543758b610c422dd43fe8895107e17042ec8b590bd621bc5498a9514323b945a68d8b8d8236ca310c81d16d215740cd808d01123aac5ac88ad1dea2d2445d88f910c62d0c1c183b70752362c59f8b450fea0acc3108a751512264c16581a70ac219a277ac55d011202340cd8eab16b2248c40e8b69115a1bac5b08b550b82158433086c1169a346647d8089011a3aac5ac8b510bd234643ee8e0d1de726ac59f4eab917218ca375c81d0cda1ffc2ae8b550b8217645ac8eab0ac22d345b488110cc219a437581bd167e1fd47748eef8bd22d42755c08d010e11dc25f8af100da126a491c58716a120763b0855d16aa066c04680890b821d1c40e86ef0f0e1e145ba8b611a922db474e8b59124616445a68ea18da636ca74ec8cf0c6535263a3808d0116232436887da924717ac402883f15da022c043807d112e21bc54c8a97152629e45448a95147a29dc5048a190c2a185c6a487dd102a0c1c3ef867b0cf216d42dc81c70a16117426e814309ae27a44df892300ce074459d86d50439352634886a10cc211dc5a6481d8e8e1d842ae8b55011a022c04480870b822d944218d490d7a1e2c33087db16ea222c46488d1119e2db45a48b590ffa17ac23b856b10de2d3454c8a930b2229e454a8a771432185c0bc8b3702020c1c40e88190d721fd459d834d167d35263a3855d03360234045808900d601b45b087a7116e18cc3ed8b590d221b4436986d516da2d3459d87ff0b223a7459f83251a92336274ec747011a022c45b87db0da22db43698b4d0b221ffc36a8b3b0d2239b41db8b4911620cac3ee8d4994f6297c51f8d4916a13a6636186669d130f544384e738e2a3782733c76b091237ac4374e1581720c4c74683db1d520bba6f9ce891ab933860458089069633826f0c6390ca90bae175867e9b170c1c7188eab167d35d648e80669a931d843c58e7f1ce5320e64188149a5f12242be461f8d66187c6a688149a3329dc53c8a1d1dca2da445b88810ec20234045878b1cfe2d8440584890aee27f452f8a3f0cf21a4434b8d2e91ff29cc54a89f714ee29e450e85e91d1a185c5a1817911fd32f635c87dc94cb1ff444b808d011602242e08a1d15323b9430b886f10e62da40bc8761079a2d244688a64993f1b6c59d4aa78ffa225c045808911a22da43598ee5143a288453c8a2314ee2a743ee8873060e0f342254a659d421f5a49dc3271ae9240e3a387d691ff23e45a448fb8d221a843598b6119c62da247cc8bb1c2921562298b488c4f288c51042f98b82158c17c8b51166e17a474f41f583ea10245a183f9169221ec44585c100da012c0238b7116aa179441c88bf11862db45b483150fe2188453a88f9150e187c4278b650e26356a310cd8b16a1187e41b8717109d07d60fa8cbc8ad304441bd41f590ba012c024804703ea0f2c46385e483eb21741c1888b074e2d240fa8627117e230c5b88b6d0fe22da42e08b551072214c54388f914ea2d444d58d8a83eb217402580470bc9066e0348af11e12187c5b6819b168607d447e856910fa03246ae456983362d0c0fa861f16da15746b241f583362d0c0fa8f09127601a40248047167e0f2c2b48b450222368a2b4c93b16e207d45a4839b0ff2066c5a1861f16da15a45b488ff16a2179c2e0875d05662a145438a8b120623e447d89f712d6270c50d8995146221545ac859f0c4220a44168307068a0d0c1668b3716760a6c68c843501be033c2bc48558112021c53286150c2e150c0bc8b4d166e168c42a4a658112021c2c185890b0a2cdc5a68855868a20bc08086e301362cec18e82cc833701b40348855033523f6044808706a2169c77a419b96a207d45a4861f16da23fc2f385c10336) (ReplayFast.packedGroup 6 0x272c4164a21811a022c035806d1d963ac43ed46eb8d221b7c37549cb868a20a459b86dd02f22d342c9861690ef15740fa86210b8201a42ec8b5911fa2da46cb8b61100a26845aa85eb107e21ac4b6887719ea272a4b6c08b01120f344b68e7908a5272e51e8a310c4207d40348b5d0aba02340458b610c6e272c3ed86910dba19e471b8b4c9397338459f808b011201ac036885f0e7211543d383551d992686046808b0ec21f5c764873916c21dd45b248fd96aa17ac41f889b11fa2d246708b3f105a0cfc5a18809056225b44398a9914f226846d58b5092db022c0448e5a91fb226c5aa85eb107e2d7447e838312da2d0c1ed8ded15262a544e0882d13570c1c217842d02f20a6c59b8359167525b66b2882d10522cfc183834506861a4459b8b3b02f20a6c0d88435138a272c53c89cd12da265451282110592038430b48fd96aa17ac41f8b5d10c61c4c4d5889b011a021c47e8b610d2620143b587a510e611f454d8a5f14ba1edc3dc854305362d3459d86e3098923f644d88290d221b2c3668b4d16760a6c7308a57152a2a4c6d08b508c4318845a847a58d2620146d78eb710e518863d281f50bb22d645aa88b516ea17ac41f88cd169223245b4885d111615740468089010e170440388fd14422a6454b8a9314f22a2454a89fb141227042dc81030c422d145a68c9f08fa16042bb80af0b122cdc07f80f91046382264fc88b011a022404384bf098a15ac3718b3b053610cc41181011da52d162c28ebe94432d5441f8da113573a3c31048fd8bd620fc4d547a583ea17645ac8b55116a2dd42f5883f119a2d244648b6910ba222c034855d0b822d443d288fd169a16142a186151357286c5108a891446282454e85b91b42040c31048fd860e02340448087097e13142b586e302022cec1948b368f4b2d444038b5d08fa1e945b086930ed636bc75b886e8f4b0c1c578806d105e1b2c24b41f580d215745aa819b011a0224023804b0b82179431981f50f4a2db20facb5100d22d742ae8047009617940cd808d011218cc4d588fd16d21a9c5b8888b0fee17045aa88390e4e213c5458a7914ee27ec183808703ea20542c5858f169a2cdc07f8101015e15ac05584bf167e11f41908581169217dc4638b7491fb236c46a8b4911fa2db24d5c19b011a1574044804700961794319806916ba2d542e089ab0f4a2db43538b4516d21ff44618b748f4b1e945a84b4593561a440cd808d0aba0224023804b0bca18cc4458b5516e220e40348b5d0fee021c2e08e950d5a3c1434a856b169a2da45b084c5118611f45ba8b510bee2d144278a8b14f227ec2bb85810b1e02bc07c8b36968b023404587130e3a1f543c28b649357066c046855d0112011c02585e50c66222c5aa8b71107201a45ae87f70b822d440fa87a516da205c7828a7516d22a244618a8716ea213c42987130706240a3d2c1f511162dc441c8b5d0fee012402588d5117e2da43af8b750e4e17dc4278a85152a281c54985b510de39f42648eac81cb00c41064069833602342ae8089008e012c07285e50c662d4403481f59002201c5b688bf16e901a60cd808d0aba0224023804b01ca1794319888b16e217040348b75117e230c46381f516da2da45a48b450fe21e943ae8a8b14f229dc40b88fd86423bca034cb5516a2066c046855d0112011c02580e50bca18cc5b888390b8217dc47e89ab00d123f644587e10fe21fe45b68b3f11aa236447e8b6916922cdc64f8b4d1a031b5c6804c9f8b1a38545a18339105e1afc7338b6093570e0c5a885f710d6222c5b888390092011c4298a8b150a29e454a89fb14ee281c54985b910e621bc08183cd0ec226ac5a68c9f16da23641e58ef911fa37ca64fc58b102a15dc34886a108fa1a145b049ab9a021b043698b610ed62da2034cb51033602342ae8089008e012c07285e50c66222c5b88b550b8201a45a488db11b22da45b687f10f4a26ac66a88150b163a4c5a68b3f1a020c9464f49ab907229d44818a890e262a1c42747a58d221acc6808b4c80d32d445aa85f710d6066c046855d0112011c02580e50bca18cc4458b711072170420f806915322a5c53c8a89134229dc5438a090b72040c31087a51a922cfc68c8b6d11be1fc44d589e31af634042c58b4c9a930e6c3fc88529a330ce442ac56305b91e9620f8b431df21f843f887f916da2cfc47e8b37062632b2310c3cd07aa3b1a034c88b16aa2dc441c8069008e21cc1e683d50ad22d12072c55d16aa066c046808901ca18845b68855111634643d28b691d963a7435e86d30daa22dc468869116b22d845a68b3b16ea2d242c885eb06561f745398a9513ee36a45a847a58bb21e92553cd21102d240e2fb8a7514ee29cc5448a79152a282454c8aa68f4b240c5a68d4916ea18845b680e50aba2d542e08b591a021a4436087a516c1352668c8855111618845b6855d16aa066c0468089010e3aac45d8b59169211dc68084bf0d221b6c23e8b3b06562d442f485870aee3a443ee4d198c4239745b649038c422db442a888b0aba2d540cd808d011217044818eab11762d645a485911a31240e31087a910aa21745aa85c1120617645ac4aa7907e3abc2dc887302060f341b68ec692072dd441f8b6d0c1616442f58aa711c921563108b6d01ca15745aa819b011a02242e0863316b238844818b69115a)))) (q (q (ReplayFast.packedGroup 6 0x2841d182cc9d9304a41664915808a285c48a4ec78e2619a2761c71710a13afe44785431dfe272a52ec44d089e0a240b587c10c36297452f8a1e9d6f0ac440780b9061a0bc4754857e9d6727842584eb1906a2142475c8eb0011274e53889d29d5f099c13282ec93a32a0c4e84ead8752218a755c6e30b5e20c2753c23306f13a763b08e9788fa1a1274ac6130f813a4e41c85c5109d3a3e2e086169d1733dc7464a8795122a1c4284dd5901a0764321867a87e31db43b780671baa0fc2743c77510dd32662a38c9900cd1bae2f586ea9d0b0564096818e9d07118c73fc533097d39e636c882a94733bec51c4e7791b615543ec47578f7221443a5cd4b14b111d623a86608e931d2c3a447558eaa015c3ab4e6980ce24644c44e638caa195c31d846c9cbb18dc402876b0cf5396e0f282fc9c971aac7404e4987aa2f3a720c05500a61d6220bc5c10c2e17a45dd4415882e01d420a4e379ace3a442bf4e31951628742e788530246185a710ceff191d382644a88169be702e42c6857c9bdf2e8c6228c4b17d60a6c1ea842c9bb7125c290852f0fa91f8e3f187eb103232dc6494dcf8bc6178402c4daf8bba177c02c4dab8bda186c28585769b3b015402b83c09acb22f44144d1d8a861d8c34e87170f6d34663ff87f30d2a205c68e867c9a0300743334cf589fe155a671c8ab1a91012e1db804a99c30c4415c83cf05d9327e36f8e4094cf299c3f74c81805a3672578c7930816220a335c6d10cd52a4e0d88a931d9d2bb631b863918b12a9e4078e491d4e3a3248cca8112312a4e69282ca94ef30e42d18c0a94cb19e46ed8652949b006409c8d8c947f1fbc7538576947b2b4c6e78bbe94632a045264a2580ce030448f8a511271288615982ca93f71024182481f9016207a4fbc2f90aed278e45a888093bf0ac465649d9906e1c7442749cb906a39a24d5c1c70cf9269e14d87c09343168c68049938aea12c24a3c7f7114e1aa44278c810ca924fe53c8a30924737a42bb491d94f224fa036c06d1535240e460882c90ff0ac46a4830910fd23fe41a87271b5e3c0442748fd951623ee53c89de90ff2a2c75c82ee83eb27344d3406d996219e2034c83d10e101260de8216808f01a45ae855d16aa066c0468089010e17040fa85d916b2011c5b687f300922da445686a700da2dd45a888010bd2161c774881511fe2d345398b37152a27dc2bb857b08fa02bc731406d8d4e1fcc3fe85eb00da2d843b589230dd501b63368b510b0e17ac3fe8ee9107e22b4576807d0dd620543b9877114ea29dc5398a8914f22a545048a1d153227dc30b8873028e019c48e8a7113b215dc2da845d092501265a8804716da07d42ec8b590336012443b8b75112e2d5441f806916ba1fcc2ae8aed0112021c03e85c1100217a42c3806d0d221b243638b3b169a1bac40a8a7514ee29cc5448a79152a264c5048a1d153229944fb85b50b72185c4398b370af6145404a814b023209d4057806701f2246c48f80ab1506294459f894712aa06c40868e3302f521de45b878b11011bae41f88970dd501b60238b6d03ea17645ac858716aa17a4400804900d22d743f9855d011a021c7658ce30ec22dd441f889710de2a6453c89fb14ee15dc40a847d0d5a3a2a024c04716da07d42ec8b5900d22d742ae8b5516c21a5431b87ff00923b2c3b08b510bd2161c0368b4d0912207e2bb867905f332c44fe406d811a021c578806d09361312024cb6105f20122375c8150c43348443742f9808e2db43ff806916ba1fcc0fa8b550b82222c42e885b116e23445ba8b4916a2240c4f1406b954e21ca024c04716da2d843ff806916ba18dc34a87f303ea17645ac8b5503361704024806b16ea2214742888116ca1d843e1884310c60be44588b49076e0ffc59f8b431c622d442f485871c96207c40d42f9808e2db43ff806916ba18dc34a87f303ea17645ac855d16aa066c0468089010e170417c8a7b14be28fc33c847d16a2161c24488ff169a2cdc25f856b020101ae3ff883f112e17ac035886f153229e453b82f992462052035c08d011601aa024c04716da1ffc0348b5d0d2a1fcc0fa85d916b22d54046808b060e01245ba883f112e17ac40b8a7714f22a64437806b8ec21dd43eb873916c9012e1d784128093011c5b687ff00d22d743f981f50bb22d642ae8b550336221444087c310c610dc5a488b105f1011e0fa85d916b201a45ae855d0336012402385c10c421bac5ba8885105a20a444083070d22012c3c58e7f0dbe1f0c5b08b3b10c60e0c21b8e8707822cfc20487fb03622d0c158880d03a60b2c73b8edc809720a43488881105a22145ae8b6900962d8403588b3169221fc670835516862cfc59d880d1bdd01ae035806d11022214416882900961e843b088770e2623ea43bcb6116d220a4348882d16ba21dc3718b3b11fa29e452d87b91d060a6c59f8b4910fe3b446f748fd8dc62cec3488a31147a3b3c59f8d6516862034761487796d21a445a686e90a860d541ac87b716922cdc52e81790b26297c50f861c80972da43b08691079a2d74024804b0d961e545a68b650eb2150c38a8863070610dc5a488b313561edc77789c68dd707d42ec8b5916aa17ac41f886b0c4201a45ae855d0b8223f45b489a11b2e2d8431b880510ee2d2444f886f15322a4c53c8a95147a286451086eb1686) (q (ReplayFast.packedGroup 6 0x32278ec473097d356e7278d5a9e3705a40654087810e00f26b9c6911ae6386278cc7170e4e313a5f7cbad17de2f1c66a8c529e2f35c478b8727187e17146184f15970a02e45ea4f0d983a171460f4e4f9c9e307c2c78b86954b3c345528f15109d3c5e6b88f1590a20e445de8f138b8a2eea786c83910762fa2727c5870b2a2e0a712cb170b0e29aa6c2c9ff0b8a2c5a6b8c83b1c56213c3938bbe9ab7311c61485891721348e5de8bb90b0e2f1a66ac39110761c9c5958db110a13236017802d0d1d2fae577870b15fa19a2599c6b51002205a597cb79068a2eca595c1b1191d2c9e5ec834517112c8e2c28de9163f12244058576954b2a945f48839109d2c6e2d18b138d9620ba587c2b3063a06c41654b0b8b462c1e36b882e96071c24128871095f3203457c4b0182f20ca421a4afd849a070257cc2b9079e0c440e982ed15eb36142164aef88f2356a552cbeb0b8a2fa254ac9c314b23a5421a4a9385623c3247fc88f11fd187e450861e95131a645494a8391a63892540c69b1a4529e64548c8c939722444e54a71906e393a537c7f119a9002e56f800a94d72b1c5354a69958229a2533cabb14cd297e5738a5e94a32b8c5284a2b95d628aa514cadb1451289e5618a2694472adc5114a17955e285a506cad7141928265698a08940f2acc5034a05957a28124ffcacb13fd29b61fa8d7080f72aac03d49bf955226fa014c0170051007e551801e807b005c01e403b802e00ea007c07f001d00ce03f8032806f01fc01b400f8042003a019c021006500de010803680f72a9403d400b964e002a535cb0f001529a6583800a94cf2c040054a5f965e002a528cb2b001528ae599800a94532c8c0054a279616002a511cafd0015285e57a800a941b2c7c0054a099636002a503caf900152816581800a93ff2c4c00549bf95de002a038c071001501be037800a805f00bc005402d805a002a014c0290015007e00f800a80e701cc005402b8056002a022c9bf008900264df800880cf285c03348f3942e23ca4abca1712ad24c650b893092b329444ac491394a2244a47aca5111e923c652888f092172944485494f94e2253a477ca7111dd27be5388a0492bf29c44af493794e224da496ca711259242653889088c932a0c32449e5950627924bbca8312ed2576541895c92572a0c49549bb950226ea4baca8112e9260653c898093db2a2453349eb951228224d6ca891359273654a8a06849327341244099939a02624d9c9cd1365250e4e68942929b288c4a641579446055a48bca23122d261e5118a0c930b288c4ff451d94be1472278ca5f09e1249e52f89269243297c49041a594be06923f7ca6f0fdd260e53687ee930329a43f7497f94d61fba324ca270c9125665158648929f28a4324451d93de1472278c9eb09e125364f684f084ef261c13b4927930a09da492c98304ed09264c08248924325fc12441a592b206920abc94f02ad247e4a681568133249c04c4917924a0262033c92100cd244e48f8066808b245c02249119222011247ac9130089002647a800891e723cc00448f191e20022477c8ef00113c363f08f0c844f211411348ff8d2623fa1f8c76b07e13afe4038ebe9e0b202c2be4e15901e38524a3c727128d187e3f8861e9d7b202475e4a938ff62a4a532c63714c933e64058cf8995f008c6574d238ffa348a6edc02f1bb51bae3fe86ea9dbb22847824e9f91623a7a646c7f71919239e00988e69d971fe47654ecd90123b32767c7f91db9346631b8d189a3b229c68e4e098ffa38226f9c80f1be5272e40389ca947b1d1c51e44d58ff21352727c7f71c9d37fe4208dfe9ba31d8c6e84cd58ffa3352755c3591d5539763498e5c9aa71b646a94e2b8ff238aa713c6991d9d38364698e269aff161c7064cd7862a35fa647c7f919ad030e01180c28543020c150429f81060a7a0bdc08102f505fe040817e82fb02040be40a38022028a052c011014915164208c8e853b020c14e41b9802606e20dac013036906de00981b6818b008c06240c1804603020efc02503bd077601281dc83c300940f04491804e1242249c027092511b600a846c88e30054238446f802a11ba01ac0850a89003e00780348067003c0194549810a15222a3c0850a8d00de0078036998320d46604cc7906a331a788c8cd1d593a161a58dca99eb023467a449b805e126a24bc02f092d12660178498807b00a401e4557811a155a2adc08d0ab515660468558855b022c15642ab81160aaa0c6c089031900ee014803a832702240c94ccd846e33320c7c089031d032601580c883d300b40f440cb8056032a157c08b055d0646044819083db00b40f641eb805a07aa23dc01d08f5071600d81c48387006c0e141c180360702721c0891d09256e36c882e8d1b0bcc0e38e430d19239e31b86410c8600240db88e71502256a787c58f1d193c363f682bb036a1952784c179063e10ba783c03901fd3bf677e88709e071ce44314f018fa614943ed4eff893e1eda524ca5f14913b4e5438818948f360c40c499594f2265248dca89148d243e41a8edd0ef2019c48d8a83121e3b4c392872300892a1e5438a74923324640334efb84a208ca775c4891dd53be60b5861c9de712c4259845708e13b762e783a310a53b4e428884f07460e842e680449da309d413982ec9d9b0fb42f988729d97) (ReplayFast.packedGroup 6 0x21cc79180af07aa2e646b68b9a924b2bdc5598ab116760acc31d863d0c722ea47b98b9b07aa0e146d08a99152e2a7c4ca89ad12020dc4784810502162ddc47485a7125220b40518307059915e61598f6b036215e479e892518e6368454c8f55130124961598f591c2e260c4f68981147e28644c88985130e267c54b89af004e3de430a8617161e15ec2dc85b510e6142c26e816b028a301c5508105021611744f4822706de0e0c1c6844f08a22434183833f051224644748be51da207244924f59836218e47bf85e3008e3d544398aeb13d2319c6e78b0f192e264443189cd049e16d4264870e9eab18e431e863b0c6e2a6454b893f1bd227ac2bb85b90b6a009c550810b1eaa3d6279ec2b31f06385c4c189ed143226444c28a971ef215ec4398f3c9f07170c2e385c1036218ec31e8f7f165a2dbc5728c731b42351c54c8c05166e26546f48b930af63d4619180b31ea228827bfc6391efe27a46338b0f063a0e146c7886113861ce4216829b18d93dfe31e863b03620acc6d08a99152e26546f489ad0aee15ec0138aa110ca0e0c1688a2106e2023c1858323021223ac49a80c0966f169c7b6496d971a2cdc5578f728af306c41598f6b12da385c4c189ed12fe28fc50c8991130a261c54b80271ef22c3c2bd8aa1152a301c79e8b0f1ef206c415985b90b6a185c1b482d11442033c183830b0af13cf65878c07154202bc0d882b30b8e170c6b68be506163a3405e8a21059e028c1c6892d12212a560a88f79004e0f9c437851912262464497895514ba16e430b81051f09297615985c70b8624341c682d11442023c19180a292db06c41598f6b0c6e18ec31e896d165a2dbc5728c7318be351c1f28c0517c60cfc416882b1636169c34886c518322e4c6358543064600c454a8d8f13d628841678383071a0da404e8a5d11d20e3c2dc84ef12192a564b58a1b0422186c144816b08a525b631c863d0c7606c41598f6b152a363c4f58b0f13d225b42dc810502160da41688a2100220c1c191882d0146169c4948af311d127a65758b7518ce3dcc603496d8b822c3c31c8637036227a42bb89fd13c225b4432838314420c1c191882d0b4e2dfa4b6ca5312da0cfc416882b0b4e168c79e8f7310ca2abc1c18f829e7b1a4462c8c13171a1b140188c630a8612c24f4c63914a60f9c1f48b0f0c7618dc0d882b313d23cf42bd4a5387ca3c9c7bf8bdc93d3009c1f383e90b86171c4c28de5153a28644378f790a3233bc03388f71226294c4f489550f02135c2a185bf0c363e161b4817b1f070c8c5104f3d804e170c2e385c10c7218f431d81b1015e2a847c1886f15362a7477786271ef235b45ff886110ca1c4c39c838318023cf416887b9011e0a5c6504f83954202bc01386390c7a18ec28c8d6d168e23dc64289e911d6135c7c0c0950b7d2a5631c863d0c7618dc7b589f914362a5c2bb857b004e2a840a88f79152a18542858bed15d62dd46338f73180e2c3c1e88991190a273447580950b712fb601383e710de33bc0338b4514a61e0254ac9f90af615dc54b86391ed617042e38a9517da2bac5ba8c6717ca3da41e78c0697db0d941f28f4717da3dfe55d8b431ee52a5650d8f7902a22a5c31d8637152a33bc6308c1b1efb168c7bdc6cb105133be01383e710de146467784929ef30214040861a952b170423e8027152e286c31c86b1090a3de45758b7518ce3da44308865180e1c4c39c8383063a31b414d8a949ef318f431d86371a8e0f9c43787611ef22b5c5b08aed1ee62ff27bcc151154202bc34286c51ada2d1c6008913190a150c4aa88eb0c3602cc0bd4f77989631245678b5917462ef46a382b317f23dcc621863913da28fc54b8e7d188a3dd47918bd69eeb0cfc416882b0b46303424486c518813dce7b485e30bc2325c696886295f30a6c57c4f7193ce135a7b7c2b313d93db61ab882c9e9b3d340864933828a025408c810c8af3041408489f91436185430b816b09ba14240bd893312a2254c2bc844f08a60f1448c88ed08ba0e0c14484d7044a248639089209ed721044238c3c9eb314447ac84d70d6211ac27186569ed321844328f678776325a7b2c643092528961f38a249ec724dc6ba4f618c6e3c8c7afc9ed152d24ce0a28105021605ec49980c09ebb05ec7adc8f512a93d6601385111eaf124c00489da9eab23bc4f34f5392a605ea7a5c63b1e953d461c68ca09e9f25440bd4d4787aa2c3c6a388729e9b35dc6424f4b8c7a321a7a4cf4906560c845cb4f4997360c945da4f479e8e2f32587c385161d3d1e420883f17d13d067a08f459e8630bc2fb8c1e9e8717ac2f78c1c9e83312c61685e91879392615c82ec979b39245e64f3f988e171461c4f3d97361aac6004c759032205c63a86af17463cee2c38b9e9e73150429d8ca6876b02b41da82dc9e6f02e42bf4b7d96fa2e5279ac16502213cce197803104213cc662585c518793cbe23c8668960701e42948711160608c25becb7d1e462dea5f6cbed1e462f72796cc1f170e2f5c606858d1d193cae296849a9cb318fc4028e589e532f347248f23100a2f6a793c3d507ca2f3a724c8731e463922792cf2317be39f45ee4be795da1c743294bcd97ce37b45e64f199e32318c38e8c509a03006c6804f2390120f944394f218036006416f47c98f921f2c3844bf1907620d45f84f1f82d2))) (q (ReplayFast.packedGroup 6 0x2efc62b8c2118620acc20b8c5308ba2a6454d8a9f132a3ae46f489811dde24046d58bfb07aa0c741c28f09144210b45c481f10b4e0bb4593882c9b572d6c58c8ad315a22d747b98c4f0c7e19143238c4d166e2e242c48e8d0aee15ec5ec80b3016e0cfc4778b1b1056303c34886c5090a31446ba87650a86279e14887be88bb2b4c5ae88731e4621bc1ea8bd917f60cfc7b9882b189e39f43ba8c510d8a313220bcc21056630fc5ad8b1915a62e945688b5d0b0e31d453a8a7314fa363c4f589ed1bca347c31385770af621cc437851908be05441f383d51aea2fec54a8f730352313c0d2c8ef0df63e02045cf411ed606940458c3b18922f246378ae518562ebc639858718ea06c46a38daa81173d047b5808b18522b1c6168b9f158a2d445a78b0d17720c943578c750362351c1598a7514e62fd45178d8f1a3e3dcc649887310de30941c7838d07d20f9c31c8779057f1954642871f11d9022e7a08f6b01162f2c5cb8bbd156a2bec59e8bc71776348c3578417102a1bac53a8a7313d627b46f28d1f057e0b042bb857b10e614640a883e706da35d42df845d11dd022e7a08f6b13ce022c74a4f5187d20f9c6534e958566385c5398e9518e231d45d84e95856627b454b8e1714e621bc3b08e95175a161c72f8815147e2e9c3488e969d2b0acc4f68a9710e60f5470b8a7318ea300c5b68ae315b239f46558c6896fb0acc4f68a9710e60f544c18987130a385c4c88a1916fa28fa63ac32518e9022e4f38f411ed618e474a808b15962e845aa8c351ee6351c5fb4e9598e22ec44f48b0f196e35fa045c63901162cec5598bad17523dcc7a48b9b18ea0f546facdf514e5022e0d88d470116300c55f83250b0e31d46d5ca7514e629f46c789eb1bca347c31385770af62a54439408b8c722b64192858718ea34840454ad995c62db47b98c64811721cc1e68d47036218e41598ad91d2a363c4f58dab1ee602240458b6d08a20c941c18c929b5721cc0068ae3064a31d45398dab14f93a5643983e910de18e431d863713f2286c53a85771ef214646778bed0d62170440a886510c22b8c5b68f6695b321cc6328ad9064a31d453a8a7314fa363c4f58dab9bca189c2bb8b7d952a15ea4f3c2b31e823dac6258acf16b22e8c6238d47064a2fe463a8f7314ea310c492c63913d906967a08f6b034a2b1c6168c2b173e2d445dc8d4705662fd47b98c250c723d7c4924927819e035430b49259e4621bc73e8bd30eea0726613833f0392308a0d2cf6b034a30f45658ba116aa2eec61d8d4705662fdc7b98c350c723d7c2bc4921814623c449745799e4621bc73e8bd50eea30dc19f8c3303931b1441541a59ed606942c181c918922f245d78c730b0a16241598d4718320a2c7bd8be31ec2317a0e4c58303922ef42c28589176e2de47bd8bc10c6e3cf45e58f6b1766144415c8f5e8393160c7b582b3039216142c48579176224944f68a9710e614441ea828a8af30acc7b58579183624846038b0f1322385c31b8f7b18c1248659b8b948af30acc7b58d470516144454c89810c6e36ac5fe8f7b17e514467b583651e8e2cdc5be428b905a0cfc1a28b7e83930acc6258acf16b22e8c6a38bf91ee6310c31c89ed152e21bc73e8775188a365c62041a59ed63ddc2bc83cd034a2f245968b6f15ca2ebc63982b30362351c6d08c05153226546f489810af618ec31e8f550b8e170c7a88b37172506961e681a517962e5c55a8afb167a368420b8a99152e2a6c54e8a9f1bd226044f58627120215dc2bd82bf05720b045d9892111de279c14585b50c2a16e428884dd020a072448884d7082a2ed2145cab515f624844778eef167a171c2e181c912222ed420a828b17852486246848117823df45db4415835e0e1c14a822312410a2e2e0886510c20e0c3898739178a1aac14d8e95086107260578b3d15f62cfc55a8ab71ee60cfc59b8bc3105a0c045bc85a3038e02dc5db8481090a23bc6ba891105161dec1128926834b0f3415984151c2e260c4f6897f147e28b450c8991130a261c54b80271ef215ec4398aa115d62dd45d881b1161e27a47c185c11b9e16d430b85b9044e08d4269845d099e0514082810b11da24444778c85039206927c1cb0f180e06c459b8b9506463a345108be507060cfc434882b0e261a4432a4415882a24945d844158c7218f431d82b3079a10545748b3113d22c3c18e83851322363c68789c306e20dbc216810b051e0a544778979045510560d8863d0c760f341b28d471b422a6454e8f55132a37a431385c70b8615dc2bd8f79004e2a847a88dab082a2dfc7bfc5a71e7b0d144164dab8c722cdc4b645799ed615e45e58b97156a2bec59e8bc9082e3cf46d08a99153a2a7c6f489810c4e24042bd82b9015e2ecc17f8307067e2cbc5da80b702f2186c6d5842f08660e1c14789190c2e139c095890c9e7b2cfc55b83e507aa2ecc5da833f1ee620ac5e18f3d153237a42bd80af05fd3cf64378e7d0eea2f143628bc0882f2cf457d8b3f156a2adc3f6863b0c7a18e45e18f73176a0f546d08a99152e2a6c54e8de9135a27ac77786270aee3cf42e084171b9e16d430a85b902ee08d426e8f598216328279ecb3d15f62ad4432886107061c4c39c837106de2f14084810b1c9623bc28c826f1ae915e67b582b30af22ec45d78925130627b44c28a970af6) (q (ReplayFast.packedGroup 6 0x3dec4198bc1060e0d5c1a28b2f03a63ca479389219d76392220bc417176a0f546d08a99153a2a7c6f48627120215dc2bd8921167a2bec55a88291056169c2d1830716f22edc0bc80b7090a185c219842f0b8e170c11f828f194d248635f86d7178212245db4417967e2adc7b98bc3082e0b4c5d98f23153237a4746866f966e2de220bc6910da21afc36b8bc517822edc3b2863f046f122440f40099e823dac1b282b300122e8c11b8bf907aa0e1418e887315322a7c4ca8901144237bc0d3866e846f2d645678f731886126462086bf05a620a459b8bd70b463c8c67b8f2c80133d047b580090b0608dc5cf841715322a7c75a890112da2fd41ea8385063a10b414d892092db2d445638583083e3dcc61288290b061a4435f86d71846302472c859303a625261458bd2846f160c2c28589046e302c288c6d7105108de1598f6b129214441ea83851b422a6454b8a9f132a26044d6890106de0dc40d18105021625b463c8833060e10b41668263046e028c497897b0c7e08aa63cc6d10dae30545ce8b2785360c74216451185660a2c2888a991d722e6c5f98f27179e3dec18582ed03a62ff24a4c949093225b6414894f8d7e1b5c6084949969a25b436b88f186ae20ca004cf411ed600245cf8c1d082e2a6454d8a9f120223c45fa83d5063a0e14784842d17060a6c2d389219b32309a478cb51158e0acc7b98c251d722c345a78ac50932260461186450c8e1afc414882b166e168c183833f170630245e983e505de0bb405a80b1038e073c2b3c8ef0d0e1a2c6ba876108fa134c29b851c80130acc7b580091742159c5fb83d5063a0e146d08a99152e2a7c4ca89ad120215e616683711e1210bc08c80910286043c051892d1291159e5aa8acb1ee630d42bc8a991bd212642bd8c330d7e20ac59b833f1e290026159800915622bdc2b38b9b07aa0e146d08a99152e2a7c4ca8de9130226b448085770af60dbc1b88f0908be068c0848105021623a447889291272028c06083090599159e5598b3b1ee62ea424c8ba70d7e20ac59b833f16ee2e647458f22893318fc3ba89ed152e21ba004c2b300120f5418e83851b422a6454b8a9f132a37a44c089ad1202288416685770af60dc478480130352023c013845f020a2482004c49900121afc414882b129e1d1c33786610ace21a4529c2590381253e377894f0aee261454e8e7d1e4a0cfc600494f8d7e340423e802d0d1500264a7863f15ae2d845fe80091956316a004c63f16c239f43b28a99152e2a6c54e89951bd227ac77786270aee15ec23e8a53001230442d1847718f1002631f8ad5163a2d7c32386450d6e0022529c63f15aa2c745af86470c8a1a4436b8c110013150c24287b700121bdc08585be8933294c59387470da2198424c8d971343159c43044998da21d1c330847708c6297424c89a109121a942bb89fd130a278454e84ad10de14cc3b087d094a7294c54c8a9b153a37a477786270aee15ec7bc802708fa2a844d086b70a8612142448b450c3629742e385c3028a19c43b087bf05220a5c65349a193422fcc5ff84770dae1cf433049a1969a168c4d084770dae31e641984c306ae00ea5a6cc1315862d347b94a5390e621bc52987610ed6297435f8671105620a423e833f068a168c2bb8bf316fe27f435b854300623aca4a7c2b3147e27b470b898308fa27e450d8a971322261c2bd887310de2a8454a8761034e19c44a7866f14ba1dac593cc6318022da456f8f7294bb2b5c5b08bfd1ee631624a7ce7d0eea19bc62d46718d7e1a12337c7470da2198a22ec08b0c963d047b5845d187631245e48c6f18562ebc63982b3064a161c40c8a7514e6363c4f589ed1a3e069222ecf6b08ba2f2c5cb8bbd178e2eec6918bb90cde2ed47a483d51bea2062337cb3f156e3dcc5e1866f178a1ad43b286ea8cdf2adc59f8caa88bb117451544bd85363982004c00911d2276c4948493168a171c2e18a5d035a243222ecf411ed611746148b9f064a105c54c8d831032205c63d86910d6a11dc5938c26882f2d44563887310de0f543b08bf51ee6309473e8775184e105c611445d9e823dac338845d17462cec5598bad0b0e31e454c8de91b0615dc6bf893b102a11f45cd8b770d2219bc7b98ba70d0a1a2c143894f0f462eac29286b3173a11dc2d284bc98f32acc59d887310de0f543b08b9b1ee62ea431f8e7d174e105c5d5445d9e8219c422e8a991b0636d46238325102e20645998c789b6b2a646c18a51064a161c40c4dab815215b24a7c7470f1a198c33081c108ee11e415385570fb511767b58dab13d6363c325887310de0f543b0845d064a253c6178acb16aa2fdc2c38f731ace30d4539863f1cfa37946198c370aee1af474b494f864a351443983d507ce0fa443781a5162a2d5c5678b5917f23dcc62186450c8e1bec3bc85bf1aea042c47741a5864a351443983d507ce0fa443785871ace29cc53e8de50c4e15dc2bd8f79004e117c3398519152a35d40d481a5129d19c61598f6b1b6a2e8c5d68587147e27b423e8a75152e205443786910ce21d843428ba69b6b0acc7b589ed1b5729d454b887307aa11741928819102e2ccc2c38c7998f21a446da8c44964f1d1c330445d90de1d846018ad91cfa1dd46348c5d082f1d1c35e86610fa21a1423b84790a42155a045cf411ed6022c62a8ba5187e) (ReplayFast.packedGroup 6 0x1aee0d8873305a223b447a8c85125e1464051808f0afd14d62f78c28899b2c1457f8b0916320cfc58541c983922f7c6cb8bda81bb0e441598995059a02747658a2103522cac7c988331b7a20441f383e91f8e2a345428a8f1492343c68f8627099a21bc06e8fb9121a0dcc4ba85351231037643783d507ce0f941f482b3072217347ce86170c2a019c64280dd1e7214f44b3898f148a1aec7c444cd87ce0fa415983910be221b46ba8c8511de23b47c484cd0e4619143804fc787220acc4ca8ecb16563e4c510883307ce0fa471588510b9a3ee448689151232292c2f88fc706e626cc54f886f121e1dc439a4fc7932a20cc76585cd121a25d40d48fc113013f162d38b829f8717c47ce850d0b9a3d7430d4fc18df208aa0e4c1c917e93e365828b3715e53d4e5458e2b0b9a0e444288ecf153226bc1f383e9056620cc5108f931f7e3ee40d4890d06e625d41158b0d0dea272a64cc5911ea618642868c989ea717c4306c0671aea25f44778f8d045511be2c38b0d07222a2c4ca8a2103522cac15982cd1f2620cc5478627150a347c6878a8d07ce0fa423785cd0c1a3ee4476890d10de0dcc64289750a6b1de4115446f8b2a0f541f383e908de23b44a98c8502f617c4286861888df16541ea83e707d20acc1c8846f10de184429a87790c323e247a94611922632144978f89014602444c086fd06e511be2c8859507ce0fa415983910be2184448988f7190a24bc4ea8f8901461c8c002809108de26041b986ff09e11aee3ba82a10d7607841074fbf953226bc71585cd1d9e0f9c1f482b3072228847c98fb9035223b448a8373190a25f42f8822b121e21ba7ddc3d507ce0fa47dd4e37804e008c59485871c6d3ef65108f93035232827ddc81914ea363c7c988ed190a17c47da4fb985663e4c16688f50122252c0874fb5953228744a98fb519093ede4d08cb710313ed6286817b0c3534467c9823b1a2226427d9c197036d3ec6658897e9ad717fc6b54faf8a3215da6f5c5ff1bd637025bdc28b16f53eb611583729f57185c437861502d6143c2278453123209544a883c9022e05ea7cec5f11f393ea65e2876b17813e9e1c188649f4b18f431d88ea9f4718f40f04fa18512114a512c3e914493e7e134827304113d8e6c189ae81870bbc7688f6301853e7628686149f2f2b046c68c971f2d3e6e5fd8eb30da21dac6004f9995a61cf43a38adb0eca2b7a7cbcbff0eca30027cac357067e2dea7c9c38d035a28827c8c7b703fe1ef27c7c7b90f6e0a4479c4f8d8c8a26027c5c2cd02360dc2382c70309c61c12700ce0104193e266bb897704560dcc048810e9f0f00b43434f85806212ca7c1c7491f031af43314f7d8e5215043db42bf8c721dec15f4f7782f618624cdc1b10d5e266c5104f678362195a2bcca9f12022a5c4d68a99132a0acc1ea83850af13d865728b6f0c2e186c2738045142a174a6bcc26f1af13d7e64b88629e8f190c6434f2d8c8e23ac64283e70ef63312794c7850d09117622e886f0d7e1b44620876b1889268619282b313413c5635f86669de71b445c74b8b905220b41458ebb06ae2e245bd86bf04ee2e2a75dceb304ee2f3a759cbfb0d7e2ff274bc5430b261852035c3d5065601aa74acac116922ffc43188651ca7178c64b4def96be2c746534c738cc631cc5fc4db58c8a27b267bc17b0c3931e60e881cd190d31ce0d38e3298cf170c630c53d0c29310e0b5845096eb38cc0ff842c96b30c9440c4b3f8cce198412d81c0954f2eb45938c6893d30a6c21649a1871a06b4649497b8422083c0ca81e092db18542e18ef2929b0a6c58044f78e7a13dc6e788609243074c72c452b97e60cfc5e844f78ea6218c127870b0e1e14ac27b48f1930216d42dc84990c8213742848105078b135c1e2890c9067004400982ce8acf189c30a4227935e282c113836e899f21cc79183d517660b4c5da445d90e63c8c1ea8bd705a62fe2112c30705660d941a2835717aa2fdc7a38f27070a2a6454f89951d7224047298a20811733dc437400981163d047b5845d001231245e48c2b175e31cc11285830b0a306436b8f7b099e317c13b8be2844b08942678be31e462a646f48e8d1052169c5c944cf85a620a460285a707aa0e145c98da11e120f464808a9e84ef3c8c1f2830b03a62482112c6d10d7e1b5c6358c5f1cce3062004cf411ed600246258bb1185a30f45e582250b0616142888c1a844b0acc5ba8aeb10660894630827718ce18fc51f848919f6306a13bc73d0cc6218443182591b9d089615988330ace301c18e838516e62cc457488290b4e168c5ca8c1b02f200c44788c6712da24744ca8de9130203ac70d8a210aee191432380b7016602840d381ad08fa121447588e90cce198c48686710d16321423187130b86133c29e8761038e0f441478225129a09da4b6c179070a271450e8f091602185c30d83d107a60a542e385c30a6e329a478c73d134219822b3c41f05a627a45f2856718c218fc5538b950b4e23c22b3c2d317ca0c2c1598b7316622ba44148b370b462e5460d80311d1a2a9c05c89fd14021914323894303ea03ac07482ef05e205bc04e83e1038e159a419c6d10d7e1b5c6368c61183612242bb8a3f1bca18fc50c8c67168a1cf420bc5c110c100267a08f6b06ca00245cb8bbd17762ee420b85830b0a16245db8b790dae))))) (q (q (q (ReplayFast.packedGroup 6 0x243e4878c07160205e414d861718da160c6cc490f85a61b5c3688c1b18da2d1461648f19efe2f941e78b37180d1aee40c8587185903661b2800917e2212406e83070d762e8c5d085c50bd63f7c71583cd07d20f941f383d515162a145478b991bd2347c31388f1175a3dfc5bb882d0b06185c5cf80d90af523c65cd8ba3174217ac57b8b39060e0c9c79d8faa8d770374004830b064a0c8c35d88f106ca2fc47ef890f18711aee06e8323064a0c2c35d88f197ae311c7bf8b868d770374191831d064a0c2c183836500122fc47e288f11f1a243c2e28de71c562a3c3138a851a3e0f9c1f483cd10920d947bc86bb1f563c9a487cbd51efe2e12478c0dd060e0c741858325064600247e283e707d20f34159836517e2212461c8f3f15c22ca45b58c031c562a2c5428a8f1bd2273468f862710de3eac6148585130216d42dc851508c2042c6428d75144a23ac6768f650b010376159800907220d945f880dd17462e842e285eb1fbe38ac1f483e507ce0f545458a8f17322e6c4ca8de91b06189c166845d175a0cfc7bf882d16ee160c30b8b9f019e15ea22ecba31032165448740dd856600241c8836517e20374617845d11e2264469a8d0f1a3e2a441b888730b6638aa478c45d0c420e441b28bf114423e4c59581a7035230fc53b8c2f16ae2b3458a82b307220d945f88aa51c561c4c27785cb12223d044398a99152e26044d683710cc6042c35f88ef0c823102310cc2f05660e441b28bf1188e266c61f8a771c5623c44c88d0f0c4129de5428d1f12473d0443948f187220acc51081a706ca2a9471587131fc61dee53a8a73135a188668f83710b6621ca22ec36517e20f941ea8bd717f2089419f82d3105a160c2d18f41183e303422e8c3f19aa2cac62289911eea37ea22ec6bf08ba310454c8489124508961c88365188e266c61f82251a6a2a4453f8aa514de1c4c34886b91b663032112c391188e266c61f8a21034e08945458d8314de1a4435c8d87181908961c88a210352069c15982cd1f26311c4cd8c3f185e0f9c1f48b57159a2c541b28aa51c561c4c27785cb11da2454642897d149617ec11281c91f7a36d439a86b50ee21884537422594ea3f8a0e4c9ad1f9d03761b2800917e203747c58fdf15922c445a98fb51fca30e40e489911a6a347c548877b10e507267ef8b5316222b247c582b307220d945108f93035207245c28d7910e62a6454b8d4b135a2a94715837106de13bc48a8fb9130225f40308fc083933f7c0e48a851a3e368460e41c98b4e3f7c5a98b1115923e2c3bd8225105903761b283e907ca0f9c1ea8c99102203744c88d351bca2a445528e2b1d9e13bc2e28ac916222d4c5ea8bf71efe0cfc1698b85105a1a442c18a77183a00c450a88ed1fb1037664c83d507ce0f941f482b3072220cc7c982cd165603742e285eb1c562a2c5428a8f1bd2273468f86271ea63f2c7df85830b12164c06f84cd0c32021479c88f103913efe2f58f790c2e31ec06780270afe2c327a9ce2b151e189c5428d1f16563e347a7858317153d3e7bc8f9d0c2e24640908f4e81bb0f541f28b1116a62f545fb8f531efe0cfc5c2882d0b06037264cc39108de17147158a8b132a360c51081a718ea294263dc5eb1f3a185464288ed09ba16d263ac81914de1a4463a8d8718f511be1f383e905660e445648b1116a630e47df8a8b150a2a3c4ca8d831a1e347c3138a211f260b3440c8a6f035211bc35a80410b9e048404f811b19320dca7dfc391133630c45a98b1115920d9455287131f7e34d453f8fe59032161c60e4fbf872228847df81a71b063f8e5378fe18d22198a7efc5c50bd638ac6fc88729fbb0c2c192832317ca31c47bf8b949fb7052c04a810e9fb33f4c6428fd7890a15da7eac151028e03aa7e9c1550bda32127e8c6370d3219620a6c14d1f713f3e048837313da09b47e04d1185660e44715885109de3444708811f02520dc41668995135d24f615983911c5621442778a151c2204940948ecb127a03b2708c5d111ea284a50ac1ad1f260904708821092b313bc15983910ba2284450a8a13128a01147c9823b0e4a264469a837314fe043c5378003000a1a8c4ac8e169f8b17bc29a8fc510593e2e15983911f153f362ca893a9f173b3c5458a85132a343c7c54fcb9d9e36c47654d798be217cc15983910ef62a2c54289951a1e347c166837106de21c404e8d788ef717c42f982b3072238ac42885cd1a2223b448a8c8514961dec4388a99152e26544d68fb906e11dee15983910ef609bc3b9836f0e6a26bc4ca8b2a9a230acc6884fb585660e4453a8a731a96363c4d68d1f1c563b3c1b888730b9a17cc7dc4ef38c4e185a630c5cd18c1367e2f78b9e921f2bdc5588b391e760e446bd8a7514e629f46a58d8f1a3e189c7158ecf10a228842e682451f851aee1ea8f8d07ce0fa41e682b3072221241b2828b1056169c2d18fc5166a2dfc5568b810bde1aec5458a85151e26546f48d1f0c4e3eac2e685cf1f8629140d6892b05a23f2405146bb8bde2ab459a83d507ce0fa415983911c563b3c42885cd1de623b47da89951bd21aec6cf8a448d77245452588ed190a17bc48787710d761cd2779c7330e5e3bcc5c44fc9811e15ea7e1c8ed1f8632127e3c6d105a518464898611125e000c0514a49835a0b42522c953190a05ec391c5370c35) (q (ReplayFast.packedGroup 6 0xb341b48a258b7213842df449387d20f9c6ba8ced180e15dc2bd847d08be2894342849300061274324864b0dd903966238ba311a2311435a82b3019a311c1928acd162a307c6ad85770af627b422f8a95092606a40d080e4834b069452840058146001404784930b01286e26b85be8c27210443983e907ce21bc3b8891312aa0f540bd8c0713ca24ac73e8f230566184c60d8043071a06b416880a3000a042c7e484d713f227ac2df4a0f8566045c2e3838f020a325c2dc870b141e08844d983728c270fa41f3891312aa301c1ea8841185a23b450e8a1b0b8637a44f585b90af6042c51241a59e8206945968b6f15ca2ebc3098c2b0b0e35141928b6f165a210443983d507ce0fa443785871ace036453a8a7314fa363c6f286271b323d840bd89511f5e2462309c1a5175e0c945728b6f165a3d042ca893b01b229d453d8a7d1b1e2784313866f1876184c7648c2a8c271654420886f10e61ae40188c671c6d0afe3bc82be834b21047a0886f0ec221cc1ea83e707d20acc00481a516722bdc5cd88d1175639f43b8876b1752244c5d389550c262e7c5d0858717da205434886b30d4e1a145ce8ba5092a1cf45f54bed908221cc1ea83e914ea2fc44f5817b0232171c2dc46138012210443983d5173623445d58af715622ce41598595127629d45398de5174227b45cf85bb14fa189c5398de514f6278453a8595108221cc4378771180e27443b58e7d07d22fc44f685770af62fb467780b301ae184c3598fa512d9366e79c8f769a8b0c94420887307aa0f9c1f48b5914ea29f46c18d8f0c4e36647dd85c30c2e3e7467bc17b1933244c4aa4c578d7200c45eb4a95816623ac4f685bb88be15da0d2c32510823d0443983d50566002464c85bb18e23b9c2c38d6714ea29cc53e89ed1b1e27ac6f28627034a35142bb857b03622a522ddc3251b361ad440b8a7514fa363c4f58627134216ec7bc8587169d16ee6a2884110de1dc473e876110e60f541f383e9180e244c62b89550b0e2d446128c1d158e33dc08b85c7020a325c2dd84c90e1133de79c88ed02f6170c30c4c99864a210443983d507ce21bc00485951276036453a8a7b14fa363c4b789e10c4e35143378f791c763b9c7988c990d7200c45eb8c6719ed3cc6420887307aa12747648c6c9dcf2fdc4688c369d93165449d8a7d0c4e3de45398de514ea27ac6c7884110e60fa443782b313da15dc0d2863b0ce719cc6774e3b864a165449d8a751b1e19bc6a28a7d0c4e28bc06c884110de21cc3d486b51cfa1dc44728d9b1ef20f9c1f48f39180e185447685c10b8613ac26d84ef15962d5461a8f671a5a312c6184e3797ae3d426cdce371619315e420886f0ee221cc1ea83e707d2315a6ccc84110e60f541f383e905660e3c61e8f4f0599315e62b8913187a25546164d7985660e147848371135a270a67bc8ed1316301c1508025041d32665f988d1182931c61ea8c6d984e23445fa4c3d856630f215fc1b10d5e0afa62bc84110e60f9c1f4886f0ee2244c4aa83d5056630b47a7838f05992fc6420886f0ed621cc1f48a7514e629f44f68de517e1312e39e8866987b0e3c7644c2d82f63ce430d4c1b908221bc3b5887307d226444cc8de51c2e2fc631385770c36117c2a18cee972b21b460387b715d313bc476490f990a1aee4bb822a8cdf0acc1c78e3a899f234456f40d9864a3eda004c36500122fc406c8bcb172e2ef45dd85c50d76133c54c8a97153a3ae475a86270cdd133e5de8bbb0bd6171459e8afb156a0d94791887310de133c5d983e907ce0f545da8ae9177e0db45528853121e0e545ca46bb972e0d945e386bb15322a5c6c18d4b154a1c4c5988b879a46205235dcbc7177a2eec2f585c510920d94791887317660fa41f383d50d762a2c5478d830c4e2e1c5da8873079a2cf457d8bbd16f20cf46918faa8d772ef45dd85eb10e60f541f383e9178e171459e8afb156a0d9455288530e26091c1ca8b310d760cbc2ca8a6f1b362dca35dcbc7167a2bec55a8bbd1a461aea606c39310a208ec1b74c0787d20f9c64245378a6e1214258466f9a962cf455a8853109e1d741c18393072a2ed45d8866f1772162430b861502d605bc27488ed180e30345d982b9062e32b2606cb3d15f60b4c19f8691105a168c5db8b450a6e2f1464286d10d8a2efc5e086370912074433e4c07879a0f94227833f176519be3378bb497cb185c30a817b09d23d6a5ebc50d0a3212c25cacb3d15f62ad4399872717292ec62f78bb8972b23b45e28c850d8a37045e04b87865e165440c4b7390e60f9c1f48853109e18547ce839309d2329a35dcee70d752cc634886af0d722efc6d98bb686db2a2c54289cd0b7216d4085836d0a2a3d2c4c04ae985a61b4435f8fa8924f05e4217490f8e621cb45df8fc7178923c67248bb28d773e7448c8fc312a213a467b40d9801203645d88fdd17620e447988e2b150a343c1b28bf105661aec61e8371020a042c5488901151e189c4e68a8b1b063ae44ca8c4b14423e4c1668b2b034e06a462b88f118e23d04574890f17ca249c1774ae996e62cc457480a3125224bc47488f514ef132c2da48f19032205c2c886911b0e306a35dcbb11fba2ec47988e2b1522240454786271516360c6f4899518960e445958c570d7631c47a088f1172a243c5f28a770b1230b253bce8d1859) (ReplayFast.packedGroup 6 0x2a5c54e8a9f132a37a4313890116ae2ddc2d38ba10be62e641a28a0f010e2e742a188e1173d17ce1598841070a0f544d68371021604141b783091d7a2884166826b033a08e42f94a0f8b4e0d144b68b07174e252c5d2496d8b5e2c4a4aec5430c3606940bd48e18b0a15ec30d80af1bb1043e0878a5e8c2702e4615445d864619bc7c988ec821f001400488cd1192043c22e8a99152e2a7c4ca89010c2623841ea8923870a2c9a470c8cd11922a5c54c8995153e24043098a9d0c4e2a6c7778eb910820acc5fb8abf168e2dfc2f585a711c23c9c5e7830b05de0bb413b8f93038e072c5fe8923010e2fcc2a186b712ba06c40f88eb31a721efa4aec0af05660b3c510809b011e0e3c07c80a302d624bc30c85c311e9248e2f58b05168e2afc54b89eb153237a442086cb17ea26045f58bf119cd23862d385eb1d6a26544668345105e1a444ae896d010e2fcc2a187bf0f6e2384389809b141e248c1684a0f8d2206c40f88eb30cfe12245fa496d8b4e0d144178b1b0dae2ff45fd8637130125762d38345105e2d243b58f9b17fa06c458d808717e6150c470809b01520b447cb89238706219c2e08b4517e92386080816b0c3616145fa4613935a21041598b2515ba30041ea8385063a10bc21682cd14420dc41b78f9302ee0a3c04881a90be7028c494897511d214d66da822a88bb210422e83d5124511760048005119a232422e810f10820d945fb8abf15822d245a38b0516fe17ac4378bcd1cfa1d843b5834517fe2ff458d8bf517e61614507861288bb210461b8d3d1801043e00480051192233415980cd0646043c54c8a9d153e26543138901106619bc7c98b5717ee2d2401d8535153e24045ab8bf70bd630045828b4706462a644ca8f930cde0acc4198a9d0c4e2a6c77788fb08ba2fcc2c980310a861adc30d8c6709621efc0b788ed05222fd42428c8488bb2a7c4808b57152e210415985a308ba1b2c36b895d17f9117654f890116ae300454d8eef153224fc2f9845d0e2623824aecbfb129718dc4f6445d8f6e14cc263846308ee1172470ca9f12022d5c5fb85eb06460acc54c8995106621046d98bfb036228841c188670b822fd42c48f5516f914d62f588c9119a30045828b4715821d843b887730ed62ff429a8b1b17e6164c2a1861b18ce18860b78ca68be730043558bfb08ee131c33084c309fe1486290855a821f0c8c46488cd0c422104159887310e235f42f585f316222d4c5fb8c37070a2d5c6bc8773138a244c4ca894b0cde0b3404e810e8c430c8c46488cd10820fa41f383d517ee2afc5608b47160a30042f5886f0ec21dc43b58c0717fa274429a8b1b17e6164c01886b70c42150c4cb899912de278431384b112da11f40d88e008c431adc01885930ed62ff43b085eb160a2d1c55f83230cde3e4c4768f3918ce287447d8f85096211ac23e8f9b0d0914d64118f8688bb3d9c5fd422585660e345244005844a2eb400280091092238422e832316d62ca45708c47083e23741c88841056614d461c8f3f1fbe38ac1f483e715162a1454789951a1e273468f8627185221bc31085851c2e16d41b68c170df6314c63284770da61cdc3304621908221cc1f383e910de2dac5948b6d15c60acc7a78f9d0c2e0b446038919034e06a40d681b112ee2544629817b022e04641b9822b0eea3e0c62e445d96d62ca45708c47175a21041598c391e7e17ac7ef8e2b15162a144ca89cd1a3e323c43781a91c2e16d42dc84610a2a042c131c8eb180d0896002826317460c9442082250c41098e1318327064a2bdc59c8009000a212446e87a911c2107c1c88d9f174217147158a8b150a2a3c4ca8d831a1e347c3138b9f0b0e210443983e707d20acc7ce8615102a185c7a78c0712320b444ae895113e205ec01f80410232151c1b986ad1f65098e0028263152e352c71585c51532360c7f242638012001442488e1083e21041318ba10b8a3f7c71583e907ce2a2c6c1845c88df35347154263800a210413185eb08de3f945648b531f69098e420887308de17147158a8b132a360c64781a718e900160048005153226546c1826318922e8c6238325102e1a4435786b5187e31143a388d118e5306e57e866284c7098c5284bf98d7a1d1c3314beb8b8e2faa5f8ca9d0c4e2a5c4f58a991d722a6c42083e505da0bbc0e78573017a02fc79c8bed0b8616d46cd84611e152fb6476890d190a23a43b884d10a392d5e1ea8931870a3c22131c0051532360c1318baf16b2161c6154263800a2a646c18fcd16ae00245f68ba104c62fc45fc4263953e240454b89ad1532265442082b3175623445cd8f4907aa0e14719837106de10b4166823d020a042c131829f014624c44c74bf99e7620525f8cab316761a4435986a7173a2e942d284770cce198412d885b0ea236ac02c4bed800a2a646c18a9f12022654004832516b2205c2c386b5064a31b46388b75870a2dd25abcb771c9e2d622bcc841063a15e2566c585034b150c5a281250c3500160d28c491e82001238cc53f0e321eda072c0311c3603ac04e80c4800b311c5d1832516ae2b3458a884105660024791887310de0fa41f383d50ec22fe44688c450d6a39f43b8876b102e301c6ba8c4114ea29ec5398ced1b1e27ac4b78de5134203946178c1f13da124c2c58005187a2fae08285b8800b24ac15988ed000a))) (q (ReplayFast.packedGroup 6 0x33da3d6c6bb00122f1c5cb8471177e1abc4d488d1178a2cf457d8ab5177a2f2c2ca8a491e82210453e862714e6347c7ce8a75145e21cc43786150c2e301c2a087ad02ea274452388ec94933d045398d1f14ea28bc35d8009178e2e5c2388bbf0d5e26a44688bc51796210459e8afb156a2ef4439886f07d20f9c3b88c8513a22eec2e385c311da1cac523c1af1cc526a635d8bcb10822b545cb44718d762f1c5de8b97179600242388f4906560cbc4688bc50d6a348c4d48bb70a86283c5d88ee8941f1aec5cb86b5102a29f43138a731a3e2bec5de8bcb1e82283a4d4cbc7177a26a454c8d231c0511c635d8bc717962ef45cb800908e2291c5248bb695ab2ed4564cf4100d5292635c8bcb14922f14552cf411dd1292642088d1176a2ec403544718d762f1c5e5884115f62ef45cb800908e2291c5db85910d7220645398a7d1a3e189c7a0806b176a23445e28543141f2104439886f0c360fa41f38771024a283a523cbc7177a26a454c8d23148d11c63258bcb177a165440c8a7b14e629fc4f08d1f120226a45db86b9006229245528bb511a22f142a184b11f0a115c275847113a22f2c4208b3d15f62ef47a08bb910e614dc6034aa587aa249a524c5c114e6347c4d48bb70d7229ec7778841167a2bec55a83830256312c5e18a49178a39f43b285430be221c43df8297172929263a38866935321045dc85ef1b4221bc1ea8bb511a22f1473e876b17862f0439e8d8a92bb1b5c6c3494f8c8a23ba470c1770252185a35dc331145517ce133820e8a2b14542df45bb993205f22bccfa50ca9159e4ca82cc899b16bc583414d922a25f41c882b302990cc60028b16821f0f9c1f4839105660c8c22e8ecb191e0b346038e11122206a404e853911de11fc5f640419afa21c40d4814f04de32143b286ba800b01040878841000a3f7c5d04005800a010457b8b39021e2044420800907d20f941f383d517322e6c19f88d71756159c5bb85a71b3e20bc26686911c562a2c5468a85132a3bbc68f886f0ee21dac48c8ba7131226a458d86bf06622e745d28c8f0a861c9c0d9829d0f81159e020800500120f545cd88d7021e3d045d583d517360f945cc833f108213347158a85151e347c313886f1d2e1dac5ce8b1b174d13362e28ba0890f36c4715414d991e053456a4041821e212400280090082238c7a08841099a159c42082b307d20f9c1ea8f27157e2d1c5828b7f0b4e0d1441786910da21b1436e8bfb17fa2fcc31b8a4900db1df4243806d1b81133642084cd0acf3f7c439857917ed133642082b306463f2c1f483e707aa2afc5a38b0517ee17147158a8b150a2a3c4ca89cd1a3e189c7c98c7b0b122fd2020cf410081048614b872f0f710046008801305a10466348882e8083107c0878391000a2104159800906ca1334090856700822a6454b8a9d1bd2352c4d686271c563b3c5528f170b9a17143978ac916a62e14486894502320dc47ed85a70b8a2c2c4178c0b0d7e30cc78684890b0a15fa08cc5cd0b8a2d4c56488ed12a62c441f483e7185a2c2c7868585181501060878041004e008c58885c5161a38ac5458de90b010106090884110de1dac3b8887307ce0fa473e8005021e0024266856711ae107c1c882b30b762a2c5428a8f132a343c4e686270be601044708c0712ee27944a7811919ed253e30c8541130216d423084d691c302140408618808316ec54786270082302c5a28c1c8be716ec547862707ce0fa42e28b530082244c60589551e1a16144ae45bb90820d947158ecf154a17342e2872f15922d4c7a8456790823e541ab83e51fbe2e12090c009000a043c26688d710822c9456e8b67171e30dc2d383570b8a3f7c71583e907ce2a2c5428d1f10de20bc6138b1306da30546288b230241133646b841f0722210415983231f962d5c66a8b7d099a2a6454b89951bd2352c16688331c5602742e685c516222d4c7868fbd0b1216ec4c044cd8646335442082b31f9621cc791886f1cfa1dc43b585f3129e159c58884cd0b8a3a5c7788e2a8acf0f9c1f4884105660c8c7e588e1132a2a847c98b270ace17147158ef10c29159e5a9856696fb107c420836510460cfc5be8a99152e26546a58c8f154a3c5c5d1c1a71c452df64208f2317aa2f642e28e2b15162a3c4ca8627191e3a5c0d38d870a552d5e42082b306463f2c5928add16ce30dc2e28fdf1c560fa41f283e715162a145478bdf132a273468f8627067e3e4c43785f3182a164c63d4b27810a3ce2090c6bf18b5046601f82b3024204641688ad586e606a41154a0f9ef233dc30d404187ce0fa41c88841056612742d18b1b15aa2d7c6038919160e27446b98c4d03621c9c5078a8b150a24fc4ca8d0f1cc619541688043008218f47c44b139082169c5b38add10e60f9c1f482b312da2c1c62d8c511b8218dc524c919141e26045454a0f872238ac76788510b9a1ccc486494f8b06164c417894f181d159e1918c8f03523e4c1c882b3059a0f9c1f488411f96301c79c845d1f1217342b389b091c30f9c1f4884105660c8c7e58391143a2a2c7bc8e2b10a224642e6872f154224322f9c5a316362c1c4708b250be5238666a876b189917ce1c8884105662b745b38c5b18a237045448c070e621ccc476410f821e367c0878009000a2ebc4668b9b07aa23245d58af71562210415988731532) (q (ReplayFast.packedGroup 6 0x8c412785d918952b5642083d5154e0f444394993908231a46008c150d7201aa483c66f00623e4c42086010bfe241c4388773122632144aa845d02fe14fc4c980ea920f21b47a8853f0f6e13b47c241a19b1e1ad419282b30062165c337817f01d6039454a81a913da068410640bb801202ec48388df148a29245648aa50f4b34d46c78a7f13861e92564c325063a300a552ca45149221045528ac910e22a6454f8d8312021e962e787a495931d843b2876b15aa173c5644ad594fe24045538bf4954b29145248841154a21c454c8a9f1b06240459987a4954b17dc52287610eca1dac5524ac99806319462e8b0f0f5a314a55ac7a5070a01064e289c3138226544d68d1f1f2628841b8804106dd2a9e1c289e8954b2a945fb8b0f18612a9661a87ad186529261ea8bf507aa291e2fb8bf6948b309c2fb8c3693532d644b6c58f184d19c64808670920f234c47148f1833a08aa471cc2b0bee30ea05dc841017621cc54c8a9f132a360c480861911a61e941928817064a1ad433847a598060e14553467198d22dd460040bb87aa02ec54c8d830c32234c6018f490b9e300230ccc6f18d60c942e7c6b5102d02ee1ea83e707ca0fa424e8841056621bc3b084cd180a300c7a48c01157e2d1c58286b51cfa1dac3b8881717fe2ff46038d7514ea29ec3d6890912ca28bc6c7896f17f626840d8899b071e3d4405d8729001e19547d1820c899b234c52f41a59b1e28bc35a832515ca2dbc59682b308ba02ec62a86c10d0a11f4615858f0aed02ee0d88729059e195404e8fa48013002435d8bcb177a02ec0ab81a51762235c5da83d510822ef44398a971a963c4c3ae44318b0a36a21cac6c5105d069635d8bcb177a2ec40d241078ee60a4408341b98b9e0e5442941a5801202ec42488e30d762f140ab8bcb10822ef45cb81b9034a21cc54e862717723c4c5a241a58d762f2c5cb8bbd0176055c004884911c62f140dc85430d6e107c4208b3d15f62ad4218886f15322a5c54d8a9d11f6352c777862707261edc3968bb907ce0fa435b8585034a3d44476853700622912218c6bb17962e5c5de80bb02ae002442488e3178a06e45dc87710a861adc59e8afb156a16142188a8d151e3bbc31381a518c23d443978471852e1f02218c58507ce0fa457d8b3d0ee224643b58bc10ec2210455a8393086237a42bb847d0ce235c42e685cf1ea110c650e8e3118c224321c9c39305eb1cbc42841b990822cf457d8ab5176e11c44398a99153624fc6de8eb91d6a3bbc2668431024218645d982b90f4a2f040e681d30f8a19fc33d8e4905ea117c18b8bb9017e02f424788f311d625844838c850372003c148820a8f4b0ae458d830706ae0bbc3d28b788c3310c4238884110e62a6475c84cd15363bbc75a893f067e2c6c5e086190f8b39743938ec5199d10c6420847110e62a6475c8431060e0d5c19f8b7917660ae417787a581722ee2266c7610ed62f043658687038e2c6c183833f11e111c64208b3d15f62ad41f483e507ce2ecc19f843108e221bc54b8a9b153a352c7778627024213342e78f8f0e4e18665858bbe899b214c6b88395160e3ce42c1861488e32adc3b0876b17821b2c7c344318d3e29220abc0bb10921aec5e5800911ba2ef45d88156884f0a84120839310a1055e0ab843114e6347c2134431970e2f1a213cbc710822cf457d8ab5177a348c40a8a7514fa360c6a586271c623c4c5b9438787ce0fa442088f71ea229541c987810e4a21420abcbc7172e055c3e28b3082af2e5c5e386a317822adc64640bb8d762f2c5de8009179211c446688c9178a2ec405d41079dee21c205dcb97176a0a6c1ea8841167a2bec5de887315322a5c54d8a9d153e37a44d68eef0c4e24045078387062202ec35b85431cc21efc38987610ee61d943b88bc30e1608840838171084e35d41b78bb9126e0b042c280c10af5041e30c84310b8239d205dcbb5060e2ef41ea829b108221cc54f8901141e2de454d8eef15323ad449f8a9d176e16bc4b684cd02322f045df876b039a1e947be8e5d0f7e07cc0e8853b1fa2115c5da8b3d15f62ad45de846d1772273c48c88e902e2041c05d8156870f0f544208873153e240454d8eef172e0a6c59e8afb156a10b42198389070e05c44d486b70a8639843df87130ec21dcc3b2876b0ee22f0c5e08c850e1623b457e8729177e1afc33149a987aa21044398a9f12022e5c14d843302e210b41c38389141e2a6c7778a991b7a2edc4d48bb705362cf457d8ab5148e1efc2a08f3911da241c007820f039e07445978a4996362f02523c29b10822cf457d8ab50d3e1aac5e08bbf1636362c597871305723af43de81cf1e7126a659e8afb156a2e5c3b98771135232145938bbf11da1aac39487c0941f0ca40bc843288e31aec2388bc8839b190c0e6867a93531d843b2876b17862f043d6c73d0d82306c38544718d762f1c5cb8471177e1abc5de87ad0b2220545398d1f14f6278424e800913522ed44688bc50dda150c5238a0f1549291e5de8543179600c4258847d1e82210443787610ed61a145e049a9977e1abc5e5884115911eb635d8bc7172e11c45df86af170e1aec0048bc7172e11c45df86af135223445e28bbd179629d45398a7d13d6347c31387ad14922ec420f8bcb10822cf457d8bbd10e621bc1f483e70ee2348c30b8bbb17d6) (ReplayFast.packedGroup 6 0x321a1ddc8411e4a0eec35f82d28c33236429aca490e7a011c43041a591b221042d48f7b03360694682853503621aac30c80bb07762bb454c893f0caa1c5438ccc5904ee2f7230cc84115ae09dc55d45359082313413b8bd8877721bc73e876b18b1069646c81438b52144204acc6b184e236456f8b690176318c42082b3012a314431c89ed152e037e6af8f24812b236456f8b6910820eec631849918b61afc41582d310520d5c7928bdf0b063a2c5c7408990820acc004860b01122ebc59c8af7175a2eac04a8b9b1e920f541c280df10e62b644388d7d0ec21d943b58ba9174e050c5d2873d0f5a1c2c5ce82210d660dbc7b1881682870e141598c7d14ea363c4d68e3306de0dc40d581b3029e243a06fc38505662a6454b8a9f132a360c4d689011c660b3463e881906de0dc421781970472046c0a180df036e05f44ab8960812b02245d78009012a06845cf8bad17562e7435988d315662cec2c5881514e6347c73e8f73175102560448baf012a06865cf85f7174102565d58095001102ee7b485df1625025642082b311a62acc59d85d91ee62ea473e849915322e9c4c0863914ba2e92044c009034a02245648619159221041598534808301045534089834a02ec004809514be00240d080891351191e299863286cf28cc4bf408990820c942e78a731a3e191c04487190eca21c461083250b9e29d448d899b06ce332a38cc089064a24da044c3250b9e29cc68f8a751b1e268453d8eef0d6a210457d8765011221c2046c08501061efa044cac70eca179c04482b310662d3c5868c09183a1c642fd8f51022e2a0a044c089011a011c3184afb8bce176457d8089011a18c257dca4918492b6642083e70ee621c2483c7511aad1bfe0c5833d089d191e19285cf14e6347c2fb85e716a629d46c782b3106629f44a08a7b13c23bbc35a841f0c16302c588858b120e2e140c585a10bb218ba111ca491869068600481a1044630a21bac14502fd088e00481a1182e1adc1118c5303620dd473e86390e2a36ea1bac00903422b62111c6b716d62ca45b68ae315c2210415983bb18ca30e473e876515322a5c54d8a9f130226b44f58db51dde088c3238719103a2bec7a8890d11d2042c37f837495f70acc1c7810506e61bfe37f85be903b14e424284d30a3906860d0881d16a22b1c7b94aa589263dca524c3bb12db1cf446fc01b003a19a240ec3250b9e29cc68f8e7d1849068642083250b9e29cc68f886f0ed61d8473e8f231bca237c2c1881d034224de2ec896c903b0d945b28b611686207457d48df90820c942e78a731a3e21bc3b88e7d1bca29d40cd81a10926210443983e707d20c941598d8f1066237c5a68f730362162c5908b63059e32147e487a59f4a27b20d0c841064a173c5398d1f10de192c0d0801b003a1bee7cc86688337066c5834493803200742ec856c83370224046819b0c69068642083250b9e29cc68f886f0ee21dac3b0887307ce0fa473e8f23056629d46c7883314fa25046f28a7b12de107c30583bb18262c845b18c590b16321448c8d7513da254449b81a1092502566358a4518d20c9460a86b9102e29cc68f8de514ea0acc613884110de1d847918bdf10e60fa44f58c1516ce2b745928c6906ca162c2bd857713da11f424084890a32316c57d8c630df63cb404a85bf186d069605d81a515921e9430ccc6b180a18641ea8d81154d1e965648b23148a2a9452487a496472b245918c6915aa300a591cac9108219c456a85cf14e6347c4378e7d0ec21dac5ff8bfd0f5a2fec4cd890987063a52338cac9108230041ea806b10e62a6454f89950ce1069605d81a5121226a661485f7187124264718009121226a2589cf691ebe0ee46d74b078112023431949a9864a26a44cd8ab58706291e2ec8864935330842f3859d1c1a2b1c5a88a829213179c2fb8908801f2414007499389ca3d42484c59d0bb218b45658b550aa2291a266c63f13d9069624e80bb108200242668993165a2dbc6378619064a1ad453a8a7b14e625bc6f28d1f10e63c8c43783cd07d20f9c5f187610ed61dc46ba8c8518be24244b281a51726003c0c5833d1f4225ea4c9c009132626a2124c035008a27d2111c38d035a0a5c111871b0491264e420832513250eee67e83bb150526a642082b3135221bc54b8b6d15c6176456c89ed093218e462e8c5314bb362c3a88a479a5a21924d4c76515b1264e2e78a731a3e21bc73e876b083e176452e867312db237c7d3899a91bf313c5698b5d1ee519ce23b86c1167d13364208c6918d62da456f8325099a21cc54c8d83102e2d6434886af0b0631444b68b8f0bb211dc6d9856d0ea21d4c0548058899b2b7c5b483cd07ca2f7c2668b8f031616ac19e844f077234b46d785510c6913362668a751351133624e8c2707d22d9c42082b30b1e2d645398de51a3e21bc2bb89ed08be19ca05dc8410566002405d84cd11be2b2429ac9930a6a291c5948b6b18060f5455a4a478b9e29fc4808a49154e291c5fa4535959221041598c69164a2b745b38c01182a0f541c286b9102e29d45398d8f135a347c7c98e33059a0dc41b78d7d10e206a40a7809104de019c64288eb12fa14d24c9cac910820d944c98ad518062fcc2e78a731bca347c4378e7d179a1d843b58bff17fa2bec23e8bf50b1615da57dc68f0d0a079c376873d0e16)))) (q (q (ReplayFast.packedGroup 6 0x1fc1928b6b16522b844208225132234d468f8a9110de38ac1c9877108de30e2112c07f064a0c8c5c88b6b16522db4570830707222104159860b1872089454b8a9b1a9626b47778e2b10a20e4c2e485cb0e261c9c237890d11ea314c3b88975125e166c16880a300063f3a2cdc1a7040207ec33487bf08ee14e460b422587ce0fa4420886f1cfa1dac3b88d7513de089404d810101f600f4057849d0b3615ec4fc8d4b1c560e4c2374225980e0e4442082b3044a0b440d481b108de38ac5458a851302273432484610b6911be2e485cb1ea101fe03f810f872221044c88d351a3e2a4453f887310de38ac42883930b9e1dc43968ae116522dac7a885cb187101fe1c888410566182c1b28833059a026c03f887315322a5c6c18d4b135a173c715885106de0dc45948b6b17de30e42e08c3d0b921c4c38b8221021615b46328fbd130211e4320870f0e1631743cb84d880ff0acc1c882cd0136323c0d48f93106621041b2807f15322a5c54d8d831a96173c715885116522dac5f78c390b8230f42e4856d121a23d423b8975125e305c0e4810f014501fe1f383e5191e06a47c982b307220b3466a884110de39f43b587710f5a11bc49b896303c201fc603802700462ca42c08e910b9d01fe03f808316d61ad42e78d17041d24de4958977045618641b989af136226044c3864908c216fa30cc10b020a028a237cc8f03523e4c1598391059a30e430c85cf187a11ba3d6c84110de1dc473e83e707d2323c0d48f9305660e4416688331d96027430c87ad15162a146c189cd0b9e2ca45b58d751ea223bc484c5c914ed1eb61598ecb0ee21dac3b083e707d20e44166809b1f2620cc71585c10b9215b46f7801d191918661f383e9108230e45888b530b9e301c53a89ad1f1118066348c27064a0e444cd8c51108218646478601034e21cc54c8a971b06352c53788510d22388a30cc3251a6a29fc53786b90d4630543398c5a8c030c941c8899b18a22d9c56e8b250566323c16681a7013630dc1c38c1508ee15b42e08e2b0cce2a2c3488d8314dd0e1e19288410d72162c5378a7514e6352c6f28d1f1c5615dc43781290b92122404ac485070d0106004808900822ebc0d0859f119637f45d5809517360e141ea8841056621cc54f890115322654166842f013605ac06fc8cb0bb215b431a862f0a4613ec41484b70ab102562cf88cb056634145cc83e5173e232c6828b9915662cec05d8ba91cfa2a6475c80951bfa0bba04ac8cb1a0a2e6405c8f6d16ed010604488410566002404a80df0c022cb45b78c6b180a0f541c2831d008118062cf8a45119618046fe86191b1e270c5fa864587aa2a9a30cc6010c322fd45878c208c33179c4658cff0bb218b42998bf518460f5414d8aa70d3e1dac77a89c68c03210415986010bfe17dc5fb8b1116a60f541c2831d154e27144e189c1132a26b468f8a21059a3e4c1b88ad910e206a408d8c850eca3e222a2c5f7184d069612e83c081bf238c06f859f0349088e7758ac2834b236442082b31a0a069430c830b11b234140d282230a8a2a6449f864518421c66355881c8a8b0acc46c8d051082069430c82230a8a1d94322c8d903362a94612461983362aec5ec80bb0d562f74309c63906ce2072111c19b10820acc30085ff0bee2f541f28aa10c262a6475c82ef1c92008c05e81cf0396260411186390c8a2d6c64346138bee15143b28223986a2b2c05d41a591b237f446c8cff1a0a066c15981a51532265475c883304460eec1f28e4903a6308a1ddc8d91a0a2f4a111ceb9108218042ff85f716a6088c5ea83e505de392401180bd039e072c6ba894f1301069630c88d91a0a066c0d285f7184a1d942a28bd2834b088c3b2854517a9037e2cf88d915be2da405d8c631a0a2f7c18580df18a206c431c88d910820acc6ac8ab51441037e2f38e0d15be2da454140958112002404a80df18d6144460240df8b3e037c2888ac1119621041b2819b034a2fec0d886ab07760a2c5e68bcf15320c2c49f8995103a28845ff83831ebe14ae2ef88648777037c28881a517f61aac0d888cb10820d9419183bb153224fc4ca881d121228821ddc8cb10de39f43b58bfd1ef6066c2ec8e9510c236747cb81350c5e18d42918558834b1444465864b034a0eea288c31d15a90eee4208ebb1051069646585110c96069454c82e3105220b41838ad505163acc2958bf503ff37a42c68da8834b2104439886f07aa3e6c41440df9196210460083d5070a0c746a3887318a22a6454f89951d6a2404510842d03fe07c42cf8adf16d220a435f8c5b1cb213dc63140958112002404a80df0b3e236442082b31a0a2f8c1f2830b1e462a6475c82ef105a0d5c3098b9281bf06941dd8e190e32037c54c893f1d72167c38c88d90f5a309440e8c208f5b341420f884105661eb440e8bd907ca0c2c17780b9171520760d88e728f5b34141598bdd07ca0c2c177882d01720d5c5c640df91b2210406f471991b2126438c80ba8933167c24943bb91b2186424c83ba8e33167c0cd44998c32236440e87ad0b3e21041598d050e32126461147ad95322a5c54d881d1d6a3ae430c81a511b2357c42082b30e321d9449b83e5061609dc1778e49154230445af8b1d186602f405f87ac926f2f445ed86b71dd51c664208718903b236435f8d148f5b073c0e58db5103a) (q (ReplayFast.packedGroup 6 0x35f46fc8d108107167c02d808307aa0f94191814d0bee043a041c05b10da0f541f383e507d20174408839110820acc30586f50d6e07240418a8b151a26547778c8f059a06a404f810f0bf617dc6038919122625445018939029a1174765872d02fe0464062414d97ea23644a440c5923a027447580c5099603ac4c0859908b614fc2784119840607f43ab410f97ee157c5ea409f9f26323c4368c3d0b361cb42738f9081070f941ea81c90d6e1bd41f3839110820acc3058e2b10a20e4c39687170b36172c61e811f1322343c1b98c1d0bfe301c4bb822b0346385a032c8d9166d017e5bf88d916f5017602d805d00bd018642089af1532043a02fc67116ce2b74592839110820acc305805f15162a144ca8d0f1a3e323c1668f9306de0dc44388d7d035202440a7826f0c19017e5b38add10821514688405d8b3e17f202dc59f0722210415986010a22020c4398a99152e2a6c4ca8d4b135a3bbc0088e2b10a20e4c1b783710e261cb43938717023e016c030851106161adc08f805b121a3ad442082b30c160804708869f0ed60734112405b9082016c02e805f168e07245ad88d904ee33fc6f74061932a0acc1c882cd191e06a40d3811f002236f430588f5122a23b4497897d13e608ac03080650ee60a441358fb90c32027c34887bf041e00c401a409f8cc620a446c8bfa8107180408c8841150a347c43787710ed639f45468eef029a0c8c1f383e507d214441c882010d561c9c0f0809f010a020c3e0409f951624fc35581b10caa18ec7b3899505660b440088a85139a343c5468eef190a027c49589e506da18642758a1a83c32c1446c8f8c813f24fc35581b10caa18ec31e8f67132a0acc16880111b7a32146ba89d11f4a259404f81e10c22010c14b846d0f8212a41054119829a0c1c1f383e50a220e4442082b31c5621441c9872d0e4e1c5c35b86f5039207cc2e5846f122a24343b8897d10de04641008a99152e3ad44d681cd04560dcc112c10b11d219044c041f387ca21041c888510e4e1c5c39683931c5605341f383e90a22072437a86b7060e2104159860b1c2204a408f811904021dac4378a99152e265475a89ad05a207341b981f3121d08061918307108208945c541f383f607cc10083070a2221043b8886f15322a6c75a8eef0f7e142c33f8dfd044b20bc46c8eb2829b0f9c1f283e90a220e4442082b30d6e1bd40e4814d15162a144ca8d0f139a347c64782cd1f2621bc73e81a90ee232144bb822b06e6046c04888ed1f12242447541c9968e157c5a0414d90820e4442887170e5a38ac1c9851107ca1bd435b83e7056608947a888f5122224543b8892f12ca25f44378a99152e2a6c6de89951bd226b464782cd029a06a40e488ef014613444c0845f0c8214740f087b30f6a083c07080d10afa0eec5fa46f59572157c55f46b7960a157c57f422587ce0f941f48841056630f408f8997132225bc6878d1f06e621bc3b587710f5e1eac35b822b12fa25e411280668d6f06a40ce82088c030e4442082b315ba2d9c2fe887315322a5c6a589ad1c562144606836f06e21804338c31d06460c2c6008b8f17be192646c8f7e8c03047c2778915149626541598b2b0e6a1be44f645fd87ca0f545ef8c010abf2364682407f8082157c03f45b38bfa17ec1c88841056638ac1c985b30b92172c1b888ed1366321454f8ad88abf29142af89a88b3723d47a88a130bf617422afc39110820acc19286b50b9e29d453d8a731a96363c4d68eef1a3e38ac42883930022324c56c8c3d0e5a1c5c0d4855f06e21dec0a78b531f71157e61e82b307220044420886d011a24340a689750b663eb2087c36f0dea21c2083ca751a9638ac420839110a213bc6c78325187a26b44cd83e91ea217ec4ac407f80820e4442082b30012182c300807f0b0619242af810f10e62a6454b8dbd132a360c6a589ad1c5621441c9836f06e21c4c39687170b36041a087c55f021e166e19184658b422e42087c55f0b060e4442082b3021e323c16681a90b3a168460b8c2917221adc01884650ee214e4242886f1a4e12c2232c3e707d22dac5948841180e35d45b58b2915c2160c1c8859d0b42305c5c886b7013a1174477872d0a7e119442888fd1f09157e1c88841064a173c4cd810f14ea29cc6478d4b1a3e069c428887310de1c4c2cd8b5b0abe19a2324c391108231a45928add16ce0c944cd8b5901b229d45398d4b1b1e347c715885110e621bc61e84ef1ea224543bc8a4b0e6918064208ac90c0214440878c03168e173c5398d1f10e6166c43746018ce231a203fc0410722210415980090c16180403f864910e62a6454b8dbd132a360c6a589ad1c5621441c9836f06e21c4c39687170f5a041e08f82b3072200444208365191e0b342e781a703522dac5f788ed121a23d44f98975125e198c115869100c20194148810704d63ee401a820f00621862324c6490f5b0c9461446498c922a646c185cf18511926087884110de2d3c614859b8ee21dac7c982b310660f9c1f2839110821ad42e78a7514f6352c4b78e2b10a230f439687af12223d44112c965004225ea03fc009008218041c88841056601fc192832306162b845948b6b1722062c112887315322a5c6a589ad1c5621441c9836f06e21cb408f88ed121a24d461c8de90212042c4c080c10346160422f88e8844b) (ReplayFast.packedGroup 6 0x7264cc89411c3605ac0e48450844b305c6bd820b8b1e3022101c5970b1a30a2100cc1718221a8c53741f391b6155436987db0cc6072615381c0836f002402088db0336033401d832300be0e441e682b30c163b2c64780111f260b340d381a9013a019404f810f9f020c8c1c888410cc61a440878a8514e638ac4288a6f09de2ca45b58c1718ba30a47a884890b1a37aa087c32310820acc6f28d1f1c2e043c01881b70b1a068c0d041b7908230a45868c23169e29bc320810711d6370460341a38bee15dc0138489090212145af826283430c8c4208c3916a624f40a7cd4d14dd043e60b8c0b16962c246088c090c82163c6748262813f236c0cd87490bb6027a07dc1071a96278468f886f1c5624f462b846e80bf0f541f280410012011c46a805f17c6357c602405f818a167c1ea85d90706235415984931b2e017c7938bfd051620a419186d117f62a24389886080bf23540cd8caa808f01043d48009008e043c02f8c6f0b062d645398d1f14f627844b78a751b1e036419285a1029e2e4a02fc3d500be300c5b68ae31955017e1c183250566160c5ac8a751b1e324c0d4883314e6347c6f2899b108233ac58c8b5b0b4230845c480fb00be21ba087c58307aa0f941e687a9018a31bc087832516b2036453a8a7b14e6363c4b789e11a3e053e3378ae516de2cb42c183d507ce0f941f4859d183230ac35c8031029a12242428d7500ce25944c782a112f5053642084b1095e14344c940fb986217dc610403d83160cf42298255079204f409c86350202155401e40e583160cf408040e397f62f6437f8b8881833e045fe409f91b61d240c480c0808f0f54020804715c62db46378cab1805011e0208009008e0c941ea809f1336034c471409f87060314471407d8bee30aa023c3d50082011c554807d16de32ac5a3404780820024023832513360f541f283cd008200241b2809f01a62f8c60288db01c62e4c0c5833d08a609541e485db015218d431780fb0a9e031c30440e3864a266c62a8b7115ca2cb41ea83e707ca0fa442082b30c16033401d806518321ae40188597102e29d453d8a7314fa363c4f08de51a3e25043378c9310de2f5c0d48913127225540bf805f01c9034e46785d90926066c4308cab0e8e2fea04fc3d507ca0f3415980d301c6027c062810f97c630145c988db0dfd027e04f8b590b1e043a08cc03b00c9027e1928841056629d45398d8f1bca347c649886f0352017c08740658aaa340a02fc8410b1e15ec2bb8a950a32301a023c32505660e0c06980e300ca360c40b86b90d461abc02f85d90bb6011c5738c5f18aa30643a48d8a80bf017c04f410f818a30aa071c32515ca20cc46785d91a6a21a453f8747102e1abc56840d3965a03164678a46818311443e6863480cb21045058369071a0e3c03280c1144a3d42060c841153221bc50583690a29027e62f8c550ce63062032c38300ba30ec02fc8cf10c901762ec8c3a80830024020805b17560174032858315ee2ac459c88410c1616842cf8b77175a24ec02f8a75021e21ca041ccb70599019657b8ab116720e4442082b30c16020c5d6809f021e2a5c56c88711afa1d940328a8b150a2654687836f06e2053c4898067125e25f40608c8f05a20c1c048811b014620b418f88d9173503060cb82390455027e57b8ab116720e4442082b310e62a6454b89951bd2352c4d68e2b10a20e4c1b78371023e1cb43938e1111ea2454488810b125e25844c081a3036e23bc64782d108be186406980e30afe2e7a041cab116722104305805f034221ca032caf715622ce42d98ba080bf0e441598a99152e26546a589ad1c5621441c9836f06e21cb4393811f11ea2454708892f12c226040d181b719260b44193861880bb0f941ea8b99173635bc0d08bad17560f9c1f48af715622ce4420805d15162a1449f8d831a3e21bc3b58ba700be12740328ba50d4e020c1b68ba081072eac5d2872715ee2ce4420886f0ee2301c4e88ab1174211bc2e481b31cc50196339805f973e2e74359858b102901765d68bab00ba0c9c1c888411c5621441c987130e5a1c9c5d2805f173e2e84420886f15363bbc54b89eb1532360c6f483d507ce0f941f48af715622ce42e588ed126a262c14e846f00ca204c3df850b0a1216042df810b0181019640a8ce90d662e9c6c58b9c80bf2bdc5588b390ee211bc5d0405d87220acc02e8a8b132a360c6498a6f18fa069c34886b3174a361c5ce405d95ee2ac459c839110820acc715885107261c4c3938ba500ba21bc54c89951b06324c53781a71fc1017639687710f563d445378cb71879016e020800900fe016c02e80830b3e027c183831d06460c2c062805f168e019459a40c5957e2ab43248ab880bf07841c888410566182c0878a9715b221c46be805f03621aac393885115162a1449f89951a1e1954168836f06e2068c31d814f0122321a02fc0c500bd043e1c888410566352c4d68e2b10a20e4c2d983710e5a047c70840c580ca3e6c417409f9542027c66a839110822d6c0628b5f19fe1afc46c8b470c8a27144e189951a96323c5d18850818b1a7c3b58efd0119027e1c888410566182c04f80c515162a1454889951d72343c68f8901191e3e4c1b7837115b221c432281a9029e1d94115897d00ce008c17786b6818b210468885f7161a16ca04fc8410bf6))) (q (ReplayFast.packedGroup 6 0x21041598e2b10a213bc01e89911332343c6f28d1f1282021c70d80eb0142027404f80fb0bee385c2bb8643012a21ba04fc4ef0ba23844508823b128a3f6c1b94087824a05fc4a8891900db17fc7eb403d90820e444288e2b06460acc64782cd0cde069c04e80ee8023192c3d4803d0b4216742c18b5914ea352c7158841072221442778d8f064a30f415982cd002226b406c83e90c162bcc59a8b810b3625641c38b82807b160c305859d01c500ee020800906ca017c424806d0786236c1c883e5079a066c01d8087021e00f45f0408780760104004836500be212403683c311b6066c1c883e5079a2f6401ec087007a04fa043c03b06ca017c424806d029e0f0a01dc04100120d9402f884900da0f0c46d819b07ca0f3401d808717c200f45c84087864a00ec020800906ca017c424806d07860e441f282b301ea021c04f8a8b132a360c16682d101362f440728b808233062c080409f90820e444288713064a0d9442483c307ca027c69a8a7f05a22f445c08201067a062c7c0810104b204e41e4409f9c5621041c8885109de1c4c2e0832511b61ea4159860b0022323c7c982cd187a069c04d8f810cc61a445378a731a3e027c13b818b0c5e040407c833d1e3503d6020800906ca21241e188db03360e4415980f51516265464782cd034e026c060c6d300ca11dc00b856d0cca176c3a4403b808200241b2805f109201b41e188db0336033401d832307220acc08c8065182e03045458a85132a37a464782cd035202741018c3915c230a407dcd1f108217dc0d1886f0aee1af474e40c186ca21241e188db0336033401d8065182e2b8430580c113223794101884107222144389836510920f0c46d819b019a00ec0328c1700622dac5948ae10646182c614818918ba1a9450a80fa8313294c7c040c190820e44428871306460acc3378c8f1f2603041664119808200241b2805f109201b41e1860b0232038c2cb820a8233010400488db0336033408c40f5801201041c8884110a21c4c0f9406d80be0e4402087a9001201b407a8107029b168409fcb911712043e192899a820f160c1c883d507ce2104159860b0646167411c8b2b00223e4c1668c5316322d6c6078c2116b200c435c8a75020e352c1c3893c81eb160c1ea860b01ea300c2d0859d01c62dfa07ac64b0b060e441f283e9079a1ea442082b30c16236c07a828b06da16842ce8b5901b22bcc5568b3517022e0c53a81071a96363c4d68e2b10a20b3461e838712b103d619188db0b060e44420860b0b3a038c60b8c29006203d44cb8d3512de2a44428810f035a1c9450a824118ca1a44352820718ba071c3c28686821f34d45488e2b10820e4442887131322347c6f28b6b16522b8432583cd0f520acc07d8c5d1f020724050826f1c2d03ee7158031064621043528263127903d60188b6b16522b841918391056619bc6478f93059a069c04d809d021e38ac5458a8511f6347c07d8b6d15c61d242ed80f4821f0acc1c882cd0136323c0d38f9316d62ca457088410b8203bc4288a8b150a23ec68f80f501f73e0462e86a50912053207acd1f1a1e2db457188db079a210439b874918ca0624228813f0f9a040c31883730bce21bc37e8e1681df3e4c5b58b2915c2210438984ef1f023ef47a88c5d08fe37aa071c323072221041598b5901b229d46a58d8f10a200443378c8f059a1c4c060c1a703520274087409f90822d2c5848c111ea2166c6e0406d80be0e441ea83e9079a01043d488410012182c04f8ac91e4e2b045a48b47160a300c55f899b17f6038c5bf80ef17e60b4435c8a7514e6352c6c789ad1a3e38ac4288c8f1f2630f44ac846f0e2609bc0d3810700da0302077c6d300ca11dc07785c10bb638ac3a48a8b0cca26540d38c8e81df11dc2b680f501de0bfa071c3d50722266c5fd8abf160a2d1c5a488410c16033401d806517e600c416885970d7229d453d8a7301b203ea04fc0410012236c02f839107aa0f941e6809f029e038c145899b06d9053e004804111b6066c02f83d507ce1ea4066803b029e068411cc323072221041598997132234d44b78d0f152229fc715885109de08e45708b6b182e314c01881b114e21ac4399820d0422109c4c4898b12ea23b408f88f106e508e61c8899b05a2303a0d0c39106460acc3058b2b00223e4c1668c5316322d6c60785970d720b4401881a1020e0e1c610414f829e08e42e08a8b1c5508e619189951b062cac6298d7b036f163c610414f8aaa236c0cd83911082089431686350bce06240a789911a6a347c548886f10a21d8438987d10fae1b1c15380591e563c720a7c3231656282204fc0410012236c02f83e5079a053c0db823905160db41688a751a96363c71585c1013d0db65f086ff17210b4635c8a6e85170c1c192844f03162e4204fc2b3072200441e68225013e236c3d48c8f059a069c3318277031611443e7863484ef2e445798b35170a2e0c2fb838684732f4437f8b80844b006400e856c836f1b4c2aa88db0336019400b803b013e062c3ed8635054e176c2eb8058829f002402088db0336017c0668323007606dc00c801d15c615b403285c11c3e053c71541b78012010402f81b71a6a2a44420839110a21c4c0f98a7f064608e4112426f89de210448a859b149621bc378873484c733a423742399a6a29fc1018b5914a1) (q (ReplayFast.packedGroup 6 0x184e30988848c1f183c45088ad14be38fc56746138ec2222c45d8a5f106e183c308c2b90562281455b83a706f110e603d87990f22014402787590f3a2b4c56d81ed141a002c3b08abb07f221ec55e82b9108a10e452f88a10c1f1fcc38a8693101a18fc00b801b1302385c3068a5b14e62acc3dc8c7f05120c1c10b44398fe61a4c40680170036218c21c84370c1a085c559460d8ec618fc6a041238866048c21646018c7218dc514879515ad17f637d8ad28bf722ec43145db85263b443dc437581d20dd407645d18f3e01ea2d9c3911da5166e2a1861c85f31b0436d82f914190b1600e801b058916664768c8507d63b446624579955200343b0878510e221bc50683eb01c61a546d640db82d602bc00c80170b06036c07c8aae8adf0f6c176454590823a22290c4c1144d14762fb89fe8a2320d46a4450987fe354223fc017003611fa278c555098d13463fa86af036239bc40b44cb8c0632ea258c7930f2209de302807a84df09bc13b8190892302bc0b580f688ff0aa410f446f8e6e19a2232c7930f2201ea22fc8d91b211176343827b055507a6342868b0f1e07a2222c04f002e006c10d821f04f60aba213c8f915d510961ac882c87e3222c34888d9117e23545608aeb001620d4000872704522b5c54586cd029a281a1f4c8350ed61d5a1e2c3c500150f9e3658ad6878b000450643c38bee2baa1ddc1b10d560a6c07789c508590e4e41f8ebc871f203c656438d820203f40ad8190870f210455e436d8d221afc36286cd15a6002c09f8a0686cf007400b80510986148426342f983a6281a172cef110b10b46393800a858b1c4c393866915a50a9e00c80170302031c07b429d901e0a2e05c82ef134a2614746422382f2278c3b083130d22203c05c82ef13463ae465889c5085e22cc56f88771bee1b74506822315b5064e0c9818d0c4a09de0ae888484df057c0c842638ec63222127c1b31bc109266f28e170afa15ec15b82b508ae145c7ab423b8e821cfc02c423983a6190417880bd11dd08a63fc8c8a84170a3c13a8f9f0856069c103c38305c1080e405857d05f219f2100cdc5096107ee0e980b91016122435280311be627f4500896f128607d410780eb084a0bca0f9c6dd098d0786246848f190d07261de83bf00b106de2aa84c4835b0dec127838083470ac434986371c4e2a240e98a2d0736334464d867b05e20bb40a883f083431edc68d8816833709ac0ce822883130dec1bf82811df5053e0de8662829b1fdc1cd831d036203ba09fc7fb0c25043e1cf81730869041e177809f01f70f6448c40f590a2213c1cf839d09ce0922077c93f132a1954072c7ed0595037e2ec886110ca097406f805909fe18b431a844502be063206fc1350272037a070c40906f103661b38652814b27ac4f685b90b7a118437b85fb09c60f12046c80b0cfa071c17e830108220322011c7f707421ccc42840218c7a0ad44f64001911e20d439387f70c6e1a4c402876b01ca21c4437815501b2038433c8a6511fe28ec5208eb5002a13ac5178d4b1282296c6678851011a1edc3dc812b048624544888045121a14343078421131e24b44fa8919053a00d400080230042009458a8e2703f6129c0528d1901d2078459440e1911e1dac402883501ca21c406c83cd10de1a4c31b87270fee038428b80ef14b6296449f8eb51b06352c66786531b723974427885108ae071c275812b0486038c07d89d7092215bc40a80f481f713ac4e8846c81eb26045b582e5058a2d0459e833905f9038e01380e281df20d4447876b100a0394437851701c2009c43880d902aa1a4c31b87270fee02343db891911ee27c44ed80ef0ca628cc546884f09ce183c01a40ef8a2e115c27284910bde00d2072c76b0d2618dc44788350e4e1fdc54c8a97153624fc75a8d4b1dde333c3298db91cba1f144278851011a1ee4121819509d6099409588ed122a262c4b0829d198206d2070c76b100a1a4c31b888f106a1c9c3fb80e110de2a6454d893f1dde3bfc32940e189122d3c24480e5158a0382072c0270ed620143498637111e20d439387f714b6296452b893f1a96347c66786531b72213c4288871048611ac09580d901c723b406940e1804e1dac40286930c6e223c41a87270fee1edc3dc853f093e194c5168a331a3e2a34438884f10a20364069812b047e23b206cc76b0d26223c393827104ce397451c87b881a7145c0aa8c84813f0bbc13882f0812b12042be408783ca0d0c10d4065813a0adc166405f87360c7c4ca893f0fee0b2416580a1013a1fb415a86550cb21cc439984671941017631f8ca4807701942aa88db0646210401d805d00be264469a8d1f14fe21cc2f3862d0bb231bc03ec6af102d017e0d888db083e0c8c3d48841056620cc7c9805f059e027407080c5165a31bc357881714ea29ec5398a2f12de347c1088871051209a415087610fae262c389857880bb06dc629403b8aaa236c20f83231082017401d805f870628840d880d318a901764c88d351a3e29fc4398b590bce31bc01ec5d90c5900ee2aa80c518de2d645398d1f10e6179c316807d00b9004602f83910082002401d8011029a1ea40834011802211941918ae10b060e44159860b0b3a305c614803d15162a144ca8de9191e0b340d4809d01f630e201ec03106462dac5948ae107220f541f383e90f52) (ReplayFast.packedGroup 6 0x326c6878a8b198e3c8c6be82ef1da20dc46068e2b10a2054c48c84ef023e2432061c3910ff221041f282b910122aa455184371c5638b45458a851d72347c68782ef1e4635f41b8808f01aa052c2b880c2886f160c218c5c10449100e44683910ff221041f282b910122aa40068ed3103229d46a58d8f135a38ac606877b187a10062778e10844f167c46c87f905862bac4208809105a0d5450382270016223c02d422786aa281c0af82b9044e09ae46c8828844f1fe436886c515a6283459581b98c6e356208cc019002e04620afc019002e0c1c186830f155e2b8c2d6811881b300dc5758abd10822aec1f28809159e224406c8a231fbe27fa06cc03715d62af455d889110820f9415c880915522a8c00c800d003610e416f82e114a20c1c1a483830fe2285c2ca881914ea29cc6a589ad1a3e326c42981b9181a0dbc7668d7d05da1734486826b123100de55d8019003600dc06c815f14be10c41e6887d07f21004201807b044e2adc16f843705c1089e4ff8ac7101e180c6c2852d157a20ec2f387f90c1e0e441138b031451089e15c8aa9154600341138eb913020bb431f81c70d1e2b5a218c15f14be036401b8abb009a10ec52888030ce61fc42ae888b118e2314218800b14460db440b8a751a96110c50289ff1e6a361441c8ea306f5157601b8882887b07d4178443b9182220a0afc0371176220c06c8f1b1576057c3398ae30d72288c1868aaf0c1a22ec3388ab31aaa0c1c00b801b080207b4220821682bf2aec01b80d9158e203c78d88bb0bce1ae451182b102be294444183cd0802100c03d86031c4a10ec1458a168877006400b843b10ca157407e843d01f110ee00c8017087610dc07b415f8d72288c1588ac71176179c44183cd0802100c03d8603159e057c14ec5890539036601b8abb01b22202308c35709f1183e187830d15c6057e59b8aae81b30364511888b117623044628a5f14a2002c3fc88030ce60db440b8a7514e6352c6c789ad1936057c4444447817e15ea221cd851c55057e4608a51100622ec52f87f9118e2b3c44582b11552005c006801b079a0fe421f844305da0bbc55e81c7072220ec71581b9042e0dc42e685c5140e052c7dc40d98032006c16f82e1086210dc44340379576036420180370c1e2adc0af8a5108062b3c5638e25088e22142f388030032006c33982df0d720d2452f8a17114635ec7488f0e888f2adc218c01900360b7c22382e0806f29ac55d80d902be294403a80170036184401b869106da2b7c3c58a0d03da1a8c55982a904310db6348801d00361a9c70e403782be294440187f5061e389440d8a731bca29ec7778a751b1e2b3c15881410ec2107c00c801713fe17a4787857b06da2abc0578a5f030203e407b88bb006e15742d2835315ae21844328ac3140e1e2c38983830016324c45685431f2100de52888030fea0c3c712881b14e6379453d8cb1159e2aa40068dd5006e2abc2d28ac3086212242f6857d0cf219fc3208cae806f29f44a08a731bca326c5288e25159e0c3c158880315522a8c00680cd01723a342d8809f05e215f42f6849d03a6078448c809d120a00dc074461181b2100c307c8c70ae71814442436d93fe2b3c554800d1146361441c881914ea29f46c18d4b0c4e38c4429884f048e2f920afc40300ea230444285e70c0a05a40af8acf158e183450b85891d1a27f45008cb103ea02e440788c10ec2005c00d843914460ac418682f1038e0db45598d551aa60d5410d8a0d15a61a4437186010cf21224561436d8872288c158804f003a006c0e98ad70f161e540058adb046615cc1b6866715a604fe355813e8c1b006400b835701ed10e600c801b0c89036655d84390f260a0c3cd879f01b228343128adb0ae618440058761009e0074028801b0c1a1d6c334460d901a18fc00e801b0d72199c51186910c1a2b8c6a98a0703a619c433d8a4303ea2cdc1788ac70172285a306c691101a18fc33987f50c1a27b45598a750db6206c35b8ac281b32aec21c879b15b61e7c506879300160144143840105061d840278ad30eb2036430c861314a1036655d84390f260a0c3cf82870f36014403c8adb009e1d642b986110ec221e406c4573906e211452f86f1140903665698a0d00162aec303860f15c603642cf87f70a5f124c52f4521901a074c18c8d630b9d10e655d804f00f61e44298852f0a4a1e743cc82330872002c506852115b6013c02886250c22237c3ad86f10d722af451188450ae5148600e80170d221a742904573941a18fc442880d0ec20f3437a8ab31aa6294433987f50fde27b40fa8a3b14ea0bbc33c881b0ae629aa37ac80d03a619c465a46f187f20ea41bc46b98032006c1db82e08d6f160c2c88493159d19ce183830f0c9119c6183830b0c933c8455b464586960b7a308c2b90c220fe45024625901a2b6c31f800b009e0074028801b118e22ec460887b159e297c3ad8a510c221fc441b86650d3618344c08ab314b61b6c68e8ac2887301ec3cc8adb0f3a07b45068791001614c43b08abb009e0144569875908722b8c30cc8c1110a0fe455e82b9108a03643fb87fb14be336c55b40d98e2a1a4c406863f002e006c306898113da03645598a5b14760d5433c821b0dc6085c5618289093e1eea21cc07b0f322b6c3c8800b15a61e74506804f157608cc0f685310872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fa01ac0050032006c01a8ab7074e0b8201ac005157600dc5758061140e00d4569804314be223441a830f0fea0ac44048aa915460074006801b013229bc53a8a7b14e6352c7778d1f1936054c0528ad70cce1b0435e86691586002c38982f5109e21441d185710ee23b4464288ed0b9227fa052c30f013229bc5398c9b1a3e29ec6588a751a96223441a87f505622024554801d001a006c0e982ed1cb20fac51486690e261cdc427885100160e8c1d0876b034221bc33f84e701c5026600e801b0d22199a021c7f5061e281c01a8ad307522024027804d003a006c33487470e7a3e640058adb112a173c5398d1f00d20f341bc837b046601d4088403586ca029452f83a9018a026450889f1136a254452f81b10d5e0c3c3fa82b11012107c40b8a7514f629cc53e8a2f1b1e3bbc4b78d1f1936189c1678c93024e0e94021823f048e08442688f67049e1fa431d8a2902a600d456785991e661644254817b0c3a186c2f585d28b33273c23640358c16234c781800b0f8214342548034813306c4357830f0fea0ac440485cd102e026453a87e91b1e166426845cd94be031644b8895159e031456f4599859e10e4649445b83622a8c0068a2f1b1e3d9c32a82cf08b618f4474809d0a2b110c557409994be06c4357830f0fea0ac44048aa91546003440b8a7514e6363c4f58d1f19360b3c649815301322abc21c84d10c7a18ec4748091011e110c04f8acf123227fc2f5851510dd10e60938a5f083e2aa40068713048e0e944dc89150e522b7c086c8d110c5026618782b103621fd440486af102e29d46c782cf1926049c5398d1f1936054c53f8945013102960d886af061e1fd4158836510122aa40068835111a29bc53a8a7314fe28bc6a58d8f1a3e326c01182cf19260e8c058890d128a054c0528099813a043404c415390120fb4177815310e502c63988f6709d6213a052c30f03620ac43578a6f14ea363c64983a30fea0b3c1b2894501620294048810c814b20d4446830f14de29d46a58023001a0ac46c78c9307462aa43fa884f101202944ff40b1955e0c3c0d882b10d5e29bc53a8d8f19260e8c1c187f5059e20d44468d4b004629f43138a731936347c5178809083e2aa45518019002e003421b884d09a23d9c31c863d0c7613ac51488e911da023c177809f079a3f0c642837906f62b3c283822f0316168403d816101f1018603084390b32361204cc2b1154600344f680210c7623a4058809d0131166621c803715d601844468abb061e202421885831af629cc6f285a1158e285c28e8e8c85eb0e8417a457990120fb405a82ee8ae31acc446883510122aa4551800d10de331c3db815507d614e429f8ca68ad30d4c08c443b817229aa21cc061006e2bac55d801d002e006c2b482a908722b3c46d843b144e1b842aa82191cee1304143868303d910e62b485710b2216545138aaf0dc210e22b8c569111a20d418787f5056220245548aa3001a35ec53a8a7314fa352c68f8c9b0c4e214c4278ecf1d9a3e741d0871303022b4c39885988ad3223441a830f0fea202400e801b00163b74569856915861acc5378a751a963b1c427456980163b74569801d00361b6c333443b803a006c21d8ad30abb1b54333443b911a20d418787f5056220243568a6f14ea29ec5398d4b1962347c429884f00460e8c38987310e3a28a42bc87d30d92252c5064181803a006c36a866480c32aec002803715d6202452f83a900c2285c0c08adf11a20aa443289ff0b82176441f8acf112e16547e685eb14e629f468f862710e6185c1e68c428303297c1d4830f0fea202444a836d102e29cc6f28181159e27fc2f58f0f14d5100e2f5883f10e60fde2dc83cd02060dea0c0ca5f11a6291a030cabb061e1fd401b8aeb06a60fdc005806106da3822030c353000a0ea455d830f0562013400c801714e6326c03080f70302100c2208568880700141d48abb006e2bac404804d002e006c10b81c705da0f342b443f7800a0ea400b801b055211fc20182170d920fdc0f6440391a2383a030ca73193600dc575800507522aec18782b1101202bc17783cd06f605840654005957600dc55e806114be100c528843b000a2aba044ca5114461fd4575800b112a0222296c01d002e1a442788e1e88730d4c23f40058d72288c18787f515d621041f282b91012006400b8443159e225c002835308720bbc05780fd0b0620646fa8ac688732bac567889710823ae454c843888871684249443b94a22bac1f282b910120c6c56380b913fe0bbc2fb89a5130a3c3a21ccf411e45100e0308a5f006e2bac55d86b9144612645678403061a089c5354403955e169c0a54227957a0f9415c85ef0539052e00c801706ae040407e81810195036631f86f481870d5c08c4061957a00dc55d80d901862adc030843915c5018655d803701862adc5758673111a1fc442083e5057220245548aa30296206453a8a731b06352c4d68d1f1936331c7918d7d05de0bb4768815300ce25f4446884105720f943f88c0d1012006400d82df05c20d1c1c18a0710a20dbc0e580610455052e404801d0032006c0a58a73102e1a4416f8347140e199c3578ad2829721041f282b91012347c64d8f2305de15c453540c38c162bac42083e5057220245548aa3001a1fe41c8815f044e2944446840301860b344c889951a3e) (q (ReplayFast.packedGroup 6 0x23ba019cac715760ac4407800515820c2404a8acf0b0e22c43fa881914e6326c17780bd05da15c453f890114f6278453a8d8f006e2aa455182cd006610b20fccabb158e203c04a8acf006e2abc158800515820c245548aa3079e0e141f485830b4e16945288ac30fea22c440c84f114ea29ec5398a7f02ee05c46c789e11936240451082cd1c920bbc216808f03e200ce0fc8eaf014624a44978919121600cc29b43e9958e0254567826f14a21fd42c383e884df025401b8aaf000a013400c801702be22d413780f901963c6c0b3888487d30014161804f009a0d941e08ac1070a2aec1e78ac7101e02545678037155e0c2400c8017116220642788a7302d6326c0e580f881c700145608abb061210bc1f4838301c5025604a8a6a8ba31e742e845e5803a006c2fe45cd92ca077a0a5c00515822aec02683cd079e22144418a050c0618140a5440b809a180c3028f3500f627fc421884714522814117840b070116661cd83db05620c2454c8a9f132a3ae448082cb05da07c42c8c39b112610b22b8c80f05620c241ec80bf05dd07e614481c7002e006c34881f904322aca278cd671b0210ba1f4c309079e38e20e5cabb101e0ac40028ac1061202bc065816105de059c1e780e386f62812069c01d002e1b842784095806e2abc2d0844314be27fc41c8037155e15c411285c1000a2b041cd87f91576203c1588309003a006c04a8ae303960b2c0698359140e06c4569895d0cd2199c36886bf1586387c38988230016283442b88a905362a141f4875701c639ec57545738bce22022b8c019002e0a2e07e810102b6032a0e5c01d003626444ca8e171516214c42b888b11521c4c56f86691b2e2b4c06dc6371419034e0028ac115760c24158809515c600dc55780d3111622a4416882915be0d643688a0703622b4a069c00515822aec18482b1012a2b8c1cd87f9006e2abc6a48a8b15223ae44c0890101a62b4c0d8863715662b5c1ac86cd105d034e55d82b1000a2b04184801d0036199c36886bf0db2002c5068a070536074c21a80db05e102561cd87f9003a006c45284d5151626546c189810596205c348864d1c3900de01b8a51158e163c55d81cb159e0a2c2e0800515820c24158803714a2200c2b98a5f158e02e41cd85710fea2aa4551800d127629d45398d8f1936379403282cb05de027c1788195044a15f4746859d01a62b0c04a88ea8ae700145608abb061200dc52881cb159e0a2c2e082b1100615c42b983830fea219446788b900162bac1b683db1c1215e65398c9b08760bba2b9c7f510060ac45548aa3001a08942c1859d158e24ec56180b914ea29cc6c78c9b1bca019416582ef013e0bc42be80951d1a065447580d28ae30b0c560804f009a222c4578899114a2b7c5758a5f10ca0f042658af100f610342b9428b93fe00dc528828b0a4b163c535428b800a2b0455d828b07b62bac1e78a05079a072c567803714a2033416185250326297c45288391a92353466b452583962b3c1618005009e013430186051e6a01ec1bd838107960a0c1f3c8b911050a2e55d803714a2200c158800515820c241f38ac70b1e0a2a1f3c5e707ce2bac230c5f714d50f9e0e58acf157600dc5288803019a0b0c0028ac10326297c4528839087621fa0c9c04f009a176424988b910ca22041e08193110a18c4205840d0a4a01ea0e5cabb000a2b0401b8a510b2a200c458893b14e637944ff8ac7018717a478740379576001456081cb07b62bac55d80051582072c1ec83d70186297c1cd87f9006e2b3c45581790612057c2c185a3158e2b0c1f38a1d15163614671861d0c2e20dc2a185e7145237dc56f43f78bda1c8a1f3c0b9101e0ac45548aa3001a265475c8de900ca0b2c1788095032a23ac7e98c85090a3cda0e5c0051582030c52f839b006e2b3c455817915760ac4184842f138a3ae41c78ac68187030c535414b9e6a01ec1418380818700145608037159e05e455d82b10612013c026880f0b1202e44ff85e91c2a15ec5758a011bd222d40fa8a1d05de0f341e78885110628142988f350c0e0e0403a82330f0e1c1c005886111663a3a01bc4990b3e00145608a5f009e013416183cb15762b1c05c880f019a08942e089ff107200dc43f83cd079e0f6c5028aeb06f622fc79a8884806f0014560888b115220b44148adf0dbe0d6a01ac82d10521b641ad4005806a2b8c0618a5f093200140618a5f075200d457188cd10ca170400d8e85144600dc5758abb159e0f9c0a58a17158e16240e543e7959e29ac2c183a9119a21942e0801b1d0a288c0e582f58b4e2aba0e5c5ef0562202418680b913fe20fc2bd89f9140207d417789eb07ed030e00d8005006a2b8c7428a23157600dc5758809109220d43fc80c3159e22440af85830b4e2b1c50b80b90bde15ec4ff8d8513f237a46a589eb1532214c1c1840282ff013402885e482bf013402885e50449030e3fc88350562202420f8aa3001a182c0af859f018623641128a170b8227fc4168829158e17dc1aa80b9140e0bd4561858d00623a344fc8a011b1e27ac4f6894303ea3b2c2dc85b501d203ac2bc82f108c202440bf81cb1e150bd600d895d15a61b7436583c4849f074c2448eb681c7007400d8de5163e3c5456b40c58b5a030a052c3570b5e030c030800b06ce00041f3406191ae1b7441840438dbe) (ReplayFast.packedGroup 6 0xf3c502888315e222142328787046605941c040d994d600cc2188223141a2aec4068003156e006400d82df069e281c0e9843b06a2285c05c82f3133e352c3078eb9138a26944a082e1070600cc2c18005158205e4215842f01d622ac1028a5f053a179c6fb89e315b61d8406c460f80062adc00c801b05be0d4450b834f140e0b841c180330b0610ec0028ac115761fac3f082b903f62814513835d0b52297c5678d851156214a111c033044610c62cf8ace84472aec21d80330b06006400d8003156e0b7c413878b158e0d4450b80b9104a088c21889c505c20e0c0028ac102f210bc4558a5f075e21dc55e85e705720a72218c80f1d7237a43464223879a3542019c0331576203c535403380062adc0028ac11576088c15c8a0506ba297c01988a91126222c4558adf15d62b3c57882771102221420684648067000c55b8abb04460ae4502835d14be10c4019435d8032006c1d782e08067088c3f087eb0876000c55b8abb0032006c424815f05be0b84563838310a62a2c5488eb91b0624041ae8ae304de0d440198603942e02e4179452f8c0601ea111c003156e00145608abb0032006c11183cf140a14bc17083af02bd18361c188530b9b20e44ff452f800a2b0455d822307b62bac297888b1172230c52f800b058a09bc528843b06ba29d46a58003156e006400d82e107061fc421888588a5f088c55d800515820f6c0a58aea899b20dc266426f9576001456083db15d622fc0a542238876000c55b800515822aec027804d0032006c137888b05be0b842978ae3069e281c1118a5f078e22ac4548893159e2b7c5758d970a7a14b45788a0d15a618dc37a8761198609de30182768447006400d8003156e10ec13782df0a5e2b8c1a88a1705c20e0c0028ac115761734567889f11662bac56f8d65158e088c2f3829c8b9b14bc2cdc49915c514be21d826f000a2b0445888a50a5e2b3a21dc003156e0c1c790426f80062adc0028ac10032006c13789a31d7207d465889c514fe0d7457182df05c20d3c1a88383140e285c217842d053605e456f8acf006623542968d97141a14f45698637087514f600e801b09231b44333443b8cfa108e6cb8a0d158e122441486dd144d0d760018ab7003a006400d82e106ba1fc43f98a5f15a6089442f866886bb006400d8003156e0b7c40c881709222acc1a682f98a4a285a137cabb05de0bb413789c51b060d745288003156e2aec00e801900360b7c2118a5f08762abc1a68a070922205c3ee87f30d6e2b4c51382f90ccd1246357809915a510ee21d8aba884700145608abb0fe2335c40b836d15be1a440018ab70032006c16f801d0cce2b4c35786ad1566289c1a680d31c9d0d7655d82ef00062adc00c801b05be0d4407142f59192365a137cabb05de02bc0018ab7000a2b0400c801700360b841c1842f02d603e4071c43b142d02563f8852e8067000c55b800515822aec00c801b05be0b841a78383140e10b40e9829b15ae2b7c46a8d96800700145608abb012a2b3c0018aeb113e0f6c01982f504de2a7c48080e284df2aec56380051582000c575809504de2b3a17acac7012a2b3c0018aeb000a2b0455d8eb9153209be6f88037907e27fa019c03704de00ca01bc03705e900ce561800515822aec0018aeb07b600ca137c0370b4a2aba0e5c29b0a861efa001c003006e2abc2d3826e80072aec563880f012a2b3c01b8aaf000a2b041848019002e29443fa85871162206453e8627000608942e081cb01f205ac0eac1f90c2d072e0018225000a2b0404a8acf14a222c455d8ac7101e161c3fa8309103229cc64d8a7f1202038c1e682c3009e013478d81cb0796217444240e395762b1c4078095006e2abc158800515820c240268019002e0bbc05780e301f1028e1cb82cb007f08f42164003957600145608ac7101e02545678a510b0e22c43fa8309103229cc64d85711bca00dc55782b115522a8c2d28ac300660f5c0ea803f000602f4178857b0afa17b424485cd1ae900fe2c388b10fea206453f890114fa189c5398de514ea363c5548aa31fb22aa4551892b01460fdc734803e814705dc21180a3059900fe4958aa9001a00fc05182cd072e23b429e89ff0bd2186a01fc03f07320b3421a81290b360a7a0eac00515822aec01983d7158e203c04a8acf14a2161c45887f5061220645398c9b0ae229f43138de5006e2abc1618aa91546006400b81ef06ba07547e98c85090a0fdc248857e83ab0b0c00281ef06ba00cc1e68abb158e203c04a8acf14a2161c56088b10fea0c2440c8a7d0c4e29d46c782b1125618340ea8399059a07e4470460d95762b1c4078095159e29442c38005158222c43fa83090bfb2064240ca731bca0fa62bd81f98bd227fa0eacabb158e203c04a8acf0b0e001456088b10fea0c2440c8a751b1e07e45028037155e0ac40268019002e02bc05e80f7014606440ac82cd07060dea019cabb158e203c04a8acf14a2161c0028ac111621fd4184881914fe24045398c9b006e2abc15882c3009a006400b82ef015e075401981ef06ba03dc071c16b032205740ac80e283ab22c42c387f5073205dc2784033958e2aec158880f000a2b041848095159e161c45887f5103229cc64d82ef017a0bb42b88a7d0c4e37945548aa3001a00cc1cb89ff0bd2319c2bb88ed122212142408c8503aa))) (q (ReplayFast.packedGroup 6 0xe6c1cb8399070a297c4b68adb0c7e0384005836d0ec600cc33d40e18e8e0602019ca0d15b618fc5028d1f01c205f40cf80331c2d05f60f7800305c605f44b181dc81c32b6c001804f04c209c4119806901c22baa0becaa9001a25dc476819b00661c12002c01d00363b1c00240d984e203620a5caa91546003448888ef056e27b2071c19f032a0b2a06cc2650859001640c8a7b19623bbc53a891b1b1e035c50681ef00060b8c5548017001a006c002800b06da088c52f896d15b600cc3b1863f03421ee438087030cf60a241498299033a071c0ee821712ca13741a0833512f2244450b8a230cde066a06bc01d00363a62019c84313fd00160c087370e8e2b6c0be8a5e80072aac00c801b157600145608003156e10ec019858301b2294440180e315be035c56982e10706052c55981810e2628f439b8a5f15b61fc4452817d906e3b4a0a5c29d141a000c55b80190036035c56982e10706052c55d80d914a2200c0198583087600145608aa91546003404c823d0fba29ec5398a7f1962326c480842d085e0a5414781d305da1fb417987e10cfa19ec0a2842b02fa146409284ef194d0a7606b8ad301c62b7c00e801b0d7a199a11ec0d914a2035c56980e315be0014560801d0036229452f81778e8e19a206bc0d914a2001456080d7114a22c452f8acf0a2a2aec0018ab701b229440028ac101ae229452f835d157a0ae43f9814b100600cc2c1843b02ee2b0c3568579103505de06c800514a22b044588acf0b3a00ca06bc0d914a21fcc0718adf02962aec40180330b0610ec0018ab7000a2b0400b801b103229cc53f8c9b12020a74216828901ae289c563823d0dc205dc10f81c7069a180a11ec0d7144e03640198003156e001400c801b0b4a3b5a0bbc01700361b8410c40d788760014560814b1576036452888030fe600cc2c1881914fe240414e842d14ea28bc07186ad01ae05f4132823d02ee11ac32b8653032a07c431b81df053e25944c6423d81b229443f9829d01ae05f40e386ad08760014560814b1576200c0198583103229fc480842d051229d451780e315be005c00d823d052a333c5598ad70d9208620bbc43b000a2b040a58abb01b2294440187f30066160c40c8a7f12020a7421680d702ee05f655d80d914a2200c0198583087620645398c9b0296000c55b82ed1c921fac5028ed302f9035e06c8a510d5a0014560843b02962aec40187f30066160c40c8a7f12020a74217842d14e6326c53d89e114ea28bc0018aa91546003412080d7024a13bc488890d12be119417982ed028a1fb415e82bb11de119c32c81b503fa0a3c25984af0a162462232c0d709de10ec0028ac102962aec06c8a5110061fcc0198583103229fc480829d085a09040bbc42f0d5a05da218c50b0a91035e21d80051582052c55d80d914a2200c3f980330b06206453f8901053a10b412086ad085e29cc64d8a7b13c2000c55b8019003610ac218846b09d21cc42598a5f03ee0d7455982df157a0d3415c8a1701ae0bba218c0d914a21fcc14e842b0d5a0014560843b02962aec40180330b06206453f8901085e10b40bbca7b13c205da215cabb01b2294440180330b0610ec40c8a73193629d46a5814b00062adc1768e490fd62814429817d86ba297a0bbcaa9001a05dc476898b0032006c0018ab705be038c06c8033000a2b04132829f03de0d842d0817d02e22b3a0bbc033000a2b040bb8173159e1684557417d8032006c0018ab705be038c06c80330b0600145548aa3001a2434476891912a6262c14f81ef03ee0d84066817d0a6e2b1a14ec00304df2adc00c801b040d038e06c8a51000a2b0455d80330b06038c52f87f1115e200c21d8003156e006400d82e1058a0e0c11140e381b229440028ac1115e052c55d88030066160c21d8003156e006400d835d06da0b7c1708abd0fba0e0c15c8a7314fe326c48082ef085a0a6c559834d01c5052e0018ab70032006c103814a844f007400d846e8297089c56f80d914a200145608abb0066160c0018ab7079e28141ae8a5f19ae29d46a588a50fe20f6c575826f15b620dc4298d851186052a137c22715be00145608abb07b62bac1e687871106230c55d800515820f3c5028003156e0d7406c8a510066160c52f8cd714ea352c45287f10032006c1708d850c19089e06c8a51000a2b0455d80330b06000c55b83cf140a0d7452f88a50fe2200c21d82c5044717347694165858a216206cc0330b0610ec0018ab7000a2b0455d801900360b7c170834f06a220941c18a07142e0364005829b02ca0f341e783db04de28145758acf06ba05e44598a5f110a10d46c285e71de627220b2ca6b000a2b040018ab70032006c16f834f140e0364005829b06a2285c170838308762aec40780b902ca0bbc75c89c5085610b40bc88a9159e126452f4165800a2b040018ab70032006c16f834f140e0364005829b05c20e0c019882708762aec00e87eb0fc20ae4502835d14be22a421689c31a9621443938e1c81b3000c55b801900360b7c1a88a1705c210ec55d80d915d6059452f83af158e089c102c499159d05965358165006617bc2184165906a0014560889315760f6c0018ab70032006c16f8351142e0b841c18033087637b454f8901085e05e421840d98066006400d8003156e0b7c412800515822aec02780d9079a) (q (ReplayFast.packedGroup 6 0x1a3a089c033070203a400e801b01822b5c33487130cce1b0456186bd001625b41178a5f0fe2025457588890bce09dc5678d8505ca3b9204ac7f101d2007400d86690e260014503819d0132035c5438a6e806703a400e801b01822b5c33487130cce1af40028a07033a02640cf803311122bac3fe80d7012a29d453d8d4b1dde044c0a5896d14be1fc4428414b8e26002c027805115b61d6c3b283a90f720a6c5604113809a044a076c545158100ce00c801b05c2288c3fa80e9003a030456b86690e26199c35e800b000a281c0ce80990c96013c0cf888915d61ff406b805b1c12281453a8a7b14e60de46a58eef1a3e214452f896d0bca08cc3dc87b704c20a6c01940e981822b5c00d801d0cce1b0456186bd001619a40018005140e067404c8811009e00641c182e114461fd40a58a2912da297c1cd839114d228141fa837906f608bc38382ad01da067c4448aeb11ba382468b80e8833f013479a40e9800a281c04c819d0006030456b801b003a199c35e800b0d822b0c00c838305c2288c334814b145225b452f839b14d20e4450283f506f60de4383804f045e0ab407683a30fea182c4638aeb0ffa035c7048a7314fa347c4a0819f142e165c074419f867a062c22540e9800629a450283f505c62aa45518a170062066c18281c7041e083414882c71c3603a41ba814512a226ec48c83ef1af9066e0b080c881db1fd41c18003009a1144441844d02b22bac19e818f1c12285c53d8a7d0b2e25bc4a080ec8297006400d838305c2288c389800b0006067402780510dde1d6c35b87dd14f629cc53e8eef12de347c4a0814b14d2066c3dc87b70512150c56788d313fe210c07683cd07fe331457540ed8706000c37f8451142e05ac01880ed01d60b1c0578db70419066e00187610eca2bac1ff88bb1105052e001829b070a39843dc8a05159e1d843b28aeb08120f9a060c01d00363b1c0028a07013206743ff809514fe240453d8eef14ea352c0608ac10296002c14d800305c62aa4551819b0f7210d421687630ed61db43b781471452244c4b689bd14be0fcc3f8883b10a102563ee88170b060254712419b81822b040028a070296002c14d87ff033a026400c801b07060b8451187f50736173c52f8a7b12da3bbc0cd414b81822b043ff8005140e067404c801d0032006c33482270e261d1c56d8a5f0fe220dc40b8a751a962144114838305c22ada0a0c3831582000c027804d079a10242078411085e0f1c03d817909962b3a060c005140e02643ff819d047a288c3fa881714f632c40cf81cd02822b7c0608a751236352c00e801b0cd2199c11387130e8e1b4c56d8a5f158618fc41b884f1da619e438083a10746120c270814a833f050456f8003003a006c3b086690cce089c3e58adb0eea067c57540c19556006400d8583158e38942c580c1144d05060a0827104463892138c36d02821ffc0028a07033a08f451187f50b9e29ec6588a751a96026400e801b04e219e431f866914521c4c4b68a5f086e213a138c1410ffe0014503819d047a288c3fa8099003a006c215847d0b06007400b853304e10db60a085830ffe0014503819d047a288c3fa85cf14f632c404c801d002e1fa41b684650cf214cc23e8271894607de25f8a2682831ffc0028a07033a08f451187f50b9e29ec6588099000609c43f480d715d60ffc1b686790cf6071c17e8305067a285c0578005140e074404c87ff033a1fd42e78a7b1962073453e89411dde2aa4551801d001a006c33487130f7207dc0748ac7019202740a0436d8006035c57583ff0ec2220c45d85cd14bd09c63ff8005140e067411e8a230fea173c53a8d4b003a006c1b68763044628a44b6866914be1c4c138436d88de0db40028a0701321ffc0ce823d14461fd42e78a7b1962073400183ff1dde29d400e801b0cd21c4c3dc829109ba297c4b68adb0c7e12ca26ec7f50b6511be1b68005140e02643ff819d047a288c3fa85cf14f632c40e6800307fe3bbc53a8d4b009a281423787b905120a44259863f145225b452f884f1da636141c188c708a20dec0c181108967000c5548aa3001a19e433d89ed038e0adc17e8305067a2b1c064814182820782237c713058a297c45d8eac88cb1ffc0028a07033a08f451187f50132007400d842a88770e0c1d48a2115790db63ff8005140e067411e8a230fea173c5398d1f14f63bbc3d4841f0132007400d8aeb0ed6016c1b6803308573b1c0d0436d800a281c04c801d00360a4414ecec70f7108f6001801900360ccc16f419d860e0c9432440d7907a20d4514896d14bd00ce00182e315522a8c662850d10de05546eb4005803a006c06b8a0d00661ffc51187f5000a29a40c0823d00160db440a8a7514f6352c7778cb11a021b6c5618ac709123744514896d0cd2297c38980030676005c00d819d042e071c33f867d04461fa4138cd85109d08f6001833b0daa11fa111c0030ec21dac57588c7033f0ffc441419d80060a2410987b91c521dac1ff8aea83372b6c3b187b88303160c5638e250b1e15a455740058066288c3fa80d7141a1ffc0018321000a06041a082f88303007400d855d0066288c20f87f501ae28343ff8321000a111436d817d958603862c58a6a8067000c00c801b066a0b7a002c0d7141a006400d881914ea29ec539891b196200141c182e11446) (ReplayFast.packedGroup 6 0x359c2218a7514be27fc6a5832286eb297c4ff832390721352071c39b01c50756183832314a23c8451181d506422b020eac37503aa28321f7ce7f144d0dd6183832314a23c8451183251566083c1938aaf06ea001456987f30006005c00d8e5b03ca0ffc10d82630d2238120eac32314a20c1c7908a23064e2abc1928ab3000a2b4c00b801b0d2a18dc72f87ff14f629f4658862703aa16941f78ac3158e0aa424489ab042d07561918a51060e3c84511832515660c9c5578375159e006400b8101044a05ac56385c103a90fbe52887ff000a2b4c31b86950cda005c00d85a515861b9456384891356086a1bac5a10ad10c8e18380031e42288c1628a1706460c7c5598a69010e010c506800b05ca357c1b6c00515a61a4c563880b0c6e0b140018acf058e168c561848913fe17a440f85770ed627f45758cb101190b960028ad3119a230452f800115d50b1e0018d05119a057a162c003009a006400b8f7f0b4e040407e822502b618ac0af88cd0321098e575800307ea2af44208263159d067e2e8819e853b230441542858a6201ea13dc8cd1055025645e809484e3179c44240878006005c00d86cd010d098e00183cd07fe2bac113cda114d5083e00187ff0ffa2b5c57583ff1cb505de2d581188067051c0a48872800b00cc528800502ee297c4508adf114a29a4001888d15d60ffc445801d003619a433382058f86220a0bbc03314a2001400e801b018205dc56f40d7881e104403d40c19116000c4578895115a29a45758acf11f20ffc13b860511060a1c17e8305067a0322019c005000614f4005803301820cfc06b4167831a18ca060c53d0016083c019896d000a030406bcac111660812060c00b0006222c24c8acf11362bac47c83ff11060bf414385310f4100ce29e800b041e000c0028a5f1a0222a444788a70db229a45758acf067e13e41ff82fd05fe07ac03a80c8800b007400d800515c600cc0608adf0e8e19aa060c00515c6083c506803312da2b6c00e801b0f521d8c06086650e26059c41588cd1582111406b8a0682cf006c00e80c10cca1c4c019896d15b60014571820f141a1d8c0018343067e281c56080d78d3e0a6c06b87b881830014571820f006625b456d8a0d0ec6000c00e801b0d221b6450380c1067e2b0414d80d7053903060028ae3041e030436c82230dae2b0c5038691006625b456d8a0d0ec6000c1808167044e2b3c2a18263119a2b0414d80d70f7d098e0018f7f02ce0322117c8050011089e465882d0b5a032206bc00515c603a4511831d041e03041e6803312da2b6c50687630006295c5318d1f12022a9c502840915d6035c402887084470a140f5420f803a006c78a40c1803a006c0608666833b160c0ce80310403168c513419d81d605e410240c1806625b456d8a0d0c7e03043d4800515c6000c02886910db21b5c5038ac3033a07ac17e8305104e0d1450b8031019201dc0b4815b0ab23a945638acf0b1212242a1820104c506765608ac30d22000c03a819d05fa0c141a280c8833b01d40748a23063a0a6c00181c7050e088c0ce8345142e00c4107896919a239644418aea833b000c0ce82fe84471d8c46588b5159e2bac2a18e5914721efa0cec0031efe0322060c03300060014571833f119a0bf417f8e79105a20ac35f81eb00ea09ec229809981e20322019c00515c603a45118003009e0074028801b14be1fe40198aeb01ae02640058d01058a1a4436c86bf140e2834402876b00b606745028a69067e0fd417e81eb00f20a1c13f866901821d6a04cc0050a7a2b8a019c00515c6007400d803309222b7a019c099079a00ca04cc00515c61ea400e801b013219a20cfc28703d506763fc829b07361d5a074c0030032006c19c82de8133340435f80990006013c028875b01d20bf41828345104603b678f888481d301440f58079050e09fc060c4d90e21026600183431cf21b6404ac8c1088900ce52f82c50f5200145718003009e013400c801b07fe102456083c7157a0b8441d8a2304522a44480892315660d0c36c8444800b000c00e801b000a281c0ce80c115ae199c35e866900161c4c0748033079a026452f87f1012a2bac1ff840915822af414d883b085a21446a589c2813300cc1e680e901822b5c00d801d0cce1b0456186bd00160014503819d0132000c35b87dd14fe24040768aeb07fe27a456040ed800a281c0ce809901822b5c00d801d0cce1b0456186b70fba29cc68f896d15b600cc1e686bd0016035c3b28cc48067007400d80c115ae19a438986670d822b0c35e800b000600145038099009e014401987610d020bf418280ed14be1d6c04a81138f2a2baa076c0af033a000c35b87dd14f629f477789410f721edc14d85330a8629a4567833d11a6285c01880eb02d6176478f86308067007400d80c115ae19a433386c10d7a013c0288033022603b41188a5f0eb602543888aeb11122c0c26c40ed81822b5c00d801d0cce1b040898033157a19a43898ac30d7a002c0028a07033a02644088019109225b435b8adb0fba29ec5398eef1a3e067c57587fd011203b416f419f9112220c13b88bb159e12f456040ed8016000c57580890eca0ccc076414b80061a3c182847d015e2b1c400857c8227000c03c81e7029500ce019801d0036030456b86670d82013c1c08113046601e413f814b892e)))) (q (q (ReplayFast.packedGroup 6 0x21c0218a0d06da002a04ccd6f0005023e5618101011e2b8c678810104f6297c0018f211446001456987fb01e2281c0ea800b19aa28146d383f5009e037456b82fd03ce0ab404c88c115d620d446c8acf02ae02bc39381b11b0a251c42787e515161a146f4847d0afa2b1a0abc761000a2b4c0788a070d62000c17f82fd02ae2bac04c88cd11b2297c56787271d7e29aa04cc83108a6056c04c41579182067c0ad845281e3021c0218a0d00160376172882a811f2b0c0ea800515a6000c00b801b011e2acc10d81e5038e283468c848914d5023e00c801b011e0b7c55b408f958603c40ea800515a61ab43ee8a731bca347c53d89e112de29d46c78d4b145e1fcc08081b1056a047423580dd199e195456b87e90c72023c514802308b61ce452f40dd800a2b4c0d882c303de2b0c35680030e26055c56d871d14be23442338ad701ba0bfc17e81c703ce08241448f0108a6056c03d40dd8586001456987f300060fd41fd83fd07fe2af403d8aeb0f1a1ff41c680dc88cf001456980030ffe119c0e382fd079a0ffc575877500d1119e356846682af00145698ac303de1ab4001845b141a1ffc0ab82fd038e119e68c84a10419055e0028ad30fe6204400183f507f60ff41ff8abd00f6055c3c488db0719116e3c28f290d0e071c10482891bb5023e0028ad30fe62aa4551800d0fca1fb431e86370c72324c1678ad71452049c794890d08fa23a4047857d14d504760028ad303623d9c32c8fd10e2618e456b8a290f0a3ca4343847d038e12b4104853305121f52078c1ef03aa001456986ad0fba29d44f58d8f145e1fcc080800b1e42288c0d8881d01e21c4c39487270e56047415ac4670c76196208ec9ff14be288c0028ad30fe62a8c006845b09220b3c16487eb056e0ad408e812b0b7216f447785131ee11246001804d024e02845108aaf140a0a9c0888a6c88b7297c51188111552003448688f5136e101c64983830112218c3fe88bb15d5101e551800d056e0ad4474408994be107c1c183a510c622ec04440f1800a2b4c356800b0fe607543ee8a75145e3c8451181b103de29cc6f28a7b12de3bbc6c78d4b02022aa40068657199e1954233846b15ae1fa43f287ed0c7a324c167812701e2297c4ff8ac7080e243411f821109521f02203c00515a606c46c78a2f0caa1fb4167863d0fca2a8c006845b11d22b3c2f48fc881e3049c1c18f211446002c0028ad300062aa4551804f001a0e440118edd140a24342e083f51b4e23a411282fd013a079c55782ad01e2112a03cc003009e01e4291851f11121c34204823081af035c00144058006101c202807a88df17dc2bd438d8a9e1f42138c0030812220c17e8885050e09da102c04d0032005c1c6416582f22a8c0068f0908660e5c1498b2682032b047908a2302020b145638a1702ca2bac10283f1159e05e42f782711192297c6c286171de214421f8cf211446001456984990b3e297c1f8882e84e3002c560810102ca2bac1628a17158e05e42f789ff04e2185c30d85c10a8608041124271900e000c50e8a191bd2347c2bd8445015e370a102c2c5142e2b1c7908a2303aa20b4415859f0b462b3c56181790bde0814005854304e2186a102cac7159e17bc0bc869103aa1b145068489040a185c138c271143908160028ad30c6e2b3c2f785c11b0a297c40f88610eea1ce4514416582020b1450b8ac71e42288c56081d5086e2b3c0bc816514be22d4416882b13fe168c2f48ac304e2271450e86170c3617042a1886110ca2b7c0a0820484e31a440028ad31b7a37a458f8ad7010e1b145038ddd001505965678003000a2b4c3fd8849073636140af85a3158609c40b28e2b14e22b7c5028a29117a1e1c732427182f22a3c548862712023c2430b861d079a150c13888bd15bd10de2cf88bf1059040621b860b14a2040450b800515a63c8451187fb15820754554800d158e20046b38a7514e6352c68f846f14be0e6c5388a2909220f34278817308222bac41a85111982111401187311c2110460028ad300061044204840f00f62af413b87991076220453c88c315bd12460028ad314a23c8451187fb03aa2b1c6b38a751a960e6c5388a2914e6379468f8a7b19622004001849115d60bfc17e8f1f038e221444488c30ec218043ca8c770cf62832248cf211446001456988350a22330401185c10e6208942ce8ac313fe120e5548aa3001a11142e5806d07ba0f7c653446f94a200145698f2114461fec0ea8ac71ace29cc6f28d1f100210dc080800313fe119417f80af1e3e0f0e2bd8193078511964ff8003079a111457584110326103c2974445907e17dc439443794a2040450b800515a63c8451187fb15820754001801d002e2b3c0bc8437158e20046b38a7314fa29fc6f286271202111452f89ff0bd23a7c2bb861b0b8211f429982250b620bfc26083cd09e224c41c18a0510ce219420487cb11c911160028ad30ff60754001839b1b8613c221bcacf1e4210ae0ae8a6a87e722dc44243e983aa001456980030fba397c3578ad71cb62aca0aec0af000a2b4c51187fb03aa20042fe41019e42288c5608019002e04042d08acf158e35fc4008a731bca057407b80af07d10c8e2f4857a82bb000c02680f10322057417f4101800a2b4c7908a230ff62b040ea804d0032005c08080fd044a056c56385c10322) (q (ReplayFast.packedGroup 6 0x4044ff416981da2b3c5288ac7008e2b04336803b0032006c066836305c20e0c0bb816d02e605a40028ad3140e1a6431b8ac71cbe29ec6588a731bca33e453f890114ea28bc3f9880b008e2b040ea800315522a8c0068d190afa071c0e880af016632141828c79079a10b414a81f111da11a47e841778032006c01d8047019a0d8c1708383000a2b4c5288e5f14fe24045398de5158e202c56081d5000610bc1e681771a3215f40e380af060905de0768acf158e19b40b4c47d0912289c2ce807e81db2b1c0fc800515a6281c34c8637158e294472f8a7b196229cc6f28cf914fe240453e862712de202c023803b03aa007400c80170aee2c7c2bd847d091a289c05789ff01da2abc2d28225097e03e42e085331df103b60028ad314a21fcc4058a070d322b0431b8aa91546006400680cd02f23a7c05b80b306c6171c2e18c790cf603b41058ca682cf00ec00e80170aee186c23e8533097e209c2604101844a20e42e08d4881db0a540d7820880ff001400e801700fd0296026801d002e131c25f882309363cac03b8166813315540f940958c163612047c38504dd01fe25f84c30aaa1b9a03cc38505662a22023ca6b000a2b4c01d8003067e29443ff86370666288c0ea833b140e13443f981b11cbe29d45398de51b1e0cf450b804715d627fc03c87eb108e1f8c41c82cf070610e203cc00307fe00145698637004227b415b807f0af602dc03c407f80060ffc2f385e9110a231c56740798cda000c5548aa3001a15ec2bb80af03c20c1413081ea808f0014569803b00060cfc5288e5f14e6379468f8a750ffe0ccc51187f3067a285c5548aa3001a147401b887310de09d44ff846f004215dc05b80b303c101162ff8dc080770404001808f008a2bac1ff82ff05fa00ec0238a5107d229cc6f2807900f7220c4428169033d01e64638acf015e2b1c4ff88010645011e00183ff05fa230414e86cb03d60a1c441403b800604040228aeb07fe0bfc047803b15c61b8c04a8eab01d900ee0028ad30202000c0228aeb07fe396c506808f00b6002c349863705fa071c17f803b1092075410783e91a3229ec23e8cb1008e19ea02dc6e108fd011e3b080050006078c027801d002e01443d487630ebe28a4444816900f601e425f85a51e3d01160028ad300761fdc047810103aa01140238a510ffa206453d8cb101321b8436783c4808f0014569808700860f12000c0010015011601d800515a6023c023800b00022b5c0228b1b15c50116503800515a6011c00586ab00761c9c41a87f7011e12740ea8aa90032003400d87fd0fba3b747698a75070604ac5178d4b05b2288c01180b109a23d9c022863b13aa11b2023ca07007607540028ad300b6265c53d807f008e2af203fc08f0202000c1fa83e90425016e3d4800515a600ec3fb808f0202107c0ea800300fe029452887fd00b620645028a7514e60fd413f8d4b1a3e0bf451181c704f605dc567407f92de1ea401d808f0202107c0ea800515a6000c1318a0507ea369c17e81c700fe294435783e914ea29cc6a58d1f04fe288c0d8827b04122b3c14488db0192060c229427f8032006c1d382d884f7001456986af12de28cc41a87f7155200340d880b100463b3c1048915131e0a841348267198d098e047810100b6084e571807f8b46018202dc03b000a2b4c3fb81d50ffa206453a8d8f008f2cac324403b811e04040ea800515a6005c52f86b914461fec1428aeb00b609ec52887fd103229ec5398cb11a3e37941318a1704262af404c8a0700fe0024023859d007502660028ad30006005c00d821b08fe07940e380990015084e080805b04f629440028ad30d72288c3fd81d5050a2bac3fe881914e6347c6f2826314f632c4001804f07ea369c53683a906f20bf40b0827f038e0a9c721844f08962344156800b03ca026672e8a0c80b704041428aeb000a2b4c35c8a230ff6023c001809915c61b7436586e3119a2834503882d100a16bc02d80f1140a01d46d340998d2204041428aeb000a2b4c35c8a230ff6023c0ea80030fba29cc68f8de504c61ff4109809905ca0f341fa8abd0012210437086cf00162a04506409982020a14575800307fa0262142c00307fe23e4142816905fd084e08088d303aa1a443ee8a731a3e3794131800515a61ae451187fb00061ff415383fd03060bf4227845307060ea41098abd1336281a153c08f0b3a1ff4080808f00060bec15388d300060fec03d854b00790bee00185e705ca0f341fa838710e50b9600182a781920bfa131c08f0202000c153828502ee098a142c00307fe23e445d82fd11060a1c14242638202000c57587fd04c6026617f80af06da2b1a047c1d5011e1a4404c8a510fba29cc68f810100060b9408c82fb015e0bfc1ff826285f704041728119159e02645288ac710020754047869109021f7208cc5a102310b9604c8a51158e20040ea808f0d221f745398de5000a040400180f105ca02bc78f82fb071a0db4575438d910a222446286810dc90db623789fe85cb0264528880103aa023c34887dd14e6347c080800305fe0f341ff8aeb02af11144ff4099811e04040028ad300063c8451187fb01320b141638ac71042037407880751b4e0bfc55e83ff0d76201c57540758006013c06482fb00ea056c0f584530d8a0ab2078c00305fa0c041fe80c881bb) (ReplayFast.packedGroup 6 0x4760bc800515a6021c50381b1158e1fec5548aa3001a1b1417a85a3033a2b0c70f80b70062386c08e8537041a0844050846b04ca329a080c0cd011202c452f89ff000a2b4c50e810d15b6040438a871315be038c24c88c9158e2b3c0bc85e9082e185a071c10d01c60e0c1c281691409043654c89c5019a02c452f841f0586000c563817702ba043418283cd1e122b3c24c846510022942086c0cd0162297c20f82c3008e2b5c01d8003009e07940f383630556043456f87390f0a1b1446487d282bb011c56b80cd0162297c563841f000a2b4c3fd82c300a2032478f807709b20574571810d15be1ce43c2870882bb02bc4ff81d51002359c0ae8a73159e37941e141778006011c56b80cd0162297c5638a99143a27fc20f82c300760e0c1c28a0502ee29441b1880103ca060c182819b06f5060e00183cd081211145754177958e27fc01d849902ed040650e80cd011202c452f89ff007604041c18385140a05a424c8ac702ef2b3c2f481790c2e1704112882510c905a606680b114be2a2c4e2841f0586000c0238ad700760014027804d00a229441b181e502d22b3c0bc81770eb2218c47284091b460c140b0811082ef000c0238ad703ca0754027801700361b2410c8289054610cc1198ca282d30014027805101da219c43288cf0eb104060028ad315b618e454c8a8b138a033404480b114be27fc20f82c3008e2b5c01d804f00a204040058759021a29441b18169159e03b45638861100222e457585f71cf905a6001804715ae07944e282c31e120f342158304821b021c24c8a07129a2b3a080ca1d138a033404480b114be27fc0028ad30ff6011c56b81d515522a8c00680e3010e126417a8a07158e2b3c2d181b102f23c2458085e91586387c1338c670c2e00c41fb86550b8e28d448689411faa2462071ca8b138a03340588a5f083e0b0c001804715ae00ec0ea8017003629441b181e50d9208641448435085a05ac0bc83cd159e0c1407688cf1e3e1a1c43087c70c6102c620f82c3008e2b5c01d80b102022a2c07141018076011c56b82c3083e02c40028ad30ff607546c1810115be04340b2ca5102bf359c535410d909200145698087140e053470f85a30a5a057a080cd83008e2b5c0ea800515a604045718087140e1aac0a641018d4e1f72071c5cd045102c6424800515a6000c38987270e3a2b7c514878501621b246d240b18f0a000c02783630d8a3ca434381e705561f546ed84b50aaa057a044c00515a61fec001804715ae00ec0ea8aa915460034534833f0676294450386af03621f7453a8a7b14e628bc6a58d8f13d625bc68f808905920b2c51087e301421fb43f38a050caa196438984ed121a101c15a8a27016229c43938a2915be1e143638687158e071c12480d1041902c65348a5f0752038a044c1d50076000c534833f14a20014569833b140e1abc3ee8a751b1e06c43fd8165059e028404e838303aa00ec0018a69067e29440028ad30676281c35787dd14e6347c53a89eb145e06c43fd82c3155200340588a5f02021c4c044865909da24544dc810d074a2bac7b587fd13d9043638985fa8113297c1c1800515a62a8c00687e50c7a18ec47989b9021a0222080ca5f13fe001456981b114d21fec0018aa9154600347b386550fd21f9431e863b11e623bc4dc8911074a13ac26f85bd0b6a0da42f38ac7088a109a058c1d50076000c19f8a51000a2b4c19d8a070d5e1f7453a89eb1b1e352c51781b10ff6011c56b8aa9154600345958a0507ea040432a87e90c7a18ec0588ca0820300145698b2b140a0e0c389884d0e4e1c744258adf14520dec3c281030e12132408041658706075401d800314d20cfc528800515a60cec50386af0fba29cc68f8a7513d628bc0d887fb155200343f587ed0fce0acc32a8659140a1c4c27683f501c621341d1837b121a040c2038459020316f44ff40e394d2297c43189ff10ce22ec46985c115d6100c56740a5872e06cc1644047800a2b4c001803b014a0d0c5288e5f14e637943ff80e3159e27fc0238ac3158e12242f48576808f29ac4ff803b000602941a08a17008e2b040718acf02f20014569834314a2397c53f890114fa189c5398de50ffe1fcc19a8a2303aa007400b815d064617a405b8e9f0aee186c2e3847d0a66130410a86e10016344c0b240e3800a2b4c001803b014a0d0c5288e5f14e6379453d8cb114ea363c6a587ff0d2a1fcc19a8a23068207bc0238ac10c6e07540768225158e167456184891a3219e413989ff14462b0400182e315522a8c6748b1f0bce17dc2fc8aeb1aea064c4b28a5f01c60772076c5c10bb20dd2052c047158219b401d800515a6000c5548aa3001a281c34c80ed06720d145118a17036227fc0808acf0b3e12641128a5f0b8220e46a48a8b00be05345138727014a155456f410193fe00145698a070076000c0768339144606c41a28a17158e202c34c8047158207545548aa3003a005c00681790bd2040467483230aee2c7c05980b708fa12345138c7902ce168c50e84c31b7a1b74104829b001504064ff8ac70bd2000c01d80ed068a285c0238ac102f20ce45118a07000a2b4c4fc8de9145e287471386170e2617042e2822514be209443040ed81da05a450b40ed81da2b3c0028ad314a2397c53a8d4b008e2b0401d8003066e288c22185a114be))) (q (ReplayFast.packedGroup 6 0x8c56d8639107a134438e872114be110c56789ff1e822b1c375832310e61bcc0a885bf0b6a047c15f402380362bac0028ad3000600ec00c8aaf066e288c1a08a0703620cf4560834514a2075435787dd14ea363c7198a051a96011c56b802305ee10143cb868f0d0e1254293806b0dd9008e0028ad3000600ec00c8aaf066e288c1a08a0703620cf4560834514a2075435787dd14ea363c7198a05008e2b5c00d8aeb14f625bc6a5804d00a2008c1bd811100ee031c26c8305038e082414d8adf0f0a01ae38487130e72330452f402393fe006c575838308c20014569800300760064557834514a20cdc511801b15d61ff41a08a0703aa06c435787dd14ea363c3f982cb0fda134438982c9012627fc41f833d158238cc5398d1f13d62aa4551805110e621bc1ef83dd0ec21c2426484d90b6a16fc28381291e99006e0028ad3000600ec00c8aaf066e288c1a08a0703620cf4560834514a2075435787dd14ea363c7198a05008e2b5c027804d0812006c56f878b1aa2222445b83cb1e6a368a00dc00515a6000c01d8019155e0cdc5118341140e06c419e8ac1068a29440ea86af0fba29d46c78e33140a10245398de514f625bc51787f3008e2b5c14d881d041228a40e387950d1e0c14563888908fa02bc40085e70afd0066001804715ae00ec0ea800515a6008c55b833906660cd45288ac1140e1abc3ee8a7f120202541ae8abd011e006c0bc8acf00d6022457580191172002c14d8715085a28a41e6879511050226035803b0006008c55b83331582006c0b9816d012a0d7455e808f0112075419c8a51000a2b4c19a8a070d5e1f7453f890114e6347c0238aa9154600341ea87fd108235f4662842d04d20a6c64288f711da295438f878080d700ec0018023156e0ccc560801b02da02541ae8abd011e075419c8a51000a2b4c19a8a070d5e1f7453f890114e6347c5548aa3014a2bac1ea87fd108235f4662842d04d235d44b2806a814b00ec0018023156e0ccc560801b02f22b3c04a835d157a023c0ea833914a200145698335140e1abc3ee8a7f120229ec77780191172002c14d8e4b1db610b2035c03b0006008c55b83331582006c0bc8acf012a0d7455e808f03aa0ce4528800515a60cd450386af0fba29fc4808a7b12de3bbc3f9804705c6124c2ce89ff158e2b0c018806b15d60064005829b1c9610b413a897a80d7200442385f700d5006e01d800300462adc1998ac1012a0d7455e808f03aa0ce4528800515a60cd450386af0fba29fc480842f086a0f5414d8aeb15be006604a8023156e006400d82e103aa00ec001833914a200145698335140e1abc3ee8a7f12020ccc0238ad70f16050445b8882812b008c55b80190036081c52f808903aa00ec0018023156e0ce4528800515a60cd450386af0fba29fc4808a7b13c229d46a587f306662b040238ad7155200347288a29014a02c40878b01012a1c9c3988651019a23b456189f300623e1421884ae812b214404a8835022503360238ad7000600ec0118ab7066a0ccc0028ad3009e1c4c3938adf0f0a1b1c22e80cc8163297c01d800300462adc1998ac103aa0ce4528800515a60cd450386af0fba29d46a58e5114521fcc0238ad705120a6c56f8785012a1c4c05880cd144d0256001885110b220d441d809515d62814567840908162222058c04715ae297c01d800300462adc1998ac103aa0ce4528800515a60cd450386af0fba29d46a58e5114520a6c56f8785014a07f453d89e10e261cc432884af08fa1a3c17b87090076000c0118ab706662b040ea833914a200145698335140e1abc3ee8a751a9602245398de51a3e1fcc0288ac713fe136440088390a52214c444848315d502960238ad714be00ec0018023156e0ccc56081d5067229440028ad3066a281c35787dd14ea352c7288a2914e6379453d896f145e1fcc027804d0032006c05287130e4e2b7c3c280b1051203345618031041a071c17083c70e160ddc0a540cd83aa00ec0018023156e0ce4528800515a60cd450386af0fba29f431383331582011c56b86c70faa14cc2aa8acf02f2025430e40b1800a2b4c3578f330412289c0e38dcc8113075401d800300462adc19c8a51000a2b4c19a8a070d5e1f7453a8d4b145e1fcc1998ac1035e022452f8733073a029642887e90ca90226001803b00462adc19a8a0706662b0414a81d5067229440028ad30d5e1f7453f890114f6011c56b835d157a023c20a8b01085a28a456783cd07aa2bac3ca83e6804703340238ad703aa001456987fb011206cc05289c51516008c56080b1072e043452f8adb0c721c840808a5101c639c40054101810e12645038acf052a2c02011c00515a606cc3fd80030076075419f833b14a2281c35787dd14ea29ec6c7896f134228140808a5f00460e843f1410180060fd402683a914da04440b08159060a071c1048289052e133c22840a5807607540028ad30006360c0528a69067e0cec5288a070d5e1f72052cd831bd226546de800515a602240d987fb019a011c56b81d501620e5c0528a5f05961f9c4ff881915c6021c24c8a07158e2b3c14a81790bd20c8c58080d11392084431381671c3d02260028ad30ff603340238ad703aa02240588a5f020224fc48e8dbd11f6360c0b2800515a6021c24c8a07159e047400586ab1bba289c2d186cb06cd) (q (ReplayFast.packedGroup 6 0x1a5450687850d11010e44588a1115e297c6df8a68807b155436384c0807707447cf867a803b02dc2bd814901cd006e46980ba8033000c016802b05620acc53389fb1409005e1ff800d86760c0a002c0b901cd000e0018019001a001400d8aeb003a2944060889915be29a400b833b00b5005e006801b15d6006400e8a51000a225c56780c115be155400b888b007601fc795803c8077006c5758019003a294444b8acf0b3a001200ec01b15d6001400c888b000600745348d0505a616a436e8acf1136002a00ec01b15d6001400c888b113a227c56f8acf0dba16a4414401780362bac00280191116000c00b8ae30d963dec16985a91582227c567401780362bac002800d0032007400b80c1112e2b7c56785550d8e1674263401b801a00644458003003600ec567804314a203044588adf0a1229a2021c03b159e006c00180050032222c02780870d960b4c56088b315be1e2c44180d7081e0aac2a6403b8036001400c888b00762b8c2d48f7a8037003400d859b007700340018019111603040268adf14d223e41ff804680370034001801911162b3c00d8a51018222c401d8adf14d20cf419d88f907fe3c7c44183050f2607aa00dcacf0006006400d800b1166010c19f8a688037001400c888b0dba33ea002c00d14d6006c00c888b000a2b4c0018ac313fe01d4560804d15c612647bf80e9159e288c2f4889f0ff62bac0288a0d0c6e122434b8b1f103e27e44fe87611b1e32c4441808d08120d0c55e8b0f140d014600c8075158200340268ae309322b3c4598adf113e2bac028887700ee148c2ab4077801a006403a8ac1009a2b8c24c8acf113e2bac4598adf0006222c02786c5010e1e2c44187d9081e0aaa03ac00d13fe2b0c535801b0032222c0028ad300061ae451187fb00ea0c1c19f833d0676294450b8a0710021ab466c81b1006229d453d8a731b1e25bc6f2820d038e01dc567843b148d01de535880100360064001889706462bac0578d0680eb003403a8443058a2b3c01d8a5080eb003435c8a23142e01d4528832700ed01d600d80191116000c6af80dd105603c4567807500860bfc56f86c5044501de0028ad3001a1ae451187fb14d627fc561801b0032222c06088010d5a336456f8a7500760a145678aeb0bb2291c41f886107521ce455e8adb05662492026c019001a030456f888b113222c45758acf0996035c1f980478962220a01dc00d003222c444b803a8087003400c88b3113600ee534828515d5003600c8a5f00762b0445288ab15c62b3c2cf800515a6006452f803b15822294571800300860ce45118343140e06c41cd8345142e22ac567889315d622a456f87f711162aa4551800d008e2b0c358805f151608942e089ff1072215c38e8a290f0e104444140478032297c01d8ac111562b3c4528ae311522b7c00e80170131010e00c8a5f00762b044528ae311562b3c449843715d500ee52f80191116000c01d8aeb111a22445718d5f159d00ee0018043001600ec571833f1e420132021c047159e000c1ff8a5f14d6006c00c888b000a2b4c11e8a2300862944400804d060e0cec50386af0362336453a8d8f191e28145788277110901360238acf00060ffc00c888b009e013417f82710792113c37f815b0191010e00c888b00060cfc06282d300860bf403a82fe808f000c1ff8a5f0032222c45188a715c62b7c19f804305fa01ec17f403b803222840608a5e80471b7c418401b94d6008c528801b155e0064712844314be22944508a69011e2b7a011c01b155e160c00c888b1e7a000a00dc5830032222c00180770046297c2928ae31abe2b1c4148ac10b1a22a451386dd15bd0066001801900362adc01d8339066e0be4528403b8c92006e00c801b060e00ec5718047058a2aba023cac700762b8c001831f0b1229a46b78ace80770c841928a6903022aca00dc00515a61fec00c8583000608942e0807714be008c4ff88390036213c545803b15c6011c19f83431582281c0a686ab0a5a2b7a023c3f1105900ee00c807714be160c11289ff107217040028ad30ff6006c4278a8b1b0624fc0238ab30076002c76e806b900229aa023c7fb03621abc32a87e5102d00ee011858301a605f200dc019004601dc52f8583000a2b4c3938adf003606c455980d3158600ec0708a5080771b7c66e401b800a2b4c00c807714be1c9c56f801b1452160c112808915d601ac563808f15820e6c01d804714a1023e011800311b6357c528858f155e0cf408c40478032160c112801b145201dc52f808915d601ac0028ad30e4e2b7c01185c1073614440238a8b1566360c0698a6f0d5a2b0a03bc583044a1764011ce25158e01dc0118ae2811317040028ad310921c9c56f8089157a121c64740898f0e000c2048883118605fa03bc5831c4a0b1c571406b900e29aa023c0190b0608940028ad30ff600ec52886af102e29d46a580ed1c4900ee20f80190b0608942e0800515a6000c56389ff0bee008c24c8a5f0e4e144456f8a8b11aa26546f48f3d08460b2450b80d50b01008e2c18003159e162455783450409006e2c18225000a2b4c001871d0e2a297c56f85d9159e2b1c712858915c62abc4648f3c80330014569800315522a8c00681d5007600645578345066e0d045288a23140e1fcc35787dd14ea29cc51789eb1a3e379400d8aeb0ffa) (ReplayFast.packedGroup 6 0x1fac438407d8fe601f20f8c89f0bd6381a0f5c73910c1079e37589fe83bb286430d41d5824a10ba0e4c5f7163d071e2448f0483470d144174101852604020cfc39d0e5e3b4a0cecde51a3e35aa0cdc7270d4e320a0cbc83b071621420c9c39d0859060e1ed8cac83033b64216417f8d3a18fc094417d806e21ba0bbcd1f193621cc3f58cac82d309042164167917221920b2c7f3102a32e432c41618e3a19520adc72702b6194a0aec58b046d056e5198a8d109d02c640680b082af0c2c54441559bca01b2065c0cb01fd053636f83431055052e44a886e82930c0411182fe82830eac1d68058825b23dc52a41298b1a08da08fc12d0221047608c85df01ae034c1d888628233219443083b301a5045e06083bf10c9044e2aa859d0c5900ce4388d7d006609a4642401581560b72009c0150026195a087c02f0d09039632780e4821b31f465c8e46815b02b4088410785620c2417640e58fbe0392080c299194d000e00181c881e3000c48340ed800608ea074c0031ebd039e0018f7281bf000c06f40e380063da2070c00309ed01c6001807080df000c037402b800600aa039c00300e500b6001802c805f000c01740dd8006323206bc0031b5d03560018e2e81a7000c6c640cd800632aa063c003150503160018d2c80b3000c02c40c18006325a05dc003195102c618581a2815f20fc2fb886e814f169407c40a589ea136204ac255055d024e3938cce80b71ad43538a07037a2822028c003005a00ac04a83010006025402d88bb076e01bc0388093083a014442a8866811b0934118408980060222028c095076e0b6c001809500b622ec51588cd14a202341db80711caa010c12d82dd00a228240de8907055a04cc22540938006025402d88bb14562334528808d076e39546e582dd014a219c0218189025e241c04940a5800601bc72a813b02220dfc1268dce812b000c02d88d3162e22ec51588cd14a2222c046800b076e01c4183834706920ccc21f8a07142e299c35a85950fba29cc68f8077140a02541bc886700863bea04ac0031ad201bc034405b800602341db807100b602541a382ad04ae218a04ac05b076e36fc0018e5505b6094c6e74093941201463f9805080b70edc4328003076e016c72a80951ebe023443189070a061d6412d82da80b7000c1db8e55012a3d7c5148093011a002c183834b066629445338863120e016c5048a2b07f2281405288ad0bb22c5a052c84505721fcc31c880318fa02664f68a74812b000c72a80531b9e36fa049c3b7089a11441a5834914a2024c09b88648127000c04683b700de39547af818f10c6241c50487f300a228ac6df8623110902361db88d1011a1d3c431408d91a20edc4328087800639546e7406982620442024c34700910146005889514521d9441e87fd0e26007c4df8aa10c9618e4353875500d239f4662815500a238240d08a7514f61434517891b1dde1954329870119961ee40cb845904da019c642897d11d6333416089ec80ff000c2318533005e00a42c184a703ed01460018a29107a1d9444a8cc5079a1ff4016802b060e0c0c53383e507b6281453483a900a101a600186a7005e00a454c8a9b127e360c7778653102a1edc23184a70b060fba02dc00310be140c0218a29107a1ff472a85e3120e363402c8a090016096c31c87f30d4e1d9444a82db060e382453a8a731236347c6658cc500a228141b589ec8087000c72a8c970086178c02d404380061cf4504807f14a21fcc72a8c97077e1ce40058745005a00bc046804310ca01a45348093010e31fc506808f8f2a1a3a046c0031caa394a043c0031caa325c2f1800314fe24045398c9b14f63bbc53a8a2f0e7a282439c800b00fe294435387f31caa325c1df81170e8a1c4c00f89bf1542010c4328069117229a458b808d14ce200c04781a10f72392c7be853b05260a644868915010e25845498106811b000c016802b1a560c141808a07079a0cdc14d8a0f142d016e0018e55192e0efc03f8a510e7a1d1439c800b10ca01a4534809300862824016802f14561ff463e805b0ec20232049c307065a0b740538a1680b7000c03f8a5114561ff439e87451caa325c39c800b077e21940348a69008629cc68f805b14d501a645d8068811f000c03f8a510e72002c39e8a091caa325c38980031006010c18a8c7d14ea28bc3b083bf0d4e1fcc016802f0d1e283466781a700e902363b5868f141902263b0876b191a2832043c803062a31f453d8eef0d4e1fcc08b801f154206843dc8299164e02fc535407f8006395464b83bf00fe22d42f1886480ff000c015802d19be299c72a8c97077e1ce400587450e7a1c4c0378071005228ac034841b14d20abc44e807f05ba0b6c09d812f038621946b4821d1196281434886cd0dc62c5c4208a0d144e1dac2a18e2080ff0efc1a781c300eb02b41704069877e28ac0348a5106962334432813b05b901a60018a09005a00ac3f986a700d201d46868a6680eb395400d8b17113629cc68f807500f7281403bcdff14d501d61df83b5068e070c170813b025e219421f8d6880d3382418383b48037000c00d405b800639542a28a05075e014439e8745192e055c00183af005a00ac1e683db1ad2299c097830305c20cd40e14051800601c45148efb194601a2027c5ef0c29013645c8860808f000c016802f0d22))))) (q (q (q (ReplayFast.packedGroup 6 0x55e15c839102ad120e4228482894729d403582b913d91026204802b06e9128605f802685d319f41748e1689370764176444d8ec228345358a27089a282224cca050eba29a224ac8411edd096612c8255042d124e2ad84be89230c3c71e44879a42052a234c133026a0b720b8c90d11da24644f9817108d1120e1598e168903154c3eb447f907a3a1a23ec385064210b223dc383124d11561a9818b08a911be001886688d3151c30e429589de194a0eaca7f120229d46a5839f03aa214a0c9c2950325119e12681c285d7190433c41c78b16122417581c688cb0c941978b7883a307442f9446183a624841588cb3058d117631884bb0c5d0df657e837d0381116e535858b144d114e1828a6685030dec1bf828104650df612c837c88a309cc131444d8c6e3652225c00b144e187c51444458172084a221c8a700150dce1cd8ec2802b0e9c00a41f38ed607ca1b8c1d319c10b6e38b87b8801b00ac016800c84db0cd416d42418f7e09043db422b86e60dc4136822a887f228c52f43dd87ba06d2041c7f50106205a141c70905061c3a000ca5f141a000451543a394be2834504800b0e4e0e8a21ec0a701fa0d4c0c8443b83e6299a17fc02b05fd10e625c84b70c5910d6116870e88631b54370847a874b0c641d2413d91322254600413b827604f41704251865a0942215c14105c1109e3d180dc88470acc1c2837085b332e416c441d83a6017220dcf1910a105863fb8160882f0acc6e344158c7e19ea208c06b10163172207c7f10fe63152093c2b1024d10365768c4f0c7e3132205c40b101e2034611440b97a6202c5ed4407860e0c3c1808a6680030004504440583620c7410640c791a614ac063440380d60c9c350881a87fb0aa4364821c84f31fcc71a424b8fae1f4413c824b0daa0aaa1fdc5e90b0e15da082c1051eb10fde457832b13d10fce1cd842e87e300b434543ef87fa0a14199802b06010f764af891086f322c453442518b2a1ad412883dc84a7087410d8253055d0b96016830084a336043ee41378a0623341728451026e0164128837885cb140c12b805902620dea0aec89705c904963ba863f02b900ce1cd8893106a27145458a990b2210bc6608d49048200cc0928ae882cf17640b343e7908a210c5f443c781aa0f1c1f343e98b461b746b243e790c621842f0800287cb1fc445086b503410f7e1a5843687bb22cc14d8a0e87ab219443083c78e9a000a0dcc2870ff606e219cca751a960e4415983391c550efe2ec804c80eb01d41de83bf078d01d617080750ac603c443343cb86f20dfc206811087930ecc1d88058878f01640788f2e878b0f0c06a83b1010d0f0e45b811887770b6c76a82e0876f02b4170411d919e0472123c8cf0bb215b431a855508f505a61238168807f090c01f411d9caa047208cce550231006e72a801a8007395400140f19caa03c2076ce5501d903a672a80e881cf395407340df9caa037a071ce5501c5038672a80e081af395406b41639caa293206ace5501a9034e72a80d2819b395406640c79caa031a062ce550189016672a80588183395406040bb9caa02ea034c37f06f2058c03443a58ffe1a8c0e98c9d102d0e8e31b86950ca50e862f48b1e872f162c69741618c7205821c6c25903890e1e12d82e086ef1fe404e82cc86eb00b4182436d8c5e18cc27e8558828339540a0436b8e961eda11fc7ff1921049e18581d3101a1a6431b87fb036219645168a3719a2326c4b98d3503fa19f417682f10076082416582cf0a32054411f8421024e24646c941179caa045c4304369948226142c285ef163d0d9e0e986a50cf9008e1aa88d700450636099818c86c70aa473b425f8a7e11ac25642218442097a1aec8431f623bb219dcd59050d09f613e821c81631c9c0584011858600420cfc7f1033d0cc63fd833a861b1fec198419b8fee066a0f0c58d03c10106435804085cb0b0c17241838626060a139c80904e50b6637782d8858b0c3416240938d26024a1a4c7fb0e3100460f78010833f22840cf433b863a0eea19cc8410ef50cc64208d4682b71fdc0ad4177901e05da0cdc8a103350bee41d84dc85ef1a8c29041fb8fe23b4a0f0c31103f5009e01381e080830b0c02042e590d60cc2012c02518f10576350815c82ff1d8c0bf42df901637ea0cec8070339060e403818281df1fec07741ff901607fa040c08119ed0b663fb8be685a71fec66a414b8ffa052a163c8090add0b1640789de80f30c7403c406d900e01b2049c7f7012500863fd80208583211c5f542bf8b0a14da15ac7f516b10ab64218db4854f1fdc4ec42a1900e111214ec80708dd0a5e4208f22850f1fec58742859caa320213fc1c10cd109ee1d4886484ef0c24771414f8daa053a139c7f90b3109c62f585c50c2909be3fa8a22842300c4194821084cb179c40f4263906a37c2124c6d904910986055834d05bd09262d3823d86b220ba11dc243047e082211bc2b1046310f4521422591822cda111ceef134d08561d7886684270ac417841958c7a065432a420f8d4e1fcc31c87151c1507960f28300802b0d2400a420b8d6200c419481790536150c30d8a1d143e36f447d8eef04223e143288e60840f13bc274861c840b17c439141fd8c6e19ea0fcc5c513b107de195807c83e70c4440483db0c6e1a640e9867b148632c40fa8a9b0ade) (q (ReplayFast.packedGroup 6 0x19a450684110b0616945038a51034e06fc50b8465115a288c26b87dd143a29d453d8a730c2e05d430a8d8f196237940b78541064e0fec593890d091a075c47444d79b0637a42c383a10fba1344513869b14be0b3c00542e7817a0b9c3d2412d94fa189c30a861714ea27ac0968c850a8235dc4f2893309ae16da023c6a7008e002a2b7c8d11e0510ae64a83a70222047c02a812f1b92136421584670e6e1c222b4c0bd195e159e33f867d0ede3d1a238c71b08e1121e3b58487047d15761a1895a89eb23642d484f48953353c26540ef8ff203bc25445598b123a2c13145578d8a148a27fc0b9101e1624191446d90ca1d1406b42cf8e8e3a82146c1b10d561c9c07740d1856228b451b8c9b12e634d4109820d01a20b3a0bdc8d71b1105d62e38174828b150c566861b028a02040bd895311da1cac14687c0800f24441ee89d3000e11b21ccc8cb0593218c43083b101ad0ade6c789ed00420b2415b88e90732243225ac39b096911d602c80f108e900e62d2802b06a600e46f14327864e0adc04e853a893f218427f863484231aac14d821112d625a46de8a2f1bca296c32b8df3093e1f02285c31103a632fc274448b9196218c43081df8bba000a033c1df12c6259c47580670bda122c2bb4183900e0c7c1ed81831d7200ca09cc167009a04e407841cf919e044a0a3c147028a0bba091c1230f7e142c0e74549805600b42a445538a66269a042c717020224643b482db0f7a1acc042454f810a269a0e7c29b039e16ec2194443962e043c2218a5e86f329441bc8b1685fb01ac31c86a705f915363b489e685fb27b453a84c881930bf40648304891f12342478caf0af5152e35f83f08a93288c6958a06889728a441b802f005a1ea40cd844b19ca28222a3c8ef149d069643281a510c1151601c80a68a7f1b0427d453d86a63c1a29dc7f5059d0e1e2378003070d10fe45d80e686ff10fc58b41a59c820692194c39b01050a1e1438d25069100165338a6b14d22c5c50b80051409093621583ab049a0dfa169c00b140e282450b8a23140a29a419482d28a6f0f6401382028a6b1aac0ad453186de2812297ca0714ce2be4502452d8b4e1092295c5a30dc620a2294c6d719f5149e2448df2862f0ffc6b642318912202c0e98317017208c41b3410f8d8a043a24bc4690b52125a234c8cb1051043e3c5810e870311a40c841ad835a0e02292c22d0e761c2a291c02d005e1a2a290c29b0961147e3668497892e0fc227cc35109f1087e46a86df043d145634f8e8086e729a40058373145111865118a0714d2283453384611451096e12d81c481970d5c0c580ca8a2708b4076870e8a2316b421286e9105113ee333825b0cc10a161ac895a84f70fe4442422f940a28ac1178a0c826f233409b827a80bf017c019427d898a130c27d855a84a7337c1428d5c83c7094c0f1827d0605094e01682528a0b219c28283c88a1f0c2471e42e580560b92286c8bd193d08ce016802b13f6299a096cf790c2a143c0968782835b06b411942eb90161234175450987ae009a133c2670f6a32140a3861a82eb05d430b45078b5e1b8c11e43cf817e02f464340cb8b5a032a002c17906260f3c72680048a073a3475483ce89ef1a4c7258a3909d113d61aa86e3106113c63ec8cf50fa501861ab85af00c113be2448a2689db189c747440f842619dc2be41b38e5606cc66740f58c8603d21d1c40f0745071e35081c6887b00e421e44078056101a0aac80702a9082e2c9820a81bf232c06f433390160cca1b9c8a906e50946456825082bb182c0ae4137826e3c4221ac7450869107634f841c88071fd420144df80d6137a11cc8cf1ba6035c1ea40c791a6031c6b080c481eb203c11c4085810a03d2257c80b095d071e40781c6889701ac225443d8b4a10f21aec63f06b913ae4038e6689630c2425844938052124a203c02d080d082e459820a834301ac0d0401190d6004206fc59f01bd0cce2478dea8027004c54942ff86660bfa230c31d08c10dce41b8372810701ac04143e580d60f920aec06b02b904de42f8136833f01ac0cf416580d6059217dc06b05f507ee03581fa83af190c0eb44e9901a3b0220ec80d083913864058d948807165c20144df907e34fa12fc6a904bd0d9e406836684e322441384377856e0dda1cbc06b072d083e035820e821b01ac086419b80d6066a248c06b092111fe402847e86e320341b844179076105a1fdc06b07f509e634a8278874316141d0407d80d601f20fbc06b03ed0ad603582b489bb01ac66c44d180d635ea267c06b1035132e0358816899301ac40a44c780d631f20acc8d30a69047e0ac811e897b1cf433141d78ede075c33d44bb8eee076c20a42a38fb63c042ab421f8b5a12ea0f6c1bd069e087c10d82a303d9068e2d681a289770d6441844b98e261eda141c283011a1c3a1e7c2b906260f3a25bc7db0fb21cec3d344b58ace00ca0b0c69902c109de669827685bf0b7c52b87be896716bc79e44b195ea041a257cfb11b290d2e1a58902892700bc039849286d70dac427428b81560d442d3828a895b16b479e43ef930a260a17fc3ef05fd12a65458eb0894f1904477447d944629a47198a04879f0f3c1c7429589d60a521b7ca69079e299a110c2b31c660e1423e81a706de0a2411040c9866e0322168c2d114110e4651183911409) (ReplayFast.packedGroup 6 0x4cc52f8191119e176410f81eb08c101e602c800b0b0600d4535802f005216342c48a27021a2c5a02cc03514d601e4513805900fe16142c68b17142e10dc46588d91456297c53482e514ce03064048583137e00a4550801f005603f4055809b144602a63fc83db06120ac425a407f80b2379c01a405980fe01e451380350b0600a40158a6b0b0a163458b8a17095a02a41a8835914ce288c503880f0562016452f85d913fe218407880c1141202965148843027d016603f803500f2289c535858d142e2cdc5348359140e0a6c1a88a23060e1ea4011802f11520e6c02c8a0d0a96282416881b1051a03bc4e28a5b030228aa02cca230ff200d403c8a270b0629ac2c68a17166e29a41cd88a9140e0a6c2c28b17095a299c158880f005600a405487a9004619b424481d30a5e144425883cd13fe04441ae8a2906fa03b43348479014a144c02c407f80f2289c53585850b1a2c5c50b8035117e28ac4118523141a201446c8a691196297c44581a306a20d645338a23140e074c1ed839b0a4101e63d480350b0600bc014818700f2208c261827d08d211dc45f8523000101e63d48187006a008c2c185290a563dec5048a07141a18dc0798a5f00020b443fb89ff1072055c534807911522c5c6c28e930a6a2a3403f822282af00d42c189bf003e0d2c19f8a2314ce02c60ab80b080f301e450b860b01e6297c3d48187006a14a42c18f7b000227fc41c8a090fee0b440158a6b141a202c31b852b140e0c1c24e8023154229a445481b704a6299c0e980b909ee1d843b68883079a0bcc4cf89a31a963bbc2a741b786b6102416940798f52061c01a852901e6297c16885831ef628342958a07141226fc00f8b37095a0d445348a67144601e405840f3830e1ea401a8583005e00a401580f3036e073c0b381e501be0f2400180c501520f020dbc0f30b0600d47bd8a0d030e14a450486370a56281c5358023162e181c2c489e3142e1d8459b84b306a229a45338a23053606c428540f38b0600d47bd8a0d0f52061c2958a070a5228244148a6b145618243b580f3162e162444d8a17166e12cc21d8a6881e7176422e84390ada03cc06f41878f5200d42c18b1b1616061c53489031a5200020c3c18705ca299a0c3c0351616282458d8a0d0b0620bc41686e31116281c188829b03a6061c50b81b703e628aa0dbc035086e2c5c2c48a6a830f107c01a8583005200ac07f80fd02d604cc0558191144610dc1588a2b058e22741ed8eb9138a10ca089c5f70725043636e81b6806b00d40058a5100d6008c2c18029005629ac22d8e250b1e285c4ff80a9021a28ac44a85f7011220fc4378a991b06044c183840701fa02ac5114113912a131c5378a0900aa297a054c0a9030e03e2086c58314a200d40058e2514d6163c50b8113005200bc22d81cf004600ac0888059021a12fc0f28a5f03da18a407c41ed813602ac51184070032020c1948383072229a41fc837a83cb059c2ec825d009904360058113005e00a4015802d08c611dc2b08565141203f418384c7021a29d45148a2f011e0e8c060804c839f154478e4113911622844578a5f14d2059c2ec818b093e031201aca510b0608d401a8a511c4a160c01780290226116c2aa84be82270be4052846313fe28340118583005200ac0f2856508b603e407e86d30dc211cc0c58187023e0c1c5048a0714d201643f981130c12073c16788a514be034c73541cf94ea29cc5178c9b1fa206c45118337049a299c1b88a0482271b4c50487f30226073c44587c914be132c16c8a2883cb118c0118583005200ac2e085d70bb215ac2188a5f01f203f450388390fe2062c183845b14d21b4c4528a09099612a453a8383073628bc5118cc91fa100d6528845b14a2160c0178029098a155471240238b0600bc014869105aa2834011828314a1008e16a8a0d0d22160c01780290046002c349869d047d008e0118a270b0600bc0148691006a0b545068a090d32281c2628555162e29ac2838589142d00d60118a270b0600bc348802903c9008e16a8a0d0d22160c01486a50d2e281c504855d03da160c2ae8023050a00d450b88d50b262c5a16ac6910a450b3e26586910b0600bc01482838d2a1a8411fca09144e079623b84c283af1fc4268805b03ae29a202dc4c90d220c1c014802d00b6283411f86a3001634c4503405b8d220c1c014802b005a0a0c50383fd0436002c02d8a23061e07945334283856a0c6451182ff14cd08d6017802908b638942aa86c70989075e2688cd7065605d6190814b8a92299a09ec02d08fe21bc50687610d1104e644c88a51456297c3a38e6a80ab11dc017802900aa16742ec89ff098612fc2b68a6b0d221b0436986db0dae14cc09c80c7141a002c5038a51145629a409e829b107e17dc3b58ef702950156167847700162c5c015817503ae015402b875108ea362c33486910db61b5c5068a07038229440288215115a38945348a0506561f745398c9b06e2219c53382d50291075e0ba807308ee29ac0058b17005e26fc0148aa10ab6124c26085830b46169434886c10db6294450b8a0d0822281c456832f13fe13643ee8a7b14e632c46f283fb064633a424680b3016e009402e8a290e7a19a4282828282eb11dc535800b162e26fc550801f0b82021c2f089ff046a13ec3a9853f092617a434886db0dae))) (q (ReplayFast.packedGroup 6 0x3912036c9ff14d600cc005802b127e37a41a484ff144634ec533406380c200c4019800b005e152c50486a90a8629ac01189bf1542007c2f78089041629a4031806d1f0a11ac0778a9b153a3bbc31382410f7e2b3430d82910c4103be40385ef10de21d44e58841079a297c09b8a0480db201c2f786a90a8627744f088fb1a3e287c52d8875159a09047be87bf0f6e23b4133406382aa277415f40618066002c017854b14121aa42a18a6b004626fc5508a1700da28ac2f7808900c2018c0aa84851432295c4ee825f159a08140e582411eb901b6017854b00da288c5048033001600b40478225014a28a45348233050e2812030ca6b0bde0182052c2b114d6203c017854b141200cc005802d011e02944ff406d805200ac129828a80c300bc2a58a6b0066002c403808902fa00cc0058a090d52150c5358023137e2a8400f8a9915362a746f48eef0c4e072c1208f7d0f6e2b3430a814505a223d414e8a130ba5013e19f803587fe0c0a019c9ff00da289c36e8029005e168c2618477141200d458b806114d20fa4515889f098a14cc53580ef0066299c01181f115322a746f4862709fe09c40278a1714be170414588c905ea046451187fb045d03be017802900da289c01a8b170dba0184534803314ce008c2d183e9098a28ac535853307b6227c2f78507142e0c4c0bc817703b901b60798a0901fe285c0368249140d01b6535802f01e628242a58a0d09121b440198a6700c229a40778a2b004601b4060836680db074c35283110912202401189bf1542007c3f686430c7e19041638a291346269439b896f19622614331867f0afa01b40d38f9f079d03fe01780f31412152c5068a6b00c229a40198a6701fe078450340f38066299c0308a6914d603cc50b80ff140e07842ab8a0c81ff03bc515806114d200cc5338023017203fc52f89ff0bee0a742818de9140a2a6408e81f1162d03fe36f80ef14560184534803314ce26fc550801f01fe2c5c46a859f10620d3c51182b1030503fe2f7855881e703bc515806114d200cc53385a714d603cc46488d514be2c5c13180ff0dbe08f207fc0ef14560184534803314ce00a4503828b04e6288a079c5a71b2e283431b85a714d6365c50684890066299c0308a6901de28ac1ed88090a5a377c5038a2303a60d9c659810681df12740308a690066299c08788bd141a29ac205848901de297c06a83c70706288c18482b101e6282434b86370ff603fc50b852d140e0d9c0d8827681ff12746f980b913fa280465881f5089a3b7c17740f3917a0f1c36887471aca20ac430859f0b4e021c2f0835b054a0a8a077c9ff14d60184534803314ce008c0778a090da235942cf85a7162e361450b88ab0bd22672077c9ff1072043c5068a6b091200cc20588bd14ce18dc3fb80ef140e14b42868a17144637cc15883ee81df043c5068a6b091200cc205806114d2299c01481e106ce285c51d828b01db27b400c8a2280ff16b458b406194d6018403f83e9144d01fe03080ed19e6288c0198a67021e2834406802d005201fc50388d700f22cdc50b40ed805a00a403f8a070066299c030810f141a074c40689ff00461a4436e86d1144e282431b8a6b091219741018a410172261450b83a101962c5a030c02d005201fc503803314ce155c03086dd0da2289c5048a6b141a1a440e98a2b1012008c244865d018329044c281c913fd0186016802900fe01846798a2280ff1b7c699406180c228aa03cc1d3061602e42938ea904250186503803314ce0ac446b8b3714d6285c0308a2700f22c5c2cf88291b2e1b445068a090c6e08c203cc061144e235c59b8a1714d6281c0198a67004600bc2f7824f141a1b140f440618b4605ea02fc2c5017201664d28985053a27fa019c033067e0b92019c02b005a337c511802f137e00a4550801f14d200cc50b831f14d6016446a80350b3e053451388291b2e281c34886d1141a282440581b10c6e01845158079023a0c1452f83cd00bd01e6015802d08320c12030c7fb081200644ff8a05108e0cea02cca6b0066285c015802d19be288c0118b170c0e01646fb810f117a102400c83e9145227fc506814d07ce289c31f85e91016281c3528489025228fc3b087f913c6297a02cc033142e29a458b817914d600ac0168cdf14460c7c0118a2b113e01842f7805914be0c144ff83cd083220fc6d0811909da2a7202cc835113e0162030cb1714d228ac44f8033142e05e4015802d19be288c18f88c914be20d45358059860a0f346d083d107e500d62d4810c804700d403c8a17004600ce1a282e4804701e450b80590016160c01a8a6b0046299c407806114d200cc515810f07d222f46b284251bbe283451386d1140e288c0e98489141219743fd81b10c6e28ec5218a2f12e61964255840480c301e450b8059001600d4535802900c2032c5138585162d00ce2c1803514d6299c4078079142e0164005802f005229a403f835106b2288c5038033162e16142f7889f144e1b74261846308ee2824186845100b2002c01a8583137e007c52f812705ea2832019ca67006a01fc03c8a1706a2288c1588359140e0c1c53483db0b0629ac40780590016008c4df8aa1003e23546cb8a0d08c2074c1768eb90066297c2ec81ea80ff29a45338079142e016400580350046160c014802b072a03fc07e80ab0182) (q (ReplayFast.packedGroup 6 0x84019800b1152297c4598b1700821b3450380a5144613e406f405f804200cc00588b3162e009421b8a2a808300945158033005200ac0168a67009e29a40308a070d9a0d0c0f14025804200cc005886b113622744478b1714d2297c00d84268043008458b802514560104534802b00be288c1298a6707b629ac011802913fe17dc1508a991bd23a3450b85ad06a2378a02fca6b004a28ac403804114d2008458b89bf00522a8400f802b00be232c52f806d012e299c15880a90306026c50b83590b5a03f2036c0251456008458b805f1196297c41a8a6b100e01045348033001600ac0168a0705360c7403683db04e60224438406d906a299c1828089079a21c41e8859080bf29ac0128a2b008229a40108b17006600ac016806d140e017c53382e501160c141e682a113fd022e5338345063a002c14d8a9f12020c141e685910165017e0208a6900da281c18e803300160a6c53580251456201c0108b17004626fc00f83db0562022402f8a170b5a20a434889ff107e17dc150811301162a6454d8a9f017e37a47778901024615da036c09714ce01b402fc0251456010453483db14d6008c02f409786860b92012c021162e167c0108b17117e01040128a070062288c1a7882c806300c4036c52d142d00c65348a6b004620b441483430d221b6437186cd14ce102c5048a27141a02e431b84890afa27f45008cb103ea138476d850e804b29ac4ff8021162e22fc0208a690066002c01189bf1542007c015802d012e2834405869f0142299c1198cdf140a288c42382b3063a038c5048143105a12b45138a17091200c4036802501d628fc73d84ae81d71fe4059c0df14bd009618e83850d3e0a6c3ef86410cea03ac0598025021205b41e985f9016e07fc48f40b38566042c059809d00ca245c4cc40eb891217d429c82de80db1a7c4058e9b12d225c46688de500da19f467480b3016e19042b340e3856606e2050c0330016025c506869f14d6202c0208a690536008458b88bf004626fc550831103a6028405c80bd017e285c6ef8a2301a2041c1e683d7110622143b085e701c6009c32181a90a15038e40589f70cfd034653580bf03a600cc005869f101627fc45f8023137e2a8400f89a3134a25bc6588985041233a40d88a090286289c24483670c8215a2050c097141a074c0208a69062200cc005869f14d6202c14d89ff00422c5c45f8023137e2a8405089850afa15ec2f385f901a2268c75c8eef138a221444083cd0ec210cc3df816b0c8d034640582f105e60af415d85088143074c188880b12e2269410482f105e606643f682bd07ae14da04bc04114d200cc005829b14d6008458b88bf004600bc016808f0a960b545148a090e2a01844078311014a288c27c882d1ef6285c51380b9006208440d3806d151e29844e489a7030214cc1c180df05c2297c0c682a70b8218d2036c941130a03ac2bd816b0bce0db2030c02f0a962824016808f145200cc005802b14ce08cc66f8a05050e288a020c021162e00ac016806100820d2c511826b00b21b3450380a5009e299a02cc34b04d6288c5358a0d1016016436b86d90abe18445138a0714ce01e450b405994d62834405834b04d61a445118033001600a40158a090ff6016427a8a07062e06c453380cb0616074c50b80d101260d24031ca5f003628a202cc26b00661ba41aa8436808301840108b1711b220a45358a2b100e01840108b1711b200cc0058023005e117c044806314460c1c1aa833f06ae281c5338a17056202e40368a2700f228342a58a090ff601045028059071e0f3409b8a5f106a27fc045c807053a17dc045405994d6008c02c406d8d223dec36b8a0d1412074c11b81fc80c723644164061804200de2cf8b16804300bc0168061144e008450686cb0d1500860308a270c1600cc017802900c6018451385a300c2289c36b8a090c6e1b8c5038691006e19b4010860b0c0e00cc0368a5f116a278c44287a1079a025c2b0803300162184432811701c61c4c1c18a23066229a204bc02f0052124c25f874309fa2182036ca0913fe002c01780291b0a20e416887f706d63a0c0ad4037804227fc0308a270c16181c019800b005e00a43b089e314be361441c8881118229a401b827d0d221b5c3718a0905a2281c31b87f71d26056c54684631dde154c25f403780c20802010c061144e00cc0058a2b006e28343b5803300c2289c01b8a0d00160084349806d141100de3658522804329ac51588070bde00dc4378a991d6a29ac17588070bde018451380330016008c4df8aa1003e00ac016886f06662a6454b8a9b127e37a4777857b01de19ec6578a6719be288c0368a091efa1fec01081b3092a27b450280971a6e0c1418088e9140e0fd41838345121a06c453482b70142285a036c60b006600bc014806c81df289c3058033005e00a431b8a0900db1b5c031c5a304f9018653580330016008c0308a0d0d3a018c51585ef0ed60da427087e909d5018e019800b00c2283434e85430c16181c535802313fe17a41d089fd1bd23bbc50e86150b82361452f88b513c621843b084b880c31274030851f140d0186019800b005e152c50486a90a86182c3038a6b004626fc550801f005a01840318a2b011e27fc51485e90e2a082c53488c104f628140368a0b143a296c160861b18ce1edc238854d02de) (ReplayFast.packedGroup 6 0x1ac015802d002e299c18780230016010426e8a7513da00cc31b8a08809300bc016808f0d1628a43618639141101060108a51005e00b4348869b0d16283201bc9ff1072210c0314033800228ac012800714460084528802b005a005c533830f0046002c34d84dd14ea00643fa89ff00d600cc4f68839018e297a019c02114a20c3c011869b09ba29cc6f28c9b14f632c403589bf00522a8400f802d0c8200c451386db04360d4c50b80b9081d00c6674869b00d62c7c24483970bf215a2003c00b13fe00ac016801714ce07bc0108a5100d6008c4df80291542007c1618051068e297c3f888391142075c53d8a731962379401982890062086c3488037141a33a400386db144e2c7c24483970bf215a432082e8800f28343488a5f00422944011800b1142075c53d8eef14ea352c51788390fe226fc5508a0905a21b941d1819b012621443e0849d09ca04ac1218006806f00845288023001622840eb8a751a9627fc41c87f103de00bc4df8aa1005a023c3618a290896106c50482fd0256172410782bb04860f72018c02114a2008c45081d714ea28bc017802d034e06f40188a088067014452f802114a2008c45081d714ea28bc1a3802f005200b402482171412069c018c093041e28340478a28804b0004515802b005a005c53388c70042294401180290552009437086c90daa289c5068a09091200c45118347042e00cc50b831b1be63a4413c4033868e062c22a82d701ed00c601286c9141a1b545048637004229443f986e1144e122434882a9000228ac4ff802b005a005c53388c700d6008c00c830f09ba29d453989ed1bca211c41c8df3140a297c50b83a908a900961548001145600ac016801714ce231c0108a51005e00a410e8219068e0d4c5118a17017200c451380251a122832018c55509821f6c32f825a804b0e5c7488402800321ac0108a51004600940008a5f00a2006c5118a290fea20f40188a0d0f4e00cc00588950a3a121a019c2a90dc239da000c02510d600b44248033006200a400082a911b61554370821d043212dc1a381c48067009436d802114a2223401181d714e6347c41a87f100d600cc50689ff0bee21bc243876106c6002a019c0250db6148a012c025006327fc0108a51005e00b4018889500161b2434540318bee20fc0108a51004600c452f80510036288c51487f500662a646c1805b02bd00ce0108a5100d600bc73e813d0d92002a018c5f7107e0084528806b004600bc4df8aa1003e00b43f881d714ea29cc68f8de5033a0a84437829d079a05443b08275001a1a246428a670d860b9c5044025944e00845288023141a27fc2fb81c9024a26145148a7d0036297c44681d68043008c019800b14d600840128a0d006228ac44d889d111e1dac58b8a6914be006c514863f006e13d4513869d0182138201bc033001600840188a2b11362c5c44e8a69140e00dc6b78a66806f00cc0058025141a1a7c01080311456223c52f889b162e2274534801b145201445118a6b101600a4171892103a60c2c0658a43142e07d42224031804200cc005802b005a00c40208a23006e299c0278a69116622a458b8a5f0b3e11a201bc2e3006229ac0128a0d10160084445803300160b0c0258829105600dc503805906ae285c03c805f144e297c2d488a7162d017e0128021111600cc063860701c21e844f14059804200cc0058a6906b622cc03f40378042222c01888290066002c6a98a69116600da025c01914d60094506880b141218dc3fd804b140e01644f689f9006229ac0128a0d0042222c019800b105220ac1aa835914d2285c4598527162e16a45134059806227fc010888b0066002c42388391086281452f8a2910560d5453488b3162e01841cc404b94121fec019800b004a2834349801914d6202c010888b03a60c2c02c403194d60094506880b0042222c019800b005600b4348804114460064018804f14ce012c51386e30dae281c50481d306161fec02cc1b100b2297c02f8a2f1b1e389c77082ca80bf25ac51d82090f6207f202cca09004a2834019800b137e007c16880b0809700c401280210066002c0258a5f114e2c5c2cf8058809700945068a6b09121a44010888b0066002c011804b14521e843b1863f04ca2202025c0310042222c07340318082288c0128021111600cc0058a69116622a458b8a5f009612b450b805f144e01a407086e90b3e00c2034ca6b004a2834010888b0066002c51487a10ae605fa02fc9ff00960b8c1198a05108e0084019800b14d222cc58b8041144629ac0128a0d1016222c3718143140e038c504404b804200cc0058a691152297c4598b170082288c00c8a670612012c02f4061817611b202fca6914ce0c240108033001600944598b1714d62834405888b0046281420988850bce140c50b85ad084a281c14d8371134a03444c2857a80971a4453589ff004a2834010888b0066002c1cc871300960e0c1d980bb01e228a4504840d0ec6210c3fd8a89095e281c3718a268097219403480d7045a3bea020c0250042222c019800b0056094c0208a69116622a458b8a5f0916010c77d87a11106104c025806910c9010601080330016014452f88a707be2c5a012c021004a28ac020805f14d2148c3668a07014a288c02883df0885017e019800b004222cc4548b1714be125c02f80251456)))) (q (q (ReplayFast.packedGroup 6 0x2944018800b115e1fcc4ff8023086a0182031c05f001a28ac00c85e300460084528800114d200c400588af0fe627fc07480619452210c17e405f801a28ac0008a69004229442ec8b17010e008c018800b115e1fcc02084c914fe240402c8029005a0e0c42e83b104b23c2450b83410826181c4424031801a28ac0108a510fe6192c4ff800114d2008c014802d116e0f1c06a8a23071a0c8402f80870bb2095458b83790432057c36486e114e628345138de50061017e0068a2b116e0f1c5118019000229a40108a51064203543f989ff00d6008c1e181eb1cd628146ce8a2901a6058c4238639026a017c1bc809902bd017e31c802114a21fcc325806b0046091c2ce8a2709061ab453984dc80b729a40108a51114a0de44578a5f0472002a02cca6b079a00040f7805914be017c02d85490a61016e511805b1ad2010c08881310429017e0068a2b00b2297c4ff83cd000229a40108a5100d6008c01789bf154200b43fa832100be281411983d707b201a43f488431452023c506806302be29ec5398cb11bca01b4005804100c222e458b860707f617a4247867b0ec22222030c00d145601b40058041000229a40108a5106421fd4011806302be29cc6f28a7b196200bc016808f141a08cc030800d145627fc0108a5100d6008c4df8aa1162e181c1fd85e9110e123c72b406180c20b22036c8b70f0e220a034c00d145600640008a690042294419087f500d6008c0348a0d009227b453a84dd02be01044458d51001501a60068a2b046600640008a690042294419087f513fe01ac01189bf1542007c031815f14ea29cc4f68c9b1bca19043218ce9190a23ac05e840e80c70084528800114d20de4457811d0015017e00083cd005600b4182836e80b3003451589ff079a000453481ef004229440358023003e00ac01687f1114a20e40eb8a751a96363c02c8a050a620e2c0cb83031a561524183834108fa006450b824513da0ddc02488e7141901660008a6900422944452802303ae29d46a5800d145627fc41c87f1079a01ac11983d707b20164514805b09aa00641b98d85099a230c6a88a0c80b7288c0d6811100a60eb47534059800229a40108a51001a28ac1198315114a008c0eb8a731bca29d44f58d4b13fe20e43f8802f137e2a8400f802d011e2834674891900b20e0c1ce839f06f6243408185c90b7a138c4274059804229440008a69001a28ac4ff88a50046075c53a8d4b1b1e013c51188390fe226fc550885303f6172c2e48713121a067c399800b029e2822027c839114a1fc44df8aa109aa00641cd82290b9617241658245121900360008a69005600b401b800c802f29cc68f80168097379464d838f01720af415d80270af900de1e683db08a500360068a731a3e0084528800114d2226400bc9ff054229aa006c02114a20004534889910d6008c0eb8a5f001a0c540af87dd002e1fcc3fa86911412288c0de84bd0f4e2fe43d140178042294401181d714be00bc016815f0fba1fcc3488a090d12015450686a1144d00360108a51000229a444c802b005a299c180802114a2008c183833504de057a000c001162e005c5158f43006e003450283a70096000458b802114a2005c51588970046014452f81d714e6347c41a834700d621cc1e683b5031e113c6e488dc801b00845288001162e005c5158897004600dc0288a5f03ae29cc68f800d00ee299a025c001162e008452880171456225c011803700a2297c0eb8a731a3e0034533807b002a00de0008b170042294400b8a2b112e001c0118a23006e016c1878a7314ce347c0064037944600dc4ff400d80022c5c0108a51002e28ac44b800d07ea0f345028841044d00de0008b170042294400b8a2b112e001c011815f14e6326c68f841f00d600a400f802b107e17ac26f886f079a09d40068a670562054c14b8a05006e285c1a9804b14be0ea41bd811f022204bc07b404b8bd620fc53e862714e6347c53a8d4b0b8a3b3c7ce80810c2d00de0108a51112e001c011804b02bd005e0008b17004229440118029005600b400b89ff14ce00dc348804100160aa410e8353142e033452f837f03ae012e5398a6b1bca030a01bc02b005a005c5338001000e00845288023006e133c264830f00b100de01689ff00022c5c003802114a201ac0178a75006e283404780491452210c025800b009e297c02880ec809f008452880230b8a112a025c2a91a162314364878b09e100e600c82b91446350c502403794ea363c015802d002e299c000802114a200a401b8a2700be013c01c83530096288c04d8019061e14ec0d38607042e11042248884809f29cc6f2802b005a005c53389ff00022c5c010804f14a1017e01b8a2714e63794015802d002e299c4ff8001162e0084528804f0056169429e404b806e012c5134059944601441bf404f942e030c535404b805600040c2843c806f29cc6f289ff000200ce58b8031874229aa012c8a303f100060008a6a800f008452887f10fea297c0288a2280030084528806b004626fc0148aa1003e00ac01680011456005c4ff8a67004a002c0038a230fea006418780370082137453a8a7b14e6363c4f68cb1193637940248a0d0c82190c0198031034e289c0258a1701723c3c193857d013e17e4013404b8b56384a019c001145600dc0128007144600640108a510fea) (q (ReplayFast.packedGroup 6 0x1fc403589bf1542007c25488510b92172c39288ed14d632142fc8446800b000c0008a07004229443518023000a29a419587dd14f629cc6588c9b00260dc4502803301c228a420e83c5001500ce0018001140e008452886a300460014534832b0fba29cc6f28055144e00cc4ff401380060004503802114a21a8c011800514d20cac3ee8a731bca015451389ff005600b45338233060a28141e68013006722e401940138002281c0108a510d46008c534832b0fba29fc4808a7b1dde29cc03580e1145218fc009800b078e288c3fa848280271a8c1fb87631dc23a02002c001140e0084528802b000e033421f800b14521d8c31f82f714ce0ffc1ba40038002281c0108a510d4601ac011802b005a222c0018a69000e00342678a7b1962004c53381d3000a297c06680e70016017451440058002281c0108a510d46000c534802d005600340098a67000e008c2678a7b1962222c00287ed007213a408a876100630fe444140058062288c015802d004229440008a070d46000c534800d1142002c0038023099e29d40358005099a28a439b878715dd00c601189ff004229440008a070d46000c5348007005a00ac00684cf14e637945358ce91142002c41c801314ce074c64d8a7b196229d403589bf1542007c00c821305da13344f68151145203d46ba87371da23a840e38a26802700b40158d06801b0c1c18c803514cd00160008a07005634ec53381d30042294435180070046133c5398c9b14ea01ac26682ed14520f3439b87870cd21c2c215808c80070084528841f001900060108a51005e00b40008a69000628240188a0d000a00364528379115e297c2ec8139001500160098059000a0004534800d145600640108a510fea008c0af8a7f120229d46c780a3135a0b0c4ff81ef00d6007c535803d0466281423e8847070a108c4f682cd0122239a01eca731936004c0108a5100d601640008a69020e07640ed84911bca29d46c78d4b001a28ac00c87f5000a000c50489ff004626fc550801f0ae233a405e8027123232bc1fd804f055a2c5c52f8a2911720382009ca230026000402d40138006282451181bd002601d452f4013805a00bc0018a09006228340098a67144606f40108a510046075c5398de5007a1b6c5138261142e149c535403d94fe24045398c9b0026299c0018a09144606f40028059000229a40108a5100d6008c4df8029154200b410d8219069a0a2450b843302da29ac05c804b03b60bca018c6c30d15004e0f78548800b000453481ef0042294418a81748007003451589ff000229a40f7802114a2008c0018a5f114a075c002803100260c540a54031801a28ac02480da8027003451589ff0006297c0008a6900422944452802303ae29d46a587f300623a4c58b8aa1107207ec1ce805903aa26fc42785c91222257c0cb8a050466001451781ef00d600bc01489ed0576004c0da80410d2a1ab432d800b141a289c231803c806300045348059004229440018a5f114a008c0eb800d145627fc41c87f303aa001453f890114e6326c53d8cb114ea07bc035802f137e2a8400f802d0e6205a438e8727122224344768a291316023c0238a0d0c6e00c41c5884d140a08cc01f82bb093500fe31b8a3112be27ac3f9806b036a05944f682bd11d2115c22c867d0cf216d40ed851b0f0500c6216829f01b209a433d400594ea363c6a58839114a1fcc035832100320e6c11480e513d9000e0108a510fe6192c02c800d145627fc0008a6903de01ac01189bf00522a8400f802d0062002c4578041099229d453d8a7314fe28bc7778c9b1bca240402f800305860c8400c800510ce059c3898b1704b600fc10b8a6b0bd20c8c1fd8053142e0d0453381070bb615c405e8195091e019a029c059001a28ac4ff800114d224c427f8233140900fe12b82ae800b0034515800300320004534802114a20c84161805f004600c400588af0fe601042648a7f120229cc6f28c9b14ea363c325805900d600bc4df8029154200b41c1838d012a0b34216842f1926086410b809b052606ac0028a1706be3c2403280cf02da0b8c58b823311720694535808f0afa009c506400582d600345158019000229a40108a51064201640f7806b004626fc0148aa1003e00ac1a0854501f2299c37285a1020e12440a3866d162e29ac05e80668007017c011802114a200045348031001622bc3f98041099229fc4808a7513d627fc014802b144600141c183af0006281426d8847007e285c1a680ab01fa03dc2d08380807f0004534802114a222bc4248059001a28ac4ff89bf1542007c196842d085e0a640bc817302da2c5c47a81011172284c08b8a6b0baa28a42fa84d30b690016018800114460014157805f004600845288a69001622bc3f9800d145601042648a7f120229cc64d8a75145e192c02c81ef00d626fc0148aa1005a219c0b3871300862c5c5148efb1c821d6410783cb09b6069c5028261042e09b450b830714ce05e401f8e49085e06541c483dc800b017c0118001001a28ac02b805303ca06ec1de838708de0444130826d0136010c0c4800480bf021c02f8a2303760ef42b182e080bf021c011802114a200045348031001622bc3f98041099229fc4808a75135a363c02c89ff00be018c42d8061140a211c1104061801a28ac00c85e109b2021c0008a690042) (ReplayFast.packedGroup 6 0x29a444c8001140e0cac3518023002e1f72007c02114a20004503800514d20cac3518023000628ac44c87dd14e6326c68f8a7b196201ac0e983db05e60b1c3f587ed1bda19f42ba8a6a800b0014003800f14be006c58b8011001e297c0018a2b0ed60056066800a8023000c5158001140e008452886a30046079a002c011140a00845288001140e1a8c0038023001e297c0288a23064a133c53d8cb1000628ac015802d145224840028a66802300845288001140e1a8c0038023001e297c0288a23064a133c53a8003145601ac0ae8b17003628a431f8494801f008c0108a51000e000450386a3000628ac44684c914e6326c68f8a7b196220d403589bf1542007c007831903a6006400887ed05620ae415e82bb09d2288c502877f002a285c01388ef1aea0fb405a82f2804f003c008802114a201ac0008a0703a61a8c0118007000628ac44684c914f632c43f6867d091a29aa008c02114a201ac0008a070d46000c515888d106a008c00384c914e6347c0078319193629d44df8aa1003e27b41d283eb002229aa00ccdc10efa145c33f401182a603d40228d74801f299c011802114a2001c0008a070d46000c515888d099229d44d68d8f1a9601ac4df8aa1005600b417f8a23064a003c3f68005140a0e440ae80110672105c7c98e2b05f6020c08d8400801f1254502800587ea0c12001c001140e008452886a30046000c50487f3001a133c0028a74801b0004503802114a200ac016832b001900160108a51000628243f98001140e1a8c011802b005a001452f800f14f6075c26788a5001b0034534400f804229440018a090fe618dc03589ff000a297c41c89ed0032288c517886b0002281c550801f12de32c401381611fa2024c00786370d4601ac18c81d309d20af415d803b0cba146422b85470f05009e0108a51000628243f9863700d627fc0028a5f107227b400c8a230002281c6a586a3034e003c17182b909d228143b0801300b600c41dd838307560504428885305561c4c16884811b09004e15c8a050032288c01c83a7076d003e0108a510056299c1198d3b004e229453440059b1e28bc0018a090c6e008452887f313fe000450386a300d6008c0028a23064a006426e81b11c4e324c4f68a7b14e61c4c1c1884712de326c4318a05117608cc53481d3020e10841044005945e0084528800314121fcc0008a070d460144534805b03ee29ec77780050e26010c6678a29034e003c00588b707aa04ec069400f8ec61452002c00314120004503802114a20144534805b03ee29fc4808a73193619b40028013001e2c5c45c804d03be218a007c0010056052419b8a17005a0c141e6802114a2281c0288a690656016c007800b08f639b2009c0210002281c0288a6914ce0dc450283af0775003e0008a0700422944015802d060a05241e6833704a2285a002c00314120004503802114a20144534805b03ee29ec77786370fe61a8c336802f0052069c23381c31fa2195402b83bd08c61364736886300161b9c45c8715162e156c51484c10e1a289c3b081ca8007000c4ff886b0002281c0108a5100d6008c4df8aa1003e001452f81d714f629cc6588de5004e0d94119801300622314463800b162e361420e8a6b07f60c8c674800f017e17a4246876f025900c6013823305c600040108a6900620e0c019839b034e0eec5114033873e000450381d30042294418c802303ae29ec4b786a3047629f43138cb114ea352c3f889ff00d626fc550801f0412083414d828f084210a400583a511861fb458b8d8509d219f4749861d0a32081c252817080630004503802114a2009c11983190046075c53f890114e6379453a8d4b13fe20e43f886a3137e2a8400f84a910a217246c285cb118629ac0058ce9001e1cbc1fb876f01f62432013c02114a2008c0eb8a7f120229cc6f28a7513fe000450389bf1542007c0168a05004e299c5358ce9006217242e5803314d20cac1c5803d01920f34172842d085e064c19b828f121a285c0b68918807b2814534838b004229440008a07065626b46c78d4b13fe20e43f8806b137e2a8400f8a2308fa00640278f93035213344f689750c820414115403393fe00c42e585c9140a0084528802303ae29d46c788390fe2000450386a300d626fc550801f005600b40068d3b006a288c1c8833d00323e4c6478083142e27b448881a9013a129a018ca050042294401181d714ea352c3f8802b1c56126469d8a22804f28140108a510046075c4ff88390fe2000450389bf1542007c535831900d629cc64d81d31c920f841f182b91bca33a425180f51ae9004e001802114a2008c0028a5f03ae29cc64d8a7b196227fc41c87f10002281c351806b137e2a8400f82330632074c0098031001629ac00787610ede220c1e683a505e61fb415d82bd09420ba2007ca73193601ac0e9831914f632c4351867b0fda0bc417681510c8219fc0e68de512de071c05c80bd004e23a400781d08063000439b878715de1c2c29287090cd2136427981c104960fe421540138002281c11981d305c6000c0108a510046001452f81d714f632c4351806b145218fc25d84150cfa1d8428c801300620e0c0008021005200ac534839b14460eec0df8281023e02b416e8361014e13bc53540138002281c0108a510632008c0eb8a731bca29d46a589ff1072))) (q (ReplayFast.packedGroup 4 0x24515800f001601044ff802f00062834016808f1452210c0068001140e0084528806b004626fc550801f00561fcc31c8715099e29d453d8a7314fa28bc6a58eef1bca25041a486551446069c0d7801114be228401282a714e204ac14a8383121a27b453582e1013602ac50b801d002a29a469d801314cd00564508a71054e04ac38a87f31c961d9c04240118002281c0178003141a00b40048a2b011e28a4007800b0e2a01040108a510fe6003401184cf14ea28bc1a48a2314f63bbc0288a6900b60044725400f801228ac0018a0d0f160372004c02114a2002444a888d1132002c52f80cd14d10026535800914be0084528802303ae005c0358a731a3e02bc4ff4009801e29a40008a07001228240108a510d5e00545148017000e008452880230036079c58b4009802a28a400b8001140e00845288023001e29a4028800710d601ac0ac8b17001228141d4856f00161ad40f34015802e0004503802114a2008c0078a6900a2288c15a8a731a3e01ac41e886f002a28240638f44802b0004503802114a2008c0288a23056a29d451783490029005e3b0800301ba2832008c76101b9003e016802b006e00845288001140e0cac00b80058002281c0108a51004601f465e8a0900aa289a001c02b005a003c5338d13004229440018a2b000a) (q (ReplayFast.packedGroup 3 0x281c0018a0d001228ac006800f001601040088a0901ba0fc43b086c1144e004c52f800714d222bc0028a7b1dde3a040e58713077e2c5a003c0111412004c52f80091456000c506802f07e21b0451380dd0ec2003c0058041001a00040108a51000e014445d80c7162e150c45681a10e26218443180c50772140413f4013802228240018a0d001228ac01783f10d82289c06e8761001e002c02089ff005a023c5148843001a0004503802114a201ac01189bf1542007c01588a103ae1c5c22583e503f629ec539812b09ce14e47778de502420b6c74088ed052229a45358c850bf215ec05f80b714ce285c19e80348023) (ReplayFast.packedGroup 0 0x37807300e200bc0108a510002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1047691 : (runProg 6 (evenMask 217) (s1047691,get4 s1047691 0) p1047691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h81 h105 h106
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u97 := (R u121 (R u106 (R u105 Z2098 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s1047691 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3002 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,Z3724,Z966,Z966⟩,⟨Z1569,Z4098,Z1569,Z1569⟩,Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),Z3866,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1748,Z2627⟩,⟨⟨Z579,Z3339,Z579,Z579⟩,⟨(R (R Z1372 u89 89) u123 123),Z3950,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2721⟩,⟨⟨Z771,Z3534,Z771,Z771⟩,⟨(R (R Z1480 u89 89) u125 125),Z4020,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2196 u41 41),Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,Z3762,Z1004,Z1004⟩,⟨Z1589,(R Z4125 u107 107),Z1589,Z1589⟩,Z2464⟩,⟨⟨Z433,Z3275,Z433,Z433⟩,⟨Z1187,Z3896,Z1187,Z1187⟩,Z1803,Z2655⟩,⟨⟨(R u6 Z644 6),Z3388,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1388,Z3969,Z1388,Z1388⟩,(R u71 Z1991 71),Z2760⟩,⟨⟨(R u1 Z808 1),Z3575,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1499,(R Z4039 u109 109),Z1499,Z1499⟩,(R u106 Z2262 106),Z2855⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3118 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),Z3791,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1621,Z4141,Z1621,Z1621⟩,(R u57 Z2502 57)⟩,⟨⟨Z495,Z3297,Z495,Z495⟩,⟨(R u57 Z1235 57),Z3914,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1848,Z2676⟩,⟨⟨Z686,Z3437,Z686,Z686⟩,⟨Z1409,Z3985,Z1409,Z1409⟩,Z2025,Z2786⟩,⟨⟨(R Z892 u81 81),Z3614,(R Z892 u81 81),(R Z892 u81 81)⟩,⟨Z1528,Z4057,Z1528,Z1528⟩,Z2329,Z2885⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3205 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1110,Z3831,Z1110,Z1110⟩,⟨(R u1 Z1659 1),Z4157,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z542,Z3313,Z542,Z542⟩,⟨(R (R Z1320 u89 89) u122 122),Z3933,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1914 6),Z2692⟩,⟨⟨(R u71 Z723 71),Z3495,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1426,Z4004,Z1426,Z1426⟩,(R u106 (R u105 Z2148 105) 106),Z2806⟩,⟨⟨Z924,Z3656,Z924,Z924⟩,⟨Z1545,Z4074,Z1545,Z1545⟩,(R u106 Z2372 106),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z3012 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,Z3735,Z973,Z973⟩,⟨Z1573,(R Z4103 u107 107),Z1573,Z1573⟩,(R (R Z2434 u107 107) u109 109)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1163,Z3875,Z1163,Z1163⟩,Z1754,(R Z2643 u113 113)⟩,⟨⟨Z596,Z3353,Z596,Z596⟩,⟨Z1376,Z3955,Z1376,Z1376⟩,(R u7 Z1962 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z781,Z3545,Z781,Z781⟩,⟨Z1484,Z4025,Z1484,Z1484⟩,Z2230,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z3769,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1601,(R Z4129 u107 107),Z1601,Z1601⟩,Z2476⟩,⟨⟨(R u106 Z460 106),Z3279,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1207,Z3901,Z1207,Z1207⟩,Z1812,Z2659⟩,⟨⟨(R u6 Z651 6),Z3412,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1392,Z3973,Z1392,Z1392⟩,(R u71 Z1999 71),Z2765⟩,⟨⟨Z847,Z3581,Z847,Z847⟩,⟨Z1511,Z4043,Z1511,Z1511⟩,Z2266,Z2859⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3158,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1079,Z3806,Z1079,Z1079⟩,⟨Z1633,Z4145,Z1633,Z1633⟩,Z2511⟩,⟨⟨(R (R Z522 u73 73) u107 107),Z3301,(R (R Z522 u73 73) u107 107),(R (R Z522 u73 73) u107 107)⟩,⟨Z1290,(R Z3921 u109 109),Z1290,Z1290⟩,Z1852,Z2680⟩,⟨⟨(R u7 Z695 7),Z3445,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1413,Z3990,Z1413,Z1413⟩,Z2035,Z2791⟩,⟨⟨Z899,Z3618,Z899,Z899⟩,⟨Z1532,Z4061,Z1532,Z1532⟩,Z2337,Z2890⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3210 u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),Z3837,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1699,Z4162,Z1699,Z1699⟩,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z551,Z3318,Z551,Z551⟩,⟨Z1336,Z3937,Z1336,Z1336⟩,(R u6 Z1921 6),Z2696⟩,⟨⟨(R u71 Z730 71),Z3508,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1431,Z4008,Z1431,Z1431⟩,(R u106 Z2156 106),Z2810⟩,⟨⟨(R Z945 u81 81),Z3670,(R Z945 u81 81),(R Z945 u81 81)⟩,⟨Z1550,(R Z4081 u109 109),Z1550,Z1550⟩,Z2383,(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,Z3742,Z977,Z977⟩,⟨Z1579,Z4107,Z1579,Z1579⟩,Z2440⟩,⟨⟨(R u1 Z373 1),Z3267,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1170,Z3879,Z1170,Z1170⟩,Z1768,Z2647⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3375,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨Z1380,(R Z3961 u109 109),Z1380,Z1380⟩,(R u7 Z1971 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z789,Z3563,Z789,Z789⟩,⟨Z1488,Z4029,Z1488,Z1488⟩,Z2240,Z2840⟩⟩,⟨⟨⟨Z161,(R Z3103 u123 123),Z161,Z161⟩,⟨(R (R Z1051 u69 69) u81 81),Z3778,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,⟨Z1611,(R Z4133 u109 109),Z1611,Z1611⟩,Z2485⟩,⟨⟨Z477,Z3283,Z477,Z477⟩,⟨(R u57 Z1220 57),Z3905,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1824,Z2663⟩,⟨⟨(R u70 Z668 70),Z3418,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1400,Z3977,Z1400,Z1400⟩,(R u71 Z2004 71),Z2770⟩,⟨⟨Z860,Z3595,Z860,Z860⟩,⟨Z1516,Z4047,Z1516,Z1516⟩,(R Z2274 u107 107),Z2868⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3180,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1093 70),Z3823,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1637,Z4149,Z1637,Z1637⟩,Z2560⟩,⟨⟨Z529,Z3305,Z529,Z529⟩,⟨Z1294,Z3925,Z1294,Z1294⟩,Z1863,Z2684⟩,⟨⟨(R u7 Z703 7),Z3469,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1417,(R Z3996 u107 107),Z1417,Z1417⟩,Z2048,Z2796⟩,⟨⟨Z905,Z3633,Z905,Z905⟩,⟨Z1536,Z4065,Z1536,Z1536⟩,(R Z2351 u42 42),Z2906⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3233,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1127 7),Z3854,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R Z1718 u42 42),Z4166,(R Z1718 u42 42),(R Z1718 u42 42)⟩,Z2600⟩,⟨⟨Z560,Z3323,Z560,Z560⟩,⟨Z1346,Z3942,Z1346,Z1346⟩,Z1926,Z2701⟩,⟨⟨Z749,Z3514,Z749,Z749⟩,⟨Z1451,Z4012,Z1451,Z1451⟩,Z2177,Z2814⟩,⟨⟨Z952,Z3689,Z952,Z952⟩,⟨Z1558,Z4089,Z1558,Z1558⟩,Z2390,(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3075,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z3758,Z1000,Z1000⟩,⟨Z1584,Z4111,Z1584,Z1584⟩,Z2459⟩,⟨⟨(R Z391 u41 41),Z3271,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1178,Z3883,Z1178,Z1178⟩,(R (R Z1796 u97 97) u107 107),Z2651⟩,⟨⟨(R u6 Z635 6),Z3382,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1384,Z3965,Z1384,Z1384⟩,(R u7 Z1977 7),Z2756⟩,⟨⟨(R u1 Z800 1),Z3569,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1493,Z4033,Z1493,Z1493⟩,(R Z2244 u42 42),Z2846⟩⟩,⟨⟨⟨Z187,(R u57 Z3111 57),Z187,Z187⟩,⟨(R u6 Z1063 6),Z3784,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1615,(R Z4137 u109 109),Z1615,Z1615⟩,(R u57 Z2493 57)⟩,⟨⟨Z484,Z3293,Z484,Z484⟩,⟨(R u57 Z1229 57),Z3909,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1839,Z2667⟩,⟨⟨(R u70 Z676 70),Z3427,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1405,Z3981,Z1405,Z1405⟩,Z2017,Z2781⟩,⟨⟨Z870,Z3603,Z870,Z870⟩,⟨Z1522,(R Z4053 u107 107),Z1522,Z1522⟩,(R Z2299 u41 41),Z2881⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3184,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1100 70),Z3827,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u1 Z1647 1),Z4153,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2565⟩,⟨⟨Z533,Z3309,Z533,Z533⟩,⟨(R Z1316 u89 89),Z3929,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2688⟩,⟨⟨(R u71 Z714 71),Z3483,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,Z4000,Z1421,Z1421⟩,Z2060,Z2802⟩,⟨⟨Z913,Z3645,Z913,Z913⟩,⟨Z1540,Z4070,Z1540,Z1540⟩,(R u106 Z2367 106),Z2910⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3245,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z3861,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u106 Z1736 106),Z2615⟩,⟨⟨Z575,Z3331,Z575,Z575⟩,⟨Z1354,Z3946,Z1354,Z1354⟩,(R u70 Z1941 70),Z2707⟩,⟨⟨Z758,Z3521,Z758,Z758⟩,⟨(R (R Z1476 u89 89) u125 125),Z4016,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2192 u41 41),Z2820⟩,⟨⟨Z958,Z3718,Z958,Z958⟩,⟨Z1564,Z4094,Z1564,Z1564⟩,Z2395,(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3003 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z3725,Z967,Z967⟩,⟨Z1570,Z4099,Z1570,Z1570⟩,Z2416⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z3868,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1749,Z2639⟩,⟨⟨Z580,Z3341,Z580,Z580⟩,⟨(R Z1373 u123 123),Z3952,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),Z2722⟩,⟨⟨Z775,Z3539,Z775,Z775⟩,⟨Z1481,(R Z4022 u107 107),Z1481,Z1481⟩,Z2223,Z2830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3763,Z1013,Z1013⟩,⟨Z1590,(R Z4126 u107 107),Z1590,Z1590⟩,Z2465⟩,⟨⟨(R Z443 u42 42),Z3276,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1196,Z3897,Z1196,Z1196⟩,Z1804,Z2656⟩,⟨⟨(R u6 Z647 6),Z3390,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1389,Z3970,Z1389,Z1389⟩,(R u71 Z1993 71),Z2761⟩,⟨⟨(R u1 Z811 1),Z3577,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1500,Z4040,Z1500,Z1500⟩,(R u106 Z2263 106),Z2856⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3122 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z3792,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1622,Z4142,Z1622,Z1622⟩,(R u57 Z2503 57)⟩,⟨⟨Z496,Z3298,Z496,Z496⟩,⟨Z1269,Z3916,Z1269,Z1269⟩,Z1849,Z2677⟩,⟨⟨(R u7 Z688 7),Z3439,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z3986,Z1410,Z1410⟩,Z2028,Z2787⟩,⟨⟨(R Z894 u81 81),Z3615,(R Z894 u81 81),(R Z894 u81 81)⟩,⟨Z1529,Z4058,Z1529,Z1529⟩,Z2331,Z2886⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3206 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1113 7),Z3832,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1693,Z4158,Z1693,Z1693⟩,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z543,Z3314,Z543,Z543⟩,⟨Z1322,Z3934,Z1322,Z1322⟩,(R u6 Z1915 6),Z2693⟩,⟨⟨(R u71 Z726 71),Z3500,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1427,Z4005,Z1427,Z1427⟩,(R u106 (R u105 Z2150 105) 106),Z2807⟩,⟨⟨Z929,Z3661,Z929,Z929⟩,⟨Z1546,Z4075,Z1546,Z1546⟩,(R u106 Z2374 106),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R u57 Z3013 57),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z974,Z3737,Z974,Z974⟩,⟨Z1575,(R Z4104 u109 109),Z1575,Z1575⟩,Z2435⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3264,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1164,Z3876,Z1164,Z1164⟩,Z1757,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z599,Z3355,Z599,Z599⟩,⟨Z1377,Z3956,Z1377,Z1377⟩,(R u7 Z1965 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z784,Z3546,Z784,Z784⟩,⟨Z1485,Z4026,Z1485,Z1485⟩,Z2231,Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z3771,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1608,(R Z4130 u107 107),Z1608,Z1608⟩,Z2477⟩,⟨⟨(R u106 Z463 106),Z3280,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1210,Z3902,Z1210,Z1210⟩,Z1814,Z2660⟩,⟨⟨(R u6 Z653 6),Z3413,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1393,Z3974,Z1393,Z1393⟩,(R u71 Z2000 71),Z2766⟩,⟨⟨Z854,Z3589,Z854,Z854⟩,⟨Z1512,Z4044,Z1512,Z1512⟩,Z2267,Z2860⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3167,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),Z3816,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1634,Z4146,Z1634,Z1634⟩,Z2541⟩,⟨⟨(R (R Z526 u73 73) u107 107),Z3302,(R (R Z526 u73 73) u107 107),(R (R Z526 u73 73) u107 107)⟩,⟨Z1291,(R Z3922 u109 109),Z1291,Z1291⟩,Z1857,Z2681⟩,⟨⟨(R u7 Z697 7),Z3446,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,Z3991,Z1414,Z1414⟩,Z2042,Z2792⟩,⟨⟨Z900,Z3619,Z900,Z900⟩,⟨Z1533,Z4062,Z1533,Z1533⟩,Z2339,Z2896⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3211,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1122 7),Z3839,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1705,Z4163,Z1705,Z1705⟩,(R Z2593 u122 122)⟩,⟨⟨Z552,Z3319,Z552,Z552⟩,⟨Z1339,Z3938,Z1339,Z1339⟩,(R u6 Z1923 6),Z2698⟩,⟨⟨Z739,Z3509,Z739,Z739⟩,⟨Z1439,Z4009,Z1439,Z1439⟩,(R u106 Z2161 106),Z2811⟩,⟨⟨(R Z947 u81 81),Z3675,(R Z947 u81 81),(R Z947 u81 81)⟩,⟨Z1552,Z4082,Z1552,Z1552⟩,Z2385,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3072,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z984,Z3746,Z984,Z984⟩,⟨Z1581,Z4108,Z1581,Z1581⟩,Z2450⟩,⟨⟨(R u1 Z376 1),Z3268,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1172,Z3880,Z1172,Z1172⟩,Z1769,Z2648⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3376,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,⟨Z1381,(R Z3962 u109 109),Z1381,Z1381⟩,(R u7 Z1973 7),Z2753⟩,⟨⟨Z791,Z3564,Z791,Z791⟩,⟨Z1490,Z4030,Z1490,Z1490⟩,Z2241,Z2841⟩⟩,⟨⟨⟨Z162,(R Z3104 u122 122),Z162,Z162⟩,⟨(R (R Z1053 u69 69) u81 81),Z3780,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,⟨Z1612,(R Z4134 u109 109),Z1612,Z1612⟩,Z2486⟩,⟨⟨Z478,Z3284,Z478,Z478⟩,⟨(R u57 Z1223 57),Z3906,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1825,Z2664⟩,⟨⟨(R u70 Z670 70),Z3422,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1402,Z3978,Z1402,Z1402⟩,Z2011,Z2771⟩,⟨⟨Z863,Z3596,Z863,Z863⟩,⟨Z1517,Z4048,Z1517,Z1517⟩,Z2280,Z2871⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3181,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1095 70),Z3824,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1638,Z4150,Z1638,Z1638⟩,Z2562⟩,⟨⟨Z530,Z3306,Z530,Z530⟩,⟨Z1295,Z3926,Z1295,Z1295⟩,Z1866,Z2685⟩,⟨⟨(R u7 Z704 7),Z3470,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1418,(R Z3997 u109 109),Z1418,Z1418⟩,Z2051,Z2797⟩,⟨⟨Z907,Z3635,Z907,Z907⟩,⟨Z1537,(R Z4067 u107 107),Z1537,Z1537⟩,(R Z2354 u42 42),Z2907⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3234,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),Z3858,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R u106 Z1730 106),Z4167,(R u106 Z1730 106),(R u106 Z1730 106)⟩,Z2606⟩,⟨⟨Z565,Z3325,Z565,Z565⟩,⟨Z1347,Z3943,Z1347,Z1347⟩,(R u70 Z1935 70),Z2703⟩,⟨⟨Z751,Z3515,Z751,Z751⟩,⟨Z1453,Z4013,Z1453,Z1453⟩,Z2179,Z2815⟩,⟨⟨Z953,Z3690,Z953,Z953⟩,⟨Z1560,Z4090,Z1560,Z1560⟩,Z2392,(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3076,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z3759,Z1001,Z1001⟩,⟨Z1585,Z4112,Z1585,Z1585⟩,Z2460⟩,⟨⟨Z421,Z3272,Z421,Z421⟩,⟨Z1181,Z3884,Z1181,Z1181⟩,(R (R Z1798 u97 97) u107 107),Z2652⟩,⟨⟨(R u6 Z638 6),Z3384,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1385,Z3966,Z1385,Z1385⟩,(R u7 Z1978 7),Z2757⟩,⟨⟨(R u1 Z802 1),Z3570,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1494,Z4035,Z1494,Z1494⟩,(R Z2249 u42 42),Z2847⟩⟩,⟨⟨⟨Z188,(R u57 Z3112 57),Z188,Z188⟩,⟨(R u6 Z1067 6),Z3786,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1616,(R Z4138 u109 109),Z1616,Z1616⟩,(R u57 Z2496 57)⟩,⟨⟨Z487,Z3294,Z487,Z487⟩,⟨(R u57 Z1231 57),Z3910,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1842,Z2668⟩,⟨⟨(R u70 Z677 70),Z3432,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1406,Z3982,Z1406,Z1406⟩,Z2019,Z2783⟩,⟨⟨Z882,Z3606,Z882,Z882⟩,⟨Z1523,(R Z4054 u109 109),Z1523,Z1523⟩,Z2300,Z2882⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3198,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1102 70),Z3828,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u1 Z1650 1),Z4154,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2566⟩,⟨⟨Z534,Z3310,Z534,Z534⟩,⟨(R (R Z1317 u89 89) u122 122),Z3930,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1905,Z2689⟩,⟨⟨(R u71 Z717 71),Z3488,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1422,Z4001,Z1422,Z1422⟩,Z2061,Z2803⟩,⟨⟨Z916,Z3651,Z916,Z916⟩,⟨Z1541,Z4071,Z1541,Z1541⟩,(R u106 Z2368 106),Z2911⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3246,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z3862,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1742 u97 97),Z2616⟩,⟨⟨Z576,Z3333,Z576,Z576⟩,⟨Z1365,Z3947,Z1365,Z1365⟩,(R u70 Z1944 70),Z2712⟩,⟨⟨Z760,Z3522,Z760,Z760⟩,⟨(R (R Z1477 u89 89) u125 125),Z4017,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2193 u41 41),Z2821⟩,⟨⟨Z962,Z3719,Z962,Z962⟩,⟨Z1565,Z4095,Z1565,Z1565⟩,Z2396,(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3010 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,Z3727,Z970,Z970⟩,⟨Z1571,Z4100,Z1571,Z1571⟩,Z2418⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z3873,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z590,Z3351,Z590,Z590⟩,⟨(R (R Z1374 u89 89) u123 123),Z3953,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1952,Z2726⟩,⟨⟨Z777,Z3540,Z777,Z777⟩,⟨Z1482,(R Z4023 u109 109),Z1482,Z1482⟩,Z2228,Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3097,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z3764,Z1019,Z1019⟩,⟨Z1595,(R Z4127 u107 107),Z1595,Z1595⟩,Z2468⟩,⟨⟨(R Z446 u42 42),Z3277,(R Z446 u42 42),(R Z446 u42 42)⟩,⟨Z1202,Z3898,Z1202,Z1202⟩,Z1806,Z2657⟩,⟨⟨(R u6 Z648 6),Z3408,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1390,Z3971,Z1390,Z1390⟩,(R u71 Z1994 71),Z2762⟩,⟨⟨Z814,Z3578,Z814,Z814⟩,⟨Z1505,Z4041,Z1505,Z1505⟩,(R u106 Z2264 106),Z2857⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3123 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z3799,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1625,Z4143,Z1625,Z1625⟩,(R u57 Z2505 57)⟩,⟨⟨Z500,Z3299,Z500,Z500⟩,⟨Z1274,(R Z3919 u107 107),Z1274,Z1274⟩,Z1850,Z2678⟩,⟨⟨(R u7 Z691 7),Z3441,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z3988,Z1411,Z1411⟩,Z2033,Z2788⟩,⟨⟨(R Z896 u81 81),Z3616,(R Z896 u81 81),(R Z896 u81 81)⟩,⟨Z1530,Z4059,Z1530,Z1530⟩,Z2332,Z2887⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3207 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1116 7),Z3833,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1694,Z4159,Z1694,Z1694⟩,(R Z2590 u113 113)⟩,⟨⟨Z544,Z3315,Z544,Z544⟩,⟨Z1333,Z3935,Z1333,Z1333⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨(R u71 Z727 71),Z3501,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1428,Z4006,Z1428,Z1428⟩,(R u106 (R u105 Z2152 105) 106),Z2808⟩,⟨⟨Z933,Z3663,Z933,Z933⟩,⟨Z1547,Z4076,Z1547,Z1547⟩,(R Z2379 u109 109),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3014 57),Z35,Z35⟩,⟨Z975,Z3739,Z975,Z975⟩,⟨Z1576,Z4105,Z1576,Z1576⟩,Z2436⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3265,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1167,Z3877,Z1167,Z1167⟩,Z1760,(R Z2645 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3372,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1378,(R Z3959 u107 107),Z1378,Z1378⟩,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨Z786,Z3547,Z786,Z786⟩,⟨Z1486,Z4027,Z1486,Z1486⟩,Z2232,Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z3775,Z1039,Z1039⟩,⟨Z1609,(R Z4131 u107 107),Z1609,Z1609⟩,Z2482⟩,⟨⟨(R u106 Z466 106),Z3281,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1212,Z3903,Z1212,Z1212⟩,Z1820,Z2661⟩,⟨⟨(R u70 Z661 70),Z3415,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1394,Z3975,Z1394,Z1394⟩,(R u71 Z2002 71),Z2767⟩,⟨⟨Z856,Z3591,Z856,Z856⟩,⟨Z1513,Z4045,Z1513,Z1513⟩,Z2268,Z2862⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3178,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),Z3818,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1635,Z4147,Z1635,Z1635⟩,Z2545⟩,⟨⟨Z527,Z3303,Z527,Z527⟩,⟨Z1292,Z3923,Z1292,Z1292⟩,Z1858,Z2682⟩,⟨⟨(R u7 Z700 7),Z3463,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z3992,Z1415,Z1415⟩,Z2043,Z2793⟩,⟨⟨Z902,Z3620,Z902,Z902⟩,⟨Z1534,Z4063,Z1534,Z1534⟩,Z2343,Z2901⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3231,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1124 7),Z3840,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨(R Z1715 u42 42),Z4164,(R Z1715 u42 42),(R Z1715 u42 42)⟩,Z2594⟩,⟨⟨Z553,Z3320,Z553,Z553⟩,⟨Z1344,Z3940,Z1344,Z1344⟩,(R u6 Z1924 6),Z2699⟩,⟨⟨Z745,Z3510,Z745,Z745⟩,⟨Z1440,Z4010,Z1440,Z1440⟩,(R (R u106 Z2169 106) u122 122),Z2812⟩,⟨⟨(R Z950 u81 81),Z3677,(R Z950 u81 81),(R Z950 u81 81)⟩,⟨Z1553,Z4085,Z1553,Z1553⟩,Z2387,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3073,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z3749,Z986,Z986⟩,⟨Z1582,Z4109,Z1582,Z1582⟩,Z2456⟩,⟨⟨(R u1 Z379 1),Z3269,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1174,Z3881,Z1174,Z1174⟩,Z1778,Z2649⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3378,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,⟨Z1382,Z3963,Z1382,Z1382⟩,(R u7 Z1974 7),Z2754⟩,⟨⟨(R u1 Z795 1),Z3566,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1491,Z4031,Z1491,Z1491⟩,Z2242,Z2843⟩⟩,⟨⟨⟨Z163,(R u57 Z3106 57),Z163,Z163⟩,⟨Z1057,Z3782,Z1057,Z1057⟩,⟨Z1613,(R Z4135 u109 109),Z1613,Z1613⟩,Z2487⟩,⟨⟨Z480,Z3291,Z480,Z480⟩,⟨(R u57 Z1225 57),Z3907,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1830,Z2665⟩,⟨⟨(R u70 Z673 70),Z3424,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1403,Z3979,Z1403,Z1403⟩,Z2013,Z2776⟩,⟨⟨Z866,Z3598,Z866,Z866⟩,⟨Z1519,Z4050,Z1519,Z1519⟩,(R Z2297 u41 41),Z2875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3182,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1097 70),Z3825,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1639,Z4151,Z1639,Z1639⟩,Z2563⟩,⟨⟨Z531,Z3307,Z531,Z531⟩,⟨Z1306,Z3927,Z1306,Z1306⟩,Z1869,Z2686⟩,⟨⟨(R u7 Z706 7),Z3472,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1419,(R Z3998 u109 109),Z1419,Z1419⟩,Z2054,Z2800⟩,⟨⟨Z909,Z3641,Z909,Z909⟩,⟨Z1538,(R Z4068 u109 109),Z1538,Z1538⟩,(R Z2355 u42 42),Z2908⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3236,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1130 7),Z3859,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,Z2607⟩,⟨⟨Z567,Z3327,Z567,Z567⟩,⟨Z1348,Z3944,Z1348,Z1348⟩,(R u70 Z1938 70),Z2704⟩,⟨⟨Z752,Z3517,Z752,Z752⟩,⟨Z1454,Z4014,Z1454,Z1454⟩,Z2188,Z2817⟩,⟨⟨Z955,Z3696,Z955,Z955⟩,⟨Z1561,(R Z4092 u107 107),Z1561,Z1561⟩,Z2393,(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3077,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,Z3760,Z1002,Z1002⟩,⟨Z1586,(R (R Z4123 u107 107) u109 109),Z1586,Z1586⟩,Z2461⟩,⟨⟨Z424,Z3273,Z424,Z424⟩,⟨Z1184,Z3885,Z1184,Z1184⟩,Z1799,Z2653⟩,⟨⟨(R u6 Z641 6),Z3385,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1386,Z3967,Z1386,Z1386⟩,Z1979,Z2758⟩,⟨⟨(R u1 Z804 1),Z3572,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1496,Z4036,Z1496,Z1496⟩,(R u106 Z2260 106),Z2849⟩⟩,⟨⟨⟨Z190,(R u57 Z3116 57),Z190,Z190⟩,⟨(R u6 Z1069 6),Z3787,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1619,(R Z4139 u109 109),Z1619,Z1619⟩,(R u57 Z2497 57)⟩,⟨⟨Z490,Z3295,Z490,Z490⟩,⟨(R u57 Z1232 57),Z3912,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1846,Z2674⟩,⟨⟨(R u70 Z679 70),Z3433,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1407,Z3983,Z1407,Z1407⟩,Z2022,Z2784⟩,⟨⟨Z886,Z3610,Z886,Z886⟩,⟨Z1525,Z4055,Z1525,Z1525⟩,(R Z2301 u41 41),Z2883⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3200,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1103 70),Z3829,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u1 Z1653 1),Z4155,(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2567⟩,⟨⟨Z538,Z3311,Z538,Z538⟩,⟨(R (R Z1318 u89 89) u122 122),Z3931,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2690⟩,⟨⟨(R u71 Z720 71),Z3489,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1423,Z4002,Z1423,Z1423⟩,(R u106 (R u105 Z2144 105) 106),Z2804⟩,⟨⟨Z919,Z3652,Z919,Z919⟩,⟨Z1543,Z4072,Z1543,Z1543⟩,Z2369,(R u57 Z2914 57)⟩⟩,⟨⟨⟨Z315,Z3247,Z315,Z315⟩,⟨(R u71 Z1144 71),Z3863,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1746,Z2618⟩,⟨⟨Z577,Z3335,Z577,Z577⟩,⟨(R (R Z1370 u89 89) u123 123),Z3948,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2713⟩,⟨⟨Z761,Z3524,Z761,Z761⟩,⟨(R Z1478 u125 125),Z4018,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2194 u41 41),Z2823⟩,⟨⟨Z963,Z3721,Z963,Z963⟩,⟨Z1566,Z4096,Z1566,Z1566⟩,Z2398,(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3011 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z972,Z3733,Z972,Z972⟩,⟨Z1572,Z4101,Z1572,Z1572⟩,(R (R Z2430 u107 107) u109 109)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z3874,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z592,Z3352,Z592,Z592⟩,⟨Z1375,Z3954,Z1375,Z1375⟩,Z1958,Z2730⟩,⟨⟨Z778,Z3542,Z778,Z778⟩,⟨Z1483,Z4024,Z1483,Z1483⟩,Z2229,Z2834⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3098,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z3767,Z1022,Z1022⟩,⟨Z1599,(R Z4128 u107 107),Z1599,Z1599⟩,Z2473⟩,⟨⟨Z459,Z3278,Z459,Z459⟩,⟨Z1204,Z3900,Z1204,Z1204⟩,Z1810,Z2658⟩,⟨⟨(R u6 Z650 6),Z3410,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1391,Z3972,Z1391,Z1391⟩,(R u71 Z1997 71),Z2764⟩,⟨⟨Z845,Z3579,Z845,Z845⟩,⟨Z1508,Z4042,Z1508,Z1508⟩,(R u106 Z2265 106),Z2858⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3124 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),Z3803,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1626,Z4144,Z1626,Z1626⟩,(R u57 Z2506 57)⟩,⟨⟨Z506,Z3300,Z506,Z506⟩,⟨Z1286,(R Z3920 u107 107),Z1286,Z1286⟩,Z1851,Z2679⟩,⟨⟨(R u7 Z694 7),Z3443,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1412,Z3989,Z1412,Z1412⟩,Z2034,Z2790⟩,⟨⟨Z898,Z3617,Z898,Z898⟩,⟨Z1531,Z4060,Z1531,Z1531⟩,Z2333,Z2888⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),Z3835,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1696,Z4161,Z1696,Z1696⟩,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z550,Z3317,Z550,Z550⟩,⟨Z1334,Z3936,Z1334,Z1334⟩,(R u6 Z1920 6),Z2695⟩,⟨⟨(R u71 Z729 71),Z3505,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1430,Z4007,Z1430,Z1430⟩,(R u106 Z2154 106),Z2809⟩,⟨⟨Z942,Z3665,Z942,Z942⟩,⟨Z1549,Z4077,Z1549,Z1549⟩,Z2382,(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3015 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z3741,Z976,Z976⟩,⟨Z1578,Z4106,Z1578,Z1578⟩,Z2437⟩,⟨⟨(R u1 Z370 1),Z3266,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1168,Z3878,Z1168,Z1168⟩,Z1763,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3373,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1379,(R Z3960 u107 107),Z1379,Z1379⟩,(R u7 Z1968 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z787,Z3550,Z787,Z787⟩,⟨Z1487,Z4028,Z1487,Z1487⟩,Z2233,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,Z3776,Z1045,Z1045⟩,⟨Z1610,(R Z4132 u109 109),Z1610,Z1610⟩,Z2484⟩,⟨⟨Z474,Z3282,Z474,Z474⟩,⟨Z1213,Z3904,Z1213,Z1213⟩,Z1823,Z2662⟩,⟨⟨(R u70 Z664 70),Z3417,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1395,Z3976,Z1395,Z1395⟩,(R u71 Z2003 71),Z2768⟩,⟨⟨Z858,Z3593,Z858,Z858⟩,⟨Z1514,Z4046,Z1514,Z1514⟩,Z2269,Z2863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3179,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),Z3821,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1636,Z4148,Z1636,Z1636⟩,Z2548⟩,⟨⟨Z528,Z3304,Z528,Z528⟩,⟨Z1293,Z3924,Z1293,Z1293⟩,Z1860,Z2683⟩,⟨⟨(R u7 Z701 7),Z3465,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1416,(R Z3995 u107 107),Z1416,Z1416⟩,Z2045,Z2794⟩,⟨⟨Z903,Z3632,Z903,Z903⟩,⟨Z1535,Z4064,Z1535,Z1535⟩,Z2345,Z2904⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3232,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1126 7),Z3841,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨(R Z1717 u42 42),Z4165,(R Z1717 u42 42),(R Z1717 u42 42)⟩,Z2597⟩,⟨⟨Z555,Z3321,Z555,Z555⟩,⟨Z1345,Z3941,Z1345,Z1345⟩,(R u6 Z1925 6),Z2700⟩,⟨⟨Z746,Z3512,Z746,Z746⟩,⟨Z1450,Z4011,Z1450,Z1450⟩,Z2175,Z2813⟩,⟨⟨Z951,Z3684,Z951,Z951⟩,⟨Z1555,Z4087,Z1555,Z1555⟩,Z2388,(R u57 (R Z2929 u41 41) 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3074,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,Z3756,Z998,Z998⟩,⟨Z1583,Z4110,Z1583,Z1583⟩,Z2458⟩,⟨⟨(R u1 Z382 1),Z3270,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1176,Z3882,Z1176,Z1176⟩,(R (R Z1794 u97 97) u107 107),Z2650⟩,⟨⟨Z633,Z3380,Z633,Z633⟩,⟨Z1383,Z3964,Z1383,Z1383⟩,(R u7 Z1976 7),Z2755⟩,⟨⟨(R u1 Z798 1),Z3568,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1492,Z4032,Z1492,Z1492⟩,Z2243,Z2844⟩⟩,⟨⟨⟨Z164,(R u57 Z3110 57),Z164,Z164⟩,⟨(R u6 Z1060 6),Z3783,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1614,(R Z4136 u109 109),Z1614,Z1614⟩,(R u57 Z2490 57)⟩,⟨⟨Z481,Z3292,Z481,Z481⟩,⟨(R u57 Z1226 57),Z3908,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1837,Z2666⟩,⟨⟨(R u70 Z674 70),Z3425,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1404,Z3980,Z1404,Z1404⟩,Z2016,Z2780⟩,⟨⟨Z868,Z3602,Z868,Z868⟩,⟨Z1520,Z4051,Z1520,Z1520⟩,(R Z2298 u41 41),Z2880⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3183,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1099 70),Z3826,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u1 Z1644 1),Z4152,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2564⟩,⟨⟨Z532,Z3308,Z532,Z532⟩,⟨Z1312,Z3928,Z1312,Z1312⟩,(R Z1875 u5 5),Z2687⟩,⟨⟨Z709,Z3473,Z709,Z709⟩,⟨Z1420,Z3999,Z1420,Z1420⟩,Z2059,Z2801⟩,⟨⟨Z911,Z3644,Z911,Z911⟩,⟨Z1539,Z4069,Z1539,Z1539⟩,(R u106 Z2366 106),Z2909⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3237,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1132,Z3860,Z1132,Z1132⟩,(R u106 Z1733 106),Z2610⟩,⟨⟨Z574,Z3328,Z574,Z574⟩,⟨Z1353,Z3945,Z1353,Z1353⟩,(R u70 Z1940 70),Z2706⟩,⟨⟨Z755,Z3519,Z755,Z755⟩,⟨Z1456,Z4015,Z1456,Z1456⟩,(R Z2191 u41 41),Z2819⟩,⟨⟨Z957,Z3716,Z957,Z957⟩,⟨Z1562,(R Z4093 u109 109),Z1562,Z1562⟩,Z2394,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3078,Z88,Z88⟩,⟨Z1003,Z3761,Z1003,Z1003⟩,⟨Z1587,(R Z4124 u107 107),Z1587,Z1587⟩,Z2462⟩,⟨⟨Z427,Z3274,Z427,Z427⟩,⟨Z1186,Z3886,Z1186,Z1186⟩,Z1800,Z2654⟩,⟨⟨(R u6 Z642 6),Z3386,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1387,Z3968,Z1387,Z1387⟩,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u1 Z806 1),Z3574,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1497,(R Z4038 u107 107),Z1497,Z1497⟩,(R u106 Z2261 106),Z2850⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3117 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),Z3789,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1620,Z4140,Z1620,Z1620⟩,(R u57 Z2499 57)⟩,⟨⟨Z493,Z3296,Z493,Z493⟩,⟨(R u57 Z1234 57),Z3913,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1847,Z2675⟩,⟨⟨Z682,Z3434,Z682,Z682⟩,⟨Z1408,Z3984,Z1408,Z1408⟩,Z2023,Z2785⟩,⟨⟨Z889,Z3613,Z889,Z889⟩,⟨Z1526,Z4056,Z1526,Z1526⟩,(R Z2302 u41 41),Z2884⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3204,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1105,Z3830,Z1105,Z1105⟩,⟨(R u1 Z1656 1),Z4156,(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2586⟩,⟨⟨Z540,Z3312,Z540,Z540⟩,⟨(R (R Z1319 u89 89) u122 122),Z3932,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1912 6),Z2691⟩,⟨⟨(R u71 Z721 71),Z3491,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1424,Z4003,Z1424,Z1424⟩,(R u106 (R u105 Z2145 105) 106),Z2805⟩,⟨⟨Z921,Z3654,Z921,Z921⟩,⟨Z1544,Z4073,Z1544,Z1544⟩,Z2371,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3257,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z3864,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1747,Z2619⟩,⟨⟨Z578,Z3337,Z578,Z578⟩,⟨(R (R Z1371 u89 89) u123 123),Z3949,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2719⟩,⟨⟨Z763,Z3531,Z763,Z763⟩,⟨(R (R Z1479 u89 89) u125 125),Z4019,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2195,Z2824⟩,⟨⟨Z964,Z3722,Z964,Z964⟩,⟨Z1567,Z4097,Z1567,Z1567⟩,Z2399,(R u57 Z3001 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1047691 ok1047691)
