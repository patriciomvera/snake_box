import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2361620 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 58829979607107) (lf 3350935) (lf 9518817198302440767492)) (node (lf 1253401) (lf 136904298930391) (lf 15033573472) (lf 1253401)) (node (lf 11879686309) (lf 16510730406) (lf 136354072559706) (lf 11879686309)) (node (lf 12953526425) (lf 17114833147) (lf 12953526425) (lf 12953526425))) (node (node (lf 1122439) (lf 14966989007) (lf 3449251) (lf 1122439)) (node (lf 10805813397) (lf 139103322218715) (lf 136349643374616) (lf 10805813397)) (node (lf 3691421747) (lf 62129856929871) (lf 139654620758136) (lf 3691421747)) (node (lf 68723570860085) (lf 140203773386943) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1302663) (lf 1794259) (lf 16912449541) (lf 1302663)) (node (lf 123708011454623) (lf 69825498701911) (lf 136351656640566) (lf 123708011454623)) (node (lf 93091568025198314593337364) (lf 8389566517) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69823216705591) (lf 8523620417) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1220629) (lf 103367511405016791359471638) (lf 917511) (lf 1220629)) (node (lf 1368103) (lf 9371954918371161129118) (lf 138551351017536) (lf 1368103)) (node (lf 66524279136309) (lf 2039929) (lf 66524279136309) (lf 66524279136309)) (node (lf 869299194036617376) (lf 3326211) (lf 869299194036617376) (lf 869299194036617376)))) (node (node (node (lf 1335443) (lf 13758980293) (lf 3408215) (lf 1335443)) (node (lf 50031738724379) (lf 1117015867454570648) (lf 16644186232) (lf 50031738724379)) (node (lf 15906218149) (lf 66528037642313) (lf 15033303136) (lf 15906218149)) (node (lf 1531963) (lf 17114816699) (lf 1531963) (lf 1531963))) (node (node (lf 684626317392527492) (lf 16040714443) (lf 3416479) (lf 684626317392527492)) (node (lf 14832345237) (lf 139103053766861) (lf 102266661453876) (lf 14832345237)) (node (lf 12282405043) (lf 139654017433774) (lf 12282405043) (lf 12282405043)) (node (lf 139101174472885) (lf 1148555359906676926) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1695903) (lf 14698569875) (lf 10200743943) (lf 1695903)) (node (lf 6644080675) (lf 140202833862875) (lf 119859250413626) (lf 6644080675)) (node (lf 846776247694688404) (lf 8121147447) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140200686117047) (lf 8389533793) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 12147925139) (lf 9076770979996205891734) (lf 17046683655) (lf 12147925139)) (node (lf 11745419427) (lf 1013431976446263456) (lf 917576) (lf 11745419427)) (node (lf 35737953542169) (lf 136905708208312) (lf 35737953542169) (lf 35737953542169)) (node (lf 14161600707) (lf 3211535) (lf 14161600707) (lf 14161600707)))) (node (node (node (lf 1122437) (lf 14832771277) (lf 3514795) (lf 1122437)) (node (lf 120409073885339) (lf 9224371956933029675162) (lf 17046839422) (lf 120409073885339)) (node (lf 16040452267) (lf 1941613) (lf 917610) (lf 16040452267)) (node (lf 94905178115550791936065562) (lf 139105000063196) (lf 94905178115550791936065562) (lf 94905178115550791936065562))) (node (node (lf 1417373) (lf 62128917192777) (lf 12080685108) (lf 1417373)) (node (lf 10671579287) (lf 15101304989) (lf 136351522422836) (lf 10671579287)) (node (lf 12550856883) (lf 2023635) (lf 12550856883) (lf 12550856883)) (node (lf 139100905971869) (lf 8523849841) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1450129) (lf 120960776290500) (lf 12214919222) (lf 1450129)) (node (lf 801734203301724323) (lf 140202833862863) (lf 136351925076026) (lf 801734203301724323)) (node (lf 7010591510958326464662) (lf 2040055) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140200551866551) (lf 8121098305) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 6641530511650192507012) (lf 53332287348761) (lf 12215001142) (lf 6641530511650192507012)) (node (lf 101166211170440) (lf 1594332548849745954) (lf 123159664394326) (lf 101166211170440)) (node (lf 106115288719541) (lf 8389615723) (lf 106115288719541) (lf 106115288719541)) (node (lf 1679557) (lf 3408159) (lf 1679557) (lf 1679557)))) (node (node (node (lf 73735) (lf 15906611405) (lf 3391859) (lf 73735)) (node (lf 10805813403) (lf 68725987057755) (lf 10201137176) (lf 10805813403)) (node (lf 106114751783085) (lf 16980484301) (lf 16643981424) (lf 106114751783085)) (node (lf 9224227823600260169882) (lf 139104060407996) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 9961593105864873607174) (lf 5839151123) (lf 15033171973) (lf 9961593105864873607174)) (node (lf 8191210140627843104918) (lf 16980353181) (lf 105565330604086) (lf 8191210140627843104918)) (node (lf 12550824083) (lf 1728691) (lf 12550824083) (lf 12550824083)) (node (lf 35738356244535) (lf 8523817057) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 10403094675) (lf 120960776175764) (lf 14362402902) (lf 10403094675)) (node (lf 12148056227) (lf 140202699612319) (lf 119859653066816) (lf 12148056227)) (node (lf 9076653868811560468630) (lf 17114783959) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371806279240076607646) (lf 3187075) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 100615985504407) (lf 66526426767385) (lf 1187912) (lf 100615985504407)) (node (lf 95669055742114) (lf 1605796) (lf 139652339056726) (lf 95669055742114)) (node (lf 136902151184567) (lf 8523833403) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430101703) (lf 3408183) (lf 14430101703) (lf 14430101703))))) (node (node (node (node (lf 1204359) (lf 120410282221763) (lf 3547567) (lf 1204359)) (node (lf 84628054252200188107210760) (lf 16711950553) (lf 917521) (lf 84628054252200188107210760)) (node (lf 12685025453) (lf 15973531814) (lf 138553095848026) (lf 12685025453)) (node (lf 16711688377) (lf 16980599003) (lf 16711688377) (lf 16711688377))) (node (node (lf 1237127) (lf 16040730831) (lf 3506553) (lf 1237127)) (node (lf 12684894365) (lf 14832853197) (lf 138548666662936) (lf 12684894365)) (node (lf 3959857203) (lf 62129856929839) (lf 139654889193596) (lf 3959857203)) (node (lf 139101174472891) (lf 1148555360443678942) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1433735) (lf 1728707) (lf 17046683653) (lf 1433735)) (node (lf 123708011454621) (lf 52232909938767) (lf 138550679928886) (lf 123708011454621)) (node (lf 101716973740197) (lf 2023543) (lf 101716973740197) (lf 101716973740197)) (node (lf 140200686117051) (lf 8389599345) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 29138736029715) (lf 103367511432038939215052822) (lf 16643981319) (lf 29138736029715)) (node (lf 1368227) (lf 1843297) (lf 139650862661696) (lf 1368227)) (node (lf 35737953558553) (lf 113643491687329514818043960) (lf 35737953558553) (lf 35737953558553)) (node (lf 869298094524989600) (lf 3178765) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 1597587) (lf 14832738507) (lf 3473751) (lf 1597587)) (node (lf 50031738740763) (lf 51133398278171) (lf 16912449553) (lf 50031738740763)) (node (lf 15906349229) (lf 109411845445267746617638954) (lf 136354475212896) (lf 15906349229)) (node (lf 34638710399003) (lf 16846119099) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 9887797121271134814212) (lf 14966972615) (lf 3441021) (lf 9887797121271134814212)) (node (lf 14832607389) (lf 139103053766813) (lf 105565196386356) (lf 14832607389)) (node (lf 12550840499) (lf 1007715) (lf 12550840499) (lf 12550840499)) (node (lf 139101174472877) (lf 1148553160883421374) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1695919) (lf 14832787605) (lf 12080021511) (lf 1695919)) (node (lf 12013838499) (lf 123710025162959) (lf 123157785346106) (lf 12013838499)) (node (lf 846777897163456660) (lf 8523800663) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140200686117039) (lf 8389533761) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10537345173) (lf 9076798001593970114710) (lf 17046757502) (lf 10537345173)) (node (lf 12282290339) (lf 1013430876934635680) (lf 16643981384) (lf 12282290339)) (node (lf 66524816023605) (lf 136905708208312) (lf 66524816023605) (lf 66524816023605)) (node (lf 945866985711370435) (lf 3244303) (lf 945866985711370435) (lf 945866985711370435)))) (node (node (node (lf 1220741) (lf 15906513101) (lf 3342691) (lf 1220741)) (node (lf 120409073868947) (lf 9224362949183415074970) (lf 98966247473176) (lf 120409073868947)) (node (lf 12819226791) (lf 68727060930667) (lf 16643981418) (lf 12819226791)) (node (lf 94905178124557991190806554) (lf 139105000063164) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 1679517) (lf 114912791199888) (lf 12214902838) (lf 1679517)) (node (lf 14966579355) (lf 139103322218701) (lf 138550545711156) (lf 14966579355)) (node (lf 12282388643) (lf 2023603) (lf 12282388643) (lf 12282388643)) (node (lf 7084401006900703232156) (lf 8523849825) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 1712273) (lf 120960776290452) (lf 12885426183) (lf 1712273)) (node (lf 1351717) (lf 140202833862815) (lf 138550948364346) (lf 1351717)) (node (lf 9076653869361651925158) (lf 16712130775) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140200551833775) (lf 8120967233) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 1237015) (lf 66526426882121) (lf 12483436602) (lf 1237015)) (node (lf 101166882275464) (lf 15906414757) (lf 14362214486) (lf 101166882275464)) (node (lf 12416639157) (lf 8389615707) (lf 12416639157) (lf 12416639157)) (node (lf 1630279) (lf 3391797) (lf 1630279) (lf 1630279)))) (node (node (node (lf 188423) (lf 1695823) (lf 3252619) (lf 188423)) (node (lf 10537361557) (lf 68725718605901) (lf 117657945423896) (lf 10537361557)) (node (lf 12953460911) (lf 16980484269) (lf 16912449648) (lf 12953460911)) (node (lf 35738222026805) (lf 2089087) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 1302673) (lf 6107586627) (lf 917509) (lf 1302673)) (node (lf 35736342749209) (lf 9298167940976811278492) (lf 117659958689846) (lf 35736342749209)) (node (lf 6863008549520194945170) (lf 137455463973042) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 35738356244511) (lf 8523817025) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 12013707411) (lf 103367511432038939215151174) (lf 14630469639) (lf 12013707411)) (node (lf 1417381) (lf 140202699579599) (lf 123158187999296) (lf 1417381)) (node (lf 1515577) (lf 17114783927) (lf 1515577) (lf 1515577)) (node (lf 1581121) (lf 3195139) (lf 1581121) (lf 1581121))) (node (node (lf 118209782161559) (lf 15101272279) (lf 14362484822) (lf 118209782161559)) (node (lf 3020251173) (lf 15839297700) (lf 123159932829786) (lf 3020251173)) (node (lf 16711622839) (lf 8255266907) (lf 16711622839) (lf 16711622839)) (node (lf 963883583311200390) (lf 3506487) (lf 963883583311200390) (lf 963883583311200390))))) (node (node (node (node (lf 1335431) (lf 113263389532354) (lf 3457353) (lf 1335431)) (node (lf 84122774184073) (lf 15101272217) (lf 1187952) (lf 84122774184073)) (node (lf 15906250925) (lf 16510402726) (lf 139652607492186) (lf 15906250925)) (node (lf 136902151184537) (lf 16980598971) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 1368199) (lf 13893198023) (lf 3219847) (lf 1368199)) (node (lf 14832378013) (lf 16980353243) (lf 139648178307096) (lf 14832378013)) (node (lf 3557187603) (lf 17114718415) (lf 3557187603) (lf 3557187603)) (node (lf 139100906021037) (lf 1148555360443678910) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 1695879) (lf 1728659) (lf 17046741118) (lf 1695879)) (node (lf 123708011454617) (lf 69825364451415) (lf 139650191573046) (lf 123708011454617)) (node (lf 846777897163571364) (lf 8523817079) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 106115691372719) (lf 8389599329) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 29139004497941) (lf 9076798002144061571270) (lf 16644104312) (lf 29139004497941)) (node (lf 1433767) (lf 1013431976714764448) (lf 14362001480) (lf 1433767)) (node (lf 66524816023607) (lf 16712122584) (lf 66524816023607) (lf 66524816023607)) (node (lf 13356277955) (lf 3195149) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1597603) (lf 15906480331) (lf 3490135) (lf 1597603)) (node (lf 50031738707987) (lf 51133398212635) (lf 16912621692) (lf 50031738707987)) (node (lf 4228243495) (lf 109412288176133265261412394) (lf 138553498501216) (lf 4228243495)) (node (lf 94905178124558541550665770) (lf 2072701) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 1286289) (lf 16040714439) (lf 3383707) (lf 1286289)) (node (lf 2080595991) (lf 15101305037) (lf 123157382692916) (lf 2080595991)) (node (lf 12148170915) (lf 111830139851395718072385586) (lf 12148170915) (lf 12148170915)) (node (lf 139101174472861) (lf 9408965512754617893054) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 927837191354318982) (lf 14832836805) (lf 12080701492) (lf 927837191354318982)) (node (lf 11476983971) (lf 140202833862871) (lf 12483117114) (lf 11476983971)) (node (lf 93696104730989123407855638) (lf 7986667575) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140200686117023) (lf 8389402689) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 12147957909) (lf 1777753) (lf 10201735192) (lf 12147957909)) (node (lf 12282355879) (lf 7181459523) (lf 16912449608) (lf 12282355879)) (node (lf 66524279119897) (lf 16711876792) (lf 66524279119897) (lf 66524279119897)) (node (lf 1613893) (lf 3391763) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1351813) (lf 14832738501) (lf 3391851) (lf 1351813)) (node (lf 837756402579759250) (lf 9224371956382669815962) (lf 100065759117336) (lf 837756402579759250)) (node (lf 16040452263) (lf 62129722712141) (lf 16912449642) (lf 16040452263)) (node (lf 9224227824150620029098) (lf 139104999932092) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 1679533) (lf 6107619411) (lf 14362386518) (lf 1679533)) (node (lf 12819095703) (lf 139103322218653) (lf 139650057355316) (lf 12819095703)) (node (lf 12282388627) (lf 2056403) (lf 12282388627) (lf 12282388627)) (node (lf 9298010295745849426076) (lf 8523849793) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 1812127763) (lf 118761350267028) (lf 589831) (lf 1812127763)) (node (lf 11611185315) (lf 140202699612375) (lf 139650460008506) (lf 11611185315)) (node (lf 9076626847213796245654) (lf 16712130743) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140200551833759) (lf 7584096321) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 47830836387863) (lf 48934106505241) (lf 12885426193) (lf 47830836387863)) (node (lf 58827831894059) (lf 1933508) (lf 136353804124246) (lf 58827831894059)) (node (lf 12953526455) (lf 8389615675) (lf 12953526455) (lf 12953526455)) (node (lf 47833655337027) (lf 3424565) (lf 47833655337027) (lf 47833655337027)))) (node (node (node (lf 319495) (lf 6375989319) (lf 3375481) (lf 319495)) (node (lf 12684861595) (lf 68725718605853) (lf 123155503644696) (lf 12684861595)) (node (lf 12953460909) (lf 138554371571884) (lf 17046683760) (lf 12953460909)) (node (lf 33539064504365) (lf 140204578824415) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 1433745) (lf 6107586579) (lf 16643981317) (lf 1433745)) (node (lf 53330676293657) (lf 1826911) (lf 123157516910646) (lf 53330676293657)) (node (lf 1482805) (lf 8389599349) (lf 1482805) (lf 1482805)) (node (lf 34638576148527) (lf 8523751521) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 10403111059) (lf 103366625961301253300994070) (lf 14630838362) (lf 10403111059)) (node (lf 1482917) (lf 140202699579551) (lf 12885819456) (lf 1482917)) (node (lf 35737953558581) (lf 2023639) (lf 35737953558581) (lf 35737953558581)) (node (lf 869299194305118384) (lf 3219847) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 118209782145171) (lf 16711885015) (lf 14630920282) (lf 118209782145171)) (node (lf 11879686315) (lf 16040648871) (lf 14630600794) (lf 11879686315)) (node (lf 12416622745) (lf 8255266875) (lf 12416622745) (lf 12416622745)) (node (lf 99135164195684672269221896) (lf 3522871) (lf 99135164195684672269221896) (lf 99135164195684672269221896))))) (node (node (node (node (lf 1597575) (lf 119860593524939) (lf 3359063) (lf 1597575)) (node (lf 119307280507017) (lf 16711884953) (lf 16643981329) (lf 119307280507017)) (node (lf 12684992677) (lf 135255903748262) (lf 15033253984) (lf 12684992677)) (node (lf 16711622809) (lf 17114816731) (lf 16711622809) (lf 16711622809))) (node (node (lf 1630343) (lf 14966972619) (lf 3391869) (lf 1630343)) (node (lf 12684861589) (lf 14832853149) (lf 100067638165556) (lf 12684861589)) (node (lf 3959873587) (lf 17114718383) (lf 3959873587) (lf 3959873587)) (node (lf 139100906021021) (lf 1148555360443547838) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1433759) (lf 14698569923) (lf 1187975) (lf 1433759)) (node (lf 2885984291) (lf 52232909938719) (lf 105565599039546) (lf 2885984291)) (node (lf 828761849185206420) (lf 8121147479) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 106115691372703) (lf 8389599297) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 10268876947) (lf 9076798002144061571222) (lf 16912449543) (lf 10268876947)) (node (lf 1499303) (lf 1013431976714698912) (lf 15033172040) (lf 1499303)) (node (lf 66524279136281) (lf 16712122552) (lf 66524279136281) (lf 66524279136281)) (node (lf 13624713411) (lf 3244301) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 873787397950718084) (lf 14027432133) (lf 3539287) (lf 873787397950718084)) (node (lf 120407194837147) (lf 9224371956933029675210) (lf 17046683665) (lf 120407194837147)) (node (lf 16040468655) (lf 109412288167125515646877738) (lf 139653010145376) (lf 16040468655)) (node (lf 94905178124558541550665754) (lf 114852565098911132447113276) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1679505) (lf 16040845519) (lf 1187973) (lf 1679505)) (node (lf 86441664369572614550798358) (lf 16980386013) (lf 12080513076) (lf 86441664369572614550798358)) (node (lf 12148170899) (lf 2056439) (lf 12148170899) (lf 12148170899)) (node (lf 139100905971885) (lf 8523849849) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1319057) (lf 14832672917) (lf 12214255623) (lf 1319057)) (node (lf 12013854883) (lf 123710025162911) (lf 12483166266) (lf 12013854883)) (node (lf 93696104703966975552176150) (lf 17114800375) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 105015911309471) (lf 8121098337) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 12147990677) (lf 53332287348809) (lf 12080783412) (lf 12147990677)) (node (lf 96768164659336) (lf 7181459491) (lf 17046683720) (lf 96768164659336)) (node (lf 66524816023577) (lf 8523849851) (lf 66524816023577) (lf 66524816023577)) (node (lf 1614019) (lf 3522841) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1613957) (lf 15906480325) (lf 3482023) (lf 1613957)) (node (lf 981871590655615122) (lf 1810525) (lf 105563317338136) (lf 981871590655615122)) (node (lf 16040583343) (lf 62129722712109) (lf 17046683754) (lf 16040583343)) (node (lf 9224227824150620029082) (lf 1139548160517701820) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 918828892453732484) (lf 5839151171) (lf 14630821978) (lf 918828892453732484)) (node (lf 14966841503) (lf 16980353229) (lf 102266795671606) (lf 14966841503)) (node (lf 12550824099) (lf 2056371) (lf 12550824099) (lf 12550824099)) (node (lf 1564735) (lf 8523817073) (lf 1564735) (lf 1564735))) (node (node (lf 82814444134824463330082835) (lf 120960373522580) (lf 14362001415) (lf 82814444134824463330082835)) (node (lf 11611185315) (lf 140202699612367) (lf 117660629778496) (lf 11611185315)) (node (lf 9076653869361651826838) (lf 2089207) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7084410014100092207262) (lf 3162371) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 47832447000599) (lf 66526426882073) (lf 12886089792) (lf 47832447000599)) (node (lf 58827831861283) (lf 1933476) (lf 138552827412566) (lf 58827831861283)) (node (lf 106115288719513) (lf 8523833451) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430036163) (lf 3359031) (lf 14430036163) (lf 14430036163)))) (node (node (node (lf 581639) (lf 14027448519) (lf 3408249) (lf 581639)) (node (lf 14832345243) (lf 15101305051) (lf 10201464856) (lf 14832345243)) (node (lf 864788446912544912) (lf 1957999) (lf 138555109113976) (lf 864788446912544912)) (node (lf 33539064504349) (lf 140204578693311) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 1695889) (lf 1761491) (lf 16644087928) (lf 1695889)) (node (lf 123705863954585) (lf 53332690034775) (lf 12214730806) (lf 123705863954585)) (node (lf 93091568025198314593337380) (lf 8121131061) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 34638576148511) (lf 8523751489) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 12013756563) (lf 103367511432038939215151126) (lf 15033171975) (lf 12013756563)) (node (lf 12148121765) (lf 8265145767599913156766) (lf 136352327729216) (lf 12148121765)) (node (lf 31339772813337) (lf 2023607) (lf 31339772813337) (lf 31339772813337)) (node (lf 869299194305118368) (lf 3227907) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 118209782210711) (lf 14564384921) (lf 15033171985) (lf 118209782210711)) (node (lf 12684992683) (lf 16510730438) (lf 14630649946) (lf 12684992683)) (node (lf 16711622837) (lf 8255135803) (lf 16711622837) (lf 16711622837)) (node (lf 58829979623499) (lf 3391803) (lf 58829979623499) (lf 58829979623499))))))
set_option maxRecDepth 524288 in
private def p2361620 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8e00a8022808b00540224025802a0092134c01504d1009e00a8026884700542ad41ab802a06aa164c0150a8900de00a803684b7014c02782c882d700fc01d803d07de08d415e816b04da0d1c19f81f304b60f84211856706c511ae00a8333004a009c182446586be0552130c32d083e0d8a0ecc381070a076210ec261043a097a22ec1c902ea054222cc07f02b1114611a82c504bd10960e88424889b08d415f825e888f07240a944458482095a1b6c2af0729060e141818306d910fe01482e687d30d341f4441b84f6106a21bc1af036200da0cbc19701fe066211bc0dd05ed05361c481d1032904360a6810d029d07d611b81f504c110d60318125028110ce0028007004510c6069813e84f309e413a84f4885f0314172422185ca0bac11080288503013c029828105cd0bc618c853085bf0bc4027805305be0baa214c2af083708fc12942f1809e014c174400180020bc20cfc2ed07bd0196091819f00c90fc62378003000e00141f84401800a1002209c1ef04a10aae1c1839507260c6c1554293826604d41ff423d800e000c012415787060e540ab8390844f0e0c15283950722042c12085410a6a0c6401b809d014e0a4c12b822703cd02f611e83de810702f4041441185da08ec196440d845a01c20f5c24303de07aa1f7c47d000e000c00283ee86e707c417d4269804e008c134401786e60dc427e4015802a005a170c38b05c1003e21a800e880710cc2064401887e100a1ffc44508010fc621883fe87df10dc1f8423386be08ca026c3510a55008621783ee802300440104007800e0132002c0050099000e001804c801f1164007440d88a2003a201c465001d1006235800e87ff113400743f188ba003a1f7c447001d010e021800e808301040074027804e003a012c025001d0116022800e8047008c0074001880200021efc41b07bd0cb6214832c80af10a402b43ed88520ffa1f3c40307dd0f86208840c85e3104c17840af87e202ba02bc3ed00ad00ae1f3802a80030f8400043df87be0002170c24905c114e61a68568882f0e141ca4233826615b20a9c35f02a505ae0ad816a84130d442a4413f868204fa0fdc0270a71047e1ad841680e3009c0fd402980a608ca009c01300e100860108028822f009c08b405180a2047a0f3c20903cd15de0fc83068843031417543f588420fd220ac4290829026604c81de8aeb02cc0cb457382420d3403b815f029e159413143db87b600020a9c0e702a512ee1a38349097515b607581588a6b0904152839502af14cc147810b013a14d401b415182ae0ccc0a8455586be15522b4c07704ea09822b1c11101f1156e15c82b7006d106601980350365005e00b82f8865b10641964113804a044a25bc123024212da1acc00b001a0d620f3c1e704091506009801704ad14fe09083e887c70d441b24281805a0a941f1848905be123429f828087fb100c1fe43e387c61212239c05f01290fae21784470a810f8e1f183c309190f8e152802c86b304ec19d402d805a0d6424443ab87020e8a016c351005a0d921d4c35706c90d66242802d05be014c02782e9079e1202197c0d305ed0aee1ac8264838708fc132418581ba0be20bcc359074500b601681790506122201cc3eb007105e601682af0ad212320b8c3a9065e0eaa0b7c16f02ce05b423b847102e211ba016c47d005a00bc24082bb0ada120416f846d07c6122413e847b046a0afc2ad8381069e0e9c2428367036e09f423d826d07aa11dc0bc81c308e211cc2b08127081a158c0c243e387c612022b8c0dd029115be18484848adb0a1c2aec48907c70f3c24242e18016024c2ae4185869a056c0c283e3029905e6028804f039205e40f042df85be1234170856b891215a61e1848485c30b841a782df091a0d9414184810a7f0f2424242df8a7e00fc01d82a5055e0b7a29fc53f05c31244170848d076212122b3c485061211e2170c03f00760a9415782e08a7f121416684810a7e0f3c244453f86b214fa0b8c051009e05c22b2c40d0ac710441fd4561869a01dc12f42c985920b9a2afc17f06cd157610282948a8f0e041c8442587120e921f1c07708d90f6e21283da87bb0f7401c416b80a2013c0b581610a8e11da032c06502810f661f1802a87af0f641eb454788e207240f04545835a1512159c2b306320e42140c04f00a611ec240828105d106ae0d583190636151a2adc485077a12422a3c2ab006e0f960d6839483570e441c981ab05570aac1f2441783920e041d3427f84fe151a202c4170809156606f82f6830f061c1b3436b850e061c1b5442d86a20d9a203c42d080d0dae1a8836a8aaf06840c7455581ce0c022a9c2db0a9d044e089804c87e710a41f9453b86a614ea1b4c17b06d1154616883810a9f0c941d1454d84a20cd41c8454b86a614fa2a4c18306cd109e21484268a8f08fc1344545835600da2a1c17f06d5150609a8133001d14fe13e836482e305c40d481e28a7b0cfc1b1413f8246068409f4535841614d229dc23f04fa099a08bc22d022d14e6193822d009914de1a8833a822f045c0264535841a0e42299c24105210fa603b814c87cb0aa401b43dd87d200ac1ee83e487af0f5c00043f7885a0fda298c31b006d14be19985288a5b0fa401c452b81c60c12294c0e70609149e0b584b88a4b059425c816b094d05960b081650955) (ReplayFast.packedGroup 6 0x8a4102410785e20e5c17d81070365075e02481d6879706e41f443c7839605c2105c20b0529080e1ba820280b314cc02c844486a70d6c1a94179870e0b540bc424782c212fa0f1c4cb024612b20c0c181018a078a101c1a102460632048c24705220a3c0488203006d0ebe00183ee8513094412b806d05110d161db8344867b0f3c26e424b86ae092a156c2ad0a4214641df84de855b0ab420b430786ae0c1a0cfc19f007109e60e2833c814f0d7c053833a84ef0ebc13c827709c9017602e8022878302c41354103820606d21d9c3750765026604e8098877713740dc84be877305840b6849481a303540684307864e039418343b58452079a1d9c1a10321092625b8248875f126c1398498874313dc25984c30352128a1bbc37706f214241df84da86f30ef41e084dc86ef143c28e83d509c50dce28c83bd0a150ab61dd83b709b9074e0e982ac83570e1c0d543718a1614641ea84de857b0dc415e85190796137a1b8c4e10a3e0f4428d41d5812a148c28f83b70a35074e0ea81d30796138a1b7c1230336063a0ebc04b03ad0d26262816109690d1e0f28070838b071426e83cd0a1105960b284c102ba137a0b2c1650a4d0d161dc85088687147428783cf0a410a4e149837906ee1332149c4d506fa145a04ac2930a420ec428c405980b2025219ec51b09c20f54286433983da148c28d83bd0a190ab6291851b077e1382149c3af084509fe13f833d068212c213fc51f067e12ca0e9c3b103a9026e0e9827f0a45025604d80948503048c2ab427f86de0ddc28a41ed83da14741d9850883db0ec41e4850e83ab14741da84dc83a70dbc1b88516838b0f2c1e484da837f0b7c28d851f079e14320dec00f09820d3427a417386ae153a01ac033006a06d20b5c1bd037e14b209ac0050865047e08d81c503c1003e0078349097e047c099c3c30985047e1a284c509760d0c201800f069212fc1e884b8820307b40c240ff864e02a60728300814f04d4099846a80f702cc0988199055a03fc07c400f868601ec0538347001d029e073811f0152029c08080b5864e0c02053c0e7023e02a405381d302e60c1c0e98173016a0e8411f826a823f04d409981550a5d03c625783c30965003e08f81d30392075426b80f1001e0f1c19282d106e5047e27980e707860f441e784f709ae13c41c0811f08ba0e94169820682ab07dc01340b580fe081a053c0a902b20a0410380a7004502a60ea8458814f07dc183407d85d60b2c014407b868a105c1a28465068a0d1c27c834300fa01ec13f817703ee0a4c19c407d868e0d1427c827b02d6029c1a180e702ea0ffc149807d005e055400480b5038a004c00280a101520b2c17243ff83ee0c1203ec29302aa01f41ff416b868a0d1c27c842902d6119628783cf0a39114604680568867000c00383fe83d7039c0f544298a46108e1e1851c882f138c1e8851c82e707dc0fc8003004d04060758005064a15da007c0070006001400740f189ae0f4c278405181e603c40808050825300dc0f88250814f04a40b980a681db03b418043ab850a0a841294373875613da103c325064e081a1a9c1d107120eb2067c0cf019603ba19cc0e708c9070e1a9827d038502fe1578381072902e61be837b099101e605f81d500f202e2125c3270749069e0d381af03620dca0d3c339066a05240d3824b05e20e5a0d3c33900de05220d2c1a7034a00da208c2af081b0e541c881a705e10dce01b82f106e51006121833104770c0420683048043008411d401580420052178c02105e1055e01081568557008415542278042089a002c0210009000e0108002800f008400343f18042108a0d5c02103550b2601082c883f700840fd40118042004208bc021022d00de0108036860700840a78003000e001401383028547008415382a3006d0fbe010800708010fae1a0806302810f1601084230639029e01080dd014d084617282e9042200a20f5c02106be055418281eb0601027e04f823285bf0b7c1e183c50a110b7e28583c90a310af61e183c709b90ab605b85748543008415682b1006d0a0603e8158846702c4119416782ce129a12dc0b705cd09262548127094d08f610582048467017404a42078042000c21941eb816a045a08ac115029f00840a741a982be0d3429f41a386f610420b7c34b08a105ae13d8428829b04c40a641138042044a0a7c005047901ce0d1841680a7049c0a7403f826e0cea010c021090200fc23b83d5090900fe104803e809f0d5c17f403f80421574240403d80e214aa01dc121029d0086010848d05be0a0c2b5402f82ea054a016c24901260e2c1484021854212240108491076e1212010c02d07020e541ab8281007600f401f802d04b60fbc11a82a109120d1c1c08053009e0b9c15e82df04da00bc2428207050a11b423c816f0ade0f4423b81a907e205ac29e81eb083a101c2b0825f08e201cc0e483eb04660082150c28305bd00b6150802c850311ec166828080430cec12280208827090c209414581c20c12053c147028a0bdc17c80a7042e042c01b423b843202ac01b40bd847602f223ec1a50725100e1c08553086e100c16e846f839a0e9a21bc381064e072c1d2440388e2001400180070805005600a84368867005421942f1802a0bc20abc01502ad0aae00a82aa847b005411e4043802a010a020c0150081)) (q (ReplayFast.packedGroup 6 0x49403b83e304fa09b40b183ed05f207bc11d80e100760fec1f0821d00ea07d40338000834f0fcc213837503420d041c78311085a0bdc0ad843083070a0c0f64107834e060c08341a7871a0e6c19c416382c6121c24183c907620696247819f08fd059618883f3065e04fa0b1c3c30905052e290814782de051a0a4c2830211051e104837681af058c27f850909e612fc0d480d6827715941f440f386ae082c079412f820e0af206cc14701b2052a083c38d03a6067c0e240df85860b1c01c40d9820e04b200ac01507e206bc06f401581b20054178806f0362095c17981ef02c9005617a801500de07c409d8036802b036412b81f103de0054096857081bf0ae41f882f101be04bc0a4812d03de0bea097c3f101be0ae4178824f05f504161c2812e819f0e240cc40bb820a033c07180ba833f0a0c1d44075846a0b1c03a825e81a30b6c068417f854200fa0bcc00f046a09cc130417186ba05e202ec13502e1002e00580b10011002e02e80b1001505e613d81f904c905de0bf842c82ab0a0c0aa416782ce05be14183e282cf132c0b38209098d0116073804482cf0f542674103818a05dc0f040b9820602e20b2c12d029103660d380d900d104ae065802e8207004c14940f3826a0e9a050c025061e0c8c190819e80cf049c1ef83db007205ac079402d82560abc035841305e2040c0168066812305d40484097850a094c2098066811f0d8404740698486025a020c0690081019e0338040812f0914020400b8016025a004c009012d01f6158841b014201f20b1c36b093d0576061822082af132c25e84db093a0fac27840a58432077c0ee80a5020a00da089c2e505d60b44014408b81160f7205bc0b70225050e0a18495094e05a425c415586a2150a0a7c3d509b1005e00b814f0a2904be09783f1063611f20a9c04901820b3c108414f86f6140a03ec07d05c9050e0b1815d095504be1c2840c817302e4266837f09f904b6096812f008104ee18d8558826b0b4409a413987020aca09ac2d30005043e006823a81ab0d5415440d185ba000a028c051008e043a05dc0d501760342094c27709ea128413a84ea82070a8409440fd884206fa022c301082e0ca2021c0c104b6077a020c041008a010c00140ef8592077a04cc1df03c20264081402780ee0fa42b2816e800f0e142084005847607a41824003800a001c0018027029e03bc057813481df0e6c1948302817703f407740af86ae0c12038c37f011602ec0dd82c700ea01c40574137817e0abc085854682570abc1294117841e0854173410986aa0da2083c24303de095c01082fa81e703d40c640e589b612f424e83cb0995035e03b834d04e21132065c5550806071c08b409f81ca046c0794091866e07ac0a9408f868a0d0a038c3ed06dd017e25f8161095d016e26584bd0372136a02cc1650a4a12c2026c3b902ce124a012c025061900fe142842e805b035c17b4023867a0dc2009c01305aa0d5c1208387005a008c01f82a3054a016c084809f049a099a01fc24106760a3c14883b500e2017c02c81550781008e1c3835704820cec16a803f0272008c0f7804c805b05e4009402586560c2a009c35704820e1c0168013053e055c02d828e8027004c1c3835704820cec016802500b60a3c14a82a70546017c2398109009207bc047405b844a079c17a819704d5004e016802506ae004c1208387054a06ac147805b044a079a047c03d008101c600680cb072e083417d405b84820a441448059011e041a012c35704820e1c02d81ef007e009419d405b805a0d5c1c3804d848200fc17a810906760e44048802582720092016c2d905ae0d5c0388229045607ec054401384820e1c00982d50a76070c0fc81f7005a027c102823d006608ca016c2d5038607dc0fc827d069e09041c38137005a09a2009c2ab04120d3c1208387075a0cec009805b03de01c40eb823d00be0132038c2d705b201c202dc24102120be415181430196095c02d813a80270e1c1a78241067604dc0d2812b027200940f7810905ea0a8c0c38257032e004a0ebc32503ad04de09b8536855705ec1d6422f81ce0142115c2d705b2001a087c2ab022a043a105c1cb049501c6038822881f308ac11782fe812703e40cc402d8716024c016820b05c1044e1148113022e0c02012c025004e0c12095c12b0a6d08a6182811505fd01361a88071009a0d9a112c229044a0bfa20bc301045a0c121b3c071004a0c12135c10905ea083401b410985f2042417a4023804e008c13542ab829e0142154c17b06cd08f614a823d0521036e06d82f6821f043c0794197806600c418e40f9832e03e20d2c2ab055206921f5c5610aca0f2a0d4c56503510db62528561098901ee05b807a81230e2c04840ed864e03b2159c36d05660b2203dc04700f503b61af80ec824b04941f543c585a611ba1d9c12307650a061ba828080f30b4c03c411f82ea047a1c8c21907890d8e007853c83b7003c1b1416383b6058a19ec39106790aa61c182a882cb04f40b2427786c209da201c35f0a510f4e1ab84368043042c01043ad869e0d9a0b1c15d02c6124a0ebc1d707590f2e0938163079505760ae815f092d055e12082a502ad0e461e883d30a110cf619e84da85530c64154839087ff133c1e184d287df14441e18514813f0a3c04f8294875f072c0e683ae872f) (ReplayFast.packedGroup 6 0x34e02e80d309790376099805c81ab01741e183b7098604e426240d385c6023c06683cf048d03460af800a808b0d7c02240cf8736023a004c12101c6002402e401f862e0c5400f406980d20c4c02840cd895e003405983d10955030e1ab80dd074d02ce05980c3095d00be0e480d9005d030e00683cf095902ce09c80b281830e0c060406786fa019a052c03302b9008601080a4816703c400640b187fe038a054c3ef00d101661a4814a8037006c02c40a180360ab204ec01b0251008e00d80228137006c1d7409580360af2049c01b03a9023e00d808e811b006c13f4081803606f203fc01b037d01ee00d850a80d3006c289405d80361302028c01b0a31011e00d851e807b006c2754013803613d2006c01b0961002e00d84a08013014400681d102620e24004803d0016024c08880ce8017004c0058031013a158c0a6403d83a204c41ad8159064a0452004c00d03a204c41c4835b00260024066803d02b100260ca8009033100f6103800d87120d6c024804700ba02c403f8095001a00f202ec1d102620e241ad815900ba0d4c03d80b3019a033a02ec35b026207440ac82fd0805005e00b80130135016e00d805d037d01461ad842480770344061401b86a215240b783770142089c060838102ee01a4255805106d6050c00d854b09ae0d3424b807700b609c4226840f07fa00ec07080d506a202a41ac823a80d3016c0bb854b01aa059c028816f06c202040a5801307aa01a2040c37900b501461b5805080e3004c060405b8a9605bc27880eb0102136c21c80d502ce0d440a3801301820dfc11a850706ca034c2af826d0036016c07281e3095a055c03b834d07f20fec0cd807105860fb41f0818d031e03dc04684e703ea019a075c16f06d6127206ac10501a9038e0b384d0805708040ff802a81a30f4c06840c387020f4c1ab83a7039a05cc0014009813a0022060c4ff018613ec06083cf0a01030e0608501018613641e884fe818713fc06180c10a020f0c28140c38272038c2824025859203bc0ee80c30049038e06083b70a01037e062828505d1031e1ab820b078a037c06340d986ae0cdc06c820b078a037e192800280fb00cc13d807c81bb092c09a401b82de082400d40d986660cdc06340d78242043206ac2090141034e0bd80ed021208bc143801081930e34097820905bd01462aa840302f6039c116801100a103060a384ff033e13ec104814e817b0e041c9839505720bc2047c343011e0dca04cc381013102d61ab80b4814f0b241cc409981320bc415c83e48143074c0cf8278800b00140534069895e0eec06b400586be01a411f80eb000901b6036817d014102a6198806901c6043a050c0dd01b102661c0854707260adc16440958262000c0e78092805701ac00f4019803200ac06f4067803200ac033408b805600640504089805600640b5408380320f6a03cc01907bd01ae00c83d6807300640158038803f00ac1ec401b897a12e41ea84be80330064231801b08ce0f0c230401d847e01e200dc01908c6006c22f83cf08c1006e00d8453027211a400c8463076e118200dc01908c60f44230401988aa152c22b801904ea006a00cc01900370dac2244019803211a42a5845700360b04035401b8a96115c00c84690696006c00f82630816101400e844b02aa022c22f401d803e152c22b801d0ae6113c041814908bd020e00c8469077a118200cc54b08ae0d4400c801b003e004c0cf845b08be08d4044826f04ba102c207840507ce022c0c382090896112422981690105022e00c801f08c208c408081fc81130afc035c147033e117a015c06b090e00ac1048474805701ac243802b090501ae0358482805b0a140164079859605c2035c3c307a20edc1e7848b08ea123c09c847e80570efc1ea81a4804b047401b4001804a000404a4025804a0e3400082bc804b0004012851901160dd40d081890056144c0ad842706820e3409e8313071e01e414b8335066e022425080c5007e0a1409a839f04a607840ef806b023206d2044c15b02be111c260402b8002009428c808b07e6109c1ba81a10682048c0a08061005602241c783130a25022614b841a80570fcc0d0834102460504030813f0002009428c80130a02022c1f6842706ea00ac189838f052e0a6c03c833504ae0264054804b043601740db820301f60222054c3af068e0c1c02e4099864e0e74192800301820b9c08b802880f30d5c07980c7064a0eba015c0250002144a012c02507861442012c08b071a04f40c483c3004a056c0b0816d097e127c0e480c5020602640ef811f023a01e40da813500060174055822305cd009600983410342109c1e184ff0876003c0458163082a0fb41f98375024604fc0a08165071e0a6c14e80bd005603ec0c68191036e0a34012831f06ae02a402e40bd802613fc14b843b08c2018409183410346022c00083ed06ea0e3405e832d05de0f7c031849f018a0a1407e8113041e0962063c3a50746072c09a408b80020b7a044c001087a118c0b183ed04060a0407a8089011502f614580bd018e0eca000c0010026041c1f182830a1e0f3410484e2800300041f18183033e13ec1a783cd0a92136205bc0f9016d00061f18183069e067c06a81a7053209f4143845f087212f4278849d09ce08d41a0837502460d3419683f302be04fc06480d30342))) (q (q (ReplayFast.packedGroup 5 0x12fc00f849f00ee14e402981f301c202ba024c039000600ca01fc0c7066a00fc04b813501d202d200fc17f003b012406d4003818e0cd4166827b003a0aec0a9800303f60f1a003c007003d011e0038178800b00141d04045800a065a021c0050161010600280a88077001404a4039800a024a01ac005011900ce002807e80630014220402d800a130a014c005008d009e00284a2804b001428d4023800a13b200cc00509ed005e003838e802b056c223801a8013048c0044007802e00160118019000a02640a540058736009400c8013000a005402e800d003604840138235058a033c003802d01c6002c04e81c10065009e1cd8029011d0016012802302ea039c01380cb080605440488401000a004404381e5010a0952012c03104f60092018c0230076023a00cc02301320062015c3f30472018c21a818b00ad009e0ba809f00890066047801904da009601182b3066a0abc12880a503e2009a00fc06b003e020c03c812700ce00e4044819d01ae03d40c9802b0049006601182b3066e04ac1578023003208fc13d825103e201f4013c2f1014d00660148023055e01cc05c8015003609240168027006200641db85168033006411a83b709f1006600d800f01aa0edc22184f9096a13bc252833f061201dc1b18179083e107417682ef07ee101c086836d003201e40318450804f147425f84cf09e6127c0e08026805b008c1598335005900ce09d856080630edc26a402980460304159402580aa02b404540238046041400a80a1017e04dc20c81b301460abc1c080c306ae15441ab8029016e0b9a010c06f046e06140f881ef006e02ec020401b804a0084018801b006a010c019807a8087010c02c8025077a0142021c0dd006b009400d80470126032402180310036009402380c9018a024c0ad804b03be078401a811d023600dc02d813501560c9421f404b804a006c049809b064a009402380c90126006c018804b0126009400d809b043e013a025c09b05a2037a021c389018d009601280d280670abc142854d03e2029a018c0d3009a0344006402181a60084012c161019a00c425a40218042024c069800d02be002c012801b02b60bc418c81ad00660ad40c0811b000600a40214033811e008600d80330036009404d80d3001a057c005815b00fe03140f08021023604d4173821300510096069801b004a03340b0815f001600cc03f82d102fe012608e810b030100ce17881ad0179009601282e3011d009602c802500630edc02f4025804a0bc4049402580f6006c0ad803300620c7402580490566076401240d381a612fa06ec0990035034e02e801b01ba034c09c83b700b1) (ReplayFast.packedGroup 3 0xa400680c70712038c000840907f20684004806901b20d5c01a800b002e10ac1fa814100c2001c0638335003a0eaa005c03900e200140198003002608d401e8029001a031c1c480e3000210241fc80d906ae0a5c01f8007801604ac02e80770a72014c0f98144800b00cc01c80d9002a00d4024802500460c2401980390006006413981db083a101c1fb841f082a0fb41f980410166031c1c48043024601c402382ef05da08d401880d906ae003c07f812b026a00b400f8027000a01d403b8065043a00ac0034049807201c41e1804909e608d401980c70712010c059800108120fe406c8357001e13a407f812b026a)) (q (ReplayFast.packedGroup 1 0x85c0f78011006e04b4010810b0ae1000601d8001003600cc0178038800300e401980d9000600040958080800300e403880050066000c0098235007a) (ReplayFast.packedGroup 0 0x208dc0c2806d008a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2361620 : (runProg 5 (evenMask 217) (s2361620,get4 s2361620 0) p2361620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h64 h84 h100 h106 h114 h115 h117 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2361620 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1869,Z3613,(R (R u1 Z18 1) u5 5)⟩,⟨Z527,Z2255,Z4000,Z527⟩,⟨(R u70 Z1095 70),(R (R u115 (R Z2642 u113 113) 115) u116 116),Z4137,(R u70 Z1095 70)⟩,⟨(R u84 Z1418 84),(R u121 Z3132 121),(R u84 Z1418 84),(R u84 Z1418 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1993 71),Z3861,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z670 70),Z2358,Z4029,(R u70 Z670 70)⟩,⟨(R u57 Z1220 57),Z2809,Z4166,(R u57 Z1220 57)⟩,⟨Z1488,Z3257,Z1488,Z1488⟩⟩,⟨⟨(R u71 Z308 71),(R u121 (R u106 Z2096 106) 121),Z3935,(R u71 Z308 71)⟩,⟨Z775,Z2388,Z4074,Z775⟩,⟨Z1292,(R u57 Z2953 57),Z1292,Z1292⟩,⟨Z1547,(R u64 Z3274 64),Z1547,Z1547⟩⟩,⟨⟨Z421,Z2194,(R Z3971 u120 120),Z421⟩,⟨Z898,Z2432,Z4100,Z898⟩,⟨Z1379,Z3052,Z1379,Z1379⟩,⟨(R Z1638 u128 128),Z3327,(R Z1638 u128 128),(R Z1638 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1938 70),Z3718,(R u65 Z31 65)⟩,⟨Z590,(R Z2274 u100 100),Z4010,Z590⟩,⟨(R u70 Z1102 70),Z2664,(R Z4143 u120 120),(R u70 Z1102 70)⟩,⟨Z1428,(R u121 Z3144 121),Z1428,Z1428⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z2000 71),Z3875,(R Z189 u100 100)⟩,⟨(R u70 Z677 70),Z2363,Z4049,(R u70 Z677 70)⟩,⟨(R u121 Z1246 121),(R (R Z2856 u117 117) u120 120),(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨Z1520,(R Z3261 u128 128),Z1520,Z1520⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z2109 121),Z3943,(R u71 Z312 71)⟩,⟨(R u1 Z802 1),Z2411,Z4081,(R u1 Z802 1)⟩,⟨(R Z1320 u122 122),(R u57 Z3003 57),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨Z1567,(R u64 Z3278 64),Z1567,Z1567⟩⟩,⟨⟨(R u106 Z457 106),Z2220,Z3977,(R u106 Z457 106)⟩,⟨(R u115 Z937 115),(R Z2486 u128 128),(R (R Z4109 u100 100) u120 120),(R u115 Z937 115)⟩,⟨Z1387,(R (R Z3101 u122 122) u128 128),Z1387,Z1387⟩,⟨(R u65 Z1681 65),Z3384,(R u65 Z1681 65),(R u65 Z1681 65)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u70 Z1946 70),Z3763,(R u70 (R u65 Z62 65) 70)⟩,⟨Z616,Z2325,Z4014,Z616⟩,⟨(R u71 Z1152 71),Z2753,(R (R Z4158 u117 117) u120 120),(R u71 Z1152 71)⟩,⟨Z1453,(R (R Z3205 u122 122) u128 128),Z1453,Z1453⟩⟩,⟨⟨(R u70 Z277 70),Z2028,Z3908,(R u70 Z277 70)⟩,⟨(R u71 Z723 71),(R u106 Z2368 106),Z4060,(R u71 Z723 71)⟩,⟨(R u121 Z1255 121),(R u121 Z2937 121),(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1526,(R u64 Z3266 64),Z1526,Z1526⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u106 Z2164 106) u122 122),Z3950,(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z840 u113 113),Z2416,Z4087,(R Z840 u113 113)⟩,⟨Z1369,(R u121 (R u115 Z3027 115) 121),Z1369,Z1369⟩,⟨Z1573,(R u64 Z3282 64),Z1573,Z1573⟩⟩,⟨⟨Z468,Z2230,Z3986,Z468⟩,⟨(R (R u84 Z1001 84) u116 116),(R (R Z2511 u50 50) u51 51),Z4124,(R (R u84 Z1001 84) u116 116)⟩,⟨Z1402,(R u57 Z3110 57),Z1402,Z1402⟩,⟨(R u114 (R u106 Z1736 106) 114),Z3462,(R u114 (R u106 Z1736 106) 114),(R u114 (R u106 Z1736 106) 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1951 70),Z3835,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z661 70),Z2332,(R Z4020 u100 100),(R u70 Z661 70)⟩,⟨Z1191,(R u114 Z2796 114),(R Z4162 u120 120),Z1191⟩,⟨Z1480,(R (R Z3210 u122 122) u128 128),Z1480,Z1480⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z2080 57),Z3923,(R u7 (R Z298 u5 5) 7)⟩,⟨Z735,(R u106 Z2374 106),Z4064,Z735⟩,⟨(R u121 Z1261 121),(R u121 Z2944 121),(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1535,(R u64 Z3270 64),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z399 65),(R (R u106 Z2169 106) u122 122),Z3960,(R u65 Z399 65)⟩,⟨(R u114 Z880 114),Z2424,Z4093,(R u114 Z880 114)⟩,⟨Z1374,(R u121 Z3037 121),Z1374,Z1374⟩,⟨Z1586,Z3318,Z1586,Z1586⟩⟩,⟨⟨Z506,Z2243,(R Z3992 u100 100),Z506⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z4131,(R (R Z1053 u69 69) u117 117)⟩,⟨Z1408,(R u57 Z3118 57),Z1408,Z1408⟩,⟨(R u115 Z1789 115),Z3574,(R u115 Z1789 115),(R u115 Z1789 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1883,Z3620,(R u65 Z25 65)⟩,⟨Z552,(R u106 Z2261 106),(R Z4007 u120 120),Z552⟩,⟨(R u70 Z1097 70),(R (R u115 (R Z2643 u113 113) 115) u116 116),Z4138,(R u70 Z1097 70)⟩,⟨(R u84 Z1419 84),(R u121 Z3137 121),(R u84 Z1419 84),(R u84 Z1419 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1994 71),Z3863,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z673 70),(R u106 Z2360 106),Z4030,(R u70 Z673 70)⟩,⟨(R u57 Z1223 57),Z2810,Z4167,(R u57 Z1223 57)⟩,⟨Z1511,(R Z3258 u128 128),Z1511,Z1511⟩⟩,⟨⟨(R u71 Z309 71),(R u121 (R u106 Z2098 106) 121),Z3937,(R u71 Z309 71)⟩,⟨Z781,Z2393,Z4075,Z781⟩,⟨Z1297,Z2999,Z1297,Z1297⟩,⟨Z1564,(R u64 Z3275 64),Z1564,Z1564⟩⟩,⟨⟨Z424,Z2195,Z3973,Z424⟩,⟨(R u115 (R u84 Z928 84) 115),Z2435,Z4101,(R u115 (R u84 Z928 84) 115)⟩,⟨Z1381,Z3076,Z1381,Z1381⟩,⟨(R Z1639 u128 128),Z3372,(R Z1639 u128 128),(R Z1639 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1940 70),Z3721,(R u65 Z32 65)⟩,⟨Z596,Z2283,Z4011,Z596⟩,⟨(R u70 Z1103 70),Z2723,Z4144,(R u70 Z1103 70)⟩,⟨Z1431,(R u121 Z3150 121),Z1431,Z1431⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z2002 71),Z3876,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z679 70),Z2365,Z4050,(R u70 Z679 70)⟩,⟨(R u121 Z1249 121),(R u57 Z2923 57),(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1522,(R Z3262 u128 128),Z1522,Z1522⟩⟩,⟨⟨(R u71 Z313 71),(R u106 Z2150 106),Z3947,(R u71 Z313 71)⟩,⟨(R u65 Z826 65),Z2413,Z4082,(R u65 Z826 65)⟩,⟨(R Z1321 u122 122),(R u57 Z3011 57),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1569,(R u64 Z3279 64),Z1569,Z1569⟩⟩,⟨⟨(R u106 Z460 106),Z2222,Z3978,(R u106 Z460 106)⟩,⟨(R u115 Z939 115),(R Z2487 u128 128),(R Z4110 u100 100),(R u115 Z939 115)⟩,⟨Z1388,(R (R Z3102 u116 116) u122 122),Z1388,Z1388⟩,⟨(R Z1687 u113 113),Z3385,(R Z1687 u113 113),(R Z1687 u113 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u70 Z1947 70),Z3774,(R u70 (R u65 Z66 65) 70)⟩,⟨Z625,Z2327,Z4016,Z625⟩,⟨(R u71 Z1153 71),Z2755,(R Z4159 u117 117),(R u71 Z1153 71)⟩,⟨Z1454,(R (R Z3206 u122 122) u128 128),Z1454,Z1454⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z2060 u100 100) u120 120),Z3910,(R u70 Z278 70)⟩,⟨(R u71 Z727 71),Z2369,Z4061,(R u71 Z727 71)⟩,⟨(R u121 Z1257 121),(R u121 Z2938 121),(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1528,(R u64 Z3267 64),Z1528,Z1528⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R u106 Z2166 106) u122 122),Z3953,(R u71 (R u70 Z345 70) 71)⟩,⟨Z845,Z2418,Z4088,Z845⟩,⟨Z1370,(R u121 Z3028 121),Z1370,Z1370⟩,⟨Z1578,(R u64 Z3283 64),Z1578,Z1578⟩⟩,⟨⟨Z474,Z2231,Z3988,Z474⟩,⟨(R (R u84 Z1002 84) u116 116),(R u114 Z2586 114),(R Z4128 u120 120),(R (R u84 Z1002 84) u116 116)⟩,⟨(R u84 Z1403 84),(R u57 Z3111 57),(R u84 Z1403 84),(R u84 Z1403 84)⟩,⟨Z1746,Z3564,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1958,Z3854,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z664 70),Z2337,Z4022,(R u70 Z664 70)⟩,⟨(R u84 Z1194 84),(R u114 Z2797 114),(R Z4163 u120 120),(R u84 Z1194 84)⟩,⟨Z1482,Z3211,Z1482,Z1482⟩⟩,⟨⟨(R u71 Z301 71),(R u57 Z2081 57),(R Z3931 u120 120),(R u71 Z301 71)⟩,⟨Z745,Z2379,Z4067,Z745⟩,⟨Z1263,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z1263,Z1263⟩,⟨Z1537,(R u64 Z3271 64),Z1537,Z1537⟩⟩,⟨⟨(R u65 Z402 65),Z2191,Z3961,(R u65 Z402 65)⟩,⟨(R u114 (R u84 Z884 84) 114),Z2425,Z4094,(R u114 (R u84 Z884 84) 114)⟩,⟨Z1375,(R u121 Z3038 121),Z1375,Z1375⟩,⟨Z1587,Z3319,Z1587,Z1587⟩⟩,⟨⟨Z510,(R u106 Z2250 106),Z3996,Z510⟩,⟨(R u6 Z1063 6),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z4132,(R u6 Z1063 6)⟩,⟨(R u84 Z1410 84),(R u57 Z3122 57),(R u84 Z1410 84),(R u84 Z1410 84)⟩,⟨(R Z1794 u100 100),Z3578,(R Z1794 u100 100),(R Z1794 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1901 u69 69) u117 117),Z3656,(R u65 Z26 65)⟩,⟨Z555,(R u106 Z2262 106),(R Z4008 u120 120),Z555⟩,⟨(R u70 Z1099 70),(R (R u115 (R Z2644 u113 113) 115) u116 116),Z4139,(R u70 Z1099 70)⟩,⟨Z1420,(R u121 Z3138 121),Z1420,Z1420⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1997 71),Z3868,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z674 70),(R u106 Z2361 106),Z4031,(R u70 Z674 70)⟩,⟨(R u57 Z1226 57),(R u115 Z2849 115),(R u57 Z1226 57),(R u57 Z1226 57)⟩,⟨Z1516,(R Z3259 u128 128),Z1516,Z1516⟩⟩,⟨⟨(R u71 Z310 71),(R u121 (R u106 Z2100 106) 121),Z3938,(R u71 Z310 71)⟩,⟨Z784,Z2394,Z4076,Z784⟩,⟨(R Z1317 u122 122),(R u57 Z3000 57),(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨Z1565,(R u64 Z3276 64),Z1565,Z1565⟩⟩,⟨⟨Z433,Z2217,Z3974,Z433⟩,⟨(R u115 (R u84 Z931 84) 115),(R Z2484 u128 128),(R Z4103 u100 100),(R u115 (R u84 Z931 84) 115)⟩,⟨Z1382,(R (R (R Z3099 u116 116) u122 122) u128 128),Z1382,Z1382⟩,⟨(R u65 Z1670 65),Z3373,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1941 70),Z3722,(R u65 Z33 65)⟩,⟨Z599,Z2285,Z4012,Z599⟩,⟨(R u7 Z1127 7),Z2724,Z4145,(R u7 Z1127 7)⟩,⟨Z1450,Z3158,Z1450,Z1450⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z2003 71),Z3881,(R u70 Z271 70)⟩,⟨(R u7 Z697 7),(R u106 Z2366 106),Z4055,(R u7 Z697 7)⟩,⟨(R u121 Z1251 121),(R u57 Z2929 57),(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1523,Z3263,Z1523,Z1523⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u106 Z2154 106),Z3948,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u65 Z830 65),Z2414,(R Z4085 u117 117),(R u65 Z830 65)⟩,⟨Z1345,(R u57 Z3015 57),Z1345,Z1345⟩,⟨Z1570,(R u64 Z3280 64),Z1570,Z1570⟩⟩,⟨⟨(R u106 Z463 106),Z2223,Z3980,(R u106 Z463 106)⟩,⟨(R u115 Z942 115),(R u57 Z2505 57),(R Z4111 u100 100),(R u115 Z942 115)⟩,⟨Z1391,(R (R (R Z3104 u116 116) u122 122) u128 128),Z1391,Z1391⟩,⟨Z1693,Z3403,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u70 Z1949 70),Z3803,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z627 u69 69),Z2328,Z4017,(R Z627 u69 69)⟩,⟨(R u71 Z1155 71),Z2756,(R Z4160 u117 117),(R u71 Z1155 71)⟩,⟨Z1476,(R (R Z3207 u122 122) u128 128),Z1476,Z1476⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z2076 57),Z3920,(R u70 Z279 70)⟩,⟨(R u71 Z729 71),Z2371,Z4062,(R u71 Z729 71)⟩,⟨(R u121 Z1258 121),(R u121 Z2940 121),(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨Z1532,(R u64 Z3268 64),Z1532,Z1532⟩⟩,⟨⟨(R u1 Z379 1),(R (R u106 Z2167 106) u122 122),(R Z3955 u100 100),(R u1 Z379 1)⟩,⟨(R u84 Z872 84),Z2420,Z4089,(R u84 Z872 84)⟩,⟨Z1372,(R u121 Z3029 121),Z1372,Z1372⟩,⟨Z1579,(R u64 Z3284 64),Z1579,Z1579⟩⟩,⟨⟨Z481,Z2232,Z3989,Z481⟩,⟨Z1019,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z4129,Z1019⟩,⟨(R u84 Z1406 84),(R u57 Z3112 57),(R u84 Z1406 84),(R u84 Z1406 84)⟩,⟨Z1748,Z3566,Z1748,Z1748⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1976 7),Z3858,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z667 70),Z2339,Z4024,(R u70 Z667 70)⟩,⟨(R u84 Z1200 84),(R (R Z2803 u117 117) u120 120),(R Z4164 u120 120),(R u84 Z1200 84)⟩,⟨Z1486,Z3251,Z1486,Z1486⟩⟩,⟨⟨(R u71 Z302 71),(R u57 Z2083 57),Z3933,(R u71 Z302 71)⟩,⟨Z758,Z2382,Z4069,Z758⟩,⟨Z1269,(R u57 Z2947 57),Z1269,Z1269⟩,⟨Z1545,(R u64 Z3272 64),Z1545,Z1545⟩⟩,⟨⟨(R u65 Z405 65),Z2192,Z3962,(R u65 Z405 65)⟩,⟨(R u114 (R u84 Z886 84) 114),Z2427,(R Z4098 u120 120),(R u114 (R u84 Z886 84) 114)⟩,⟨Z1376,(R u121 (R u115 Z3039 115) 121),Z1376,Z1376⟩,⟨(R Z1635 u128 128),Z3320,(R Z1635 u128 128),(R Z1635 u128 128)⟩⟩,⟨⟨Z516,(R u106 Z2252 106),Z3998,Z516⟩,⟨(R u70 Z1086 70),(R u115 Z2639 115),(R Z4135 u117 117),(R u70 Z1086 70)⟩,⟨(R u84 Z1415 84),(R u57 Z3123 57),(R u84 Z1415 84),(R u84 Z1415 84)⟩,⟨Z1821,Z3579,Z1821,Z1821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1902 u69 69) u117 117),Z3716,(R u65 Z27 65)⟩,⟨Z562,(R u106 Z2265 106),Z4009,Z562⟩,⟨(R u70 Z1100 70),(R u115 (R Z2646 u113 113) 115),(R Z4142 u117 117),(R u70 Z1100 70)⟩,⟨(R u84 Z1421 84),(R u121 Z3143 121),(R u84 Z1421 84),(R u84 Z1421 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1999 71),Z3874,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z676 70),(R u106 Z2362 106),Z4048,(R u70 Z676 70)⟩,⟨(R u57 Z1229 57),(R u115 Z2850 115),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1517,(R Z3260 u128 128),Z1517,Z1517⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z2107 121),Z3942,(R u71 Z311 71)⟩,⟨(R u1 Z798 1),Z2395,Z4077,(R u1 Z798 1)⟩,⟨(R Z1319 u122 122),(R u57 Z3002 57),(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1566,(R u64 Z3277 64),Z1566,Z1566⟩⟩,⟨⟨(R u106 Z451 106),Z2219,Z3975,(R u106 Z451 106)⟩,⟨(R u115 (R u84 Z933 84) 115),(R Z2485 u128 128),(R Z4105 u100 100),(R u115 (R u84 Z933 84) 115)⟩,⟨Z1385,(R (R (R Z3100 u116 116) u122 122) u128 128),Z1385,Z1385⟩,⟨(R u65 Z1673 65),Z3375,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1944 70),Z3724,(R (R u65 Z34 65) u69 69)⟩,⟨Z610,Z2323,Z4013,Z610⟩,⟨(R u71 Z1146 71),Z2725,Z4146,(R u71 Z1146 71)⟩,⟨Z1451,Z3183,Z1451,Z1451⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z2004 71),Z3902,(R u70 Z273 70)⟩,⟨Z709,(R u106 Z2367 106),(R Z4059 u120 120),Z709⟩,⟨(R u121 Z1252 121),(R u121 Z2935 121),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1525,(R u64 Z3265 64),Z1525,Z1525⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u106 Z2161 106),Z3949,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u65 Z832 65),Z2415,(R Z4086 u120 120),(R u65 Z832 65)⟩,⟨Z1346,(R u121 Z3026 121),Z1346,Z1346⟩,⟨Z1572,(R u64 Z3281 64),Z1572,Z1572⟩⟩,⟨⟨(R u106 Z466 106),Z2228,Z3984,(R u106 Z466 106)⟩,⟨(R (R u84 Z1000 84) u116 116),(R u57 Z2506 57),(R Z4112 u100 100),(R (R u84 Z1000 84) u116 116)⟩,⟨Z1394,(R u57 Z3106 57),Z1394,Z1394⟩,⟨(R u114 (R u106 Z1727 106) 114),Z3439,(R u114 (R u106 Z1727 106) 114),(R u114 (R u106 Z1727 106) 114)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1950 70),Z3830,(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z628 u69 69),Z2329,Z4019,(R Z628 u69 69)⟩,⟨(R u71 Z1156 71),Z2757,(R Z4161 u117 117),(R u71 Z1156 71)⟩,⟨Z1477,(R Z3209 u122 122),Z1477,Z1477⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2078 57),Z3922,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z732 71),(R u106 Z2372 106),Z4063,(R u71 Z732 71)⟩,⟨(R u121 Z1260 121),(R u121 Z2941 121),(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨Z1534,(R u64 Z3269 64),Z1534,Z1534⟩⟩,⟨⟨Z391,(R (R u106 Z2168 106) u122 122),Z3959,Z391⟩,⟨(R u114 Z878 114),Z2422,Z4092,(R u114 Z878 114)⟩,⟨Z1373,(R u121 (R u115 Z3036 115) 121),Z1373,Z1373⟩,⟨Z1581,Z3317,Z1581,Z1581⟩⟩,⟨⟨Z484,Z2233,Z3990,Z484⟩,⟨Z1022,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z4130,Z1022⟩,⟨Z1407,(R u57 Z3116 57),Z1407,Z1407⟩,⟨(R u115 Z1786 115),Z3572,(R u115 Z1786 115),(R u115 Z1786 115)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1991 71),Z3859,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z668 70),(R u106 Z2356 106),(R Z4028 u120 120),(R u70 Z668 70)⟩,⟨(R Z1213 u120 120),Z2806,Z4165,(R Z1213 u120 120)⟩,⟨Z1487,Z3253,Z1487,Z1487⟩⟩,⟨⟨(R u71 Z303 71),(R u121 (R u106 Z2093 106) 121),Z3934,(R u71 Z303 71)⟩,⟨Z772,Z2383,(R Z4073 u120 120),Z772⟩,⟨Z1291,(R u57 Z2950 57),Z1291,Z1291⟩,⟨Z1546,(R u64 Z3273 64),Z1546,Z1546⟩⟩,⟨⟨(R u65 Z411 65),Z2193,Z3963,(R u65 Z411 65)⟩,⟨(R u114 Z889 114),Z2430,Z4099,(R u114 Z889 114)⟩,⟨Z1378,(R u121 (R u115 Z3040 115) 121),Z1378,Z1378⟩,⟨(R Z1636 u128 128),Z3321,(R Z1636 u128 128),(R Z1636 u128 128)⟩⟩,⟨⟨Z519,(R u106 Z2253 106),Z3999,Z519⟩,⟨(R u70 Z1091 70),(R (R u115 (R Z2641 u113 113) 115) u116 116),(R Z4136 u120 120),(R u70 Z1091 70)⟩,⟨(R u84 Z1416 84),(R u57 Z3124 57),(R u84 Z1416 84),(R u84 Z1416 84)⟩,⟨Z1860,Z3591,Z1860,Z1860⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2361620 ok2361620)
