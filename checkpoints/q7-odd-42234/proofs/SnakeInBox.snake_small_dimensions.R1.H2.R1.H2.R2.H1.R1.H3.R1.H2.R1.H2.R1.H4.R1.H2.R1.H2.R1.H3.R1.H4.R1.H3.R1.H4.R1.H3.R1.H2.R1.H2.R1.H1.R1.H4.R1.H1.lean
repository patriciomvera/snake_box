import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2465293 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104396091597) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3547567) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472891) (lf 123158724870216) (lf 139101174472891) (lf 139101174472891)) (lf 52232641372183)) (node (node (lf 1695889) (lf 1859763) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 3457393) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228421268288176160) (lf 1810525)) (node (node (lf 7896026202252887867526) (lf 70926889590849) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737416605737) (lf 17046683653) (lf 35737416605737) (lf 35737416605737)) (lf 963883583311200390) (lf 9371954918371161129118)) (node (node (lf 14832378013) (lf 3195157) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558553) (lf 17046683665) (lf 35737953558553) (lf 35737953558553)) (lf 15906513101) (lf 62129454243913))) (node (node (node (lf 172037) (lf 61030076833839) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3260747) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738356244527) (lf 14630568026) (lf 35738356244527) (lf 35738356244527)) (lf 53332287348809)) (node (node (lf 1712273) (lf 136904768684216) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 3416479) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728417) (lf 139103053766861)) (node (node (lf 88520954929301) (lf 141304358904001) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320592) (lf 13422362631) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 10805829787) (lf 3522845) (lf 10805829787) (lf 10805829787)) (node (lf 101717107875993) (lf 100066832859176) (lf 101717107875993) (lf 101717107875993)) (lf 100949364644900102929465414) (lf 136905372803241))) (node (node (node (lf 1122313) (lf 1974385) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 3391835) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405487) (lf 17046683750) (lf 106115691405487) (lf 106115691405487)) (lf 123709622509721)) (node (node (lf 86321931657363) (lf 139104060407996) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 139269) (lf 12685025453) (lf 12685025453)) (lf 15235375299) (lf 69825498701911)) (node (node (lf 50031738740763) (lf 9482770504547611443392) (lf 50031738740763) (lf 50031738740763)) (node (lf 12013838485) (lf 16912449543) (lf 12013838485) (lf 12013838485)) (lf 12175328519691929477186) (lf 9445746397715736690848)) (node (node (lf 53328528777241) (lf 3424553) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (lf 53331750395977) (lf 131407411962059))) (node (node (node (lf 1286289) (lf 141303419363561) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 3457383) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751548590) (lf 52233044189259)) (node (node (lf 47832446984211) (lf 140754602934462) (lf 47832446984211) (lf 47832446984211)) (node (lf 91277957943850287122169894) (lf 14362001413) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 981886983818403986) (lf 3383707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1396146674501730326) (lf 14362001425) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1679437) (lf 15906414757)) (node (node (lf 8265006124671624741008) (lf 3473719) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844221082) (lf 131953878499386) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855378520966094717072) (lf 68727060930605)))) (node (node (node (node (lf 1204357) (lf 9298240007368015970476) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 3162439) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021037) (lf 136352864600136) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656798742)) (node (node (lf 1433759) (lf 8658034793) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 3252619) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 68725718605901)) (node (node (lf 18143619768329) (lf 70926621089889) (lf 18143619768329) (lf 18143619768329)) (node (lf 91880723694654925561987088) (lf 1105937) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485877828) (lf 53332690051105)) (node (node (lf 8117414157133615939732) (lf 3227927) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136281) (lf 102264782405656) (lf 66524279136281) (lf 66524279136281)) (lf 8707854109071898132676) (lf 57731273269289))) (node (node (node (lf 1220741) (lf 69826438291503) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 3490127) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211743) (lf 138553095848026) (lf 35738356211743) (lf 35738356211743)) (lf 48934106505241)) (node (node (lf 1812127763) (lf 8389501021) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 3539325) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 15101304989)) (node (node (lf 119309428007063) (lf 141304224751809) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466531) (lf 14630469639) (lf 1466531) (lf 1466531)) (lf 8560262142083443769540) (lf 141302345490641)) (node (node (lf 10671579287) (lf 3277089) (lf 10671579287) (lf 10671579287)) (node (lf 12953526425) (lf 117659019165736) (lf 12953526425) (lf 12953526425)) (lf 16040730831) (lf 61030211084363))) (node (node (node (lf 6198790635083801870468) (lf 62129856913457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 3318163) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691372703) (lf 139653681234026) (lf 106115691372703) (lf 106115691372703)) (lf 15101272265)) (node (node (lf 10537312403) (lf 1720445434923434078) (lf 10537312403) (lf 10537312403)) (node (lf 15906349229) (lf 10200743941) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 102815008792731) (lf 3195139) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684927125) (lf 10200743953) (lf 12684927125) (lf 12684927125)) (lf 120410282221763) (lf 1859747)) (node (node (lf 87046200935750735069642768) (lf 3162411) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1414163272302936090) (lf 128655075131446) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553310987325458780586000) (lf 1071986469458690250))) (node (node (node (lf 1417349) (lf 141303419347177) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 3391851) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 1558297154291458122)) (node (node (lf 87421443301523) (lf 70927023841401) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 15033171973) (lf 16040468655) (lf 16040468655)) (lf 56630151012419) (lf 140202833862863)) (node (node (lf 6241361947) (lf 3244301) (lf 6241361947) (lf 6241361947)) (node (lf 105015777091735) (lf 15033171985) (lf 105015777091735) (lf 105015777091735)) (lf 5436448837) (lf 129757540286628)) (node (node (lf 2885984291) (lf 3391803) (lf 2885984291) (lf 2885984291)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (lf 14832836805) (lf 16175177963)))) (node (node (node (node (lf 1335431) (lf 62129856929839) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 3408201) (lf 11611185315) (lf 11611185315)) (node (lf 16980123837) (lf 123159664394326) (lf 16980123837) (lf 16980123837)) (lf 119311441649815)) (node (node (lf 1187857) (lf 13872528070709319761976) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 3449251) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 12839492374438441746460)) (node (node (lf 48929945346057) (lf 141304359002361) (lf 48929945346057) (lf 48929945346057)) (node (lf 106114751783081) (lf 11274616839) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 70925010214945)) (node (node (lf 4228128799) (lf 3408153) (lf 4228128799) (lf 4228128799)) (node (lf 66524279021593) (lf 119856968712216) (lf 66524279021593) (lf 66524279021593)) (lf 6376005711) (lf 66527500509225))) (node (node (node (lf 73735) (lf 132507192090799) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 3342673) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148527) (lf 131956428636256) (lf 34638576148527) (lf 34638576148527)) (lf 66526963769369)) (node (node (lf 12013707411) (lf 14020102025498287898684) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 3441023) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 16980353181)) (node (node (lf 7969714099905612644488) (lf 141303956250849) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388627) (lf 835591) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769480) (lf 141302345474257)) (node (node (lf 14966579351) (lf 3195173) (lf 14966579351) (lf 14966579351)) (node (lf 16711622809) (lf 128654135607336) (lf 16711622809) (lf 16711622809)) (lf 14966972615) (lf 1630363545496281162))) (node (node (node (lf 368657) (lf 62129454063665) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 3440993) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 105015911309487) (lf 138555109113976) (lf 105015911309487) (lf 105015911309487)) (lf 14564270233)) (node (node (lf 1253525) (lf 14093889002892771967038) (lf 1253525) (lf 1253525)) (node (lf 3288719399) (lf 12214255621) (lf 3288719399) (lf 3288719399)) (lf 13758931139) (lf 69825364451359)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366039732372) (lf 12214255633) (lf 103366039732372) (lf 103366039732372)) (lf 129206509461699) (lf 15638225093)) (node (node (lf 123708011454623) (lf 3522863) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648939) (lf 139650191573046) (lf 103916399648939) (lf 103916399648939)) (lf 123709085573321) (lf 1071985919098699946))) (node (node (node (lf 1679533) (lf 141303419314353) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 3244397) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356162593) (lf 122610379350219)) (node (node (lf 118208171548823) (lf 70927023808625) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 15704342533) (lf 12819226791) (lf 12819226791)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 6241624093) (lf 3162383) (lf 6241624093) (lf 6241624093)) (node (lf 7010591510958326464662) (lf 15704342545) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315497029) (lf 61029808136231)) (node (node (lf 11476967587) (lf 3178813) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 12885737536) (lf 68723570860077) (lf 68723570860077)) (lf 14765719748) (lf 16980484331)))) (node (node (node (node (lf 1597603) (lf 69826572574799) (lf 1597603) (lf 1597603)) (node (lf 1384613) (lf 3539273) (lf 1384613) (lf 1384613)) (node (lf 16980091037) (lf 136353804124246) (lf 16980091037) (lf 16980091037)) (lf 118761685827734)) (node (node (lf 663569) (lf 136904835801273) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 3187075) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 84628054252200188107210772) (lf 141304358969585) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607917) (lf 12482723847) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035271) (lf 106390194929471083827036192)) (node (node (lf 4228112407) (lf 3522841) (lf 4228112407) (lf 4228112407)) (node (lf 16711622839) (lf 131951596797976) (lf 16711622839) (lf 16711622839)) (lf 7449731147) (lf 16712016073))) (node (node (node (lf 1122439) (lf 140203773485231) (lf 1122439) (lf 1122439)) (node (lf 819747502366670982) (lf 3473751) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 69823216705567) (lf 15704342630) (lf 69823216705567) (lf 69823216705567)) (lf 16711885015)) (node (node (lf 801725406134829203) (lf 139104127525053) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11611234469) (lf 57349) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 7969822190145161560200) (lf 9482770506747171700960) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416606373) (lf 16107044871) (lf 12416606373) (lf 12416606373)) (lf 58829979639883) (lf 9445746397716005191888)) (node (node (lf 35736342749209) (lf 3211559) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614182553) (lf 139649252048936) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 131407546245323))) (node (node (node (lf 630789) (lf 111225898279994892218925104) (lf 630789) (lf 630789)) (node (lf 92919941079177) (lf 3539297) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866527) (lf 136904298930329)) (node (node (lf 47830433718291) (lf 141304358756543) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 12885426181) (lf 4228243499) (lf 4228243499)) (lf 1646789) (lf 105785658223678075989245982)) (node (node (lf 120409073868947) (lf 3449251) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772698647) (lf 12885426193) (lf 31339772698647) (lf 31339772698647)) (lf 1053955576194228418) (lf 15235326117)) (node (node (lf 123708011454617) (lf 3309873) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (lf 132505178579145) (lf 62129722712109))) (node (node (node (lf 647185) (lf 8892402629997261095088) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 3309935) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 70922862469153) (lf 122060556427418)) (node (node (lf 118209782145171) (lf 70927023743041) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 16643981317) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 140202699579551)) (node (node (lf 12684861595) (lf 3293455) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552431766) (lf 16643981329) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 13208364209916567142438)) (node (node (lf 12013854883) (lf 3440961) (lf 12013854883) (lf 12013854883)) (node (lf 11658900736126696652828) (lf 138551351017536) (lf 11658900736126696652828) (lf 11658900736126696652828)) (lf 120960776175764) (lf 139104127639725))))) (node (node (node (node (node (lf 286725) (lf 139104396091565) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3178821) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 13422608456) (lf 12685107373) (lf 12685107373)) (lf 1540282755513507910)) (node (node (lf 1302663) (lf 1851570) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 3482023) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228421268019740704) (lf 53332555817037)) (node (node (lf 7896026205551489900678) (lf 70926889525345) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695672361) (lf 17046741118) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 9371954918370892693662)) (node (node (lf 12684861589) (lf 3227925) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023607) (lf 17046839422) (lf 66524816023607) (lf 66524816023607)) (lf 14832738501) (lf 62129454243881))) (node (node (node (lf 303109) (lf 69826438324303) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3342667) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356244511) (lf 128657491050586) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769431)) (node (node (lf 1204243) (lf 1153058409375531192) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 3441021) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 139103053766813)) (node (node (lf 101715094462613) (lf 141304358772929) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497287824) (lf 13422878792) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 10805829783) (lf 3440927) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297257) (lf 102265856147496) (lf 136901614297257) (lf 136901614297257)) (lf 14027448523) (lf 136904835670185))) (node (node (node (lf 40134926082057) (lf 70926084202605) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 3440987) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691405471) (lf 131957099724906) (lf 106115691405471) (lf 106115691405471)) (lf 136903762043081)) (node (node (lf 10268876947) (lf 1153060608667254972) (lf 10268876947) (lf 10268876947)) (node (lf 15906250925) (lf 1187845) (lf 15906250925) (lf 15906250925)) (lf 1017924579749298371) (lf 53332690001951)) (node (node (lf 50031738707987) (lf 9482761497348356702400) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685090981) (lf 16912539772) (lf 12685090981) (lf 12685090981)) (lf 113813212455107) (lf 9445746396616225063072)) (node (node (lf 53330676293661) (lf 3457321) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371881812010) (lf 119858981978166) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62127843418185) (lf 131407411962027))) (node (node (node (lf 1417361) (lf 132507192074449) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 3506535) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751548574) (lf 52233044189211)) (node (node (lf 47832447049751) (lf 1153061708313116862) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 14362386518) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 1286173) (lf 3227913) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835849238) (lf 14362484822) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448843) (lf 129757943185604)) (node (node (lf 8265006124671490523280) (lf 3506487) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855787295844155546) (lf 136351925076026) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672) (lf 13429734148749316948012)))) (node (node (node (node (lf 1335429) (lf 1957999) (lf 1335429) (lf 1335429)) (node (lf 11342749859) (lf 3227975) (lf 11342749859) (lf 11342749859)) (node (lf 139100906021021) (lf 138551887888456) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755446259734)) (node (node (lf 1695903) (lf 8658034777) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 3375481) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 68725718605853)) (node (node (lf 31338296188951) (lf 70926621089857) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494582086001678942224) (lf 1187975) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135164195684672269221896) (lf 53332689952801)) (node (node (lf 1302559) (lf 3277079) (lf 1302559) (lf 1302559)) (node (lf 35737953443865) (lf 105563317338136) (lf 35737953443865) (lf 35737953443865)) (lf 1695823) (lf 66528037642313))) (node (node (node (lf 1351813) (lf 110621361578709332567638062) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 3178833) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956087) (lf 139652607492186) (lf 69823350956087) (lf 69823350956087)) (lf 66526426882073)) (node (node (lf 1234000593027235859) (lf 8389500989) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315234859) (lf 3359103) (lf 7315234859) (lf 7315234859)) (lf 9445602264933327044768) (lf 139103322218701)) (node (node (lf 88520954912905) (lf 141304224686305) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 14630838362) (lf 1466515) (lf 1466515)) (lf 7969930299079227113608) (lf 123710025113761)) (node (node (lf 12819095707) (lf 3359011) (lf 12819095707) (lf 12819095707)) (node (lf 16711688377) (lf 119858042454056) (lf 16711688377) (lf 16711688377)) (lf 13893198023) (lf 61030211084331))) (node (node (node (lf 7379382255801213173892) (lf 70926084202577) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 3342687) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200686117047) (lf 136355548954736) (lf 140200686117047) (lf 140200686117047)) (lf 16711950553)) (node (node (lf 1220755) (lf 1720445434923434046) (lf 1220755) (lf 1220755)) (node (lf 8707709976289488486564) (lf 10201636888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13490495683) (lf 69825364451415)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442500260) (lf 10201735192) (lf 103366442500260) (lf 103366442500260)) (lf 129206375243971) (lf 15772442819)) (node (node (lf 87046201075363972919820304) (lf 3195179) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1414164371814563866) (lf 131953610063926) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 101553901283135817486237712) (lf 1071986469458690218))) (node (node (node (lf 1679493) (lf 132507057856689) (lf 1679493) (lf 1679493)) (node (lf 128104447385737) (lf 3441003) (lf 128104447385737) (lf 128104447385737)) (lf 1581121) (lf 1558297154291458074)) (node (node (lf 100615582834835) (lf 70927023841393) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 15033475168) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 140202833862815)) (node (node (lf 4093911069) (lf 3260685) (lf 4093911069) (lf 4093911069)) (node (lf 101717107859607) (lf 15033573472) (lf 101717107859607) (lf 101717107859607)) (lf 6241787981) (lf 129757942939812)) (node (node (lf 2886000675) (lf 3440955) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026797) (lf 117660629778496) (lf 35738222026797) (lf 35738222026797)) (lf 14832836757) (lf 139104396091627)))) (node (node (node (node (lf 1597575) (lf 69826572574823) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 3424585) (lf 1351843) (lf 1351843)) (node (lf 139101174472877) (lf 14362132566) (lf 139101174472877) (lf 139101174472877)) (lf 122609976533143)) (node (node (lf 139273) (lf 141303956185305) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 3473785) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 15101305051)) (node (node (lf 48932092846103) (lf 141304359002353) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607919) (lf 11275395112) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485861384) (lf 106390194929471084095537232)) (node (node (lf 6375612447) (lf 3424537) (lf 6375612447) (lf 6375612447)) (node (lf 12953526455) (lf 123155503644696) (lf 12953526455) (lf 12953526455)) (lf 7449747535) (lf 16712081641))) (node (node (node (lf 188423) (lf 140203907735759) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 3359063) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148511) (lf 136354475212896) (lf 34638576148511) (lf 34638576148511)) (lf 66526426767385)) (node (node (lf 10403111059) (lf 141304224653533) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 3473791) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 9298167940976811278492)) (node (node (lf 7969822190145161576596) (lf 141303956250817) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824099) (lf 1106022) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 141302345474209)) (node (node (lf 14966841503) (lf 3227941) (lf 14966841503) (lf 14966841503)) (node (lf 106115288604825) (lf 131952670539816) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 1630363545496281130))) (node (node (node (lf 630801) (lf 111225898279995991999184976) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 3473761) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 105015911309471) (lf 139654620758136) (lf 105015911309471) (lf 105015911309471)) (lf 16711884953)) (node (node (lf 1286293) (lf 1720444884026638398) (lf 1286293) (lf 1286293)) (node (lf 4228259887) (lf 12214902838) (lf 4228259887) (lf 4228259887)) (lf 1614019) (lf 69825364418639)) (node (node (lf 102815008776339) (lf 3326211) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442385556) (lf 12215001142) (lf 103366442385556) (lf 103366442385556)) (lf 129207314800843) (lf 15638225061)) (node (node (lf 106113677893785) (lf 3178801) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399648923) (lf 105565599039546) (lf 103916399648923) (lf 103916399648923)) (lf 132505178595529) (lf 1941613))) (node (node (node (lf 918828892453732484) (lf 132506789224625) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 3309933) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 70922862583841) (lf 122610379350171)) (node (node (lf 118209782161559) (lf 70927023808609) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 15704563818) (lf 16040452263) (lf 16040452263)) (lf 113812943986883) (lf 140202699612367)) (node (node (lf 85837127663781805736280084) (lf 3211535) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552530086) (lf 15704662122) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315628109) (lf 1612349146718330950)) (node (node (lf 12013838499) (lf 3350935) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860061) (lf 128655746220096) (lf 68723570860061) (lf 68723570860061)) (lf 14765719700) (lf 15906726093)))) (node (node (node (node (lf 873787397950718084) (lf 69826572574767) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417381) (lf 3162443) (lf 1417381) (lf 1417381)) (node (lf 9298023808194401632412) (lf 138552827412566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 999917878962077846)) (node (node (lf 1187977) (lf 140754200363224) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 3219847) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 14832853197)) (node (node (lf 84628054252196339615170568) (lf 141304358969569) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607913) (lf 12483354682) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 106390194929469984315408416)) (node (node (lf 6375596055) (lf 3162395) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719529) (lf 136349643374616) (lf 106115288719529) (lf 106115288719529)) (lf 6375989319) (lf 16712016041))) (node (node (node (lf 1237127) (lf 1080995317913600174) (lf 1237127) (lf 1237127)) (node (lf 819750800968704134) (lf 3490135) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823216672815) (lf 16107044966) (lf 69823216672815) (lf 69823216672815)) (lf 14564384921)) (node (node (lf 1220629) (lf 140754468831452) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 1105925) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 69825498701915)) (node (node (lf 1269787) (lf 9482770506747171700928) (lf 1269787) (lf 1269787)) (node (lf 12416606357) (lf 16107233392) (lf 12416606357) (lf 12416606357)) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 53328528793625) (lf 3227943) (lf 53328528793625) (lf 53328528793625)) (node (lf 9150449853405433495704) (lf 102266795671606) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 53331750412361) (lf 131407546245291))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 128104447402149) (lf 3359079) (lf 128104447402149) (lf 128104447402149)) (lf 140200551833775) (lf 136903761928345)) (node (node (lf 30238650343447) (lf 140203773386943) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 12885991488) (lf 4228243495) (lf 4228243495)) (lf 1679557) (lf 123710025195735)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307581975) (lf 12886089792) (lf 34638307581975) (lf 34638307581975)) (lf 1053962173398221003) (lf 15906709701)) (node (node (lf 7084274890716363292816) (lf 3359031) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353741) (lf 68726792478797))) (node (node (node (lf 9961593105864873607174) (lf 9445818464107209818288) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (lf 96716463925156082222497824) (lf 999920078253801626)) (node (node (lf 118209782210711) (lf 70927023611969) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416622121) (lf 16644087928) (lf 35737416622121) (lf 35737416622121)) (lf 927851487757353094) (lf 9371954918371161194702)) (node (node (lf 14832345243) (lf 3326223) (lf 14832345243) (lf 14832345243)) (node (lf 855784546461073558) (lf 16644186232) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480331) (lf 1612349146650951718)) (node (node (lf 15235080355) (lf 3473729) (lf 15235080355) (lf 15235080355)) (node (lf 12953559227) (lf 139650862661696) (lf 12953559227) (lf 12953559227)) (lf 1761367) (lf 16980517101))))) (node (node (node (node (node (lf 548869) (lf 16980484301) (lf 548869) (lf 548869)) (node (lf 24741763391523) (lf 3195205) (lf 24741763391523) (lf 24741763391523)) (node (lf 12685107357) (lf 128656283091016) (lf 12685107357) (lf 12685107357)) (lf 1540282755513507862)) (node (node (lf 1433735) (lf 1024121) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 3506545) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96718788228420168508112928) (lf 68725987057755)) (node (node (lf 7896026205551422750854) (lf 70926889525313) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446957) (lf 139271) (lf 62126769446957) (lf 62126769446957)) (lf 48933703852103) (lf 9371950412022486253726)) (node (node (lf 14832345237) (lf 3162391) (lf 14832345237) (lf 14832345237)) (node (lf 31339772715033) (lf 92369177608216) (lf 31339772715033) (lf 31339772715033)) (lf 15906480325) (lf 66527500755017))) (node (node (node (lf 565253) (lf 69826438324271) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3359055) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956091) (lf 131956025983066) (lf 69823350956091) (lf 69823350956091)) (lf 53332287348761)) (node (node (lf 1543675923) (lf 2072701) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 3473789) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 15101305037)) (node (node (lf 119307280507029) (lf 141304224751857) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499315) (lf 14362001415) (lf 1499315) (lf 1499315)) (lf 119310502109321) (lf 141302345490649)) (node (node (lf 12819112095) (lf 3522847) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297241) (lf 105564391079976) (lf 136901614297241) (lf 136901614297241)) (lf 14027448519) (lf 1117024664621220008))) (node (node (node (lf 79790579942186610048679940) (lf 62129856946225) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 3539291) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200686117051) (lf 136355146301546) (lf 140200686117051) (lf 140200686117051)) (lf 119311441666201)) (node (node (lf 10268876947) (lf 2089087) (lf 10268876947) (lf 10268876947)) (node (lf 12684992677) (lf 1089553) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 69825498701903)) (node (node (lf 10404224882845128286226) (lf 3162371) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685090965) (lf 17046683655) (lf 12685090965) (lf 12685090965)) (lf 120410416455883) (lf 1925347)) (node (node (lf 53330676293657) (lf 3506473) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371881811994) (lf 123157516910646) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192781) (lf 131407411765419))) (node (node (node (lf 1679505) (lf 132507192074417) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 3539303) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751483038) (lf 51133398212635)) (node (node (lf 84022336846697872777953286) (lf 140203706269886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 14630469637) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 2214830107) (lf 3178765) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973036613654) (lf 14630469649) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5167996997) (lf 129757943185572)) (node (node (lf 1335331) (lf 3522871) (lf 1335331) (lf 1335331)) (node (lf 846779546229620890) (lf 138550948364346) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855446076609906933904) (lf 13429788191944845393964)))) (node (node (node (node (lf 1597573) (lf 62129856929895) (lf 1597573) (lf 1597573)) (node (lf 11342749859) (lf 3260743) (lf 11342749859) (lf 11342749859)) (node (lf 12953559213) (lf 139651399532616) (lf 12953559213) (lf 12953559213)) (lf 122610110881991)) (node (node (lf 1695919) (lf 8658034745) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 3408249) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 68725987057741)) (node (node (lf 48930482233367) (lf 70926620958785) (lf 48930482233367) (lf 48930482233367)) (node (lf 91882494649641645491191824) (lf 10200743943) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754491495030974873608) (lf 70925010329633)) (node (node (lf 2214846491) (lf 3326231) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023593) (lf 109961363914776) (lf 66524816023593) (lf 66524816023593)) (lf 5436465227) (lf 66528037642281))) (node (node (node (lf 1613957) (lf 140203907735787) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3211601) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956079) (lf 15033221216) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769417)) (node (node (lf 10134659219) (lf 8389369917) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 3383707) (lf 3288703013) (lf 3288703013)) (lf 9445602263833815416992) (lf 139103322218653)) (node (node (lf 101715094446217) (lf 141304224686273) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550856883) (lf 15033171975) (lf 12550856883) (lf 12550856883)) (lf 8560226109437932765320) (lf 123709890961617)) (node (node (lf 14966579355) (lf 3391779) (lf 14966579355) (lf 14966579355)) (node (lf 12416524441) (lf 123156577386536) (lf 12416524441) (lf 12416524441)) (lf 14966972619) (lf 59930564976683))) (node (node (node (lf 7379454313395251101828) (lf 62129856716849) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826477860678582308) (lf 3375457) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200686117039) (lf 138554572243056) (lf 140200686117039) (lf 140200686117039)) (lf 15101272217)) (node (node (lf 10537345173) (lf 1720445434923302974) (lf 10537345173) (lf 10537345173)) (node (lf 1433647) (lf 11274616837) (lf 1433647) (lf 1433647)) (lf 13490495683) (lf 52232909938719)) (node (node (lf 102814874558611) (lf 3227907) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442500244) (lf 11274616849) (lf 103366442500244) (lf 103366442500244)) (lf 129207314784459) (lf 15772442787)) (node (node (lf 106113677910169) (lf 3326251) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559979) (lf 136351656640566) (lf 105016045559979) (lf 105016045559979)) (lf 101553901350691461298487312) (lf 1071986469458493610))) (node (node (node (lf 1417373) (lf 141303419347121) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 3457387) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260921) (lf 1558296054712582170)) (node (node (lf 118207768879251) (lf 70927023841377) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 835589) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 6241394717) (lf 3293453) (lf 6241394717) (lf 6241394717)) (node (lf 105015642841239) (lf 835601) (lf 105015642841239) (lf 105015642841239)) (lf 7315529805) (lf 61029942616135)) (node (node (lf 1306066984232058915) (lf 3473723) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 35738222026781) (lf 119859653066816) (lf 35738222026781) (lf 35738222026781)) (lf 14564237461) (lf 132507057873101)))) (node (node (node (node (lf 1335443) (lf 62129856897103) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 3457353) (lf 11611218085) (lf 11611218085)) (node (lf 139101174472861) (lf 128657222615126) (lf 139101174472861) (lf 139101174472861)) (lf 122060287959238)) (node (node (lf 270353) (lf 141303956185273) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 3506553) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 123709890977997)) (node (node (lf 84626873552489231146975240) (lf 141304359002337) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 12214255623) (lf 106114751766697) (lf 106114751766697)) (lf 114912455614661) (lf 106390194929471084095537184)) (node (node (lf 2080595991) (lf 3473689) (lf 2080595991) (lf 2080595991)) (node (lf 12416639145) (lf 10201382936) (lf 12416639145) (lf 12416639145)) (lf 5302214727) (lf 16175145161))) (node (node (node (lf 319495) (lf 140203907735727) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 3408215) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705591) (lf 138553498501216) (lf 69823216705591) (lf 69823216705591)) (lf 15101272279)) (node (node (lf 12013723795) (lf 141304224653501) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 3506559) (lf 7315365933) (lf 7315365933)) (lf 5033746499) (lf 1826911)) (node (node (lf 7969822186296669536392) (lf 141303956119745) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824083) (lf 15704342535) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 141302345441489)) (node (node (lf 8191210140627843104918) (lf 3309861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184553) (lf 136350717116456) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 1630362445917274154))) (node (node (node (lf 237573) (lf 111225898279995991999184944) (lf 237573) (lf 237573)) (node (lf 89464347826477860678565896) (lf 3490145) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551866551) (lf 139654889193596) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930377)) (node (node (lf 1237015) (lf 141304358887647) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 12482723845) (lf 7449485359) (lf 7449485359)) (lf 13758963909) (lf 69825364418591)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 12482723857) (lf 1499191) (lf 1499191)) (lf 129207314768067) (lf 15906660549)) (node (node (lf 123705863938201) (lf 3211569) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399583387) (lf 109963645616186) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353743) (lf 68727060930667))) (node (node (node (lf 253969) (lf 9445818464107210014928) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 3342701) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 70922862567481) (lf 122610245001371)) (node (node (lf 100615985488019) (lf 70927023808577) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 16107044869) (lf 16040583343) (lf 16040583343)) (lf 118210990497987) (lf 140202699612319)) (node (node (lf 10805813403) (lf 3244303) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530070) (lf 16107044881) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432139) (lf 1612349146718330918)) (node (node (lf 15235063971) (lf 3375425) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311917) (lf 131954281152576) (lf 68723839311917) (lf 68723839311917)) (lf 14497120404) (lf 15906726061)))) (node (node (node (node (lf 1089541) (lf 69826438324327) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 3195211) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (lf 122060220711062)) (node (node (lf 1319057) (lf 140754200363192) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 3375485) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 16980353243)) (node (node (lf 84628054252200188107210760) (lf 141304358969537) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7084346957107568115856) (lf 12885426183) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128106595147913) (lf 123710025212121)) (node (node (lf 6375858207) (lf 3195163) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719513) (lf 138548666662936) (lf 106115288719513) (lf 106115288719513)) (lf 7449731143) (lf 15638012073))) (node (node (node (lf 1368199) (lf 1144046262788145326) (lf 1368199) (lf 1368199)) (node (lf 819750800901554310) (lf 3539287) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 69823216672799) (lf 16643981414) (lf 69823216672799) (lf 69823216672799)) (lf 123709622509769)) (node (node (lf 15944596496403) (lf 140754468831420) (lf 15944596496403) (lf 15944596496403)) (node (lf 15906218155) (lf 1089543) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 32437673631771) (lf 9482770506747171569856) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685041829) (lf 16643981319) (lf 12685041829) (lf 12685041829)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 53330676293663) (lf 3375401) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 105565330604086) (lf 1531963) (lf 1531963)) (lf 62127843434569) (lf 130307900334251))) (node (node (node (lf 630813) (lf 141303419363565) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 3408231) (lf 101716705222823) (lf 101716705222823)) (lf 140200551833759) (lf 9150593986187843141784)) (node (node (lf 47830836387863) (lf 140754603065566) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468967) (lf 13422362629) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 123710025195727)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1396149973103861798) (lf 13422362641) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1053962173263995074) (lf 15906709669)) (node (node (lf 8264866511433774596240) (lf 3408183) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 102816351084699) (lf 12483084346) (lf 102816351084699) (lf 102816351084699)) (lf 132506252353737) (lf 68726792478765))) (node (node (node (lf 1302673) (lf 9445818464106941382832) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 3408241) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288241712) (lf 120960977551514)) (node (node (lf 6715326495144419672198) (lf 70926889590897) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695688745) (lf 16912449541) (lf 62125695688745) (lf 62125695688745)) (lf 963880284776317062) (lf 8265145767599913156766)) (node (node (lf 10805813397) (lf 3391763) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 16912449553) (lf 1515577) (lf 1515577)) (lf 14027432133) (lf 1908841)) (node (node (lf 12013887651) (lf 3506497) (lf 12013887651) (lf 12013887651)) (node (lf 106115557187757) (lf 117661166649416) (lf 106115557187757) (lf 106115557187757)) (lf 52232775721031) (lf 16175177933))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16980484269) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1315075282931302404) (lf 3227973) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 16980091067) (lf 131954818023496) (lf 16980091067) (lf 16980091067)) (lf 1540279456911376406)) (node (node (lf 1695879) (lf 2039929) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 3539313) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421881) (lf 53332555816989)) (node (node (lf 1253401) (lf 70926889394241) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 1187847) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453641) (lf 1843297)) (node (node (lf 14832607389) (lf 3211543) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136297) (lf 100065759117336) (lf 66524279136297) (lf 66524279136297)) (lf 15906611405) (lf 66527500754985))) (node (node (node (lf 1122437) (lf 69826438291535) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 3457359) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356211759) (lf 136354072559706) (lf 35738356211759) (lf 35738356211759)) (lf 66526426882121)) (node (node (lf 1812111379) (lf 8658067565) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 3506557) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 16980386013)) (node (node (lf 101715094462601) (lf 141304224751841) (lf 101715094462601) (lf 101715094462601)) (node (lf 1532083) (lf 14362402902) (lf 1532083) (lf 1532083)) (lf 128107668971721) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3178785) (lf 14966595743) (lf 14966595743)) (node (lf 12953526441) (lf 109962437656616) (lf 12953526441) (lf 12953526441)) (lf 14966989007) (lf 1925227))) (node (node (node (lf 110512261243017) (lf 62129856913489) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 3178845) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372719) (lf 138554169589866) (lf 106115691372719) (lf 106115691372719)) (lf 136903762043033)) (node (node (lf 10537312403) (lf 69826438225983) (lf 10537312403) (lf 10537312403)) (node (lf 15906218149) (lf 1187973) (lf 15906218149) (lf 15906218149)) (lf 1459208065340948484) (lf 69825498701855)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416491669) (lf 17046757502) (lf 12416491669) (lf 12416491669)) (lf 129206509478091) (lf 1859779)) (node (node (lf 87045020344130017658339344) (lf 3522857) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11584834534455803985946) (lf 12214648886) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192777) (lf 129207851638955))) (node (node (node (lf 1286277) (lf 132507191877809) (lf 1286277) (lf 1286277)) (node (lf 101716168319113) (lf 3359083) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588483047582) (lf 52232909840411)) (node (node (lf 84023517546408279781031942) (lf 2105473) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 14630821978) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 1946378261) (lf 3195149) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091763) (lf 14630920282) (lf 105015777091763) (lf 105015777091763)) (lf 7315497035) (lf 127558517031076)) (node (node (lf 2617548835) (lf 3359035) (lf 2617548835) (lf 2617548835)) (node (lf 855786745484361882) (lf 139650460008506) (lf 855786745484361882) (lf 855786745484361882)) (lf 8855446076609772716176) (lf 13429788193594314162220)))) (node (node (node (node (lf 1204359) (lf 69826572574827) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 3375433) (lf 11611185315) (lf 11611185315)) (node (lf 12953559197) (lf 119861129461846) (lf 12953559197) (lf 12953559197)) (lf 122610110881943)) (node (node (lf 927837191354318982) (lf 8120901689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 3424633) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 68725987057693)) (node (node (lf 31337759301641) (lf 70926084087873) (lf 31337759301641) (lf 31337759301641)) (node (lf 132503030849709) (lf 10201653272) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 53332287299617)) (node (node (lf 2214846487) (lf 3375385) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023577) (lf 117657945423896) (lf 66524816023577) (lf 66524816023577)) (lf 5436465223) (lf 62129453998121))) (node (node (node (lf 1105927) (lf 132507192090831) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 3244369) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956063) (lf 128657893703776) (lf 69823350956063) (lf 69823350956063)) (lf 53332287234073)) (node (node (lf 10403094675) (lf 68726792364093) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 3408255) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 16980353229)) (node (node (lf 6789122479188201341064) (lf 141304224555201) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388643) (lf 15033491552) (lf 12282388643) (lf 12282388643)) (lf 8560262138234951729288) (lf 141302345474265)) (node (node (lf 12819095703) (lf 3178789) (lf 12819095703) (lf 12819095703)) (node (lf 16711622825) (lf 11275124776) (lf 16711622825) (lf 16711622825)) (lf 16040714443) (lf 61030076604459))) (node (node (node (lf 237585) (lf 62129722499121) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 3408225) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200686117023) (lf 139654083887216) (lf 140200686117023) (lf 140200686117023)) (lf 16711885001)) (node (node (lf 10537345173) (lf 14093889002892771967038) (lf 10537345173) (lf 10537345173)) (node (lf 3288719403) (lf 11275378728) (lf 3288719403) (lf 3288719403)) (lf 13758931139) (lf 69825364451407)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167016476820) (lf 11275477032) (lf 101167016476820) (lf 101167016476820)) (lf 120410416439491) (lf 15906709731)) (node (node (lf 123705863954585) (lf 3440943) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559963) (lf 138550679928886) (lf 105016045559963) (lf 105016045559963)) (lf 123709085573325) (lf 1062978719843958954))) (node (node (node (lf 1679517) (lf 141303419314385) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 3178861) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356228129) (lf 1558297154224209946)) (node (node (lf 100615985504407) (lf 70927023841345) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 1089638) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 4093878293) (lf 3326221) (lf 4093878293) (lf 4093878293)) (node (lf 105015642742935) (lf 1187942) (lf 105015642742935) (lf 105015642742935)) (lf 6241755205) (lf 61029942616103)) (node (node (lf 11208532131) (lf 3522875) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311931) (lf 123158187999296) (lf 68723839311931) (lf 68723839311931)) (lf 14832672917) (lf 132507057873069)))) (node (node (node (node (lf 1597587) (lf 62129856897071) (lf 1597587) (lf 1597587)) (node (lf 11611218085) (lf 3490121) (lf 11611218085) (lf 11611218085)) (node (lf 16980091053) (lf 131955757547606) (lf 16980091053) (lf 16980091053)) (lf 122060287959190)) (node (node (lf 401425) (lf 141303956054201) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 3539321) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 139103322218715)) (node (node (lf 84628054144109948558278664) (lf 141304359002305) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030833321) (lf 12214919222) (lf 132503030833321) (lf 132503030833321)) (lf 119310502125765) (lf 106390194929471084095471648)) (node (node (lf 4228112411) (lf 3490073) (lf 4228112411) (lf 4228112411)) (node (lf 12416639129) (lf 128653061865496) (lf 12416639129) (lf 12416639129)) (lf 6375989323) (lf 16175145129))) (node (node (node (lf 581639) (lf 140203773485263) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 3424599) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 69823216705583) (lf 139653010145376) (lf 69823216705583) (lf 69823216705583)) (lf 14564384969)) (node (node (lf 12013756563) (lf 141304224522429) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 3539327) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 53332690034775)) (node (node (lf 7969822190145161576584) (lf 141303419248833) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685090995) (lf 15704580202) (lf 12685090995) (lf 12685090995)) (lf 58829979623499) (lf 123709622460577)) (node (node (lf 1318945) (lf 3162407) (lf 1318945) (lf 1318945)) (node (lf 136902151184537) (lf 138549740404776) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 1630363545428901930))) (node (node (node (lf 368645) (lf 111225898279995991730552880) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 3514795) (lf 97318121824421) (lf 97318121824421)) (lf 140200551866543) (lf 123709622395033)) (node (node (lf 30238247673875) (lf 141304358887615) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 12483338298) (lf 3154468903) (lf 3154468903)) (lf 13758963909) (lf 105784551419033653416149022)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 12483436602) (lf 34638441930775) (lf 34638441930775)) (lf 981897982156300482) (lf 15906660517)) (node (node (lf 123708011454621) (lf 3260721) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276715) (lf 117660227125306) (lf 105015911276715) (lf 105015911276715)) (lf 123709085556937) (lf 62129722712141))) (node (node (node (lf 385041) (lf 9445818464107210014896) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 3285391) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738221944865) (lf 122060556427466)) (node (node (lf 118208171532435) (lf 70927023743073) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 16107217008) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 10537361557) (lf 3260687) (lf 10537361557) (lf 10537361557)) (node (lf 828762948696850582) (lf 16107315312) (lf 828762948696850582) (lf 828762948696850582)) (lf 13758980293) (lf 1612345848116068390)) (node (node (lf 11476983971) (lf 3408193) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311901) (lf 136352327729216) (lf 68723839311901) (lf 68723839311901)) (lf 14765555860) (lf 139104127639757)))) (node (node (node (node (lf 73733) (lf 61030076833871) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 3244363) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356244535) (lf 123159932829786) (lf 35738356244535) (lf 35738356244535)) (lf 1777753)) (node (node (lf 1450129) (lf 140754200232120) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 3391869) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197728433) (lf 14832853149)) (node (node (lf 84628054252200188107194376) (lf 141304358904033) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855234388183685070992) (lf 12886007872) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 86441664369572614550798358) (lf 3277083) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136902151184567) (lf 139648178307096) (lf 136902151184567) (lf 136902151184567)) (lf 7449862223) (lf 136905372803273))) (node (node (node (lf 1630343) (lf 1144045712696787118) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 3359067) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 16912449638) (lf 106115691405495) (lf 106115691405495)) (lf 136904298930391)) (node (node (lf 1243008891726479364) (lf 140754468700348) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11879686309) (lf 1106053) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 53332690001999)) (node (node (lf 50031738724379) (lf 9482770506746634698944) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685041813) (lf 16644104312) (lf 12685041813) (lf 12685041813)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 35736342732825) (lf 3408169) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638710399003) (lf 109963377180726) (lf 34638710399003) (lf 34638710399003)) (lf 62128917192783) (lf 130307900137643))) (node (node (node (lf 9887797121271134814212) (lf 132507192107217) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 3424615) (lf 128104984289447) (lf 128104984289447)) (lf 7084410014100092207262) (lf 1794139)) (node (node (lf 47832447000599) (lf 140754603065534) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 13422862408) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 981886983952629915) (lf 3547567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1396149973103861782) (lf 13422960712) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 1053962173398212802) (lf 15637979301)) (node (node (lf 8265006124671624773776) (lf 3424567) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844221098) (lf 128655343566906) (lf 855787295844221098) (lf 855787295844221098)) (lf 8265082710607389065360) (lf 68727060930637))) (node (node (node (lf 1433745) (lf 9445818463007429755056) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 3441009) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268288241696) (lf 122060489179290)) (node (node (lf 7895918115861830975622) (lf 70926889590881) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62126769446959) (lf 16912523388) (lf 62126769446959) (lf 62126769446959)) (lf 963883583378350214) (lf 9371954918371161194654)) (node (node (lf 12684894365) (lf 3178773) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558569) (lf 16912621692) (lf 35737953558569) (lf 35737953558569)) (lf 14832771277) (lf 66528037642343)) (node (node (lf 15235113123) (lf 3522881) (lf 15235113123) (lf 15235113123)) (node (lf 106115557187741) (lf 119860189937736) (lf 106115557187741) (lf 106115557187741)) (lf 52232775720983) (lf 16175177901))))))
set_option maxRecDepth 524288 in
private def p2465293 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e566805700aa2b0455c822b15da08a403d8971128e269c4e989f114de072c184805900ae015444283f90f3a1e5c69683c315ba2bd43f289ef1212171c42c895f150d08ae576879d15ba13946748797141e2bd44b088151919000e56c8ae1159a08745618abb00ae0154560801d000a000c55c82d7074e26dc677807b12e225cc4ba89471296253c4d389cb1376282c0e5828504560864696827104ea0c6c0258af50a06242440684ef112234be3b98ce5151534b63ce879715ba2bd448485c7101a224442b8d2b951e2a4453f4cef95b22b341d38cef12c2283c6748add110a2bf410c879d1a531364208876711020d2a677cacd19de239c4488a9312b628546748add0f3a31d2692c6ef0c3931d655d801d110a2bf410c863709b231d43b34cef95b22bb46778d2515e1349e549889099e713943b94cef910a2bf44ebc7f119dd27265418a92936f2b6456683a705ae06dc02b80551582000c55c82f90612274c4eb894712a225c44db89c9135201ec1158285039634944b08a8b1122239c47f8cf29a4b207c52d877309ba139467e8adc9a472aec00e8d0386620cbc00d4ced9582000c55c807b045a25d4673ca89137511e623c821d01aa26e457c8ceb19ee2b42635c929144b0e7c44e4a21875622724dcc78715d911e610e80d51a46037c56884791a051a464b089e68a832b0c55d839f06f21124223808e88f3348c06f8ad1047e043408581b71586008c00f847904aa270c4ad8a931122239c442832515fa346c56c83930822129c1a584ad088e086c45e87fb063d11e669180df15a2043408581b7032a04ec06a8ac315760154560800300022ae4168847915aa0514196899b133a251c4a58ced12e6261c4dc889100f608b4545858b12c228cc52d85411a0e339c0e28ae515e22ba434883e7052e023c37081b48d232b0c55d845308a2023a23ccd2301be1a44086810b144211c423b847911222a2c4b089e707852886568821d01aa2b64192839306ed1506168819500b2015c02a8ac1000a00045128a3314b6341c0a3899b133a267c4a3894b12a2269c4e98987137228840e5830d19ce20542a08c6a9a471a4410e810d0216065406a805500022ae46758ad101ce26144c38989128e252c4a7899d12ea05140a38d0315c22b4410e8ac10046007c55c8aed044601ec69182551386256c5498891110a0c9457e83771a360e4c56c4d2393a6269c676889115162a3c549896112b2256c4f38a2514a228546748add1a4a11c46914d2580ae015456081cb061a1ae440a85bf0e2619942d084dd19f9348e23b83c29a4313642994d1f8a1e34764ae8a169a1f1fc445e4691843a035416b8d0f15da089456886910f0e340a523c64f11351a465688195021a042c06a80551582008c00f8ab904aa26f44e1896112b628cc51f8a5b15260c9467b8af91122221457e8691148e01ec4b88947134e346c56c81cb072623cc1b8844b1601346e47381c512162ba457a86a719f71fec45d4a4789da180c2cf87728d232b44192819501aa016402b80551582000c0008ab915c2039c4c2898713120ddc4a3894b129e0e4c523899d139625d456c8147050a01ec0e2853919f61a443344d1995b207145744d17946e2a445584d15875624cc44e470d9196234c473870d113618fc5744d0f843a03546758ad11a1e340a689cadd09ce143a687c325110a2bf468783769a2320744654d0f87262b640e2830715d22bd4686c6a71a171fec684c92b1175341e36484ed0c0534161c98cf89a0733dc57c4d0189ba1dca67fc6810cd133f631b861899f71ad435c86170c6a2ba2674c025003e33a267cc411095933de192839906ed33d6498889a99e712b42088afc99e3245c677c411117933b64e989a700ae01545608479039624241864ceb844a2bb2674c50f0b1e144a673c00300022ae4073822d09da207c3b94ce5955a296a671c58300e5338648d8659113d337e26d85ed06a2103c66ec40d00e5331e2bc8cc699b718e430b4cd9859e0a0a66bc7670eca16143ff807299a716cc6694cd585321f42669c2f5011d334648c88dc999f15ec15e807299871d1c6614ccd849a332e52d8cc9955a26f2663c57b117533161e9867899871d2400d4cc188b2115c0474cbf8e92220a65ec83312262372070c0e301c231fa65dc35d0eea32e64f08cb79506298265ac4590df22392659c1590cf132c606f835e995f08941ae4cad8d4201ca655c40b191532a619983350035329e3e587d1059215ec0394ca5907220dc0474ca392e6328602f89679296259a64fc80d185932764068774928b25140034c9b8e9615543e74c998e961d3400d4c97800e017c4a28a9912c932565458c93955a276a648c07b0b9225c454c8a2a991f25842738c8d94b61dca645c7f90fee01ca644c553190f1bcc33b4c85864e0fec1f04c83886a232a640c4f30a9e130a63fc227045231f6003807b12922a6c4b94c7b92e601ea63cc4bb09721f2263bc769116617da63ac8810e8e1d2400d80cb06a222dc2f94c73819617d2638c21306560d0400d8c6f89a617d2636c0d10be931ae27686bf0b7e1682634c4d918cf08643b34c65977a318e1c68ba098c3034c068807316962d4c1c08b5a98bf187c2f88c5d89b2316e62d8c110c5a2ff262dc6230c4e300262cc15b001201ca62bc029015e05dc0ad807d00e5) (ReplayFast.packedGroup 6 0x72e3be878b159a31d456e400381aa042c08680030396037c2398ad915a206dc5618abb0046007c6db8ae904ae1074225844708922c0404786c11b1a2be41cf825b15fa23b44668aab12c226f46dc889d0efa1e6c6cc4d919b222b726dcc39f1576111c245832519ee0d2c1098219046d096e1cf8929113a2b0c208832519ee0d2c256825b057e1e4c18f4d8d8d822b0c55d801d11e623345588959146e22143018afd09ba10441928393069a0d2c06580d30436084c00d80730e8e134c1b8c5430985095e5688d8d15b22b446d78ac308220c941c98da909460d2c1b8892d05ca0afc12b831e9b6f2b645688db715f235de1cf89351aed36de6d98dae9b6b08ac4664db3925e1a9c6d8c411117d36be4428afc9b5b20644644dab92c22aac4664da98822369e1c984a69b170c6c2554d0b95aa11545804473838a2ba40e580df15a2000c086810b01aa342c20e84731b1636326d2c40707c1368e19683749a17071457481cb01be2b44001810d021603546858af91a36367a6d0c399113d367e1cc8d778c96227a68dc91b1602192c1cc88a11b2a2b346bb8aec9a170714574888515fa346c6854d9d86921da26cdcd5f159936661288acc9b2f256c4fd4d958efa246c58087a315da2b746b984e71566364e65b87769b23143c2738aec9b1f32dc3ba4d8d9b0e2be26c5c88515fa342e3538d5f159a27246858af49b13136c03949c98046007c183878d049627244484d87864a0e641ba4d7f92b6270a69ccac3003a221457e86a7122a11e645f88bb082e106423c47118dda154c33f41cb95c204ec06a81cb083a34e457c871115b235fc6c2c91d1b01360e26785f09b030eac6bc4d398396107409d80d5110a2bf469c8ad9082235bc6bfcb01190a2b5421a8d5b15a135be561801d122e35b645f88bd1ad71abc3588d49900e01ca69ccae101aa07145068ae91a6e2c0268cc3b511392a7e47389331192206457a471195c203540e28ae9141a1c445804a0d832a01540008ab9084a10ac0a280e7133a2a6c4c3495195862aec37786790cfe18740da88e5097a15e42d58ca50ab11c365508a9e8397072c576459d926a226a0e5c59d15f22b84001810d0216065406a805500022ae43868ad101ce35b44c289871312262c58089471296253c4a889a7133a25d45068145028e072c5668d1915d207146bd8ad89a3318fc6bb41cb877a2b846b68b0115862aec02a8ac10746346456c81cb0d7634e42c585410466023c2248d5a9a732b040028ab900f620a44698ab112b2297c3ba877b0efa13bc44e87811ad5346623581c51ade2ba2386c023003e0d744ed8961137a1c345668d1904a11c366a48d3915b20ed43cd870c9a731e6c69c4d758c7222826b6cd6d1ae935f616a824a9af70e7c55d832519ee356c178823703de0d2c2458d798c72227a6bbc023003e0e64450889f0efa35cc1288cc999922aaa6bac1b715761c4457481c515b20e7c48e844b06ea0de4255832f05ca08da6b9c8e71262232c6b8c81315e935be31f83a3064a33dc1ba823308ca1b9c30b4d6d874606dc3888ae9038a2b6448e844b06f212ac12f889c9ad724cc57a4d198efa1e0c3c48af515ba190c44d8931126634626b4c77d0f061e2457a8add1232190c44d4d4b888a3212388c63f0e211676001810d0216065406a80011572352c56880e713162544506859d15d9359e4798d658d7623326b1c1c511ea2ba446686351ac31ad430b4d5b864a0e4c1ba4d378c6a1c4637286168b3b2b840128023003e001455c8d5f159a356c3c3896104a2296c4e189c50eea1ddc4ad895d09ba16745498a1719fa13bc4488d370a261c445744d5f95862aec00e888515fa0c941ca8d3d043208c41a5834f082e106406580730036136c40287470ed1352e6a58acd1ab635764b089db06b927264e489c29ab7008c00f89bd1ab326e41284d5791ea2c026aac2190695352e1ae89db12c22a2c6a58aec9aa70c6c2564d518dee1be40474d4b9a961df43bf878515ea2b744428afd1a9f136410c87fb0ed5352e0db8ac3003a2244473888515fa086468d8ad908220e9c2568353062a034c45e8479900a01ca001c0d508f2000c06f8d4a9a9b1074192839506e1352e5688acd043a34f2696c6930cf1000e0018ae108f22b346968af915da35263be8d3915b20ed444e88a11266190c57a878115b9351e41a808e9a5b2b346968aec9a8b1fec43f4d2d8efa0874083878515ba34b416b8ad89a87104c039400388f22b3410e80d500062b4469ec325072a0dda001cae108f22b34086810b032a03541ad800315f21e6c69e4d419252227a69fc4dd0c3134f669c8ad9076a2bb4386c025003e228444e863f0c8624744998ae915ba2c0457a85c71026144c3868d3b80ae283a69cc1c515d218fc698c3af1141000e5708107000607145748d311a6f2aec4428afd0c6a1a9c30b86190dc634d627d8d3389a617c2698cae11a5b0714694ca6f15d133be40687e499d30bbc0474a6f8c7a27c64428afd1377136435385f0936f23c44098891119608ae5458057955a2aaa001cad9159a087402a8001000605144ce894b12e60b5c5608ab9045601ec1148aec80072b64566821d0006015c16b43f99576007410c834b11020cac1948767099a006a16bcac315760074442828515fa012c10c83a71a510a1610c83a704e9)) (q (ReplayFast.packedGroup 6 0x37442878ae909ba1b9431f861a9ba3009400f877d1bbe144c2e38af49a5308745618abb003a374457c8aed044a2b34694804b050a23c457a879705ad34a67058d28850b22443be89b9050a2b32705c8f31c15384636d86169ba318e46e84de58c863792700ce011c1f27c457c4e018c3e374644f83b51ba137266f780031b9235741be838507122b3457c8dcf8f3622726e4cdef01aa187c0898e0115f2373c6e48b009b9f187c7008af91116373a706c80300e53806011801f113e226c1da877d159a09441ae8dfb992626f26f7c003032a008400f88e71bf60d646f7811f131e25845558e0115d23834705c0551582000455c88cd11961b1435d82dd19d5380649789351c1537be6e08add0c3e37bc6ebcaed044a2b346eb83b5114137ee00180d51bf63804706cb01122e2474705cafd1c13221457c4e07823e381654a8e0394ae265a700c8e71aba0e141c48acd15f237fe012801f0c72336c69886190d6a1df43d184dd1bfb233456e8d1f15693576010801f023e35744c74dfb81aa044c6fd8b01123a372457c4dfb8c3e239c6e74def95f218c4574892f1b5d373e6f786169b8318bc3198ae9126a2be2332cad115c2000c0ca813b01aa2b0c55d8055158200740008ab90cca37046e7841d141a109c20f8b0115aa05144ce894b12e601ec2c58cc111be238437286f915d2023c31782ef15ba0f9c67e84f5195133066e48af911ce330448c891b15fa2bd4574862f0b7e2b7467e8cdb09ba1ad43778aed15ca205434287170ef637766728a4c9b9f2b445708dcf070237745808df99b922be430f8023003e34dc44d8ae90efa18bc56e879f0f462bd4566890f1b2f094418389c31b2e120a6eecdf91bba2be26fcc61f070237d26fbc79f113535c66f688cb11362bb43cf8d709beb2aec66d889b0d6a18642d88ded119a37a647788f911f62bf457a8ae90f3e1a9c69a4dcf95a22b8409d8de91b9e2bf44428ad107022b846ed8ae115f22c044738df115a137a609d8de89be720743bd4de9870227c457c8df315fa239c6df8de89be7239c6608b011be3336c6f7c6b5119a37b6558895913be0d726f5c4d50be137a61ae847f1bb3276c6eacaad13e9370657086650c3e2b4400180d506b637046ea8ddd1bb1371e30f8dc69bcb375c44d4dc79136375c56e862f1b8d37766ee8dae9bc325645474dd595c2239c6ed8b011bc22be46ea8ae11bc2376c09d8dcf15fa239c568838108d611fc1f483ef15aa0c9c6f24de7860e37326f2cae115f2336c0d9846705da0f926f0c13b1b9e36ba4cdca991335376e30f88d90c2d373e4738ad1070211ac55d801d19822c046e78af9124e2ba43178add19fa336c27a86b5036623342318467155632a4176896107ca27d41f4847e9b9f187c318863315d226ec56e4dc18c3e0e046e78ddb160237846e08afc9bc72a3c54889f89b8323bc6e0861713ea1ad46d54de18c3e37746ec4ddf8f4237466e88aec9bbb187c561801d0c6218cc5748add0d4e17c42f984d5117e22ec0c182c900e5376e30f8dc91bb3329457c4dd795da1e8c6e8c2251599373e1c088e71ba22c044f88af91b9e2bf46e08dd593ea258455588cd0d6a336a4abc95714d21eda6e7c61f124e373a4f8c61f0c6218cc57489f115b91dbe3b78aec9ba713642f84dd18c3e372457c891b1b9f2ba43178add15da08946e6cacd1b971e8c6984dc98c62371e69b8ae8998324544888ae90c622be2332cad10702000c0838021003e047c4c7896113b6199420e8cc106b936de0d98466998310744c9895913f2263c4b08aab032a36dc57e8cc111ce24044838af915d218fc6524cc1883a2b0c55d80551582000455c847f09060fbc1688ad5028a26744a5897300f6162c6608b011b7723342cf88ca9b6f265c4ae8a95132625644fc898f12c22aac6db8dc7160221246dd4dc7932625644fc8d511b772be431c8ca49aa32544533c90d139334e457449519586007423f83e91ad919964cb895d152a264c4ac8a5113f2263c4b08aab14ce276c0ca813b1b76199457e89511b92264c4ac89f915862aec6df89c908fe107c56a832711be23841f382ef1aa127264838dc692a33724473846b032a04ec06a8ac300aa2b040008ab91b7e11fc213841f15aa0514193899d07c2252c202897300f6221457c891912362bd457481e30b7e254438c86b915c919964e486651b932c046e1c42b06b9199609d8ac31576199446f88e1083e1be437b8ad5011e0bbc20383e29393239c0e58b010856232c241847385aa11ca0e5c8e71222244c57c8af5112227240e54dbb832a0d6c6dd8afd1b86239c47789071602371e5748dc58dca23826e1c99312b227e46e0c13b08fe36fe1f483ef15aa36f619383e09b77265c4ae8a951326256452889f9131e25845558a6700aa2b040008ab91b6e1994580884915f2329431f8ae911f6120c46688cb05a2167c35d8ceb80f6051c4b98a9b1339329644f8ceb075e2b32424c8f50906232c44882f910161df44248af50ff621da332cac31576237c470880b0d6a1b9437c86f70dde2ba4652808f15ca2bc441a8af5121e120c38c8715109e19943d84db791ce120c168847318eb095c580447391ce0154560800115722334465859f00f625cc4a5899d028e1aec574892712562be457a88491121095e473891112262be457a8891060e) (ReplayFast.packedGroup 6 0x2b341c983250046007c1bb821d1ab121261cd884894cf200470649f186fa0e444248acc933b112c6ad4849864a17fe6aa84111b5d0b5e010801f071e047c4c78993132e25844ac895d155627e454a82d710922c041ab89b91b350d5e533889085af239c44888850bfe2bf4580891315ea357c3c68acc8003016406f8ad101aa382c02c80df15a2000c142819501aa0d5c16b8b010002252c7008ad892970df4012801f07162b3467b889d15da1df43d18add07f3368c27380559a3e298a000c35706fa2b0c55d88e7123a244448c891b15b22bf457a8ae907162b341928cf71b0e0874119845d08aa2bb40478ad50b160fbc000896114b6368c69880550c9e365202ac78115ba08641fc834f0306106c16082c904f214943b5400180aa2b040008ab913ea293424082ff00f625cc4a5899d028e1adc69142d781aa0654001805901be2b44142835706fa27c469d8ad91afa258452d8aab05ad379e44e877d0f461e845768add15ea344e27388130ee50b5e0ca80d5064a33dc6c38da1088e22743be8da315da2b3410e8abb0046007c6898237142e07bc4ae834b138a10441278afd05ae23b46dfc64b15d1368e3be821d0f462bb46cacadd1b23139c3bb4d7d86fa35ce5078da1113a1df46a8caed1a27009400f864f1a2534ee1be8025003e0e2c566889d15da1df43d187a115ba2bd427388f91026143c69d88ca93e30d5c1be88e713e22b6449a893315d22bd436088cd1556258452687190b8e2b74675c64f18eb1e6445049f191ce0d5c1c58acd19ee2bb44f888cd1ae61b0457449f195da0874192846b11ce0df45558ab112c225644fa8a4d14be27c42408c7515fa249c4928ae915ea1b04409871910a21dd263acaed043a31d46ca864b1a6131d64528ab112b228dc4628ae9127e1b043d08d310c9e2b74506c4e70c0527c61f48d5486af008400f811f131e264c4ca896112b2256c55589f9138628541ab8986939310fc6d14987804a007c67b8399043a22743be8d6f1b211996196845507c117fe16b848286af239c1ab8ad9126a24745748b0108e71b04466435791ce04ec23f848305ae2c044888afd1b7e0fbc22a8ad485af015456080011572233446586d30d960b54675428581be2b4406a861f0c56189431485ff02262be45748add1b42382c47389351262246c56c8af516022334555896113ea379c24140598006065406a805500022ae4570835706aa039c4c289871312251c4a5894f145626744ba8145028e19944f882d700b21074709841d15c2035463a8d5b15b227245068b0080b311cc0838021003e047c4c78993132a265c4b0895912b6257455589f91386285454a8d5115b2356c2258b01050a23cc47880589aa321245808d5115fa24041f7847e80b32ba45618abb00b22b04012801f1ab6111c224808f0b161b8c2e6861d09ba13dc2858adc850b2b04011801f1572232c46682851abe1b3c10e8acd1afa01ea424c8491b5d0b5e4f8866500aa06540008ab906ae0d540738987129626740a3814515c2000c06a88e705ae107463a8e1386fa0c941ba4c75883a000c06a8021003e047c4cb895d064a2a541ba8891072a26e456642d785ae11ce1c88d9a85af008400f811f131e264c4cb896112b2257455589f9152a11cc56c82d711ce233444286bb15fa24bc574447391ce11fc24183ef15fa31d44738473119527c64f8866586ae035457c86651c1710746c34d999192289e02b8a4c8ccb2be402a819500022ae41ab835501ce261c4a5899d028e05144c4894f12ea2b8400180d5144e19941be8d991af138062258d869bff0bc40474def8e36376e4ac8a509b3319945608ab911ce366449a8929123a24cc5748afd16022bd435d86850e2a29344b08aab119e206440d807a9b33239c56c838b159a361c6ff8b0111b2336a332c021003e047c4c9895913f2294467b8d8705e219946a3c6391b4119964738665089624d44948b0115d22bf435d8d238d0a1c52332c8e7077a2b6423f83ef15fa24443324a2795f201540ca800115720d5c1aa80e7130e252c4ce81470cbe051457080d50c3e289c1cf889f073e24d448e8dc115ba33f427a8cdb0b62348c380844906e9289e30f8af915c236846948a27160134a66ed8d86944f23141de8cf71b0e0bc4332c4650366336a1abcae10006065409d80d515a2199456c8d2906ae0d6c5138d9915f237bc16bc2d7160127266a389c89bdf107421a8c8515a90b5e44282d69a8f2b0c55d890915ea238446f86f90dee351a6efc8f30d8a1c646e8c5931191372600d80cb0171366656c80250046008400f8d99023e26544ad89c3142a28843be8d6f04a22b745668513076a1e8444f8af50c7e171c5744d9995b2187c54f4d6f8046007c3be87a31b312a7e1d5889e944f107409d8a2715f2221457e8917190a2c0421a8ad4944f239c09d80551582008400f8001157224d4494891d12662ba457e8b0115ea10ec21a8145133a252c4b9807b0d8a20642df8a9f15562acc4b0895b131e2934513811f0e2e3704340868515ba2b9467e84dd0cfa14d42d04d298006065408380d50042007c6f78dc9043a0d64700811f131e26544cb896112b625745558a15152a34a45808dd115f234e41428ae911fe0b5e57e84111add0a165618abb003a2244142877d05ae01226e8c025003e379456e8a210efa))) (q (q (ReplayFast.packedGroup 6 0x22441ab8d5695ab0e3c0118021003e239c4488a93152a256c4ae89c3132e095408f8307038a2bd44958ae88a8316446e841cb80b22be400280d5158600740e5854115b2221457e84111ad929be2f7835092a30e9c6c5494b874e354a2a0c38915c22b0c55d8021003e221457e8541160234e4574890d038a047c4c9895913f2254420e841f11be238456a85b50df20c9c2038ce907bd1506012801f085615040db81c51ac62ba45558a6f0c6a1a9c4b08add0c321d0c507894a8a8323d41c48021003e047c2a089991122257c54b494b89ba16e428541cb80b22be41c4800511ce072c56c894b15fa245c4968b0115ea2bb4409877f112226dc545835b12c2296c3ba494b80b238223b7c32707f60d2a12bc3a70636128a0e5c05915f20e2457080051c122bf40e581c515d234e44958a6f16022bd456e842b0f1626dc57641cb91ce016457c8389000a008400f811f1326265c4ac895d13f22a5444885411602072c12b835b0905150600f8021023e263c4b08aab085635743b788ca87f3292c12dc07b12aa25ea02cc0d500b2037c568854106fa001408583f912962b646be8961113e041c5558dbf1b0e112c5808449088e10741928ac30e0e11cc4768afd0822096c1a6817d03b9346e2e3871887f30fe44738d8719ee107468d8ad9126a24744998ae916022bd436084731556258452687190b8e193c56e4d1b85e20c94449837d020e11ac1c58acd15862aec00e864f0432012c1a7834b04f217b406982c10ed601cc3fe832087f30df44508abb1b0e33dc19282f107f22b341c58ad90916285e1a581ef046d0fe63be8025003e372c56e83f915d9261e52d8aad141d150602c80df15a203540028d1b0a82261c56c839f113a1df400f80231ab633dc6b9844b043a25845808a5b1bce2b3412889c512ba285c6a84987930e07146df49878042007c08f899512b6270c50a89869a372b4469a8ae91b0e33dc20e821d1a3534d65688d35038a2b646dc8d5a9a6b239c010801f023e263c4b08aab1a6a2b6448e8b011c1611ca69ac01f0042047c4c9895913f2263c4b08aab1b0e239c20e847f08e62c04488845515fa0fbc56a42d782b219fa02ccae1000a035402c810b05ae18e4660c37d113d0b5e31c88e705ae2b6449a893315d22bd416b8ad906fa009400f8cdb0c321ad445084dd0efa330456e85c70a1e1c64694cddb142533063d18acd070a35ec56842d795862aec1c0838b15a22b346c38cf70466186430b85b10366023a02ccae10c72016416b8a9f15b10b5e02c8ae1000a035416b45419b422b4216bc021003e336c30c86b5113e16c4660895b132a047c0e28ae91a6e2c0416b842b0a81330644d877d0c321374012801f138628542878add1b4235bc6f28ad085af137444d8abb1bd2226c3be8025003e0b5c6fe454187322b4216bc89b0f4636845768acd15a208946b8405995c218e4570800501aa016456c893315ea2474580893515d2239c55d8025003e336c30c86b509ba16c42a08add0b8e142c509895914a21c4c3408d3480b3239c570800501aa008400f80591602246c4888ae915fa071408f899312b2294466d86b50dde1c543428ae480b3016420e80d50856361c5684285904e232202cc8e715c2001406a828515b224d448e893315d22c0457a863900b22b742e38025003e336c30c86b509ba142c6d58a0e80b3336c67e86b50b6223345558ab112c225644de89df05ae0164568428595c218e44738005004a008400f82851602246c48c8ae915ea071408f8993132a25644ad89f9142a120c1838acd1a62372c3be8add0b8e144a560c39911410a164738ae1000a035455d8021003e336c30c86b50b620a14560811f038a2ba43908d34994b12dc27d4ac19b56263a142c6b511ce008400f88cd155625844c7811f038a2ba43908dd2800b04341428004957305641f34a0b8ffa01ca4e3c94f152d00160028e0e929f0944089c95f138d001657081130c3e03540028ad9129e2a7a4e0c8130ef5253e30f88e7123a24cc6e08b0115ea2b742a0ccfd09ee336c57684dd0d6a204c4648aab156225844ac89bd14be0b5c5688dd70ef235bc3c188a1076a2b3216bc39f0a82228410e8d6e80b3375c1ae4005800a2b4402c82d689df2a444e042d78c3e368202cc00515a22b8408980d51c1601646948b0080b333dc1cc861f11421df410e88e70046007c02c8acd04a226f44b08aab1ac22332002cae10c3e03545618abb000a0b5c20e835b08562c0447088df15da1b9437c86f715d2023c317883515ba2bd467e84dd113635543d18acc85af044c08680d505ae2c046e38df885af044c30f80d5194a187c6fa400581b62b84089810d0c3e0354560800515720b5c1ad842b084e2c04660891b123201ec5768ae915ea25d4317894f15ba282c2778dcd1aab008c00f8d69060e093c691cccb0eed0b5e473861f05ae2c0448d891915da2ba457a862f15ba3734011801f1ad208946cb42d795da016456688e7044a37c202cc61f00071e6c69840018006065406a805901be2b44142800115f20b5c69185ff87220e3c5668ad9064a0df42ff4d3b88220d2a691c01f0042047c4ca895b138610741928d5f159a27c410e837a93e3008c00f8d58909313643b142d785ae2b644f888489a3f1ff443f484985ae2b64010801f023e26544ad89c31092) (ReplayFast.packedGroup 6 0x3aec6e4815f080e3adc46c88bc9d772c2c563888106560ca400d84d30ed2130c3068c709b932c2c5638883197e1d1c6e44eb780fe018c19383df197e0a72759c07f00fa2c2c0318061158e0c944418cbf0e8a1d1c14e801b019603e405c815f08aa101c1ef4ead813a026c1be8383071e2d4c5a580f30c7604da713c06100ca1b9437786b316d61a04050809f12263acc75b8e4910fe21ec1f4877d10163ab45b78b5b0f262dec3ca8797080e2d7c5a78b570c5a0e344488a8b151e25844ac8a5b13f229443ba87731c4e089426e81c516a62d2c75cc0f31af53ade03080650dca1bbc3fd86b29d6b03441dd4eb380c2019437286ef0d66244c5b58ead16b624345bd8eb18c721e4c44d495b94c2256c4f0835c9d5b019437780610dca1acc48980a1013e3ab4757c7fb10f53ab6377806100ca1b943598913013e027446d8e809d57191c5a54ea98c8e2b22753c0a1013e21f445988789d4b1fec751c83f10f13a8652f89591562232274fc7451d3b20f43e44e9b8c86228274cc1c50e293a5e5a78e95844a1dd2749c5c70e253a465588e8f9522277a746cab11d172a4452f4e898fe21f22743c09d013603cc1ce81369d0b2ddc741c81316dd3a0620884a899f3027c04e837d070633e45ad4e7f81e604da682c09f013a34124aece3912ba2a1273eca3b14ae278a73dc09d01360df41c78137169539ae3be80a1013e027420884ad09520e9c46d8b4f10fa39aa704c09f013a0df41c48e089cf322e42544ddb9bb62a3a73bc77d0f262dbc5bb82251ceb0c1c1294e73873e2d6a738c09d013601f458580ff020a0e5c09c4e6f93862a2a736c39916a539ae3c68b769cd3037c3024e6792c228cc3024e65913e121c03f807d080e368422f4e638142027c41687eb10f5398618388549cbf10746c38b529cbb202c43c4e5b90161dca72cc80f119133b647d8cec9caf0e8c1bb4e55875e2272729c9e716dd39463be8e4516dd393e0e28d1a9c9b156433f4e4b884a3592724c9131179391e48988ba93ff2adc23f895f92be27fa722c4e71c8720743b94e418d82232270dce1b06b938fe2e3890310b138f61cc8325069538ee2e388529c73243c2e388589c6f20743ba4e3590161dd2719c6810bed38c635a86769c5f037c716c41f06bd38ae04e809b00fa2c2c068834f025e0cac19281049c531a0426285f69c4b1a045a5837d16f62d3c5458a8f12c2256452d89f914a238941a883e90822101c45b8b5b16ae07144868e2788fe1c5420e84250d6a23845c14e2596162b1c440832906560c9400d8b53098613745b782250eed388e64a835e9c430ca4195801a9c3f047470ec9db155a263a70dc22516dd252654d89489947070c4e6cca300f525564e6853d12aa288a70cc9870a1132365568c8c9c2f20746ac4e15875e09e24b2c96500bd384e35a88d2928f1ad435d89469c1f0e445a749478cee2d9a4a2c9471289383654589611466382e5068b6e9c1337e45a94e01895a2d6a6fec78516dd37e622584aa9beb09f4140866b0cd204fc0a1853b0a6e325a50dca99143537c645f88bd0d62299a68fc5db1a3d37a605a80fc9a8710546a14de78b0215f43b14de587360dca6efccc70aad375e46e88e1089e334a6e8c7831879373604e80a116c62dac31f87409b8f371c5d98ba70f022eba6e3cdc70f1e1e2461d4dc7980e1e0c6014daf9b4620144038dae9b832ddc47b8b829b7f2b7c3c48aee9b73368c40188011b5f32b40398dab882a22fa6d1c8bb117a104c6564d9b8c723072656c6a31959365e2d785a310f9365641985d310f9363622588e09afb10441a64d7b8c7618626b9c6e30e7135c6068864d026535be20f847e9adb06042c38e0c9ad30c6c2524d63899a1d9a6b0c23106ed357e5418a149abb10d42394d598856232a6abc3b11139015602a87729aab08741bb4d5392c228cc3014d518ca6228269cc057153900160028af89a6b258452d87769a1720b46684ced8d8233a621588cc95b31b042398ad59a2e180a568ca91146d2b261d8889e93e3332c128400580022b243298001159227c40008ac9076200124f8c3b11141270e5568a328bff376c3894059860e0952002c0d515862aec00e80d10f361e6402681348003016457c800101be2b442ff80049373034c10d8073100a1abc460476d843a1de2268c5b90e7d11e610c87970ec9001600080df15a2016457c800501aa11e456c84d1133a2c02268cad915862aec00e888515fa0c946ad839308221074223844906ee0d341a5808f01a6032c0f7821b1b1a006c0398ae909a2201435785430b9e162223cc00101be2b4406e805915f2001406a8021003e22146af8afd159a11e45808d3915d224340e2811f132e257454a89b9112111e6561801d0eda2ba4353847912562b543c68af48edb23d4010801f038a1b0408f898f132626544cb896112b2256c4ae8a33155629444e18a950c0611cc4648ddf112210b44f8876d19d9285e3bf89e789ce1dca23bc7451105072e06581590171000602c8af901aa2aec0e58ad1064a000456c8d5b0726111c1bb88851abe2bf42088a1686af08643cb87450fd21d92000c1cb15a20c94570805915f2001400080d50046008400f838f1abe2b344dc835715162a4c54a896112b625744f38aab1386265c12a8251023e11c423b821d1ac60f14685837a86af)) (q (ReplayFast.packedGroup 6 0x22743d08b769cc70df43298b7b071a2d3c10c8e2a9c032d8c35b80d50c3e2c1c04f809d012201f45858ac316a6040c3288653025218145af8b7b146a28cc51d8aa1155a295c4f48a41149a278c75e8b771226398c5b98df51cce0f0c1af83e907063802733c09f013a107420f84ab16b51eee0fa8e670f762382733c0d50c3e01f4585841d088a11545ad8b531cce2d8c08186b70ca618145bd8a3b0706295c4f1835e9ccf115403e8b0b0c7603f46f480150166220c03f8063080e0f943a2829c9c37295c52a4d9180fa2c2c06880cb01f92586032806116fe258467c86b292c32584661c327110525863a281f5010201944b08ca9802e0564726496196162b1c66149598a562d7a3ddc1f5010201fc032806112b22584488891912362394359883b03ea1eec3e1c32707bd1eee5858ac70f861eec44183dd195125865bd896112263b424b0c95903ea01fc03e806300c2239419383df07c225840ae80151cee220a4b0c15912c2220a1eec55519360f7433f4959864e22dc5bf895919f3246c7654959916e07d4040806500c21acc4ac891911ca220c4b0801702b219fc1f387c50ab12586040807f16162b1c64c883a92b322dc7658b7e83eb1a0435a895916c633e470d8d9116ee39c45bd8ee116b625845a98ee9169607d439088d916d6361c3128ee701aa399c52641f592c22d4c1928e7116f60e647708cf91da62564040807f00fa018c0308da10c9617ac37e834d069e19cc20d888308aa237c0fa83e71cef1f0c14e49619dc239c45bd8d9116ee386c4ac8b630d6a1a0473b872116d625843128eeb9dd22d2a4b0cb5b1dce29344b08a331dd239a45a54ee9813a026c1d886531d993b9e04e809b0e261c542e381c516be2d2c32783b11d9939de4ac8b631dc22d6c7388b7b1c361ad43408e770c3e226c5648799169618a45af4e779dce226c44f8ac90f321e6c1be8b4b16be2d3c7348043147a044c73b4ee78ca6192c5a58b6b1dcb07147348ee39dbe1c52770ccf91ce22dec6c88b771c3625645b186b50d0224747618b53153e187c329864f0c962d2c5af8b6b0bff39a42e385ff146d3b0e48e809f013a112c73dc39f095539c67698ed09bbb0e0c1c78e7b16a62d2c07580d11ce136467698b7f19f2364448c8eca9b23386c7698cf912b22d8c35a86811b222d6c7618b531da22dec3c980a1013e226c44e887d0c3e194c327864b0746202c5a58b5f16d62d3c5b781c509ce1e2438a8ddd0ee53b0e340895916c633e47698e1b1b222d6c5bf86b51d962dbc7618b4f0f42226c30f86530c9e192c5a58b5f16d6037c0e284e70e2a182476fc9c314993b0e11287931136187c329864f0c962d2c5af8b6b038a139c3c487151bba1dda6c8cb7f0142027c04e8ec316a63b7c25584ad11b60fa443e887b0efa1f4c4588a9d12c2296c4428b7b0f421e7c5b78b4f16be08946c84edf87563b2a761cb7f013e027422584ab073e3b2a70dced316fe3b2c4738ed316fe3b0c44f889d0c962dac4818e1a9d873b4c5bf8ec30c962dac4838edd87562d6a769c959010201f434e86a70df93b0e473889b11ce2a7c5ad89051c371e4c5bb4cf992b2020403e87030d261c124acccf917063b0c5bf89591a73239c47688e911de2dac5bd8b5b0c962a7a4acce1b12b23b4c6bc8b7a92b3386c69c8cf91d862dfc5c186b51d962d4c31c889b0efa256430c84dd0f261e6c5bb8b6f169e204c1128edb91923a7e746877892b318e444d837d16a603543c9879b16ee2dbc5a78813044a2324558895913be0d8270dcd3916a633e45c18ec316fe1ad4040807d0e422dac38086711da62dec31c8e9f11420df470d4e9f97061df43c98e9f0f322ddc5af8b6f0b8e204c4648ed990a63b5e5558ed5955a29ea70dc3ab075e2d6c5a7842b19d22ac44ac89df1c353a7e5bb808100fe1f4c3ea8e9f16e53b4e67c8ec31da322145bf4ecf813a026c1be8389169618ec766c0d1027134e667c8ec316fe34e4765c88516f534e667c8b831d862dfc35a868116162b1c31c83991142227c47387210f262ddc49f832511063b241f4848b1b0e03e464c8b730faa396469c88b09d931d4c1a54ec7813a026c0798ec5874a04da761c08100fa1a7435387009d83027c04e89171bf13afe40687729d7b24242e3862d0e2539ae1f487d31179389e73584829b93137472d4cf99c4e2ddc03080650dca1bbc3598b6b0d6a1a0467c8b7b122218e444f8dc9113525764ae8a549b9324446e44e6b883a389640588de9b931e6c5a7879916be0df45648399153e2d2c5a98b5b038a18bc021890f0e2a39dc2778a5099f3389c5bb806100ca1b9437786b316d6027c04e808116162b1c44389091d662d4c6e48917082212b41d383a91cd633e445e8ebd06720cec5a587f106560ca4318855b003622442698e249b931bbc03080650dca1acc7598e27010201fc03e8dc9116622e43f88ebd064e117c41d88de9d7b2c2c5638883197e1d1c3ab801b1d77032c1a84dc98dde018403286e50d663acc04f809b00fe2c2c5638dc90c1e3aec4418cbf0e8e08f400d80cb01da17d43a8875904e60eec1a74ebb96162b1c440832b06523aec638801b09721da26e4ce2700c2019437286ef0d662c2c5638dc90e8a220c19583291d76006c25c84bd0ec61da467e8eb784321e926e4c6ef010201f403280610ab6) (ReplayFast.packedGroup 6 0x3acc3d3882d0e8a2e0c5b78ef316f63bd45b5897b0c5a2d7c77bc79510913bd649587409de71fec050809f124a1e4c43f497b8d762c1c04f809b012223cc4648ab1155e2aac5488aa1155a297c5478a41149a1c4c38a8ef311220df43ba87730cd219ac10e858f096a158c0c6853f144627cc4bd807b04462d3c3cb82769de71df43c287631de313645af4eb388de07d4050809d00fe02045b7883f12261d047598b6a9ddf137430a4eb38ff6028404f891310fe1e4c5bd879516be18b43cb8b4f0efa3924405841116b624341c6889115262a0c5308e510eea2d8c1128eb316a53bb63a2883a9ccf1094465446f9cce2dec325846e9dcf204c2738ad511913b4e06f83811cd210ac744ce7d06bd39e63f8883a9ccf1eec2374e6391721dfc5bb4e5386be03841ae497592ea01ea728c80b1ca5341627386068f7b0e3c1c48b5b1a0a2d4a3ddc8850d4e2dfa237c61f16ce027404d806100ca2dac35985eb08de1eec097863b0ca2194c1be8b6316be2dec35b8dfd1c1a224448683a916b51eee5b5846f0c3e07d434087bb16f6193c31c8b5f16c61adc3de8847124a2e0c30f80a1013e2dbc2738603147228ec5418a5714c22ad47318ea710f61fac7288b729cc724945c180a1013e027403f8081101620fc46488d30fd623ec20e887f16b6382e44c84aa908f1adc5bb8dc10b8e1c4c5288a91146e382a3dec63916c6193c5af861f1222237440587bd16ee211c5b78e0989ce35163018a39143b2a0c5308772908f193c5af878116dd1ef640580a1013e2dbc273860314722a0c53088470ee51eee5b587bb17061ef4486890916b62ddc2088a158ff6392245cc0a1013e211e3be8d448f7b1eec5c18b4b0bd22dac30f81f5013e027434088b916ee2854423863716c61adc3de8a9114a21c540e28b5b122e38242088891095a1e341d38b4e942b187c5498a8f151628745418a91155a2d8c50a8a5113b618dc5af861d1cce37f42e384dd1bde1c6c28888e1038a042420e8b5b1ce232661af8b5291731eec5c18b4b16d6187c0fa8681122622e45498a8314c228745b1863716be187446e8dfd09ba202c3b98b6e943b2a2c5568a33151e2a4452886b71cd21c545a981c51cc522e648981f50142027c42387951a89211e443861f16be19746fe8e6711211eee5a585e916d6187c34086bb11e61eec31b8b5f108e2a445478a1d14aa295c55a88b8943b027c04e8ebd0e2a2ddc0e28b5b125a1044256894b06fa2d3c4b9c791112122e647986bb108e2a44547868111922334405841d1172293c5508a410cd214d44b98b771cb22dcc3a28e8892e73a9c3be889107221e5c5a748b9813e027475e871516ee07145ad892d1d01211e47980a1013e02743408a5115623af438a88c9119a2ddc0e2880b083a2d6c4968c988f772dac47986bb110e2d2c30f8b630cba140c3de8a9114a22ac43dd47bd8142026c51b8a8f0c061374296877d11220e443ce8b4e8f7723cc23986bb11920b7c58380910e2a1c4c0dd854100f625cc4b88a9b1532287451587bb151a2a2c5508aad148228cc33486030ac612d42e58e590a7d1eee4798715038a2d6c3898473083a232404f809d1cf22d4c208838909522244496884716ed11be06a87bb17061ef435d861f160e024434081070c7619443298b6316be2dec4798605146a28cc51d8aa1155a295c5208a4d15162ad43358ebd0e2a1c4c23988c916ee05940c6854110160b7c753807b0efa25dc4488a7708de26a40e347bd8f762e0c35d80d50c3e028404f809d00fa2c2c3408b4b0f7a2d8c0818605146628ec5568a57149a2ad473c8b7b1da6239c47d8dc116b60e7c25584ad083a22e44698ee1901621ea769c09f013a11cc38a841d038a2d6c4948e7a9cf3027c04e88f308e61c5420e81c516b610441c984a28f7b2d2c5c185e90c3e1a0431b863916be2dec3de88b711663b0473c8b5a9d8323cc04f809d125a2ddc3c58ebd14a229545488a57151e2ad444888cd06fa10742514e799d5a39dc3be87910ed608645a747bd96f601f458586810f7a265c6f48882993339e443d4997864a220a3decb8311e6028404f807f158e2c2c04087bd01f232645b78b73107e20744648aab155a293475e8eaf16ed1ef65c188f301aa01f45858b5301fa3b3c00a80b30f7a265c5ab8435119a3806748835e932f22046d247bd910201fc03e806308ce11a420083e5117a1ef414e47bb8c3e07d434087bb16ae380431b863b0c722d7c5a58b7b1cce3b0435c86bd1bde265c5b74def9bfa239c489891711222ddc5ad8a8f0b8e07146f749979bfa2d2c06a88e111ba10744058ed31ce22d6c0e2890d11222a4c5478a9515062a4452b8a6114a2265c3b9871b0a0e0472769c0d5160e024403e8b0b15862d4c07e80a306be27845418a610eea1dcc2708c7e9d8337f45a580d5013a39dc5ad8e71122e2d4c47088dd083a202c1af8b6f13c2276c5418aad14c229343ba8ebd044a2ddc5a78411129539de0e2890d0e2a376e6ed88909ccf3b3c7568b531cc739c45ad4e0196c61adc7008e7116b62d8c06a861f0c0a28cc5568a4d1516398c73b8e67169539de30f86510ca62d7c5bd890d1bfa2242738c9171b19399e0e2871511ce243448788e116f62ddc1b487931139398e526861f06fa3b045ad8e63169607141c7838b0e2a2dec5a788e7121e)))) (q (q (q (ReplayFast.packedGroup 6 0x29864b08b770f2629845c18aab9232226a530c96116ee1a0423787c10d262dac3c98b6f0bf629845af84e70c42028404f809d013601fc04088c50d822b5443f88791266202c41f8b5b1c821d145588aab0ec62a4455685ef146e2934304871501aa07146384ad58d821fa45b9881d15aa3902530c79f1d65276e183885892c307d45b78a611e3e204c5c1896100fe247403e880b11ca117c030806308363c8c19289da94c31f047918b7f08de1a4c5b58b6f0d022982690cb6f0efa1e047598b5e92b3028404d84dd09ce2562530c9031a423ba45af8b4b0c42171c273878114c21dca791cb6f0c9e2d7c3c087c109ce11bc3498b6b0b8e194c5a585eb0c3e2dfc48181f500fe01f403180610d02298479188970ee6202c4098b8312c22474472845f08360c941a64f238f02139c78f877294c3296c5308aad150629345078a390a22181c084871a9e3f202c40988dd17053c763278d209e170cb44414f07864e3c2a3e0c46f0d3a1f024c9ca911325287650e8ab29b9b204c46547c196c63c1c5bd846f03ea01f4585808100ca2dfc78e86170f82239c6e6890311da241c5bb8b8316b62374761889f105a0edc78980fc9e3b3c1c5bd8f1b8c722d8a681c91d113d1f06237869316d63c1c5bd81f516c6185c681807f00fa2c2c04080651dd236445a580fd1bd217d40598f1b1706220c789867f0f82239446e891d12c2117a78dc61701662d4c04080651e36107421a8f1d16ad3c6e30b80b301aa2dfc78d8f1f1e4324cc54f4f1f96a6231403f807d010201945ad8467038a0e0478e8b5707de11fc6ec835e9e3b32a41f388830f8e19fa78dcb771d0a232c5558aad13ea3c6c1be83ab075e2d6c5a781c5060e120a78dc8a10ebe0d3a681cb631e0e2dec0fa863919b6185407c8d03097e265a78cca9114253c5e3498b6a93cb28044f24f1589ba035430e4d03958e2c2c00d8d03197d3c4e00b80b31c993c4610c87689e1f1f1c1f34f0d843209ba785c07d00c23c2605b815a9a072b1c5858d029e0f3c147684e21958e2c2c71088829e0b1a742374ef5883a120a776c80d16e53b0665b8a389d67028404d8b0b010214c429984cb0a013a9e203845e9d2f3bfc4fd4e938c423a4a638c1311695211e6f0889088df11bc0fa80a1013a0184032884716fe1acc3a08cf908de211c03080650d662dfc63881f51d96028404e874111ce24c466d8b770c2a3ba46908b5f09ba01fc03e8b0b01022dbc27d88130f02005c00c877301fa297c1cc832515222284558879b119608dc20e83729ce70c9c23b4def8c662242638c1f5014211bc04e806100ca211c359874116fe31c467cccf9170531c65b38b6303ea0284237809d00c2019442386b30e822dfc36588e7110a2dec4988ee916ee2d2c6388b5f1a431e646904c718c523b9c5b74a8f8efa1e2c6908b5e93b70e64450834b12f71d4c441484788de2d9c0fa80a1013a25ec4238b7b1ce6239c45b89db16ee3a9c77a87950f2e244c496877d16d62dbc5af8b4f17062d6c31686bb071a22445478a8b15222ab45588a33119a3b045068b6293b7211c5bd87bb13b62d7c6f78b83108e2dec2378b670d022dac690877d18e22dba6f7ce731166239c4238b7b08de2d9c0fa80a1013a026c5638b0b1d66245c5b58b5b09b23484295877d0f3a13745a7838d1bde2d8c35b86230c0637f673788909bdf136427a86170bea02b400d8c998e9232fc0f9876893b7211c5bd878b1ce6239c4bd846f16ce07d4050809d0d023a5c759891716d62d6c3168dfd1d5a239430b88911bde107406a8a8b16962ab407989db19313a5e4238b7b108239cc45b8b670d023a5c3dd8b6a9d83107403e8061085610945a98b57065a0f840ae80b30c2d3a5e5c18b7b0e0e18b435d8ec1128139ce4238b7b12f611bc5b381f50d023abc5bb8e971a422d7c3c58e729a43028404d8d209d5f028404f8eae9d2f1df4739cb6f014202743a08b6b11ba2e0c638c8131212028404d86bb11922ac45558a91155a297c5268ebd16be1364680852a908f25ec2378b6703ea028404e8ef316ee31c45b988470efa1e643cd8b5f16de2d3c4068eed16d6171c782889f11ba2ddc3cc8b5f0b8e1e6c5a78b6f0efa2e0c6e086bb11922ac45598a911506297c5408e9710ae2d4c1838e729e0b239c488892917062d6c35d88c9060e3c0e5598f0190ae3bfe5418a809ddb249c3a0484792f631c45b98ef316ee11bc5b381f50d02226c47389111166249c5c18b6b0d76211c26c8b0b01022dbc65286151cb23bb45b148479136249c5b589111de6028404d8b0b01021d8c299874716be13ec30a8b630c42211a77dc78113cd3a5e3be879b1d2d3bb655884c509b22a445af8a130f02188473cc4e71ccb171c2844c7180fe018c04080650fe21d143e587c90aae0064661829a92f711bc0fa807f010225ec6388b7b1cf220f448888bd1cca238273cc07f010239e2638c97b1c1a01fc0408e7918e1383603f80811dd931c66388b6e9bfb37f404e80a11d662dac5b186b71c1a37744484eb3922a1d02638c08112f62ddc2378b6703ea2c2c34086a716d63acc6388b5f1df6329430a8b630d6e139c77ecebd1dbe180a77dc8870ec63adc3b44c71958e2c2c6384ef98656220a759cac7161618b45af8c7189b2220c638876892f7202c2378b6703ea028404e86810ff6) (ReplayFast.packedGroup 6 0x28024f9cacf13e527be56b89ee93d32b9c4f4408f958e023a4e8cac713a1273e56289ce8073009c01c402f957a00ba4e5c01d13950136013804c8093009c024404b804e012a022c09300620112047cabf011d004e009808e80230044047400f801e023a00dcb3b00352a6e593801a95332c7c00d4a89962e006a53bcb430035295e597801a94932cfc00d4a41968e006a51fcb37003528ee591801a94532c3c00d4a019666006a4f9cb13003527be58d801a93d32cac00d49d19616006a4e7cb0900350216042801a8107020c00d403f807e006a01ec03d003500e601c801a805f00bc00d49cb9576006a043c087003500ee01d801a80bf27cc02f400793e6001a4c6c9f3131901ee524807a92d729dc4b5495394ee254a4a6ca89129926ce54489b293132a244c449839512260a4b1ca8912c526c654d89ca935b2a6c4d84981953626024c2ca99130907b655081ec81572a8405549ab954229024d2caa113d125de556897693472ab451f42e194020b820cfca01033d05ce5008172934328044f74999940226622d0ca570b4125f652b8a3a8b4328a42d042e193a20b824bcc9cf05c107b64d681ec92ef26ac0f6419f934a067a4b7c9a3033d05ce4d08172815725f4055407b92f201ea4b5c97700f5017e4b7805e92d325a402f495392d6017a003c953000d25364a680069f131dfc5bb8af70efa1e1c5d982190f0a301c26c87670e8e2cec3a4801b019617dc4408351030e1dac164858700e533563a68cd49e8723b47c44cdf805a337a070c03301c131fe01a8c7e9adb02746b64dd7807e375a6dcc92d1b7131860148c609e83240c7a14ddd8e8a3e9a6d2cead1bb9346647a8e16942f203450b48b98f363462278c39d1e810c361938da48617244c45c4207812e0c320e4c0970615071e04a81c6817f02540e44021804202fa011c023040d039e01980e6845b00d411644c7806e13c2012c025098d172604c85c8808b007c02245cd813217322e5c0990b953f063cc8e9a9f7f0eac3b74f3b81423cea763c6471d8d329601f8ca49bd300ec6f445e581421792280c03f0a0113f601f84fc89ff00fc27f44fb807e13ea026c0390099179e05085e68bbf02842ef45e38142178a2f0c0a10bc10c7e04f831e863b027c18e4323813e0c8a0edc09d03b5078604e81e0809300e402441e3813a078a025c039009533661538cd883bb02740ee4cd3807e334a07ec03b01f903fe01d80fe820700ec08141018076040211dc03d0475041601d81048643027c19041df813a077a11cc03d047108f601e823c846f00f411b4f6d813a3db272fc5771cbd3ef63cd88a09f7718ac7344f61874e3d827dcc5530ced3ede0ec87429f6b21dc2d4887e9f67154c2db4a83944e1c62536ca8314d93ec602381389f5f0e9c2524fad9516015c72c47bf8f7e19f2534caa114d13eae26684c29f53135c3b54fa78fe61f242bb87629f4b06b41f04d6d917a35b445f4fa38fda1fbc0394fa185220f7a4b8c97100f53e7e2a387c89f3b0af414e4f9b8a22144c25884c69f330b7c16e835c9f2f1b1c466496d80be29244b64f958d96180a76cc8eb0b8e3b647204f9385f209e2548c71915032a045418a5294272a44509851092cf075c25449499292001a184c30900be259c4ea4a079512281a7c8c2d305a20d727c7c29707bd281654d8a0483f307e40fb83de9f1b22043a287491f170a741ef4f899c823e1e76b88549f0b1a0438a4f839a2e39a27c0c65b11413dfe40588e49efb089c3ba4f7b8af620227bcc81d11913dde14c83de9eeb13343b14f73843a09da7b8c4f50c293dbe37788e49ed713747b54f6d834205d40ee4f6b8b7214aa7b4c7a1113928de5488a370c093b564298a5b9daa296a7b3c7a31d353d963d188a09ec715442614f6184321dba7afc70d14f93d7626b87629eb70f9c1ef8179194d282e3ff8a0a94132a645044f59886a0f127abcc8311963d562128bbc9d131a7445f8dd58cf219dc1648179198e01ca231c0df1d123d42230c46301121182519c381038a39a423f8dd514653d4e76c8c829ea3037c31486069e9f28744654f4d860e109423e4f4b85de0a727a4c6b10d5e01ca134c6ab0d5a01ca133c26904ce14ca35fc6bf0e32163c3014f47893a122c1b94f45836611927a1c5c7101a1e043ea88529e83112407783749e7f2f7c1f78bf29e7b00b43b34f3b8b02177a753c4111d4d3ce61bf8f37883e0d7279ac20d0ec93cce3d08e549e63089465d4f2f844a256c3b94dff807a37fa796c83508ae237a795c029005a17d26fbc6431bed3ca63c9876a9e4f18e42f94f258afe22ea791c45d0df2238278fcb3f011d25c654c89709cbf12e42ac4e51984e193c5ff4c71805200b42fb498b91ca2374222894281cb01ec072897714ee262a56ac45506f52986760860294bf0d0c44e49619e0a25824efc91111b925862378b7f0d262dac4b08b7713be239c4838b5b14ab1e4c51049df92c22ddc237869316d61f045b781f50d02298430f85eb0ca6193c5a58b5f0f26139c4ef8b830d82297c4998b5b038a1c545288a551522295c51b8ab50c1211cc67480d51cbd297e050809f15aa21fa4efcb7f0142027c03f807d12323344470889d10fe10743e989df15222a8c45883e907560e6422f832711061d5c1a849df86fa277c52f8e510f122d3c1d18cb116a5)) (q (ReplayFast.packedGroup 6 0x94c12882ad040d44ce1c581c5090544c61108774a25f26040104a23884a288a896c64f222144ae4b18968a253257c52c5127a21614222b8c5c50ae2214a854c2032151449626c9120a24702ec2fb51218c6e17c288fc7a50ec5447631d85f285a70b4c129511b8d3a17ca88cc69d1ba525ae4b580bea22f196c63a51158fbe214a889c70d13b9287641384e5143a0a12888c4d90be9443e18187e110a9443604c85bea217270c507507195da41c2884c64711413b1607986471d89441e4d18a4ca20b1094466510383762732880cfe50cf943fe3278dd2935326a433b50fd8fd21d8a878c68721e143ee31085c71d2605b438c50f98b861f5c42950f7865e43d63a68882a1e7089461650f1827e19aa877c0430a1d26a60d6867c838f071c4b5c96b135143b638c856b0e2943ae262908ca1d30f14873c9a513ed43961128c3ca1c7204c61044c7808614442638512a06700dc0189033164143861128c3aa1bf1fc446050dd897a16ac27d50db8fe21da286cc99314a1435e65b8778a07f206c81f50d5887210dc63d50d3884a2c12868c5750bbd2c161f78a23838a11fa29fc7871841001e29f8a2300be2c1400350cf8332064408e50cd802227ca865c0111491430e5e690c3173543264d283c4a18f2a9c831ce1b0e291a363469062a18b1e4c512503ba0763112861c6b50d8241b460c50c1873e227a85fc6390ca62e3a85ec4d90ed542ee6e98b5ca173064438a50b7917e22f44038caca16b1d1461690b3903a30ba858c7450ec9427e0fb829a9b47427c6458da2a15f196c85050ad97f6107c5e850378c8e40da855c093012e0952854c4c50ed13b1e5a98b4b1d8e2d8a853c4e715dd42964098aeea1472fd44098bf0a1431e6444d509f8d4636aa841c3b7210542763218532a1371d3414787caa133037c5c250978026003c01e5095844a30fa849c04304a542463f487a4a11f1d143fa8768a11b010c289508b903a30fa6eac8bf1baa22ea844cc8b11793a2634e88bf11760b246388e890fe220140398179030619f42fb90878b5a397a4d0c9a1078942164078c829343268455b50838c8e227a840c79320ff30b44098c30a0fb204c641507b9abe265283cc5c70c5e1c4a83bc6b501aa336a263c4b1098d41d62e3880f10a541ce31c889aa0e32db459889cca0df18bc02181c5023941b631d906b81e6185a834c223044231f2833c63b0be1419634190638b821c4a6f3cde70bbd4186183847ca0bf03cc1ba422d84aa094c0f3822ca0bb0c1c5844ddf8fe2377c7a488baa0b7089471b50599886171c6024ddf900e1d1445e82c505761da43e587cf09a616bc6ef50578f2641242e38c3aa0ab386c3894df593d6290c6fa83c2a0a73b7c74950519a2e2322827c95f156d41363c98764a09710d465750498f32300a823c3b71145411621a835ea0872abc464502f980a2b7c5af902ea083134c261503f85fa215a81ec88106e940ee40e8c3ca073194c81bc3a5113d40d606a8374992f050c64b50258ca64092819c5c70a2140c604c80950e3140be20a86b10d5e322c816cd43117940ae32d889e96cf2d9c009800f002227a2814c30715fd409e4f2835ca04b0edc44f4145831e02a40b28144882b22ec45f84151915408e1978236998f331c26185850b0622ea810c94d143d363e54982251b1d407680e901f183e1b2c608501f8d761b04607501d986e307435b8c2aa0370a2c3e6501998661a1461350178dee1be40095015883e0fbc23e501385323d6a2dfc5c50b7e273228fc51f0a4621e2808c0d3081e0d32807c0df0c1140368068ba107222e1a806c389070e2e12805c1ad02b940261c8804304a9401e61b8685185540160d381dca007282c03984db0ed1400614c8fa30f953ffe7d187c89ffb02342d687d116160a6a7fdc083010e1bf27fcc03f007618627fbcb99172a3d045c64ff58362040a7f9c5a70bc93fc63148e689fdf16c42804fed985e1a146114fe39eaa3f8a7f5c425086a2ef27aac8cd1fc23d527f4cfe1179639645e44fe7901a1ec27f2c1ad02b53f8e5e98ce917753cf60158f3c9fc310d44664fdf8b8e010c2884fdd8b6a1c047edc08910793f662da883d1faf02243814fd5805600a41a74fd38e9a1bfe19488828df71bfc04586fa9fa3021c04187029f9f218443487c89f9b1d2c4414fcb836203fa7e4ce7d06c13f1e7e38fc90c5a18cc5c94fc9980218c45c64fc798662e6c3178c08966713542954b2796662c9a7e2c1b10209327e64f8c2e809b026c0264fc39f4e2e841c08b849f4f0e2c1bf8b869adf2e4406f8bc296672ccc608862b17252d1e00c81fd0aae1f425a1cb3f0d6617c259fc5f5030a17c258dc1f50d362c6a59dc0f906e92cde15b87ca9667188c3188b8e965f295c3118a9a965727a43428a56964f30cc60c862517352c8e015802906a52c7e1be83b107322e645e581c51add2c6e338869f161601ca58bc41f06fe11f2589c74509a62c3e2aa84c296171f2415e87d0961307141c5848495ff107c1bf822506ba376423e4ae798f21d1426d85570f912afe3128e6895771c5c556ca8110b126de3bf89b694ab24cc52a4aa191da390200dcaf700352a6e5718a9a95332b6c54c4a8995a62a2253bcaff14ed295e5758a5694932bec5244a419606290251fcaf3147d28ee56f8a3a94532b2c5144a0195de) (ReplayFast.packedGroup 6 0xa4015888518ee29da8ecc02d0052478c8ec51ef910a29da8f6c3a9164547ae5448425065a27ba8f4c00d0016002423a8a4907061b5a8f3c43b1f32232a8f2c02d0052478e30f85f4a3c30a5c3e54c718d0231c279ec8811e79477e006800b001211d45248881005a00ac8eec88514ee1fec3b451cd801a002c00488dd11be1ad40d9841d06ce113456983a9011e28a437b91cd15c5476e0e0871aa3b30034005800908ea292444088911e7b1df479e43e3836606b41f151d78dd232f28eac6eb011d474641a8833011d4736006800b001211d452480df07120d7c4f1897d1f7511d68e28474a39718fc8dec935153d03c607881dea3170ee444f4dbf8dca462a23acdbf08e93f1639f88930e753b4e1838b169b7f192c79547b988e22bba3b6c4e71d7d0cde19b88be88eb2204016800d001600240158c71239a29dc3b684750f72227a62cc139026a068c0ef44758c3e1db423a8b0315c62bac004800b001a473453b8c5918e21a0434e864f13d22b7c50084e7141a28d451c8ad1135632dc5288ab10cd214d476988f715ee36fc473889c9b7f2204006800b00121df46a28e43101636fa769c881001a002c0048e9311922bdc405881d1b7f28fc3f587c88edb2b8c23a8b0315d60024005800d239a29dc62c8f2b0ca6187c3b68a288f7322cc3b4476d864a0eac5698ed315b51b5e1928a8888eb0c9c004800b001a473453b89110f72237c4058ae318e211d45758c5914023f140d88f2b0c9e187c3298adf1452283451e89e50eda2b4c36b80df06fa0ebc1b0822513e51db630f8adf141a28e465b84e71b7e22741bc877d0ed936fe56f84e70c3e00340058009074627cc6df8d449f8b2b8c0068009001631c48e68a7708ea24443dc88df0b6a3f123dccae318e20024005800d239a29dc23a81b323961ee47e2c69d0df91ee60d9808d064a117a23ac32715ae244447091cb15b6277c17a841d15d631643408ac5157a0034005801d001228043dc89e91e56193c30f865315be28a42738a0d038a2b4452891bd0e2a2bdc416883315e6023c6fa845d08ea118c5694c59801a002c00486b50d821adc58189e91222277c47082f50f7211641ec8fc5011d1ee64ef891111c20bd4563806900ce01ac3dc845d011e31647e2c5af0cfd1ee648888e12396277c17a91d108be3f1404581ab117a20ec3dc867ea39711142258fc523954736638868115d62b8c006800b00123cac327865315be473451451d1923247428e9c445123a23828e8c00d00d6334468588e1106a20cc2ac808f239f06ac33f51cd8c3e2204016800d0016002401587670ed21e6c3be879311261f4c50089f30036139c02189030b8e14446af8f1914a629fc83c88530d6a1b0440588dd1605472e1d58b22a39316b433e4fc58822019c006800b00120cdc7e286d71451471e19389eea38b18e479546d792222b5c569800d00160024591889f0822187c56d841f07021b5c35a91c30c722a6a8e1c0df06be278c4be8e68a14f44a423f46d795a62c8c2088adb07022b5c20f83e91222227444f800d001600244ef88e105ea429c22f8aeb011606bc36b8a9b0c8646fe27d861c8daf07144ef880b07021df4006800b0012037c1af89e11d1e32dc4fc847f121e2bdc3cf86d71401429e31f865515c62b7c06f835f13c625f48538f509f8b244444f8029004e002467091bf0c8e3f1409791c1834e077a8dfc9df11c20bd422f81af034a04ba8dec90f1d2546ee31a85f2a3731fd43f98072a36f03441a651b587d20d428d9c60723633b043bb51af89ce1e240218777235b261c2884471844a037c273878900863d4451c8a3d1afe26644f28253023a11c41b151ab89d613b463e51a9882e10640394ce3917a22ec20b841919c5469e0a8867ca34b177429851a3896e14028d0c3e105760f9a8cfc3ef205146766de83e505da3e728cdc2190ec94666183878d10ad45861fb81bf0909126e35388bb117e0b248b080730b021ce43a1849b232f069c0ed516182fe060c8b0519588aa0f7a8c9c2190fea1fcc1a5834f030601ca8c8cb6b0022003c52b518f87320dca8c2c037194246128c6ca5b10a9462e6eb8614a313248c6e25187835203f28c2c59b033b067463d518386be0b6c1b044df89be181a862c933218936262f985f5030e362266ed01119b946063ae875f0b1145fe26a9120a2fb0044009803aa2f71e2461e4d738baa35ca8bcc6190b6232928bbc6330c5230628bac0990126144c5ae4eaf810201fc41f8eaea247131489151738bb61d0a8b8c319095145be18c887aa2db1a9c3498c28a2d724d48125169823a266451e516794e61f8a8b2c7a50ec9458e0ec873ca2c3249c35385f90e861cf42d3857d113614842f0515f8d2617ca36bc9e715bd0fe61fc86d6a2bb3a2c4f350899456172220ac4150d5a42228adc6e70dc6425a8acc5b90e81455e77f8852a2ab026404b8856a2a7027405087c10e7d454621b881b119535264028d48a29f05f43a1514b8e8a1fc4015802d0ed1451e8a59146a29b00a401686a70bf1452e04e80a103ea1d0a8a4c6a70be5422620a9089082609a28a3c09d01421d028a2c5b90e85450e6a188bea283413c466513f8c7a26ea89ec787187544ee32491398d26374a89bc38b21a5131e31784c6a207171c31790790d1a1c64347910285bb0b5416e8252a26b))) (q (q (ReplayFast.packedGroup 6 0x1ee4795861f1d02009c014802b239a0d3c1a8889107d22a5c4af847d08fe0c1c0e291f3159d1ee6006800b001209245248acb15b62b4c20f847b93de48bc8f742499e56187c7408acb15b62b4c0138029001a002c004802b069e0d441d783b1112e0fa44f98a290492006c183847b083a10ac8058b0315d6071448788e1090a31c435a906313f911ee006800b0012477c5658adb001a002c0048027005200ac1a783af13e6092400d8307076228a41a883e91d022b4c06f835f1d1e27e423d847d038a2414575914d14ed092600680090016009c014802b069e0ec45148f2b112e0d4430f8e8115962b6c5698249160610ac3dc8a77080e47145718ad723862bac36589e90d2e33ea3dcc00d0012002c8ef923115962b6c569800d0012002c013802900560d3c1d88a29075e27cc795861f1d021b0457586550f722b7a918cacb15b623bc569842b001a00240058027005200ac1a783b114520d441f48f2b0c3e3a046748ab1156e2b444af847f038a2bac31f8e6915c509267958027005200ac1a7889715962b6c5698069001a002c0048249083a107c4f788df1e5a23848e8882d053a06b41f34249801a0024005824923bf471454d4249801a00240058a01004e00a4015834f076228a41d789f31e56187c7408acb15b62b4c1248aeb0caa11c456f4249801a00240058a0115a6009c014802b069e0ebc4f982251d020ec451480df06c63a3c4fc89e31c060d441f48f2b0c3e2b2c56d81c508f611fc08e8907049229dc8ef86b513be3f564058fd4a45f009c014802b245b101c1a8500b95a62b2c56d842b1606246c80551d58dd24752915c3072453171c42b521781aa485a913c2ad08f948964168942a44718ec2fa5221852e0f9a895d12b0089487e2cd8772a43b0bac3e5500b95962b6c569802700ce00340058009083a107c47088df13de1ba437586df2015486e14b845707cd48666f1847e89c71b4c2718602a42f06dc0985215901e232a909c6b511b948464668dbb07f1483e70189fca017402c047920d85de0f9a905c11b1c3a0d82904cc931499481e499879f1145208e4118970a40b1e1c577443d887a480e06d835ea4030bcc11e51ff805a00ac3cb876aa3eb1a742fb4d69925a35a256bcad7086a1b048ef514d8c9645328f8c34f090e0d428f6c4b30a7947a64f28360a3bf18948e1448f891e1cf2670c3b719c147665068a00a1731b0c85c51cd8efe2bba7c2c4e71ea12b2e006800900162b2c7c251c7801a002c00490a5910a3e167c28a769fab08947408cba9f0b009c014802b08220d42740c02706fa3f52565c027005200ac4428afb07560d3a563c88514911b5e1fd83de88eb18ec07e433786fa09ba013c00d0016002423a8a4923be006c013890923e900765628abd003a070c0de85be81c71ad4472406b88723e5a013c00d0016002436b800d0016002419b91d91516324c035835f158e47fc01380e3153203545658a9b0c3a3cf47408b029e7b245c6eb4e81801a002c00491df0036429419b91d9151601ac02b88ca98ef3e4442b4acb8016003400480e3153247fc208833723b22a2c649806b06be037c8f68aca96471adc74940e381c647d22c9c48302d611f2071cb23001a002c004833723b22a2c649806b06be03541ae802723be006c55e801d0b26171c51d8c771d02443407180db15362b2c32286169d0301ac006800b00120cdc8ec8a9712be070c23f83ed238d31de1148aee8b270cdc8ec8a951c36164a591c06b001a002c004833723b22a5c4af91df00360c14903847c8b2747948ff802d0052003400580091e5617dc34e868113d21c6c38981c50d6e47c2035c06b1606009c20e8c7711c101ae006800b001210d48e3402798ee003400580090d6a477c00d833723b22a2c02b80271606396451f91ff0fe2003400580090d6a477c00d833723b22a2c02b80271606396451f91ff110222f445d841100d62b6c3e4842b10162342013c337110200b401580270fa61da21e8c3d1053501ae006806b0b5a19c42ab4337a3fe0034005800906fa47a454c84111645009e006800b001247fc79e91df00362b1455e801d23b22a4c5458a971dfe324c4af8c771d02107446d835f1f0a2b6c013920110aa2164241847d0b26063c1f4816b240e25c445f910d134e1a048e680be804f236c7c28adb001a002c00491d91516324c20e835d043a47fc8ef801b004e00ac17c8307159e09bc9018681066d480e013802b001a002c00491d91516324c20e835d043a0be48ef801b060e2b3c137835f239a47ce1d68acaa39b1ad479e800d0016002423a8a4923ca037c73b8a9b0dca2baa7c2d1ff082247345914e8198ee0034005800923b22a5470d8a931dfe1ad48ff8f3d23be006c46f880b10aa214c17c91f315d6479490192051532104474088bf036e3e12902c00d001600248ec8a8b19263e448ef801b060a4812740ce8123fd480e8ff800d0016002490181b703863a0454c5203a3ca480a903c00d001600241f591c6a40b4794006800b0012476454a8e1b0d6a477c00d8abd003a44340de920398e21c52900c2ff1f3221528ffc00d0016002423a91fda3de29228fdc445124647e636f88e0a3ef08cc2238378a3eb2bac8f9c00d0016002423a8a49005a00a42fb86a723dd47c6565863b153531de006800b001211d45248881005a) (ReplayFast.packedGroup 6 0xe435b83d1147647fc32785310f4627cc183813114520714312838b0e2a29644af848522660fa47e788bd122229021e9c009125240b21e8c00d0d3a27a43538a570d6e1a046f8801b0c423a4c5288ad123b100360048df1003600ec01f88bb1182239c2088a9907a627a41e88911124e29048f18a57001a3f3c30e86bb119e2a6c5588ad1198a28ec31091d8998b193c66243d18012021446083d107a622ec2088a9911ce37c400d8881010e2924662861f067e17dc880914b15262a5465b8e1b240a2a6c90e87cf147e136451d922f942e280290ec5770aad48168dd8d7b14ad0f4615d83d0a3e70b0419051018efe2802662c33f0be50f4e0048083118233144e8833f0bee0f4c8d484190aee44021e9c00908120f4c205867d0aee01ca8f5c2f904e5478e0048083010e250438191df8c723fe2662c679198a475e0bc815a9f9f10ac8f54df180122744042808700120c9c44087fb23ae3d2434e86af0d62105c10d855719ae37c44388fcf23bb0a8c16551d7801223048d4833f09b617da8a6c6a71a1135ee004803b007e18746bd8cfd0d6a28a47278a3aa29722444428a7713720c9454c838315112bee004914a937300244e8841115f64534192834b13720d328a6c00923ae245c5208929125e239c8e2801b0822020c0428087151247744f78469086a453446091df23ca47cc51f880f19062ac45688e8b0d3a27a43808a89148229240048a57007600fc30e8a9b165e280412489b70efe478a8ffc5ef0bd614aa8f9c0091182021c3a287cf0af21a742ab51e585720a6a8efc009238a475c47389171252292454491dd13de1044041808508d245344608afb06a6477c00489d11e9217bc84751df8012290400d803d0072274451f880f19062804558877f1d161dd411289f31e920c54137514d95f6475c48b8a4112522924208914d23be0d2a8f1c3591c6d477e0048afb23ae245c520892914924714208808513a24534163834d0432352418f817d094547760048afb08222744193876f069a477446087f1233a05dc6a451dd80120c9c04189d1030a1a740ae83e505723d2257dc00923ae24bc52b8917148224a452488e7238a006c208808506fa0e9c1d48393092227cc5148a890f1a18c44488a8b00ae2bec4f7832723ba0f7c46087f11f3947760048327061a239c04189d123ba05ec0ae83df195a0ae41a84afb886a2bea8eec0090106061434e89e902ba1aec1868fe113dd475e004841113a2475c6a488bca3af00244e8806d1e9236c28eac411030222fa8e8c17d095147360c081dca38f05ec0ae51c5925a10448dac7fb11793c361d38f0c833b16440ce514da36a0c9c4f78325151210d48a684190ff6034c00d85f30bee187c3b08a01136e470e1be8352a36b00244e88d48a29b00246b5c9d11ad5452e30f8ff9165d10560048414a287245445d4415925e105286dc00913a223f44858a7722862a62852c0df0231418e3cf900b8caa226a7eac06906e93cae3d088a29d03244c46f4d55835203fa648c6b70c0531c606e8c70833f0504211819e98e31b343024b038da60a1257bcaf7046d2bee4db8a0095ef0bcc90e4af3894e128c438893895df03546aa4aeb8b66140256dc6cb0c0915062a085cc959f115446f4acb8c96246c44f4ac58d962332124c6b70c09023e48e889c805319dc2da87c8804f20dc37988e4803b06440c988cc801b204c500400b91ca21844704009801a002c0048029149247bc006800b001200a4524801d004e2bdc565808f214a2a62047c02715ee239c124890d11ea2bac58191d718e2116c22e808e804f239c1248027001a002c004890b11e2242454c8b0315d639c422591d50dd61b9446f82f306e60dec1ce80fe957b076c3a044d1823e14440db84d088f73b04303406985e208da033ca5b10ad00ae27391b2803b007457d80298492009c014802b07320d3a00ec01d15dd00b638689f6803b00340058009159e27cc7409205110e009c01680290056471c56d806700360c1c0348a93152e3bfc65b895f08f61f4c3b4876b0e8a1e945798503101a1f5c3ec88570ee61dd42c78223236a2b1455e848508fa00740c88c9088f700340058009159e27cc9028e8100d22a4c77f91c715b6019c00d830710aa203451f914b23dd01a6016802923c62242033c00d00160024016802b23ba47943a28af3238e2b6c006800b00122b3c4f98e81240a09240138029005622445458a9700ae257c1a78351072e28a40338b03103a399c23d4067801a002c0048e8100ce31c448991ee80cf0fa456d824900d2019c20e845508b6117423f841b011e07148eb8aea98e30924013800b11be23848e8883503622b8e11b837a95af248422588de95a7203442a4acf8492009c014802b072a0d3a565c7fb23fd1ee63a290da8493003400580090492292456b8af70f722b3c8ff87fb23dd1ee60068009001628043dc8ad304922924795861f1d024814565889115162b7e6498cae959700340058009049229249028ad715ee1ee47958acb15b62b4c4738901121a23d453b8aeb16061fec7238a010e3a3f5446e4ad79e56187c740800d001600241248a4915962b6c48591cd11222b5c5758ad30f722a2c649835f004e00a4015834f06a20fa454b895f08fa0c1c56783ad1452037c31a8a9a95af00340058009049229245658adb1216)) (q (ReplayFast.packedGroup 6 0x1ad47044d399a722ddc4b085f1097617cc050809d00fe01f404080650e8a1d2487f8b6f09f62dcc2ac89d116be1e0440680af018a02b433e8b4b0c322d9c5b1923d0d6a1adc6d24d3992c217c469c80a1013e01fc04089190e8a1d443aa8ea2a4e73a0c9394eb38142027403f807d0102019435a8eb30e762d8c5b586150c2e1aec4a384bf16ce156433c874d01662742939c1f511913b0e0ac867c9a73258444d87510be107d63a288e71a722dfc0fa8b7b12c222ec050809d16e63b0c5bb874f16de226c40692731b822dac31f86550cb21cfc5b18b5f16961ad4937527396e63b0c5bb88e71a722dfc0fa8b7b12c222ec5b7880d0e9e226c44e8e0d117e237446f86b5090e2d6c4878b6b0caa19649388b5f169649be3c0923c9d8734e45bf81f51de62dea757c6cb16cd07d669c8b7f11ce07d45c188f116ee1d1475741f591ce3b0c5bb890b16b634e45bf8e0d11ba07d46d84ec39a722dfc47387fb1e0a22ea69ccd391706239c5b7926f16ee241447e890316b62dec5b58ec3228e338432a927116a6187c5a58b5f01be139c3c091b3044a22e45a7526fa4de3b2a938cb630dca454a937c8e714aa2d6c4838b6b0c96451a936ca351cd1498e05a88829de3134c4e880cb0be6446c23747bb8f762dba759c0a1013a1ad43608da58e762daa3ddc5fb24da1eec6d28a8b1de244e47598b5ea273270c5064eb38bf63acc3ca84d916ee25644098c8c9de323142fd80a1013a01f40408ef09b4b23142fd80a1013a01f40408da51de3188c3138b6b16be44e4382846f0e7536963dd85fb24da498c04f809d112222141be8b7f1b4a2d6c20884ad125a2ddc4098d4509ce3bc44ac526d8142026c040877d0f0a468c5af47bb8d822dac04e86b501421eec39d526b8b961c62934c06300ca230433c840718ad499e33b8b66a4cb03442f951a38a62468c299526391ce23cc8a38b6aa4c310fc92f81771909497e1c9834ca4bb0fbc5dd525b863621da92cc7a10746227292bc4070f85495647888c8a4a72eec5f3905b17bd49461838aff17922f4440684251196493e55b895f08f93f567ea8376a49b241480a4b17883e2c5c873d0e70785492e14c87cea4870d3c1a5818324854926193834b248f100c2028072a48b0ca43a4834f06961d943b381830b0a490e1648072a4830ccc19a8a88a47f0ebc1d88048a47b18a4704523b8c7217c291cc587030e01ca91bc2e510f148d691886ad04d2299c919c409117948c645f88bb0816299a917cc8b083222fa902c7d70a6e1ec28ffc5dd0c921ce28f1c44f11c1477e22688dea3b32d4c008800f00262a228e4c7470e922a228dcc1b101f946a6496831b10fd464e34991baa2fb0ca419588cea2b7452c5fc88f518a9452e474890117f544065fc8be51e6e2f3a3f1c05f14ea1f8a86dd1c90cf142de5a580110026003c5145097a05a0d741af822501be2e52816ccaf1825338e18289cc801300246714cdd80123372809c0092351400e004915aa00300248be4d49801235227ffc00923713fee00491929b1300246c4449b8012126a6eac0091ba93fe600490b69b4700246d14fd18012425a7e7c0092005377e0048dde9f4700248004f5b8012404a042c00901093d260048fd09be300247ff4b1b80122c6a041c009010500ee004803a810f0024043403d801200f26dcc0091ff100fe004803e9adb00246b64daf80123d22505c009141509a600482689af700247ad4d6b80123e8a533c00914cd350e0048dae99af00246a14ccf801236e2656c009195933160048cce9957002466b4073801201ca653c009194d322e0048c8a87a30024655400d80120f44006808713a21fec3f88d49100a006c51f8559198a292446790ff153628ec2f08d6b0be635ec067817d0cee1cec51489e914ae189450086b70f0220347044d6b80120f446628a4921fe28ec4678a9b001a1fc451f87fb003627446a4861f0c96295c2e380d30bee1314500878109ce386475f4cc58012021c00687f1100a15644e88d4907a200ec01f8cc51af635ac67e84d90c9217dc7fd81770cf935ee0048087001a1fc4402855913a235241e880831ff217cc0bb81830cfa22fc7fd89150e0935ae51d83d1001a20143fd801b1ad644043f88a3f0fa6187c8a58a931dfe32dc6bd8a01142e203454d88532376171c52b4d7b80120f4400688050ff6006c6b591010c3e452c54a8e1b198a221c04387f10ab227446a4808302ee033c0c1867d117e1c9452b865d0e0235ec48b8a98998b00241e8800d100a1fec00d8d6b22021fc451f89d11a9200ec01f861d1536331451d862722962a4c65b922e9ad7239c86d4cc589b22bee06985f68b7f1b2c46443d1801235ac006c009007600fc6f8801b001a1a043538a5707a22924484910115f6452c54a8e1b0b7e2a6c30e8cfd0d6a3af451d45bf80120f445248df10036440400686a714ae242457d914b152a386c54589c300ae021c35785e30d3a27a44e88f49054a1a0401d803f007200bc4e789cb0bf61adc7fd82491d7a1c543898a3b036e063c8ff83d3145207140e08e69153216fc544832d1ce227bc8a88a4087a7194409843d1801a1a9c52b86af1be2006c4e883d31532233c48783d11535233e00491de87a3002400686b101061a9c4e886af07a6077c54c8a57010e37c42f1869d13d21a0400d803b007e) (q (ReplayFast.packedGroup 6 0x463a51bca37156131867478dc296af23ec35d8ce88fd71fac45d485184f209dc105823c88df193c6e5410d8d8218946588e7d201d01860308b5f24ea027678e8b7a80c301845bf8ecb00c22dfc9388cf916ae0fbc8a3926908de028404e864b123624c439d8b8316ee1ad4212927916c648ec79384c51d8e2d4c7f08ab1156e3a3c78c895f18c24054775835f08fe035408681090c32137428788510a153186235806300ca3182763d27919f22d5c938914712362e0c212809d08de0284325873b0d6a24c45bb806116fe0fbc934835524fa3b1c5a78ef1060e450423e527999f22d5c938914712362e0c212809d08de0284325873b0d6a24c45bb806116fe0fbc93488cd156e257c93c927d169e0c1c23e8ef11dd549f6325927b87463ef293cccf916ae49c48a3891b1706109404e846f0142192c39d86b524d223345588e8f010201f42fd870522be2d4c235806300ca3ba46308e6316953a168ae8ab09a43324c6584cf9a28e01845bf8d2119f136463268ecc9a43027423780a124ea2dec325873b0d6a451c4988b771d0a49a46c88b6311922ac45b78d2122b9364693a8b7b0a0649e42378f272476192c0408d91194a186293cc16d1e153a16742914712622dec93ac0611da149ce3658a0c9d0b451c0308b7f1d0a33e2938d14700c22dfc5ad89351d95451e030914716fd49a60308b7f11ce451e8a3864b1d9511be349846ea2a71e345a74ce385fe338a811c37520460de278dc4e71e2f354c5074f0781aa361a779ccf708cd3bc604f809b06fa0e2c5a782190f3609e2759c0dd0daa1812757c21306a13a963c7805980860e2c02c4db582da19e47838882918f080c12847bd8b22167c4294061814202746da87bd11ce249c495891516f6018435a873b118e18d45b148c78f7a249c5bd88e7122a24ac0308b8300fe01f404086cb118e2d9a731c42b19612a3e2aa86768f7b451c7598b7b151e1ef43268b4a951f3acc5bd8e6317062a3c050809d1b6a1cfc35a91470c3e1fec3f88b7716e623c472c8ab11bc23aba731ca8f24e236d47598b7b0142027439f86b5228e2dbc73187fb0fe22ddc5b9880d128e3a92759ca8f014202746da873f0d6a451c30f863f0caa2d8c5af8b6f141a28e465b84e71de61fc45bb8b730f023afa547cdb51175231e04e8db50142018435a873b0c3e24bc5ad8b8316ee05b43268679169604ec7598a8d1516269402b8a8f0fe2437c1f48ef11016231c3e5827b07aa0f1c5ab4ef1970605b403f80811cce2d5c1ea8c57907a1f2a547c6770cf201fc031808100ca2dcc72f8559101e17dc00c88cb24d2315c14e841d064e22d41ef4061925e2d6c5c18db516ee2a3c20e842b084a2d4c5ab80611cb23bc45b940619b6a0184778c40721bd36d634b846e80c32acc77f832d17062ddc03f807d00c601845b9880f080e495c186829d002a084c0ae834b0d2e0e544608b4f0fa61e347304a8f970624bc5ad8b7702da027c04d807f00c602045478b4b119a2ac47458de11b6a0df41c1838d16a62d3c10c8279064a0d2c137877d16de20f445a8407043a427c71b87cb16e536d66da8b630f76187c32b88910f162d7a6dac64101a24522547c92f16b60e3c6da8b630c6a23345588de1151e44fc6f78b5e9b6b24bc5ad87bb0c5636d4759c38f1d5f22443c58ea58c922d7a707c1bb0e2912fe25f84fa9b4b12fc28049d1855e11f2185c915117d07d61bd826106e905b67578b7f0e8e1d244e880cb02da1d4478285f682db383c6d2816d16f61d243a389d101962dbc3a28b731d5e2dfc0fa809f01360c2c78b8b77101a22445498a8b1abe32dc02b87730eea137410e8eb316be285c5b187c11d4a17dc2f98b6b098a1d6431d85c704e62d2c8468b4e9c1f05b45bd87491d5e2dfc30f8e0d1de217c26d2c16d16f61d243a389d1019622041be8da5069e2d2c10c8e0e9d67028404d84d90a593a963e08b6302da2dec5b787490e8e27443a28b731d5e2dfc0fa80811d4a24544978b8316b6396468c86b51d662d4c31e80f9237d3a968a992711d493c5e050809f00fe02043fd887910fe244c41f4ea58d6a49cc5c1430b96de1d147578b7f02da2dec050809f00fe02043bf8b7706163a92757c16d1d953aae0ac83e49c1b11bc3e086231e2d369604f809d013601fc1be812f01d62d4c11e838707062d3c7868b5a9a7322041cd8374928f189c704416d92c205b487f8b5e82db019404087450e8e156469c896100fe01f46d28b6b02da1ad433b8b670d6e3c6a0b6c16d170649d45bb8da516d6171c5b7874516e620343c08e0d1a72187c4b081f5128e2dfc48888bb11be22fc3e9874f10a6227453f8a85090e3a2c70d8b5b0eda1c645b181c51d55251e3c08f4114fe3a2c3b68f1a82db49d45bb8da516d6171c5b7874516e620343c0806501021d1c2ac8d390c3e25840fa8b0701222b0c4a388c9143a2ac45598ab51d163bfc70d876d1c6e3d0487c885310ae1c4c38c8b6316fe1f4c3ec82d102da191c45d892919422d2c5ad81b918f536965b7874516e649d45bb880d0f02019404087470ab234e430f896100fe01f431f8b631b4a139c6a28725123619dc7578b82a4eb1d143c992750eaa1d243a389d112c249de06585f6a4eb028404f807f010221e443f8919107d3a8e65b8ab31541369630f89610142027431f873f16c6) (ReplayFast.packedGroup 6 0x9e2031c2db16f6018403e8b5f070e0e445a98b4b0c8a3a1a030c07d16be3c746958b5b00c62dec3be809d00c22dac03e8b5f0f2a2ddc48488911516015c0328a5f1da102461c9808188960dca032cb7b00fa2d7c5b7806116d61e545bb890900fe02045c1883d102636d43e08b631b262a845b98b7f1e0a1002031cb7b00fa2d7c0318b8309b201845b587c116c61b04479809d02da1d8c7068ecf012222445bb8fad16e5018e6958b5b02da018c0328db50ec63b3c0488a5f10111f062fd87c100fa44945af4eb7886a0d72706c16d0ec61d9c767821922a62dda695c07d16be05b47068b7f1d6e13646958f050ece0d042fb4eb780c22dac16d8b7b121a41d45a9809d00fa2d7c0b6877d0f3a1e544488b4f16ee2dbc5498307044a3bfc6bf824d1d6e080c26c87689c1b0b6c765409d80fa2d7c706809c9dd70e6463a4e0d80c22dac3188e0d16953ade3e980911dda215216dc07d05b53ab62738e218a1232345074dc18666220a651c1bd1945285e3c58a1709ce386203ec07d1b6b05b42698e209a5705b44414a5f9e0a49d2087c6bb0d0a1c4a050cd2b112101f65b7816d01421d8c7678b7700fa2dec3c5806116d624242e3809116e61f4c0878b63101a214c7568a7e80fb01845b5816d01421d8c7678b770b8e018c032809110122dcc3e98767021e1f045b7878100fa244452f88be80fb2ddc406806116d601fc03e8081170637044298a7d14f629a402b87b11cb214d435a86bb24cd2586021838b04a9043e5b780a100c22dac0b6807f00c6020403287630fa63b3c0488b7716e6202441d85c70f0220343b68e8b14fe214c4738909121e37045bd8b5b12c2227446f8487117d02860308b6b0efa02845b18621021e2dec4b087930f362ddc5a78b6f09ce36d430184e700c22dac2e386211472357c28880431dd536d60308b6b00fe01f404086b50d6e36d45b34d938d823962087c0a116c6221c3be850302da2dbc6c98b770f4a3adc0878ce50eda2dcc3b480918fa61fc4048410f80c22dac48485c716c6139c310809f01362a2c50788910a220df4137821d1c5646cc0878b4a9d6f364c44385031d6d43ae196845506e5364e0508b6316de139c0308b6b0c421df43cb8ecf169e41d45a9838721d62e0c6c9889111fe24345bf8b5b082239226c9c2251b262a4a891c621141943ae0308b6b0c4223cc360889122722a2a40cc6c10c12345c23940a182da20645bb87930f2e2dec5a78ecf01420df41c8838716962d4c19280f31c6a1da40f78fd4814320645bb879316de1e5c5a7877d014217ec3e092809c6b0c94079839706ed02860b68ecf0ed2080c0308b6b16f618b45a580430142089483a8b5281433b3c050809f04a226f46bf8ce5152622444738e3510f541d60b689969d9f1f4c3fd8090903317ec3e0881924762dea40cc77d10323ab66f0806116d624243168ead16b622441be85fb0f8205b476785f116a618ec1928b4b07222d3c10c876906961f4c208809181222dfa756cead1121206683a87d30bf61f040b68ed111821da40b6833d11051b16362881924a941d653f806116d624242e3877d0122214c83a8b7e880305b403f80630fe21f2c86f876903e2100414d5075901617ec3e08b6f101a2dcc3f892709dd31e3c83a4edd87de3b4a741c4d30bed02464428b7b01221e6c04f809b160d39b60688e15875a0d3a583c2191c29284e1d3834a81232d3c0488b6f0f0e1e245bd82db9e3a2d7a048cecb169e0b6c0488b6e8adf02ec701811e812318e45b1806116d63c745af8ee9169618bc02184e70ade2ddc2e38a13012115be78e8b5f0c722d8c2738ee91696028404f87930ade2d6c49990c5113a21f45a9837d1016089406f8779158747a4532456f8f263c745af84e71dd22d2c021896100c22dac050809f038a0e2c2b78b831232227443e880b0ee6298c70192891cd915be0308b6b07160714273862f00861b046a9898f141e047c891850e85b72d3c16d8b6f0ade2ddc4acc793114115be0308b6b1e3a2d7c7748b4b0c5e010c4b085c701223c648468511098a256491d8b62812301845b585c71206294453f89db1c7e214c5ad82fd0606202c0308b6b12062c1c0488ac3102620545c19103123a484a16dcb4f1dd22d2c78e8b5f06fa15bc3c98b771dba01845b585c7120618bc021809115860b6a2b7c37d00c22dac78e8b5f169e3ba45a5862f00860244561928b16ee240c2e38e8316b60b6e0e2830713b629fc5428a8709de3c6470d895f04a6095484685110e361c64242848322c20b6c158856f23093a0e741891d11353a0e5a78ee925162ddc5c18e8300c22dac78e8b5f0b8e240c7748b4b0c5e25844298ed914fe2d8c78c90eb24754a2e050809f00fe0204555928b16b624cc43f887d0fd220fa945cb8300c22dac476837d169e3c745af8b4b0086258403f807d010207141cc8b532512263c02b8b5719d22d9c35a8db4a51301845b58f1d16be18bc4b0811f023a02ec06f8f2716c5411e4999046a50f247481252858c460922941c40711814a0606885f6a4ff0a643e54e0d8c3e3834932527d84620dca7d8c3ad0ca203447d85279888a237a93ac9171b6149c60b6807f00c623043e584071fa60a6a934c3e90cc9451e2258de4a2830d846fd82509de30abc15a84849d8f15cc2b6871a9b9703e405c4cf9864a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136c2f853298722010c4488e050235271e1c88043138e2242993c2bf063d4c96326929f0be54c8e0c385f6a643250c46e531f8436490c3b45017a02e18726f1cde311214c7622a88e4a4cf1b84933531b86560ca4520482585ca0c7a411c82510454c6622788dea62f20744a353159e5a237c4198fd0a62703341a65311881e1034039530f8cf219dc0a8854d00e54c361d283a300914c2e31c86149f4310247d0430b8d4e0c2a984c7a30c9e0e8c4505307872a0c9492152f7a5ee2e2c1c18b86a5ef0e3c1c48bbca32f1d0c8cb8738a36b46d497b9302a60b193c3cf8aaaa60722f445d86af20250a7e15d829ea5f7243c97d529da53a2322750c81d1d4238da980c92913ad4bfe1e1827b0f954bf6109834ea5f70c1c89952f984160d2a97bc80120254bd632591bca05b2f048168ba8852b0a5400852f38d4e450a978cd4911814bbe437873ca5db20ec47243ff87fe0ff403952eb8816102403952e98a6e27327edc08b1fb54b9e91891b5081236ba918c91324614b961a58eb506a148d660b880d1825489e495923493a30ad44e842b18562489a971c28d07bd48e61be834e80c3018491c523f80c248fa921c061248549260309248a46b018491a523180c248c2922c06124893cf60308f3c882b018420a400980c20022809c0612025400e0309002a00301848004d4980c235227ffc0611ffd36fe0308dbe9ff701847fd4d8980c2362224dc061093537560308dd49ff301847fc4e8980c23a226d1c0611b453f3e0308fce9bbf01846ef4fa380c23e8a7adc0611eb500460308010801f0184007401380c2004a80bc061202d36be0308dae94170184505426980c209a26bdc0611af535ae0308d6a94cf01845334d4380c2350a6ebc0611bad335e0308cd6999f01846674cad80c232b266fc06119bd33160308cc499570184655404980c20122025c0610095334e0308cd280e701840394ca780c2329a645c06119150f4603083d0a38f0f941ef81ab238d4b866148ac518a939fe1d08e7ea5bf018434f869b00e54b7635b8a0ca5b703440c085f2a5b30e3c31588909a0b189c6824cdd872e034466e413d92d204f44ba52d7865a34dc372863501f203ec47286150b663f4495182ef07ce05e40ae52d58e8e1d2452452d3858e0d42865c0610026432a78fc0610de61bd478f52d180c24b4437c86f7001d4b4603086f90dee004480b8a48a59f237c731837aa59b01846d78808a59716142c385f6a593018410c919b0ece161492152c7989e10ac5fa52c599ca4a3a879d0f317894b0e183825309de27e45b552c188560d7a7a7c8130f023d3a95fc73d0e8215fc2f052bd80c21b946e288dd08b2334c30a524780c2491a66ec061236e0d3c66e92bb858a061c20d52b985920b1c1a952b78c2a187432280fca19b018400990cca56b08641a752b39ebe214a958c5af255f19fc6928677255b05ec80452aba55623f447f8c30a55730cc4818c4aa55323f44808bf4a54f185c952c0ad01f94a8e22b83df05de23927d2c1b31f494a8627285bb0a21449e8938606a53f018435286a900e54a767468774a5371f3c3e482ef05354a660308011001e004c4f74e53883e0e0c7294df180c220b46f887cd11be1d3494bc2ed053548be030922f1175456e8ad8c50a52b2f4c47a8be2a527018426c8dd30ec61d9c59f8587058e01ca948ca6312fa18843608a0ca51f08943c487769e570ed44998f2aa51b139c3148b5325173b0430452898b5612f42ab52718032154414e526780c215340398699029619e2925c01701fd40260d49008a3ef05f40ed51e5836606ac33c51af82a20f928d5c4f70c2946663749195906623728c3c30f10f503de07b8082a30b06bc05c50d18b4643428a9c43506c903a60748082a273178439c513783a21cf26f2c2331bc9434e0de910ca13f18fc30a507581be46ca834c5790ab1410633f867702f6056a804c0b302b539de03088e11cee23727fec381083e2c127e8c061001e40027d6c5a30aea178a78ec23306e507860ef81e102fa011c09a4f0587460f9c0fb82369ddb116c7674edd8dee3b4641b88dc9d9f20e446f4ecb85ea20ea743c0610022004c0078a769cef06bc6694e6385e601fa715c0fb0c2d01fe030807e9c1b018437c90170022003c8ec803d00760dea238c62908e137fe1c08e6296df18c45b74d9391ee364a59dc331167536d6030817700e528ce3128a3288e30dfc2384d55806e46aa695c03520d1285e3138a16928f1e144a34b83901a49ba5bfc6511ba52dee31491ae96ef23ec89b4a2391f6288a5b9c90721a52c164838b04838f02540e34b4791022d1a5b7c38f1ced2dae4828edc96c7242c8cc4b5f8b6a3ff25adc79120112d4e3c0876c833b02640ce4b4f8e9a492a5a5c39b23ed297e31a91488f830cb48ca47bb8e8e4102200c2eb213d0b6e0f891e482db02cc8c3409f80c200440078013140102760308011001e004c54c409b81663552040c0611bfd01fe0088fd080fb0e9488b4065898a1daa031c4d90bed018603082db16f601945a78063071a2d6a031c2db16f601840328b4f07222d2c1be806300fa084c715407d85b62dec0308065169e0e1c5a9832506fa01fc11b807d01022e0a03ec2db16f601f45af8065169e018c5b1806107222d2c32887ba80cb01841be807d16be027c04d82190f3a) (ReplayFast.packedGroup 6 0x17cc03681750c3e4a5c3e58e2128cf11949f684689c43202c7dc8a3b007600fc33b85531a4a235c4168a9b013e178400d84e70e7e46442e38e20a7df22ec9f794669f733ee4007546791b211929ffd3ff0ea24e5c1ec8882a8cb507ca30ce8d1a2146361838905101a1f548c65455996650e433b5447801e16b476153ff89b6134ca2a944727fe1d7c291946108d20214a31d3111d770cac75d546189b6511ca2fc75f27db0c949f64055988a302461e8bb518322e6c40e84e700860152a26cc05176230e460a944d172d51763d583c2a8b7311c5e78c3f20b62eda929cbdd24a62e8aa2cc4470dda50ba9a8d35118aa31444788c4c891f124424754278c2e509c30a545797ba204c5f0545589b2136c9cb93ff27f2511c3af87510a4650f437988db0dbe1484988835327464f841d587a4a8a730c46168c2f178a507c5d65451a6220d42a04c3c517c54ee69dc9409120a2feaa27c4e71e9d513627390eea897314c6228c09183230f468884e71d1a390aa24cc490faa313aa23d3ff0ea2148c2699397110602dc042899708bd511674388851e3d510e5f58be917e22d4c5fa53ff8116397c9ff544182620da409c543f811a117a9f2d3f927ca056aa1ec8830cf219dc05b943896f708945bd543b903a234aa1cce5f0972021aa1bc325069d50d69fc9396a86718d4a1454318cf64fe42f9542f801e50b67438885219550ae49990c0a853185c30a8fd1284f03e427c803ea84b032c042540fa81e4412a11ce5f0ced422e8458c46a76b4ed45fa890718611486290857d0bbd3d266dc8f48a843003c00d541f844a32726bec3251af94d469a88c5311d6312a9fcc0af27f150766268bf9121e30d29ded3bd18aa313447b8c34a83701bc038841aa833315462688f917f1083e10782ca8a47148c8f2801105da02043a4875f06520802a0bcc0b188e30fc60d8c4d173a50545e7535191d24d42a0ac0df2519504e49f889ea823075c039540fa09e2ddaa06c2930401502e22b84590021502647593b8a80f3a3482d5405919a232c9e68813279d500e17a82ed0f95500649b887aa7ff06cc0d5867aa7fb0cbc9f680d3041e01ca9fcc17702b5148e04593e3011a148c234832f08ca1d7c26d93eca7ef316c6048c190c4230ca9f4d3d718a64fa462a53f598aa311c7508c3e8a474f8c046808b002a1bcc644867721b616ac2d7815b02ee05e446093f50a4617ca9fac4c50e9217cc9fb93f927ea224c46e53f591060cbc46e845f12464fd49fe8c511816306c6238c35187e285e2e38a16a7fb221461e8c09188a30646198b5327f7296c7a053f98e92220c19788dd1242117a9fbcd25110618ec1978de8a7eb312c4428c4ca7e7404c46053f1a1e62eb2990c44b26414fbe66b88c0a7db4c449f5c39306954fa647f8c36a7cf221462953e582f20d429f1c333197d4f86248848d10f54f5e9ef93d718a14f7e47488f31869456e1d491b6a297452c8ad53dd923e1ce29edcc0b18364c5c62353d998a6221462a53d791da30ca9eac31d127a21ea9e4cc0b279231329e9c3af06954f4662a8c1b0d8230d29e7cc2d0d82304a9e6cc4f182e1b0461853cb98822fc46168c13175e30e45ca8d93209e4bea9e4cc551836311c61a8c3f25222d4a9e3cc17189e30ec62193bf278b20746a253c3989e30ec7508c42a7833fdc5cb53bf9876139c60353bda776313c4768c30a77723ac4818c36a773313c4778bf4a76f30643608c32a76b24144818beea7672efc5e58bc9178e3d045e252aba5563134628890918694ec62058072a75f221474353ad864e1f2c3f68d6b235f491c8d753ab835e06a41f353a9835202cc08253a782723ef402653a5886210cc63d53a384320e9c1a953a194d229729cfc6190c2e16c425f539d83761c540cd811ca737088c4108774a7331b9c371934980224d228b9c93722e548b6193922ca72f436c72f867ca72b239c48588fd17f6350c62a539390f621d417182b70f2e0c728a5d14b17ee23bc6295391899214b42ba84c2a62701cc9889312a71f0224045883aa71b160c988538b8f2e4b229c4c6b70c46180a9c3c6f70df247629c2c88306520cac01f538391020d3a9c0c63b24c94dfe31d937b01a217cc2c18daf20264df610a8352a257070c0e2912aa6f7034491150d3a1a6120a71cc90b0c5a028471c4c97827e325a9bcc90b071a41829b9c6f926e54dde09092a4a6eb244c8da53738dee01fa9b8c45d0dd623929b7c1ad065a0f9c7d282bb05394db601e837aa6d70cbc041536981e6190430d8dc511ba1174669536781e60e741bc5365906a3a028d5c63723554d8e0ee84aaa6c308cc1bd535f84660de2092c5f7024a17c29aec7250e4217c280bc01309f2405a9adc45d01de0de29a5c5550f910ac6158934aa6b3386c38c53578e861b8c2f05355887e0f829a9ccd711854d4647e8c4ea69f0b9c43d534d82fa07729a5c1b30b6a0bd49a4c00f00262902158c5b503660bd4008425585620c0412a534781f218729a2c44901020c941c984471fa20dda9a1cbfb1216313a9a0c87d10ea0b0c18e533f8aaa4a6a99ec17f03b54cee009800f00222a6a99cc90d01394cde05280e6a66b0fb488653338e2a441c3355331881e07726f1c6310f1a378c97d5001906a20cc800432184ee09d415f8320a65f20dc472532d864a0e5478e532b80e6)) (q (ReplayFast.packedGroup 6 0x1bd4044808b25d947f637a836700152b1e3a8836709b62b1c36f86792a0a32248fe9509801e053ca83d4e300e5541636f94dcaa07139c20f8462a9cb20b447151fda9ca50b2563d1fd158e322426c84db0ea20d9c44195031286541446a94cd0f961e94195803d010a00e414d83151e19541633c93f9292e1e92a81c8e111be20e4a224d2f89ce34ba8fecac70ea220b464494cd11060cac8fe55019c2a1972563d3970ea22b1aa7fc4e7152653f665b928e958f220c05b8ac7065229da563c329158d53ee5eb8bc117d6107c81654f9977e28345e354f791fe3a1a8e8c18323a140c68188b68a9eb2f8c5da8c3d18962fdc8cf8bcca9e7397ca6a86f311c553c65fa841f179553be2a69012a9db02b401d54eb8f920bbc3e754e9a9ce204c5e58fe117c1539e5ee8fe1178d08be1178200a9cb20e4a668084a9c720e414587caa9c30554041536b86624daaa6fd09b00e5537647294d50ced536e10a834aa9b31b6c30a54d786221292a6ac5af1cbd534e15d8350a9a32f4c2158bbaa99f18640568db8a99b1d3414a87caa993052c0aa94c900e5532e7468e669c832fec5f58e4117dd530e33b94c30cf9532684d8082a98f306c61f8a0d1815531620f8bcea98706b49fc54c1971e189c5c654bfa01219f2a5ec435179952ee5f28435179d52e65f28c0b187e31445e78c1b173a10d44f38389197232c2a5bcbe5187e311c5e7881d190552d65f2842517f152ce5ef842517e552c6189887aa95f003c0ad54ada956232c74694aca95752ac409880f187152b64658ab31dfe215c61d8c0713ce305aa55cc3b103a310aa54c3ab0699528698594a10c31529e17682e705955296626890b17f1528e41985b6a9431bb47e850fb836643eaa4fc4d90f490f360b6861a86cf0f342f783670b061d7c7dc549d8dde520c66988dca937525461a8c51121a2fe27d9c6f3106e3ecaa4ad49517ee241c619549591fe24045f754838dde18527dcc3271f7151f63e587cf0aa620f2a32c1af1fa151669d78a48a3bb314c6228bb5187a312ca328bcc8a432f243ea8bca88d332b42048ff886cf0f343a88367280611a400c91dd16be06cc00944698a420d9c3a89403132e11a29ffcaa117ad11a68f884688a430d9c3a89403079a4ffc8ee85210bd2265ca2c54759bb24beaa2cd1f108be510648e8a9ea7ff19c446d87c88a430f3434983cd06ce477496f85ef09b21d44a018583132e14843d2949727fd14863a88367132e500c3af882d0f921f2c2a982bb0a420d4c9f093ff88be47c64418fd30656020a8eec0170aaa4ffa1b3c4d306cd420e4948d428a47148c8418c3111f22fba841c8f711f62fd2291cc37189e243c5fd448791ea23c45fa44618d3201ca1b3c52303660f343af87510d2613642f785e906ce121c230870328ee0e64a1b446183661bb444184fb0c320db46f48461076e420c24b93a6890f0d9c1e686930a4606cc3af8583090e1c0c046947727da1192243c367079a1a4c34e85ef09b2148c3af85830dda1484a4181b328fa5164a3191f1065202142344367879a4b7c2f485ef0d3e1364349852303661d7c3a885830d02236437988830a42510444f8367089a121c246801123b90d9e4418367036651d422f544191b623640d994410f4a51a4a4b8ef9065251c6042845ea88306cc35a877d0f2e45bc9a7804d2382117c008800f2322432c04e944116de28a2a0cc329065636e2291c3cd0a46005ca3853b9a7725062a43c185030e0d42a41c7a528d2525c2305477811651daa34c395286d148ea3483cd0bde1d7c3a88583132e1184a3191f10a460ca4a415469879a1a7c3a890fb290e51a4a4a88831e1219fc72f85af011a237448e845ea92b0f3434e85ef09b21a4c2c187a5292e5252a4ccc471816306c61f8b531899525e98893a2a92b43ec4a1845f28d70bd446e5469879a1d44a43869328d214842d4886f11b951a696f869f292a1134a359468a92b43ec22f808d1cbe19fca49cef902b5521e22d9486a923245c6a1548f9866312c4878bf69bc70e3c6f1548ba91652369548c4b120a2fdaa45cbf918a2242c6265489872e50daa43d469290b51bc4415483a87219faa40c1af0356020c19880b8a8ff4c441a9547d88ca24f49a7c2f5269d51eea3d8c3511f62fe2a3dc8ef11da2fbaa3cc93f1b4151de0468468a8eb220c77c947386520212a38c4b927fd51be1978331010d51b661a8623183551ae490883322dd51a687d8e5f001e4ffe291867ea1f7022c0d58e5f0cfd388649490c090cb24a4841452382f606ac0ad43cd8a464ffc71087510ebe500c1e684d323ca4fbc4329447010e43ec3c9883d28d121969f7940319664c3c33c808705220f3c3e582cb10ca20f29f7d3ef11b651a63e5946787ae220a9f7c67907b211da1e6d0df0812102c1e680730aee1f3a7dcd24706a138869ff8523098a1d443af940309a6479426c84db1c424fbc269852309b247949ff8751280613143af84db1c422d7c0078a771f72519a87dc00f23f93ee68f293ff0ea2500c29184c50ebe134c26c84db1c422d7c94c800f147600bc4e789cb0d6a10743be88d911b61bbc36f87cb153614848c8809f04f60a6c2738621054a0adc43d801b1206171c2848a11141e357c4d289c3191a294c1e58609102a205c34690fb032a2732710d4030efa19e47dc93f902b6) (ReplayFast.packedGroup 6 0x20f2a9dd52701fd3f5e0468fd6aa1f530c2f94eadaa6231521b3d4ed1fa9015602a869d228904369df8c1680ab01543cc879b0f261d7c3a8836709b604342f485ef1d5951fe21a8ded1905507640987789d5b1df475683ab28fd3ab634993bd127e3684564889f06fa3ab49e4917d11054f269de953b27913a767978c549453530c9cb8e5f01164fe2086c4db00aa1e643cd875f06ce3a741d5946327da4c441a9834b0bda034498d917d065246f44f78a3b140227cc54d8a891452295c2738435070a043274ec0550f261d441b3941d1d3a543aaa3cbf3179230e48148bb0aa1f1d7c9cb89a9298654aca8785f3287b22641a94e9da9d600a474e541d80aa0d9c3a88793132e1e6ca0e8e5f0b5a50f4a95553baa6252ac7208ab115662adc7478e8b1dfe257ca7d945324a64ecca8d8feb19623fdaa98cbe71882313c5dc8bfb233e2f42a95c751110550769dc8ead9df23f4c756436786ce01544888e8886cf01543af84db06ce2474a0e541597aa2f74a0a8be0aa2f3014a0f8ba6a83b2a7c1d593110bda0d4a1b3c0550ea2220c3cd879306ce09142f3941ca82b2f5c5c48bbb282a2f7aa86cbf1083e2f1aa0ec9971df20ca4756c9f313de006c5448a991402467c53b45e7a76a5072122c91b23f1015602a869d00aa179c122869327d109162f380550bd2160c3af8751098a1df475687950f2e17bc96f8693048a2f8c61e8c53176a52e45fb84252a1a50641a882bb132e2f341128f3913c232dc3ba880b0f9638dc622550d9866302462993f718324edc2398d17141952e6a31945106522922122c69325be09149ec8885283250d45f28c3f176e30d46058bf9296a0d44316838d0576224454580571cce344440587cb188d52de26e8e42a86b5064a284245a7ee4f644428c3f18362edc61a8c0b09ce1b04a638a3912fa357c65b8a950a1e1ddc12288909d5b179c02a85e90b061d7c262877d286a2f8c6288c3d18a6312c40984d90f4a30242f786931866171c756949728d250645fb8f57069e38541f78ab706fa2e6c4af8a229d5b30249fb8ead183150d62f380550b061d7c26c87a50bde1a4ca4b93d9110a51a461f8c4d17f230d460594b5179e18b41c189b69f67204c73345e780aa160c1b394350d3e4b7c2f392ab2a1a526a2f3c36700aa17a4a1a84d929724fdc27e92df0bde1a7c2c186810ebe1d4426294b717c6302461e8c1909ce179c3cb8bb51f662f34a7e8bf72a1b4c44a9554fd9e7253f44f04fb38016220c78f832f0662021279cc2251e71179e61e8c0909ce30cc3be87a50bce312c2e38509141e357c6728a5316a61c6ca4b8c4517ee3ecc0e2950d1c2a2e6aa5bc36700aa17a4a1a84d929724fdc3a8877d296e1e5ca8b552b8632248425484a5075240140055517910a265c61f8c1b176e2f3c60594ff2a5552de1b380550bd250d426c94b90bde160c3a884c50efa52dc3d254b9a9063dbc2d984faa96f525c9fb8885132e2fe45e78e79070652966af8d269cf330fc60d8c4d186a39e460554358d260152954d2a92949464e36d867680ab01548a2c4db27e52b1e88290a31191015656384c50efa545ca9894350f2a1e5ca9d805523264fa49ec9545098a01548c993e927b22214797d45b1d1a52da02ad3d900aa4f5c8a2952880ab4f64a5c8be3188a30245da8c3d179a3064a9484e7103a10d4473914b1e5e01541c2861f24ca2e6aa5cd3d9110a52cc61f8c47103a52e2aa2cbe3188a2ed461e8bcd103a54fe82d8e8d190554ee3a88996aa372f7c6238c2f17e62ec45bb8b96a62f023411b5145910a30d461f8c1b1816311c360931680ab311461e8c191812139c7218a631a3a0154284864d03b24512a60d4c122ee18ac5fe54b38c9a4992a4fc8cd293e52caa5ec07f1fa20de2a4fc81d2a6550d6a989517158e0d9ca4f84d9286a52f2a8cc5b109f550d68c989392a76136c98887a52a32546c9cb5193a86a464aa9dd3510efa24ec9ec94ab2a7654fcaa18be3188a30246288c4b179a30cc2e387d51ea5550e9c092f71f8e2242a9fd4ab2a7d54ee8c980d12a7555063ea885489330d3c24c8350aa7f2a4c5458eff00ae52dc7ab88cb2a5a4ecaa91d311142550f6194943c9fd33fa4a918bdeaa7b0fa405d8350a97b13649a8877d27b254a4a27c885189a30fc60d8c0b2976513a423c847156147765f194bd23b954ee8c986db0c6a54e68fb873ca93f1d7ca8b9531293e4e5c9fc9468aa6f02cc01d50ada15a2f9aa9acbe3289610945fb553397ba10945f85531aa2e022c72f89a8aa4f06c4a93552f9abe4232a96c42b17a54ede9db8c52aa5722144488bb7070e2f3aa94cbe3297a512aa93c1a90cf55496a7488c8aa4739645f0545980225162a90c72b0951547e9c987caa7ff221461f4e419c82399c5f293ff17b5545e3a89516aa3b05d4784551ba7f244747b6551995e609b425455178052543444140298aa600a2a8ac09d253244149a45513864a0e541a5551189b64c42a87c1791e115436194832b23e2524e042942ca5db398c1bc4ac78ea20d9c56388c11c8e5434976950f02f2524aa87c6790cfa1bcc72f550d958e230445d87512a1e2354a8687c8aa1f2b1c46086772a1b15dc809550b985a279c6005505982639a45ca51fd980e2e645e593bf1ea10abe42b82af10a52b1e563836723fa4bb43a891f0a5db))) (q (q (ReplayFast.packedGroup 6 0x4b7ca2654938dea1bcca495447a88e32ca643d5c3190d574e3799194aba3302c2738c1aab77153c33f5021906621ea755c83311c511a623488ba85af0b5c34e92829d0b3a144644cd9866a3aaa16bce7305ad25562aa84c30f9216ccaa442d7a7b20b5c9a880550efa197ca55895519b21ad4ab28ab1155e2acc7458a691dfe56ec57c8b3d187a312c6288c4525aa56c475087d501461ec43d988530b1a158c25a853d03d64082addc7530e921d1c4428a7701963ee434d85f699b33364ade92d499b31d243a388852b7a29da4aac2d729564d441de80550efa197c3b482192b761ad4ab28ab1155e2acc7458de114d23bfcae88c3d176a312c6288c452b6244c43ea8f870f621ecc4298cd90b1a158c25a8954aba30b5c02a876904321e9410d93510efa44ec96f85f72242034462f84d0ab7701543b4821304360b5cae895bb14924b7cae655d184321e94109821b29564d443be95d1083a232c5588de12b76574c26880d12bab4b7c2fb55bb864e0564add8cb2aba7187c96f86790cee054403985490aea00fc01c852aaba3084c10d83272b92221496f85f714ee19e433b85491b69573e61e8c09189631446228b531e82306436d8c32ab9b19e433b81510a9201caae5cc471d7e3132ae4c1590a8232ca640cc81010d128639c84a10e75571e1d49312a197003c86542d79ce60b5aac3c0110026003c99d8627147549061969240a3c320c48f04f8fa8063e3a230c69508c14f6e86e861ca37f004c7e891be9b97154c41787c885af4f6416b86b50f2a01543be8dcb27b630f46048c45183220744f38cb71566232446988e727d2452c20e86930dba1b841fd8c850be205643939587219557162209586a7b71ad49ff888527b54f5634985f09b970b5c35a87950f2e01543be86db27d20c9c9bd8fc727aa30f45da8c451d4208945e695b502b2032c6e553d5a6f61ad42688a8b00ae23249ea881d27fd4f564428c4689a322444428bb707222e7216bd3d909a21e5402a82d72b7a513496f821b0ed24f5496a544d8be217dc068865ca7ab4b7c10d876915e71d1c3a491ee85af1e5402a95bd15e64f5433c86770bee0b5ca2655bd864e00540ac8cb3019656ec34d954b84363ee29eacaf30cf219dc2fb90dd2b7a1da410d82131b6a15245004af3864e1a6c96f924704360d443b485eb2a950b5e26893e90f2a01549bd8fc70efa0b5c3cb900d11222bcc6028bb117922e5c11289c704061da43a38749147e32cc065869b1f712bce5458057152632dc19384d127d21df47218d1109ba1074579801502b232cc8d095ba95e701549bd84d10f2e56f43b4821b25be19e433b85f702a23db49ea834706922bcaaa5d5b30c2d0b5e78587470e920b5c9a3d3472b7915068d092de840f25c44e9820689a301543498d2d196619dc2f885f702ae14d430f864d0c6a03fca2693d901761e543cb877d0a82239c4748c3f188e2edc6058c1b173a207427383910086279c5318e031a3a1342a26d2d50ed2086c1098db50a9229222a0c3270e0e1e543cb88410efa552c4428c3f176e302c5ce8541072237ba2a0ca951c062a2c02b8a93196e357c05d95c516e22cd46028c15176251345cb8b0309ce010c6a985110ad2150451583910236066c4b888290ee557165458057152632dc5468a69064e207471b8d110f6e087420e827b06f20d141ef554ba01a220c44887470e9247245498a01147e552c4f955c38a9e021aae0c54f002556fe5d68c2f20b62f12aded5b30c394f5610d821300e615142a48575010a4f52addc67f0af2491cadccdbd07ca0bb414e55b791d2516aadad2d511050b5e86e82d7007d56ce3a38749007556c661e8e43188956be5b58e9713b556b600981570cfd56ae2e38bfcab5320d44714feb9fd642b2ad3cbdf17ce2f745e98d19177545c68b88072ab4b2ea46098e95178155ee7dc8327057255eaa62d4c517c9568e4168c78ab4330143168c2eab3f0c641ff82caab3b30bc4878bf2ab371e4c9de559998822ee46248bfb17a22f9ca0f8cb91e714f0e5d98c3b179608949e1528b93ce139c9455597895222542515595864e4682ac9cbd5174e300c5df8f3917d156464848bf4a30f20d48c3558f82620eeaac6c65324c9562e11b8cf8a94318e4a505443a8862fcaac4c3df05c61292ac3c31309515616a3d8c55186e241c5fd557391922074ab952efa5de1ceaa4fd49f1191560e9a18c532b03312c47c8bf6a687121c9a1557faafe314c5fb88fb186555feabf88f511e62fbaabfcc37121a2feaabeca8b1386531aabdd24707bd55e65e6842b17ed3196632957787060e1c5d255758b4e16d443d405589a60152ab9cbf319d22f22ab8c9a9005253ac009556fa522279aab6c9191e5934d669a8a0eaad74d4436f92aa9e1f220433a8f0e9eef0ccc7bb55698cfa0f543e755538666554aab3c6f5066a056490d9446aacb52ac46454b1906a2484a5855638cee19e42bb815100e5558620488c09f0f39644078f86aabf0a34100555d987623ac620555b9cf2261ca4c51f991ce47e49555559989a203c62a52c7a58e2f2aaabcbf108562f1aaaad4f917814b8e03983fd25c5554e14c83e680ab0154193952aaaa30c9c1fd915aaa9f136c7dc554da5c601caa06c011046a50329eac83f27a95036a068010aa9732dc82d53dd8dbe4f72aa4c7c929d6) (ReplayFast.packedGroup 6 0x2fec5f3838d0efa1e546068365186e18b44488a8b19263ce45e887fb2bc21a744608af706ce47761a485f695ef0d142fb453d818e14f44738d432afe0d949a195808a7b5784063853d0fe21d143b48af72bbe4774208944b843632b486f51dd8fe23fe47a4c2c50fe21d1410990130a9a4a6a29ec53d2bbe031caf0832523263d241ca8219069e544c20c90131a921a843b487470e92530ca76854503ea34f48f28080a3270c941c9841106961d7410d8cad11813d2606395e11a5e2bdc69dc7a5018e3fe480986a1289e22ea50fd5f127ed284e6218c2f20b2214a29ecaf72956577c06395e10efa34ec61e8c4b17c647746228bcd086a1e746418c0928962ac45578ab31d1626945348eff2b621dd47be90f909c21394114853d0fa635247a987b10d46171c29a9193186514f610c8c4b16f22cf457c865f0ed2220496a80a3129a287c29e87b10fb204f41e283e914263fe269dcaf72bbe031caf0877d29de34bc10c876911023d241d38d3a9e9352ac7a48ab11bc23fe480986a111762504af685f125ee54a630f88909ff323047fc8697128153be57b80c72bc21e94697869d11762304208944fa27625027a6cbe119062f2a7a4cf572b4d34be6a488071e5d34065368ab295ef031caf087fb05ae2bdc3a28c958ed2086c1098cad253653bc86f4af7818e0d943fd82d7199e1e543cb95e10efa34046978af70d3a23042fb83452bcd2bde64a8af69a5f1a7446085f720260d2406594c30a921da43a48a00992b34bc40e8bb117922fccad095771e7232544484d2f9eae2ac47478e8b1bc2564c4f395a50d3a550a680c0c706ca1fec16b8ccf0f2a1e5c3be8af9167a2de461e8be3176a30245fb8c45186654d4212881d1a222ac455a8ab709de3a3c7458e1b12be3ce4ad88e3722622f34270821d064a34bcaf38d011c6a56d41be86b51736028c0218a23038a253412a83ed21da25a2697cf4927ed2bde9298e8d2b4d0d963fd86971a11031e9ec95e1289e54a40638325072a3fea075c67f02f63ffa063d44f2bbe34bc5f18c5106ca312c9a88bb515ee2adc4af80c706fa0e4c5fb83ef1e99031e57b8ab712be513c697836526a2577c5f18325176a54a43a28c4b2bc235c44aa83670436084c94d8a490a9a01cc063814f069a02e41f4840f01d62fdc5cd8307084a0e2c23e4af7a89e54a43a28d2f06ca4d44aef8be3064a30f462588131196399c20e8bf7072635c457b8372aa53513c6978c3d06ca312c4098c512bbe4d443be8c450faa54a43ce8c092b9e0864192839528d20d2c1f495e314ba1c3453488b10f621a0429a94c2abc72d4c6808c18aa530d946978c4b18a231143ea8c3d289e204c5bc8af926a257843be87a5176a44ecafc8c33173654a460c93b728fa2a847a18ea11a8a2ac417e822115a23acc30280d91aa954a64cb863718e64b52a27cd2f06ca312caef93512bc21df4a27879d043254a43a2908f0ed23cbc7ff552998122f8c61e8813179a320c5598eff155e29a46288c452a523d043ea8c330f6214d43499192a89f34bc5e68c3d06ca312c409877d2bbe2f8c9a88c8315623a2c74a8bb49a5f577c1b293512bc21df4a278325110a57f43ce821928d20e5460580cb01a23fec5ce8d2f1bde0e3c5fc93ed0d36530c2bd85490ed21d2453b4d2f987e31344098a931a5e578c65b86db1a0157f64428365289e4d44af0877d0f4a44ec61a95f92be6578cafdc745132d57e63288c6cabe72e7431884d0abc730fc626881315262a2c65b80570ee6559426e86b52bc64f427a4c61f132e57c4af9939f0e8e1d2407c8f489ff708643a28ffb0ed157de075803aa8fb187c6368b2686cf0c943b4834f0e8e1d241b34d01932e34049a3544f86ca4d44aef95e10efa221461f8be5189a2f3c4098c8315623a2c6f08775044a2edc3ce944f18164dec5ce83891bdd35c63ae87f324851ef606683528b371ef42cd8a7f1d16390a57bcaf71ae208d4a3e55f58c3a146c30b55f38db657c2697cc3f1816313460d88131a5d57c630f861520d6185c86e8fc70cee19fc34c900886cb57841b287e90e8a1da410d95df04264a6c2a68f2f00e557be77c8a00ab6f3be45444f2f81a657522b4c25b146215a20c9c19b032535c60fb8af685a7088c1694365abbe3cbc9f4914b06ca4f620c9c193023915a628785110ad217321b2c7970efa0d946288d71176e30fcadb8bcf297629941c38225204d0d963cb877d11d20d946b8c3932bcd0d965f18bb5188a30f45e6905b044a10d453289e506ba0d941be838501aa2e6c0ec8d709e5f3cbc9ec55eb8c4e03749945545837e2732797d5df0f2a1e5c3be9545187e31446238c0b1e5e57acaf355ed8d2652caaf5c37d07260e5ca5a8b9d1a2257a61158deeaa8b577c3ca87970efa55144428c0917c630f4622881d176a2de457c877d2bce265c1be8393072e4b545fb8b9b0146399c1f7842515622adc745895f2b6238dc23f84e509c206e469555e7864a57964cb87470e921d4c1b39382abc74d1c4cb5545910a5512af0c75b00a9455e2e39156a58f233446492c71026555aaefc32705ae1d3c44155dda956232aaedc2bd07bd573e35a93511896314c6228e5915622acc7458eff2b9d4d561969354abb34b7c86d5579aaf2314aaebd2df0cf1524e00587950e921d1c44086df0dde524c0ac91a12b87)) (q (ReplayFast.packedGroup 6 0x139c78f88350dbe4fdc35a8be30f2e2ed43be965d29fa2f34150821d143f1ddc17bca6312fa2832150c2f7132e22043a4875325aa0a8406594d2931b593c61e46d9818e349c4ad8c3d018e2f8c3ca8c090f2e2ed436c8a1f179a2634a328c1909ce53f45fb942d2196113c005542d906a1134471498d92b6031c36c8a1f179a30f45f1879518121e5c5da8921131a2fdc60c8a4b89ce53f250fca1f001611748654a1f88b6002a4c6c95b17c63144063892117ee0fbc43086d9187a5784a168c450f2e2ed43be8f6f083a595cb1e86812196116c5e68f3913ba278438689a5196e22c41e187ab1d291b6606395d3018e20cc2c5808d0116256c6288c3d2bc22f8c3ca8c090f2e2ed448f892117ee1b6460c84e7131a53f45e6498d923e022c00596570d3e2634441946f1e1256ea4c6c7950ea64b5406585f52912197236ccbf718662f8c60488c50cbe17ec7b7841d2cae117c3408355143e41b45cd81c507162c1402189f913fa264c70d811f023a1c549ce80a50db2039c4c68a4aa85b1e543a2882d0fd254f43b488e31ede247cae1495b92b650b4918c0c70dea1bcca4980c724623cb4a175493818e48c4af088d92926330aa16ce4712b5392622c95810105391e063951f1c8e244c2344e47818e391caf08cc329263924ade845708b250b2a8fc7ff14160544aeb4e49818e391c3a387492b7a021a723c745105a1fa43e582912aed372e3a28dca92b7031c4ad8d278ff6391c72484171959256e063895b0f2a1e5c3be8d269be31d1441687e91be258ac3e594cd2a3e45bca58829a9a4f1b7c3778c5b0dea1bcc35a8885187e2edc6058e871836139c41a957d15ae2f3c9478387196e349ab2ec6df0dde1d144168b1b289955f662d8bb717f2473e1c6957d1121256e3ca95e1018e256c3fd83651226594c7238e49197a32b435086a305820b142ef876910f61d1c41a800b2c9215648e7495b818e256c005565b8cf21cfca57c1a102ea52bab2cc6931a5a17dc39f81a127f1570e10d95c2ac8315e433f553d905a1fa4b2a495b818e54f4a32841d0f2a1e5c4428c3f176e302c60d84e72c822f3c112838712b64a3aa9ec0c71242247c20e87950f2e57843be965725be1a6c4428c3f17f22f945db8c0b186a0e34316889115162a5454b8c931c06257c79c8bcf2a7a2e7466ec32519b954f60e2804308fe047c10d83252a79595e33c85f703564fe2151c749054559563a294032acf1f2c919c2db0ed148c64899231195a200c919534b9e3e20d422b934b2ace0cd42a056158aa65852b29c9132c51594635a8712ac9f3ce45e6564d88ba116cae990caa6cb11349b25315865a4c52b22cb6d2be22d7298ac455262a4b3aa32c6ef28ca59122a0c6730a8158ee5fc8c35179e306cb1d8b9ca8cb589cafa95d3001620d4a32564b81160234419845f11c55926a5780131c99591eae08558ac8b1bbcb1395d3001620d4b1e91beac83574cb20564388b6237ab20c8dd001620d4b1fc45d1d0d58f637781af03564f6c33f563b838a4292b1cc0ad01fd58de0c99635808607229edd5f527b558ce0eb873eac630ecc255562f88ae3d6c042562d8cf24fe42fb562bac521bcc2ef4df180de01c46f85629905a2372ab8c74b0aaa55c2797c06d1e5d589e37788dc9be337c40395625889e1bd447140ed81da00ea6f8c54d1be1588ea6185f69bff2ac47478dfe93ff27fc68843d199161a8c1e888beac430a4466c561f85d607dc11e561d82b2021ab0dc2c5058209bab0cc5af10791efe0a887bf235d14062a285490a01585e2f1852aac2b2c2cabb5613a5724b7ab08cc350c622e729c6c64526f64e342659418a71b4dec5bf938d22b5583e14c82009f6731345fc8fb317c958360be817f06993dc67b89418ac1724b446184ad03a6299a5a7c7ed169d557e199955eac130ccc1f2560785da0f82b02c28907bd580e29a827b0f6d46460099190ac0335ac418901aabff2ff43608c00abfb026404a871aa4fb0cbc93e534b9eb64d2c52487ef1ad6155496f91a69a5f1a4c69755f18132024c5b084e70a21578e1d68b9aabbf4c4425255cf88060854193834aab93021c2ac533f80321d2c99f55b5926e252a104c209051e0b2a022c0450a2556c61d981d90959569e3a5855516152d3e2a68b4ea30b0cd4ae49185001d46be19391af00e5568680988bea6973d6c524874b26953d6e3a683331eb5560619a95c8aaff209c2768772aaef4b7c987420f851e083aa77c327248e53baaa1c7ed0a9a176426a869b0b1154d604a80970905433600790cca76353bc7d093b0a9df0f841ef815129dd54a606a8118961f1d2c58754ef852201caa27c037006a1ddaa25c54d0b114f5632493d4a72b24ac4615193834205d40ed4ff98bba18f439c4d3b8d2647fa697c6350be1333e06a811c95ef4d141ba453d80e24c7a16bd3072836544a063c0c70a7a314c16b88e7272a350c62783652afd0b5e06395e105ae031c57b95e10822333c9d183a704320d2c44093430ed1333e29e80c715ee464c5e88c411892333c627880d18a61df43d28bb91d2a0e1c65b8a932a52446216bc7450fe20b5c64a4af78a7a2bdc06395e11a7608646978ff90ed2404c3a387490d4249dc520534381a6352269dc0c72bc234bc69d8af78a7a314c06387fb05ae2bda7a4cf4928952bde62087971772) (q (ReplayFast.packedGroup 6 0x50264ad8eca9ebf31443ea8c3d101a30644f38a5d1d1629a453f87b11e8214d461986c38d2619da17bc2a1066e312ca698c45064631443ea95e1187a031c3be87a5176a0bdc9c78f5f12b657d436192d5255a14d47f38a6b1d16265ca0f8bcca55b19dc956867e9ebf2ed46258c4518a21f5461e880d17c63064b1686810d364b7c4388bf72bf2086c9f68b9b179a037c1c282251586507a438c3ef1cc23d7c45842f7866e2ed415087a529a60c8caf080c70efa21c4a0491ab05ed50266228c3d1896306489d9371179a0894a0f8a6513ca57e45cd90f981be0e141b0487198a253d489d93708647534caf082a12ce20cdc06382a129a659b46198c4b06461e7460485c7047e52445fb8c3d188a20345bc8af90efa59dc4388c1927ee279c2738a5d14c63a2c4d28d1d1c3629fc288885321f20abc89587d30e361a0433c88c102760fa4a0443238542534caf09671066e2ed415080c729222fdca698be3188a5784625877d2afa599c191962caafb30f45e6898d1972507aa69c3372bc2031cb3e8a8f191219e433b854d29a620e48658155029659e2a69c2a12afa1e94af094d2acfb578496f967b8436423aabed5e12af959e652480730422423aa70ca8f29c219e2b3bc41d11c959d6226844f219559ce40382110ed1325665688b30d47086c3b44337866e0a8464a95e10d4659c69c7966eacbb2f845d18e6117a5529e2d785588d47031c35194a6ac7b17dc7978d492a03367446054a7abc2520eb2b88e4a87f30ec9edcbf517963ce45d952b798722fcc5e48f391761402661781c5172d1db65ee8be117aa2f7c3b68bd692f70864a3446a385420cdc64a80c729225784656880720120c8c20b821b0ed222043a387491d9223941a883bb2a02030c0414323995a201c35186a12922599cb3488dd2c920c8c45b9665054651bc4bd5009995a201caf082170ed2237447288b7294e0a8c1368ec890e3031ca488f6f2c7a21c433c867727f24f6cb2e90091e2605b40bc92b7118243743ae948302520d4a438c0c72c7a3dbca4886a10d4650fc3d295f5201219fcb2e8f1310e159767b7966901f20db4ae08cbf007550fe46e88b711661a846568f6f292257843ce82170ed250fca5388810e9259749a382a3284e09b412f861106ed59be34e962cacdb1a5c48a8dd4acd73b2c47052b7abea4024059806f256e13d42ac4e23883e388aa1fccad11ba3dbcb1e88b32a013c4e045943e90e357d443886451e2603f2b34c45b11c958f6b1e8f6eaccf117447256658116005c2a7815b0cfd325619b87f10e8a578464a5663a1be19e4162817900e559867e980829b47245c6d1565f813a107c8ec5501a94e117a957cf3f2a8d0cde95783372bc20a84a80938f2895593e2d985af0986021ab1fc9231b19540619b95e1018e4ac4472544b8d2658b2958c6932cad4abe19b82a11b1d499e49191e2a173118493386769b1f578489d957d0f49256e2d992b08d8702cc789867f0af219e219bd44b054258fc85c883b01120cdc3d2880b2bc2031c3be962d0d36256c36185590e8e221461f8c35176e306c31195f9132e13446c78bcea1730a8419b87a52c7e512c40580c7011616cc2d792af0d8757843be962d0cfe1a0434f813b27f2056c2fa80a30c3e19442688a93152a378465b8e1b110a313457e8b7d187e30d45db8c4718362e7475f939b2262355436190b901ba06ec4b74337a8960a84b1f950110760ba417980891d961e74af0877d2c5a4b7c10b847518b622146268c3f186a302c60d94990b8e139c5318cb71a3a2a4c288889100820cda23ac0c72bc258b434d92df0d3e1e7447089432c9e59744418f090cfe43742ac93db2906005c23a565d8e8e12fc2ac92aeac9f41b41cd804b03ba586c2515501a89616cc06385af255e022c3ce95e12c5a19fc34f92df27f23c2410b95010be958fea2580c7107220dc3a295e101d622148f88e8681d703ac3fa908f2b770ae464d40eb8aaa2a3c075933eaafb559c96f95d70bee19dc2a68db4aacf085c847544babc20a84063877d26e222145e78c4d187e30d4a258c472ace1e745db941f196e2a4cafc95f2aacf0a844428c4d186a302c2e3862d0f4a512c6238c3f018e4dc45e795e10efa125460d949909ce298c65b897d152651347a888910d362e741c180d1292e2fe224ac80d2bc20a84063877d11ba3dbc4a18495091658f4b2b844d0d3e4b7c10b82a30fa61d3c429888314fa3c24534867f0a6a3f9aa25d5e10542512c3d294d38e8a524ca69962ca8970a84af0879d2afa1794add84ff0e8a524c33c944b2c593b264408ec8aa131d14ab354cda99a5424042562b874e3feaaddc0c711ba0bdc4a1557d8e8a02342a98b0b0fa20a6c0fe8882a9a7524c6e986790a4e146ca2554938d3e4b7c7ff908f05721f2aa25c14b1ffe2c4ca2594c885ef3dbc17b963d089a57d48df4b0b8aa62c2a9b8d32111c90a8e847876905460b2a726ce4d11c148c647082f52c7d393617a963d2bea334c9588fd09c8f4dc422d8e86994f329c15d841a92b71a6c34f863710e357d4a41900909ea393236cc44d089e3a1a17bc44d2c7a3f42150c2a12462391c150c79512b6302461e80c70db21bbc60c84e71e3e20d436f93f70d6a1e5c5da95e1054221c45e682f7251d21c6b2688de854324845fb88d910e21e5460486ef1832) (ReplayFast.packedGroup 6 0x23b4a0752c386fe4b0a24dc64b0935081e04b8206abd71e44af5558988825622b17c3272b7147e68fc9350a257007c89553298f224ca24e3c633138d38e63c58e38a6df02249b753a7a22e4e9a774c8f71dd1383637b8e0ca33b0c9c8ce54938e8a524a64acc951d113d7e7af92a8ab3f01c4acf557b80e255ea514c5ef14515036197940c821f23b408752d788aa4b5ab00c06d2c01536641c962ea4cf1bac93353698c6a536296ec6e526d14b362c392cca4c3188496e51d5864a498224bc49723a936fe4918dbe9f471d347d14feb877a3faaa16c921285959ce3a4967292b71a742f8449592b612526bec3931af9530644394c0a7331b949cc52fd86524bf2938c08d24e147b62b291ecaa3b0684a8e42b191b60ac290ec4b9243901861648060ad7b025404b8484ad771fc485856b9902a31eab5bc8212d6b08a43ba56b38d823de26e5c7e91b953d263a287f11e921d92b58c3b12211566662095990f062ee2b57c8b51f52404aa82d505178d5ab610a82749e9b313c61d94ab1e995aae43f8fb50bbd266e5f588fb1821051e4cd8146ad532fec61b8b9f215a2f445dc957d16093dee3b18f7b09855a9e10c9513093e09e2b52d245043209e413a831104795a8e5e78f39176d5a865e28f3917595a7e10c9512ad3b1e0c74a524584264912a98cc13182e2ea43c19530ad371f4c4294b07883e071406f83811c5e278c7478e0313f2047497d848300822edc17c8b06ad3353acb4bc2db0f9d5a560a780b8ad270ec488b5691910607cc3b2568f8772445ab46c91911c203ac44e8cd11066342c0d590fb0cf219fc2bc85590e8e220c19c8766ad172c14b43cdd91c5d5a0e1cc889c9c5f0e047174eada7723ab2b32c7410e720604b29c1a303b557be11291b2ab5f2aa44af8ffca94f59f461842c5858a01ca151cbb9208a2e82075c2a301d63a2434e88930be619e42f8817700aa322c514531f985a243c5f84e9d802e529c33f483d991a29ec42b40eb85463a74af0967f185a415c61f96531876240c3cd8baf107a2f743be80eb18721f5476c8bc7263e56bc5f8531f923a0eac47096570d364b7c10d96829db31e6c1cc8367132d03aeb4480eb0e8a57ba41ec2a31d3a5784b3f8c2d20ae41243cd9653187e55746208bdd18761df441e8c3929561f5476c8f5318262f1c91d8399064a0d9c34d931f25bd20f6af08f2f2ca620f2783c41d1e0d54c6ad28cb92059545e46e883724614f26178823ca31f31344098c549d3b0a8caf08e9d2d0e3a74af0918f0546594c96f821b211e4f2444a83ab2d014f2696f95e10546086c847869b0f323a74a2596892cfe3cbc3cd918f2ca61df495c96830196179cb4287472cca1da427f87d30f7614d491793c9280e311a9e4cfe7101a29ac17bce8b05ee5692917cbe1182e2ecc60393bf179653f45fa4e9d85465784b3f8f2f0f361e648c796530efa512c41e8e9d06fa0eac1d893c89d3b594caf08f2f05461e64a25883d0efa463c3cd967f277a48bca9d8e9d2d12545c93b85f10bee19e433b96572c5a224c3298f6d0a6a020c3a38883067e0d0425387692a623904a0387d3155e29a47f3551785465a24b2995e11e5e1e64a25883d0efa463c3cd967f277a48bca9d8e9d0d364b7c10d92b9019617ac44f893f26225a1476496650ed213fc3e987bb0a6a5a2c7f38a6b14d23a2c53e945327663d04a8b568b9892301460a8ed9185d5a263a486fea573086c9c192b90ed120f6af08fff10795a1e2f8965711262382b42c083010e0214b2456839a064c442f58352ad03238446e8f131d95585e01f80872c2d54eea55880d189148be9e693c2a31f0a8c1cc83252bc21e6c79783670a7a4b7c039923b24ee17c44498653231e106c1a582131faa00ec2a4953aa31f0c941cc853d25be17c4329927724763cbc039918f04261da42bd922ea31f0c941cc8fd5231e03fa1b3c7530e9e0d9a8c7c3250112112411b918eacff1a4c32585f0acfb2eb45e2919f17dd50860089420a80f4abc5ef4f4d98862ecc5e594071e9946b68d68772acf333dc6c3821d083a518464e55099bd218720eac3b10cb203340ea93a6907b1d143b489550436084c94d8553107a3be4042483d907a5422b38c2bf05820d42b33c91d1b19596610180bb286d594e3c982a2abeb3a3c84b559194ca0e148f4c0df23d155f66ec8f38a9a73a441b1544b8c72368a56cc4e715b1368e6d18616a813071408f52b189ce18846a2522fa0724fb434d867b2a76056c0d58d869bab005c07e4da38c2a43749564d8f983a207460a4a4b980a207460642f79d1e3a2c17b469797ca302c5db8bf914962f3a17bc9e72b250a8e06382f711ce0a8c6c78da30d2e48ba6d1d6531baa312c619890f1b462fda6ead65312b6368c24a4d8f85460bdc6ea8d8f25553d7e226844f0db20044007801311fa006a6eac2a305ee239cb1480c69a5f1a746ea495b921624346184495ab222fba151c2a305ee239c744432391ba502447042a386461e5406382f70646239ca3295e1092a526ca16944d1e5e1a6c96f8a0b06320a8a24ac47510c65962151d31104360a8a23ad2b111c50cde9c7962486470bdc95582f711ce031caf092b128964e3c47142f7818e1df4150833729a6312c61e95e1188a0c8c17b879d18123d7c6978c330b8e12549c7895b10763b2c73182e908e9))))) (q (q (q (ReplayFast.packedGroup 6 0x474c820417faf064a1c48e8d0302fe3b3c009809f29ae22e44f954d7a3b24a1c85b8013119e2a6cb6795912d8d3f7e31287831fbd4d8e48e8a20a5db202c4f34d03af062474b33844b073e1bbc46f8fcb25d905fea509783250e24749b183b51a062b2c31c864f02fe004c85b809f1076476499d96c7003628fc46e80df0d6a4a320bfc3b5123a1134a6b831111c212ac0bf9004a6c75284bc19287123a409c2268085048a238446f86ef05d25b3c27f889994421eecaf086710bee17c48e8889926c55b3e3279440a04f433400990b7013e20ec8ec801b147e507c46f8225070a299420e9026a9435e0c943891d2ba64c14b678f69002243347e88013001e5b1c85b803f29422a6c04f97852b222a22bc2c44b073e408aac8c4e7251e0894ac85783923a1bd48f15781ac1a077abbfc93314495df62339702aef7022404183352e053e1e4758f86aef32fe42158bceae075c0c1f3577785221fbc3e54ca982b232a46595641851a0f92654d641195141865fd9061177134063d88d0111955dd65fe8c01180e364c60243d98cfe05641ec97691105593e2d793e30cfe0564bb4964eaec75dccbb14a4b9496300abb1cfd12ec55dce1d18f1caee316ac29452078756481a656d3b91959576e19392472bb62022bb7c7831cc15d5e9dc8c3f18aa31345fc8bb7179e311cbab8e8d283d5db63a3976b8e920212bb4c7470e92021a55cc335157121f611288131bd911862ea86dd10fa0c6424984610e7d5d9e04d83e6aecb32cc14982892b9a0212a6bc3b529ad5d8e19683a31cae02041ba5761a48e581abafd7590ec615ec03953a1a7421ec2baec7812e555d6e3a38cc2a6db4f8c1968f0b0e8e56cc9b657598ece0b1c3b15757a9563562238cc1b187e302c5ce8bb708e22f3abaac21b06a156b622288e0996b022c65a84592b5a4e3aba9c747132d5c3618984472e195d465788b3516e22732ba7c58710115d3601f803b0c393da61da89331ed152f623294bcae9708cc13b5749844a2e92ba3ce911fc55aa6b548be6ad432f6cb508beead472f94b518bf8ac0f581c1f2574590fe21d4174831cab7f30b45d687892b7d518661f8bf9176e302c8458c47179e1e2474a842b28c15d0e07d8fd0a1eb0ccc87a572daae6555c46657238c2a185cb9184f72e5959f630a861721ba5c82b2eca0b0ec551d6a3a8f38aa5b14c4297857d0bc553a6b2e88530b8e59f461a543fa87e2f827aac35f208a54b2468d4e91eaa5344468510987724422ba0c04b2e7f1e6cb9ec3af2dc95cee1dc8fbcae7344ac38c5735ae6a33dab9bcbd524562e8ab9ac0811b0d0c8603f8320ae6710ac6f65731875e373ab97c3a31b9d5cb60b690698cfe41a433c4ccf999e187278ec32d08a23c72b95d4611c855ca6460858925d55c9e38c8a271ef15c962a492eaae47185430b84bd2e4305b433f4d618c2a437433b446981e635821e8c3d108d15c6e01d803d06ed5c3625584a502fe07726f6cded11955886ab689192ba65bdc99d53d384324f4a9d6c9191e653e8622a927c995b5c346204b4f864e1d3414c8cad275a20bc008815707ca2d3c9234ef3ab0a2322656c831052e4eb23dfc327080e1efcb108fa1007a0214041803b1de51efe65692830fee1efa724c6f51c915c2e3fe8f5ca3932034b854a998e921d1c8e4801b147e29dc4f98a992e362802b8ec06f2e395c7e6268c0b1daa311ab8ec06d10115c6e40687d52e155c6676a8be8ac1f1d1419382132c1d5c5e036821b19555c56923807302a258bab89c4e7251d5c463c48e08ae1f1764296570d97f631546278c4917a22ee4a24953b2e171e0ca0f8a5b1cc15c261d89707864e491c924834d0436033403957058ed201543b252298f0248a256ac07f00263f448ec924115a95c0e8d0829cae03109c17f8482adff13ac3b94fdf89ce3f7ab7ecc050f122ec2b7dcb992ada2464ae996f7216d5be63c990fcadef1bd4b7ac45911c15bce42a8e9709095bc60e087149caf0cb472b4ed5901a171c5a987811da95bbe01b8033006a46cab76ce8729b31164ad6521ba9b20cd40ac921aab5b055caa980890dea39242aa95aca9b320e414b94d90e9615543e84f05865a0dd4782837aadd72334464841d10163d6a7c0c79f1f015b9e3cf96e6add31e6c8cd56e7926219542ee88a3247e468a63ac65518e95b2e49096e72ba63c7cb3a96caadcf248447095d32ce95b9610c92452dc709e413a82e5047942960e283811c5e387485250fd8e8a43f2b70ce8b2b495b7e5d2941f17795b767348e7d1c5d5b6eb6b96d99fa201fc67b56d788b65b32b6ac69718354d7e10e8cf887430e849af56d3876a1e8c45156d1982a3b3c99d4f3b90fa3cec43b4ecf889a3b3ab67c44d2d9b2464b65c83511bd5b265df9029174d5b1e0078013002228eab62c3b91b9d266e4cd8c1cad871d143f49402ad830b0443d56bf8f3e196c555564d9726241c5c5563dac9a2382a02c8c528093906a3d8e408937249c24d43678ea20d9a64acc952c7944ae04a912a9bc724246f153298c664ca24e3c791138d4dbe0d9936ea83f1e0ca0f537f875a4dfaa9dc8412a75475620291d49bbf3a246ef51039206440a7bdc7471ef521c648288709be3372c6f847bf8f7e01ca8c2c159230939064628e40a7df1d149f756a787265a9a56cc62115b1585e01c9616a81f) (ReplayFast.packedGroup 6 0x1254a4754d7981230646228c3318963b5461e544b8bd2185aa12cc4d176e39845fc54179d2e3b4aa0acbc51e6e2fba77ecc4d186a306c77e8c0aa6db032c1ec52af8666003294ccd4911825c94b94526dae72144237fd1d9267602748c890b7214a4a621ecc3271f72100c15c83e483973134a6b8bf482ff072cafd81cb07b224440bf86ff1c920c941cc89970e8e5c6c0659437069a086c3ac8f2f08351db6745876c9c930cbc65f46ff8396115419686ff02b256042a0939724ed1bfe22a936c848b1bcc37a8012839709141ec891903961bbc31c8cdb196a1bfc7248e4d2e4539260e586ef0c723934b3e46ffa43643d48f88fd0839709141ec89191236072c327879909b24a4c37f86f32ed2056433f8fad2ee1072e1228e7303952a66329973a839709149f183d912322444473817f064e3934441804b0e8e5cfc7248a990206072a52dca5b2edd47c637988370aa6585433f874b2c390bde00780130071091672682f701d6091431c944b2e462c1e3a29292848b0bdc07583d91232244448d88e702fe09145f28c4d17f230d45e78b9d183618945834245848a193c17b80eb07b2246448d817f21fe136437f92930d3617d40458f130e8a5da49fc8e9d11c92b56b2f9298848b05fc02582452e7e48ba122c3d912362464a6b804b11ce05fcb9f9689284a09143a28ef915aa009c27f8b132b6e27cc8cf89ee95ab1d1477c96891e2613fc58991f0848b535ca128fc3280e203456a83ef04890bde72682f6a41303142fa4e4d8ca6499406883b12c26194c1d88c6d00aa228217bc3d911aa1bbc35a8919123605fc17b8745163643fc0258e4d17e22fd45c58bef17d62ef45f4862509ce403c51c8d5f1fbe5cfc5d24e4d87b2239c48d891112321ad437788d505ee1d1458d90ff1c9a2f946268c35179e2e7460d8c0b038a189471785c724121c62726c3d912361bbc46a82f70e8a2c6c87f8e4d185a30445e28bdb1726300420f838108c7139c2314e4d87b2246c48c86ef29ae239c35a88d505ee1d1458d90ff1c9a0f6448d89190dde535c0bf88e70d6a235417b8745163643fc1f7804b24da2e545c390292e7e2e12936d26d1ffa0e044fc8e8f1c5e5cfca7d526d838a2efc5e085c70c521c645288ad12aa9468e386926c9c9b2f5c5ee8bbb17aa39345c446ff8c9e43fc26c92930d3636942f1852885ef05fc1ec88e71236244448c86b50dde1bcc17b846f2e810bde02491a3282a505c17b86ff255e2034a128bf0a347193c3cc90ff23461a6c2f154d797322f2c6188c1717c251c6b438ffca84b2e545d78c1317ba2f1cb438b6aa05750fc6ec8ffc9c9b18940e284e70b8e403c6f8cedf0e310f66b9883d92bf637c241ec4e70b8e20f26f8c3d91ce637c432586df01d6226a6f8ce8902fe37c42f38e4d07b23f4ca6b942528e248fc81580489c9b41cc37788dd0c7239346d154d791c2237c01386f510723a1c04e809f001e4334009929923b2467c00d542587b23f4c6f8817f1e2651c4327889b01d61bd446d845f05da535c2f885f309a65092a6bd2df0d3619c458d85e30f9a22046d2852b00c20b1c537547182fe3c4c1ec8fd309fe1d145898ef923e347c4a385465961e49dc0424df187b239cc1ec8d0b0dbe1bd49828df095ab2f5c5dd8ba317aa2266ac88b8887b3226437988e111ba16bc1ec8ad49fef0ebcae7448f97ea123c5f94ad591321bcc0bf95d32d0203acb414ab994b648aa44cc8991fee20ec46e88df2c4e1ad437a8013001e004499d8a3f28ca2ae456a809f0026003c008801b216e037c946854f147551960bf8fd1010233dc22f4ff7a8ca2ae47fb5465a8ca41ca7fbd30511323fdc92c94d711c2237c35a86f51016027c85b96c7267643343149710a9af1174b6d4ff7a60a210444c8ff72dee2b54b1096fb013e5b1cac893ad21993fde9d6817f11323fdc982966711c21bd4a6b566788be236cb4654d7813e42dcb63933b23b2529eac890cc9fef334446f86f508bd22667fb8899260a20d4b6694a185ce1e4c79d54239e7621ec02a85df0bee15d4a61522f97e22e2c5f58be9174a56445de51d3985a241c5f85041adaa30fa813c75500a93fde349967f0dbe508a44cc89911ba237cb138ab90d6a107422b845b1d1205fc2f3854f282e5054ba086ff05ee327c95787d5101a48d42478b95178e3f0cb45489991322ae63298ac89133153c55c808910160bd473182ef113223843778fcb1b0e220c74488e10dde05fcba086b5064e1bfa55cc08910160bd473182ef2eda226655c88989c17193c3d1889a9a073fdc5c948998a9e012c44c972f2e7d22662a7817f1d12238437786b519f21bfe2f39415282e0bdc95787d5091e0fbc7e18244891f2fc45f7971917d50bde9178c3a848b371c95787d5048a2e545d78c2d17e20c1c0e296f2848b4abc6e394a705ee29fc7a096c917d105fe48e817f0de6474c0758a2082ff05fc1229783250e2474007844d11be0ba4247454f8f32291a247ca210196153a0bfd783123a05fc37991d30dfd05fe247817f29425e0c9438d031c165dac0bf891d250e5e0ca50848f1a06382c22688e10dde369446f82e9048a2262705c011123a22e4813448f8e8a05fa122c6930c961b7c122848f15951bfe46e85af208105fe37f8ef902fd153eaf085f70bea4734705417faf0605fc37980870a9e)) (q (ReplayFast.packedGroup 6 0x19405b817f0d3a34bc48986790cee43742c88d610c3a18ec0b681a901662754b378e492871275634e86770cf20544662845524ad16466048c3d18961e046228c330b8e1a749fb8c1909ce2d4c5318d1d0aef1424262944c80cb02dc2bb92df0d36019465a8da301d617a42c8821b2d125d643a394632e99164603280b7196a368c31d857725be0a9434e868102fe0c8c42088851b46187c61f8afd16fa2d0461a8c0b188e2f945ce8bf90f0a0e3c6f781c516de2a4c54a8a97196e380c70d895f0e3616442e085070ee6202c4108f6f083a11fc24183ed19422754b1b8c7a8a0f13742838cce8647250c1914cb580ca15dc34d92df016e0c9c92392a319a6111450095511ede55ec1ef8cb5107617ac1469427254d334e0328c878aee1a6c34e92df016e05fc66982a1190d365eae9844f237d321ea8f93e3190e5d343a384d32eb1334e0bf8943131632d447084551d96334ca4e85af0c3a18ecb904065910a019266cc317042a09e21fecebb2d0901960bf857725be1a740ef80b701d601949fb869f187e306c60584e70f0a282cb8b821b0e921d1c440876b14ee13145148ebb069e0b041be88911526357c65b850913ce16e472e4065a7ee221461f8c4d186a306cb8f877f0fa6556c10d806483bf05fc2bb869d0d364b7c05b81df088a0ff450095db064e55ec1ef85ef0572548c654c7a50ed52806222892111c1077e2bb869b25be1a7c0bf8a010bd217bc19392472af60f647dc834d08b211549d4821503be0134ac74c8782b232a474e867f0b4621e415b82c119b128060bf80b714020a84a8f95c30ed528060bf85770d3a02dc4a18a01064e56f44c588832ed23b2a500c0b711c115de05b86770cf2437470c85771ac2187431d80b303523f440b68e49190d15de0bf8577054202dc33c8677140247444908d8d091b4ea4adb8a291cbe53cc6cb85f3091a0c6c249865d009a04ba8e8ca011fcb05fc05b86772b6e28a472f85f30cba537478989970eb25222500c17f0aee0a8405b867902a256dca2a9563141608463a482110ec915de70c80b70cee437433c85771ac2187431d80b303523f440b68c872b8251bc65f45779c3202dc33c867702fe3f948e88a012b6e28a4a6a857726e217cc9d4865d2622525c8ad83a9009a54740974a01888a32cc0a881572b82280419980110a8a4b8a7f2ce19016e19dc0bf8fe512864abcadb94d529e643ec9b8845ea55f3f940bf8e19016e19dc33c8cb302ae570450080110b5e262a7f2c17f1c3202dc33b8fe5289a535472f84b90aee022c472845f28de220c3aa93f29fcb02dc0bf8e190cf219dc659815102ae57049578cc524ae0f3c44188c10eaa5132662c3d5198a230270cc0b70cee437433c808d0112397c70c844d1fca358430e863b1ede23840b68e6305de58b41968f470f81474648b8d2e9c3302dc33b90dd0cf2386441a8fe51ac2187431d8f6f08b605b270cc08d016e05fc70c89432cd623727f2c17f016e19dc0468e5f2899386604680b70cee397c044962d08ae5d9492b40b782fe1bcc37a86df016e349c70c869f0d36177c7f2949b291e282ca584fe58dbe1bcc70c869b0bbe4b7c34f80b702fe1bd41508fe523a2432a7f2c0b702fe0a8436f86f31c321a6c2ef92df0d3e349c7f291d1906a0c3c5058878a38703441a94fe58dea1bcc9d74e19816e349c36f86f50de605fc7f2948f016e349c36f817f1fca526c4738e190de620d477e8313089a508caf08a0b23a217da7f2ce19016e1b7c37a86f30dde05fc15091c321963f94514939709a6136c2ef940b14161d840a7817929ae2922a7bcefd275d470e05b817f0542386469386ef0dbe4fdc37a86f30d6a5134514939709a6136c2ef8885298e30fc6058e8712fa1e14a058a9514161d8444881792385535e1948350a81720d443c830f00e6053cbb696910109386605b8d270dbe1bd4379817f1c32502ca47d2991e3d502e05b8e1911ce3cb294cd4f72321386637a817f0de6386486580b705421b7c37793e31fca421c2698ec301093f962fb85f10cba033c0628a0b25aa1d8a77ec83512420c4c79d4e19816e05fc69386df0dea1bcc3778885064e51347438883210e3b0cbb64a9b862e09e4163887894af30e460a8c052e262ec251dc33300220a4ca0583de816f05fc37786df27ee1ad405b86810d3a55ac7f98a17910a19d661f8c1b1816139c77e40b78dde05fc36f8675291e28a49cb84db09a6578450b956b14ae02dc441875928a21bbc36f8675142e05fcab5948f2bc2134c9cb8a57145217cc32e8ff30dea1bcc4a18a3a94af3f94500971d0e925a4251dc0b70166003c441875914ae116c51d4a57a59e28ee70a888520810e8622d83a0942f05fc37786df27ee51342628a17181230646228c33189630f427387810b8e38645a94a1782fe1bbc36f944d272e136c26984c52d124fcc50b814f1a91285e51f801b14ae285c54d46758dbe1bcc377817f0cea55aca4795e1210e134c26d93971d8605440398a010422502c3a495db0ec9280651f801b14ae2a6c51d8a0114ee1f5476a4ff3988a312c62887d529ad19d636f8ff30dde05fc74488d927c619d4262908709a63b0c51f801b14ae2a6c5248a179476285c50046758bee17c432e80cf018a352494c9729255e021433a9702ab6f05fca26548f82fe1b7c377944c892b) (ReplayFast.packedGroup 6 0x1965e28b8728122ef2013c0c500ca009c41680b7123e2372062c065004e20b405b80c501d61d143f48dcb1bce1f2c230c76510f20b8c16d414b889a20e4471402788c21a4c05b80c501d6009c032817f02961244230c17f004e031405b80eb00ca11843a2814b0d3e4b7c7ff815584361d920a5ca8f0cee19e42a6814b02aa01cc7ff821114911186032874508c2322441b8b0b25bd1186032874502fe009c865846109fe2c4c245869f25be3ffca71448b816e0314075806502fe009c86588391bba19e4246962c818b009c032817f24361304a6c90ca804f02dc032802711ce58a405b802711ce34bc032817f25561a4c6448f5f23f1009e03280b7004e1a4c5478d2d091603ac06284918d26122c03280b70cee15345478c891a5a58b42488839091912460328693191202dc547966d02fe003ca2c448d8e8a53347ff8761029e51cc9f2448b80ca02dc33b854d2aee53bc3fa93ee818b42e40aa87f50422020a013c0b700ca05fc013882d0542031424587450fd2372c87e97171bba1d943e595a32bae533416d448b81160d6434f92df0d3635ac84d85df10f20adc16082bf19363aec0414359951e19dc33c854d029635aca6440c582fe0a8403280b7105a55dc260931d00e21fbcbbb8a010bbe21e444082c1057e0c5c9724027816e019444280c506b2368c23080270116123496f85e92cf50d6605b8885018a03ac032817f27ee3d243a28997179e1a5c6058c4d186a171c61f8c1b09ce275473c9127141e357c6728a930eee0d6444840c5816e0194abb921b098211d4b76402780ca02dc0758fd3018a368c0bf91bf1dba3224388802712861a7c2f58f09091612441a640c58d3a53840624697898a570c3b345778e8a5d62260c8370aa633548f8448d951e19e427d81a91a4911d634e87f92ac1118605b8065243603ac41c808902fe589c7b7844d1286031634e966f09b6598cb5d40b780ca05fc37986f50dbe031423a80b7291e019405b80c511ce3b3a05bc0c50dbe1bcc0bf80b71e3e118462582a11df911860bf80b7181230f43778c1909ce019478f88390dbe30cc9fb86b50f02171c506874514722c6c23040b780ca031423a817f0dbe1bd437980b7054253da23ac91713ad031636f806502fe0314473949b0d3a1fac24a40c582fe1bbc36f93f70d6a019406282a108ea30249a58c3d18322fdc5f18a0d0e8a1fa48cd8a3d132e2ed44f2898c88eb0194062817f0542349c3778475110a1d143f4919b187e306c4cb869688eb1bd43798474866f1f3415b8878818b05fc37786df27ee1bcc27f86b500ca02dc6048f1f186630f460c8c4b243620e427387810b8e3c6c28484c5161e03144a18c511dda53d4a2692df0ce22c6c80d82150e9a018475d8a48818b1a748fa895b161e530c32e854d018a033c0428c8b29bd02de0bf86ef0dbe4fdc35a80b7066e1a0450b433782fe1bbc36f93f7016e4ffc19b87850d6a51342628885298e442c73c4475a4364eba230cd5f0aed0cde4428c0a816f3a2434e86df02fe1bbc03280b3016e51320efc39706e902deaf08f488167235446c869d0dea486ca2390f5048a003444193b11e1e1fdc3e6867d07aa2302032c17f016e01944738d2f0166589c47082f503be4aac6cb949a83bf1a4c31a8d60816702dc03288e7091a02cc0ef86930cee34b4a1691fb01d611820efc0b7091a1a4c03288e7066e02ce05b848d0d2619dc03288e71a5e05fca4580b303be176c2ea80eb0ab2397c260847510be1d8a246c0b700ca239c697817f29364aac19180eb091a1a7c96f869b0632282cb55448d816e03ac03288e71a5e05fca4d8d8d255619dc24686788647239c697817f2b5a526a032c0b700ca1a4c33b90dd26d201941918923016e1a4c33b8d2d02fe321c150942d191e1186230883329aa52bcb2d962d0bb6219c0a5844f00e61034254446192461a4c33b847511c6118472f4ccf8c9a458a647c9232b59321e03280b70646248c34983378cee0cdc8fd962d29aa23724eac77f0f0a301a191c0b700ca1a4c33b85351a5a04ecb36817f064630246228c3d18a230645fb836d1896247c05981df2c7a17545f18bcd1cbe0fbc20f8475078a20d44f594af1d1e1cf4717864d17350db640687d527422d4a191c0b700ca1a4c33b966d06da03acaf683230166176c2ea8e5f0ab23cbc260971700e516463c289e686db02dc032966d03be57b4191c885187e302c5fc8c1b29322e743c28cb715264b620efcd2d02ae1a4c33b891f0166176c2ea85592b82115cad440b3923e34b434993dd0e7e19348c94065816e05fc0328c09188a30cc61e859118a2077c05996cb189620343c087d51e8229fc53e8e8b14d23f9c29a867725be1a6c3b9968904361374a3187bb2e9902ce0ef817f0b2202dc4ea8da301d60c8c05992df0bd20da610d87ff0ed502ce6d1863b0cee19e486e861d02da06a405993f92002475c7b7836906da0d324eacc8703bf16440bf80651fe65b2c0bf80650b223fcc1508c09187a306427393f718a230cc05b8bf703be2f8c7f2869f25be1a6c505971704361dac44084c514520d3c1be8ccf13f227545e68cdd28d22e6c5da8b050f12010c20e850f11ca283c4058c8e93ab53f47fe89d4999f2f8c61e84e71d1e3c6465a8cdd28d22e6c5da878921dd32d65e6898d1c5e2756af18bb48b23))) (q (q (ReplayFast.packedGroup 6 0x334e18591430306352265ad5bb267d326e01380c72bc248ea64ac7d308222302647c0470f3a5b92644d53b1881321e1c08b9a966f1fbc59b887692d7004ca10417f9fa201fc0bf418d907259a20b2c18d02ca25aa640c2171955318e22a88e0947f004c0078011147d317e0e69630963720d4b214b138f2a177a587d0cb26724642585c3ef16d600b601688b095732ae474a4af382ae41a2524c7ff10f128ee10e91eb0905285eb508c2c940312fc652876293ab239491288e08ff32484a7246f5989a1bce3bf87748ddf030c4bd46df8b26434a2e9c2b90539140610c83ad0695130618287d910a9077e19280ef03bd12363ec830310a911d60e28b8c86d32f6c5e2841f17dd0d66655821700e50cde1c18c6285430e0c4488a93151632dc64996ff1ca509161f58ca082ff34f486640e587d24de205bc03301c902ce4ea8c030f1630ea013c027016602dc36f891f1a7502de0598245105a02dc47383691402237205bc35925be02cc122882d0d3e35ac84d95a7016e009caa1817f0106532419580cb017206bc472417f804e02cc122882d02fe0a841ac92df0d3e35ac19b83691a4e50ba19bc5d30aa60cda1acc369016e05fc0598245105a349c6448359285d0da601380b3048a550c23a869f0e8a0da223ac0b701660914416921b0112009caa18a8f0cf24fe4b1685f3091a053c7e98084816f1bd4379817f0166349ca228245016611d4013824509b202da246cd6b00e60c3c28f40b79fa6486c37785f728ca02dca614475a5be19c4b0043699ad6541a191c86d05c61f2a122c7f90166349c12284c1064605fca4d88e71b1a50b40138f2f2bf212341b4883308ea1a6c8f1964888eb03acafc8f2f2c5a19dc33c9657034211d2260c2450a021302500c6f50de602cc693817f291d1fe626c80268a031bd437980b31a4e05fc280949a891b091419180b31a4e05fca4d942d01d61232280c83525325b2a260c6f50de602cc693817f2936239cb6588df089a4a6223ac475262245c223ac5d90af6140443f852d06360122122c02709b2091217bcbe3196a2fda122c24525be1a7c0bf80b30542282c23a4245804e136412286790cee05fc05982a124ee3cbc17b883510661304baf87490e8e1fe4ae444c18166349c0bf8157285d0bde1229483004e44847979277048a19e433b817f01660a840ab975f2ed21d243a3976d1b4a0bdcb8795c8897b011c1e9448d8166248401396252c5a1a7c96f869b06323654b24448b897a19fa1fec29d0f810da601386372e45091601384d9048a02cc0138795065649dc06592df092211d2122c02709b21bd437980b3004e05fc79783fd048a004401f82f7054214b42ec836900e511d610d876a87fb3cbc05980272eda282c77b415b88b608d4197837a816702cc89d80268167009c26c83fd0166056c96f848b0196123423a449180c24b4a246d21b09824612245c3fd0166056c96f848d08eb03ac2bb415b81660ff46448a8f0cee19e42a68f2f24ee01cc0ad84752cc258b223ac3fd02fe055c23a942e82b7022490d815a81670ff4059848b0ce24b7c34f874529263ffc84788392d2d122e05983fd1e5e17dca61854d2cf601ca1e8c45b26c102ce05986f50de60ff40bf921b288902ce1fe869d23ea02cca61854d1e5e322c9f940b381660f421fec02702fe0ff44738e892ad64aac34986490cee1ce42e88e5f27a90ff6013913b004e1364248848b01d63cbcb448a0125be1a6c10d97590ed61d1c03083fc940319e4433962c897b16ac25e906890cf4e3c0d588e490bf0be416547f980de1524041815a8923122c013817f09b256f47978a0110be123433b8a170a6a311462592d5187a31445e687d50ff25d7a246c02709b20c9c96f869b0436100c246886709223ee451d80130bd6585a50bc48b004e13647978a012b7a0c9c33b86790bee055c50b80710806219c2489646942f36d42bd8c992b9a47ba500c69d1a924a0a433c4572c09217e01384d902fe4dc419684551106593c41d95812ed9124601384d92ed23704640448d88b2055c8d0448b804e05fc35a86ef09b212346228c4b18661244a3e95f91736122c34092df0d361a7410d8c510faa217c96a94631d762fdc1f481c5218e22c242fcc19132e5d645e6879d01be2ed461e941f044a0e14561448b804e136479786ef02fe51f46228c4b0bee49dc24594c325aa314429a89972ebe1f5461e8bcd0ff31e747f38bb514d61c46745941e892305fc2468f1f004e13643fc832724ee1242246c02709b21bd437986ef0d6a05fc24692df0d3a19cca3e95f904361c444408af30196003c75d80b900c203547fa876b08b64cb43be84d11516270c442860518351c464cb87112eb11fe6339869b25be009c19383d926da100cb0385eb0dea1bcc12280112c2d150628d87ba891b009c26c86f50de61bbc35a8dd30bee317c32880bb1e5e49dc7e5848b0a82530c7d680b7091a2674388852d2ebe1d24bb682f68e231df43ce84d11516270c34bc88518362e747dd8bce891b2bcc4cb848c8a831bbc62f848b0dea009c26c92770de60c9c9d78491aeda220a246c88525ee306c61f8b9d17f258ec7c48e0525b1122e37780271ba6194426c92771f963cbc2fb80bb0dea1bcca488e89192a352446c88810e921d1cbb69283007a0dec37f40c5864e150205bc4bd1fdd) (ReplayFast.packedGroup 6 0x22442098a8b117a015c48b9565269100f638184d9284e003401f80870072374c2fb861f0ca200f42f1852d0e9e4fca01ec0bb0076020c0438085007200f440288c113724a0c8f98349068a1bfc1378fd48e07021c041808509b2509c00d9191001a00eca1789cb00de01c440287030ed21df43ce8799013e433486589b925062424597809d13de0e344488a8b19263ce44608a8906863f524e5d42f010e020c04284d9284e4cec00d9191007e273c01c89cb0bc6585c296861f0c9e19443be879d219642dc04f8121219a24241c88b670aae22445498a8b196e270c9c482491a0e13ac06c80dd1a56327451f87f10ed25ca4b4c542f89b236bc40386a2a84f448431b86af2c2d26ee32489baa847004c008800f119a11cc35a9413ae9a4cea261c5f10ce2130a639cc73075e475ca09540b8f265be4583909aa2fb185430c86f10dda05b47e88de92c0d31ce61a940b0c725614639874508ee45f49a584d3167d31ce31c8c552eae1e4c6399460a84317d42c18f2698e74a4c3a3874909b231cc53b540b8e0e489660d95852449391e46e88df0dd2391aa04c6b50dca531a9ffc64d1a654b2619292c8a58b3cec9629340826b10749af40f18c720ec46da80d125b604d409c892901e14fbe1d883251d8a417c0d29780a7cb012429953dd91f62f5c1ae8e8f156211ca3a0c7390e824f560c081daa76314e440f87b0a75324d432a96d2a743134c2fb80610ed14dc65b2802717014db636086b717a2009c5e153619e4e4b542fa534b9df25a246618db909a63354699533f8c5a224282ad05515693dbe7b78fdea6730c1c3c085c70086071438d8a5114a613bc78c8eff1cea14443b89228a647204c3c08ea2a6371b2c77352e3abc259fa751cea313cd4b6e3298db51c9a4dec93292d58b061aca969c64b22bd4b162ef807106394abe03686b2a54f09fc1e1424587da0912951cc550d7630a2804d00917e548969128b9ca533596408f525d97de2f145c98e2f17b548965fc9225179d495e6088c1b0d0a303a6ffcdff19d9489662a93d11bfe33a28b4cb9d176e30d45fc8bcf1852302c60d81c51fe6010c06f9168a15b2ef492e8bce9fd742b47f594d0a4372f4c4778be4a4132f0c2158beca3f72e3c6088e9917d547e67f5835ca3e30fbc45851ef926218fc44d51eb8bda52028ebc7a11a6147463728738a30b426c652808b254945e662a918f1191451e1199146a2e32f1435d8bc2a2c727d402b89f91d1e3f8c83b8f54a24f18e4001510ba0364a927abcf5729a2232a869c3332c81431ea6d8072a13718e484d50b9875e227a84dd17919b5406e04581b1194a4c2a800ccdb2a3218627f9c0df0c4a09227f2c65324113eb65688f849edf283c4e192609ebb086c0394f1fadba2f4278dc4e109ca31f2784c57f21fd3c1e34396f08a3b14740264409917a22ec20482689dfb13542fc4e9d88fa11fc17d95449cf306c437e470380e635247ae40818ca2020237ec6fd004e1c0a040c04707660204279c0d1026913266258c3d193a3112090c027018d02063ce83b3008e020407796a481030ecc0238e790ca20ecc02380c3019a048492294ed010214bc27984f51fa20414188974a810353b4264931100e60c54040494b9242252a73cc97b0f3a5a92040c08104ee128c1b7823c81030234044831104ee02042514e05802e04126e0c2fb084244ca520c5a90b6a1d022ffc0d3225a034c0368c0d1b962e7c2ff8bfb1c0a370470c8bd107023a741a893d304262ee402185f30d024a7c96f817b186e39e431781c5167e134c52080b901aa04744c7899314a21c5435a901d0c2a13749628c409d3b37040698e5380da362270cc0d307322b04a1b834d0ebe061c2fc4dc19c0a17fc5fd8dcb173e3034069806f0c3e192c31c8c37038a39e470c8bd112f60e645dc834d1b820e2c0219013248e30ac80e8c5517ce1a1438a8a5114b2264c4af811d1e0e2c1270cc5ff0c9639e47298e189cf301b403788e72b0a404c72ecdaf117d394e6e58b9f1b36037c2ff8bfb0702192c61b81c50c3e3814606806d00de37041d78bb9008604744c78c931c5e2f9c23b93e32e2937067028f2f2bc2192c61b8d9b0bfe2fec069834f0ec2370270cc64b186e366c31c861f1c0a17fc5fd8dcb173e034c037901d1a5e3b9462a8681202622fc44b834c9c0b17fc5fd8dcb173e034c036832526362f442698f2f0bee2cfc6d7929f0c3e366c62a95851a5e30da2ffcdcb173e3034069806d075629548088c4f064a4c6c5e884d31e5e17dc59f86811b5e4a7c30f86391b364ef461b901d0bfd37761d590109b833814620806d1b8238646e583991bba2e7a70cc88101a64e0c1a68759264538163278de789b22cfa6eecbd1020e3104606804b2e7e56445dc4dcb953201346da4dc1981a139c310876323361d9426284db09a62ee4026821300e64c6c520878901a636d45cf81c50716010c2878a0f1432270c4cc9261023a30ac06a96949b6b034c1d8865325b604e26d1c925001133361bf8225199a3a526cbc411125222f2355c927117a22ec35590129b2b30746cd923b2bc222826b0c327069a492406982c700e534be38385fb185640743428ee49a5b009c5ec4d2791aa235c0da4b478c2a186437b86f9016a00ec7e88839168d349641b84fa99ab1d147ff87690436084c94d857900e5)) (q (ReplayFast.packedGroup 6 0x11dc51f403d861a05fc866832121961e1c2438413013a0e344488a8b1386004c008800f007a5b1c006802716ce3f4403f8a8906f6107453b891511b2464493091bf267529de0bf90cd0642432c3c38487013a0e344488a9712be2a4c77f8ddf147e29dc8da896a94ef1e1c9bc880d1cd639820bfc30d02fd27ce3c28dfd1a090c362098ad482ff0044009800f013e05fc8ec821919162ccc9a48413013a0c84865848713e629dc006803d1cda5b1c44190b70f0a22445458a95061a270c70d87970e9e006c9818f85122a4cec8c891bf038a2c3a186ca9712be2a2c0bf91d90432322c0088013001e0c3459993490826027401c8fd100fe09d413983ad05f242dc24181c5232234dc690933a82ff08fc0bf4c8b8826027411f83212196004c008800f070605fc5444b0f8d6a212a56ac09d0642432c0098011001e2404587890b19c229da186c41d16664d240138413047e004c008800f13e629dc186817f15a90c360078c8b061a1fc40ae817b2505322e008800f064e5c0c0ae806d080a3e2a599c32121964ebc7e88013002201fc0078c8b15123534008800f002636e400d8b331516015c19090cb0826027447a8dcd013d36e65978d0d2321322e59791910826027c6458ce19a1a25aa645c09d08560c848658383090e26da599c3212196104c04e88f519160e0c5994c8b8022004c0078413118a3f4403f8a89072a52f4920837696670044009800f0642432c2438885191629da597c3212196104c04e88f5090e0044009800f165e221453b8b330706322e448803d013e1e14b634b2f9516015c19090cb118a104c04e88f5165e54540098011001e3f4403f8ce9119a2a24920841d06f52cce20988c5002600440078a89072a52f4203969e965f004c008800f0d6a1b04a0949f38642221486549b999162302425c9091a35104e19090cb00260044007888528710c86008800f002636e400d832108264d244758a7711f250ba209c84b013e0c844738011001e004c6dc801b1caa104c3c190cc90971df4209445f92fa1812209c0270642239c008800f002636e400d8fd12e6a104c04e890f120a464453b86ab0fe23e7441d88df08be3a9c19391c7117d104e7e8973523b23c0c99d809f0642004400780131b72006c243944113723a1c481919119c2195485b96c701be2cbc27390cd0c0e08945bd8a391096435a190c9f32692104c04e8fd12e6a47642158011001e004c6dc801b064243341bf8b328643104c6dc80130022003c01c83af0f360c82599c87d013d2cae1128dec93e72cac8c889f30caa5b1c32c90b71e064cec7e8973523b22ccc597cfd12e6a0044007801300725cfa4f9cb2b2322246c0098011001e2cbc85c89f2965f004400780131fa201fc8ac8b2e9a47348c73a51599e064cec59591911236456406f8ac9216d29865308778a2b3027c1128413013a0dfc008800f002636e400d87831e064cec1838b2b2322246c243946112fa181435a836113c23a3c77f89f911c2237420e880b0906215c0db9158a8c308941bf89e306c15166701897d023a18140db86b5257d104ea2c944128b22cac8c8893528c2104a56dcadb0d964142a30d461013e4d2459591911e064cec008800f002636e400d848726364b8c4f454599656192c8c84b2b96565b1c3838db90022004c007803f0072518ca2c952ca8c72caca30c7992d8d5166595864f2d8d2cae781933b0022003c0098db90036027c3c08b2b2692204cab74b2b8022003c0098db90036027c3c085c71e061c1c37e933b090e009c5b386b724c228e45688eff14a21c4c3408b2b14ee24444ef88bb10165a6aa23cd7f118d511635d8d99021d50e64dc8a76a85f26e404e5427873e112c1bc4f038026003c00888ce9b73004c008800f1b725b1c3cf8039007e193c7814db9802600440078db9216e509c54c89f2a84f36e485b8653001e004400988cf2676027c27396d923b2295404e94fd13de31b426d97089b730044009800f013e233c99d96d923b236e4a534b33966643326dcc7a11b724d2452a809d2db247646ff9191227f24c432583af114536e60098011001e24646dc91b514ed36e60138b67001e004400988cf2676295404e96d923b2121c3c98aab0c96194c8c88b2b216e241c35b8ee499a71dac44e834311792cceac8809e8fd7193c90347038d4e1faa243c00f0022004c30f8db926762cccb6384870c5242dc30f80130022003c01c8fd109e5121e59996c7090e187c0098011001e36e499d86290e052cce243861f0022004c007803f00722ccc66988951e0713642974cd38a9e121a599cceb090d2cbe67b8a8893973a3c4fc84828e070ec485b46ff8bae2cca243c011001e004c30f8db92196004400780132676561c597862b216e2dfc35393ae88270eac451403d89b200fc0418087010a00e401e913b0c921a9c89f8b670a5e14ac2fc933b0efa1e543ce87990b72334c6d9809f003643348659349013a121c18386cb10263c0c92a403d89b200fc0418087010a00e48c8803d0f2a1fec297852d0ed6193c31b86510bb2471404f90cb267642dc04e93f30d021a746d78b67042e1adc866878716dd00f604380850106464426c803f0072006ca13933b0e061d1401e86810d3a36bc3578b67100e178cb0b86b70a5a187c32786510efa1e7486590b7219a24245b78391013a) (q (ReplayFast.packedGroup 6 0x551c5ef54e1886a5caa23ac47517d1537e79c8c209dcb243c77254dd83661bf223dc4e708f553662738960917f23e473346ab924e1aac45f84191a913f2606f8ff3070a08947e454d781be3f247f94cb9997232ba6d1c4dd29f90b8611182fb05c1334e49287931b46334aa6ace8f1319534618e8878a99b0ca419580829beb107c79c94fd13ba278474789a5196e37d41e196b70d7a0a0478d54c18fb209f43d9430b8616105c20c8d4904d1450e06694c084d309a48a154c9860e3332a60c397069929be53788c0917f22f445f880704d151863749460a4571e3c9154ee99b263b5c77450a18c864282a5ec911295f238446f938f294f16d437e549d8f265a0aa48c7c7038a198438c548f9dae3962a41c70d116151f648d889aa8e739f47f9546f864e0cac94d84b9010541363a287e9209914963cd96e51f7a1d9c292804a863f129c25682e7063d519635b96dca8c748ac76b8e66a14f429c3e354618dd60032a1cc2db0f9950be4f38e8d0b7d0cd619a8082a8471d642fb54139142227c3cf893e9a5f241c3128d2e9063047408f80a5004120be417883100194f5619383e4a78b32e474a4d6f8c06181c35b8d6e93930e6c4e453afa48e0d142f985830be9488622892209ca7033c72944f38ca60ec427950078d0236548035387876e35029bbc8410e0e2fec291922aa693022c046846480270c1c3c789db0fa6004a829d05324c13d9e7b3804a88cf0f941ef81ab08cd4cee68b9272a657204c2df52e788b2115c00652978df2003293bca810e251f1e48787c6996730dc5fd8523189e1f1e2e380108917192c86585f31a660326064808282db3934201832702da220c33f83e50f8e122a547ca8f1966020a8bcd179187d49066208bfb17a22ee479c8be6a45b0c941cc8fd5011206bcac540ada48a0c94a1b8fd5015a53b4ad991d989a61d9a840c639210146feb0681dca10346fc61b9081185a1e3c74591d91d2a2f128ecc23f238d46fe11f878f108251048df8bc5238f0c941cc95e4a37f08fc7458e8f06aa285c7399452a34b0a64b045199926e58ca209c44f089a104a8c8c91f23314566244933ca29f132c29450cda98230645cd86291811432e94f932aa18f1d943b1821b2173136c03950b781a61aa42f950a9973e2e4456d8b8ea097110c1ef5005888600327e8c40f019a4e8a7c5c929144102164078c4a8107020c0424087874e404498890c6810b021c042800c87ff0ffc22184a890a31e84329925900962142788c6cb18513c0e31a86149da32f745f88bc71c5e2e52761c2b7063d3aee1cb905e957b474469b86e50d5203ec55e4ea78c92374a743c635123e34dc372873d03464dda73fc91f0dca238a735c22b12e5393e8a791969bfb4f5439c4dcd8ff611e26dcd64b1949365e06a8d369b17034432691489a9b22145fc4d21a0b632e451f4ce18ff63c42004c0090eaa265a647cbfb004e2fb20f0c3ad191d069e023906b01e639fc0d381e09917009c64587cb0f924a5c03892889917009c3f987f525124a5c3e84b67a70e29de37c86f714ed2cce96f9622961f00cc01a836116292a2646482df11990ece1d98d8a93df188c38a49e98f36023a4e7c79d109125ae00686e91da11ab601c8a20881310246a486ad081622fa4b0c6cb2789210e3cc8ceb09b2153c91f87318a661cc487f47bf97620e8c5e447bd9086211424246d588ba003230dcf1311be16d4470451d87563502243c5850be10c361cc834c80ff01fc01f8327080e032c75d834d0436225c6d785f2857301fc00b8015007e2444494869d19663b0c93b87bf210d05fe5cb8bc9018f1894772407f80fe4a0c01f84071a9220140698d61245a225c3b085f8813f313c6248c41183a3b54606409d972a30ec6168e4f180501fe01f8327080e22cc34e91c71b5e0ae41a58a6f112a1daa01fc327080e22f445f8d0f1a92201c0bd9487042658ba01cc9110756365c2089275007e36cc01c403f8822365c1d58d490eba1ef201cc039094e23840c090048073113c22691cd095a0b0c18f402fa4f65cfa009c96121524232008c1c50c5e1c6a007d6b10c8e4fbc71a80f304c6147430d400d813e004c008800f1fa201fc00693490826027453b8a89005e107421289ef24820dea017c013001e004419090cb02fe4334209809d071a1e1c243800d269223d44488a8b00ae00fc01c89b7119a508c4b59191161e4cec56289e9018e00bc273830c805f0034190800f0022004c865817f219a104c04e838d0f0e121c9a488f511222a2c02b89b7119a508c587933b158a27a4063919112d600fc01c802f061b0c34b63402f801a4d2419090cb02fe4334209809d071a1e1c24388f511222a2c02b88cb105236ec0098011001e00bc4e788cd136e508c587933b0daa2b144f491911526357c56a95ed216d2c3e8c886b50026003c0088a7728662a2256ac0430ad129de19090cb02fe4334209809d071a1e1c243800d269223d44488a8b192608946e14a3f870e412a186c649234900f6406976e801b0c84865800d275d006e1128a93196e1e1c3ba400d861a05fc866832121961e1c24380130022003c209809d071a22445498a8b196e324c01e8f3913de00346ef8a3f283e4b9c4b5400d8026003c008830d02fe433419090cb0f0e121c209809d071a224401e8a93196e0034489801b283e) (ReplayFast.packedGroup 6 0x247476788dd11c220dc2278320ac6330d45fc81c5173958b648e90c0a4c738ec7308be88203498c080556b975a56445c9447188e22fe2aaacc0117fe2e345df8be90d0a54563129514aa472f3c5db950598362e74ac88c0aa9f35414a7c8605141a037c5c6496b9dda11744b5410d8fea3ffc23b8329021a35be354848a8a4b305c482919e86573f0c7478ad129f62834768410d88ee0c943a2810d075e086454c8524821b11dc194832b01060c9c192810d2c321fd47ff87f10fd21f4c06984d30bea17dc30f86530c9e18e434080610302548c2f381cb1f8645a46b78aa3245e47c4a728bdcaa470eac48e831e9f873f0c5c58ba5070a2ef28cfd19f178153a65ed8bc517de2e4cb6e8c10a33f306c6098bd71752467c5f54ee5980e30045fe8b8d17d23b945df543f9236413c22c845712d535be7478ad1142e564ca7d8ed10c42139c6b7420184260802827c91b11c2237c41c94609df33c4c9974d719df23f3404141d58f06276a086ce732c323ffc3f987e901a617fc0ea8ddd07564c44a4b832519d60d4c6e58dc70ec21d742fb8b3f14421aa430f863911ce4074a928ab115a23a2ca8295552b02089474a8777102604320ead6191ffe1fc43f4874503aa0c941cc8e191ae2192c49f889c83ab4ee42ff87d31fd6075449f97310a9e372c6e3904f287e50140e58ab11566204c7478eff29d2564aa1fc63920e61d6c59f504f98762f746108baf172a2fc46168307209d07569dc85ff01a61aa432588432c5a07542fc91bb0eb622841be922f287e2f74ab58bc718262e5460186292db950fe7f5943f1562232c4099522a87f371c7478e8b287e53ec6899592ac5b0ebc10c85250cb23ef2b14c6bb1841589e5d686bb17554c9e2569327094d58963bf8baeaa5b463c61f5291aa5a2f5259dcb3b24fa020a77dc813186a306c60592911df5588e5f38bd517b64c8c5eb56198fea39ccb0c87452c433be4b448082829f053c041561da48a03241a6422f841a08bab0cc55509a62ccab0bcfff01a64b4a19ac5ef2eaa4b7a199c3330669585635d9564ac2710446d888bd030a3522af2c37305ca53da935c5fb0e0e1adcaf293cca1db43b4935560991020ddc0fd8fd4a27b44f45d95605899a020a993c2e7264d580635b8a1eabcb009c61255e3ad265124aedca991fcb03441d88653009a36d476684f303463f9432381050656136c8db82c5069d191e3238ea89fcb13cc1d886531d9a068c7f2937b020951263298c6d0ca60e94450875f1fd30344a444f4d81e6426a764d0eb08aa246c47088df0dd61ba47314d95955e2332323c3b10c8e499407887331d99130e20784a2805f33ac45095e10be24b7c2fa82b9004e227c9718793127e3ef4473877d005e032c206821b29563b241a58e3d0ede1da419480eb1e9a1f4c04186b509863fa426e8ab115663a2c77f945310a6284c7219056805f228444f92e311ce393402582b9004e312462a8c41181a30dcaed8f212892313c45a8f4114fe3a2c0178d9517724b7c34d941f04364fb45e855db804e228444f92e305721e4c49f55d381a23162ae6c027181a393402580271c9a2e7c6208bd105725cfc5dc8cad2b221e4c6cd88a0ab93193ca0950b3985a3cae8598c3690a31e841da8f2b12660c6c3278851011a3cea9b6c1c30e3147d67bc91cd1c8522d662488b5189d473635a84dd2615256e5e2936d1781225e25684a5034a473215cc69d057247d444b9343118122d66068ed51881225e15c895b23ea3a2444988b506921daa15cc2b91d1228a488d889709b6404c34e8a2911821d841a955c388b20032ae0c7191dbe39a2aded0af1721102649384089573243c55c55bb85e208eaadbc793155555764099732a57f022c0e886e7257d37f6aae8c3e8b5344e452085a91bf956ce89c81a5257d44e695f913903b556a627d85a501161d028cac6f72329568e6268bf9173a30d43e38c0aa78720dc41c800ca6af309435d93c2a3734d5c39e4cd5865646e2467c7f1100618e46ef84771222233c91d8b3f00fe3352467c74509a6426c05a88cf065e07f407e87cf0f960224b0c4f678f364424b9f83af1ecd563e35d8f78a5d314e4974449b9006192c24d889eab17148c4eb8c4311ee30baa96cb890c5e2f6a50fc4e7143d3f2e1ba83732a5a3f2a811c00d01de112481155878c723c82ac0cba7175228345d74f1f97ce2e7c78f8bfa996310d46584e458116022441f4cfb97da10945ec492597622e9c7228ba8900724944018cfa817302e4041556f91be06cc46e4cd3801a1bf441a8cd09337113c25440f5933647ea01dc0f50075200e66988031b5d55ae60986cb1841558e17982e510ed49e648e9278a2734afc037818122715586044970caab71e54b854da9864a0dd46d481a3237d551e58d94f6a6e74d949b9449f90f2127c43a5545a94e237aaa1c2eb046d54b600a8236a9ef363493394f6aa47313c5f08c25182e1b2c882551f97662e8c5d8880f117d4e563539394a66b108421183eb2669547619293ea8f731fc453787b89ea7203c7a9504f884a392c827913292bb25743e350a7838a0e04853546f865251baa8ac6b71dc9541e208892f118553de374800ca0ab41548824f239dba3bb4791800c9cfb037c1c28e691cfa4112a79d73f176d518e3c79462a9cb2f6c5e98b8917462f547e19338a9c7))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x557247dc8fb20a92dee48790a696bf200ca5e44bd921e12f24aac02712a927cea4694f4938f37fc6974039900600e24c5c62713e5219e1aa91f8909706b443348158f0e3482394c8fb1c950c8e316884a85d30ba41914469865e11a2377c1532ef51806487922a8ad71894852420186520802294c325228513c601392d687bb0f741994331865a48820b0c3251d75032e19781608107032c041414d829a020a0a9c153010503e607c80828183030404140c38186020a0acc159010502c60588082816b02d404140af815e020a0b0c3310105028e0518082802f005c0b0415d802e057200ac01502b903f600a80fc81ff005407f4105802a041202ccbaf172a300c61d805917e1130e5db89c7181512f61c5933887a72e745db9329181509661928ebb01e638d422e845b202e5a2411b86ef01050396372894281c31fc40728bf90fd2043462892a901c2313461f877f2c321f4c12c861f0c7618d431b8b9d2c6230d44a18c0b071e171c4488a9315162a5477f80571c3638ec8bc87191016484a12cc0e101ca0434b0c8fff0fe61fc43f487d30e8a2cfc26c84d304b2220c5a3965b09f634942784259981631449548c4d187e1dfc8c7893b04b230d48bc82639dae38ea12cc6a9237605f48dc40e581c23ffc0728635216d039607087e90fe2043462880e5189a30fc3bf961918522df45a08afd1ffe058c3f987d30e8a30d4261880b231e205c40a83d311061a0434185290c3e18ec31b8b9d04c6302c5498a950b8e3bfc70d885905f212f435a86f70e32104c0db81bb18f632841818259176d12f63f487f1231e202c7bf93211316113c25e95088a531d1444196190fe6374c6998b472cb613ec278c4bd0dee4cba261cc3518a21dfc2618b3f098a136460585c71c7618b453f8f191bc2144c448826300820df40e98ecc898730d4628877f0c3e18ec31b82631816455c54943d38fd21fc462880e5189a3ffc3f987451016463c44183d30d6a3dfc990898b089e12f430a861d0c7637a225ed6190fe61d149448c8b03fa1f421e9c3d3167e134ca0c43d38c3e30d4628863b0c6e098c6058a951c363af212cc3a709850396473935125563b747af918881c31fc43f4810d18a230fc60d80e1173a0f4c07292a926a2598c5e787e90fe24aa44738fff0fe60964767946084b31aa495481d711ce1cf439f86490b72302c5bd8259176d03961e987f11836043462880e1173a18ac3f48c4d187e3ffc3f984f11516270c0728bcf0712037c4f984bc81cb1fc461f810d18a2306c7ff83d301ca341425ecc0b0d523a9a072c7f1183603840868c512c3230fc3f98fff0fd231342788a9712be2a2c02b84bd083a4b842258bf9064a1fc43f48c4d1ffe1d140698d7112f6084c5db80e506a113c660d8c51173a18ac3bf92d909a209645fc44bd81aa1fc460d810d18a203845ce87e9189a30fc3bf84bd25b2356c5fc44bd8fe2306c0708b9d01ba03540868c510c5658646148c3f1a0e0f4c38387e9189a1dfc5be8b410fa62a345498a8b13563bfc65b805726563154278885310aa14a44f387730c0212f2294c2cd05fe5184b1f8bf8897b096c51884bc89e330fc683870716fa2d0440588171efe391c12d86b528c2502449187250e5228c4506860302b62fe426e84bd03aa2edc3ce83d10a520cc4b0244bd8b92158c2b5866887a71fc460d810d18a203845ce862b2c3230a43f48c4d187e1dfc5be8b4115fa3ffc0b187d3255630d4b2f83d312862fe4b18838f25b22dbc5498a8b152e1a0c77f80571386257c8bc8d07049203746718e2710a90f4e3f896192cbe30d43f4810d2556306c62880e1173a18ac6148c4d187e3ffc3f982631516015c4e1917904923eec06a899d179d098e628877f09a20966069949681c31fc43f48c4d021a314461f877f2c3230a47ff9661255630d4b2f946d04b2098c0e980e111220e1c7e840e1983630fc5be8afd1516270c6488d070492531c27580d501c22a5470d8a931afe1dfc067865109b212f41e981330bf22edc020837d0d02006c129884d0e25098e12c87f1021a3144b30946d2c32597c3f492ab189a30fc3bf8fff17f20e0c4488a8b1386531c3288de684b31fc45e79661021a1fa43f8825912861f4c7ff9619255630d4628946d04c6545c3a280cf09e2202c46f845508ba1bf42d68b5f0fa207c4a4444f1989a314461f877f12f62fe45db9425071a0282131cc4d18a230fc3bf918f22f22acc77f80cf12f6509212cc7f1021a3144b30946d0fd24aac60d9619185230fc6268fff03a60e74067825918aa463c56d8efb01aa19440994259819e074c225966704b24cbc00680ef09e206d49b5817b1d050966b33874504b216c42d687bb290909661ce86fd1cf2408c9ad84f1025e096413191d926d5599e04680890dfa0632b30c7f52cc23ffab31c8e726a23bb4a7b4fd19fa22edab30c0cf2649597e6148c350d6e306a8bcd2a322f1596e1998476acb3315477d8c3eacaf1adca7c8ad114a2593caaa8c0aac9f1adc2e38b230e321a14b185649984a30ac6108bff2646303ab23c6850f8d59066268c55187e30a46058b9d1836515e314931a958f23245639456ac7b578c5cc487d975621f4610445f8d96117ab1dc5bf09ce3a7ab1bd77918a92d9e609878317510c865b396f506411be648e8ecf2c663b7437c8320ac67) (ReplayFast.packedGroup 6 0x2464ab6919506413dce31c8ac09e131bdc94b4e198baa3862774c15901713b6648f8f2d28c2237275dd2e90cd139666f089729c3f0b9c0064e19924240826fcc44b02c20e6a6e7c6f10dda00326d6c8771f6a20fa6bbc4ff011a20cc2d293409adf3a446ae4c59809a316257bc32515ed34b69a2816098b3034432990391b6a24c462c4d29926e4c4425384a503ae0c640394ca3a8c2238a5efcbdf035200525efd537035205725edc9231bf1266e0e8899a97af1c4c38a856d19450a161428827243d1c0e495870297ab1b4421788cc8767076449b83b297a716b4a6e4ba38eca431c10d82131add2e266949078958f0e64192837319ee06bc925486d835e03fa3b6c64b237a48ec85b91970afa3f42369c78f13b519c63ea8ee88cb31964564456f8da636b2004cbdd10da2e8c2b780091aee0e7c8628bdb19d62f848ab8bd517124a442e3876d158e18e4b1690c11a822f9c4738be5102619c4a228bd8958f34b45ea476d8ade00248628be1073e33ac6bb8bdb17ba35d4047916889e71e6442440098eda1d140048ac712362f9c473856f0c9622645f0886d17ba0c944218ac11c322f5402692e317b213cc9a58bd689e7139c365932b28ae2ac45c48ad109e60354305476d97ba0024325889917c22b1c48d8be71026249c5f288e717a621b45d183070f062f7caa0884314fe39643b64ac78ade367c004496b92d6413a44cc79319e900265e9856f17b63f2c44c8399064a00243c98ac12d062464915400997b622640048be50ade0e645ee8be1158e009cafd96230c7200ba563cbe117b622640048be510da01345ea8fcb0ade2e8c5ee8bd9158e1a145f38dcf17ae4b6c5c49291097900262b7832510da200c23b82b9158e2f9c488968300123b626e7c62109ce009c5ec8f6f19222e24568903914a22444591868517c9289e07c939e913315bc3278eea8adf21b45ee889917c2289c6e7856f0c9e33ac26c8799247e178e299852f0b4a3c242f1456f97a62f6c7e58ba317760dfc3c1822517aa3f9475d929117121a040219591038a39d45eb89c50ade3c9a6e7c89917c221b45d18a2717a62eec1bf8bdd0f060894325884317aa3f945c480432b2239d45eb89bd19ca42dca0f8bdf15971d149a54a2797ba21b45d1889917c21e0c5dd82250756373c6758b8917aa289c3258acb0b3a472c5f392e317ae204c5ec84e70c521b2c5304a27875633ac5ea8dcf171222645f0886d17462f745ed8a270c7234b65eb91691ede34b2513c3ab19d62f5444c8be117b6171c6e7929117ba51045f3916911ee35d46a0867117ca2f6435d810f144e54926e7d15722d62f6a44ccbbb10da2e8c5ee87931b9e24649828aab20e62f54329889917ad373e6e788e710da2e8c5dd8dcf12662f4c1bf893117b63fac5f3879317ba089470f864f19d6136491f96f90a5e4f745ef84dd231e37ca70fc86d17462eec6e7893317a60dfc4988bdb1fd62f9c5ee822517aa3f94948878917124f7402181c50c72463c929940b01aa387c1b14dcf8f262f744368ba3177641cc2a78bd717aa3f9444c486d875e21b43cd8bdd19d62f546e788e71aea2f5c7b98919126624c45f38feb15b22f6a7b9c79b1aea2f5c6e788e719d62f545ee886d17762f847b98bdb123624d454c8be71712204c7ab8fad15613dce3838be11b9e239c6758bd510da2eec2fd86211ee6009c4f4891117b22a64b2b4f738bf62f845ee8be722d22f4c54c8dff171121b63cd8bdd24f60e8c984972f1532192c31c8bd511ce012c5ed8bd709ce46e45f386c12456220406584d30ec61f4c0868bdf1ef23b545588be11d1621b47b98df2a457192c5ed863917ae2f9c3608bdd17aa139c30f8aef08ee2f7a577cf7915622b44745860915de37ca910d2c912f6491490dc7470105484e3428ee2a3732f6cb9788e724f6187c1d18bdd004e27a48dc891117b22f84b2791f99dbe49828dcc91924b139de73b930a8937246c24d5143a13617d2771c6b71dc649827e5c907121e450a7a2cfd71e8a3f2a8c7ca65196e2794559836320ee3f8a32dc65b270d450e8a18be4a2af455c3c98653208d455e5f083b717ba4a1c8ab8ceb009a191c8b44671805e03ac64d810d0e8a19c48c4d6992e0945a65f388f717aa1c1c5eb96230c422f9498d908317b1455e32983b71f79389e3c0942e8bc3178404585a72a712b1e5ec8bdd17c22e8c3c183071026455c2358ac715663bfc42b8e270b721e6403e864f09b24f92563c6bb158d167e2cf82d512e1400ea66835092a338d47dd823320050e6e18d8921089626741cd895103464cc21cdc44b0736129240dc81b085a232a00ec6c7003a1c52707c6c71c1d458ea3088e0a2af11ac90d929511f2450e4018be0a14f3ffc8634e118c6a384436d86932a4e50c2852c637252525264a6894912ea4e94953506ba2921a9c0678d331a92432c10880c2a0af19342f98d33018541563ea880f0d76523c71d4fd18bc2169437186149cb329fc53d8e8b00ae3afc72c84dd0d6a18527ddc64120d53d7e48888de9df730d42e38c4c9de7415c6164df58f1237d274ec38b1d393aee94894e49c970d548b146df921e1b7a723cfc322d11496235852498b73bec62a4b47804e2d1a33acc5b0ce9389e48797369a5f23147794d25918a4b1a02ccdc700b134862fd94f89a0f1894ae04c8b91f2)) (q (ReplayFast.packedGroup 6 0x278c26e89a51afe380c128811d023e080c06a80db01ae02ec78d8281078618641f4943c9d533aa48154db58f323aec1f891272436202c7af89df1e1211348b58911083a1ad42048c3b185a4c7c7798baf1d522e5431781c51b6a4bea8b5cbf517e620345f8502b993e20345d88b9728ea2f2275dd291180d372e90d83f112225cbc8e3419f81ba067a6dad35913f936a61928da922fa2bb622491be954f240c4758c2f081231224aec0d5133920461d886531b6a574a1f8c7990efa52ac926902b25221e6c0268c89004e10241f88c9f154e30e45d78c2117e21f54342830712ba20445ca4aa7809a20345d88bf31fda0fcc5cb88118ca60ec46e595d287e718bc25e43f18f361e648159291249a52ac3be880b252a310461c8aed16da2cc45d78c21081249e43ea8811193e3bcc00489030d0a4a1c5ca80430c5e2a9c458944107e60fc431c92350d6e3a4c5288a4f15a226ac6388eba954f2a8c5538f191c361444591871309ba45ac60952958f362034611953b0812327c4068bb125224a1c5cb8f6f1b0a3052948cc03101a3012815d02b07321e6caf3502bac7a1e6460394ab189e1024618862f249a009c61286851876202c5e592910bce2fd40e28ee3182e4a5411f902b08ae224c95e8cc2a0572fd45e5963d2056002295ecfc525531d442fa52918f324a4494ac79b17654a46a558c4f1876301cb1e95911b0a305a926cc3f189a2034623521b9912313a8f2d2df02b20a4420183e49e1f0cb47e68f0b21ee2a3c0ac83310cfa436c00691e51e1d32ce6598c0ca2fb1044993834a9a4b3494a4551399bb2086c6c485f5069a3e1626994cc9bb30d3c6ec83529bef221469dcdc517f1323e35b86c1191d349645293b908124ed255fc6c90d9a25d2468c3992bf600ba433c64f10ce3bac5de48678c9e2fc40138bfb06aa23445588e8f1d162afc5f58e4d08de3f0c5d2822510ce0024692879f11424ebc8be84dd1be62c1c5f94d2597e22fd4851969c91a3009c5fd8d251d12200c03f88e711a134960138bfb1a4a44e4473947b1bee34ec36e96e6957f009c5fd8ad11f0a59fc5f786c1243657e455f8b8a9f0b2b440138bfb1f0a1a4c5f786c109b2486e5f88be9201e39345c54f8595a22fc4ac68b8b21fe3e145f4500f89ce18a4807509fa9de2d3c84f5139ae5a3f8c46696eb083a53bc84fc54d0fda1a6c33e957102b134965fd8d2521464ee4469807f1fd50c36192830c9a9b061c030909f0ed2353485c509f97f2427c4428bf6a13f2fc43a28bf31bb20d3c1be912d075e0ec41cc8ba5177a08949178639273e17d406a875106c2226c4f088e7196e427cb6f8bfb15562fd284fcbf107322ef45f483af174a1e241d8881d20b632dc5598f57275e18e49174d4d843637641a7837d080601c40c38061218e5c143598d4d17ee1e4c204879b17e20e645fa93b917f62e944098bbd1fd62caa6ecc881274253326e2cdd9082f36bc20b8dc49bb33764827cd4901a610642fb876109a6400a6eccdd9228a54047e2c749243537668a285f69b8b1ac46d78d49043625ac1a88ac991025334537c4d30ed125ae6d7821b0d6235242f78ac8916700fc193896b1b5e22cc10d8a6f06a22b263b49673243525ae19392831a9220140698fb92846220a22bc8dd11be115c7844951a8c2463a48dd4d316ad241631f90b7237a336cb298fc48e6718fc56483b124ca034439993a68e2311a44a8465982ee2f7a2d4d3b9258e2ac4747836106be10acba495568813246c32c84088937305491a95308813192c8de864b28fa1e6448d8899081250fc827896b021a1d14789940328c256ca204c64b28fa1e6448d889908121b9424d8711252a4e3c2d447118dca192ca3e879912362264715909f227216943a0449b8c96246c95e44099236192c44f837d28fa1e6c3cc877d113210246098c03187230ec5ca8bf1175e0c1c021862909362f1c18580df08e22414388929110164aa4aa04711978e2fc40048ed11bb2493224dc91b1b3d1026325947d0f361e643be891b113210245fa8be917d6510c5f98b8b174a20342738a63008618a46a2897d235a1ad47a885b9177a1d04044938f08ba328a204c64b28fa1e6c3cc891b113e22642048bb317522e9c5d88b8516a6139c531897d1ea20e645d044098c9651f43cd877d123622642048c15182e48d4183849b120a55046d096e114fd126e24d8c1a8813192ca3e87990efa246c44c92d70812301c388849b18151c464068307120a55046d08a7f0e222efa204d2d70c9651f43cd87990efa246c44c92e1001237149488409101611c44f3918d14c625f48fe52e189ce4b5c325947d0f361e643be891b113253f49708da1061611c2970d18d1b422f2a8c6d18d16a54b5e325947d0f32246c44f8c05172e56441cc8bc8a55329fc542899328b204740db8a40a54f205cb5c529797f22f3c61f8bb7278a3ce294ac8e31e2656ca948c8df11ba115ca30525391ba590ca304ec983a200326e2c91b08aa3b2463188df1b8a0e9437594610dd20bbc92948718faa21c292cc7d5007947f68fe8c16a4a70cb4bb392cea457398490fced70b7d46e610e80d5236546ae419918fab8623828b5c6b5261545a6498864b1145455e32983a5285622847c087a118b13e5e2178f96a29f13d48a750218dc646aa715c6e71c553f2e1cb91b68643) (ReplayFast.packedGroup 6 0x4d8403996a90b6205b25c4c5ef0d02131431c8c0d173e010c61b862f189e1e3c2878d5f14a632cc1d5913881fb18e464f8c37181a2e7c3178bb92616186435a81b1254a3c9c2fa8681098a03f4627809f0f1e171c467908d277a2e2207ec6390c324c2c0d892a50bea136c79380fd1baa02d45dc8b9f17a20e1464f88030f26315444d8c4112665aa42ff9247066a4d826cfd1851e4d327e11a8c4f120b192c44c42358c963aec00c8d9f126a2fec4738841013e32b43a28c9f181a2ee43c78ea904260ca43b28769112a4bf41a580bb07d2060c26d80d10bde596c8658b9f1d5a0a3c021838b0402087411a8e75138a35fc70189fb20c210746c380d5023618a460e8fd12732241275dcd9f1082027c3a28ea90bfe2e8c8658895043644e43b484d301053aa6420810d013d38a606185f29b3f192c6d08c9f181a31046cf8bb90f1e36d47f28b9e9b6b30743148db49b3f210404f8cad1b3e472c420809f0e8a330c7564db5983a2f4406f84e72bdd32b64938dde87ff07441ff4c9f8f32402c498809f18931d1408684f297c31f2c3e785af0aad2dee90f885688a30f7c2298451001922d603885872e8921964989062813f027c355809f0c96000c04f864b237a32b4096d1c71581027e61b812d277a196c04f8c0d189e2ee43c781d5189231543ea8e3b14fe3a2c4328c411d2a471c5e8486583aa30346248c4f18aa1f543c78e3b14fe3a2c62088b51d2a30747b98bd0813f31246278c550faa4ef461b9127013d196e2a78ceb075624fa096cc37189e075415c8c4116f604b45dc846f224e303460e901d0f024ac2096cc41057230dc62781d50f06219460e901d025a4ac4606412d8cb62044675812d22592196627886517c220443cc84d91aea04b49114be197f631043c1823f0ca630dc606804d15722f447a6906d1d8a2cfc8e04b7b98820ae461b8c4f03aa2e7c64f8bb916f6366c6da8c0d0a3a2f826dacc4103aa313c15c8b9f193e2dec6cd8c4f00fe1474775959896f7075462782b9173e327c5dc8c2b186e3dbc35b8c0d0c9e01fc28e8c371dd62dea64fc46f224e303460e901d24dd322606e80d918f9125e49483ab0822129425681a5092e07725f0cbfb0f1e4ddc5788a8497bb11643774b7b973e189478f4b0b8c42593a578c38b00861e3c0e2862f0b8e380c68e8e1b023e42343e389df817638a21d2c3a51aa121161db8d508f7f2fcc6028c2f0f8e2e5a3dec41f16f507565f094ab1b6a202c644840903aa493448889df1ebe227420e87bd0f7e115c7848009089a590c8b583af1d511efe5f087bd101a07549268db5182a3e2c5f094ab191207549268db51222226c3278be12956322420487bd101a56749349009004e308c5cb880b03aa49344ef86b51b6a244444e8c9f1d7641647b78d070f7d1ef6a558be1191207549268db51222226c32994ab17c232240ea8db5249a244444d861f10163d7c20e89df0d6a2274ab78409193e2e543de916b263e01fc1cc83af0c362ebc37e92fb0c8627f470d809c8f7b2e540138c2106fa3d7c20e89df18d611341da8bc71e122ebc6099473212d07560ea8be1295632246da9363161507565f094ab1912102464f89031b6a20340ea87bd1aa24a1c1dc83a5280d07565f0880d1b6a075490d8b9683ab202ca558be1191249e48b58027101a308c2048c9f12063fb46da810703aa1f1c602864f15822f24063917d18291ef65f0880d172e52ac644802708123fb40ea8c9f0f7a45ac3e38c05120636d479f864f08de2b04a7147bda9562f846448db526c507565f094ab191236d49b18be1295632242048c9f004e2034527870d14b2257c5298eff14a22b445cb881712063fb46da916b201207544228af100123cfc7fe87bd16122f241be922117612bc65f08db5295632242048c9f004e3fb44068a5115a245ac4818af1252a3052578c327172e009c61186250d6e05fc124839908aa40d20eac02718462bc459a890311620fa479f83f507ee0c9c94a93d3182a2ec43128c71221a0752585d16b17c252ac6448409193e240c0138fed187230843ea9269172a2c2c0e28c130c4a1adca8a8715178e293c38689ab23e222c43358bdd07d204ec33252699b6a486e1d88d50961736d458583af1ae92c2e5f0880d175e486c8b58be10faa2034a558c890812327c48180271fda0e648be8bc71616002290dcdb51ae945f66da92949fdb327c7f68685101a30825f0d4ab189e009c61284091862202c6da8c4322fa3134342963d26c634945fa81c524362b0430f92c7182e1adc38a8a4f0e1a26ac334866b0f5204ec8f888b124d22f82963cdb51ee6486e6da94ab189e4d8c5fa880b188645f46268d25004e30942048c310d0a58f45e5921b17c2031c60b9295864e35d431c8883275e4a42063c6b7018d4a4631c8fc50bea1d641a8523581aa04ec05c521b97962fd4a7883ef1ffa27dc38689a528ba22c28bec4091222277cab78f8b00fe5a0c30d90730df937ee6fd8e74a0571e3c18187e11c7d36d6a5583f1243636d48b589112e6200e26dad21b0812202c1f889112ade277c6da86fd1b963d7c235807f1e2536d66e583f11016486c7af841d13be2444204877d08ae3c2400482cd089a45ac89387991d7636d47548b3915ea2dd4af1963d18862ecc6188bcb1f86010c31781c51e7253f411289dd13c2))) (q (q (ReplayFast.packedGroup 6 0x14c838823f209a5d4486a8e1716a143561cc80ac981b13bc4c9807500ee014403c804f00a641c404b8093012a42ac1298203043a08945a88325073233dc1a780d50176045460650a389a61a82265c4cb0be1409e1c3832516a123a647e8b7511ce23d447988e916b22da45be86a70ff64d4a47ec8fd121624245be8b591b662da2756c90711de3ab27fbc8f9121e3ab27ebc3e908225af45ac4f4986fa0e341a5841116b13bf63198c0c9bd74c443528efc9b3718b4318862316ba366c5a44db7898a45d26cdd38d16c134c65b4862f0c422d2496d8b609993132c2fa4c378c5630360688b4882ab1d140aa4bfb864a497a5f3d4cd010d228e07e93d887cb0a441f2489f8e8a58640908848891701cc94f8dea81fb227c07e864b1a621e6c07e420d913e192c07e89310f423324451409f913e03f43cd820d2c2e027c6649168841b03f444f8693041a192c81a8899013d083610682170915227e44f809f01fa04343a296e8929f0ee406891b724ca39342fa8e5325a9227e07e91d70c9e194c02580fd2e7e253c44f4b9f876a29263cd9220913f30dc3298b9f17f60714620864f181a366c31c861f1492200c5f38c2b203a498476f889e97cf2924401809f1bbe224c03f8f48949330dc3298b9f17f607142918c410c9e30346cd861f01fa31549098c2b149236dc04f893f1fae2f44a388fad17ce29447fb930f0d6a227a7ebc3252d0643dc7e688830106409c2fb4db798aa03f43d08db501fa1e84327865300960ebc66c8c370c3e366c6068523173e2fec0e28c41242630ac524863917a25734a388be7261e427c7eb8db6a10f5a9cb7250638dce0032830c7e9206941663e987db0eca1d1462250358e8a5c12815c9231d9e40d20a5c6e51246052c8155035924640249338837001940ae4918edd24ce0032805c91f106a458a63ecb3d15f231f2804c8df11ba1134a3050078e8a20b43e54fed8f2e496a7eecc2711fe307a7decc1f120630927a6cc171206304279fc8df2f0a20dc73c4f29985a240c61d4f1f876a3ef2762cbed218a2f0a75dc90311d63ab65c0840916d13aa61928e3500d2417a664c3af01f929265248c811992009c07e8db587464882664c69d1991367e0ac83e49493009c6408a490d3a3152640c0270242367c07e4a49804e32043a487451d5203f434f809f14164b7c34d86931532085c18b8f2909b2012c139823d011a0bcc2ef8a48990332040138db51d52027c96f9619042e5c12754c02727cd36d601388a501fa4f62640c8a5004e4f6401380fd25be1a7c6404d9f8f3604826ced38306a60184b824d1b8bde17a489c4cc9804e4f62659d455210e19f2380c63726f644842fa8b3f0092020c03984f50e01327e09087f78ec65d6440446a1882e4a0221bc4d9082e064e2fb8fc501a635246ce88c282df15343fb86a12ad105ae3c88891152e257c5458057152635fc0218e0302d6017402d8437119623340c98e9d05ba2a4c6bf80430f22016c103816f18f510de3c88891152635fc0218439084a10dc86a820702df26b45ad825303ce008a0b5c16b02de047a627c8bf19923a925f0c0c30be907ce00c874d17c102c63a29705196a313c013888303e602c488d85f5127e015444d4c578196220a627c6390e8a5c14b4c8cb50a9a313c10d821300e6053caeb4c4f8e8a5c14b4c8553004e3f5c16d8c568b3b19542ce4bb99d82507a266cc250d7630c20b6c7450f320eac922810d0eca1d8c10d84d7099a51bc988816d00e52cae5d28bbd17e2428c5954b8985b6023490e4b018f062ac45598e8b1dfe4e6c24689cc8bff1e64493900a81fb327c07e85ff013e25ae3a287990cb61fc442445ff81fa1e6432784d919d617fc91f8a0b0a663ca42ec8f5c91a303242f947018afe14aa07ecbb901fa1c044688b9f181a31043c48db5129f4314afd809e91a31c045cf8c9f186e303407e8c1d0c422ee45fd81c511a23154ac28c410f12484c6da8c2b073217fcafd809f0f26282c05690c704361d647e295d491a3200c04f8c9f189e01fc5fd8701173e303461b8bb90e8a2bc44f1899724811c06a248fe48a47148cac2464781a244e2291c8030a4503f6026864701f9048e091909a82db0324a5440fd977230345cf8043193e30dc317863901fa05b430c930b01aa1ad43808bfb038a07044c98a51113e1e4c560489f986e313c2918d1a8e034c2c31c861901f643041cf942b1252239c6ba8c55193e30dc6068c4f0b8e1df404f86b50c5e17ec5dc810d0e8a401c785871314a23c6484688d1098a1c047ee8769011a16b4a1c416d81fa2ee46068b9f0086327c61b862f09ba05b42628c4121361e2406a850f143226640e08bfb073e35d426d945e838307141c5811c82db03f45cf86390732227c4738325181a2ee462087891ee648ec3408b3f0bea13740218c9f186e18bc5c08b01168a1e4c95e896b0a7a313c04f88d118aa01cc2e3810d1856158428887691abe3c641098a5314fe48b47ea90790e3640ac30986bd0d7207046509429059a31ea07ec639173e30345dc8bd1070a03f426e8c41044a05b42fa8b3f1f8a253c3c9965c929f2ee462087890086327c61b862f189e027c2e3810d0a221da450c8203129d05b607e8d9f09b6134c07e84dd17722e7c5e883850c72327c2f78b8910061e4c62a889b126617fc62084fb2136) (ReplayFast.packedGroup 6 0xc8619280a0842b1dfc5b640a181a239b410a9324801f003c5bc8321204e0e1c1c6839116a22d645a485fd16c2028430f86270c4630dc5ae8b691bd63f2a050c5fd16c2003c5bc8321071a2d64050809501321db45b488f30d821c645298eff0bfe22145ba8859a38a2df23b6c00f16f20c841c886ad969222146c58b7c8bff028403a807700a201e4027805320e2003c5bc8787012e026440988568bfb003c5bc832107222d241c38b51204e0df411f8e351d5207bc7a4816e8643003c5bc85fd064205ba2fec0a100ea01dc0288079009e014c838800f16f21e1c5ba88f11026455453f8a7b1d16378402b88910c3e49543b986b50bfa137430a8b6086430c846868b688643028403a807700a201e4027805320e2003c5bc878711e60c846bf8a931122187c316841721750c86050800f16f223cc03a807700a201e4027805320e21e1c04b809304a642ac112820316a2092c5ac83211fae101c4fa8b5500ae10943948d1116ca41845b8432180ea01dc0288079009e014c83880970126003c5bc878704a608945a883252156080c05088f3012a0d2c1a8839701762d243188e071121092e192841127d502865c080a116ea092c127d37516f9092e007888516f1024619280908143003c5bc80a102df22145be40a197020c2c5c08b6901422d6448b800f16f2242403a807700a201e4027805320e21e1c04b809924ea10446cd8681117a57f43e98aac8143003c5bc8b69121201d403b805100f2013c02990710f0e025c049838d02de094c050832082df003c5bc838d00ea01dc0288079009e014c8388787013235fc27789fb14fe3f5c4ed87d3082e2302050c00f16f20e345b48909114a01d403b805100f2013c02990710f0e025c049809904a642ac1108203004626cc53880a11fae27ec77f885719de276a050cb69064a003c5bc838d121201d403b805100f2013c02990710f0e02643dc834b2ea20e5c4068b4916c618c4050400f82de2da497a800f16fa05bc5b489271d122d9403a807700a201e4027805320e2200c5ba84091702204c353824b0f06025c04c8b591fee2dec5b087330ed905be1258b5d001e2df44018b7500ea01dc0288079009e014c838824f16ca4dc484182b90d3a204c47b8b5928c62d5486f874502de4baa127c70704962d7403a807700a201e4027805320e2003c5be880316ea1e0c11f8097013217fc5a48f6f049e2d8431c851d16b23fdc1f98af10d022a144fe8f2710ae3f5c06989b903a917fe0268653102238847f2424f84962d740078b7d10062dd403a807700a201e4027805320e23dbc1c2838b16c22d445ac86391c41092e0078b7d10062dd411f824b16d2093c5c089110bfe243c3568b588bff003c5be824f170217fc40181d50e2f24446ef45ff801e2df41278b81122201d403b805100f2013c029907110062dd43c1915514fe3a2c74a8b510a1b193c6d0424f84962da403a807700a201e4027805320e2003c5be880316ea1e0c462881311ee455453d80570c9e44644b5961516c9092e00785ff16f9003e03a807700a201e4027805320e2092c5ba8783001e2d84127850d0cab1954421450d96ea22945b4850d16ca009c32d450d9d76025c04a80990d0a1adc55d87d30faa385c5b8424f801e2d841258b751d7601d403b805100f2013c02990710f06229411f809516ba093c5b48d312646484c9b8424f80ea01dc0288079009e014c83884e7012e024c04c84091702204c8aa8b7b14fe2d9478c967f098a1432007c24b16ea3aec03a807700a201e4027805320e21e0c04b8093001e13bc127840923962e045ac881322aa29ec02b873311962d2420e842b07162d449af8252849f003c27787171e32092c5ba8ebb00ea01dc0288079009e014c8388783114a08fc0498099049e2e04409915514f63f0402b8b5d1a6223248e68510849f2da41258b751d7601d403b805100f2013c02990710f06229411f8097013223149b8868510b234c4afe8a531dfe215c0ea824f18b1216600784ef1f821c5e03a807700a201e4027805320e2092c5ba8783012e024c1be839904a60c861128b50849f003c78c84ef04962dd475d807500ee014403c804f00a641c43c188a5047e025c04980991016075438b8a531dfe21643e9874506422d7469891750a2213143b8824f0ed10c8600784ef04962dd475d807500ee014403c804f00a641c43c18fc10f320df4190820321551c5e5b488c526e21a1475d88a5012e025404c871b0e2e1ad4472841d1a623e0442c8a8712be120c1be8cea9f031f4c70bc74509e534c65ae804d1a61003e1258b751d7601d403b805100f2013c02990710f06025c04a809913f2294453f8857101607544098b8126e2102437c8b6916b21a1438b86b511ca107497d848316920dfc0078b5098b31be45ac4c0d90262dea190cb75012e026442c88570fa642c40ea424b849629545ac424f8406093a125c23f08d6092c1be838b06fe2d245a88f8118b1092e756807500ee014403c804f00a641c411f824b2d7a54d41f483ef083a2d541938c0d16a210ac5c083210812246447088df1f4a529a606c3271c7a33e40f78237011a0bac228424b9d5a01d403b805100f2013c0299071012e024c4fc89f509de015c606877d0f122d743278aab1702385c560820316a208941254e1780ea01dc0288079009e)) (q (ReplayFast.packedGroup 6 0x3ee40698d4902dd085610a8269047a2d64127800f169a1e5c13b821d022a2d440408097012a0ecc5c085ff083a120c4fc8e8f1e6e25445aa43b384d208f45ac800f169a1e5c08a8b5100f201dc03a8053009e01441d989f52336015c3a290711a325d422ffc91f2ac6458a134c24f001e2d343cb89370636347c0b787fb19ae4e5211ec8e7049e003c5a6879704ee04545ac88f512022e045be87fb2ac609a4108823c849f2da435685ff16b223fc5c08885049d23fe13b821d022a2d4404083b318c227e22ffc5ff125a05ba2ffc5ff02dd23a60a88678900318dc6f345ff801e2d343cb87fb23523c940078b4d06362004b5542778bfe09dc473800f169a23f45ba86ad16d223fc5c088f511d22d6418d8d1e91ff09dc47e8b750d5a2da4185816e90b33a1c2f946ad921a23fc42c8b588bff003c5a6879704ee23f45ba427793b62da44d98b5d04ee18cc35645fd8baa0032209c6a522e509de03a807700a201e4027805320e2276c5b4811516a217fc5ba8a710bfa2e044a88b550826107420f827716b1104e4ed8b690bfe2dd42fe8b8113662d743c2808111222a5c4af953516b209dc8c884128bfb17fc5ba89b316ba1e1404c8093010222445498d5f0a222a5c4af8a8b1926015c08a8b5107662d6413b841d0bfa232a1d9c11516a2020404b80950856120a13bc9b313b62da40078b4d07660c6c02583a704ed29c603a807700a201e4027805320e217fc5ba800f0f2e2d322ffc9b316ba1e140408891152e257c5498eff14e22d844ed8b69012e02548aa85ff101620345c08b710dca052c4728ef516b129c64d98b5d010201e403b807500a6013c02885fb0c4e41c43c294a52be1299e326906a93b704545a8800f169a025404c89db039a22146838b7d1692086406889b893b726cc5ae862d0102003c5a68093012a2d844428b7d0432105c9c08b49137202ec7e280d3023e37346a4899516ea1da46af878b1b6d26e620b85f709b6134c809900292a3247c76c8f2d106625424d9c00f169a22145be879d0432136420b876712973f142fb48f18f3a08641a588811ac65332400c00f169a22145be84110f3a4e8c10c84d90e233f143b345ff8102025c04c878511222a4c4098f008bfb1dc41ae4315829a01ca119cb690d6e40c210ac7fb02dd045608a800f169a069e10c8fe8822b003c5a681d301022d2404a8093022a003c5a6897b0176047c7018a95132a357c0d38b6900f201dc03a8053009e02640288b5d20e21e146f78513110a24242628fc516fa33845ba41cd8d6e1b049b841a79692003c5a681a7039a074e1ca879d244107365a48b5d022a02040078b4d012601e403b807500a60254027805120e21e14b228a191332047c05d897a834f0454040809300f201dc03a8053012a013c04c80510c6a38ac0d386e32042185430b8b5d09ba035483887850a2241ec08e41a7822a02040078b4d01260254006932d0466116c20e93451a7a2e045ac80d511ea54d4907811c822b0c940078b4d072a020404980950c3e069c5a486310c6618ac5b48b5d16c238ac810800d1e3a4cb4119845b083a4d1469e8b8116b2035447a953513f2264c08a80bb0be645241a792bb0699069e192800f169a069c5b0862301422da20d3c61f001e2d341ca871116d2366c31681a68103003c5a6837d0bfa2da40408b59071e0e0c5a48b51039a187c311862d16c2069e0d38b5c839b07345ba808116b20e0c5a8837d001e2d343cb9220839b02045ac838316a20e3c5a485fd16d2243403c807700ea014c0278051039a074c5b08161083a41c43bf88130eda2acc46541d3839a02045ac838316a217f45b4890d06fa003c5a6809501321b0438c8a53149a1db402b878b1b262d745b887450bfd07360408b5907062d44192838f169217f45b4890d06fa003c5a6807900ee01d40298095009e02640288b8126e207345b086b70e32294478c8ad1049203541ba907108ba1dfcb2297811f6107360408b5907062d441c78259169102060408b75110a2df40e689171702074c5a8838911e22d220e9c00f169a086412541cd8822003c5a681cd062a39720e6c37d001e2d340e68b5107122d2420884a5095a074c1a9834b02560ca49e4826e83a7003c10c8b4c839b17f41be81cd08220c942528aed095907360408b75042a17f45b48909001e2d3404a8099039a074c5c0880116c2188c38c8a530edb3bfc3b69154900341b40078b4d0bfa074c5c08b6906fa20049a285b11d7120060798b4b094a317c82f8d3919ae2cbc06585b1198d074e2258e7111be317c2da94a71cc64d9a0e6c6b51ce22e0435d8d4316c902060078b4d010205bc49084111ada252a040c00f169a0df42fe808116920e245a8816f063635f4208892d1ad212b4224934c810302045a8888516fa03446be4081970217f45b489b3001e2d34040837d06aa2004988816f063624b46b484ad28ee074c0e685df165e299c9a74801970217f45b489b306aa003c5a6831b06fa22145be8411125a200425284ad2c1651dc0e6857f269e2cba4d9c00f1ec22d322fec5fd16a20e0c5ac8db302dd23c63b688f1001e2d340408b5d0f16025c04c885714f6015c641955116a917f60078b4d0bfa2d241c78b59064a221404386a516fa2014a83496b9246112c8a38ca28edb204c5b645ff8f3a4b222fec00f169a) (q (ReplayFast.packedGroup 6 0x232c1c5837f083a2c340b08b14847b025c592823d1652393431c8b0d04ee326c44a95e125be59ec0174277812e2c9431c8035006600dc6ba8ac106fa0eac58a8b1d08560d8c4f08e8f196e27e46f98b73166a093e7398008847b239c04b8b25006a00cc35d8639047a35d4560837d07562c5458e842b123508f601a80370efa1e4c59c88131db5045e04b9127164902661d78a48812f00cc01b81171652025c1278b4504ee08f4204860b165a2b44528809911ce244448c8b4116721a147498783164211bc5884099822e2ca4019803704ee08f43058a3d13ca26641278b4508122cb404b80990062226c30f836516221e0c3c48b3916425afc58681c126c62c721b2c89d06fa5cbc5874277967a08cc04b878716221e14590877f1672093c5a2809912261fec45d8217a17a085c6d7424f812e045c5948035006600dc365860b147232dc6f98b35049e2cf43bf878516722c843a287e91ded093e08b8b29006600dc365860b147232dc01a8df3166a025c3a2810d09e62c84b7487891621025e08b8b29006a00cc01b8097167a08f48d8860a847b1b2c35b80fd08122cb210ac4d9012a4a4a08bc117167a085459686232dde045c59e8215165a188c0138b45006e00cc3608609006a28e465b8df3166a1e1444f8b20846722145a04215822e2cf410a8b41046644ec59086272ddd08d64be860284671dfc1b28b38842b045c0e6c8851679045e0138b45013200d40188037022e192cb3f8693098a073459c881329662c3410a877914c634746e98b210c52143a10ac7811ba62c820e6c64b19e9045e0138b45013200d401b8b2d0d82045c51c8a3d15a232dc4f28a51156237cc59a81cd1672200c5a0821511da2c342398625083a08cc58a977f163a44140e280090e2a1a047874233804e2d1401a803322a6427c00442158ca60e9458a904719da2c720e6c035006e270208bc027168a2cb43608033006e182a04cc099167a1df401a80370f261e6459c81cd165a34d408b41cd81322cf43c98b390f361df401a8033006e102411a88130ef2298c4be92e316521b2c30541179642188481940998efa025e01a8033006e46cc3158b0d0c4e2c8430f84d918d902563a4874717c1024e0a780b8811f2fbc6188bad27e239d2040c77d0ec501e614c829102a605242a5807280ef24b44eb4075984a200c61340679e22306a029cc8312b62322028cc3518522fe45e78b9d2a2a306a027cbef1ed230c200fc00f003e00c44e6400f812e2d94040800f22762d72007c09716ca019c5bc80812cfe131496980bb0c9608f410a8b6100ea01dc0288079009e014c838800f169a024c04a809909ce18a42858a191332045c06f824e8103019c5bc809704662df49b8823d042a2d84047807500ee014403c804f00a641c40078b4d012a02645b481cd0c4a40c4b938081149a2dc402b8aa11016204c5ba885116b237fc2128b5116aa09a61968476812f08f41198b7d042a2d84047807500ee014403c804f00a641c40338b79001e2d3404a8099012e2da40e68d070d0a18945a88ee326122d7204bc06716f210245c08269001e2d3404b913f16e9025e0338b7908122e040078b4d075e025a134c06716f2003c5a6877d0f4209a2127d27b16a108f65a4823316fa08545b0808f00ea01dc0288079009e014c838806716f2003c5a68095047a093c5c084092d1e2da45ae86212425093e11e806716f2003c5a683b9012e2dd43d08d50812f01d403b805100f2013c029907100ce2de404b8781049d09a604b8b74849f33ac5ae423d80ce2de47268b648467019c5bc823316ca08f47268b48847b08545b0806716f208cc5b28e89124e2da40e6908316b24dc44018b75011e01d403b805100f2013c0299071001e2d343128dff20622d44529876d26121e045ae4233842a2d84047807500ee014403c804f00a641c40338b79001e2d3411e8b49049e2e04204891116d2382c3128b5d23f208ca127c23d1692019c5bc880316ea08545b0808f00ea01dc0288079009e014c838800f169a515c2378b5c847b019c5bc880316ea003c5a683b90ca608f45c080970efa228211ec06716f2194c0078b4d1222462a04bc21516c2023c03a807700a201e4027805320e2025c04c8c0c842b003c5a6806716f20ebc0338b79001e2d340b7c79b1ae9023e0338b79001e2d340478b7d10062dd47fb8b59076a05bc5c088f716d208545b0863f1a81085603a807700a201e4027805320e2019c5bc808f16fa200c5ba8ff716b205bc5c088f716d21054ba8800f169a4ea45ae908316ca239c3658b832d8a2d220b7c00f169a019c5bc808f16fa200c5ba8ff716b204561da89e8811f019c5bc800f169a3ab475d8b5916ea0ed43d0811516d223b40478b80822b019c5bc800f169a3ab45ac8ebb16ea1e841da91688103025404c81cd150611ca033c00f169a04540338b710e8a273c0404067842a2dd403a807700a201e4027805320e21dfc47e8277043a025c04c880d00ce3272040c00f169a2d7410c821516ea01d403b805100f2013c02990710efe045447e82770102466c3b48261098a05bca52917482df003c5a682191dfa376208ac00f169a04545ac83a7043222146ec934316f9045610a8b7511fa09dc10e811516a2020404b809502de2d5420f89cb1e6d05be11e880502dd08f60078b4d0432) (ReplayFast.packedGroup 6 0x3cbc474876116bb5144a5a4a298d6a1074443802727b2221450586770cfe1a4c030833525be24e49e8937b05860af47b687c3095252d22b2cc1b0c6a30d2012c5650049166e409859b11922ac45578e8b14d21dcc2ca8fe683670b1c16496190366134ca668a2906a106ce34985f72cfe3f140d94b5982b232ca042c1d501092d563a3874901852d3e06989b887c70cb41f1800c96971ff43b549a9aeb626a4339939715e74f8c0ac49a999865d6c4a58673a5be1a6c339840307b2434c041445384262d2a1f1c4532e0502160428c448307060c5a78b511ce600640c18b4f02ae0224193970283670484bac418382ae02249f18af325be575c4d481b3169a17dc5a885490aaa01cc14e818307c52d469f1965b0ddd2d36269965b272d2bce0ab8af309a60cccb2d90fb23412bce0ab9595004e055c04581b30cf22d343c98fdb29265d6c5794b4f82ae06ccaeb8b4f1ce643ea5a7c121169b022cbac85770e8e2bca5a5c1210ecd2d263a387491b3d0e8607983a125a12d165a79247052205649ea4b419242112c4714b3d8fba1f6c4b24b39986630649db86b7004e309a0a3c1c3037a051c4b249c7983e271c5f64b359026366483c4b319da2304a45ec7c7171d201e4958bfc8d5f36c43578daf19ae201c45e4b2f855a081a596c94512c92ca64b88964964b0dfc6574b21844a0dfc6454b1597522c545d58baf17662e14a2b8ba6963b300c6098c21172a037c3148ada9633089494e4b15976623ac5db4b11976e23b45d647e381be0e141b1400f801e31f20b5c00f0fc500c6018800f02d52c06018800f16012afe018800f157d2c3e018800f19112c36018800f24212bb6018800f17ad2b56018800f254d2526018800f12912b0e007803125d1167e00780310b3d09160078244957700c499a4aad8062003c78d4a838062003c6fa4a718062003c74e4a418062003c56a41658062003c0b246df80621b7a150c031001e0a8205bc00f016d0c260078308943300c40078ce2840f00c410343f9801e00c41fc4569801e00c42b449e98062003c64b48238062003c411413d801e00c409e419d806206724edc00f1aa92736018800f2205071e01881c6939700c4886494d806225324a2c03112892716018800f18f525d6018800f12e925c6007803112e1096e018800f04b501ee018800f00f5254e007895292db003c4b6405f801e017a4b4c00f12d127060078ca092cb003c4b249b3801e34aa4a0c00f18fd24be06f928a90cf219c496cbef191e2faa495cbe91bfe2e3248dc793122b282c86349018f12279a47fc3fb209523f641a8e7e913f21ec9a7831c90db08945db437786ee21b41b94851a53e46ea3fdd63d1766309431486cb1cf91db60d694a688bb33dc67c845d01fd1ab65e28bbd121e241c5e58803179d12564738495236a526a311d095176d064e49091950325182e1718ec28c13182420683648c13194406884372b8e13542fa45ff886e456a1b2c41522b504ce0ec94cd075217fc804813314820cfc1b24415a99a194420a45ff9b7e499c7024469895a0b0c18f4437a99a10560688cc886cb248c93384ad1c3e129a13bc6e320c509c610d8d1b0ed1064ea16800c822f5334b0e40978f1638ea01bca4f0e2500c60188b30806b2bc44e2403391be2374a018f08806300c408b8097164a00d401990731af21df41be944f14ca27941b08399162900c608b8097164a00c401b8b3d110a2d0420b843727022c8458687850c66513c5318d1d0a1e13140c942579b1a2c6c78442338dee3aaa0e6c3fb064e56b4ac48f08822f045c59e81cd04ae24bc1194257965a095c08b8b3d012e2c9431b8dd3082e08ca12bc25704ee045c59e8b210c5a40cc1b28a0e84af045c59e81cd167224b411940c98ece1dac44087490e8e282c0648350825708641d3831b0f2e491413c827107664e8ca8988f12792012c095825687670e9c3cb8219063609e49229311081e1ff4655876b0e8e4e0c26b80c3009509de0e68117167a1df43bf87850f0e2ce45908b1104320e9c47893110ffa3ea20e6c117167a07345a082770efa1dfc3c2878716722c846a78b1084ef2c7408b8b3d04ee2c541c18035006600dc561877684ef07345a08b1d022e2cf404b8b25006a00c42ff841516221e1c13b891307662ce213bc277022e07345a089410ff611a458c8417250511a608b8b45167a10545888787064a2c744738037084a5cac23b8b3484ef10545888097164a045c0e68b410bfe2c7448a892b168a09dc59c4415839a2d0458e8117167a239c10c9513080e2c642348b2d122a24ac5a28b391026532c20a4469812e2c940e68b410432544c2348b0d080e2c641f4897b0176045c2ff8b1d167a239c01880330c62046c4c98e0313f22a545118891168a244c7c4446992f60e542349753018517fe58e8b3d071e0e34586937f1621073608b81cc8a173f142fa4415806a00dc3bf941c84ef00d4018803710261e0c3bc823d999639d208bc117162200d401b823d1682200c488892900fe2ce45a28b1d1632204c3c18e9f117d08f608b8b11006a00c411e8b451232247459c8b1d0f0609dc586838b076739d44de836599ca513a13bc1170812025c5929693009a03c211ec1171622239c04b8b25006a00c401b823d165a24c449a8b39163a204c3c1877914ca32dc0898ab31cea))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c1b0814102860efc10f89488a37239c0698a0b26a2522c955864901a6282c7ff80d1173a3f149498ea7219630fc926875d0f3a1a9403082c327da2edc4cd8bcf254a089474a8d3714ca47a460d403d96d2136444380290cbe00f428d8b6d0d47034c7e286a300e52db628d88e709b217dc2fa86370c92194495593e929361acc77b931102f622043a38749069a02e41c98ff523c6040a28dc8e70e1e1364038851b0e8e1d247e287010bee17d4352857f0ca24aac9f4949b00921e542968fef1bad146e26c8ef72556192494f85f0807b22145b48c3f0e1e2edc3c384d90052197c29a803d00de01c45bc82130e02306c5b680d11f8a020c5ce88490f7618ac26e851b09a2432c5458c3513864e225b6c88500e21c3c26c865f16f2084c3808c1b187e2edc3c385f70bea1a04352861f0ca230d4b2f84d1151a2a2c4d589c30cd64e24124869702762db25bcc885187e1c3c5db878709b21da485e87450e923f149c192a90f2a493438085f706fa187c32486510d02224461a965f173a006c5b78bcf072637da01ecb6909b200a429a803d16f21da45bdc8811f8a0d425bcc885187e1c3c5db878709b2197c10d821300e61c040698b3f183617dc30f86490ca205ec61a965f09a22a2c4e1938904921a5c5b6c4dd01aa0c944f6c7bb017100f64428b690e1e2edc26c9247262200f43ca8ef7217a3f1495d85f68e1f08643ce90bc807b2da44428c3f1f1231349888bf9248e2f941f484d90a062bf4014853520522f3c5b88c47249a14ec29b8b7516da1c1c38789ed13f227dc4fd8e8b14d23bfc89894c1007a27a43d683c893db4c445fc8307071a491c1f484852c6233745bf470f860e0e344f589ed134a378477f89f711222d8c387848496eb108c0a090e926f12db60148b69110a311c29b85390a76493461f8f89189a2bf429a8b6d14fe29f474589a514d2572c64e91312982137410e89b313d21eec05183c90e9209ec1004b6da49a311c6268307187e00f45b687ad08424e6c1118e8b12f12dc63a296990ed12db66268c47249a14e429b8b6312e242225b4c535058f09f420b82c696cb10948644b618c3e105c2f885f309b6034c80992f096bb13d43dd4a298e8a1f224d0c5990b2a3512474c4dd0f75230e26d85888f87242475e862d1bb517960de8a188b0b09fc1408b0e8a3307141c792191bdd138e1ca8236858f4fcc26d851880530b1c014853509c6146620b85f10bee034c7e290c70ed2086c109834900e6020c46185890f7621bc28c87350b4a1792271c029058e105c8a244539a223082163c02904fb105c82740978ec217da049c8052b4100a644288870a6a30a40138093012e00a49a8914b14163cbc85b84d30ec20726a668cde8053221444380972bda2e7429a802901260b1c7538c0b0c66012cb0c8c470fa6009c9ec845311962ac45578ab3156e2b446f08a691dfe257c3d981c9189a1e2c2688def10aa0864090837d1f25072613d8885110e57b45ce82c71d4e302c31987072c32311c01393d91082282c3ff87fd01a63cbc85b91af09a61d842b28be5299a0d3c2718eb304fe09f41a8945106fa25c41f48bf912e6274c0e4847c88a7586462380270a6a114a04bc5350052024c16388852c32311c443802727b24f7c04b8453aab21ebc50587fd01a63cbc2698761299a3ee41a88be507d205e41e1867b134a1ad46ca4097910e009c9ec93df110a30d41639619188e1f4c4658ab1155e2acc55b8ad11bc229a477f895f0f6609ec04b8a0b0ffe1ff40698f2f235e17cc26c84d30ec22f9430f8c0b299a0d3c1a8945106fa0fa45fc897314462edc70a8b9c812f221c01393d927be221461a8c4d012e302c6e984d916fe4484090861f0bee306c9e886971f8a180c0e984530fee1374024939101050b1e4429619188e1f4c443802727b21a4c2c3869f25be30d49ef8a0b189a556490a8ab31dfe031404b8c0b09b2327a062c8811f8a1242049c029004e22144438093018a1a4c96f82c727a2086cb8281210e8e1d243b5867f2a6e512a062c677012700a444288870d6a0b1c2c287c304322edc04988e901a63f1406248e9910e009c9ec88850be617dc30f84d909b6134c6058073299a40448a58bf9119a0e34735409384260ce41a383430be617dc26c84db09a601cc0a780930312183c09487270cb91f0e81a97051352048444087470e923f14a87876b0cfa0d4466f814f0835161601486b5058e221c01393d9110a01b410d80c5206a22047e289a9211619f41a88be511a604ec1f489a0858f221c01393d9110a1a4c96f8c3527be086c4669705156230fc0908fc51bc242f46ce8c0b06fa18b43c288908053221c01393d9110a10742c282c70f8600a4a5a94bb07264044474869b25be086c9f648e9818a52fc81e40c58242431a014c9a9030603143a294eb005200323e1c41d0f8619dc96f821b2af63f14b8247c3883a52d4a5d83930cee4ab496f903d04e10b1e4428887004e4f642c288e9058d1616193832529750b1e01388852c32311c44393d91452282caac8c4d0fa6107492a8aaf14d21ecc13d82c70f8626a40308676858f221c01393d9110a58645148a0b296a52ec2c282c700e22cca163c809058e4fb22c2c5850ec24fb2514c06f01a63cbc2698761299a3ee45ae48e9910e009c9ec88850d6a28a4037869f01a6) (ReplayFast.packedGroup 6 0xd4461f8be507d25a8ca7e841f15fe2774747859505f626944fc83c502ca11fa003c88516d22edc01e8c0b0a6a3134003880b059e079c26d84d3299a063c30f8633173a499432380d11fd20ea494f8fb906a22f3c5fc82c917ca0fa415d83070f9a2c5c3d78c46831f221c5b4888503ce134ca6684db098a14d401e8c0b176e313400382cf0b3200a411680d101a63f14268818f060508b64428dd91f7251441a8837d17ca2fe41f4897316ea0c1c5498a971afe357c4af8ed326f22f3c2108fe912ea2e74673804321de08b43b88e7483cf14d45b48885007a302c5db8c4d000e0b3c3a781e712e613441be875d81a237620f3c887110a2da401e853518162edc6268007059e32a43a7802915262a2c54a8d7f1abe324c4e18e03031e37640f387558c9a17d20f3cb690e0e12c41be8885007a302c3a78599189a2edc0148b9d00860b742468b5b04a6079c63889c5135a008c152851ba53e17da258c8850aca17d2246cb69110a00f4605804306fa166442683070a2614446fb84b1004a0e4c5018bcf12e2433c901418f952a380c5498d5f1afe16646268bb718162bf405d80d101a60f4c5ce8fff01aa010c1c88c4705ba047c29b9559101a063c69b89c512ea306c5028ce701be3e6c426822c859f2214101821b04264a7ca598b9d0c66010c1c88def152635fc6af8b5b109a1232003cb69110a31345db803d181614d400382cf0406086c109929f29662e743198043072237bc5498d7f1abe2d6c427848d8a26144426284dd0bee10de3dd8082859f1f4c01e88871952136c443803d0fa632a426994cd059e51440698fc506071e9486342cf96d222145db8bf9110e00f43e98ca909a645945b48885189a0c1c1c6803d18162bf401487450e923f1462380a3187e3ee41a8853b0a721eb45f283e9162e2dd45e789b31fd21bd45ce81eb996e2a4c6f74007910a2da401e81eb188e1d1400382cf0ed2423c7ff929f15f50b3e4428c0b110e0b3c3fa87a502a90b3e44284d3299a136c5db807301a63764428945106fa306ca1286271cb229fa003cb69110a07ac6238c4d176e00f46058afd0a6a080c10d8213253e52cc5ce8633098613445498eff1abe509442a8853060616e42b1858d059e131426d84d321de4c440398083014612d40b18bfb000e087c5e742cf8bee034c7ff858900e507ae5b48885189a2edc383803d18162bf4014853b0a7214dc21b82030436084c94f94b3173a18cc26184d1151a2a4c5348eff0f66215424682cf03d6146c2f885f70aca02ec58783d28a37136c26980730146058c59644378f4e2da4442803d086e187c3ae4437886e2da4442803d18161d5459f851a8eab221426d84d3299a1d5442f8bcf1fd22e7431984d08eab2a4c3aa8eff00e65094069945090bf22145db838709a6533426d8c4d12e637bc3138b9d183603441a894351f720fa45fc9425282e2f923aacc4d151a2a4c5348eff0f66509442a827b2622217a21bc0290a761e9c01e888516d22bf4b8e894909b6134c3aa8073299a0a9416482bd06a202ec06885ed01060f4c5ce843703ca08045e7821d01ae130c4a289af004525263d38b692e3a221401e8c0b0e9e146c3aec6350c9a13445498cb72931146e4428b69007a302c3a78c4d086e146c5e7474f8c4e18cc60d937b1739146e4428b69176e0e1c01e8c0b12e62a4c65b941f187d10de4428bb718163fa45ce8633072225cc5498eff284a4fb4053c071219500f64428b69005214d426c803d0fa6146c0538649048e1df43ae87950f3a31b46268c3f01c249345db8b9d0092311c29c8537086e18ac2688a9300363bfc65b8bcf284a3afc9f684dd0dfd10de4428649048e1e745db875d09b231b45ce83910f2a0384b8e8c47249a30fc626874f0efa1c1c3e98503183617d48658b5d00e20af4a6680832486080410e86f514ba29947458a6913ca29fc3d9942510aa214c16783930b922f3c5158caf06c206644b840a78a3600f43e9888516d21364014865f186a029c123877d0eba1e543ce80e1249a311c4a495f301a210dc1a880610bf125265db8c3f189a2a4c5458eff196e015ca12941f193a45e45e7821d0121091e26c85f51f8a4a4a053cb69110a30d428d803d09b200a432f861f0c6e194460d965f014e091c0e98bb7129258c44ae878d189a17dc0698a0a92bb01243e984d909a22a4c5458a951dfe270c70d93890e3213742dc852d0f2a5094070924c929322145db8887064a0e4c8088fff1416311c626878d09a22a2c02b89c31b2609244ae93d8848f22145ce8c1b179e1a5c1c480df147a25f44cc89e5152a0d84448877d0bee02ec7e2811b0ece091c444c219176d029e014865f16d2221431b965f1836194430f8c350a3600f429a86810b0e17ac03086b302c605ec44493a317f640340534889910a2e7461a8bf92c62031c4f78bcf14a20c94568835127120924109819789ba03544f640a7910a2da45ce8c1b00524e8c5db8bfb179e1a5c06f8a35147a2b444be89ab133227945288a950cd60d7c8c183610e2622440cb82470b1a046c4e280a7225d146e01e888516d2136444380290cbe2224446851b0bee17d4340858700c218dc324865125564fa4a4d965f0d661fa49d1817b188e2edc6a5853b0a722f945fd83bf910a2e7460d8afd179e1a5c06f8a35147a26944d589e50cd6)) (q (ReplayFast.packedGroup 6 0x17d4911817b03022e74021818f0f7613e4308860d0db250b40da9016831f525c5db8bcf299a02e4a2880d5040642548a0416580de134ca66945101ef1d644414031806202ae26d84d3262201cca6697548063282c2fb86b30afe30fca588a771bae1eec30e80f729460032015c88516d22f3c00388872556223401e8c0b0a6a03440698fc5173a282c23c8bb7187e010c112968901061eec26984dd0ed24a3c10189f0800f2da4442803d1816221c00388e7111622340c78bb700562f3c05584db09a6059410f80bb01a2034c2f68083173a01cc0f280430062306c116914b2622083a018c88516d22e745e780df0062046a116c8591fa24742107c887110a084c9ec93510632282c10782cb188e0a3461f881517c9087e0b284d3299a136c5e78bb7181646ec60d821f2622456c5ce9591187d087e0b291bb2296522c4a8904082cb134ca6684db179e2edc60585ef0bd24a7c10d8fb928a22f948a58bf9187e4104a7e86e51ddd02ae0c7888d1116239c383803d110a2da4443853502ca02ac2b28c1b09624dec0b1935129164afc9528d36815700a45b48885253e086c8478c470a7214ec5e78bb7007a302c29a821f017603440558b9c80632644018898e843f17ec4438885253e086c8478c470d4a1a045db85f525723ee4326871d17ca0eec1df94510d9653349ec8dd70f7505964428b69031e2edc446888b16d21c1c0b28885179e00f460594b30bee2e7405d80ab8086037c08d920b1322263c10f80319926270c055402b800e222c473870716d2221401e8c0b110e0c94018935129160e4c4ce80910896035410e95e5094a1034988929f09b605940158c3e8063221c5b48325110a001c0c78bb7111600f429a822d04c20e4c808807309b600c2130c887110a2da400388e72296494c41a883304c10a3e0b185f6845b0c944738c0b00e201b410d87ff1fd24fb45ce914b187e010c11684c5051e5c5c15082cf10f659c42f785ed232d0b3e60585b90baa144c50789c3059239fc47186b5298d0b2622d86d485432e74405886305420ac631a8abc8543302c60d95d11202261c877428f8ffe0c947e2875124a62c6cb388fb504c35184918422d82c617dc2fa871d24a620cc918418f91ce2da4443818f064a0e54910879726a2522c8a394f6831f221c5b488850432222c383803d181600a429a8bcf01924a7c11694cd01422e74130802109b601cc5f380d317f20d448dd8fb907d2306c5f2818f2dba107c4ee8667219109864428887189a522c04383a709b63fec0b28c47187e037c5a98ec11a0908b644282190e0e302c3a387bb09a64ffc699876909ba00840b28b9d0c6a03847a88ec12931032610c88e700e203243a387bb09a61da401082c326a2522c46283a72bbe375c1589008819301b4038821911ce53345f380a12916012c3cb8a0b062e0844139920110ed001e3838b69110a00f460588870052001c10c80c909b6134c5f394cd17f202845ce804b0c660e3c4488a8d15262a2c4d28cb700ae324c4e182a10aca306c85b90cb045a25ec1a88fb92ce22f3c1f48be52202107c716821d078a035413986671a6e1e5ca9293d8845b0a945b4888517ce2fe4a66821915fa00a47e2808303ca08b45e782c904c20804aaf827b051e2f94623841f0a7614dc4f483ca84c308741308c3f2e2e429c926877485934924a6d9101043a586a150cb69110a2f9c5fc8b9d071e00f40258219031e02ec069808300e60794055822daa260e540f3c2312c3502ae2fd8b69110a00f46058b9d0c662bf40148bcf0d2e037c333918309be02ac4a68abe831f08644bd8fb9179e38bc5f240c996d2221400382190e0e00f46058c3f01921da44408fc5270602844bd84b106fa2e745e780df131503265b488850a6a001c0108c4d187e00f4605874f04321c1c014865f01c2311c29c80c902ca2d4c5318cb712fa2a4c448837d0eba22146058c3f1a0a035427385fb173a59047a892d9179e26746fb4165910a15942f840c9910a0084070924d188e313461f874f04321c1c2c3929f00c2031498382bd179e03240688b9d071237bc5498cb7193a572c10e84dd040210da064c885187e086457e93a309623ee45fc82a117c9008610c879702c61dac06480610bed001e5b48885007a302c29a80070042058c0b287ff0a35059638384b1110a1d3c5db85f70bea4a7c397872d0c9a086c26887691526220461f8cb72ce23b8448040318ffa1a94018416381a63f14505876904364a7c03980318bb61622010c88516d22edc01e8c0b098a059401080bb01a217b41e98b9d09a203545498d5f187e43bc69f95d08043001c0b2888716d2221426994cd09b61314420803d009a2edc3838c0b15fa00a40c78b9d09a2010c1c88a9315162a5454b8d7f1abe270c701895f211a43bc2b1858d0b9a28ac5168a31130200847dc945117ca2fe40b182a5138200c40df8c3f27b204746cb95d082c72bf442880731836058c638805f12e2108412a4021910a134c26d8bb71816080c10d821309862d6c428807301460b4460d8163004257ac4b8418f8c9a063c10d9324831f22145db8fe91f720d44a288bcf24722f941f48bf912e6107c5458a971926257c716921708fd05965b4888509a6533426d8bb70e0e00f4605861f111e18cc5ce92650c8e03441cb83a9253e2f3c5fc821b1f72) (ReplayFast.packedGroup 6 0x2b445588d2f2e5a202c0868a2887970e6419292451faa026c1ad422d845a30021dfcbfd0f12304a1adc399064a3f5406a86c10c0a2b445588473220a10740048cf9062308dc17583e686072e945d68ba7170a2ea43608dff175e2e842738399064a2bbcafd96fc841b2fa43c78bf483231df412381911132371a0c8c191041a371a166cc01175a1e3c618420d83220834151cc01175a08b63c48c2c841b02940c8822d09a653343be88a107622b04555820d113624cc26d837d11ce0a8c3a28fc50eb217cc7dc83510d0200247f583e9059e3a3c166959301aa426ca7d8ad916610b3e4f589f915460f0ca8d87ad11610a8e3be889b11ce24cc5558ac111420ec4a66820d06fa246c06985f3290e1a7c0bd8213017203541668ab10546555c6b28c2085471df4450837d15820ec41668ab11136239c15189e31c060b44167962719d22e92167c789044a2ffc1338be885471df456088a106fa330c15142cd93263a3c16682cf05a32e1c5df8bbd20de2e82167c36125825d22166d55706be2f1a151c0092b263d541518789178d099e5ab8e911b8508b63be8dc7043f17d459f8fc5122906463be8246814b1df40038c51187e02940018bb70f12091c60540b789b2161c2bf8267217900ae44d8931005502960038c51187e193c3298c0b00961e243c08bb7189a00f60c7973e80572aac63940298c9e091a003c88516d200f460580070f0a30fa003c88516d2087c5db8191017600a40038c35016e2e740528bcf007a302c316802b0712224454589c31fe6306c54a8e031926015c5498eff0096197c61f82cd01b608b2166cc3f173a30d41af83610232107410e963102563c34626917905f20c4453b8f7f245108b64428b69014a2f3c05b8b9d071200f46058007186a18b40158891152632dc5458c930542064457e853501ae08b40da85990ee50a867cc96b4845b22145b480a5179e02dc5ce80d7032200f46058007186a18b4015838911222a2c02b8a93196e357c57e80290a6a01ec53c81b50eee1dcc1ad89411ace14ec2598e65105506d626e81b4843f064405d8b69110a00f46058007186a18b401580a5179e02dc5ce838911222a2c6498a93196e35fc57e853500864ca406d80d7187e4a3c65784dd05a606d63dd8aad03ca020a0c8cb69110a001c61a80b7173a02945e7803d181600ac0c881b5045a2edc10f8c3e84c316542c68510845b221410c83a717f22dbc34085f709b6134c7dc94cd17ca0d4420f83e90a31087e5b48885007a302c0038c350c5a00ac0528bcf016e2e741c48891152a380c5458c93152632dc6af8d7f110e08fc0218225195e3a541dd92a109860d84129819905a612342358b2e836b06445b488850052001c61a80b7173a02945e7803d181618b4015838911222a2c4e18ff318362a5c4af8a951c36380c6498a93196e197c35a8661254630fc0da8bb7044a4a3c78a8360836b012c5ce8c35181608641d38bf92c62568c00887970a0e1ddc3b9821d101609cc17c9677090506465b48885016e2e740528bcf007a00ac6ec82030432188c2614131930625a205bc88516d202945e780d1016e0df41c388891bb102de5b48885007a302c0038c350c5a00ac4488a8b138600a432f80e7016e531a073c0d1244618ec9c084db09a644e435994cd075a521c0c0804d042603b409840b781a2221432f86b52cbe488c31d938109b6134c30b86b3299a03b41099486814b00ac5b48885007a302c0038c350c5a00a432f80b717f2029462680e701a2083c4bd965f239e2eda073cbf9186a18b45ce9631071e224454a8e1b0f8e198419140a596d22214014803d000e00ac05b8bf906aa302c61a862d15fa063c5db838d11222a4c5458a95152e35fc6af89c31c06386c4af81b5038e17ec1078b9d2c62010c0e0811f0176029407390ef0a26165428385630d6a3c240c88f07059a25fc4c1896912e2433c12a40e7898a12cc01285f714061a044c2939d01cd083e06883970c7644e20e3cc0b186a18b432f965f298d06d65b48885007a302c0038c350c5a00ac01480b717f2221c0c78bb7071a224454a8e1b1c062a2c4e180570cbe4f649518bd51512359c464841d0b3225c44bf8191072e0c9482f94c6832330d45ce963100863c1c418418f8f2e050e1ca9220816f221c1928885181630d4316865f08d60e4c808816509b602ac4bd8bfb1bb20fec1018be50bee1a0405b803127b24a8c0a18b9d2be6130c545821d00ae0dcc20e8d668287302c61f8a1d020e4dec60d94c7285e3b8c56c8a35105206444d590f1038d02de4438885064a0e4c80881650156136c2fb868117f60fec5f28dd9040625ec5db8355181630d4316865f189a3bec0c793d925461f0c75e839114a2293c5298a4d173a2b444d58eff00ae4dec335903f0d8a01ac60d8143016e09220c7c091043a130c5ce937b2cbe19d20b2cf5d27d902ae7e289968057001c5b4888711ce4aac9f4949b00560c941c98091202200c40688fc52ac20e6c11b821302ca4ff2018c32507264044505809112f62fec97e80ab262217dc2bf94b1046d00ae003888716d2526c955888d110a00f46058c350c5a00a432f8535005600c43a4821306525144037816580e23f3a018cbcf29364fa495588e7181600c460d965f187e04ac4368a1e80632f3c605803100de525c5db81650bee))) (q (q (ReplayFast.packedGroup 6 0x14d41638c51187a2fdc1c0816b00de1a942c38c33293609bc62282c104321dac3cb8c4b05873d0454087c68583001c5e68b9b17ee0e0429a82c718a230f40188bb50776089402182c111023f149c1834d04060fa412889bf137a1c3467288b10f523a52160c007187a14d44418cc3299a2f8c6d187ba84df001c0908c27187a14d43a290a70f921da410c8bb50f4a0894416826718a505ae0038bf701ee4dec5cd8bcd0d0214d41638c5102d631143a2967b253e01cc61980d304de08643b38fb90f2e2f8c62583ef0f7909be07b800702d63114b3d937b0a064a7c7e38c330e8a2e6c5fb86810a6a30f45da84bd1896330c3f48b7082d7001c5fb80f726f62e6c2818bcd0a6a05ac5da83bb04de058e31a929f0bea3f140b187a52eb109be0218007187a08943d383810d0214d41638c510242309c57c803118661acc03680d302f6061c6ec92fd2c5e080c5f1914107de035c541416b8f4e03dc29a82c7024208640b586b300da521c44087670ed21e5c966416b8432001c5e680f726f62e6c5fb838100961a0429a82c718a2008431a929f0192312c2fa87d51f8a1da403082c302d635841378be3043a107c8f8911306b905ae7e2833b110503de34080070a6a0b1c6288121187a00c426284d909b6134c2f485ef1a363024a66837d01ee521c7dc94b906a201cc3598be317ee0b04b1087450e921d44622882b179a0cd460c939f01aa03b47168b9b00960eec4f08273019232dc10e8c9d02d520ae0038745188a1d246048535058e0e5c4bd8b9b176a19cc5138c188ce7001c6288121184e30f401884e70c52463487789611896283c9ec891f19ca396c929433589ce107c23194fd1736165c5da40f789a6533407b4121800e30f429a80270242314c5b48c5110561a4c34f92df0d3630cc10d884f0ce619fc42c885f1416018406287f71f0a0cd242fc21b0062001c85e876b218e084460484d30bd254dc751939f18312166b0c9034909f009c6298813103a312c8308c448ce71ad45b4882b25be086c003802718a61a4c9eb869b0d3e048461e80310a6a23245588e8b0ee613743dd94cd0ce62134622884f048e17ac28c484f8a6a00c435a8007004e314c9eb88c915623a2c3b984dd0f762acc77f821b186631446048ea31e8230646258dcf0a0e282c18794b9127a5aaa415cb69000e009c6298121187a00c429a867d0cee04ec35a882b17c6543ca61861f0bee13642698c09299a2134622881d1c12306431a888327ae1d647bc835119be2abc1f48b6517ed21363a29619231120ae33b91a713521eb63a290a68ee33a5c3004255892e36c41618dae8263095409888308417082ca34475d864a3f2a3a7c3ad26f91b5607f924b0d8b020c2f945e7a77210242f346979106533419d8c6e8ceb03a405c4667a4d6305a311c5c724ee38ea2cacfc318623004a0a8b9317de2eb40218dfa841b180c38a419193d219aa0bbc76309a658820a6c1771d060532018cb690061029637e800d28d62382031c20d174900c63be8063028606440038bb50b2a001c0c88bb50efa091c32880490062034c7e28849141637446254031800e0644052877d048e19445cd8649186618dc59c8c190c3e136403183250bee1a0428c821b04264b7c61381970ec62db461e87450e8e1e0c6228c4b0c061c5438981c50b722fdc29683930062137457793d88c0729445278ad11356181491a866a832f1a040038c33064a14d4030858717f61acc5fb949502f6071438a8a5115a2180c0cb86048a3313642fb90bd00c20d42031c77d00c6165c28c85998ca2091a2cbc0d1075a08646ec4519800e0644604917b1769018e0038191179a2e6c0318bb50a3216568bd8c088a37184405c4519870a001c3be82470c6e192430f8c191672037c7348a3d13ca43941b040638efa086428c84d9048e1924387876711023f14031849125964b7ca4386b28a3306440038b9b0096001c0c88c09014a08645e6877d0a6a30f4b72878106fa0e9c6258bf709be141c7dc8be3083e118c60c8519292a03244284519800e2f346048c3d2dca0df41d38bf70432312c26f85071f722f8c20f8463183212cc619816b0d0246ea0b5c0072dca0e9c5fb82191896137c2838fb917c60fbc5e6841f06fa2be428c901508fe0be40df8273043a0d744ee870d134a47c41e1905913a21eb40b5451997c60e9c5fb837d179a27e44fb8e8f0e1a0bdc71691f1183203543e98635273e11e2259c00717ee312c26f85071f722f8c1f78bcd083e1c1c0e2862f09663ff44fc89f713fa3a3c38689a51c363cdc71691f107861c5411480db20b20aac3d6859700f6459a283c0d31f8a32aa26fc4db169512ce5fb9019115a009c83093d92af227fc6224191832212c654c83af08de0c0e524974085472a641da8ceb009622e4b53973e83231df40c8864f054634546e342a38322192c32780a506060f2c48382a28607064432780a5000e0c0c07e845b1b8d12361e9878f2aaa2ff21e9cb99182e30941e98bca88b7009c32789190796194c31c864b0c9e1df4b41845b175a2e145d48bab07a62e8222dc3bf045a10dc3c48b8d1ca20f4c5df4437972a30845e383d38d0a031a1e5cbe907a62e92181c1910ca618e4325864f0c3e14d418183cb17d20f4e3c48bf08797187c327864b0c72194c181877d077e08b436083cb1a42) (ReplayFast.packedGroup 6 0x840628bcd01ee3a9c6048c3d0432042c2fb8dd92376136c1be83a718323ee45fb833517c5042e0108007018a03dc7e2810b183218d4699962082173f140698219000e52cc5cd8bcd1d4e302461e803109ce037c3148f51236628e451e821d196e279408584db00e6134c0418be7299a080414682bb05ee0d2a085cfc501a6001c29a828f0ed23ffc0b58c4a81ef001c0628bcd004230f407b821904262ed4112810b18121364890833b0bed042e00380c5179a03dc10c8bb5187a0084112810b17360e141018af9006214d41608043188a4504128874501b6035c4de8ce519264a3c74a82a1101606d404b87c8821700c40038b7f24ca302430f863b18322ce450f40f7800e03145e68021187a03dc26c84db09a63024a66810b01a23764a288fb906fa2fdc5f18335223a3062085c007173603dc26994cd000e136460484db024214d41638c51203230cc0628bcd187a042c0b18c4b032e3f14441419786a251447dc83e917ee1ef45f14163800e30cc62888410a0e3764a28837d293612ca085c0f709a65334a9540f78242001c29a82c718a230cc0628bcd0042309c61e80310bee03440698fc517361da43b38a0b1ffe312c622880d01ee30247a08a7f1d16220c3b988e9299903de890879d18322ed45dc8ff2818b001c0908535058e008406280f701923fa45cd8c51203230cc1928c27187a136426d84d318123f1c9f68bf7293607147718c19132e5a24a958fc501f2050c2f983511f7202e40bc815f011247ac57140f782160084064c0ab0bed03160108535018a086408580c901ed042e3ac899681ef3a9c2fb828f1f8a447a064c0c50eae265a062c0211d4e001c6048997000e3fa45cd80210a6a0b1c3a28fc5270631142fb897b23760e4c2628bb5183219cc5fb40218a6a0b1c0038121184e30f401880f700420c940648fe9290e2e6c06c87070d4a4a7c0b2908f17ee311429d85390a6e042c60481631f8a03142fa897b2ce232a430f86350e5e1cb45da8841183221ec021867309ce202c01291ad140e28bc2e641638ed21d9c50593070f49042e00380210192048429a82c701ee0364324824701bb4af44cb40d99fd22e6c19294870d02309c619826f0d66161c3b4876b0e8e1d247e29383257a25ec1a883930c3e2fdca4d941b038a03643808c191672083206cc61f0e921d1c32e80f9017204ec1e7837b046e023425f93470d6a4cca064c02101ee14d4163800704360864109929f019202ac2fa80d9072e265c3a395f72c11036630f8c09186608645da821304360c941aa8681187a2e6c32e89970e8e1d5c3a980f901723f540bd839300e62fdc2bf84bd189622d449e80d9097e0b249a38e0d06f6235491b40d9811a20cca6840c9804202ac10d929f000e086410980f70e022ce460c850318662ed401083250d0214d41638c510242309c61e8af9006217d430f865113422e6c024819716da0324110822301b2092451a8ad10e1a294478387130e2a158c0e281bb17ee25c45fd8a2b12ca0fa42e587e1116103660038c3d006226840908c2715f214d406e80d9161e276c29d8d45188a202c51440c9800e17d43288b9b0c3e080c0908c27187a00c429a80c901aa058c64884dd0f76180c05c87150276042c084866b04a2044c5224163806214d451a8a39135632dc3358777027613744f640c9800e04846138c3d006214d412491b314722b4426e8cb714a21dd4389880b0b7214b43a987950f921322010c0f70a6a0b1c0038121184e30f45e68021181203245da822502c6086c109929f0e0230cc60c833b0bea19445cd838529ad0cee0038c19006214d4068808317362c9c3dd80df09ba46ca0b1c007187a03245da8225184e00c429a816301a2034c7e28b9b0ed20e143e98fff141631142648c4b0a7614e44068a5d14ca29a44f287b306c232bc16c80db01be035c0078c1903ca2d740414163800e14d40b187690ece01841a894cd0a8217d20b1c68118a222043a285f506a21464622861f0c6e194432483e900c21e5460c8b9b16722db462591a30faa22c2064c79d0e1e08643b3806116f500860038bcd01ee14d41638121184e30f428180c90bf6139c0b18bb50b2e08645cd8f51147232dc010865d167e1acc2c3850b0ed109be03892ae8043001c29a8021253e312cab3816b96a631120b1c4e72b224a3c5cd8a6301a225f49308755186503262818007179a03dc29a82c7024230f457c803118324dec5cd816b01922ed41c282250086058c3a2826f0406450412880db01ae26f46728c93251e3a54150880b155a1f4413d897684df1d143b490910ecd058e29a80f70a06058c003937b17362ed402182c70242309c61e8af90062311429c82c104060cec44087690b0e1acc0c0826e8677080c112838508d6521c35985870afe1da46548fc5270621041a88499093a21ec4058e9514ca044c4f2825306c23e4415680db040d0b060218225070a00c48a0825101b6035c4df89bd19ca324c9478e9505421ebc0f68aac84df2cfc0699311000e311429a82c7187a00c41a894b911021eec3b4876709ba1834b8e885b10d621a446e84a918a64fa420e972a8193001c5e68c3d006214d410c8f61074e04ac5f18dd901a63f142f587691ffe161c622880917ce1acc3dd8dbf01921374a708c5282d7001c07b8c1926f62e6c2818bcd0d02)) (q (ReplayFast.packedGroup 6 0x2ebc5c28b690bce00c429a863902da2eb420480fd02ee10ac5d895dd2e562ac426e8e8f0c320354960416d8a6a171c0e2862f02da1f1c08587190d0238c45d5416d94a6296477f895f1e823ff41278bb082133c9c91d80bb2a52426a029c02107564bd4012800506aa12fc5b480310a6a33ac025973f176e2e9c5d98bad1206171c02986391aea510495e80fd02ee330c5d880090faa3d4a029cbb3174e2ebc5c28ba909ce4c8c7a880fd1472247477f8cb702123d0452b40258042295400284bf16d2008401280298f262414014804b007a2e145db8baf174a2ea45d68ba7120e37fc0e2862501fa484c0138baa804b008431c8005097e24143c995b71aea03f4291837d0c720d547b38697170a2ebc5d28bad11021d14948842b038a2ec41f489fe800b0d5425f8b69004208fc029800514aa1e4c014922f0c7235d410f86970eb222047e292911a9a3c9a002c053097e2da401080310a6a00140128b9d17f230fc1c2822502da306c06f959106c2302c4f0864f196e3a54a20952c82db0d5431c86f902ed00960028053047e0d5425f80210a6a00943a2810d09e648bc661863926965a6434b80d31bb1009600280210a6a05b401241778e8a04343e488832a923f6c6f485b30c3105b631c8745021a5a249a58cc300da4a6a012c025000a12fc010853502ee30ec5ca8c130e8a05b497a8c03185a330c4268c211fe61a1476f8b2282ef00940028021006214d40848935123a03f43a2810d0f92202c7ec8cc302ee2c640ccc0eb2039042654f83ab0e8a043466196991bb217b43b44025800a12fc5b4802111ce179c0848025120623ac07e84090df230b45c98c110a9e5644600410980422da42f388e7097e00c45ce8c3f044a2a7c30f86390c9e574483a8c1a800b12fc5b480210062075400288e70bce04245ce8c3f070a089474a8a6513ca0d8406f8d81183504262f388e7004a240c4758aa701fa10246168b93070a2a7c19a8639083a52ba012c5e711ce58f461d854f153e4bd460386392b223d32002c02103aa014c25f823f06aa00c40128e9514c625f40028bf525ea0eac1638c3123fa18e46c2802f26ae03f2002c031004207540128e9514ca27941128053097e2da40028b9d17f20e141b080d501be306c31c8cdb0d6a51049fa4005806200840ea80251d2a3a2c53f8053097e00145c58b9725ea0b1c68140058062075474a8e8b14fe443c53289e5044a001c1c28caf06c200140cc823d17e61f54aa0885305fa158c2c68971135e28ac0848964847b089401881d51d2a29944f2838506c2037c06a8a631c3608f445487d5182a4bd466d82c7185e1ad483c8c04847b00c40ea8e9514ca27941c28caf044a0d840cc8007000a3a2c53f910f10a621542b1858d05fa25c44d78a2b12ca042497a82c7142504262c68563044a00c474a8a6513ca0e141b080df000e001406a811314c6386c52e8a690f6607a41608251022204242e4823d058e1ad466d8bfc847b1a3c38a41e983d2008a012c02103aa014c25f8b69006230fc5f88c3918762e543ea92f5058e30b460185c7008618bc71d8a7f1e322b44288851304c212d40128a031412286c2638ff323d9014e25f8b69004200c4235823d00a6179c0ea82b3187e30e461d8b950faa398453d8a8500ae386c1678d5901f90b3e61d8027081230841638c2d2c8e300a159c03116d208f4029802108d6179c0ea84bf06aa3e9c1128e9514c629944be89e51e7232bc1b08dc3001210a421380d501fa102416382b323fa0c9c31c939f11050ace74a8e8b14fe2994089822506aa3e9c1838e751cc2333442b85670566163400f82cf1df6302a167ce8b14fe29944af954122c22e5a163c7990051014e0108b69097e0d5411f846b047a3e9c48287930052014c31c90731aea00ac555821f0d2e239c07e84db0eb2426c4408fc5252210ac7dc80d51e4e0fa4004835f0d023a3c167405380422da425f8355047e11ac3c98029120a08f47d3803108e2014c3a38749058e03f4291842b0a16370c6f68e8f21662ac42398d8f1825142e1aa822521e62e546ff8c12858f11ac11f82c72ada141c4198bdd19a5141e48c8cd1258a169c9a042c79232009c1aa8fa708d608fc004861b083e334c84b808913c24b1465b880b1d2a0a3cad291d3086d014e010823f08d61e4c01489050a6a330c02989191aee1eecb104053804203f4215846b0a4608fc5b48355097e11c411e8fa70012425c1f789dd13c23a3c4d28cb715620f0c52b87af00a508f6010823d0e8a04343c98176847b00842358b690bce12fc1aa8fa7006214d43a2810d0f9213cc3e7880b058e2e7461f8c4d1816089474a804304790b1e13d846b047e0d546618009058e0c1c1f78b16897f578c01044b38592235c46c85b68933189469044659fb6119219dc96d14e61f9219accb9283d0bde5ff86b718010956355825519e10b1e61d8bcb17664f149ed42559252409412a42a1ac7a301c31793c6851f542c608426788122d7c4888803014a3b2cab742179cee336a106c91719e235243588daa832f1e743588196836b1e748928801032f352410b416b81a236bc45b874e82c70fb409f90e908fd042e2e3949081ef204c91540c5844a099a010c0f70042001c61e80c5179a52cc5cd8ea71812042c5da9591183246ec31a8d3302433f14b10410b800e) (q (ReplayFast.packedGroup 6 0xb9c61480750a9e2ffc3c7803917da23e427388130d2e002467d94632e56307c6568c228d63351c5e1469785ce00fc61442e79786351c5e1949d042e153c6d096490c96307a10bc2170f260b9c8398c0e85cf00e45f68217100630a417386b10812307c34b8b9128e214dc5e146b1801255b48d588dc8d2f085c3c986738ca62aaa10bc21703aa30941738409183e00e45f688e1083a3084af18b910d2e42843398bff17865cbc5d5877125f51a5e2048c1f00722fb4af18b9105ce2384610841d184a303c34b8bc30d621b0eb988baa8d630e0497d8adf13e91a5e61095e317220b9c470841d184a102460f803917da5cbc5d592fb13f23c647ef8305858e2ffa173cc210d6a102418286970f261ac48508f090dee20d4b6682e71e751ac63c98aab1786153c5ff86b1275a2eaa358cc0f0c3e08943c48a1e8d2f2f0c10b8c210812307c01c8bed184a075433994af083a5cc45d5837f0f062b7c55c89f517fe4becade4673842e07546128409183e00e45f690a117fe1e0455c912717550c1635a83048a1b115446f85b52dae4c540d881ad1e090c1629b972f1756085c2048c1f00722fb461281d5121e0c14850903717fe2e442e38601038a18bc5484305ae5e2eac01c8bed184a0c1c61087830812307c487821703aa303c41e850d17fd085e20480390e8a043410b8f23054219cca5388db0362361a150cc631a160a8210bc10d0e8a2f0c182803310723c2410b4305981e102460f803917da377c614890718420c1468588dd11c2309441b80a508b200241f7947120522e44b628baa860b04346108c0f0812307c01c8bed1bbe30a448387450d6a19cc405882d184a153c5ff86210f02139c2e3883d191a0c1c1828a4d141e1a34936467391be2f4c3e4403991722eac3398409183e153c5ff8c210f121a5c01c8745021a1be4607862109ce0fc45e182250d624c643e485ad0df91ac635a880b14c10fc637c8ecf0812112c79f40399842153c5ff86730812307c2358c2300722f0c76290c10c1e0fc234bcc210a9e2ffc3398409183e11acb198c2300722f0c7628e7121820fc66128c2912061f5476a8639181d00e6611854f17fe22e45d58c210f1219cc2048c1f044a4d8c52a803907e2309461493fb0ee91a3e6118c1f184a3ef40ea878f0faa38ea339c67314aa3092339cc2111722eac2a78bff204a2e441d58a9f25ea35e430f8c1f181e40742738f171fbd188e21a887c8c1f1024401844b1ce243047af94af1e12183c17994268c1b171c30642a19dda237415088e08c1b37c48914603864e1b5a2e6c08d01121bf22e5c8131c4d16a639a8737264d1696b1584db010d16361c28cae8acf26ac51a4195832a2b0a2b1c1c50716070499b811e8a83192429cc795048d14de48c949c8a332e4435b8b928a171f544818622898f131c61d447b88f6279a263cc2d184230e479486850d6e12fe3ea8622896b57d44fc44b3977e2e345fe8c0128e22fa224cd24b0105119661f8c2d172a2ebca078bf084cb200c1cc824b1252125c1328da886ef24a4812423d893234843108b8c82ef05dc793421f918a03542d486b52cc905de885909a826b2e2c5c98b87172a03145c8410f8c5e42345078d5f00ae294c087917880630e6410d9247069500868fc8b22800f23b43608ad9026a287a002c4bf047a012c0028b69004200c40038b87179e2f1c5df973f02ee241452a8bc51f862ef4356862f038a087c01395b7178618e49098bc0843f241452a86ad177a2f143c980fd06ee2f0431c8d75043e1a5c26d875911021d147e2929117923ee41f48feb13fd0dde56c8ea3242610747f5881d1786427c5e44177800a001c25f823d009600845b48bcf2e7e2e845df8bc7170e14d45e582c101fa23ac0bb8bc10c524c8c773931b178a1ad43618bc282ef00140038bc71796008425f8b8716d22f3c11e8bbf00965cfc5d082c101fa204c47580310a6a18e40bb8bc90a420d6c9d98e61237a2ef21adca7f14f63a2c02b91f48583009c2048bc3178a3dbc3428bc107e618e4a208bbc800f392400342a188ca20dc16440dd865e0dda056d7671b0d001e010839900422924ba980cb18ae3f54a7680070eb250da003c4bf004208f415980cb1faa026ca7680d518ae1d1427e80dd0c96187c5b48031000e14d42fb868106ce02b418692b92d06061c96f807311ce15fc1ad80fd203a0b0425a82a1096630fa25ad0b51822382461644b3800e08f401084bf0566037462b874501963f5406a94ed0bee1a0495c92df06ce5a0c473853516d213f404d80ad061a061c039857f06b603f416083e90c3e00c41508c39182630841248adb146a1ea4a4142c18c3e2ff45258adb1ca10a86b4188e71faa026c06a864b0c3e0b04150435b923a12cc95d8373059f0f9c175970285430754325861f01fa40748548b3505410b06b4188e72efe246407e901d0582363c6cc91fa8583139c1ad8aef17e5037606e88a0856718e41cc927b04c35d4c127c0cb01f23f5211ec2c7004105b6041922d2495014e26c852f0a6616946d29292804b406c84d4005800a0d5425f8b6900420b1c02594f3004200945b480530bce00141aa84bf00965cfc5c28baf1f862e945d38bb302da2ea47d6846314a210ac07e802708122eac5858bac82db00140128355004212fc025973f17662e9c0298ba51f86) (ReplayFast.packedGroup 6 0x592c44d845b0e6a00241f78aff05f24c1479d445b92b624b480e8577110e131c39a880b044a3ce44f08cb708b61dd23b6c75712b61d542bb8199125a131c01380fd0856226c9e78d1115623a2c82d864f0f1257fa3abc1992d051d5679980a58332029472a8576814b1cd449680a500120fbc0cc84c7114a355cb41895b2052072a39acc2d0542304a2bbcbad05422ea2161c0051a0102c6b0c80b0814b066449686b5014a226c16186c12aee43d454785e90aed0b0e052802701fa226c32795ff279a131c16187352d06256a39ac89b054242fc407842b11962ad472a8af117510b0e052802701fa226c32795ff18224f3407e84c7279e1e04273918d2e562eb4215972f12b5029635a901d11c22374631841d08b2256c05288370d820b0c6088c2d113a226c1be864f0ca630042318518858700d433382a10d0a304c44d854f217e0b0c5fe46c1985e3054150c6c10d6e03f4013803483331ad40cc82a1203a03f436087930cce1cd43e987d5182a03ac1eec3dd08ed1cd633380fd0d82304c409866701fa1b043be892d098e229432d879b17fa1b5c5d48a8515e21cb6af18b8e85431e4c1504473808637042398562854324b40cc872d004e00d434286b70d6a199c3cd82a08a4b4acc8f842a1801223143be88a5175214941508dcb10e23052396c027006a1adc35a8c1311c22374631845910162f0405288330cce1cb43cc8bfc8e5b1df455c879b1751066649681990f261cb2398c8e111ba116441980a48e5f060cabb90f5105e1fbc14895a707ba1f346cf90d12d811cb6608877d114a1ad46188c2d0e5a407432d879b18022eb48c68c2f08ee04341ee472d982230c4616877d098e1ad447088dd18c6116440580a5106e30bc3ea870d0f4630041b6c00506d91c366168c31175a296ca2941998d6a06646168c11004e1ad43c98c31000a0b1caf1879b180214645d6836d2b2230bc150895a898f229438684c7125a34944838c110f26474c48388a52b0a009c4738e551aae5a0c5d6964d0d5a564416382f6898f1c3445284c7277a03f4476872d1822239c61688450fd63da45128b9318022c44ac8895a8e5b1c3426388a52b35131e3869363098e1c343c98f4c898f239c35a88e10e1a009c01a86b70d6a58cc473844b12b64a1c08a854f14aa2a7c28c8bad18020754166861f2b22131a386c88516711b5e9318e3b174d1b0e1d491c2899b41fc26688132c511ac694484fb0b661f2234bc4f91ec51a3e26c80951ded188e4438b2701a2187c62e85f488e726244ba43ffa83e30820e6c3ab123a10246a595ad039a1db493c43b9aafa3ff21c0d4010baa176c1ff800c86c718e4a3c417782ee48ea182c3b91aa109d631c923b167e1aca03ac3ab1f821e6c884804b210d00e681f8ed722a100d601a8e7304e900d601c803517da24d460f89331252247432d8c2900ea5924610879b17561df45ff80fd11ce308c1ad868e84eb00e401a8bed1266247403a88932bc62e4495e80fd0f363094473800904ea09e64cb8bc284eb2eac1c2862280eb00e401a8bed125224cc48e89350cb6307c61480750c72592203ac03517da0eac4504035860a140caf1804b006a0ebc524973e806b00e403a80fd123230946108409183e578c5c88bab04ea225401a95e7178500d61c58043060e1e04112803504a509d6af18b911756010c01c807501fa24646128c210f02102460f8911185209d45e19591044a303c9619295001109d686a8203006a3a920cec7450f3604343b184d3023b0ccc44140e39016038a03ad5e309622eac03a8c290072239c5728b91071604744988c25060e30843c1881304f2206c46588c904ea35fc27789fb14fe4584bb78857221e1f7c4e0819c84eb2e442588bab007211ac024811d06c62ffc0218931184a308440988e704f2232c20e838b04ea1e0c9af8e7486c71e6432784d90e6109e601c88e708d601d42588bab17220e2c08e8931184a09d461088130f060c1c6148ae515622acc55b84ef1d163bfc4af91312ede443c8b087df12da26d401c8931184a008c1cc8ea518ea2ffa13acbc3241221f208ecb91184211ac01c8075118a24fc3c98c1f038a12c45d5838b185204745e19209138e303c31c8d7504ea2204a66833923b109d62588bab044a0e2c13a8e8f1d160d8c06a84770c32308c26e8df284eb00e44738ab11a221b0a08ecc2117562314443839915820c946ba92451faa187c7288c0f203a035402184e7023a354c4c7421784321e6c1d7827504f20b948f98e3d2dc501d6235803911ce249c60f807f19f60e04607847315623a2c10b879b075e086403a96af11e101d63cd82192d76308c607888700ea2ffc5a98c20842f00e4473846b00fe33ec4938c1f0702303c2398ab712be0024443807517564bec5c8969317fe085ca31438180fe002401c8927110e01d4473912717560b9c5ff821728c6307a173c41721fd085e44390e300e900e601c821701fa0b9c1c097310d2d0e0661086b117220b9c10b803918520e046128793113a0ebc5d586d7181e271cac8886517fd1b5e1c08eb118491b0e23b8c228703085c07e803917da30a44778c2105ce1ac45c883810856204c4658ab11d1e32bc36146b1a15e5b1417383551fc91a5e5f68bab06fe221c03a88f90c4601fc00442e79842085c07e86b1181e2f0cb978bab110e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fca638789147232dc18284712dae4bb428343058ce6042217bc7930211070602181c085bf042448c82df05ee202c4198835001a3c24470923108b20024182877d0f424a5a182c109123241ca17bc10912321024668919511be528478442df94aa0426af182df176e10245ce82f717f258c41c58409186a302c3178c4d0f1e3bec0138035187e12f47b786811836042491d8995098a54ba17bcb9d189a0b7c5db8c0b081230d40138035123a0eac61f8f6f1af2306a16fc027224e306c204965f186a302c3cd8305173a18bc08a94c715a22944b988409186a009c01a88e712322c2c62642cd8b9a23920ccc08908b25c0a04bc74709721d8a02dc3291d5d00a60118a550052008c45286b500b6407432d80a5017e051403094cd09a63cbcbac975f166501860a280bf0756029445092451bba431c03080830bd617b4bac975f1ef619ec9fc808b09fd01861d594a9069e018404b4145875622047e294a9270610343ac95d4817f0c9c1fd8cc31f8a52a2052c0eb1f7e1d4c661405b804651049b1864f0efa00b601486c10cc21f540ea84c7000a1ec45358a691d1629f41478853054256aa014c0230d6a58cc80e961910b21d141ee8cb52c41008e0148035005a1a144529257004629fc4fc892d096215dc052901d1232198418384c70d6a578c02d8519115a0b1c1c5847d059a10747bf8e6080b712c42bb892d0052229401692572bc614641c580350d0a2ba436486cd0d161a2401189f9014a407448c8661060e131c3ea87e1115e1b044b2847d0e8a25c421086c6805b008c528892d014a00a480e89190cc200b41508666805b24b42638023154600a401a8a7f148627e42588577014a407448c8661060e2ba4608802d058e0bdc16680052bc619b428c813b07164584314805b116247c473083e90012075419391a500bb1d146b8405b805200d436486cd004627e449684b10aee029480e89190cc20c1c26387e11156254c4b2847d090a267c4b882df0e6a10840a2847a805b1f7c16382f70b861b4a011c0a50052407448c8661096215dc01a892d0d6a3a3c01186b70d9a2ba439a846d15aa202c472841d005a0fbc1fa83f7033200244e0895b21e615843f197090a3100b60528029203a2464330892d096215dc01a86590d6a11b440588e5083a198c3a2810d0f9214d401186c90d9a1cd440b8971134e2b5435b8ae9098e016c016805d017e27dc53895e30a3102fe4d5866d027e1b1a016c05b060e270405f87df0059016e183805b0fc200b405f46638052407432c874509621ad4086846d10161f2c13d88e5083a00d401186c90d9a029448c86610e6a205c4b889a715aa1adc574892d0aee0c1c26386630d121a2c4e083f5017e27dc4d283c70d8f330c00440bf88fa12041c580be88db00a480e80a51232198425885770e5e00a401a80230d6e3a2c163950a80471db40528029203a246433084b10eaa2d9c609880b006a304435c86bd114a495c74584ef125a15dc18384c70d8e0fd40cc846d12b608947be8427049a008c4d689c48d8f0c1c3638b090e591db632c8029203a1d5441c8837001a029448c86610962304c46b88a524ae30447478577125a131c592895b03be06645c786c720b91d560528029203a2464330892d096215dc45292570d6a239420e8c110d8e4bec39646c793fa386c333c2c72bc622f45fe4659814a00a480e89190cb219863338c308cb300a401a86590d0a1984263892d014a00a480e8919096215dc0ea86c10faa1b1a397c7830e691b1e3d882c714d20b3453e8e608cb31b043ea892d096215dc18380a50052407448c81d5098e00143d88a6d14d20b1caf18aa514fa22c4aa08199091a0b3222dc17917bd0f6e3a2810d0ec906661f483ef061a002422a86650cb2361a014c199014a2294013893f0f420c1411f83db0052256a0ccc19900120f6c4ad8027125a03f421283ef014a229449f84c70d6a15dc1bf80eb279e39341128f391bda277474789a513f23d6409d845b103a546a22dc6b52bae1fbc0aa43db87b657ec36043db87b615dc496802701fa06640048425098e1ad407593cf074a20746888ab11d160e641928ceb248a57fc7ea922d0f122404925972b22624e6c5708c1101461b1c55643db814a2294013893f0f4236d20ccc027014a229449f86b50306066422d8f0b07b621841d2872f0eaa395cbb181fb0b5e19fc3abc74702b11d5635a80a5114a009c49f819907b6116c43083a50e5e3c2c1cc96088e5f060c04d924b0cfe16bc83443db88b63c2c05288a5004e24fc0c183db0e5e224c44a886900aa17d4b0491572c711cbe22d839908b60e9405288a5004e24fc1ed8f0b11421cbc0fd80dc8e5f1ad439786790cfe575c2bc85eb07b11cbe196809b1fa90f6e785832d03061ad43d083a3060a4c24bb1804b0e5e026c1ba83cf07b62d22397c67f2bae168c54d445b83064f8caf183271986040c3a38fc51dd106660c186b52aee20bc03895a71689029635a8199014a116c3608d0b203a1d54004889b0c9e1cba3aac45b0d82029435a8d0b01fa066449688a5077a5a0c4ad8755101639049e78ab11d1e226c79c865300511d5605287551e6615da3aac0a50d6a116c3608d0b12b624b41f780fd0332131c9e78aff05f2043443b445b814a066449684c70d6a1d542bb875712b61db480e87310012) (ReplayFast.packedGroup 6 0x136c6ba837d0c72226c4738bd1178e2e845c383ab177a178c10d849106a23ee40aa83e917763fac5e4925113fe2f2c0e291ef1789178e5de86812bc605bc160852f177e2f445c3929f25be2f148b881c50c5e0b4486c87148bc335d431c85f5068e1c42297c0490f32193c26c80530a5e13d49c28fc522210b06af1816f009210241608bbf0f32193c26c93050bc50b061738bcf08122f140138bc30d0a2f1c1608793123241cc5e0895b24c228d42e4c9ab0b83001433442c182de2e845e38bcf2bc62e1c1608bca85cf2f1caf1816f17422e1c4528803065e2f2c5e282e7177e17040138bc31ede2f0420b81768b8322941978bc52bc62e1c5df862f10062f2c5e888f7178e17040bb8bc112b63b9a2e0c8a5065e2f144018bcb17a223dc5e395e3170e1a0434e85b9a2e22cd212dc8eb12062f442048bc482df05bc5e2823d8c96000a0b7cbc70e0e08f42dc83b51ed205bc0188bcb12b62f045df85c104b62f3a2e0c6852646170401a45b988de578c5c385b917821894383895b177a07142ce8bc7177e1724401860d179517262dc8bc1178e2efcaf1804b047a2f3c3428035004e2f449918bcb0f425cf22dcc23d0d02578c2378176847b3d9caf18b87047a2ef40e2859d0e0e256c5e086250e2a2944568846f1a4108f62dc8bcf0e0e578c5c383b51ed205bc0188bcb12b62f045df823d12063b7c83c45c1804e2f420b7c3b502dd16e6af18b87224e2f04312870712b6200c5e58bc704b62ef42ce81c508de18345df425ba24e2f044018bcb2bc60ed449489d70062096a2cecbbd0d5a0cbc20488ef17a1153e328868e8a33136c350450daa8a3632114c229084e0d72227c44f0ff113ce1c89092887b2e445ec8389196210d421e8b0c848f2d549c142458b821c2c122847e812720e4784401397e230ec2048c2d2bc62e540098911007e377c2a781d51806024c3e38a5114a63a3c77f8601175e449cb978b308127244434080931175004e2048c2d004e308461f8685081230b461f80130c3e18bc6019049048d004e2048c2d038a30ec00987150e361f1c35a80290b723bcc601863919b6453c88892930e9253b2009cc3b14a2293c52984ef1e3229a477f8013187207543ea84c7800a1ec2009c409185a1d1408684f32dd2300c5d785c7002512f6324929f1ba5007654a8e1b1516015c00e44b98726176c2ea93451a5112c618d95b088e3136c26984d9004e04343a288830d622d1a236cd171f2908ee32586932cfe2d346998af2839f0034371874081df073c0778136847308e411d95bb05e63d6a1fbc049247e4ad21f8cf2d232a3c248c741e39232078a1eecc2d18622eb43c18c2f03aa1f5438643b797de561488241e38a1a318a0bec17d03c50d7e727857d0bc10cbe355802a85670d7c70e811a84b72f245c38bbf17062f1a0a9cbf317ea2ef45f883351749043e0a983e080fb096c51840679ade4112028c5c900be28c2018c64f1ec900ae028810f00ce58dc03e802b187e57440188c0b05663152033c07d005630fcae88031021e014462a8c0b00ce52d4159c905189a179c7a740678056306c03e8c0b00ce18a4af18b9c80cf00ac0288031065e3154033810f0566239ca4e93b8865f59fc34984d31e1e39245ac42b3865a30fc0288c5505662ac47bc8477188d0ace61f802b183601f4605821595a22832018c10f0056306c03e8c0b00a2315461a93d12b0a188410a9225187e5744018832d08ee311c8458aef2d660e8c5588bb70f124572018c07d005630fcae88051021e08549128c1b181630d4310958500623154a5a881901aa050c1cc8325248a3f5210ac031042a0e945e7421580a2043cac2802b186a2fe462a8c1b00fa302c2158ad9187d043e015807d00a230fc97a803100aa43147b48933179e2edc44e83b72a09015662d8c4c806300ac03e80510f265964626402b80621e4cb5880310f2634540188793005600c43c98f72805718e401540318062472c626807d181618e40188f1f176e1e3c026805118aa30d49de8efb187e085496d8b9d00aa48ec3408b3525461ad40524055898a1d6c02a810f0069085601883ab1ae9042659f934a806318e4626807d1816014462a8bf90bce00c461a893f11361df43cd8c3f2a5a2edca31860117ca29ec1ad8057188e45e43a2965b2c3201544aa40318c7201f4028873302121e6c01881772eae1aa495e934a80630acc5fc8733173a04243cd8bb7071631341838c3f0bce18e40288c55065e42dc10990cb1c7a01c401883e9296a493c7d941099aea0e642f3807d0e6635d41be8051179e58dc10a8cdb01aa042210ad0730e4205da084c05118aa54b470088ca80fb01443cc807d2142190c0848215127e136494985f526ba1d1c3a494ed19b5085603e87991d360e6403e879900a2190c0848215005501f63278eeb2d26014403e864f02131e642ce92070cb501f6028865524490146013840902120f741fb807d07e2246448e8c4d2d2601421fbc68121fd0f761ee81090c86091a03ec3dd021201f41cc8e9a80fb042403e83dd0c9e4c24024805287eb25ec7ea43f187ba291c08443dd8f320422194c3f12c650c160f7823685ef29f453480051fcd0b7e22a8f5a821304249d682f7060a0b7c0848919187e2274bbf83b72a450c165db82f7081230d460582df18361884013965f0212)) (q (ReplayFast.packedGroup 6 0x307c0348bed121a2b94318838f038a114c5d5821906a2544c3dc80bb1786308c2b5841f181e06d45498a8b152a2a5c65b8c931c06257c79b8e2d023e0464b808483043a035c02082f904e209cc3ce8c2117fe089c5568ebe836b00d4613830b183e01a45f6890d036a16f2229c06917da00d4613838f0616307c318890d0f1a224454b895f152a386c5498eff00d22fb41858c1f038a00d46138631121a2b94071cde320ba107455d871901c62d8a203c407116510f6193839708aa14a43328bdf06e910463a38a6e87ff20b474042e78616307c01a8c270c5a188c8928bfe853f171488a4069806a309c2a380691846104420b90de80d31334185803500d23f741738c2880d30a7c5e180691856096c6148d7d122e584a034c035184e151c034830b183e0a7c5e18c0f006a309c20883ff087a2a2a1ffc3250d12456c5c8429f806a309c18580690c46303c60f825b18520a7c5ec82e707fe407c6ae8ab115a23784734889117220e1c33942e78616307c01a8c2712124714612429f84b630a401a8c27061601a43118c0f183e00fc8e28f6111ce245c6128bab1856364c1c3884680d300d461380690a8d064e49081931e1220d48ef41939242478c0c94069a38a13341858c1f006a309c612890900d2099c20882e7053e099c1ffc20d18550a7e14f8a93151632dc02b908517b23d841ff8baa853f00d461388910712105c9c08b908497084c100834b0ede0a7a034c30b183e00d46138bc308a6087434784dd00d230842f1877719ca2a2c12588f31fba30ac61493731e79092e3448b9120da16c469640698d1e13745e183250616307c01a8c27184a24240348c210efe3afc65b8a930d122e449c0937b0b06021a034c035184e114c5e185470616092c20881ef043620940348325072605846ad84a301f646fa347c4cd08a608745e1830b183e00d46138c210d1e309435588f31fba30ac6148df926ca0c1412546ab9786114c10e84cd0d1e30941c9830b1d722e443448a93196e38dc3ba8c2b101624845a095611e111a3e1858c1f006a309c4848c9d196e2a4c3448eb91721133601a8c271842178c3bf8c2488a72f0c2668453184a178e01a8c2718421e1c2f14453978602446158035184e0c2c60f88f306e6107471a8b910d122a2c02b845317861334612807704cd13360488c2b006a309c1858c1f11e60dcc20e8e351722210413886891516015c46584cd11991a261858c1f006a309c318825b112230a41c8868904950dce1c9832506e5199e1c1863101b6388c448443d91e6015cb598c20864305e400a4199835a066208cc1b901b60462185c321087a30ac01a8c27110a0c2c61445bd97fe00d4613878b0b7917fe92384db23ba1da2190c5ff06422fb221ec68f0bfe2fb401a8c2711ea199c61088130d562a4c5458057119232dc21e88ca8d572ffc01a8c270f1623d42dec88511222d84614443d8d1e3084409843d006a309c3338bff0bfe2fb4217842d0e0e3bfc5b185bd12020fe221ec66717fe00d4613868f0f1610f45e185ff17da23d45d5868b12f60e545c880d3184218cc6f789b7152633ec65b8d132b9e303c350c63521951a3e612843d17861a3c0c78baa8d1f309421e8bc30bfe2fb401a8c2711ea199c5ff87910d162e446f78a8b00ae151c2ff8bed006a309c47a92270e0633ec229468b8c9a0e5c323443d806a309c442866717fe00d4613868b0f1617fc5f6842b070623d43838c2922da362c5c88def1516015c90a8c230fe24a0c21e468b984a096c6868c288d1308645d546738b2e2eaa333c035184e221433344cb89961b12333d16d1d4d198e196845108b7116c1f34659800a255a2a3c885185109c61388c24862b17743ca887480f30a5c1488079001a151c93883148c371104802444d926e17542ed800d262250b422683132a41183618d8fae88a7114c61145b9887e16e22ffc035184e22146d98c288bc704ac5d5443d9926015c01a8c2723ce10f22dccd5b23aa2f7c642459d87260c949a284a3237e068c044830506f114fe0689325081a1d3a209cd830d890d960ec864d08263b3498895b506ca0132190c035184e0e341c1838f17562f0c1908b908a4300d429f8c2683c31e7410c8247259207821ebd46112850b9e01a8c270c3e18b43188bff0bfe2e42160c79d160d09c601a8c270efe3082133cc2904b700d44428c2683fb31040138c20836726e42f68fc50ed102d644188e50f960f5c3e587c92caa07f486e84d3016a18720b7d4cd1ae1019630d8266804b0b045e882e7179e00942ce88ed25ea2f12012d5e302de14bc5df8b87004a2f043148bc709ce2e843c4804303662f2c3c989051a2a2f144ad8bbd1f8607146a98a4d131e283c38a806513be43ba0d9d5e302de0b9c160852f177e2e1c0128bc10c522f445e78bc726364c8c01a8bc50c964b4c971823b216e3f145d181b3219500961608bd105ce2f3c5e3816f1742578c31c80250f262f2c12d8813257a330c1388bbd1f863d5c8568feb060e493a138c521021a18e401292bd05ce2f3c3c98bcb04b6578c0b782c10a5e05dc3408bbf17a22f1c5c383ab25ea09c45e292df0b7114861608bd1178e00943c98bcb10260b9c5e7825b02de2e84af1852f177e1e245e4852106b65dbc9d991cb17790096af1816f058214bc2f08025213637a406a81770bde) (ReplayFast.packedGroup 6 0x194c025803d12321e4cab6818708121cc49828e730a0e529c46d832707fa06647d2957b0e92084c2028fce80c7221c081825b004e102403f802300c62a64ba0879b0c9e43fc67584d9016e2d0a031c8870206096c013801d08d6102403f802b030e39cc01183dd2bc6018c02481838c9e1e64029410385aa578c081846f0a5d040e2358023004a10ac2288ab11ce6578c745818700965cfc08181d51b8e08ec14795a50052114c31083d28207008c23580252bc6012cb9f8327030e24141fe8453020611ac0118025085611445588e8b1ce62414adf95e3030e00740c183f7886e304a0c1ce8b120a008c73995bf2bc62b444628187004a0fdc9308d8f0305114e4038c0087ef3a2c568878906c656fa11dc23b0c963a2c7478023004a10ac0c38e732bc6000c4218b1d164a24920c1c46b0046061c01283272bc60ff41fb973f0a5e56941478dff1256279c5ca41038306220c9f181030e8e3ba2228c023030e39ccaee972d120a00a220cd5e317290ff60698fc512350fd61df8ba887a72b4469043a380fe179a0c3d75b27c6061a1b7c6392001061e1b783330c7239cc1d194ed0be60f4c03681872b710f4e1d194ed00ba0e96aa5807287470dbc199808301710dbe31c93e3015e54dc054914282ff1aec13c904280c71a1473981d500460094014806307a60dbc3ea817f18290dbe1e98279146a29f41b1848d0dad018e0318be917e62fd45c5862f097d0d8e5c28ff317510d6e0148ff118210c4638987150b8e11d2166c5f30bea133c35942b98b0e121a0f1c7c918f2152c59f8072833b17c45a185870af21f22092c5870af21f3202ec6392841008e196802300ba3f3478790f723c901761cc8023065a220c02e87490e8e582401794ed024a17a45ac412580460cb444187490e8e05642fb869b07b24b7a02ec0230572009c98483a300ba10fc3cd83a511422274025864b127e049466c92de824b017498483a300461e6c6ba832d03065d8c1d2804b024a220c72b81fb0eae436a092c36f01365ab4aec405daee60e8c011832d110649f43ab970280470cb4011845500ba0e8cbb98fa106ea04940add70317be01b40bc83fc824b067402ec12500ba008c22a832d02b6061c67c8d8717be0c420adc455065a1f04332817b17be550c1bd4125804611541968cf905ce361a02ec02308aa0cb4092805d05be0a649e193ab1b0d0176196805d024b008c22a8409065a056c44181e3024a03e425d923a824b0b34a9b809b09760492166c3e723425c0c7a582cc83c7008c22a8d8682b7008c0f18455065a0d6c1bd815b03f23c140bc884b00290d6e0118455065a0b9c67c430ba71e06c498e42e783ee116c0fc402380460b5603f802a804716e401141dd8af22d0a0d1c1a303b909e64d580ad8d0a1702011c32d08ee229416a80fd28f60074011865b127e5cbc6e380ad01ee30ec61c9055180503de07e801d1b8e02b435d8685114a24fc81c947b2aca2ad470d80f70f7e310a07bc8a5127e40e41b188a501fa51ec00e8dc7015a1aecab28ab11d16390c5598eff162a1beca21925904f102b6452947b18622fbc6178c2d175a1f5492c80f706b63042011c8a505aa03f4a3d801d0f260b9c0568c2f180230b4560861f0c72008c608933b1ef10b9e3c984d919d6193c9868053213a176413a40ad831e1e4c7b980ac838318bc0e040ad81fa007435d86850f260e9445282d528f60cb41cc8ac1248a187c7ea80d502da026c1a68405248e282c26d85f70afe0b9c46488cd1016107443c80ad05c65c0a173cab1156a2b4470d824923f50b56325927b07322b041b38f0a854f11b4562427d9f3e01ca13cc4dd277e4c2c60b427180122f8a133cfc50369096e07e8c52848b3e3c3e787cb08ce16bc22841b58bee26e426d876127e5069e7ad83271af61fa42ff87c900f236f2034c7e908f101063f487450f963bdc3e490d1272500d63a6927e803b00745ec840704cd007601a8c2700d22fb400e8383071a0e3c5e18bab034e2e4200ec25b185200d4613830b183e0074316863117fe2e4420b8b7e803b06d412d8c2900d22fb401a8c270616307c4868041084a231457282711122105c5458a95152e007402b8e1b12be399c8828dbb203a44949c08bff172207140088483048a0b544e241b584b630a40348bed006a309c1858c1f121a010421288c50d020b9c138889115162a5454b80571c06257c7cb8e67220a4074384938108fe120c5c883e907d60fb416a859f12fe274c0da883084e309f43be8521175608648cd8fc5137106d601a8c270616307c0348bed121a437c8928c2317fe4854b1a4041806a309c0208546828f3f143ac954e815318dc8884041880e2f6402090130152105c26d894a82331d245aa95f7072e0fd2054c40717b2010480988050ac210641f48035184e0c2c60f806917da24345728119172218c41c78147015209e20a3c035184e0c2c60f806917da2434448877d218d04662038bd90082146480940a9883e2a345458a97134a324c4af8e2d07860f1423f847d054e02a40a34041985628546128041299a428c5c88453175608645a78d49082101066158a15184a00d4613830b183e01a45f6890d00822e442808bab071a1e3408c8891082e0b9a08ccc2b00822e442808bab00d22fb45458c931f96537c5e14041942a309401a8c270616))) (q (q (ReplayFast.packedGroup 6 0x2fca11ec7931aea0ec40118009100600ac31c95b701fa10941f7879320e6239c6ba837d025a178484d80d5047a2e140e28b7313fe27e45d88993026a2b04168423d90061e4c01180090c7256dc07e842520e6239c6ba837d025a0e640128135044a392ca8d821f903a37b2096c32f114a04b448285e6825b24140964207804600240129097208a4264a7d412d847a04b40118009081203f412984250caa192c13a82072c7a301c10f80430c520ab40128ac125c64efc153801c855b58f4314840901fa192c01180090ff6037c8af80bb056509d6af1840901fa17ec01180090c962e1413a88a115820df40128cb11d1e2ac4a8f8745216e429a13ac32f114a102407e92e31629081eaf1840901fa008c004832f07de10943258307040e2b04971801d158a2adc4af847d07162e342e58b94840f578c2fd802300120cbc1f7840901fa10940128fc3096a3b4a096c6550c9604b400e92e304ea2b045d482ad182d04b609695e30046002420480fd04a6109432a80251f860b545d98c17040e07548708dec85ab192c0118009081203f401290b721960a94af18fc3065e094c1f784250caa0ab45d48acd170a392c103847f08fa07545d881b9037e0bfc3ea8ac31a010ab60118009081203f401295e31f860cbc12983ef1da640a47258c1284a7008c20480fd2bc6094a13ac02326d243747084253825a3fac7e18b2a825b192c096421fac7a0e2c5d94207920a0cbc452840901fa18fc3998745216e432c0388fd12bf6429cb3d8025213605dc10f88951a3504d61aa81351fca3f0a09ac52301fa0d547f280231c960d540bb8681040e2e1409a869f0e8a246a103c8410046002421a820717de2fa45d2862f0f1208942c680431bda27844f18829104e35fc70d825104a6383c5974207900600ac1aa802300123ff45d6822d180243cc50b804313c2511c8264123817e048c0848ba9022a02fc1aa812302122ea401380230e8a04343cd83db0ec65a6490e85ad1df1048e05f82070246449c5d341238c7251041aa8275122235e420b86390be648ec091817684eb0ab40ea8409004e00741aa8023001200ac2f382d504ea30bc5748bad18620cd43408a9902ed0cd63ea878107de107c29291f10b862a8c5528a9d1d163bfc3488f7d1d7e13041e284e113d109d6015868504e90b568938ba484eb00ac0ea8023001209d41aa8f6684eb2ec46e38bb30b8e09d2156c6392b6d081e05f8bfd17524eb42048c11182a009c1aa80230012075460b87810b8e081c5f5890f00ca00ac92b82758faa1492032c02312220192103c115175102fe2048355047e02fc35a820704ea247494382ad00522e3c015838510062d7c20e849a855b089431c8cdb261641cc66080d509ba1df41b095b713c2075486b4275840e02fc35a8225047e10241aa8023001209d431c8dc5261600ac26e95b703aa371c3bc8a651d16279453f93db142e564c7a092b684eb08fc1aa802300122fac014841f06fe00ac401849a840f02fc35a840900460024b198d0b021219846088beb0052243c8148275005502fe11f840906aa008c00480bf040e08ec0848c1117d6305c4879029233e09d61f489111a1d042631c874508e2042211dc409123220b40204207817e1e9c112823f00460024013801d08120d542359301123a4a1c37c802b171e2ff492b8c11077e0e1402180db04762104416931911be5b4420e858b205a27846bf8cb704a60944156820705ba1dd211dcc111e9a305c83c81cd84f2293a05fc0bf1b8a00aa0ddc355185e0da419a40bf847e10241aa80bf182206ec7f28b92837718e4204822d044a08fc011800906aa041c0dd846b2b6e16520ddc4091802010c1c28107045a2fbc0dd958703a902fe0118009017e09d41dc81cd0f1208ea13ac63904ea009c00e95b72c7a09e452e8a7d283e4f049438bf284eb008c0048027003a3ce413c89dc839b008c0048107070a0ee411d8043039908ee31c944117d1073631c81bb2b6e07520ddc409114a009c1aa8177044a1dd4532811313ca09441b0820301aa0dbc84d82750b0e104205fc027003a1a1411f802300120d5460a8bfd077e3f945c783b90c5e061c05f40db8376036c219814106c23a3c4b74187901a142a05fcbeb14aa305a03fc0432269018e5f5892d17e62fc45fa8b8b17062fa2011c0632bc6008a031c23d00fd008e03180bf171601fc3258bf1030e2fac0118025174a56444218be880ff018c0118187004a01fc11d88e7039a2fac5f885231e664c147f28ba517d256445c541cd8476061c03f8803005600a47398023004a07347908d1501fa187c3be879f11da55446088c2d21662e4c4978c00847701fc52a818700fe200c015802900c639cc011802517d62fc411d802710ce027c7268be92ae62e2c5588ad1201d08ee0318bef17e2061c5f5807f100600ac014801d047602dc5f4428f84f228d211dc8030056018c5f78bf11ce62fcc98280fd033320740bf407f80c6061c7398023033202fc5fa892d17e62fc45f7807f00561f54247846f10ce5b7c081801c83e307c42e94199830e39cc47383a300fe4ef422294ae80c711ac03183a300c611ac0cc85230046061c01288030056241c8e98c11260a4eb47f2956b18010666204832f11de03f2081c27914b902de13c8a3524c1018e031846b110e040c12d93052b6e) (ReplayFast.packedGroup 6 0x1640128017004e007434280290202048a031c907245d01660098537002f3714015812d058e004c09a8029002e0194011800901fa148c058949f02fa11941928ab712be546c3c98ac10c3e01641e583f515de139c5c68b77174d016600b82c71b8a00ac009813501fa04b429180b1004600a4a4f8ab11d162adc4af951b0f260024232881d01ea1dd410e8cf719f22b1c1fe90d501364d241868e792576506c2ac867a80273714015801700ca04b4011800903aa179c00980fd127e016403186391af236841be80251fd637b40a98e4b044a3ff45c2406380b204b46e28013127e008c0158017058e02c41cc832501ee5a0c7a280ea80b3004c07e82c7002e04b40118059187654cc9e54013802637140158065004e007434282c70bce04240318bf52c7a301c0e2862f1dc6087c60b40639b8a00ac0328685058e005c096809d043e018c5fe8ba907e62e3a04ecdc50056019434285e7058e17ec150809d20a605c63128b8c821300ac0328027003a1a142f3812d0046002401281230bf60a842599053039504060808a430b8104060128065004600247478ad116620d8c7f98f39171502c609680290a46040200bcc49002d023ea668f7109ea335467e4017abc6005c46795e3011e0ebc181408f8046002400b8ddf122203f447388032bc6019409695fb004a3f0c7f58101100e2cac2bb866102e21cd200bc12d002e148c11d85e6802f023c00b95e3016208ecb98802b00ca009c00e8685025a00a40118009002604246d080250966072c8298122802701945f880131875042630f80650d0a02745f58bfd217e305c1f98ba8813b0194342812d005204246038b8d17d22e9c772831122520272084c0650d0a414c9098bf5038a58f2058c08f002e5cc40ce408f802e008caf1812d0c7235e46d0837d075e042409a80fd0a463fac59580b1011e007200bc12d002e24fc0dd9127026906ee4738017025a24fcaf1804b007a0676015812d0052578cafd810081eb00ac032801d01fa008c004812d005211940be80f50c3e256207acab712be2ad470d8ab115a21a1407a92612b022e345bb8be8820303f40118feb1f8604020bec0fd004604b41be83af073204d47f5802902035d1c103401791ce00acaf18065025a008c0048027003a246400b83af0732042425981cb233e00a458586210656294200bc12d002e04044508027004604343a2875f2d3207742f84101912604343a2821304361d8ca378d70802f005c44983da802f009caf1812d004637640be80d3037638f41a5810911025334080801703e6134c0ce41f39a4e4f0a0ddc0d3004e008ca0d833f08363f3492182bb03e6020a0b5c1c30bc90266b62816b2b19023e7e1802b00ca1a1401285e7004600241f78005011e3ff45c28b6b163d023e011800913f227dc74789ab1c5a41dc3344065813207f447385e70046023c1cc8025025a0264618827517de01945d6838b185a377c0dd41fd804600240478399004a04b40328bad17de026461882750716221c0fe825b185a06ec81483ef0e2e00aa0fec08f073200940968065175a2fbc04c8c3104ea0e2c61693f11915026613a8065020e02642978134813304b4401802b011e09d40838023182200a404c8ab103fa4c1460083990c5253a20fec12d004600241db80fc813304b413a8023011e041c6088e8f07324972047c09901fa04b40478c11004600245f784250a4609d40328bad07162ba461681fd186241fca0283070f062ac45598ab71d163bfc4af976f10ae11f4241859313a215b41f781b9067655fc58041fd825a30b404c80fd011e30442918bef00460024401879300562284014861f220a572455882151801023e0968065175a09d47e08c010086026407e8bef0716008c00481fd045a30c483f88bf189e2ac410184ef2102435404741fd825a200c09a86432825026604c812d0bf601945d68fc1185a02fc0fe8024813304b46088065175a09d40838bef185a33ac600822d008618a4ac884e7004a14dc6188099043a33dc22e80d502da181c6ec8a39040635fc75240998716348a032d12704ea041c03283af0062012c01e4065813204b46088275020e008c1b4925d1d1e2ac403280fd0a465012032c275020e008c0968c1124ba278c4be8025055a019401542ad86b611bc60040659222019213ac12d04a7578c5c940659bbe0192009c841121e004a11ecdc5127d087e1cc81fdabce35d20b8c81328c5027618380230012221c97d8b09083a10941f483ef19f2096c71e802b060a0bcc7af4059826a0134096802300122fc46168baf18764c7c60185c7060e087c11e93ef00b22e545288a7f07164bec0e2862f00222c246e086d3084610947788ec7013a05c40fe86b920e108f64fc805989de264c10f8c03175e04b46168bf1026a01349f78399172a01641c581c50c5e010c94c421f825a04d461d931f110e087c009825a843f2ebc5f8802506fe008c004950d026a30ec183812d263e30b410f91330831087e0118e4a826b013409680230012200c0158793026a2fc48e98c2d0c7235d4adb837d01fa3dcc0128e4b1ffa4b6c5ca41358f2618e4560812d043e08f45d68023001218e4adb80fd084a1e4c83988e71aea0df401290f3026a3cac6f6421f8c7256dc07e879320e6239c6ba837d004604b45d28399004a3fac09a8225043e)) (q (ReplayFast.packedGroup 6 0x2bd401188c5277a0eac31c913901a64af4016868d1e0e1c5470781b712e22594152807309b648ec3b481250692182c16d82ed2b2d017604c80750056001c017801d00264bd401c8c31009e23149de817e807302640188003007a001c017801d00ea004c97a804f118a4ef4015802d1026232455890810d0a2cd2003c0990062000c03a801325ea013c46293bd000e00ac01680430f12008c0048c1715c2304440985c70c5e00e2027c007013200c42818003047e00f403a802b0f12004c97a83ab110e096c640891d288202fc6bc861f004a00a460b8c1124ae0ca40c38c14800f00c40018075005600b43c4801325ea221c2fd86290052001c12d891d2b2228340128a390122112c65b821d1c4a1dd2003c01325ea17ec04c8031000608fc03a802b0052139c01686290086578c3c483ab004623149de8d53141e143c26280071f8a013c55894052aca549420e810d064a0dd43b4821302d9013e0188099000601d4015801325ea17ec014802d0f12013a003c031005a18a4001804309ce1e2400992f50bf6026411f8075005600a402e93231aa6283c28784c50756008c00492b90bee4b7c3fd8007004901d600989290d5d017600992f5013241fc61888c50bf600c40018789277600a4742403d8062000c3c4809900264bd41d5936314423e2c6ba80fd11ce00ac014803d00ba41fc742405d806200f400992f51f1600ac1d58d7500524d8c450861f1442239c07e80030f120264011805d1562001ca92405d806200f400992f51f1600ac1d58d75005200b400187890132013e568915d201e0754afd8024807b004c97a8f8b00560eac6ba802926c6228430f8a2111ce03f40018031005a010c3c480990046002460b8ae11822204c2e38039919200e45588ab3156a3c6477f8e1b2542443c4e6402d807a00b407e95e30026420c49480a5009e007201ec099006200b407e963d00264bd4af18b9311ee204c0159323171e00bc0bf801c8007004c97a83ab0062140c01e8003217e2a7c45080b100ea0344078805d009a09ac98886c280eb004c0568b84800700f401680fd013258f400992f50062000c00e90831c9a00ac9918b92800700f4016800301fa0264b1e801325ea00c402788e71dce1884129404f805a03f404c963d00264bd40189025153e2e4c30f88f7263500b601880992c7a1e0400992f50756140c013801d123a4a1ca20809d1af22e4c85f802b005a240c3429052807b041c00992f5075600c4281804f00ea24749b181231af200945d48091064a112c12f8ddd007901d602781070132004c97a803101fa000c052802b277a02c403a8bb3175a00bc59a8685003901d600983ab009e02c403a8d788163004c5d480ad8f360a8a052c09900264bd41d580310a06008c004930112523e2c24b80b11af21df417c8025182e304421a85c711ee52b2001c01325ea0eac0019083125235e480e40038d6a03f400992f50756008c01580290c7235d407580032c4d013e083801325ea0eac0188023001217ec31484e7014a03f4027841d086a0094192837501aa181c5688ab1016200ac014809900264bd49de80fd00623b9c0568c308163004c97a82651f1502b607e809900264bd4018802b277a4c8cab285a517650296018862900264bd42fd809d005600a45068a35004e00744d580ad00264bd408a8bac813b0954009404f806218a42fd809900264bd404e8c31009e0294a2b8ee7003a00a4841802a814b231404c801325ea00c447393bd2b16420ca6c801c813b231404c801325ea00c4150912315b22b4447393bd2b162ac4a1d409994aa004a032c8f71669013e61680310a06004c235822d0f02013c5d6403d80260e7c1ba81a31cf500c6163803100262ff431c803d2c5a00940918c02807b00c45fe8639002603f401e8c012b0e0eac28e8c071aea00ac9de8c03102601844648aaf135600bc056801c805f18e400983ab2272034c6ba92bd269600ba030c0130d6a1aec052801c807b00c45fe91cb002500c60098031058e4bd46004031802600c41cf8ceb002600c415087070bf6008c0048add00c2200c841930112520ddc8178c6b03aa301c00e803d171a1df4601860f1a8a03f427684eb11ee5dd456d8aaf0b0a1962030d5e300ca17ec00980310e0e4314030891d08960ca4a5740618056004c01890c5180e240c0328dc7174e17ec6018add073e1c1c07e881315422ac45578ab3064a3a2c4d58eff20225bfc898829f221e059403884db013200740a292df2bf617dc0308c050eea1734b3c821d049605b204cc2a100460024342819080cb004c5cf803180625a4caed4031804a00c403280490bf6060a032c02500622e9c01e8b8d01be0e14032801d049228f44f28361044a300a032c013004600240139083013e00ac47680668063008c00482a10e0e004c7b483b5006200f45c680df00ca00740139083013e4ef421a8a37119901960098f69076a00c46038023001209245688ab100ca03f447b8d5c80cb045400940638b9227da02cc9e90cdd00f631081708027004c1d8911700260ec409688111aa2194c0688e4d009a09ac04c894f06a6533472982cc8027004c163804b007a004c1d782c700961e6c9228216802f009c00e4013858e01946e2802b002604d400b802700b2018c04e83f717e102760968065058e37140158013026a) (q (ReplayFast.packedGroup 6 0x5a8a014c0030e8a20b43f487c90062009c6198029173600bc0c98033092a2fdc48981c518a2406401e804f10f21e543cb8fc7176a017435a8f090e2a0a5c5288be3132e535202ec82d005e1fa43a280330f9200f4027887900a71e5405a404f8e8a064c01882e3056e01a418e403d804e15d42d1886f00a500be3a2882d0fd21f24013802f0aea168c86885570f2a025a017c745105a1fa43e4803d1dee013a014c029005d011e3ca80270326011c2ba85a300a7025c2ab40478c8a21e417182b7063a011c298853309ee4872017c745105a1fa43e490d1007a00bc027c003181230cc29a8c19167230f48918567007100f601887e9105a244c03b93928073000c013801d1672314480c8668805f000c3a2882d0fd21f24868803104f600bc0c98033179a2fdc4898c5100723c2414b82e917c621e420f83ef07861e5c4f594d5176900e63a2882d0fd21f2447280392d8609c422c8035001a15442d580ed0c3900e641688e50326009c1de8f132a7a1fa457340318fd2401a017d06d1e4623640b040298fd2153a005c455065a00bc1bd800b03f21f041758237005e00c2005c32d08aa00bc1bd800b03ee0bac1ea970280170cb422a802f06ea0e54005832d08aa0f9c0bc802f06f6009c0148039109600f40ae8e63259e02bc98e86fd0e421c942f9403988aa0cb4013808b011a00f411b4029865a11541f3837b004e212c01e931700060cb422a837506f6398c967931d093a0392005c32d08aa0f9c0bc802f06f6009c5058031007200a411b8f09003207bc01e800b0ed6022c30e86170a2e13ea014c00307e200a4017817914162544196845506ea0dec013808d01120bcc172815d0abe0d0c027886f2a56491c2c4888501b1013e43c876b0afa013c2ef85150c31013e2be851f0bbd00e64a8832d08aa0dec01c823705e6173498e4039865a11541f3837b004e1d240f7803d035a002c3b24031865a11541ca8374805f11541968027005e116c1ef402f805e1154196802700620bbc98e80391db2173407c87471e1500e6001832d004e1154017803105de2b3c175803907c23d1c875931d12861c8439286e5072e022436a4039805e009c5ef817b029900c6b81829d00da2f7a017c455065a009c0188293005d00c69d5803c805f00bc4a8830b065a009c22a82e721d60e5c01784f101fd00be0018027005e4c74631803101f6003441985b9128500c61968455004e0b9c8758029005e4c74631803101aa22140018027003a306459c8c33051e1812018c0030c3e2c9c9fb839d024e014c4308942805f0cb4013845505ce43ac0d88f09007100a622a832d004e00bc018931d005200f414981f71e120dec01c90ea80531154196804f06f60b3c001832d08aa013c1bd837500622b3c98e86b5005e3144013802905d630fc1ef8179093a0574057805d12a21c94372924d1836251c8888c0a80bb000c628832d07a22edc61f8787011a1ad42e6805d015213ea02ec003186a2fe46288eb91e162e745b781471c6500a61968455009e0dd40188acf263a00bc00694610b4e01741ef8179093a008c505802880bb00c498e9461005e00342d3832d08aa013c5678f9d0051013e22a832d004e056c018931d005e11541968027011a198c175828921d6013cadc953717be01bc0bd855b00ba492c0948d3280bb184c3dd404f804e1154046866305d643ac1448031159e4c741a28997009e1d1c07c85cc809f1c946c4403188aa0cb4018804f00ba4834b81405d804e2f7c03681791e961f02027c455065a0dec1ba82f309c500c60178455065a009c01e81f700620dea01ec3df06420f9a018c32d004e115417390eb005e0bbc00688330b6a318c0188039872e03fa018c0270b72000c2788942805f1154013808b011200bc0d881a90cc64c7491883e303e207fc9c7885d10c21d92017c455065a0dec017931d26de06b40fb83e6805f0cb422a837b0112022c01786ef03f607bc0fb883b07ce06b40a4800b195500be045832d003211541bd80891076063c11b402d8666043a015c7cb00f21f22014c00306ea0dec11b89c903ea097443c8942804b030405c40238006237c1eb88e48027247c39f4009986a58c487640079cfe08cc41a800c8007000c004801c8007000c0148c1300264bd46168031013230ec003807500563ca434281cd1645002600180291826026461d801325ea30b401880230012009c8418e4d013e00ac6fe8b95015a2ebc3388c392bf6009406f838500cd00a60178003013230ec00992f5185a18e428e802b288203f41d58d750efa35e447380070062008c00e868520aa30e4016802926f62e5483c8a4d00ae57eca73402d802618e428e92f50062140c038806d04de49940b281768053004c1d58d1b1e4e034c85c400780260eac01186b5000e00a431c8d75288203f435d80eb003900a6001801325ea1cd2003c00300264bd461640038132004c97a803100460024001803d00ea00ac02788c5277a001c01480610c7230c484092bd156241f44cb8024800f00b404c801325ea00c401c8c310c5e0264011804f00ea004c97a88c5277a0eac00386392272034c02e880b03aa02745268057119a549420e816519f201c426d8401024a48ea04ec0990062000c11f803d00ba0754086804f104e20a440580750056001c017801d00264bd401c8c310d0a) (ReplayFast.packedGroup 6 0x10940e289ff1a220fb455a82b51c363b1a15ac841013a0cac15a805e86570264212809d10820ca402f8a230556439a190c8a9056e1f4c190832b008d0cbe6888f7908560392195c54f00ba231404c809f0b2e029401880030f123a8c027820f00f204541588f308643025c15b87d306220ca445583208653041c04c802f07160c8e0c780a4864323140188099013e071409b89ff084a045419082711f8a3c2a190c099013e071409b83210e2a293402b8f7900610c86462811501321094138832d013e04d435d8e49132e1d1c0a481948623041c06c80c1061b02a4185cfc51ded0c0e4c9856285ff086423c81470ed506560ac80b882cf18dc26c912119322cfc20b870100e20a9208fc78900860e2c0e2871514a2293c52c89931d1626ac4af811f03824e6c33586691de2059c0ca42f1ad66345c89142ed81a2220c0a3922285d71f643eb896480bf017c53a87e6851b0a4c13a80730436567c1468fb905d3104404142658efa0992173c393031e404468d81650afe3264130899705cb063c02483930e8e3f141b38bfb2272127c0298aeb0a5903261c9901102ca136c06442db8c3e374c06c42d5a7aa581c0f84265a0b600c2007c281001d08ee132823b001904f64a6813c85a3173414d41bd838606f4594401f8d7a007a167c68b02510b360fd8b9c856f025c3ea80768567108c0a083c482d7207c67940458b8e18b44858b6310a6215c17f82b709ca0acc35e897512c60b1c0b581c50ae20112163c71b1d8e1a1c50c42b78b8e242c42b82ff055e2d8c31685110a1215c489583230e361af435c8687003d0ace2e3871920ca05aa158c33700f20dfc05242ad90aa15b442b41619c6a0bc40b041a78e8a069a10bc393042d042e487810a83734b74158408f8c6e023a0bfc8ed02fd067e0dc819e8267248c099402b806a00aa08cc74702310aa632f8704854b197c35940158cbe00520aec65f02b90a8e32f855c8543197c2ad415f8cbe057a00ec67d00390a7e33b801c853719e400e415982b200720a7c14f00390a4e34d801c84eb1a7c00e415182a200720abc157003909be34e801c84d7152400e42658de2007212ec6e10039095e36e801c84ab1b6c00e42538d320072125c69500390926349801c847f154c00e423b8dda0072119c545003908be2aa801c845b153400e421f8f021f54481880d0b8e0bdc4294217864a579210ac5ef06bd042e317810a840f043ca12408f882a023a100c44b0a19067e366819e818b0dfc06241ffabe6019a099c325026507f63c4918c83f7130c03341f9873a408a0fbc6f500cd07d63ea8f8683e7043c7d941ef8c92122a0f4c79706b106d620b81b4804f009c21e41e38f2213ca0f0c78b0f8500060008b0e83bb15fc45a41d5834a0e6a0e6c07107b1072e13b9432838f111c6f24119a99a04620ddc3a906c906de3a586968363248412b41a9864e23fa0d2c91f2a8d068e491899a833b0e4c57b41918e9208ba0c3c6490dfd060eb08806682fb0eb40f04177855207a20aac7f502a905c63a4820082db51b4033415b834a45620a9c67b0039053633f801c82931d1c3a480f8828b01dc01880a50f06049a012c0ed0049000e001903a826f000c24a413580062ce2097c0030741003e001800e825b000cac1412980064332093c0030991049600189d48247000c4c6411d800659d208ac0032af1043e001948a821b000ca264109800652e2082c00326a1040600193e881ff000c4f940fd80064b9207bc00327ad03d600192aa81e3000c9fb40eb8006452a073c00322ed039600190c281b3000c7e340c180062c9a05fc0031d6902c600183ba815b000c49d40a580062ed204fc003186502760018af88133000c5fb40978006311203cc003179901de0018c4a80eb000c49c4069800624f2033c00318a10186001894280bb000c604405380061972027c0031831011e0018b9a807b000c3d24031800630f2017c00325ee2f346438bf6805320b4014891f201200a448f8745105a1fa43e48031004e4e4c2ea921d005e5b0c00684592a7900be014891f105a1fa401893930baa1d143e480270bb6155c4718ca30e460a2c0f14029805200c414b882d0fd21d143e4802f08b200342a8811c805f00a4018882d0fd200d43a287c900f236f49238579034d00a601e882d0052248446e40298e8a20b43f487c9004e00c402982db0ed24874027879521a21e5c3be8047007a00a40178623003a4e4c65e88e709a22a2c4e18885038d014e3a2882d0fd21f240138031009e1e548688047005e1e5c014862305da599ca5883ff110a391a027c7e90e8a013a023c745105a1fa43e48031004e011c3ca804f8eca2e2487e40478e8a20b43f487c9006243442308745105a1fa43e490d1007a00bc0188797009a011c3fc892115ae52c4227916f27c221ec16d829b09261da408281370bda04ba023c797105a1d143f487c9005e434401480312726244c44290411fd2599c16d403d805e1d1441687e90f9200c401385ad0b9a4874919402f8e8a20b43f487c90062009c0198913005e011c073402f905a1d14018802f11ca519c416802f11ca5b0c3f4874500620b6c0298764805f1fa441687450066244c473819300521f2401880271e121bdc14b82e9243a00bc3ca90fc805f000c7e390d110f21df43cb84d11516324c4428c3f132e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dec27284e10279029e03c841f0062029415881230f1208944ee8cbb134a517204ac0310132017403c8081014a0ac43c4822512a200c403c825b022a000c65d40818f2e0bfa031c41f03ca089c1408083078637644f5837d1d1e3cda02fc03f013201e400880970fa60adc03b806725e61a9c12d8115025a48545588e8f00be45142f8405f8d4e18d4326804f008e38bc9418270807f004401f82b71b66019a01fc01100be00fc03780a6807f017c3e9803f0d4617d202fc01f00ba01e400886350c9a013c02380312b2203ca01fc01f00221f4c26d803f262217b426d84d300ba042432680470c6a013c2f480790ebe017c18d80a52b2200c202fc0df0c3e24dc7da887710fe397c3918737095212b408e861b05ea0df412d8271001a32c40d589e308be054a01fc4db0022007c3e99511007e096c02f893706320c4c94f807328c2075c39e405f926e38640d1811d001a402c25488e30e5652c201fc4db0062134c49b805d00f2025c4628003007e017c0528789044a416c5328cb713ca2acc03187510102031c03982cb012a17bc0844095926e02540e881d9008e0e1475b827105120e0400688632aea1ce2063c1d70d520256254873d083a384a040c937063221cc94f8fcf03ae1d0a031c4db09a61d943a4806306324a7c468807280c724dc43b8dad05ea0bbc25482cb2821017e49b84b10f2e0c6c7f6804b1b5a0bcc139403f918a136c49b875f0eb200fc18d8fed03d236b417a8966807f1d643af8203118a00c426d84d3126e01e404b80a50f12089482d8a65022600fc43b8dad05ea12a40eb90c6807f0be418c824d00e60df408b401f8022150415b89bb00cd004604b87d3007e096c00b803100c60adc03b80670fb220341068099026e004402e84d9003e01e4040805f0ca20252040c4d900ee00c44e787690102029410194c880bf011c20b809f038a0274460912507d2013c09a80c71a0e28cc3438429084e272a00fd7531c92020c0da401180c60adc033803f04b6083409b8099012e00c403b880d002e027c3e98503024229fc53e8a85150e2b445348e1b12be4984027801f0022017c08f803d01c9004604f85c70a061f5c3ec809d0fa6011c06c81c50022042c38c86810d0e1edc35e86b91182259416383e912e20b64240401f806200fc12d8017013e1f4c03182b700ce025c03b87d90fae048453f8a851c363a2c78c85c70f02083409b8099101a01e474a96b702d602940b1809d013e06f428184c5025e1c6c28987190d0e007a090c20d0132025c0188077101a027c30080a50242058e20b8219036617c2090c4d3024206d2097c59701b1047e097906c8197556cb8b931280c7018c01f825b00621f4c1068005025602940658ef700ba064c01cc017013e013c01c856724c1032e1068017013e08f40c98079009e00e45218e8f15a205a4930826e8077248444087470e92064c1008b1b046e00ea031c031007e096c00b809f0fa6026409b937500ce1a14031804f026a027c00285c114862b44930805d0a9e011c06081c5023d018e01f825b002e027c9ba80670d0a025c09b809900621f4c0028025008e018c0e2831104e2002c1f893e32eb60c9c66180cb0106051c0cc85f70bea491c2bf8579023e1ad447292e7079e146c2db411f8cd2441c38a4025a6f6134c0124063800a17ec04f8685026e026404e87d3008e0c44031832906aa063c052816700ba047c02186bd0d72058c210897512e2262459e8563027e26444d5866c82c70714455816308fe2cf44fc89850605018e04c8047038a1a1404e8079083e00bc7fe89f900c6058c74786bd0d722cf41148970804b533431d937b24ca160c152948702f6084c0124199869a0d4410c80b0819720d441988d716a2003202fceb92a3241b201dc03b06f500fe04b87d3007e017c03380f7056e032c138803100060a340cc877d0f2e0294a9f899700f10a36018812b01ee029411e8079086a0894a9f8ded0f120e14137c05d0a9e011a11ec88102320b9c064419981ca00c477b805d025602943c494cd218e40441be8199072601e20ccc4351e6103ce09580a48197017c03382b701ee00fc04f80970fa600c400180f30196013cb598ab11d1e55447b0828d008e02940b48327019201e20b4c22521f1032e01887d302560294065830d00b905067e280a8820f1d2479a40cb8f12032c52e8cb714d22acc688841d000a1edc13d8602819738dc74a821d00f210fc19680cb1e1503ce01880f700ce066404f40e58e8e134c3b140cb82920dea02fc417192a00fa02cc059155e563a02cc6bb000a20744d58a690b8219bc87887b70ae6050413f82ab05020f0402f89c11396016446989c5156a13a42d0403f812e0c840838031013e026409b832f156a386c55789ab134a2ac45688e8f008e019c46287d3056a0d5407280cb04e200fc11e854f00ba03cc46092eb09b6419c178804e81e701741379261009e18ec78580f3273d032e03380cb0d02170413740cb813210940338137118a027c04e87d3118222ec1f4823d078a0f0c420854f04fe0aac02e81690c3e03c4699911d019632fc0614169865615b42dd805f02d22bb2195d36d11f60b6e2b9805e856b026403c82b504e23ce42cb80a4856b101c03341078642019c09b88c5013e025c3e98107080e105c981827105b608f401883290132) (ReplayFast.packedGroup 6 0x9e401b4121847e095c14f40cfa196033c428411b845a0a7a085c7830efe029204ac2491d4d021612189931d16046cb7f8000803f13643ce801f18cd017e53484c6803f007c0cb8266803f1e7426c870f18ce22047e285f709225d3a008c7d30022007c02f82b700ce1a9c979825b1b6623040968095021600c46d98099010a025c3538077009e26ec02e878113ce139c65b975d15661094ab285bf04e21ad419692eb08160a7c14d823304d6055c66281590322003204ac7d30022007c02f82b700ce025c35388c107d24bcc6d9812d0132096c0428121009e01dc052830700621e0c3e992f304b61a9c04e89bb00ba00f44f384e714ce299465b975d008e257c559842d085e0254242856f12e206fc17541218d4e042e31a8a5f1c9234cc0414107810642dc0b88287219503ce30f863501e502561c595070131017e00f801100be0254083808d82160482009c91f011602342ea8833002621ec43a81db0f2e01b418e41219f76150431a91bb1c5634cc30a91f709f6175439d410b8dc6150431a91bb0be234cc6528e49299d041e3e98011003e017c04a81070216096c48f8b1b28c1042e02780310a82017435a8d0900ce025c04c800311de3de45588e8b12020c8a083c0970fa6004400f805f012a342403387dd0062026408388e7123e096c001818f014a042c138832d04e2013c2a0805d09ce1e24b95815b02c6107430f81290be217cc69984db019e5534061410b809e00c47338ab11d1624040854107812e1f4c008801f00be025468480670fba04bc0838271024204f412d417b8716010c3c484e7120248f45318a651d161b343648d1d0226290413f82d305f6088c4bc4121809e00c404c88c5000623bc7338ab11d165a7c052890100ba17743ca831502421cfcba28e45023201b40ed4107825e013c68480970062002c12d80eb0006150402e84e702f6068c2df8ab11d16041c4f341a3853e19342f887390baa397a0bdc04f00ba139c1968129020e058e3b9972b12c2297420e8a6907be580c14f412f809e3424018812f04e2002c12d80eb0006058c273805d0bba0c5439f87391c8a195c99e416384e2013c04c809702b6041e3be804f0a82039402e8789014a041c0b186cb0b7e2ad411a861f1c5204a20b1c1590535056e13887732e56297465b842d085e29a45598b030b7e271414f829b136214d40bc87b7050607940ac826b058a1042097c04f1a12025c018809910821c1c2a0818f2966017405280470252139c3c48329008604bc00b815b11c6202c4808d4514c6299436686c91a3a044c2b4827f05a60b820adc2c902b61754009413d91c2494c41982c8825f026412d80eb084a5caa090c4790bba1e54b8b9744823f013c2df8e8d1201042e2a0805c8213247c8c88b1b0592458a04ac0110d4e042402f80eb04b60254046808b003e00440188003023e09240858e490395047e2a08010822f0e5cb83410b80ba013c2df86cb15622b441678a0c8213004404a85d5011a017c00f87d3002e247ca308833194621ec43a83150f2e227c03882bf0372104427e82a30b6d025602f801f00221f4c04a87210e3a1c7c12486a70d4a4a7c150854100ba0424085918728c1042e02786b5055203ac12d80970062000c7228f7910ea2ac43be915c82131ad404b86e504ee096c075830f10f621fc018800305de0bcc3be8f7915623a2c3b984dd0f7618640b880f881df0c143b4409580be007c00887d304921a9c94f8541012a3c0c053c4fb04361042051c2c911f902562a080a30d16013c02e8129014e096c07586cb11922ac45688094814f247c16488e08147202c001825b0592247c471405f8022017c00f86a90d4a059202fc0a70022007c3e980ef00be111c9a2848909261754a0085af1186028a079d4d9009d017e0088937014e47fc02f86350c2a1ce469985d509f5017e02f801101de074449b801f01e600341898393094903ce02f801101de07440538937199e007c04683932a3a18345fd8305042612641bc405f8022029c49b80f30e7218d402f40f3802203bc49b80a723fe175439b805f1a6613ec30a40ef814e004449b801f0e7a18d402f89370e7e17549a285db09520c4c05140d98496094c039405f809e029c0088937003e025c0d2825b00be12e40dd9311081a12f409486a50766136c02e873f014a00c40e887890bee5364063d3f90535029e0088db30022007c0d28067014e1df4018825b0d6a025c063821d114e3a82063c01f014e1df43ca80310f2e0134063844706e5031e04b805d002224dc00f87d328c209dc12d804f018e00342ea82570b6a45bca6c929f0c3e3edc09440c784ba536430f8129073a03ba053c01f0fa6004449b80c7014e003418984b910fd031e2ea85b510e9029e04b8031126e022c04486eb04ba1b9c722825b009e3fb418a80a500ba1e24a6c81f90251028e05180a72689028e051800d014f17548cc8164814724dc0e88da6812b49cc018405f803e017c008406386260bbc43d405f887e24dc1c983fb0ede129410d821306260a74301403f8d6a0a6a00fc09700621f4c0088079007e017c8a680670fb61f7404c801f00ba027404a827107de107c053879708f2165c10c80e5020e3f14023804b005e018c05180c7043a09cc18b885108c6013a063c41f1e6e27744f089a5196e0f141e187ab04fe)) (q (ReplayFast.packedGroup 6 0xac435d88c915623784141889083132214095829b056a062408385410376053c15482ab058256441624189910a04ac14d80e7055a0a3415a810105621aec0c482c5147e3a447f04189910a0ab407382b10d76040415a812b05361e1c1bb816d0196224473782ee81cf221415a8189057e1dfc08282ad050e025412482ab29660b041338def01ce2a4c4db8cb705c608f41a94287910a062415f82ad056a057c17189b7050705b41b7818282bf01d415a82bf0efe0cac08282ad04ee059426d82930be2187c4488a8b00ae232417a815f06d2093e01e824e8313221414682b502560a6c3c382ad01920b1451f881513ca0b1c54b80e10e8a3bdc155825d1fa6062212ec101267e0ac211ec325072640440b2823589b601c43a287f303de082e863820b0ed1074626d82930bee3f142f888491932149c11a8082829f24dc192839309724044505816509b61a9464c85f70b123f1404185430ed24d141a484a7094a074414140cb864a0e4c808816509b6282c0658ef70bb20b9200cc937049204840a78a0b0312006464c82130e92533426d8fcf19be4c4418c82cb050e08f42ea800d04ba44da11ec93722de08f439c41898492053c18f8a0b03ae17dc7e2818883af136c269875f06e1062612487690bee1a8c04185db04d646020a7c24903ae103c06981890bee016c0a7431f9416431c07288810e923f1436285f70eb2337a090c2490e8a3f4c090816f09fe0cb2065c3930f2a0c9408c80ca86170e4c19290111416059426d82930bee0c2c08641418282429213bc393064a01b4207960d2d3e0c7a083c635216e432c0388165081a086c49b8a0b0632104416594cd2c3e51440838fc50d4609dc65585ef1ae63b249774381864a0e4c80881650156059c1bfc03d248a09820b3d1250b0e059a055c0ab12f50dde0958325072640440b28a0b09b6326413042678c6a0954063824904cd093e1928393202249140b2824f1faa0a4c699826b0c221eea0c8c3a7043237640698fff0321057e1d382191bb23f1419293ed0b4a0a4c0af80fa81930c941c9901102ca0a4c0644371a99a020ca28436f875218ec32341a38c92132a063c6350492031c2f9406f872a18d47158325038e021c13b800d0d4a01bc30a85cf09f212840d140c784aa38ac0634369852645fa08dc2930476046a0b0c1611fd1024e030809286cf0c8c02242f985f238fa092c43902490d967cc8c76865b08bc3dd42318462048400642298c6a0924753822906590d8e324812c865b18d4124832c86bf18dc09640b5802e0afc15a82cf10160c8c7cc8ad50e8a03844e589c1139e1a0cb2880b486b704b415541858f2a18dc05484d9224a061429985d905490d6627a8faa800f001c31a8e2a86ab0b8456282a885bb2904021822305ba1de21a9c2b505560aa41788590865b09541334195865a3c2c9f187470292020c0ca434584ea01ca1a1c101056a0bd47bc82c6867f09d4149807284fb5ddc13e41cf8bfa073a092c6d11199024e76e845725ce024c092433b904625c421d88ca8073371401c40379b8a00da012cdc500490b366e282cc854b371415243379b8a53120c1cdc50305002e6e2800a8047371401140099b8a002202acdc500a90cd66e2856483ff37140ff43339b8a5742197cdc50fed0cae6e2952c8647371492641fb9b8a07ea190cdc52b450c766e28efa86373714b1843179b8a489218acdc52c6d0c4e6e295ca83ef37140fb416d9b8a05b2092cdc502490c466e293f4840f3714103430f9b8a4102186cdc52d450c0e6e286d883e737140f942ff9b8a329a087cdc5021d0b5e6e282d685f7371426842f59b8a4f42178cdc5211504166e281048203371408042ef9b8a531a175cdc528b50b9e6e2949885c73714a5d42e19b8a52d216ccdc5114503de6e280f681eb371407a40eb9b8a03aa169cdc522010b3e6e28afc815b371405642c79b8a311a03acdc500e901a66e28068858b37145e740679b8a019a030cdc500c10b066e28b9c857f371462642b59b8a30fa158cdc518690ab66e28c548557371460542a99b8a306a151cdc508350a6e6e28bb6851b37145f241f985261fb40fc41b9859217540dc42278c6a089a144c7cb166e21dc171831c85070c4c006415b82a235ac0ad427f8f125362139c1d1089212aa137c4ef04a1053e269814e83671e34b12416182c20c1471a4157847606cc14d81570019099e14f829b21ba0f3212bc4350585094e0088ad3012d0936374946105924cb2125d1c90061070e0e183ed08fd090e08a88ca847b095c41f423584d61622118c15704ba0a6a114c2551e16052430b422784aa1852028c2ad00a108360a7829a80a3014442b420b843200f2016c299005904ee4ee880b134a4bfa01fc13b007d080634391da83f308b400e815b82b6055c41741e9812e004416141e588b205720edc6b70d7630720dfc57b0545057e20e95dc81f70c941ba932d01f6003493e80f98826020c2f6861106e101be0378325041617dc26780f9167602e4a40815e81bb08c406e41bd812e004400182c2836b0ac46328098836708fc14f41ab8af20a8a0d1d4cd25f2020a0cbc22d0f9d064610c8ac90b49058e1a68e83299900ae0158c8482b705440978fa302b104be117874b0f9104b6160801e80431a14010403780ce017403b809f01ea04d407885c70d0a) (ReplayFast.packedGroup 6 0x1dfc0198051008a043c05082a900260aac31388911516324c2cb868b0619028600080510066004c32086e501a234dc9bd93810c2a214425b94cd01da0284248803d042101163048044818f07641d489230896085c5ed40b5843225ec05a82d705d102d61ca80dc8147248c13b807d82ca01c40f7406f8c6a36fa022c64d01a20ea40ec8133027202840264033910a00cc0288001051a0b040c1806f063634ec15a82bf0efe03d44488a9712be2a5470d8a8b1386324c5498d5f1dfe0ac4167801700fa0b1418683371fe6199c23f81c305520fac1af80b5008a0aaa03ec2b5057e1dfc1678017064a01f414d81d3055611dc1b3407d859e038a037c46b056a0afc3bf80f511222a5470d8a8b1386324c5498cb71dfe2a3453482b1059e005c03e82ab063a080405182c506ca01bc19182c7055e48a4a0f9205061101be070806e81470ad4192809108ee087419181f680fb0ac400b84d900fa0b147f982a906be449431b8167167e0a9203ec2b1002e0c941c9899d03a6404406a8165250a059c154406f832211dc01e80e529990166b4f951d17f600f410980e5010500ce00080f500a2005c44282cf056a0afc158877f00b234ec0308013055618b44488a9315162a5477f8d5f1386386c022926110160c8c15480e10e8a00ca02cc885056a000415f877f01ea165c1b7801305360aa40b682ab00122244a7f82c480270344328911080130c9408c88828003014444282b5051a032c004807d05361e1c037854100020c3418789e1196e0162000c2c10556010c31982b50f0e1c1c69d8029058e210400b800705520ccc0bd880b1042207c0008a0f0ad2067c51e8c708003005c15482b506660c9416082ab0c661e1c0148ce513861ddc1778d05043a088435a80d500020dec25782c909fa17542db81ab037e004a037c88500fa014400480cb01461a2c037830e8147195c29c407d801222140658d3b056a01442cb82c10f2e031c16283370a820aac03e8463055101f648f86e52c96028a004c885019634ec0288029058e0a3415a82cf002e04dc15880db05361e1c07382c10636060c0ff8a9315162a5454b8d7f196e324c4e18e031c36257c9cd8f3900120aac021816b24c20704239819b0846419478381308013060c18d82c1056204dc42085030f2a050415486b718e21afc03e800881cf221406d829b0562032c09b82b500a2005c07382ab0c5a25cc5458c9313860c3493082590551039e3ca859881b7221415880cb026e34ec15a80510b2e0b0418d818304321e5c06d82ab00961e146f78a8b152e324c4af818f066e28ec16940db8f2e0b0469d828d002e074c162814128ca0aa2065c885056a014406581a5058a06ec160812b05361504155959101af041c15440cb88d6221415a805100520b1c1468841002e0ac406582ab0f0a18b4095829b01ce0b040218125058a089406d813d13c20d7406b8431137e28440c2413d808618b43c28d7f1abe32dc12881e325424e6c59740db8d7a036a06bc62d2b220aa411280430f0a0d741b084310866035406b813d0eee298c5328d1d022606169508251165e078a09eca691356001416784dd155a187414086b503da1ed42e090f1040a0b6a092c2b10c5a0ad43c28017012206c410e812481cf0aac3168785002e039c162822506de0496b0082a881cf02444ce81b1043a035415483332365032e15882b5002e1824160812b0536012406582c5030a3f2415440cb8362032a063c91f049a04f2003c91f0372001a051c6350c2a42dc5058a0080df0424326891f0dca4dec6dc861480b3247c37286351a6e185402c95a9035e13e46ea80a3039d016637286351cfe372430a405180de03ac44282b5051a0ab4170805906560afc0f9877f136e2ac45598ab70c3e3a2c6f08eff12be1bcc3b980510b2e04b41304051857e1dfc69d82cf0536081c5b19379060e088c4e8858f0a0a0fb436f805080b32214156806f05c234ec14682b501d6031c02c82ab0f0a039c162812505360c341878225102a03144f285fb1bda0b1c1588335152e202c0708745216e432c6f7821b0582104406894cd05fe0d42092c06f110a0ad406380eb051a0ab417080590556039c3c283570b2e0bc416095e91ead039e420818f01ce0a6a02cc2b5059e1e542a084d9056243f417882c700b20b0a073c787055a03ac0738def04ba1a2c16040e78f0e0b8469d828d15262a2c6bf8d5f196e015c1428355024a44143948ac5041e1ad419a86150582137431982dc818f221415a806f018e039c3be87850f0e0aac14d8541028205f418b40e7910a031c16282ad00de0b8414682b501d6039c17882c71eae20541618ab105361f4c6f085970e1e0982073c0c7110a0ab403782e1056a03ac070874506ae3bdc18682ab061e3a3c4f28ab1152e039c12e40c7910a0ab403782e11a760a3415a80eb031e0a6c3c395fb05e20b1c733972b15623784448861f0a720aac19980c704b904be8c9873e81cf09542fd87071eae3f8c6dd880b105204bc3e587c907f208b411f818b001a0a5414580d9041a01ca037c885056a062415f877f0656041407382ad051a099c03782c505c641f46f68ab1044a378414d83630b2e09861558def058101be44282ad01ce0624082832b056a0afc3bf82670d160b0403782a9265618ac423406f872601bc724826084cf))) (q (q (ReplayFast.packedGroup 6 0x3d8409683fb02be0e4c8ea80e301a202cc86580590e4e1c9423440d7910a00240008f61025a0a6c15a82ad01b2036c162822501ce0bc418882670d96035a073c2b500023d8414d82c5044a0fec00483270e8a038411c8ef72c1e0b3410182e906a1036e06c8885001200047b0812d07f60ab421f91d5029e2fec50582671f8a202c01582f081b3024c00040d187f647545fd951d02ca4d5410980af052609ac14f40cf8012000419383fb1ec20e4c8ea8bfb1ab60dcc1a580b302ca1a847e288250426167407c8075112d0336134800081871fa43a291e106ae056c00e80c302ae08ec0a68579248d032e31a90b70d4102ce038821b2491020610c87970102137c50580d31f71026e31a90b722720ba410d86a08127330c0a38fc500a617da045c0011ec202e4000804b07f60024a8e8393087e4d54182809b06f1007600e8403064e056c1f2801c810f02b4097405b864e07e40ad92472c0e4f540ab8291068900b61fd81a9088600b2025c441052e180a011c02901250026059888500b6002404582b4801322141548009004604c4025810f010d022e442805b0552165c14d8023058a53fc06540879122004c31382aa804f022c01240238046012c44282bf001234ec2cb868b0026043414d82b105560c1c71c40238fa604640258885057e002400085970d16083c3ae80870026043415885ff00460aac0ed868103c1008e1938397001611541ba81df27860b7c01195f70662009c0bc815c8167012c059817d036644f2029c29304ea0e92025c0010096254444282b50096005c442805b05520ac435b862300020c9c029829b0052002c1628787044a287c065c0130555016e000832705d9012e02d804b110a0ab400480eb056a004c15580cb05520ccc31382a70d160c52065c04b0116000202dc04d00972214000832700a60024086829b00960ad415887870026009415582a904ba39bc930404b80020c9c0298009110a043414d804b05561e4412e8a8b00ae2a4c65b805b010e01a415680eb062a0bac46587451016039a061c069064e1d140ad91e101ce091411d87c5029902e619387450472583c6b8408b8c8203449bd80cf09b6552a02dc7e9141610140a880cd00b64672043c11702321d7414985fe80a70eb410c82472715007606c801c809701a40be832700a61fa43a2804b02b6036c07380c30cea20ba029c06900a61e540be8327010e1d1c3a48b5502b2073405c962f01d203b4923977d03ba0b42043c7952ab65c5c923807302a2033402d962e80a70464aad8116809b0924a59401d864e056c00e8231045a5d82025c15b053246943a692470fda065a004d551000322140258009000234ec1c782c08097165c00081250013012c0008009027900ee048844b064a40440b28a0b09b600ec07740098096000444280090271012e02580010b2e04ca025c04b0b2e0754000837d089649f41928091133a4044043897b03a6050c0658fc5010617ac12f80fb00a6492c4918272809700040268125000201342cb802f06fa08644bd81d32d3e0b5c20880d30096020c0f382a2809b022c000804d027b221409640e58d4a192489285d7030e068c6998fef04261284a8e405582ce0da2026c08b01ca00041be8609009a04f41b7888500a904f60ec8d9080ab015415a408b827a022c000853f026504f6b4f9311081e25ec04580e506c608f47e284db0196082c31a87d305b252ac4428353058e017e02f8a5c811700042cb808b02672214099408b8b2e039403a81d32d3e09dc988808b00a6032e4bd8fc509b60ae4105408bad3e4c444bd8325038e032c04593f9019603941c08293046608ec0a9413985360e1c1624133858a0e24160412d85360e4416040e5800203940968885026334ec1c182c4825b0394000818f024b2214086cd3b071a0a6a073c7c90f960a24116823f16264e4a072c001110a0394160839107120a6c0c782c481cb221400080e5058a0e1c095829a81cb06ec4428609031e0aac158862d02c21d7417a9311000a0bbc18584db146a04344d58cfe81c7092432481a30be217cc26a93fc81bb095449b86350492089c7fc8d73194a17c2028c0d11bb2086c19f805102c6103c18f40db8f2a3dd2065d743033902fe154862b0eba0b02022cc990ec61da4b3d929f0bee17c404186a3068e0d242a5804481430ea4326864680a317dc2f9875f09a60722022c5a9230100ceb3d86a3068a17da000c0a1110a0ad401982ab008a0b04154805100020afc3bf80bf021e37bc4c58a9301be32dc16295fb05cd02fe15a833305560aa431582bf0efe02fc16295911ea20a6c51c8cb703220b9a05fc09123722672019c885008a0284154805100020a3401982c1017e34ec15f82b50efe18ac08788911516324c71782c5152632dc77f8649025a136414d80492bf60c8c1898f6b16c502fe49182c10c560afc15a877f0c92028c16280df025a136414d804902d208944f089e3236632dc4be84dd0de61814295880b0d6a174418188e28143221402282c100020afc15a877f051a00cc02880a1055601bc69d810f1bde2a4c5458cb719261b9415a86351a6e185406a84dd1c5a0c4c162818d1c563f4c0e540a1800200cc028806f0dca18f47b88d370c2a42dc27a81ef00e20d7c05484d91f8a020c29e86a3017e0dac15e8170808b000444282bf056a) (ReplayFast.packedGroup 6 0x3bdc00e8001003602040529551008e1d143f48ef700ba010c01887890032096c0838269013e040403c86bb044a0e14015880b105e23240168ab1082213bc463402b864e1f2401590d10c364f84808827c80370004138825b0062014400d809901d6399c5588e8f1d16012401f8033009d0126000825b084a07a2019c0010132006412d8357014a048c0248635009a38ac417401b80120004028801904b600c4095801b00660294027809702fe027c2a080a100ba0156094827e80a30004138801904b600c400187450fd20d5c77b80a500ba00cc04c80eb084a014402784e7158a0a9c55880f102523a3c345812280a3000412d8003006602641ab80a50fd21d1440582710032012431a80cb216e086c20894cd009a0bfc07e404d8fd2032c10d8411299a423c3a2808d0bde0d4415d87ca80930024000809f004a1aeca078046806700043a287e91dee006412d803100360076027801d00021d143f48ef700ba0d5c05280a1029e011cac88078803b0004004804f0d96017405b809e803700041388377020e0dbc03c809f0202006c02340198126000412d82710032026421280eb003a013c01880331cce2ac474581e9007f00043a287e906ae3bdc052890100b900ce004800104b609c400c8099084a0fbc00e804f0062202c00187450fd20d5c3e587c91dee029413d822d00ba00cc3c484e7098a01040268249008e04a48778a11141e26946a9803f078d010603480408033000412d8049000604ac0528271003a00c40648079086a08940288ded01ee150400c405180020df41c28051008d01263f487451fa605bc269822f2cf64a6a00ec00104b6012402a80c30006025c0758031010202940ca824300f22ac4745801d20b50156000804901d6026412d8271084a06f4004800104b6012404c8271084a0fbc07580310e8a1fa41ab95fb014a01e40da8123044a04ec6f64049800204ac052825b0062032406e836f00f2027c0808047044a001400d82711ce6025c00880030f6229ac7458775003b09943c4814100b9006e000812b014a0e14018822508d6096c420843506ba37b44f08e8f0006209c4148d7f15621d143f4806b1dee01ec02e89d90f1201fa00ac0010139002603380018012000444282b50efe1e1c15f8081053500264428001003a0024193801500ae002c024801b0552220c02a8fc50331006e442805700920c8c00a810f0002007400582c500120b0469d838f056a4b6406f801b13160a6c00f82aa80ab000492384db0806043c00482c11a760e3c193888301963f140c180a90bee22443408a951c360c82024c8850002007402b800b058a005415a800901020a6c03180b1044a491c20184db0ffa326402482a907e2239c02a40498002005402b808100c6491c26d8885056a007400582c5053608940048049058218ac06f959123660aac26e87952e1d015600482c100025d6c0658055010607ec1018dd880af39cc0004015910a0ad4000801d088a3d8400a8603053609ec02b82c700160c8c1628e950cb22972031c001003a002c00480b10166005c193819901fa034c109806305aa07940574063802e0c9c1ef83e1053a02bc044815c80a70c9c22a805280b7491c202823480b30c9c22a8c63159e35c49e181ad2aa5015e22283fb064e1d14029cf771ae1005600e89210052000422286031a96005c004805302ea06847b68a0b002a05742268063053a020cabd405387f60c9c25495c506323e340f8835101a63f3a00ec885055a002416082b500a634ec1c7801d057e015c1628315136e2c8430f863306b60a6a02bc053003a02b444282bf00120b0469d838f01d60ad41568001019a0b1c02b805900b6022c15492d904564caa045c00900020c9c065863500e2100c10d83511f8a022c01e8215065d022e19380cb0806086c1a88fc50c6a38ac0389021054250341ac808280b7074c1ca95cf0556032ca2b82a880af033400e8009110a0b040298d3b071e03ac0008057012a08a415581eb05cd015e44280cd00120b040298d3b071e03ac1568001030622445458057032a0d0a00ec05301d6221469d82b5055a00240008081003a0b14058805b056a0004040829b058a0894004874501c208e477b960f059a080c1748dd8803b007400488850582014c69d838f01d60ad415680cd058e0bc402c8541055637bc31994d915262a2c1548cb700ae1dcc46484dd0d6a3c0a02cc885055a00240c182b1112208acac7401d8002020444280531a760ad41568059058a007402dc2c705d63a3468c401d8012000402d801d062d0166000805301d6221469d82ad00120b04739819505524b645498a8b196e015c1a985410685014e44282b5055a002416080011ec20a6c02980f7020a053c2a08107058a0aacac882a880a7221400480011ec204b414d82b5055a0b0406b832b00a6099c02c82c5044a022c16382eb062229745328cb70da21b3c534811313ca2a4c559833b000a0bec4d783610f6e05dc0888250811700047b0874501c2022c11c80450196583c0eb815480b3221415680d7065600240008f61025a014c133804907f60ad421f91d5047a033c0b282c7055202fc07294d90555014e06b8885001200047b0812d055a0b0402c805305d632dc54982fb1bde060c04a82aa80a70004070804b0116055c08d80530bde00ca02cc0090002)) (q (ReplayFast.packedGroup 6 0x1c02c805300b60182006c009000a0004006805d000e026401895fb012e087c04f868b0022013c05a81fd0149004600780111a6d003e0018009000a0004018825b1026003402e8781000e0264087800f04e209a415b8097043e027c00980a5060e5dbc0fe81f514fe013c35a8e8b0c6a52dc30a40138012001400080030062003402e825b001e09c41348097043e027c34588130f02001c0878395043225ecb4f95cf2492034c7e280cb253e432c02785ff01e63a142c0857b0d6a021c0a6400f80060014000825b0062204c0038099021e57ec024400d800600140008325000e0264087803103a602940858307001a11dc04b82f704a500360008003001211dc15b4007800200c4003800f012e00340098001000a002402e801906da013a00cc0050002002402e821f00de027a009c003000200140048079012e203415b801b014a042c02f8e94801b002400180050002003c04b800700620e4c4ce844b01220354009805d043e027c49180c7008e003401e9245046e0bcc47186b50dca4a34027400d92460e4c225821704e6267419281c712d625ec93e800d0b5e53b42d987ba8027000c00380a3000a000400180090062001c0e9810b012208740078017013e004c09a8103024d004e4ce80118292265a007c001000e005c01895fb001e013c008805d205600040018009000a027c07a80208023000403c80170002002402780190026027c09a804701820a3c734400f800600040048005000e052c04f8745006257ec03c8191014a0894085836f1106011ca66808f070a134c0db805d007a1d8c08e80430ece1eb43e9820306720d0419e825102c613bc0c08a7f05f2128a003c00300020014004803104b60414409800700ba1e040088079001e0adc04b80251ec2007405240258002001403c881304ae09c2007c003000a00040088079001e00c4003805d0f02096c40981050322029411280252c76013a012c0030002001c018805d001e064401e815504b60004004800506de032c023809f0d761a14032401180060004002800f000e0174018825b102604140088e27009d00460018393000e02ac1bf400f8002000c00480050062001c02e878104b6204c00782b7012e00440528025003a01e2012c001001e001c02e8031004e009402740278006001c12780118006000400280090062001c02e800f012e087c04f825b056e04144098f6104e20094027801104ae01e2012c001001200141b6809680235a7c20680ca801f002400280010062001c02e825b001e013c9918121013d003e0028001000600c40c880a52bf601e41128007007a096c4098105000201e41b787ad008e09d41c2800f0096055a003c00300020014004803104b6204c0088079000e0adc04b801b014a042c00ec05f20b5006e001801e800f001c00cc0030e8a0d8c26c8649008a59ec7ff929f01a617e2008c00707260c94808807c800f001400480010062096c409809f02fe001a007c00100f251fc1384007800a0024000800700f2027c018825b1026004c023800f009e04d40608f831541003e002800300021364018825b10260d7c1b48637015202943518b3f044a1f4c7ff814500be025a003c00300ea09dc0b280090002000c00284d7013e00c412d8813020a004c0e981d106d20a4c02380c1014a042c3e987f3009e04d42fb8f43012e559405d82fd0b363a84558822104820212002c003000201da001c001000e013c0078005013200c42a0805d002201e40018047005e564423180a5083e0062001c001002201e40188007009e003c2a0805d09ce001404c800312a2165c13894fd0149006604082708023003c0848002800f000c007891f07e21b940028541019618d400387ff0c2a592c053400f8002002400280990006005c018809f026e1a14007804f026a09e451a8a4f24c201740098001026a027c02380c11d31003e00080090006005c04f8685000a04dc04c8029002200c401280470652003c03c801504e20c9c0408cc3014a02c47e28225069e0d34054820307d201744588789008609bc5514015801256bc8f8400f800200240028099013e07141948003002e1a1409b80310052025c008800b031e09c405291f107de2a9454e8aa914da1a444d1895f27622c146e08b0905660c0400a8001003214ec561813f02e60f2405e800e803319b41e087b4800b0004018812b014a001400181a500f20064027800101421504023959100b9001600080030032006c09580a50062007403c8009000204d40278017013e1a1400285c10072290c02e8e8f002605a4023401d872600ea00dc5cd285900660c980038012000400d801904b600c404080a5003a03ac013800302fe027c2a0805d023e0024000825b0032009c001817f013e007400d8081064e032c03884030ffe086c7dc80fd0d4617bc046402780020074075801b0102029400c825b00621d143f48ef700ba1e24013804f0d96139c015802d10163a12016c001009e1d143f48ef72eee00d494f9057034e04a420e82a68057000412d86cb0e8a1fa477b805d01d6027c020926110164142013c0010062006c04080a50fd2007404c801904b6009c1348079047202c4b07809b018a027a00ec0090002006c04080a50032096c0189551003a025c001817f013e1504083805d00aa013a00ec0010032096c01887450fd2) (q (ReplayFast.packedGroup 3 0x25c40682b70016001c087825b022a0b0a007c009000600040028097056e002c03c80070132043c125400d80060024000800b000e003c0008003001a1d1400580070432165c023802f002201740098015009e005c138832700b606641a580d30f5a08d47ff807304da08241744017800200c400380990016540c03c4015819618d40368aca80270024001800100ba002c03c80070132043c04f8013002e1a1401b8015004609c2009c0030002001401887810016001c087825b022a204c13188ca80231e74634400d80020024001800b000e0034007c0b901fd00363e9874504321044b10400b8006003c006800b0e8a) (ReplayFast.packedGroup 2 0xc0008005001601e4018800d012e203400780a5003e165c02e80470f02001c027812901be11ea003c001000a000c00480070062003404b800f014a007c02e821f013e1e0440682b70c6a1b9430a84dd00be3afa003c005001200040018031001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465293 : (runProg 6 (evenMask 217) (s2465293,get4 s2465293 0) p2465293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h90 h105 h106 h114 h115 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2465293 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3620,Z840,Z840⟩,⟨Z1511,Z4105,Z1511,Z1511⟩,Z2188⟩,⟨⟨(R u71 Z303 71),(R u121 Z2943 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3829,Z1022,Z1022⟩,Z1611,Z2329⟩,⟨⟨Z524,Z3277,Z524,Z524⟩,⟨Z1174,Z3937,Z1174,Z1174⟩,(R Z1798 u115 115),Z2432⟩,⟨⟨(R u70 Z674 70),Z3413,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1381,Z4013,Z1381,Z1381⟩,(R u70 Z1947 70),Z2653⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2819,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3666,Z902,Z902⟩,⟨Z1536,(R Z4134 u115 115),Z1536,Z1536⟩,Z2228⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z3875,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1629,Z2363⟩,⟨⟨Z554,Z3299,Z554,Z554⟩,⟨Z1213,Z3955,Z1213,Z1213⟩,Z1837,Z2464⟩,⟨⟨(R u71 Z714 71),Z3458,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1409,Z4033,Z1409,Z1409⟩,Z1979,Z2691⟩⟩,⟨⟨⟨Z141,Z2859,Z141,Z141⟩,⟨Z956,Z3735,Z956,Z956⟩,⟨Z1562,(R Z4157 u115 115),Z1562,Z1562⟩,Z2256⟩,⟨⟨Z448,(R (R Z3209 u122 122) u125 125),Z448,Z448⟩,⟨(R u70 Z1097 70),Z3899,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1685 65),Z2388⟩,⟨⟨Z596,Z3315,Z596,Z596⟩,⟨(R u90 Z1303 90),Z3975,(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R Z1877 u5 5),Z2486⟩,⟨⟨Z752,Z3510,Z752,Z752⟩,⟨Z1442,Z4067,Z1442,Z1442⟩,Z2022,Z2738⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2890,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3789,Z986,Z986⟩,Z1582,Z2278⟩,⟨⟨Z490,(R (R Z3260 u123 123) u125 125),Z490,Z490⟩,⟨Z1132,Z3919,Z1132,Z1132⟩,Z1749,Z2412⟩,⟨⟨(R Z631 u69 69),Z3341,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1346 u25 25) u59 59),Z3995,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z1905,(R u114 Z2586 114)⟩,⟨⟨Z790,Z3577,Z790,Z790⟩,⟨(R Z1477 u125 125),Z4086,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2060,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3642,Z872,Z872⟩,⟨Z1516,Z4110,Z1516,Z1516⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z311 71),(R u58 Z3063 58),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3854,Z1032,Z1032⟩,Z1616,Z2337⟩,⟨⟨Z532,Z3281,Z532,Z532⟩,⟨Z1184,Z3941,Z1184,Z1184⟩,Z1820,Z2439⟩,⟨⟨Z682,Z3425,Z682,Z682⟩,⟨Z1385,Z4018,Z1385,Z1385⟩,Z1952,Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2824,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3686,Z916,Z916⟩,⟨Z1540,Z4138,Z1540,Z1540⟩,Z2232⟩,⟨⟨(R u1 Z379 1),(R u58 Z3175 58),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3879,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,(R u106 Z2368 106)⟩,⟨⟨Z563,Z3303,Z563,Z563⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3961,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1846,Z2469⟩,⟨⟨(R u71 Z723 71),Z3472,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1413 90),Z4038,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z1994 71),Z2703⟩⟩,⟨⟨⟨Z188,Z2866,Z188,Z188⟩,⟨Z970,Z3756,Z970,Z970⟩,⟨Z1566,Z4161,Z1566,Z1566⟩,(R u106 Z2260 106)⟩,⟨⟨(R u106 Z454 106),(R (R Z3232 u59 59) u61 61),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1103 70),Z3903,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,Z2393⟩,⟨⟨Z609,Z3319,Z609,Z609⟩,⟨(R u90 Z1312 90),Z3979,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1883,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z761,Z3517,Z761,Z761⟩,⟨(R (R Z1453 u25 25) u61 61),Z4072,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2033,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2896,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3803,Z992,Z992⟩,Z1586,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z501,Z3265,Z501,Z501⟩,⟨(R u71 Z1146 71),Z3923,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1758,Z2416⟩,⟨⟨(R u6 Z642 6),Z3375,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1354,Z3999,Z1354,Z1354⟩,(R u6 Z1918 6),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3591,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1481,Z4090,Z1481,Z1481⟩,(R u106 Z2154 106),(R u114 Z2780 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z878 114),Z3653,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨(R u90 Z1520 90),Z4124,(R u90 Z1520 90),(R u90 Z1520 90)⟩,Z2205⟩,⟨⟨Z315,(R Z3077 u59 59),Z315,Z315⟩,⟨Z1039,Z3861,Z1039,Z1039⟩,Z1620,(R Z2355 u42 42)⟩,⟨⟨Z536,Z3291,Z536,Z536⟩,⟨Z1194,Z3945,Z1194,Z1194⟩,Z1824,Z2455⟩,⟨⟨(R u7 Z694 7),Z3433,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1395,Z4023,Z1395,Z1395⟩,(R u7 Z1967 7),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2836,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3696,Z926,Z926⟩,⟨Z1545,Z4143,Z1545,Z1545⟩,Z2242⟩,⟨⟨(R u65 Z402 65),(R Z3182 u61 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z3883,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),(R u106 Z2374 106)⟩,⟨⟨Z575,Z3307,Z575,Z575⟩,⟨(R u121 Z1258 121),(R Z3967 u115 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1850,Z2475⟩,⟨⟨(R u71 Z730 71),Z3489,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u90 Z1417 90),Z4043,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u71 Z2002 71),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2878,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3760,Z975,Z975⟩,⟨Z1571,Z4165,Z1571,Z1571⟩,(R u106 Z2264 106)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R Z3236 u59 59),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u7 Z1116 7),Z3909,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1725 114),Z2398⟩,⟨⟨Z616,Z3324,Z616,Z616⟩,⟨(R (R u90 Z1320 90) u122 122),Z3985,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1890,(R u114 Z2570 114)⟩,⟨⟨Z775,Z3543,Z775,Z775⟩,⟨Z1459,Z4076,Z1459,Z1459⟩,Z2042,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2903,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3813,Z999,Z999⟩,Z1595,Z2304⟩,⟨⟨Z507,Z3269,Z507,Z507⟩,⟨(R u71 Z1153 71),Z3929,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1772,Z2421⟩,⟨⟨(R u6 Z653 6),Z3382,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1369,Z4005,Z1369,Z1369⟩,(R u6 Z1924 6),Z2613⟩,⟨⟨(R u65 Z824 65),Z3598,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,(R Z4096 u115 115),Z1490,Z1490⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u114 Z2784 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2814,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 (R u90 Z886 90) 114),Z3660,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,⟨(R u90 Z1526 90),Z4129,(R u90 Z1526 90),(R u90 Z1526 90)⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3098,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3866,Z1048,Z1048⟩,Z1624,Z2359⟩,⟨⟨Z550,Z3295,Z550,Z550⟩,⟨Z1204,Z3951,Z1204,Z1204⟩,Z1831,Z2460⟩,⟨⟨(R u7 Z703 7),Z3439,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u90 Z1405 90),Z4028,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u7 Z1974 7),(R u114 Z2687 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2847,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u115 115),Z3721,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1550,(R Z4153 u115 115),Z1550,Z1550⟩,(R u106 Z2252 106)⟩,⟨⟨(R Z417 u105 105),Z3204,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1089 70),Z3895,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨Z579,Z3311,Z579,Z579⟩,⟨(R u90 Z1297 90),Z3971,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1866,Z2482⟩,⟨⟨Z745,Z3500,Z745,Z745⟩,⟨Z1421,Z4047,Z1421,Z1421⟩,Z2011,Z2729⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2885,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z980,Z3764,Z980,Z980⟩,Z1576,Z2268⟩,⟨⟨Z478,Z3247,Z478,Z478⟩,⟨(R u7 Z1124 7),Z3913,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u114 (R u106 Z1733 106) 114),Z2408⟩,⟨⟨Z625,Z3333,Z625,Z625⟩,⟨Z1330,Z3989,Z1330,Z1330⟩,(R Z1901 u69 69),(R u114 Z2577 114)⟩,⟨⟨Z784,Z3550,Z784,Z784⟩,⟨Z1466,Z4081,Z1466,Z1466⟩,Z2049,Z2757⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2908,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3824,Z1003,Z1003⟩,Z1607,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z516,Z3273,Z516,Z516⟩,⟨Z1163,Z3933,Z1163,Z1163⟩,Z1783,Z2427⟩,⟨⟨(R u70 Z667 70),Z3388,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1373 u123 123),Z4009,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1940 70),(R Z2619 u59 59)⟩,⟨⟨(R u65 Z832 65),Z3616,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1507 u26 26),Z4100,(R Z1507 u26 26),(R Z1507 u26 26)⟩,(R (R u106 Z2169 106) u122 122),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3632,Z845,Z845⟩,⟨(R u90 Z1512 90),(R Z4107 u115 115),(R u90 Z1512 90),(R u90 Z1512 90)⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3830,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1612,Z2331⟩,⟨⟨Z525,Z3278,Z525,Z525⟩,⟨Z1176,Z3938,Z1176,Z1176⟩,Z1799,Z2433⟩,⟨⟨(R u70 Z676 70),Z3415,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1382,Z4014,Z1382,Z1382⟩,(R u70 Z1949 70),Z2654⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2820,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3670,Z905,Z905⟩,⟨Z1537,Z4135,Z1537,Z1537⟩,Z2229⟩,⟨⟨Z368,(R Z3104 u122 122),Z368,Z368⟩,⟨(R Z1056 u69 69),Z3876,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,Z2365⟩,⟨⟨Z556,Z3300,Z556,Z556⟩,⟨Z1214,Z3956,Z1214,Z1214⟩,Z1839,Z2466⟩,⟨⟨(R u71 Z717 71),Z3463,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1410,Z4034,Z1410,Z1410⟩,(R u71 Z1988 71),Z2693⟩⟩,⟨⟨⟨Z161,Z2861,Z161,Z161⟩,⟨Z957,Z3737,Z957,Z957⟩,⟨Z1563,Z4158,Z1563,Z1563⟩,Z2257⟩,⟨⟨(R u90 Z450 90),(R Z3210 u122 122),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1099 70),Z3900,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1687 u105 105),Z2389⟩,⟨⟨Z599,Z3316,Z599,Z599⟩,⟨(R u90 Z1306 90),Z3976,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1879,Z2487⟩,⟨⟨Z755,Z3512,Z755,Z755⟩,⟨(R (R Z1450 u25 25) u61 61),Z4068,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2023,Z2739⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2891,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z3791,Z987,Z987⟩,Z1583,Z2280⟩,⟨⟨Z493,(R Z3261 u125 125),Z493,Z493⟩,⟨(R u71 Z1139 71),Z3920,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2413⟩,⟨⟨Z633,Z3353,Z633,Z633⟩,⟨(R Z1347 u59 59),Z3996,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1909 6),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z791,Z3578,Z791,Z791⟩,⟨(R Z1478 u125 125),Z4087,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2061,(R Z2776 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z873 90),Z3645,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨Z1517,Z4111,Z1517,Z1517⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 Z312 71),(R u58 Z3064 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3858,Z1034,Z1034⟩,Z1617,Z2339⟩,⟨⟨Z533,Z3282,Z533,Z533⟩,⟨Z1186,Z3942,Z1186,Z1186⟩,Z1821,Z2444⟩,⟨⟨Z686,Z3427,Z686,Z686⟩,⟨Z1392,Z4019,Z1392,Z1392⟩,Z1958,Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3689,Z921,Z921⟩,⟨Z1541,Z4139,Z1541,Z1541⟩,Z2233⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u58 Z3176 58),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1067 6),Z3880,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1638,Z2369⟩,⟨⟨Z564,Z3304,Z564,Z564⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3962,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1847,Z2470⟩,⟨⟨(R u71 Z726 71),Z3477,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1414 90),Z4039,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z1997 71),Z2704⟩⟩,⟨⟨⟨Z189,Z2867,Z189,Z189⟩,⟨Z972,Z3757,Z972,Z972⟩,⟨Z1567,Z4162,Z1567,Z1567⟩,(R u106 Z2261 106)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R (R Z3233 u59 59) u61 61),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z1105,Z3904,Z1105,Z1105⟩,(R u106 Z1721 106),Z2394⟩,⟨⟨Z610,Z3320,Z610,Z610⟩,⟨(R (R u90 Z1317 90) u122 122),Z3980,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1884,(R u121 Z2531 121)⟩,⟨⟨Z763,Z3519,Z763,Z763⟩,⟨(R (R Z1454 u25 25) u61 61),Z4073,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2034,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2898,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z993,Z3805,Z993,Z993⟩,Z1587,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z503,Z3266,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3924,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,Z2418⟩,⟨⟨(R u6 Z647 6),Z3376,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1356,Z4000,Z1356,Z1356⟩,(R u6 Z1920 6),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u1 Z804 1),Z3593,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1483,Z4092,Z1483,Z1483⟩,(R u106 Z2156 106),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2811,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 (R u90 Z880 90) 114),Z3654,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,⟨Z1522,(R Z4126 u115 115),Z1522,Z1522⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3095,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3862,Z1041,Z1041⟩,Z1621,(R u106 Z2356 106)⟩,⟨⟨Z537,Z3292,Z537,Z537⟩,⟨Z1198,Z3946,Z1198,Z1198⟩,Z1825,Z2456⟩,⟨⟨(R u7 Z695 7),Z3434,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u90 Z1402 90),Z4024,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1968 7),(R u114 Z2684 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z3716,Z929,Z929⟩,⟨Z1546,Z4144,Z1546,Z1546⟩,Z2243⟩,⟨⟨(R u65 Z405 65),Z3198,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3884,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),Z2379⟩,⟨⟨Z576,Z3308,Z576,Z576⟩,⟨(R u121 Z1260 121),(R Z3968 u115 115),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,Z2477⟩,⟨⟨(R u71 Z732 71),Z3491,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1418,Z4044,Z1418,Z1418⟩,(R u71 Z2003 71),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2880,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3761,Z976,Z976⟩,⟨Z1572,Z4166,Z1572,Z1572⟩,(R u106 Z2265 106)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R (R Z3237 u59 59) u61 61),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u7 Z1118 7),Z3910,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u114 (R u106 Z1727 106) 114),Z2399⟩,⟨⟨Z618,Z3327,Z618,Z618⟩,⟨(R (R u90 Z1321 90) u122 122),Z3986,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1892,(R u114 Z2571 114)⟩,⟨⟨Z777,Z3545,Z777,Z777⟩,⟨Z1460,Z4077,Z1460,Z1460⟩,Z2043,Z2753⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2904,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3816,Z1000,Z1000⟩,Z1597,Z2306⟩,⟨⟨Z510,Z3270,Z510,Z510⟩,⟨(R u71 Z1155 71),Z3930,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1773,Z2422⟩,⟨⟨Z656,Z3384,Z656,Z656⟩,⟨(R Z1370 u123 123),Z4006,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1925 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z826 65),Z3613,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1491,Z4097,Z1491,Z1491⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u114 Z2785 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2815,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 (R u90 Z889 90) 114),Z3661,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,⟨Z1531,Z4130,Z1531,Z1531⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z3868,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,(R u106 Z2360 106)⟩,⟨⟨Z551,Z3296,Z551,Z551⟩,⟨Z1207,Z3952,Z1207,Z1207⟩,Z1833,Z2461⟩,⟨⟨(R u7 Z704 7),Z3441,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1406,Z4029,Z1406,Z1406⟩,(R u7 Z1976 7),(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2855 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u115 115),Z3722,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨Z1552,(R Z4154 u115 115),Z1552,Z1552⟩,(R u106 Z2253 106)⟩,⟨⟨Z421,(R (R Z3205 u122 122) u125 125),Z421,Z421⟩,⟨(R u70 Z1091 70),Z3896,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),Z2385⟩,⟨⟨Z580,Z3312,Z580,Z580⟩,⟨(R u90 Z1298 90),Z3972,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1869,Z2483⟩,⟨⟨Z746,Z3501,Z746,Z746⟩,⟨Z1426,Z4063,Z1426,Z1426⟩,Z2016,Z2730⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z981,Z3784,Z981,Z981⟩,Z1578,Z2269⟩,⟨⟨Z480,Z3257,Z480,Z480⟩,⟨(R u7 Z1127 7),Z3914,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u114 (R u106 Z1736 106) 114),Z2409⟩,⟨⟨(R Z627 u69 69),Z3335,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1339,Z3990,Z1339,Z1339⟩,(R Z1902 u69 69),(R u114 Z2579 114)⟩,⟨⟨Z786,Z3572,Z786,Z786⟩,⟨Z1468,Z4082,Z1468,Z1468⟩,Z2051,Z2761⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2909,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3826,Z1004,Z1004⟩,Z1608,(R Z2326 u125 125)⟩,⟨⟨Z519,Z3274,Z519,Z519⟩,⟨Z1168,Z3934,Z1168,Z1168⟩,(R Z1795 u115 115),Z2429⟩,⟨⟨(R u70 Z668 70),Z3390,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1374 u123 123),Z4010,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1941 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z834 65),Z3617,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u90 Z1508 90),Z4101,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2170,(R u114 Z2790 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u114 Z2796 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z846,Z3633,Z846,Z846⟩,⟨(R u90 Z1513 90),Z4108,(R u90 Z1513 90),(R u90 Z1513 90)⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u71 Z309 71),(R u58 (R u57 Z2947 57) 58),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3831,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1613,Z2332⟩,⟨⟨Z526,Z3279,Z526,Z526⟩,⟨Z1178,Z3939,Z1178,Z1178⟩,Z1804,Z2434⟩,⟨⟨(R u70 Z677 70),Z3422,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1383,Z4015,Z1383,Z1383⟩,(R u70 Z1950 70),Z2655⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2821,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3680,Z907,Z907⟩,⟨Z1538,Z4136,Z1538,Z1538⟩,Z2230⟩,⟨⟨(R u1 Z370 1),Z3158,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3877,Z1057,Z1057⟩,Z1635,(R u106 Z2366 106)⟩,⟨⟨Z557,Z3301,Z557,Z557⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3959,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1840,Z2467⟩,⟨⟨(R u71 Z720 71),Z3467,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1411,Z4035,Z1411,Z1411⟩,(R u71 Z1991 71),(R Z2698 u115 115)⟩⟩,⟨⟨⟨Z162,Z2863,Z162,Z162⟩,⟨Z959,Z3741,Z959,Z959⟩,⟨Z1564,Z4159,Z1564,Z1564⟩,Z2258⟩,⟨⟨(R u106 Z451 106),Z3211,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1100 70),Z3901,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,Z2390⟩,⟨⟨(R Z601 u5 5),Z3317,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u90 Z1307 90),Z3977,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1880,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z758,Z3514,Z758,Z758⟩,⟨(R (R Z1451 u25 25) u61 61),Z4069,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2025,Z2742⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2892,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z3792,Z990,Z990⟩,Z1584,Z2285⟩,⟨⟨Z495,(R (R Z3263 u123 123) u125 125),Z495,Z495⟩,⟨(R u71 Z1142 71),Z3921,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,Z2414⟩,⟨⟨(R u6 Z635 6),Z3372,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z3997,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1912 6),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z792,Z3579,Z792,Z792⟩,⟨(R Z1479 u125 125),Z4088,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2062,(R Z2778 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2807,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z875 114),Z3647,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨(R u90 Z1518 90),Z4112,(R u90 Z1518 90),(R u90 Z1518 90)⟩,Z2201⟩,⟨⟨(R u71 Z313 71),(R u58 Z3065 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3859,Z1035,Z1035⟩,Z1618,Z2343⟩,⟨⟨Z534,Z3283,Z534,Z534⟩,⟨Z1187,Z3943,Z1187,Z1187⟩,Z1822,Z2445⟩,⟨⟨(R u7 Z688 7),Z3430,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1393,Z4020,Z1393,Z1393⟩,(R u7 Z1962 7),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2834,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3690,Z924,Z924⟩,⟨Z1543,(R Z4141 u115 115),Z1543,Z1543⟩,Z2240⟩,⟨⟨(R u65 Z396 65),(R u58 Z3177 58),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3881,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1639,Z2371⟩,⟨⟨Z567,Z3305,Z567,Z567⟩,⟨(R u121 Z1255 121),Z3963,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1848,Z2472⟩,⟨⟨(R u71 Z727 71),Z3479,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u90 Z1415 90),Z4040,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z1999 71),Z2710⟩⟩,⟨⟨⟨Z190,Z2869,Z190,Z190⟩,⟨Z973,Z3758,Z973,Z973⟩,⟨Z1569,Z4163,Z1569,Z1569⟩,(R u106 Z2262 106)⟩,⟨⟨(R u90 Z459 90),(R (R Z3234 u59 59) u61 61),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1110,Z3905,Z1110,Z1110⟩,(R u114 Z1722 114),Z2395⟩,⟨⟨Z612,Z3321,Z612,Z612⟩,⟨(R (R u90 Z1318 90) u122 122),Z3981,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,Z1886,(R u121 Z2532 121)⟩,⟨⟨Z771,Z3525,Z771,Z771⟩,⟨Z1456,Z4074,Z1456,Z1456⟩,Z2035,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2900,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3806,Z995,Z995⟩,Z1588,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z504,Z3267,Z504,Z504⟩,⟨(R u71 Z1150 71),(R Z3927 u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,Z2419⟩,⟨⟨(R u6 Z648 6),Z3378,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1360,(R Z4003 u115 115),Z1360,Z1360⟩,(R u6 Z1921 6),Z2600⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3594,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1484,Z4093,Z1484,Z1484⟩,(R u106 Z2158 106),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2812,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z882 90),Z3656,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨Z1523,Z4127,Z1523,Z1523⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3096,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3863,Z1043,Z1043⟩,Z1622,Z2357⟩,⟨⟨Z548,Z3293,Z548,Z548⟩,⟨Z1200,Z3949,Z1200,Z1200⟩,Z1826,Z2458⟩,⟨⟨(R u7 Z697 7),Z3436,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u90 Z1403 90),(R Z4026 u115 115),(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1971 7),(R u114 Z2685 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z3718,Z935,Z935⟩,⟨Z1547,Z4145,Z1547,Z1547⟩,(R u106 Z2250 106)⟩,⟨⟨(R u65 Z408 65),Z3199,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z3885,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z577,Z3309,Z577,Z577⟩,⟨(R u121 Z1261 121),Z3969,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,Z2478⟩,⟨⟨Z735,Z3495,Z735,Z735⟩,⟨Z1419,Z4045,Z1419,Z1419⟩,(R u71 Z2004 71),(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2881,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z977,Z3762,Z977,Z977⟩,⟨Z1573,Z4167,Z1573,Z1573⟩,Z2266⟩,⟨⟨Z474,Z3245,Z474,Z474⟩,⟨(R u7 Z1120 7),Z3911,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u106 Z1730 106),Z2401⟩,⟨⟨Z619,Z3328,Z619,Z619⟩,⟨Z1322,Z3987,Z1322,Z1322⟩,Z1895,(R u114 Z2573 114)⟩,⟨⟨Z778,Z3546,Z778,Z778⟩,⟨Z1462,Z4078,Z1462,Z1462⟩,Z2045,Z2755⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2906,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3817,Z1001,Z1001⟩,Z1600,Z2317⟩,⟨⟨Z512,Z3271,Z512,Z512⟩,⟨(R u71 Z1156 71),Z3931,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1774,Z2424⟩,⟨⟨(R u70 Z661 70),Z3385,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1371 u123 123),Z4007,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1935 70),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z828 65),Z3614,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1496,Z4098,Z1496,Z1496⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u114 Z2786 114)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2817,Z35,Z35⟩,⟨Z898,Z3663,Z898,Z898⟩,⟨Z1534,Z4131,Z1534,Z1534⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z3873,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,(R u106 Z2361 106)⟩,⟨⟨Z552,Z3297,Z552,Z552⟩,⟨Z1210,Z3953,Z1210,Z1210⟩,Z1835,Z2462⟩,⟨⟨(R u7 Z706 7),Z3443,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1407,Z4030,Z1407,Z1407⟩,(R u7 Z1977 7),(R u114 Z2689 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2857 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u115 115),Z3724,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1553,(R Z4155 u115 115),Z1553,Z1553⟩,Z2254⟩,⟨⟨Z422,(R (R Z3206 u122 122) u125 125),Z422,Z422⟩,⟨(R u70 Z1093 70),Z3897,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨Z583,Z3313,Z583,Z583⟩,⟨(R u90 Z1300 90),Z3973,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨Z749,Z3508,Z749,Z749⟩,⟨Z1428,Z4064,Z1428,Z1428⟩,Z2017,Z2733⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2887,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3786,Z982,Z982⟩,Z1579,Z2274⟩,⟨⟨Z481,(R (R Z3258 u123 123) u125 125),Z481,Z481⟩,⟨(R u7 Z1129 7),Z3915,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,Z2410⟩,⟨⟨(R Z628 u69 69),Z3337,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1344 u25 25) u59 59),Z3991,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R Z1903 u69 69),(R u114 Z2580 114)⟩,⟨⟨Z787,Z3574,Z787,Z787⟩,⟨Z1471,(R Z4084 u115 115),Z1471,Z1471⟩,Z2054,Z2762⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2910,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,Z3827,Z1013,Z1013⟩,Z1609,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z521,Z3275,Z521,Z521⟩,⟨Z1170,Z3935,Z1170,Z1170⟩,(R Z1796 u115 115),Z2430⟩,⟨⟨(R u70 Z670 70),Z3403,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4011,Z1375,Z1375⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨(R u65 Z835 65),Z3618,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1509,Z4103,Z1509,Z1509⟩,Z2175,(R u114 Z2791 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u114 Z2797 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z870 u26 26) u50 50),Z3635,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,⟨(R u90 Z1514 90),Z4109,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3052,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3832,Z1031,Z1031⟩,Z1614,Z2333⟩,⟨⟨Z527,Z3280,Z527,Z527⟩,⟨Z1181,Z3940,Z1181,Z1181⟩,Z1806,Z2435⟩,⟨⟨(R u70 Z679 70),Z3424,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1384,Z4017,Z1384,Z1384⟩,(R u70 Z1951 70),Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3684,Z913,Z913⟩,⟨Z1539,Z4137,Z1539,Z1539⟩,Z2231⟩,⟨⟨(R u1 Z373 1),(R u58 Z3169 58),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3878,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,(R u106 Z2367 106)⟩,⟨⟨Z561,Z3302,Z561,Z561⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3960,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1842,Z2468⟩,⟨⟨(R u71 Z721 71),Z3469,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1412 90),Z4036,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u71 Z1993 71),Z2700⟩⟩,⟨⟨⟨Z187,Z2865,Z187,Z187⟩,⟨Z961,Z3742,Z961,Z961⟩,⟨Z1565,Z4160,Z1565,Z1565⟩,Z2259⟩,⟨⟨(R u90 Z453 90),Z3231,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1102 70),Z3902,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1718 u42 42) u50 50),Z2392⟩,⟨⟨(R Z602 u5 5),Z3318,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1309 90),Z3978,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1881,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z760,Z3515,Z760,Z760⟩,⟨(R Z1452 u61 61),(R Z4071 u115 115),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2028,Z2745⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2895,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z991,Z3801,Z991,Z991⟩,Z1585,Z2291⟩,⟨⟨Z500,Z3264,Z500,Z500⟩,⟨(R u71 Z1144 71),Z3922,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,Z2415⟩,⟨⟨(R u6 Z638 6),Z3373,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1349,Z3998,Z1349,Z1349⟩,(R u6 Z1915 6),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3589,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1480 u125 125),Z4089,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2063,(R Z2779 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z876 90),Z3652,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨(R u90 Z1519 90),Z4123,(R u90 Z1519 90),(R u90 Z1519 90)⟩,Z2203⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u58 Z3068 58),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3860,Z1037,Z1037⟩,Z1619,Z2345⟩,⟨⟨Z535,Z3284,Z535,Z535⟩,⟨Z1193,Z3944,Z1193,Z1193⟩,Z1823,Z2453⟩,⟨⟨(R u7 Z691 7),Z3432,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1394,Z4022,Z1394,Z1394⟩,(R u7 Z1965 7),Z2666⟩⟩,⟨⟨⟨Z88,Z2835,Z88,Z88⟩,⟨Z925,Z3691,Z925,Z925⟩,⟨Z1544,Z4142,Z1544,Z1544⟩,Z2241⟩,⟨⟨(R u65 Z399 65),Z3178,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3882,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,(R u106 Z2372 106)⟩,⟨⟨Z574,Z3306,Z574,Z574⟩,⟨(R u121 Z1257 121),Z3964,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1849,Z2473⟩,⟨⟨(R u71 Z729 71),Z3488,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u90 Z1416 90),(R Z4042 u115 115),(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u71 Z2000 71),Z2716⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2875,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,Z3759,Z974,Z974⟩,⟨Z1570,Z4164,Z1570,Z1570⟩,(R u106 Z2263 106)⟩,⟨⟨(R u106 Z460 106),(R Z3235 u61 61),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1113 7),Z3906,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u106 Z1724 106),Z2396⟩,⟨⟨Z613,Z3322,Z613,Z613⟩,⟨(R (R u90 Z1319 90) u122 122),Z3982,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1889,(R u114 Z2568 114)⟩,⟨⟨Z772,Z3539,Z772,Z772⟩,⟨Z1457,Z4075,Z1457,Z1457⟩,Z2039,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2902,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3810,Z998,Z998⟩,Z1593,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z506,Z3268,Z506,Z506⟩,⟨(R u71 Z1152 71),(R Z3928 u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,Z2420⟩,⟨⟨(R u6 Z650 6),Z3380,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1365,(R Z4004 u115 115),Z1365,Z1365⟩,(R u6 Z1923 6),Z2601⟩,⟨⟨(R u65 Z821 65),Z3596,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1485,Z4094,Z1485,Z1485⟩,(R u106 Z2161 106),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z884 114),Z3658,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨(R u90 Z1525 90),Z4128,(R u90 Z1525 90),(R u90 Z1525 90)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3097,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3864,Z1045,Z1045⟩,Z1623,Z2358⟩,⟨⟨Z549,Z3294,Z549,Z549⟩,⟨Z1202,Z3950,Z1202,Z1202⟩,Z1827,Z2459⟩,⟨⟨(R u7 Z700 7),Z3437,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u90 Z1404 90),Z4027,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1973 7),(R u114 Z2686 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2846,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z947 u115 115),Z3719,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨Z1549,Z4146,Z1549,Z1549⟩,(R u106 Z2251 106)⟩,⟨⟨(R u65 Z411 65),Z3200,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z3886,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),Z2383⟩,⟨⟨Z578,Z3310,Z578,Z578⟩,⟨(R u90 Z1296 90),Z3970,(R u90 Z1296 90),(R u90 Z1296 90)⟩,Z1860,Z2479⟩,⟨⟨Z739,Z3498,Z739,Z739⟩,⟨Z1420,Z4046,Z1420,Z1420⟩,Z2005,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2884,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,Z3763,Z978,Z978⟩,Z1575,Z2267⟩,⟨⟨Z477,Z3246,Z477,Z477⟩,⟨(R u7 Z1122 7),Z3912,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u114 Z1731 114),Z2404⟩,⟨⟨Z622,Z3331,Z622,Z622⟩,⟨Z1328,Z3988,Z1328,Z1328⟩,(R Z1900 u69 69),(R u114 Z2574 114)⟩,⟨⟨Z781,Z3548,Z781,Z781⟩,⟨Z1465,Z4080,Z1465,Z1465⟩,Z2048,Z2756⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2907,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3823,Z1002,Z1002⟩,Z1601,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z513,Z3272,Z513,Z513⟩,⟨Z1158,Z3932,Z1158,Z1158⟩,Z1777,Z2425⟩,⟨⟨(R u70 Z664 70),Z3386,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1372 u123 123),Z4008,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1938 70),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3615,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1497,Z4099,Z1497,Z1497⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2818,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3665,Z900,Z900⟩,⟨Z1535,Z4132,Z1535,Z1535⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),Z3874,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1628,(R u106 Z2362 106)⟩,⟨⟨Z553,Z3298,Z553,Z553⟩,⟨Z1212,Z3954,Z1212,Z1212⟩,Z1836,Z2463⟩,⟨⟨Z709,Z3446,Z709,Z709⟩,⟨Z1408,Z4031,Z1408,Z1408⟩,(R u7 Z1978 7),Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2858 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3733,Z951,Z951⟩,⟨Z1561,(R Z4156 u115 115),Z1561,Z1561⟩,Z2255⟩,⟨⟨(R (R Z446 u26 26) u42 42),(R (R Z3207 u122 122) u125 125),(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u70 Z1095 70),Z3898,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),Z2387⟩,⟨⟨Z590,Z3314,Z590,Z590⟩,⟨(R u90 Z1301 90),Z3974,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨Z751,Z3509,Z751,Z751⟩,⟨Z1431,Z4065,Z1431,Z1431⟩,Z2019,Z2736⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2888,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z3787,Z984,Z984⟩,Z1581,Z2276⟩,⟨⟨Z484,(R (R Z3259 u123 123) u125 125),Z484,Z484⟩,⟨(R u7 Z1130 7),Z3916,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,Z2411⟩,⟨⟨(R Z630 u69 69),Z3339,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1345 u25 25) u59 59),Z3992,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R Z1904 u69 69),(R u114 Z2583 114)⟩,⟨⟨Z789,Z3575,Z789,Z789⟩,⟨(R Z1476 u125 125),Z4085,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2059,Z2767⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2911,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3828,Z1019,Z1019⟩,Z1610,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z522,Z3276,Z522,Z522⟩,⟨Z1172,Z3936,Z1172,Z1172⟩,(R Z1797 u115 115),Z2431⟩,⟨⟨(R u70 Z673 70),Z3412,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1380,Z4012,Z1380,Z1380⟩,(R u70 Z1946 70),Z2652⟩,⟨⟨(R u65 Z837 65),Z3619,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1510,Z4104,Z1510,Z1510⟩,Z2177,(R u114 Z2792 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465293 ok2465293)
