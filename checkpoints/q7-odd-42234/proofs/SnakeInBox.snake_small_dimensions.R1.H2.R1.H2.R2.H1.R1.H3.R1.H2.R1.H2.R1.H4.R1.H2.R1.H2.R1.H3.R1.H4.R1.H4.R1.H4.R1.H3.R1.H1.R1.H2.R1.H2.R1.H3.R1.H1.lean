import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2176965 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (lf 11611234469) (lf 13758980293) (lf 69826572574823)) (node (node (lf 1450129) (lf 13422362631) (lf 1450129) (lf 1450129)) (lf 101717107859607) (lf 122060287959238) (lf 2072763)) (node (node (lf 50031738707987) (lf 131952670539816) (lf 50031738707987) (lf 50031738707987)) (lf 16980091037) (lf 1826911) (lf 141304224555201)) (node (node (lf 11342749859) (lf 136354072559706) (lf 11342749859) (lf 11342749859)) (lf 13624713411) (lf 130857454854342) (lf 3391803))) (node (node (node (lf 303109) (lf 139269) (lf 303109) (lf 303109)) (lf 11745452199) (lf 14966989007) (lf 140203907735759)) (node (node (lf 1253525) (lf 16643981319) (lf 1253525) (lf 1253525)) (lf 66524816023577) (lf 15101272279) (lf 140754468700348)) (node (node (lf 12684894365) (lf 139650191573046) (lf 12684894365) (lf 12684894365)) (lf 69823216672815) (lf 123710025195727) (lf 3449251)) (node (node (lf 100616656707747) (lf 128658296356966) (lf 100616656707747) (lf 100616656707747)) (lf 56630687883331) (lf 66528037642341) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 14362001413) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494582086001678942224) (lf 101553901283135817486237712) (lf 62129454063665)) (node (node (lf 118208171548823) (lf 15704662122) (lf 118208171548823) (lf 118208171548823)) (lf 16711622825) (lf 136904298930329) (lf 2105473)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (lf 1581121) (lf 106390194929471084095537232) (lf 3326223)) (node (lf 89464347826474012186542088) (lf 99135754491495030974873608) (lf 136905372803273) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 16912449541) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684927125) (lf 14765719700) (lf 1024101)) (node (node (lf 84628054252196339615170568) (lf 126454038577176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738222026781) (lf 68725987057741) (lf 70926889394241)) (node (node (lf 7084274890716363292816) (lf 138551887888456) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197744817) (lf 9445746397716005126304) (lf 3309863)) (node (lf 1400875) (lf 1663051) (lf 7584178221) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 14832738501) (lf 69826572574767)) (node (node (lf 1234000593027235859) (lf 14630469639) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101167352037526) (lf 122060220711062) (lf 1925339)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244527) (lf 53332690034719) (lf 141303419248833)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 130857387475110) (lf 3350935))) (node (node (node (lf 1351813) (lf 10200743941) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 16040714443) (lf 131407411994799)) (node (node (lf 30238247673875) (lf 17046683655) (lf 30238247673875) (lf 30238247673875)) (lf 12416639129) (lf 123709622509769) (lf 1720445434923434078)) (node (node (lf 2214846487) (lf 119859250413626) (lf 2214846487) (lf 2214846487)) (lf 106115691372703) (lf 122610245099727) (lf 3383707)) (node (node (lf 127005875314855) (lf 139653412798566) (lf 127005875314855) (lf 127005875314855)) (lf 98531217821735768159698950) (lf 66527500738601) (lf 3490121))) (node (node (node (lf 7379454313395251101828) (lf 15033171973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 132505178579145) (lf 132507192074417)) (node (node (lf 118209782145171) (lf 16644186232) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184537) (lf 52233044189259) (lf 70927023841345)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 96718788228421268288241712) (lf 106390194929469984315408416) (lf 3227927)) (node (lf 92919941079177) (lf 119310502125765) (lf 1117024664621465768) (lf 3342685))) (node (node (node (lf 1433735) (lf 1105937) (lf 1433735) (lf 1433735)) (lf 12617810068) (lf 1761367) (lf 141303956185305)) (node (node (lf 101715094462613) (lf 138548666662936) (lf 101715094462613) (lf 101715094462613)) (lf 11658900736126696652828) (lf 15101305051) (lf 70926084087873)) (node (node (lf 1335331) (lf 14362116182) (lf 1335331) (lf 1335331)) (lf 141300197728417) (lf 827429) (lf 3506473)) (node (lf 58827831861283) (lf 12175328513094859710530) (lf 8389484589) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 6376005711) (lf 69826438324271)) (node (node (lf 84672462880915) (lf 819207) (lf 84672462880915) (lf 84672462880915)) (lf 35737953558569) (lf 53332287348761) (lf 2072701)) (node (node (lf 6241361947) (lf 119858981978166) (lf 6241361947) (lf 6241361947)) (lf 35738356211743) (lf 69825498701855) (lf 3162371)) (node (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (lf 13758931139) (lf 57731273498697) (lf 3473729))) (node (node (node (lf 188423) (lf 12214255621) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 8781650092566125297862) (lf 9372026984762366017742)) (node (node (lf 47832447000599) (lf 12215001142) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184567) (lf 136903762043033) (lf 14093889002892771967038)) (node (node (lf 86441664369572614550798358) (lf 128655343566906) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866551) (lf 140202699579551) (lf 3244301)) (node (node (lf 127005875364007) (lf 139653681234026) (lf 127005875364007) (lf 127005875364007)) (lf 118211393151171) (lf 62129453998121) (lf 3211601))) (node (node (node (lf 9887797121271134814212) (lf 15435874309) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7084346957107568115856) (lf 8855378520966094717072) (lf 132506789224625)) (node (node (lf 7896026202252887867526) (lf 100065759117336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33539064422427) (lf 12765570287955624935450) (lf 70927023743073)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 96718788228420168508112928) (lf 141302345490649) (lf 3490073)) (node (lf 128104984289445) (lf 128107132035269) (lf 7449960523) (lf 3440993))) (node (node (node (lf 1695919) (lf 11274616839) (lf 1695919) (lf 1695919)) (lf 34638307581975) (lf 12617996333166656798742) (lf 140754200363224)) (node (node (lf 7969714099905612644488) (lf 105564391079976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107357) (lf 15101305037) (lf 141304358969585)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 9445602264933595480224) (lf 1612349146718330950) (lf 3211569)) (node (lf 129204361715875) (lf 981897982156300482) (lf 8389533773) (lf 3506545)))) (node (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 7449731147) (lf 140203907735787)) (node (node (lf 10268876947) (lf 15704342535) (lf 10268876947) (lf 10268876947)) (lf 66524279136297) (lf 66526963769417) (lf 17249050845)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 34638576148511) (lf 69825364451359) (lf 3227907)) (node (node (lf 56628003266595) (lf 16107044964) (lf 56628003266595) (lf 56628003266595)) (lf 43435608825923) (lf 62129454243881) (lf 3424579))) (node (node (node (lf 1237127) (lf 12885426181) (lf 1237127) (lf 1237127)) (lf 62125695672361) (lf 53331750395977) (lf 9372026984762097385646)) (node (node (lf 84023517546408279781031942) (lf 819217) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953526441) (lf 16711885001) (lf 141304358756543)) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (lf 9371810785588751548590) (lf 9371954918371161129118) (lf 3162383)) (node (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (lf 7896134315035445444742) (lf 132506789404841) (lf 3424599))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827363070096) (lf 14832836757) (lf 1153054011731607728)) (node (node (lf 48930482233367) (lf 117657945423896) (lf 48930482233367) (lf 48930482233367)) (lf 1414164371814563866) (lf 1810525) (lf 70926889590881)) (node (node (lf 87045020344130017658339344) (lf 126457259802696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 141300197744829) (lf 123709622460577) (lf 3211553)) (node (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 130857655943338) (lf 3359079))) (node (node (node (lf 401425) (lf 12482723847) (lf 401425) (lf 401425)) (lf 11437260579666835849238) (lf 1540282755446259734) (lf 1153058409375531192)) (node (node (lf 1269787) (lf 123156577386536) (lf 1269787) (lf 1269787)) (lf 16980123837) (lf 139103322218653) (lf 141304224751841)) (node (node (lf 24741763391523) (lf 14630551642) (lf 24741763391523) (lf 24741763391523)) (lf 4765294659) (lf 1612349146650951718) (lf 3424567)) (node (lf 1417261) (lf 5167996997) (lf 13429788193593710182444) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (lf 12684992683) (lf 14832738507) (lf 62129856897103)) (node (node (lf 1712273) (lf 13422878792) (lf 1712273) (lf 1712273)) (lf 105015642742935) (lf 122060287959190) (lf 2089195)) (node (node (lf 10404224882845128286226) (lf 136350717116456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9298023808194401632412) (lf 53332690034775) (lf 141303956250849)) (node (node (lf 11611185315) (lf 138553095848026) (lf 11611185315) (lf 11611185315)) (lf 13624729795) (lf 130857454854310) (lf 3440955))) (node (node (node (lf 565253) (lf 1187845) (lf 565253) (lf 565253)) (lf 12819226795) (lf 16040730831) (lf 140203907735727)) (node (node (lf 1286293) (lf 16644104312) (lf 1286293) (lf 1286293)) (lf 66524279021593) (lf 14564384969) (lf 2089087)) (node (node (lf 14832378013) (lf 105565599039546) (lf 14832378013) (lf 14832378013)) (lf 69823216672799) (lf 123710025162959) (lf 3482023)) (node (node (lf 127004935774371) (lf 131956831289446) (lf 127004935774371) (lf 127004935774371)) (lf 56630687948871) (lf 62129454227529) (lf 3375433))) (node (node (node (lf 110512261243017) (lf 14362386518) (lf 110512261243017) (lf 110512261243017)) (lf 91882494649641645491191824) (lf 101553901350691461298487312) (lf 111225898279995991730552880)) (node (node (lf 118209782161559) (lf 16107044881) (lf 118209782161559) (lf 118209782161559)) (lf 16711622809) (lf 136903761928345) (lf 70927023841401)) (node (node (lf 14966579351) (lf 12885721152) (lf 14966579351) (lf 14966579351)) (lf 35738356162593) (lf 106390194929471084095537184) (lf 3424531)) (node (lf 89464347826477860678582280) (lf 99135754527523827993837576) (lf 136905372803241) (lf 3391835))) (node (node (node (lf 1433745) (lf 16912523388) (lf 1433745) (lf 1433745)) (lf 12617973924) (lf 14497120404) (lf 204517485248612)) (node (node (lf 84628054252200188107210760) (lf 128653061865496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723839311931) (lf 68725987057693) (lf 70926621089889)) (node (node (lf 8264866511433774596240) (lf 139651399532616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557171361) (lf 9445746397715736690848) (lf 3375401)) (node (lf 58826892337187) (lf 58829979623499) (lf 8389484645) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 846773498580123812) (lf 990906280989769924) (lf 69826438324327)) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 1777753) (lf 1925307)) (node (node (lf 981886983952629915) (lf 105565330604086) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356244511) (lf 69825498701911) (lf 9482770506747171569856)) (node (node (lf 25841275035683) (lf 128657893703776) (lf 25841275035683) (lf 25841275035683)) (lf 55530505183301) (lf 1908841) (lf 3375425))) (node (node (node (lf 1613957) (lf 10201636888) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 14966972615) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 17046757502) (lf 47830433718291) (lf 47830433718291)) (lf 16711622839) (lf 136904298930391) (lf 1720445434923434046)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (lf 140200686117047) (lf 140202699612375) (lf 3178761)) (node (node (lf 100617059360931) (lf 131957099724906) (lf 100617059360931) (lf 100617059360931)) (lf 118210990497987) (lf 57731139051561) (lf 3539273))) (node (node (node (lf 237585) (lf 15033475168) (lf 237585) (lf 237585)) (lf 132503030833321) (lf 132506252353741) (lf 141303419363505)) (node (node (lf 118209782210711) (lf 16912449553) (lf 118209782210711) (lf 118209782210711)) (lf 136901614182553) (lf 51133398212635) (lf 70927023808625)) (node (node (lf 35736342749209) (lf 136352327729216) (lf 35736342749209) (lf 35736342749209)) (lf 96718788228421268288241696) (lf 141302345490653) (lf 3375385)) (node (lf 128104447402149) (lf 128106595147973) (lf 1080992019110232232) (lf 3318163))) (node (node (node (lf 1695879) (lf 1187975) (lf 1695879) (lf 1695879)) (lf 103366442385556) (lf 52232775720983) (lf 141303956185273)) (node (node (lf 119307817394327) (lf 139648178307096) (lf 119307817394327) (lf 119307817394327)) (lf 12953559227) (lf 14832853197) (lf 141304359002361)) (node (node (lf 2617548835) (lf 126458199326806) (lf 2617548835) (lf 2617548835)) (lf 7121298999747529801888) (lf 6778560549) (lf 3522857)) (node (lf 96218878664867) (lf 12175328519692063703115) (lf 8389533797) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 7449747535) (lf 69826438291535)) (node (node (lf 1220629) (lf 1106020) (lf 1220629) (lf 1220629)) (lf 35737953558553) (lf 66526426882121) (lf 1056893)) (node (node (lf 4093911069) (lf 123157516910646) (lf 4093911069) (lf 4093911069)) (lf 69823350956087) (lf 69825364451415) (lf 3187075)) (node (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 13758963909) (lf 57731273498665) (lf 3506497))) (node (node (node (lf 319495) (lf 12214902838) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 1712209) (lf 9372026984762366017710)) (node (node (lf 47830836371475) (lf 14630469649) (lf 47830836371475) (lf 47830836371475)) (lf 101717107875993) (lf 15101272265) (lf 1720444884026638398)) (node (node (lf 10805829787) (lf 131953878499386) (lf 10805829787) (lf 10805829787)) (lf 140200551833775) (lf 9371954918371161194702) (lf 3260685)) (node (node (lf 6715398561535624495238) (lf 136355548954736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007486173379) (lf 66527500509225) (lf 3342673))) (node (node (node (lf 1417373) (lf 15436128358) (lf 1417373) (lf 1417373)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 1153054011731804368)) (node (node (lf 7896026205551422750854) (lf 102264782405656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1414164371881812010) (lf 1558297154224209946) (lf 70927023743041)) (node (node (lf 53328528777241) (lf 119860189937736) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421881) (lf 141302345490641) (lf 3522841)) (node (lf 128105521160357) (lf 114912455598217) (lf 7449960491) (lf 3473761))) (node (node (node (lf 927837191354318982) (lf 11275395112) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149973103861798) (lf 1540282755513507862) (lf 140754200363192)) (node (node (lf 7969822186296669536392) (lf 109962437656616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091067) (lf 16980386013) (lf 141304358969569)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 9445602264933327044768) (lf 1612349146718330918) (lf 3309873)) (node (lf 837765199746654370) (lf 1053955576194228418) (lf 8389533741) (lf 3309941)))) (node (node (node (node (lf 1089541) (lf 57349) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 7449731143) (lf 140203907735783)) (node (node (lf 1220755) (lf 15704580202) (lf 1220755) (lf 1220755)) (lf 66524279136281) (lf 53332287234073) (lf 17249050813)) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (lf 69823216705591) (lf 69825364418639) (lf 3252619)) (node (node (lf 56628540137507) (lf 16643981412) (lf 56628540137507) (lf 56628540137507)) (lf 47833655337027) (lf 66527500755017) (lf 3342661))) (node (node (node (lf 1368199) (lf 12885991488) (lf 1368199) (lf 1368199)) (lf 62126769446957) (lf 62128917192781) (lf 9372022478413690945710)) (node (node (lf 100615582834835) (lf 1187940) (lf 100615582834835) (lf 100615582834835)) (lf 12953526425) (lf 14564270233) (lf 17114718399)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751548574) (lf 9371954918370892693662) (lf 3211535)) (node (node (lf 26940786663433) (lf 139654620758136) (lf 26940786663433) (lf 26940786663433)) (lf 8486430125394151096454) (lf 136904835915977) (lf 3473751))) (node (node (node (lf 253969) (lf 16107217008) (lf 253969) (lf 253969)) (lf 12685090981) (lf 14564237461) (lf 1153054011328954544)) (node (node (lf 48932092846103) (lf 119856968712216) (lf 48932092846103) (lf 48932092846103)) (lf 855787295844155546) (lf 53332555817037) (lf 70926889590849)) (node (node (lf 123708011454623) (lf 128656283091016) (lf 123708011454623) (lf 123708011454623)) (lf 106115691389105) (lf 9445746397716005191888) (lf 3277089)) (node (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 7584178277) (lf 3424615))) (node (node (node (lf 663569) (lf 12483354682) (lf 663569) (lf 663569)) (lf 1396149973036613654) (lf 122610110881991) (lf 2089213)) (node (node (lf 50031738724379) (lf 11275108392) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472877) (lf 16980353229) (lf 141304224751809)) (node (node (lf 55528088969251) (lf 126458467762266) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 131407277777095) (lf 3473719)) (node (lf 3288703013) (lf 630859) (lf 1957999) (lf 3408249))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 14027432133) (lf 62129856897071)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 104465954168998) (lf 118761685827734) (lf 2089179)) (node (node (lf 120407060603027) (lf 138549740404776) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 53332690034767) (lf 141303956250817)) (node (node (lf 11611218085) (lf 139652607492186) (lf 11611218085) (lf 11611218085)) (lf 111063963566275) (lf 127558852591782) (lf 3522875))) (node (node (node (lf 1122437) (lf 1089553) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 13893198023) (lf 140203773485287)) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (lf 12953526455) (lf 16711885015) (lf 70927023726655)) (node (node (lf 12684861589) (lf 109963645616186) (lf 12684861589) (lf 12684861589)) (lf 106115691405495) (lf 140202833862871) (lf 3514795)) (node (node (lf 100617059377319) (lf 136354877866086) (lf 100617059377319) (lf 100617059377319)) (lf 98530627489893313900199942) (lf 62129454227497) (lf 3424585))) (node (node (node (lf 6198790635083801870468) (lf 14630469637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494649641645356941328) (lf 132505178595533) (lf 141303419363561)) (node (node (lf 100615985488019) (lf 16107315312) (lf 100615985488019) (lf 100615985488019)) (lf 106115288604825) (lf 9150593986187843141784) (lf 70927023841393)) (node (node (lf 14966841503) (lf 126456722931776) (lf 14966841503) (lf 14966841503)) (lf 70922862567473) (lf 106390194929471084095471648) (lf 3178773)) (node (lf 89464347826477860678565896) (lf 99135754527527676485877768) (lf 132506789159081) (lf 3440987))) (node (node (node (lf 1695889) (lf 17046683653) (lf 1695889) (lf 1695889)) (lf 12617973908) (lf 14765555860) (lf 2039929)) (node (node (lf 84628054252200188107194376) (lf 131951596797976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723839311917) (lf 12839492372788972978204) (lf 70926621089857)) (node (node (lf 8265006124671624773776) (lf 119861129461846) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197728441) (lf 9445746396616225063072) (lf 3424553)) (node (lf 58827831877675) (lf 58829979639883) (lf 7181475917) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 5436465227) (lf 61030076833839)) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (lf 104465886920854) (lf 53332287348809) (lf 1794235)) (node (node (lf 981886983818403986) (lf 109963377180726) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956091) (lf 53332690001951) (lf 9482770506746634698944)) (node (node (lf 30239321546787) (lf 131956428636256) (lf 30239321546787) (lf 30239321546787)) (lf 11953940561512599404548) (lf 62129454243941) (lf 3408193))) (node (node (node (lf 1105927) (lf 11274616837) (lf 1105927) (lf 1105927)) (lf 8781505959783715651750) (lf 16040714439) (lf 140203773452495)) (node (node (lf 30238650343447) (lf 10200743953) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719529) (lf 123709622509721) (lf 1720445434923302974)) (node (node (lf 6375612447) (lf 12483067962) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 122610245099679) (lf 3178765)) (node (node (lf 127005338427555) (lf 136355146301546) (lf 127005338427555) (lf 127005338427555)) (lf 118211393167559) (lf 66528037642313) (lf 3195211))) (node (node (node (lf 368657) (lf 819205) (lf 368657) (lf 368657)) (lf 132504104607917) (lf 132506252353737) (lf 141303419314385)) (node (node (lf 6715326495144419672198) (lf 16912621692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9150449853405433495704) (lf 1558297154291458122) (lf 70927023808609)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 96718788228421268288176160) (lf 123710025212065) (lf 3424537)) (node (lf 101716705222823) (lf 110514274869385) (lf 1117020816129196200) (lf 3375457))) (node (node (node (lf 1433759) (lf 10200743943) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 52232641372183) (lf 141303956054201)) (node (node (lf 101715631349909) (lf 100066832859176) (lf 101715631349909) (lf 101715631349909)) (lf 139101174472891) (lf 16980353243) (lf 141304359002337)) (node (node (lf 1306066984232058915) (lf 128657222615126) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9445602264933595545776) (lf 6778560549) (lf 3522863)) (node (lf 102815948431523) (lf 113813212455107) (lf 7584129101) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 5302214727) (lf 69826438291503)) (node (node (lf 1243008891726479364) (lf 15435874311) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 66524816023607) (lf 48934106505241) (lf 1024093)) (node (node (lf 6241394717) (lf 12214632502) (lf 6241394717) (lf 6241394717)) (lf 69823350956079) (lf 52232909938719) (lf 3195139)) (node (node (lf 56628540153895) (lf 15435874404) (lf 56628540153895) (lf 56628540153895)) (lf 918844288368394372) (lf 66528037642343) (lf 3522881))) (node (node (node (lf 581639) (lf 12482723845) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 53331750412361) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 14630920282) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 16711950553) (lf 17249067231)) (node (node (lf 10805829783) (lf 136351925076026) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 8265145767599913156766) (lf 3293453)) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023044291) (lf 136905372803303) (lf 3359063))) (node (node (node (lf 1679517) (lf 15704342533) (lf 1679517) (lf 1679517)) (lf 8855301943827497320592) (lf 8855446076609772716176) (lf 1153054011731804336)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (lf 1414164371881811994) (lf 14967087323) (lf 70927023611969)) (node (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421873) (lf 123709890896033) (lf 3195163)) (node (lf 128104447385737) (lf 128107668906181) (lf 7181262891) (lf 3490145))) (node (node (node (lf 139273) (lf 12214255623) (lf 139273) (lf 139273)) (lf 1396149973103861782) (lf 1540279456911376406) (lf 140754200232120)) (node (node (lf 7969822190145161576584) (lf 117659019165736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953559213) (lf 15101304989) (lf 141304358969537)) (node (node (lf 93469629776035) (lf 139652339056726) (lf 93469629776035) (lf 93469629776035)) (lf 9445602263833815416992) (lf 1612345848116068390) (lf 3359031)) (node (lf 1053944579064430763) (lf 1679437) (lf 8389435469) (lf 3342709)))) (node (node (node (node (lf 73733) (lf 1105925) (lf 73733) (lf 73733)) (lf 12819243183) (lf 7449862223) (lf 132507192058063)) (node (node (lf 10537345173) (lf 16107044871) (lf 10537345173) (lf 10537345173)) (lf 35737953443865) (lf 66526963769369) (lf 16980353213)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 69823216705583) (lf 69825364418591) (lf 3326211)) (node (node (lf 56628540203047) (lf 16912449636) (lf 56628540203047) (lf 56628540203047)) (lf 47834058006599) (lf 66527500754985) (lf 3211591))) (node (node (node (lf 1630343) (lf 13422362629) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 62128917192777) (lf 1974385)) (node (node (lf 118207768879251) (lf 15435874321) (lf 118207768879251) (lf 118207768879251)) (lf 16711688377) (lf 16711884953) (lf 17114587327)) (node (node (lf 12819095707) (lf 117660629778496) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751483038) (lf 9371950412022486253726) (lf 3244303)) (node (node (lf 89464347826477860678582308) (lf 139654889193596) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1646665) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 385041) (lf 16643981317) (lf 385041) (lf 385041)) (lf 12685090965) (lf 14832672917) (lf 1024121)) (node (node (lf 84626873552489231146975240) (lf 123155503644696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1548349) (lf 68725987057755) (lf 70926889525345)) (node (node (lf 123708011454621) (lf 131954818023496) (lf 123708011454621) (lf 123708011454621)) (lf 106115691389089) (lf 8302034753247350751392) (lf 3522851)) (node (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 8389533803) (lf 3457383))) (node (node (node (lf 1187977) (lf 12885426183) (lf 1187977) (lf 1187977)) (lf 105015777091751) (lf 119311441649815) (lf 2072811)) (node (node (lf 50029859659795) (lf 126455112319016) (lf 50029859659795) (lf 50029859659795)) (lf 139101174472861) (lf 16980353181) (lf 141304224686305)) (node (node (lf 55528357437477) (lf 128657491050586) (lf 55528357437477) (lf 55528357437477)) (lf 1450199766641705027) (lf 131407277777063) (lf 3506487)) (node (lf 401453) (lf 5436448837) (lf 62129856929895) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 14832771277) (lf 69826572574799)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (lf 104465954168982) (lf 999917878962077846) (lf 2089147)) (node (node (lf 837756402579759250) (lf 139649252048936) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356244535) (lf 69825498701915) (lf 141303956119745)) (node (node (lf 774711505958748292) (lf 15033204832) (lf 774711505958748292) (lf 774711505958748292)) (lf 1613893) (lf 1071984270166769830) (lf 3277117))) (node (node (node (lf 1220741) (lf 1187973) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 14966972619) (lf 131407411994831)) (node (node (lf 17044108140563) (lf 16912539772) (lf 17044108140563) (lf 17044108140563)) (lf 12416639145) (lf 14564384921) (lf 69826438225983)) (node (node (lf 14832607389) (lf 117660227125306) (lf 14832607389) (lf 14832607389)) (lf 106115691372719) (lf 123710025162911) (lf 3547567)) (node (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 66527500738633) (lf 3457353))) (node (node (node (lf 7379382255801213173892) (lf 14630821978) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132504104607919) (lf 132506252353743) (lf 132507192074449)) (node (node (lf 118208171532435) (lf 16643981329) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184553) (lf 1794139) (lf 70927023841377)) (node (node (lf 8191210140627843104918) (lf 128655746220096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 70922862469153) (lf 106390194929471083827036192) (lf 3227925)) (node (lf 97318121824421) (lf 99135754527527676485861384) (lf 136904835670185) (lf 3277149))) (node (node (node (lf 1302663) (lf 17046741118) (lf 1302663) (lf 1302663)) (lf 12349374612) (lf 120960776175764) (lf 13872528070709319761976)) (node (node (lf 88520954929301) (lf 136349643374616) (lf 88520954929301) (lf 88520954929301)) (lf 11658900734477227884572) (lf 12839492374438441746460) (lf 70926620958785)) (node (node (lf 8265006124671490523280) (lf 123159664394326) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557105825) (lf 860261) (lf 3457321)) (node (lf 58827831894059) (lf 58829979607107) (lf 7181475885) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 5436465223) (lf 69826438324303)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 66526963769431) (lf 1144052859522465978)) (node (node (lf 2214830107) (lf 117659958689846) (lf 2214830107) (lf 2214830107)) (lf 35738356211759) (lf 69825498701903) (lf 9482770504547611443392)) (node (node (lf 56627600613411) (lf 136354475212896) (lf 56627600613411) (lf 56627600613411)) (lf 13490495683) (lf 66527500755045) (lf 3440961))) (node (node (node (lf 73735) (lf 11275378728) (lf 73735) (lf 73735)) (lf 1450033) (lf 16040845519) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 10201735192) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719513) (lf 136903762043081) (lf 14093889002892771967038)) (node (node (lf 4228112411) (lf 126456320278586) (lf 4228112411) (lf 4228112411)) (lf 105015911309471) (lf 140202699579599) (lf 3195149)) (node (node (lf 127005875298467) (lf 138554169589866) (lf 127005875298467) (lf 127005875298467)) (lf 127008023060679) (lf 66528037642281) (lf 3178833))) (node (node (node (lf 630801) (lf 1089636) (lf 630801) (lf 630801)) (lf 132504104607913) (lf 8265082710607389065360) (lf 141303419314353)) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1531963) (lf 1558297154291458074) (lf 70927023808577)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 96718788228421268019740704) (lf 123710025179345) (lf 3473689)) (node (lf 128104984289447) (lf 128107132035271) (lf 1925227) (lf 3408225))) (node (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 31339772698647) (lf 1540282755513507910) (lf 136904835801273)) (node (node (lf 6789122479188201341064) (lf 102265856147496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107373) (lf 14832853149) (lf 141304359002305)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 9445602264933595545760) (lf 1892455) (lf 3178801)) (node (lf 129204227498147) (lf 129206509461699) (lf 7584129069) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (lf 91277957943850287122169894) (lf 6375989323) (lf 132507192090855)) (node (node (lf 1243008891927830532) (lf 15436144742) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 31339772715033) (lf 66526426882073) (lf 1024061)) (node (node (lf 4093878293) (lf 126456051843126) (lf 4093878293) (lf 4093878293)) (lf 69823350956063) (lf 69825364451407) (lf 3219847)) (node (node (lf 30239724199971) (lf 15704342628) (lf 30239724199971) (lf 30239724199971)) (lf 1630279) (lf 62129454243913) (lf 3547567))) (node (node (node (lf 1122439) (lf 12483338298) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 47832447049751) (lf 15033573472) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297241) (lf 15101272217) (lf 17249067199)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 7084410014100092207262) (lf 9371954918371161194654) (lf 3326221)) (node (node (lf 8486322024707295297670) (lf 139654083887216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023109831) (lf 132506789404873) (lf 3408215))) (node (node (node (lf 1679533) (lf 15704563818) (lf 1679533) (lf 1679533)) (lf 8855301943827497287824) (lf 14832836805) (lf 1085498367650955440)) (node (node (lf 31338296188951) (lf 109961363914776) (lf 31338296188951) (lf 31338296188951)) (lf 11584834534455803985946) (lf 999920078253801626) (lf 70926889590897)) (node (node (lf 53330676293657) (lf 13422592072) (lf 53330676293657) (lf 53330676293657)) (lf 106115691421857) (lf 141302345474209) (lf 3522847)) (node (lf 128105521225897) (lf 128106595131529) (lf 1630363545428901930) (lf 3514795))) (node (node (node (lf 270353) (lf 12214919222) (lf 270353) (lf 270353)) (lf 1396146674501730326) (lf 12617996333166656798742) (lf 136904768684216)) (node (node (lf 7969822190145161560200) (lf 119858042454056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953559197) (lf 139103322218701) (lf 141304224751857)) (node (node (lf 1351717) (lf 123159932829786) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 13208364209916567142438) (lf 3408183)) (node (lf 1053944579064422562) (lf 5436448843) (lf 8389435437) (lf 3252619)))) (node (node (node (node (lf 172037) (lf 1089543) (lf 172037) (lf 172037)) (lf 16040468655) (lf 14027448519) (lf 132507192058031)) (node (node (lf 10537345173) (lf 16107233392) (lf 10537345173) (lf 10537345173)) (lf 66524816023593) (lf 66526426767385) (lf 141304224522429)) (node (node (lf 10805813397) (lf 138550679928886) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 123710025195735) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 17046683748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687899719) (lf 57731273269289) (lf 3227975))) (node (node (node (lf 40134926082057) (lf 13422862408) (lf 40134926082057) (lf 40134926082057)) (lf 91880723694654925561987088) (lf 101553310987325458780586000) (lf 7583965233)) (node (node (lf 100615985504407) (lf 15704342545) (lf 100615985504407) (lf 100615985504407)) (lf 12416524441) (lf 136904298930377) (lf 1153061708313116862)) (node (node (lf 14966579355) (lf 119859653066816) (lf 14966579355) (lf 14966579355)) (lf 9371806279240076607646) (lf 1843297) (lf 3293455)) (node (lf 89464347790445215167578120) (lf 99135164195684672269221896) (lf 128108608430249) (lf 3539287))) (node (node (node (lf 647185) (lf 16644087928) (lf 647185) (lf 647185)) (lf 12416491669) (lf 14765719748) (lf 991333)) (node (node (lf 84628054252200188107210772) (lf 10201366552) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738222026797) (lf 53332555816989) (lf 70926889525313)) (node (node (lf 123708011454617) (lf 136352864600136) (lf 123708011454617) (lf 123708011454617)) (lf 141300197744825) (lf 9445746397716005191840) (lf 3227943)) (node (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 7584178253) (lf 3506535))) (node (node (node (lf 1319057) (lf 12886007872) (lf 1319057) (lf 1319057)) (lf 105015777091735) (lf 122609976533143) (lf 2072795)) (node (node (lf 50031738740763) (lf 128654135607336) (lf 50031738740763) (lf 50031738740763)) (lf 16980091053) (lf 9298167940976811278492) (lf 141304224686273)) (node (node (lf 95119098552483) (lf 131956025983066) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 128108608413863) (lf 3522871)) (node (lf 11879686315) (lf 663629) (lf 69826572574827) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2176965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c650382ab091619dc2c581890d82008400e8aed105a07043b18729101a293435640039082000c138830706261bb2138c0db01b202941388865152e2ae2138c0db0916029433882710da6216454f8ab484e3036c24580a5151e122c55a4003815a210406d80d909160294410800310361e441388313061e21943018aa10de61bc403088511092216439e849b0e3620f43cf83a5153a008400e8a53047a06fc4f885748f231b042458a5710ca2a8437986f110a2212442c849b107a2a74010801d14a606543c84a578d82122c010801d15da20b45578851141e21243818859047a0d3c3c5878f0e521c84406876514ae07142d8883c955f2bb441686c1032a2aba576c48b153620f4426849b10921be4330886095cb0a3c011801d053a20b450381a90ce621442c585c7107a286e572839f14361f7a575c67314ce162c2e385c310a220f442c839f15d318042b84ae7896a2122572c58b031206a42e38851107a0e7c2ba4ae3851e2b863d187630046008400e8a0714fa0624339858b15c220b40df8a1310a216ec2da883d10b218fc1e34a138046007425c8a1295c3162c011801d14ce171c5098850946728cc3554a2990721bec38288611452216256fc6010b1a15ca56ec39f08dd2b6e2f1884c864b0c941434ad98352160a538c0230042007450382ab031219cc2c58a73038229c441e4ad78a161ab2235c0b11062029424584970922125423580db10ba212441e8a7d15a61b0438387030de620e442c88650d5a2034394878b069e08f454e4ad5875e1602569c30514dd2b463548acf94561f32566c22700e52b2e39087d09593129453e4ac7828a27da562c5b50ce11ae635c8a6e8827104c3544a73804200742c585c714e52b0e28f8482954f12bc5534ac1889a171432d4abf857a19d2550c48b1492121442483af15412af617c86a0953327643b14a0194160ebc4288195105a280416386768ea31f5c3a84a938d5a20f450d881693ff126c24f88490e0e2172376ca9310c9180e54c885d0d821bb437886f310c22164424849b086e20f450589f7072e0ebc280852b10a2211430184dd0a8a15e44ff87cc957719c42e085bb155a216442886010d552ae654c885d0916008400e8a490ce221242c5849b107a17042e38859105a1ba43c8c1c1047a1d9c3c8834e956f17043384ab5903a27dc3388501090a10ac55686ad15671b2436986d510c2216442485c10b6a13cc1dd837f08bd283e24d8a0e94af1b0452b86ad10a214041d784869563182c2bc4aaf93ee14043568aad90261c843bc827295570e4c22f4aa98eea203c3c54a8f93ee19d4338850115062a3a54bc48b152d2a9e50086709543126c41e4a978ce2280441e849b152d28060c48a0115412a9639087fc8d73122c35c848295471ff43ff878e953f16d42e18a9f10a12a3e3b18a8e954321442e38a9f832a20b254ec82d1537171c5184a99893a2a5e52488488ddb1bb43758849093a217254ac6ad083a1aaa549c68710692a4618982728eab20243aa4a8f951e0b044164a8f8b16008400e8195038a214411e85b510b12a361c88a8895170ac437d867300360be4503826306ea05bc0e58205030d2a261f6838494f30ac43838a78950f28b43564a8588de106c3544a838e5220343564a8185f20a941b74a7f849e0dca53ec2ab0ce929ee1558a79896a19d253bc6f910c229d6330884c94e7070441647918e461e42538c3c3105a0e7c0d4885094df0aac1434a6d8e461d9a534c6f514d129ae1c8845e94d30af452e4a678b7a2996163867294c71b0438286a90c0e2162530c4a50ced297e158881d140e292c11381b502de098c1ac8a5d894a19d24f7c9ef1019296e158832b050d29660d4828894af1b0438186ab0c02216252ac6f51441294e2c585990b3e216441e86f1095e19c2523c4ab148d29463668a4f8a0e1ab2526c5010905292e152828694931284523c525090529161278374948717ec2c14a41858e093c0ef4a3f8956280a51ec2fb00b128ee153828894731bec33a4a378df219d251ac397090928ce51587a294630b0433b4a2f8d96180433386ab145b1fe4515c80f101928a62f5884c944f062450340019042000440d8061033e1cf43afc7f70ebd289637d8a23856219ca510c2bd0ce50a2e411881d05620a2c194832700e5287e37d8a1d856219d250dc3c314331c943d44a178f721ffc4094a15857a1c143394a13907a0e7c1e14a118c161aaa504ca0910b9283e41e8a0d875e282e25184849413197c4264a0785560a22502c5b514071c0c3384a01875e16ec2c249ff901e1f624fec6f3098219d24fdc09b08c127e617a805893ef129424149f3885a27ca4fac1a30b7a16124f9c22b00e527c63ec89ef901e1d8a4f6c0b7016a066a4f5c2730ae627a63bd89e78fde1f724f0c72d13c12796058827493c7065413949e18bde014239dc73b0e5f014438bc7170e5d277e2fe857293bb176c4c547118e2200124edc00500a21c44403872c93b3203c3ba49d786361aaa0cec3af0901066e0cd819d13ab0014030871510121cea4e9c73b00c127462f5898c939f030c24249cd8136118a4e5c18104cd27260508462938f242c4e2c29f11d9270e4e18967093225424e1c48f092625524e0c9c1133626942c689b2938327044ca8595133127062c785a1134526fe4b4848f130d) (q (ReplayFast.packedGroup 6 0x1c9e393879495270e7c547c60b0ae12a2e28586a894ef055c01f829d01c929d6155826294e7182c2b94a71854a0dd2531c2a30ccd297e0588a57860e09d2396c72d1181232632f88c894a715f41464a4d89b20e1c2324a49832a15d2522c5b50dee19ca3bac775101e1d2a032c09304cd018e041808100ca018c37b865b0cb219ec2da863a947b0b741314a338bf6160238ac8090e2928a60ab83508e771cec030472d8bc62332389c72d00a11c463898710943707940f484cf099a03ec08083e707c6276a357c6d3061a1aba509c16f0502099a507c1a903bd0bf617e8a3c9413187c0d6858294030ab41424791876e1e424ffc017076a16042c2861f036520b641689ff11e616944ab49ff8b62168c47d49f192c616ac4cf482d905a2662432c03f01c920d62528974905b25742d589009047208c4ac85ab11f9208e2c8859311e5208633d867f1376141c4c0481b826a05041b847d98dba1b444dc867b13751ed617c82648f53186c2c047a7860e0d2a3cfc7ef0f4d1e4630e85808ed706242c447678c36160a3b2c31b15ad1d0656d88548e530b0c339472583120a22391c7290f6a11ba38fc50b0e370c4c35645778a162b5c295ca1708dd11b63ff87b888270b0c33a4411901e1ed21dfc20904cd0cc611e81c4864b0e7c2b8428b8822104a138c2b91489036627986a080430bac131400180022822001c0610e3e1d02000c0a504e202c44188001051e000c06b802115ca20e457187290cea03544068ae714de0cac4328329060a208c29f8ad70d8e218417c8a8b04ca047c0b14023887a151a010c0210d8229bc503830501b220e438386f50e0a212443288590a162b5c40687290f9a151c21e802281b30a7441681a910a2036418286c114ea218437b86eb10b221942958023897220f2010c28f0cee162c360881d004600745378a07060a089c010882d053a20e438386f50e0a0d64424886510b2098c56b816f101a06d439485bb0f461c6a010c58b0046007454d85bd107a286c428400184e202c441880a5000602bc00083bf066220e415886730b16007400f832501ca05240108a4b140e2b84182832b03121ca44328a8b0fb22bac430882d03821da439287a9142621442da85bb10b220f4362828a86630cc40ab8ae68663007c00e80e5064b1d3c39187670f4e29c2145c023003a1d8c3b487290e4a20343d486ad08da0f0a000c0d910620004336828b02ae28a2145c6c1003e0074072874b0e52203414588390dea21945698ad68517007400f80e50e9a1c843c7874b0e52203414386c1060a0d2c56b88650dd60cc443082e310690006418800102ae20e437a82b110ca142c33b858b0dea219415886c1004200745258a07060a0d640c486ad04c620340e58729105a1d8c0e04001803a007c072874f0e461d9c3a687210fa21d2c394880d0d8220c414588390dea1c14158886510b219dc192850b106a1ab42a386a914c60c7421e8601000229cc41e428b803a007c072874f0e461d9c3a687210f1e1b044188021003a29bc50382ab060a062433b834b0b160b740e08263039620b2138c8410006029413880d705161294147867485171294145452b8046007421e85970c0228cc1e3428b8d820a2c41c87070e0a212442c828b10720a3c011801d13ee12142808677072e162c295883d087a0f0c2a38acb0f4914ae2dd85c7105a0a5c52f88308517208c40e8293053a20c44168a6f140e0694242848308560514039427190821294138828b157e20e2145c2711082000c052828a877f29f4418428b803e00744fb84850a0219d4215852b0e461d3c072815710922924432828b06260efa295c6710b1612141cb8023003a1d9c3d383c3107a29f45398aa710610a2e1cb8671103a2acc145446b86fe0eea145c6710b16008c00e828b15250efe1558830851719c42dd85c714fa21444168831032a2aea138c841094a09c44208003014a11ac41c870510b21bd443286fb10c21c1c42486c110462074011801d13ee12142808397085614ac41e843d077e1e9439087d10a82136426e845f108a0dfc29683bb00e615dc41881b1051515de18d868d106914ae4fb848508560e5c28083af0aee2142235c6c11082000c052801f003a11ac43286f30dd62124430815701ca1d3439087d113ee1404295854309ba2112235c271060a02941898a6f10610e9630986a884e31b044208003014a11ac41c87070dea1c14424886510b21294138883d087a008c00e89f7090a14041cb83bf15061e8a138c9f71416140421586ad101a204c39487210ec61de41d28271106111ae42084a50d82000c011801f003a11ac43286f30de2212442c815701ca1d343a787210e461e3c3d3834f047a20b45188a9b0b161c6e41e843d078d1bb6155867688d7210400180a508d627da35cca830e9511ae28086c1003e0074356880d0e521d2c072815701b329dc424400381b211ac0018a0881b71c9c3b540039082036c24580a5000620e435c8abe8af318042bc46b989161b0438386f50e0a27fc424886510b220f45078a0b075a27dc42883970a0215de30086a9101a204c39487210ec61f6c1d28831140215dc53985990cee0b1c41643a585620a2c33b818914e509c650082728007000c41882710749180e3ff8764874b122c53e4271800620c442080db014a2b4c13886b910c9) (ReplayFast.packedGroup 6 0x221e43d891b152e2462031c0631175220e4d885e3133d21fe491871b1211217e42f89ab0bc6266243dc31b0d5921de48389a91492248229bc029004e099a299c53700de14ca439c06b00ce14ea437c143019d21ae435886f0932127c46e486f92aa127446b486b931e239c24d895e90d30e4c1ec483f871e0f62417c83f105d01f62d285af1335012603e804890c7218c4768293119d218e14e829111a1217e2ee85eb132d216e4c3849d11bd215e4c384dd12f1214e46d80b1122120fe41f8967092e2372423c0c9050d20fe247849d11b120de3e1848f0fe520960098824905f263c4b8849111cd20ae01e803b0b111e9e14782c30556239448d81570f4d209e2c688fc904b026c40fc26704ca08240c3481d8972203e2dd867690170c1c148834886a3055c14e835090130c1c148819504e62aa41a447ff8b2a28ba3fbc6c715151fd62c68ae88033216c00c47f39086202a3f3c83b10111f5e41987fe8f97218c3fb47c390961fd23e0c85f0fe51ef643387e68f5b215c3eb4799907e1f2a3cbc82b0f851e2642987c08f0b213c3de4781905e1eb210cc8370f310206423879680eb209c3c44037904a1e12012c025006d00b640f802c8037006c3c0407384320202024c025009101160128044808f0094023404180ea00bc0204011802201ca007c00f00e5003600680728033227c00c480b910e0062404c87f00311ffe43b80188fef229c00c47f5911e00623f9c8a300311f9e45580188faf226c00c47cb910600623e1c86f00311f0644b80188f7b224c00c47ad90e600623ccc87b00311e5e44580188f1321ac00c478590d20062034c0690031019e0338018807b00f400c403b8076006201bc037003100b601680188f03207400c406b80d6006201cc039003101463c48050800b1e2400240618f96018238ec7e70e391c663fb87188e931fdc3a447478fee1d1a3b6c8090f590df63ff837c81131ffc044475d90161f0a3abc80b0f011d4e40787c0842f1e5c10b416d8f2e05b2098c79702611d0e3cb87848e7f1e5c3a947378fae1ef2331c7f50cc51cce3f9866286fb1e641be42178eda085a0b6c75d02d904c63ab813081131d0c04440618e7e0182028c73700a11cc639880508e3b1ccc02840058e3a001238cc719000927b600889fe8fb300c44f6419b8066066a235c03d1675090e03c8242848301e4120424580f209120acc07702b1025600f8094847f01e411f40b9806202e20cfc033033d0ea601a83a8874f00d41d3443f80f610fa04bc01f012d110e03d8442888301ec2204041803a0102010c2bd004102060408b6888ab00f423544538dc61f621dcc03d07710eee01e83ba809300dc024408381061152227c083089d1146041845284b3020c22842538102094a128c08104a1095e040825682c3020412c407f80fe0582022c0370089059e03f8166808f00dc023416380fe058a1cac03d13e5033601c80cc819f00e406740d1807203420d9c03b0365034e01c80d284ab020412a416580fe05920dbc03b036d06d601d81b4805700ac1ca41878052061a59ac07f16a12c8e2008b2296672cd45994b6b892e2a725b4c1ff04a9108e32a84230cb52d9e567854696cb010c07b47e390161f8a5b1c44b0ac11ce639c8060871b0f141e3837907192d8628886ac8e6b01443e587348fdf144c23747ed8fda1fbc3e947158e2a001238bc23f00a21c5c3b84b5f872e16025aec4d90a852d6e261867696b3062413b4b578892196a5aac60b0d512d4e3a580e296a304cc08c8162969f170c33947b98ffe1ee423947db902618042c687da969b171c33b4b4b83520a123edc7ff0fb615ca5a4c31b05a92d1e4eb86ab168b0c344854aff835e0a32563c0b115fe2d0219dc141158d0ce619d806d06712d0e28e86ac968302c424a84748fbb1f743554b3f8fb61ffc40986aa967b038406f815711f200fc4aa4b3b8772107c2168656967313f427d805889f313dc27c805886cb0d941ac8284966f051419e4b358d0a1a3449c4b33930a1a1c4944b3185222cbe1838272965b170c5274acd80762b32595c0270056118a594c4af156d2c9e10e8658964b129423048078282122239cc8070e712c8e1c083f29643260425c8952963f1bc43384b1d90261d363ff874c8fbb1f7440a4b1b8e0a2afa3d2c7ff0f492c66251819c962f182c55c4b158ef209d23bfc7970efd2c4e1cb80a509112c464f387ba956b123455a4b0f954a199a586c49f0ccd2c2e3f787ec9613165c1924b07861a1aaa582c601073e2c0e29586a8960302c41498a9d06262bfe55082748e7b1cf40304afd873e2bee23787bb0fbb1fbc3ee857095f316cc3334af78dfe196257acacf0a852bce0ab86e70a861ff63fe86668fab1f5c3ea4af182ae2a74577c54315db10443e6480d901a203c3f44aeb814203da573c2b701e92b962fe857095c71b8c21e84990a8128d60528a3495c302841664adb8962104a390c7db0e42204c3544ad3875e16ec25783dc959712bc33b4abb82ae150a55cc1950ae52ad621e85409567204c3bcc7ff0ef12abe4098aa78ffe1f6a550c7bd0fae1df23fecacb0ff92a7e11e81c2953b02c42394a978bfe1aa238fc6d50e3d293e1608672919305342a348c5835e1622460c1af0b09008e0ab80228e5b0c3452740639192230439685db00c623123cac8190696))) (q (q (ReplayFast.packedGroup 6 0x4c2005c51508e5002611b817d0379001e003800b001214dc4278027055620ca64cc13506e51c960528724992f144c2394c81896a1bcc33a4c7b8a261ab2633c50308e52d8637a867296571bec339412d825604b43564b15836a01b40674867844e06d2425c39f18b5210e2e982d290770a9c1334027909e002c0048007004e20ce32f87c08053103c22140278016001c00480270052099c16187971656122c64b8b61107620cc58a88670626212c3e58c81108631ec633484b8016001c004884b19021fca425c84b1656142c64c484b96c220ec36488330626002c0038009004e00a413382c30f2e09a416e8b2b0916325c38d8813103211b4393834b02ae212c2558a9d10852c565958b15193312d44254b159066325c013802904ce3204421800b000e002416187970162326458a878f04d20b745b0883b02ae0d2c3708c9b8cf61f2a64ccb61107620cc0058009000e0c1c3438218992f0a3c29b4c958dee2b12649c23d192310f43214c8f894e118a646caa30695146e28d839d08dd322e2ff86aa81a704d40694c898b7a19da643c7050b8219e2642c1b30b110c8e3078738815b0c8c056827499071c743c34c7b8a2619fc0404b61800e00240058b6118f61f2a640c4a516552d860058009000e2d821a9c26706a609a25b0cb610cba1f0263fc77f04ed31f605b847296c3009c0148b6098f7009c01482f904d12d8615e8266863f0c7c5b04113869e044c1a44b038a362c0a63cc50318c531de2558c758e0e2afa639c5810b0a187c0d940c181820592638c2cb0ce931be11e81bc98db1584334855c901708f44054ae5873e2b92635c0f701e604d40b24beb8bb600621efc3db17d60f7a634c5eb0031319e05882750efa1cdc54e4c658daa142c43f4c638dd22ad2630c4a108c1317e1618c5d8142099262dc47518b32c442ba4c57832a02c41cf859f007e2d043dd87bf14da1cfc3bf81c301c60d0c13c4bfb97f60f1262ac2ff06020162629c44d07b9314605888ea96db0b8c5b6431184ea084c1888738827304e403f48b7916e003c00687c2989f0aac1424c4d894a1202109c275042609da4fcc9ff13f1312e1c98c029893003c0088038874b145c1d24c47890a10ac22a4c45893e12544b84c438a2e1aa2620c51312d130fe217863a987b093432c4c3b8dfa0362581c607073a2c0a61cc5a111f530de5ff8900986b1c1c5b44c3381c630c639f87be985f1c1c50e4c2d87960dfc0154c2b89d21182614c5db12d9309e2af856508420962612caa70649308e3d7843e984323ec2ed88fe983f0c7460ec6090d55306e08f8564983313cc2304c178866159260ac5db13350676254819c982716d433b4c11853a2f6a1d4c49b0751303e14e8157069d30360c785729817117c604c381080200aa603c5ef0e5d2f5e1868bd687370e6c2374c0581261192601c4a308bd30062f5898697ff17ac47d44378bd6237a03dc07b086d2ff623b8bfb88221e8a5fcc5eb12ad2fde2f5899497eb17ac3008994901f130c4074ae7818612c45734bf3895e06723a9c7530f992fc618686ac97df151c5ca8bed829a1cea5f5c41f08a12fa626f8be8822b123421e8ab5022a151a5f4c0fb099d2f9e01f83c296fb183c5be4be5836216225f1c0a501c12f860d5828497bf0b543ab878c875300fc1e283a9078d2dce01a802f16e622025bfc60916fd2f7621a839d07892f6e1868bd985c62f5e0ab834a97ab048c07b4bd3801e1e025e8c00f0f812e4e2708b92979f182c4d24bcd886a151a5e5c0931649007e25284bd11b1007600f801d00020382043c08708e52a1628d8a849793146c29583a48517143c1454bc78b6e2b525e2c60b13152f0e4c685ff13152f060ca8aad955a1aaa0f9c17303e52efe4a7830712412ef60d783b717610a2e1458540977712bc5b84bb98c0225125dbc9990bfe265a5dac9470bfe25225d9c0b1119d2ec6008800d00752ebe01f83c696fb18445be4bad8c2e16025d5c5ff13ad1d0e3a1881897532624300898c974f10f424d8540974b140405289f687530de41d44ba38bb624025d0ca2d10f52e7e2528670917b22f444a873a973b16cc4ab4b9b807e055c0714b998186120a5cbc713172b136c5c9c4390a81067e061828682d707140e1816b033d2e464d5843d12b51f163c187c514360b4a5c7caed15692e3650b86a897171c9c40c4b898636278a5c3c2c90cf12e1618d8274970710b41dc4b81883e113a5bfc2330c852df64e985e50e5d2dee18f831d0e752de62da867296ef12f45bac2b70ce9276e0528286820304044ed4b69897a2da25b9c43d07892dc62dd867080ef01ec03b854696df261c4b4850312f122d645a8011001a003c0404b6d847a20225b4c2c90ce91d562ed89b482071d540814b51856e19ca3adc1590e3a1d6a002c0050f411d563aa89d296772cec5a289770a26259a5a2c5070a16259259dc99312ea140c4c248219042263a574c42108560f72524c30705c60d2221dc8f10b4a252221bc43b086e1cea517c7850bc61eb24ffc0a305ee09924f9c0b108ed22ae45588ed05462342455c29b0532233a453c9190bc62452451c99309ba2612112c225045205d244fc1ad0b11226e2db8580884f10ac2138384912f00f401c84849127125454e454582ae151243fc88b10fd223e186831b1215222e356887b1689) (ReplayFast.packedGroup 6 0x1160318044808f018c023405980c601626a5c98318f626f26a4c06310560034008800f007a161a6a3c06309de13ac02c4d45824231726a1c2a1092e199a003c0a1000d2f46031801117a13506215842f118934fe4db8313129134f6489819513111f7630085970fb934ee2af8563080e0962594c70316510bbe03182ee800f018c62e8267000e34e6104812706052f4e031801117a50e5603182890b0a0e542c146d78dae1b6c4a44d37890634d604580cc80430c4c18d894d004224da699c46108ca12cc0154d3180c613c427a80589a5f2abc2b94d2d86261ac2695c7df0e6e12342858adc9a5306542cf8574993b0b1c3828c9c96232c4423b43f1884a0e0c1f84d27802a033a685c13b1a1504461db84470221349608f807e9a470eb42404d2180c630f427c4d1f80c61954329824d089613e417e86a0818f031c033427b863609ea68ec2590ab5346e0a18145050d28060d28a009a3312ac2404d178362160a68ac42b1599344e3058cd69a232524687c5eb1285343649985eb1259342e0478106917b0a4c18388bc9a1316442c6895c90e7018c00688729a0f15c42c9858d120134160d282849a07018c0078011001a1f2a1cac141072934064b485eb12dd33fe114882a99e3032c241482b80c620aa663c7551339315e24a8c5698cb0d046324cbf8526331a579c49d15e518ce3688cf08c6318c4038863298af0a4462b4c118bfa32fa5edc6d518212f5e36a8bd697b31b845ed48bd8dc22f62428c85111792bce1508af299cf1b7c6734bdd891a2f72572c59715c908862508c1883e708840f9478980c6003c00680110f1133f62f589008fcf018c007800d00221f9a3aac755135d213e047884e959b018c566482b801e20aa67dc2a506560a1267cc31b04e522ee1cb857480c7018c45d4cf78e9a180c0718725038133d634d870c99e7141c26e8540838b00fc14e81c499e3142c54b4cef891a2b72676c50b19d711dc50b8ad699d3030c154828899cf0b8c4054ce581420afc1334a438312290a5c3c705170d338e37a8b689907123c633417182e2061a173cc8305cd3386050826896cb068414248cd857e12ec0508b6480c7198403188cc8ad716ac01f829d02ae08f421e85470fa2180c3d281c50ad62eba66fc0cf1959337625e8c12979b143c5e64cdb830e098a66cc16f030d018e33e806299af0a442c981950ae61f843bf8a908f731ee44094cd58daa141c38d4cd382ae2a0c3e6854699a3142c24889e5154227ca667cc25102533362898adc847708d411d451d815e14742394a85882228ac5424ccb862e04c2198c5b1007e0a7419842e585ca0d22664c5ff160d331e18989e4998b0c5418b8322998705342a14cc182ae2bd265fc59715f90c8619086090d6132f6208851a997706242c24cb98142118265bc5c3196b0ad43394caf921224e458b8930995b0a24433828694931b7c52442f184c60bbe17782f100b130761078c1c995716f45184ca785820b0c0224c5584560cfc037863695fb125457e412f894a117a08cc4d70d1a04cc08c81068223187429184308207134c266812f0222040a624c44d0966156a5dec705049a0db2458c8b1001e003400887d697632c64506814301992e8622687090ac922be41488ad0e691e5e457800f002200343cb4b398282033a55ec9f904e609d40ca80b111c127e64f1896a847708ec39d4007800e27e244bc00718a921ce0038c48906f001c5de482b800e2ec2034c00700d11ffe003887280cf001c0334039800e00e2035c00700d500ee003803a8f83001c44b403d800e00f2377c007167113e600384f885fb001c17e4059800e0162137c5130d51086625d80f081b304740834075800e00ec01c80d9051201d437787bd0df61f0438086c1195a1f5c3408219063609ba3e1c007195509be00387bd0f860064033803b007200f4034806b0cfe19f404085390f5a18dc28384890b122a5c3f988370f1216543ff881308da2a9c633826f14e5036603a87010f861bbc3de86fb0f821b046568019051e0ae415d82a50f021e5c3eb85af093a199c3fc8a2b01b21a0410c40d9800e00ec01e831b13ae1ffc2fd85890f1101d60038cad00320be4034806b00ea0a3c15e82bb054a1f043cb87d70cfa1a8433d86810f7a18dc10c831b105613cc3c487c3093a1ffa03ac0d905f22af4003807504c6081459c40d9800e00ec01c8ba10512001c06c806700d232ca5d0c00701b2019c03482a519650d7617c835d023e099206cccad00320be41b68371051e0af415c82bb054a1f043c087970fae16bc06c867f02ba329c04087c30d0219ec24e82190f7a199c2838ba081b3001c17c806701b2058a656c00705f2019c03486ff195a32bc15d82a5196a014c3508cb306e213cc0b14cb58dfe0be43508007195a0a9415d8075195e1bfc17c806700d213e46588371196719ec340833e9963048c0b14caf8dfe0be4126800700ea32ba656c00700ea1bfc17c8067007600e40348cad049a32be59c86a0995b1bfc17c868106da19ec144833e8c4b18942c44cab8bf6180441587889953099413482c1030d329e36586d719361ef2652c0b101bd328e2e084bf0ce1328625f8b70993f12fc6434c9d8b8619e2501c5c31405213e09d80ce9067144c54b45378b722b6228ac39f02fb140c237400b815e002a013c0ff0616)) (q (ReplayFast.packedGroup 6 0x2584508829d09362c7459e4e1f8cc224b44a1899f11f6261c46f8e099c122fc26fdcd731341227e037889e820b01c459184d7020a368a2acc37f0771047659284bd0cde0a2404780ce820b01b4046846107aa0874113822b00e204146fd84b51bee1c242028559005600541bf81070b12047413885cc9bf7385c32c835b06b20992082c06d011a118410e8227045601c434281d30672041470e4d33935e182c4d3410580da023423084b7094212d41ea8105002a0dfc067858914761732082c06d011a01a4699810500ae37a46fd4e1d9c2e1964334870a9c3719646d14da59b4a2524370898c9c330afc1324e1787a2101422747ff8f821ffa642c5bd1909385600680189c2706544ef4e118d9a2632707c9b713261b8c4dd4e0d926224b4517c5db1265046e008800d145e340a046c08d0235382e4da894d0dd226426dacdb5137a26d436889909c0f19fc3428dd29c0b197c7004dfb820e342c0468a3b030e09a26f4c05500ae0c0a0e9c68d03a510064de89b50da625320e9c401113e074c007447b88f60ee244fc145027a37ec26b41d38d12074c44f85c11bc5377611e89428eab19843aa4a878e1a19d244fc67f1ba1074e44f840116461a1410e822b00da005c009802b07760154202810709ae37a45438ddd0d8219642e581d30cea129425a853a9bbb2a1c280867f043a08ac03683050b16381470386ad10262a9c6ef8ddc9c0f004c28f84a5164a12140c081770cfe162c2e586590142097c38280cd1c0e198449689951286265c4c388fb11be2844704cb8b17b5381e4b089af134e24144a6899111d2284424d829d02ae00fc67b88129c0b19fc6e94a878302173244fc22b150e0f2c44f4a8788022c8c342822b00da005c009802b00aa101408384d70cfe140444f83b90a3e2a1c2da8da2950f19fc6d1821d04560c142c585b90cb21b0438583591bb20c9c4358a871b9d380e3628db29c0323ec4ca8997122a28446ffcaaf162d37f66db89a29bf71a245914df98d5a1aac6e186011b8937de38486589bd337a46fac145027a135a6f4c00f159a088c0ba44018d1a1a1420083d5072601bc038833f1bd20cf26f9c937125a178c4984de988c235066f680a30306016208dc11b020d270e21486588d87270c4af8971091a263a290c6c3137637a44de440180de1a340388685067e0cf400b8013060a00ac02a8401080a041c26b86890cfe14042948521085e35046f98dc106b61c1432c867506aa116c1324df38b16374c36186ad1bae204c553865f1bb537c62ee89469bdf17744c54d3d9a7a23e26f6c2f71bd70a941314de98db2264a6f3c6fb1b4537963448de38cfe368a6f0c39f052e2b1a6efcaa70cc2376a6eec96112e626bc54989a69bb7265c4b489951526255a6e8cdd71b9719746e8435b86be0d6c32c46c38d86372c4dc46c38d861b344c84a87950e375a6ecc2bb18b92a1e4558a870ccd375e4d6899b0bc626e25e7cbcf135937564cb860b1329374e44189bc9ba3197c4ce4dcf9376373632f899e9b971b1c4c74dc190be37026e4c2c11ab137064b08dc11369371e4de89730a1626426d6cdad12d137164c4850b12d5370e4db896f0a1626326e0c9bd12e626bc4c889a71a562b926dfc96f136e268c4d58db91b7b182c57d4dbb936e268c53989aa9b73268c1cf895c9b6f176c4d04db59b6a26dc363898c9b6b1b1436e89929b6726dc36489489b6325c4285898e9b5f26fc4cd4dad8a16261a6d5c969185330a44b74da991c6369e2ed88de9b4b1b7c36e89409b47217c663419b833609ca634cc690f091ea62da87a88f7b003c3de4da1880a10242b242af86da0dc415781629b3f102417b4d9d8a06123c2374d9b894e32e26ccc4a71b26028423084090dde225c6cbc18504d536562ed891a9b2702846474d91923617ac48f410181f604026c7c227036514be58c8a0d0a6214bc4394d8d914e247a6abcd5712d936262518d228aa315446c44d8b89b2117a6c4c54b08bd35464b78d5112d1361e1da803c9b0b055c4c94aa3876e0ca41938aa29b07267c2f589bc9b030ed42c44d7d9afa26da6bfc5510a9e19623dec00d00221ef26bec9b10bb6267a6bdc329159a0a94193887305112a8e0078aa29af3253c37289b69aef09743504d758896225c3504d738bc626526b8c2a716952a8e1da83b7001a00f23f9c011001a003c3f945af854e296224ec93d0dce259a05cc08501710fb6170807a878f0fb421884050709095624e85af1546356a014c3c300520f1a0eec1df03ba081412a4d05854e34126b7c5e312b5094e10282529adb107c1dc4d6b896e34c42304aa39546199a191c61106450bde17b82f500b135a639484130986172a6b3c50709222c026b2c5c709720ad433b4d639ac6235414a88d09ac70a8414d890a8273159409c855a9ac312e42e08b1e9abf080c0fa4d5d83620a12640c2bd1901356e3748d5a9a5f34bc3544a738c161c845394d5b847a303a6acc18104c52e0e2c18b830b09355e2f189689aab17ac4b441f183e2003a326c64d0abd354e1f1873a9aa317ac4b94ae184c62b841344d4f8bc625b26a6c291031a2a42653cca711f616744ca4ca78b1e16a447e406380c6329a178c06305e1225e0318896906f018c41b400f80c6003a006c0630019004603180108ddf018c37744f980c613e217ec06305f9) (ReplayFast.packedGroup 6 0x176c4a14e9783da05d274ac65f1c0134fe69f891a9d27251418989169d231a342b24e01922a250c1898e0085d70bac6ec48a7914e0c4c745c9430bc6251a6efc5db128d344e4b588f5127a25b4689890e8acb19fc2b24cd19c7e38022b2ce491d1615925f0ce73019d15962b28e490d0a03c474385c10db6015c2e1858b17c21c1415e867508b612f4252826719b2313c3448dd31bbe269c4b08905123e39144b988e913220e7c6684ddf9bbe1b1c747c661130d377e6ef88130cc237547304be18812015c02a8c091bd22f8422d866f04c92f8662f846101363a3c685852d0a520eec24280cd05562f82747c68918be162c7478a7d1ba632be2908cae9d1f1a2462f858b0d8219ac703826319b2313c657ccaf1c0a394443f860b1b893a364d3899d136a24144a6891f0c02335a657ce2d102620645538727195e31142f18e8896db2db44de4e8b8b6a3a1a703c6891c0d159672484b5185613a474386db0e06015420285650cea03b415e81389d13245418d8e009d0f1a246d14cd1852e33425b6c939135226dc483894f16da2482685cd0b09053a165fb89a29d0719844cc435f86be2632705cda51c153a063008b069ccf2cc4733877a966306545984e7f97162c1a720cbf117721aa2716ce2d155e390273ec0b1170938ee4c4892b1c762502622c931135e262c4a388ff17b6238a249c493188a125c4a84e7b924a0c3449d4e77896e32e272ac6ad1c72182c73b4887910e39544984b0f961e204a73ccd250abd023e0478038977f2efc49c4e77925e0c344a24e73828639ca73ac313124536c66d889ba9ce704ec26b4e5f9cbe1aa272aca971265381672a8b07126e38144954e71861a24ac285892697732ee44a44e6f854e098a736c989064a2552735c96b153a2382734c96d153a238a0fec1fd0c85399e4f38d2893f3249c487893d060e27e2732c90d15ba245a6eecddd11f5398e7258dcc8117022c01c42cd859a207a6cac9151b2a24626c8cd911229398649689d71229397e72f8601123621ec4994e5f925e21ec48b4e5d82fe05d272dc06d0c7131a60078c689cb3061413149d193a2261a72bc9230626242272ac94f127a2a2c4a04e5392e6269c56e89609ca325b44c58e3915ad393e1438285007206ac4394e4d97162f5a725c65f1c7d392633f8e329c8f2abc359449391b2124c46b4df78c3e091c6fb4be18a5214b4242884710e62f843e04e45926e0c6c48f40d381ee209406980f29c870f541e8855a9c8324dc4d389af123e182c4eb4e3f925a0c344a14e3d926e0c344a64e3b8c162c1a71cc931061a251a71bc307128503c634680f09c6b38843558aaf1c69388671086010bfe268271ac6ab102a2c2c32189a312ba0c944b74e219346182c4d54e1b857a099236dc5c100551b6636c899113721b9c4a646d98db2252c370898e8db31b6436d89409c2f05044394e058fee249a6d9c6f5157d32166428cdf131a1b4c4a04cdf8da21b544a44c85932626dc374894e98ab1b3c3658948880336cc20046e580de38d212ac2a104a91b5e37286d713661b7c4a546e5929a26e437289b4964f0aa413340f18d1203c2277c141027b04f40488066820b003c681800d18d103c608284d501e109f61158b2681e31a1408284ed08ae1174274840909de03c42e0827d057a219e17b826484fb1c2c19c40f189de03c40828409185a115c342848109da1174274802b002e219c13e8dc10b7a047462a8c8484fb0cf419c870d00de19d431b827d056a16242e548678b8616d44338b1b067a0ce40a08a068a4314844c886d51299148636486c7128113be08284ed1c650d7e600899081e304142048c2d09de115c342848109da351c22e84e900e201b41158227043a385c1af8015002e0e3c2c48e3301e2368c3828c3c81e30ce40b280f10b961c3471040f18b861964024866b01e2337a1afc10509d201c470b840908ae1a146a384ed005614842e085c71c0a0ce455f8339043a088c1ac835f0416060c41280689c0b0c9c385c70d14f91486385858b1ba614841828da30b6e17147028dd68e17087411583270e16386a71ac071067d38ce6e5899b0cc226e257bc24d15ed041634481049c630bbc134429b922a0a6c46f4e2f955e2842716c9af123e269c58b8904995f24bc65788ee8863020c2184e29925e18044994d0b9a16135a4fcc90f13f223d2701c2f704d136ce6d98e030dbe253a70ecaaf151d007600e88289ba324f449d894515ca2522078c0f104fe03da6bfc071066d04163468104913f182c359435b96460e0403541058cfe04146d141d38942389208dc35b09ad041670e8685113e046c0e9833f045608740828d7f18ea37421adc08d08c1074e70e811b14f2374208ec2a5103d046e70e8685113e046c19f80710456087470b86590e0a374208dce1d0d0a227c0e9811d1c52116c08d853b085e10841ad8dd10e0a19641aa82649c57182c66786b282370c9c294811a9c533744713c7051439047644f8dd10b82170c2da87051812219c50e84d708b60472712c483090221cc06483b10079387670e8da29c4711845038cb90136033a710c2b50ce9387644f8685067a041410e822b00e20ce41828b1d1afe37443818a7c963b140470b853b1c3a1964360870b164a17042e185b50126115424280a50186387c4d7894d137a269c482899111d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c246904eb98b263ae2679c6c719e5347e3848d1e98cb0b3c6324529855214a2761c2491d8514562468514906f06c441b4565859e159217dc6ff05f528061938a009e4f0a943da44938cca124a23dc42b08f51816397871313a61c443028199833215ca792c50b16a93c8e120834c9cd739ac48b4f21896219da758c9b7134638847584f1f8cb6108c2274f1d927a1b544b34f1b93d22c5a78ccab317093c5e78b859f0b2e240278bc95d0b3223ca78ac91f16622412789c913166223e26f7cdef13193c3e2608f0e9bc3251449e890b11aa24ec6f088f09e23130416186789e1f0b2c33c4aa99552297a786c2ab0ce5297e1498a5e96db10045b64f0b826a01fa08cc68902313c2616586768873055c447878f0fa2204c5eb834f0516152418f8b4705be0b8410884390e753c1e2cf88fa9e0b262437489448cd319fc3344f03936a18044de4f01933218044cf4e5b80de396a730ce61133d19a63348e869dff06d46274efd89d212d422f4e15801e3852758c9ab1202246c6ff8eb09df7022c40f4ed9840a081c1344e1f9c3e2ae2744c00d1db101960bb80649c3b17744cb4d73932a31fe33089a696eb1f8414b80b118fd2bee4cf8661137919a6344866881a7028416184bd01a528462608b74910705bc01d4577873e15da334cd731c922bec38286690d821a142e0858b110624dc4de89af12c234cc4a68b0710262a9c5478325072e12044b9488395f6392438286c10d0a17042c588831c3a19844ab8a11073e25a270ecc4d072e1984508c9971c3a284257dcd731df61a1472485c10b163a2449b89bd135e25844c88d331dfa371c4b9839f091a2bea77ec9bd094a27dc6268675014a0e5c1478a8f0fc21dfc5c28a7d123d3a262c58e490b82170c3428efb0cc2267c4cb892d130e1b1c7448a7d094a36b46ed8aaf16a928464cb8e3f14213bee7248ef989d212d477bc0f108bd3bd61dd81411de700540664ef192ea182c4b64eef92b6182c4b14dd59baa267a76dc93712c224144a68edb123d35ce4d08d73134d3bb6102820906e13bae49586e712453ba637389449dcf268c4a4891b16622402772c9a1128e246459888fe9dc7262c0ab88e29aff01bc6bf4ee1830a39ba31ac06f00da18d276fc137028203d2433c2b910cd31a6008800d18d13b762ba87df0e6e2b7276dc39f1ccd3b6600780110f093b5e232881f04ce060c6a34ed3929a264448f89731da623a219bc06f00e2188419b86be9dab23ec4a18b3112293b4e0ab8ca4817b02f401c4ed190261de465f47958f2a2842767c5db11c53b362ed89309d97082410381d88a532e64674819f0a5214b45664d9f9b263b146cf8dd89d0326d44a68e81126d3b2608f812104c93b1e37f86a09d8b12ec65c42fb85f61a8245bc011116d3b0e15c818503b13b0612782b90e120bdc1b64ebf858a057c1ba48c980a21cbc3d988c89d7b184c1d185709193274c22088c897a700345e944498892102a75dc0a501bd393e15283ad075635ec4238e4e9d73064c30a857285cb00d40198574840308dc1724171840205c2221c10708853ade6bd82869d6b0a7c15088ce9d6724bc30589309d6324cc4eb891a888712ec4e440bb817600e21fec0030f660f0c1e283fd08853abe0a8873a9d2313a473b4e2d9c421aaa703c9e713bd333e4b0839f12e52f460068bd08edf333c3fb42438e721dbc1214dc191f2262c58b891281e303c40838e490b6a13b47434caf857a207a36dc1351a7515964478bbe8aab15541b841078d0a392407884e909da041c20486db185a3134344868d0aca0e3c6e046db9c9203c427484ed08ba115c08384090b16170c36d8c2d002e3134344868d1636381c40f82c3055632ba715c119130d387e4f48b309c233a0c4da4b11864a0e7c5884dd186e219ac1b54d6f9d1e2642327c92511e625644868b31127519364c389dd131919163658e10820f1354078c0f11d223924344867f0c8a041c6d143819b5a04662f1898a820f16d42e183810d0a005c346801502320dfc2c58c4d072219343278e0700a601b473981b5051a32bc046c4bd1971014e26b8107011a03640298ca88c9b12d432646458c8a3a1a66dc2bd04c533462178636977b37444a34b1d9ade255a322c67f1c56392474880f10c8a1a1475680170722193e2e182f7057a2ef466d464581e23a4400a80171c921a24715868d1d5e16d42e1858b0c8a12f4252886f0d0a374c5378cae8c8b39240788e91002e0e043448e2b0d1a3abc2da85c30a02162c3428dd319a229f465c8c4f14de191432781b51ce601c458e8e1f1c7933466e98cd10cc238b2757c5c30e0a2afc337845b103d3ab629089bd13261b844a74e2b8cfe1a24724851f0a021a3475786850b6a1c0c2e0858b096a2afc6e98ead135e25844d389731c7a38aa757c51f0a021c0c25a8abf1c0e16d42e185c10b1635e44098aa71bb6198453e8e2c9d5b1b247454ea18d52182c7504eab854e0992326c64d0ab93aa64a38e558bb6252271bce37125935e672a86a898ab31544dd89b30da6252a62acc551af13a9e75389bb12961b544c74ea79d4e1b3c36689409d4f264c373894e9a7f1ab47508a971a7d3a964a1871b1229271e4e38295053223c2751c421085e1962750c9470e362462695cd2b06493a7e71086a89d3b246418989469d3710ac21785889d33) (ReplayFast.packedGroup 6 0x3dea3accf2d12411d5600b816f17050c3e25e8c51106905663828ab682a7137c0a94129887a04542a3812902b2301c3ac40098a1a02d438c873d061e0644118800902261cc2098c2b718be2ddc05084bd19ca19dc0e581d5050a0d9475780f681eb384409889ab0a061d5425e84130d821bac37d89b712923b7c409846d01ea3f0662f80a10d3e225c1c984669dbf2fc434589328eab12f43aa4e9f8b7a3df23aacca512ba0adc33b84131912162c36086eb134636e44db8fc10f7615dc4f383051e5615d2098c2b70a0611a42e784bd0cee104c2c585e3136a1bac0988901194a32244ae848d1b7d04c63aa84bd08261b0415b86770b1604c23aace9f136e1d543758b768eab173c3aa4e9f90221edc2e785030a7e1a8c7e08edf1b6a1ab474f8305101e29bc4ae80a5091a11ca7e0c2b7194a257428a848d1346319c52cc0a514b13b7e76f8fbf85f2376276fc5cf19be12f428187b7102203d44078e9e8263173c6d185e50bce140c3ae84bd08261bec375813117d233163408932826326dc4a482ab0a06216444e88c30372173c38987310262203c07a846d10261ab466286a8826326dc2818859113a230c74f8e211b76268c40988190312063c0c98aa7050a0a2475e820f060a029439c8719029e03f409840f5855614fc024895d091a319c0528a6f01ea3abe76f8f729cc33d8c73043f3884a0fca322c349069608c4757453b814203ca29ac5350d0a14ea229c6451366114c4c74ec39d860162433c4bb0142118c762840910cd3ef63418da296972d2c0d483949f7708c41848c0e9f730af44ff4d4581460b0c25e8d4501ed2cce29f8469130a2cec26e8af081bf024c59980df1862319a707c6fd189119163228e0e9f6f197c48a4fb58526239a70ac0111c291eb6008800d001e1eb27d9c8f1054623525e8ce890cbe2f427d8c5bd149d3ebe0d788c10cd60a1271bce3712293e7e0ab88d69873197c4cc45a980fa26cc2d4899880fb01f461c89029f3b176c4ad45a18b4226cc4cc85a712b916862d08f9d12bd31f64958913060e25022d0c5a11f3d14362868c7c938b0a544e243a18bbe0e826a4c2df0e5d2fae744882b0c4a1eb46a48bea9f5b166c4ac8fab8b4e26527d4c8cf1e5a23b221dc43b12853e9e125820a8b5316a44804cfd99fa24127d2c999130e237c47d8ddd06a2250a514c92b11a628a44914fa38ae2269a7c2cf85128501ee0a6807a9f43259c70989868b37163c2cd895684d702841354f9f8b5a255a7cec5a313353e6e4898b2f12813e662d385a911e5069e0d385869f2f055c46f4f95870616027c9c3b90b013e463788b789f1f3ddc4ce41dd8352077208fc165023e048c23040998132118a4e4c4bd0586272407886769f1b2524687894c9f1719844b44f8989722a6a554caa911793e1e5ba879698e312f46384f85930e237c48a892d0eea25a27c1c94511aa24f449d88f116ea242a7c0c9890dc2251276dcedb134d3dfe4748b75873e2dd26a4c5b51a912dd6694819516e93df60d482b5072a2d2a7bdc6f90ce1352630d8d489ef33cec4a34f77929a24144b089910ad623a27bac6eb1b45203e161880e9ee73b240b24f719bba0d227b7c3b30b013db63828a229ed728240074f69929a0c4c48f442b885610bc2c04f67843e086c2c1454f8a9e154c3384f6592ba17fc4ad4f63976e267a7b0c2c9101d3d7e30f86549ebb00ec01e85849eb325444aa895d0c66256a5e1cbc3132518fe285852b0c7d33fe2c28cff0b0127d62de83b913ea3d62212c429084a16027adc583085a16127acc3b9007616124fec2c313f93bbe77789589e1f1c0c2e18f0e9eaf22fc4744f0792161b4c48d48239046255c78389949eab250c3648e009ea7081c32d4f51898231c42e586709e9f25bc369893c98af2574369893a917f10dc472485592e6269c4b088e9120a315c48f4373848e0c9c1b9473b90aa226445f873a9e9b213444888b90e752d3e1638705169d3ce606182b71e72067a7a5c9bd1e2a3d26559887e9e2724ac78989409e2b24dc78a894c9e8f170c7a14ea18cb6194c10f82509d27238c2f188de8c973a8474986ac83bf192c0ef4f4587ba0f6c20284509dcf3b9c4994f2185863c8273ac275170a39d27a1c2cb1e413cf679e89469e83281c5668a6e9e2f3c5c4d188fd0b62256279fc31315593cf64c58ee31722151a79dc98b1356256c471856b11fd38be7178a8e9e732b341444f37807200ec144437386e60db409081629e6b267c78087f699af26f46998cd69e671bc45964f319d5a1aa266bc9a7129a26744de890519ae247a648c597192108d61878235069d34b635489bc874310f41d0463f8a1634b21d0c23b0c85083e1d085708257083c31f89d30256151a0a9c1530a850d0e40987eb0fa2151c35883430c85316e01a80310066316a652c4c30b8e3c225adc5c116b51dd60ab829314be1dd46524f2f91be2454796ca9d1542297a76dcedb12e53cae0c48c4e9e530b242618c868f330034008800f0f313c7678e89749c0b237436a88ea88730d0421c4df98d4637e2290c5211c0915ae24d856a84ab1b8c12a4e138b220c92704c5991c25366615f8d98833709d405b80b50335232603b88c89a7f1a8c69f4e058d4638122bbc48d0aed2f263638e088ad71ba42b5424387462f2203cc0790485041600881049a43)) (q (ReplayFast.packedGroup 6 0xb045228b2d0d8202a406f84e109c611ac4a684dd0d1a24fa271c8e909ba1a3446d44e192e61374346896488d706ec26e830306f31a344c241bb937a371c08c40df8b6a28547f080891e660b045228b2d0d8202a42da8a3109162cb41608a451e6628547c4804701be06ec4de897511d60d6e5548938837706ec187c8df0cc223a20ddc1bb124e0c0e768871e837706ec0efc9690cc225ca0ddc71f1566297a06fc6c111aa253c49e89230a1602c43b288130ef211b413d89f303120e5c0ef8586815328c424589411226264c46e89670152037a08cced10e35037e48988dd12ce02c44c98c97023225da054c0b105260c4c3df846d0efe204c13c8a430d55022626c8fe10b6a28547f580890d0a3e443788b1f1ac20a3c1618b9f0916025c0548941122623744aa896701be1efc3bf8a5f0d0e24aa06fcb41072e1ea2054c48b0d0a199427184e109ba2c844448845122225e445988db127e23dc4b285ab007e055c05880e30e9e1d2c3cf89d917ba17dc1888712812f23a44828991129a247c4c1896112e6055c628803f016230ca044c4d91fd63f842da8a151d5a0224609828f0586025c06f88e9120a253448f89bd02ae06ec4f68b25025e024c04d80a30f822ec4504896118121e44681849b007e02a407289830e9628ac66a41bb937a055c1898dc712e62a0c24880b115ae1e2c3a58813069e038c3bc81bb04f1037e26c8089012e304c16185b5142a3f847f58ead09ba037c1818b3b130a24444b288db127e3b4c76886ac86071364044809701be304c16185b5142a3f847f5846101261a2434683030aca3ab46e98d4f0a163fba181c8df12d212447c2420186b61ffc033868d0235037e26c8089012e137460982c30b6a28547f589ed164a04bc04d80a30f822ec45048c0900561e4402b84051ed6094432b86171fca02a6346852d1a15025e2da8c94811316d450a8fe109b23fac756848b097a129425c830308d6008404484b9094a12f42458269012630c2044c4b9097a122c044894f1242241c41a88eb12c60c3c4318157007e038c3a589d914be037c134408989ba129425e808911aa242c478893d127e0a5c058850b0d1a21fc78c89228113137425284bd10c6022448788ed11a224442858bc90d1a2422044c4e109c612e425284bd091601dc7c54005807e055c3a687790f4a038c6a683c5175e0ea40548379000901de189871f0a16204c40b88190e9a1de423687d50e4e007403b8cbf119e21b446b8d4d04020e6c39887470e32025c05a80870111008675688e9120a26444a6891f137a371c4b989610042055c149803f01622a0c5a9446b894a12e425e848b0b6a28547f084d91fd63ab4235801718e6061c1cb837f0766015c232844f01263f5c2fd861718621ae44a6891f137a18fc4b946b9891612f425284b91862199426e86b91676214a35cc48b097a12943468f851ba63fb4290466d8bc63112235cb8319b205bc102846b18e50c0e25c84a50b6a3b64336830304c2082440f8cd907e7005c5c143038b6a28547f084d91fd6122c25e84a51db219b4412826701261ae405182dd097230c426e8df31fe63d742808b3b14121a343448d5f1bd20c0c0ba83f3040e062426b846b01f216046e985fb0a162efc49e890f0526007a618c9411226264c46e896710c604640588977192e30c459e4df38b6a005c63983b30706136476c866d04ce28547f08feb091612f425280930d720b7425c84dd1fe6140459d84d70d121a3407c8de9089e3f5c2fd8dd30a1614844878df310213fce25284bd09163ab433288530d1a1a242b28f851fde253c49088351fe323ac3ba89389fdf1ab47f6c8190bc61c9c6224853930a244446d893f1da60a4c42946b991d2253448f89bd05261ae276cc4b91fc216d450a867304ba3fbc7f680571db23c7a7f7c4d908c93fb675084051e3e3d9c1284feb8b6a285452286f71fd20bfc12e88971d4210142324fe98dee1a82429c48b164226144b288db127e23dc429803f0daa2a0c0ab8b5295eb2bd466a4fe79282244c796892a9fc316d472bc703096a19c26b6c3b91ada3f826f9c757169237ca5dfcfe70acb2efc2b28e569fcf374c6c682730eee1de43ab881316922d1c49186c9126d3f964bc89830bc625f27f1c44b1d413b4e4888313127d1ae6756891f0042371c35c8ed29fc318743294fdf91b2259c55d893c9fbb25cc364893c966726f44a78993124225d459988ea9fb717643474fd988b613ba64ac6710e0632546b74119930e04644c84fd78b06195c7b381b29fab170c5184fd3988e11540378d34826726f478186a88243048409981649fa30bbc1c98d929f9f19844a14fcd9226141c4884e758f1628ac3c7877910fe2e9473a4eaf890a12040a18eae9dbf3b7c69a4f379e6e3f262528a309f8f050c69a4b47968e395c3554f379b323cda7e1c4d9025d3cde7e38f370d3204ba79bc5bd1f8e19ac2e38c471f863cdc377869f1cb13cde2528fc70dd61bec2e3866b0b7a311c06480cb1f92120437c8b2501463cdc44b8fcb9cb2016279bc39101e21a0479b853916ca01c459b4fc986fe115401e807116ca1a0419e4c47894a311a7e3c4a51f8b0b0433a4c47988e27da7e1c4a51d5e3b7e037814308aa3132757cd35019a118400a84fb00553146058849118cd026625e809893c317b44f04c07896a) (ReplayFast.packedGroup 6 0x864181879691470044007800d0f821e64012803d0c7e22dc41a87e71ac21ef43f988a30ffe22c466a881308da314406987969147003c008800d007a00943e087990c7e22dc2e088350fce1ffc4588755097235843c583dd0f7a1fcc21983130daa142c6528cd30f2d1f063ff88b1001a003c008878b0fe61f043cb88a317a62dd43c485b5007a20ac2c248a38b86228c3de88350fce1ffc4588303116e19e638184b5058219e23e0c4bd0f82170c78447c1801a003c00884bd0f821ffc01280d291470044007800d1936198474448838022003c006878a906b20ac008800f001a009441a8bd30e0a1ffc45882bd004228542e0879911061e2c3f948838f122da47c348358b8629020acc4b902b11ffe439882b140d1e2e25287c08c7f12fc31f475597a21d543cb82c30f161d563aa8e15001a003c008848b17a21f043f9803d004a125424887990c7e22da3c5c79709160044007800d004a21cc29d47558c7a0044007800d0f0a041433e87478bb61eb231fc5c118a510e63d2846d17ba0e6c4ea40a9872e34a2032c2c1004100164c8863f123e1d1c21c80050b6a304c03280a908c100162b7890508d225344748293137a0c4c4c888a510c226d43868d5b173e2eec3c7858b12c23e3c24d843d0a1e00123a3c2c10cdb3f545434439932218fc4d38ead133a335c34584388a8b118c2048b24887324142c9891f032a3d2c78a85010ef631344f388ba80cb264431f84a50cee23a426c8ead137a253448f82c1087201144f68463081200ac58c8ad30a0210cc0328544887316d416080a981360a3c05486851ac22c7c24584a5096a0af404b40a9923e26f4482828f11d2024c46588a510c202a47f08a1513223ab44a6863f02ae2ec44b0849b007e03943a5874d145610e466a89370d1a260a31fc53f01bf25cc75680de8c2f050c4fd80ce8b0f1e2c51586ad1b9d080e32a82030ca514b67b38f5e8a4311fc0a18cfe885710ac67f8143090903de1828f2a818312941618d4501420de407980f70df60302270c2c315ce067c09b8f7288f717ac4c1446b8ab6158c091807e884b2f2c07243f7938a126433343b98c02165c3b743838a262c121bcc4bd1a8a27246c98cb906b7102427f432f896a30aa101c44f00ae09420f9cdd30d0a3f920d9c2e11a9103664de8507130501de7718946804329147f08d6f004233742da8c13094a29147c88fe1142a01dc59d8dc7098e3e2c285894f124223ac1bc835a80ef008460984a519ba16d433986c1091629147c8803b1fc2285403b80df01b219844cf40df836623a206cc5b5142a3f8401d8f91148a304c24586730d823374252802100ee037c2a180d9102611b40ddc66108e6237c058891481b321fc56b80d90d1a3b4a06cc0d919aa06ea06fc5b5142a1f3451586611d4901de4ba893d121e3f7c032cacf0e35008606f8a451fc235bc33285b5142a3f8401d8c131f22291433986c119ba2074252802100ee2cec24581f312d224f447a801f12a23f7c14e803f02ae16ac03241f38b6a285452280d90cca16d450a8fe10076304c7c88a450ce61b0466e881d094a008403b8b3b091607cc101854302ae0c3a101c7d10f9a1d342368a2b0d5a0c146278a6f035e029440f8c97012618fa0f9c90713e223ac4b1829d02ae043e01f854300cb1f443a68cf700ca039203bc48b166635bc59d848b10a601dc49e890f1fbe2b3c66a407796760364431809703e611b423783970406204440b875d0faa133426785430a820fdc087815700ee2342101ca331e6107ce3e888130a861c7c0ddc15711a103667e7894c80a7250448988dd14be24aa010cc1319ba16d433986c1148a3e447f08a1503e6014c2fd861d0c3e185c010801701b200420d9c94d0376247a06cc825094a2074245881f0126116434682030aca3e1461883830d56204c40c874d0e4e19b41974021903a1294412848b1eba2e0c0d7875504ce1a3401080930cc23e12029c825094a207402985830b02220c23d83b904c601bc133868d01b2116426b4053894a005c2c0858306fe0ecc0d98535104a3b5c22c868d00a506ce41284a500da06cc10184591dad07ce60984a5103a16d40f98f95084a3e4a0f9cc1319ba16d45228f911fc2285430b81f28707253c4908ff112e907ce2fd881d18123b5c049868d070500ee7f085b5142a136405486ed05563e445228cdd103a1294235882509c201bc0f9868d0d12080c01d85fb07062c8c60243839ba6129424585208077160c2c081af070600ea290c521102620643a68727188a0cbc2f189871286237c47d84e397b624b2197c8e9120a26444a68a7712c1080e5f08df514dd07ce05482ab08d6209427085b50dda129440e8cdd148a3e447f08a151676138c2968587072a0cbc0d7803b0d1e2eb430b83830bb205c40f9820304c5161e78686c10dda122c1558c4f14de06bc052881f0126161c3a58a2b08221aa423b85fb16bd161e31f86b909ba23a4482858712991ae64a088f90b0e237231fc8db127e23dc2c3c29d167914b645189bc89c7259c4b984dd12c9138605482ab08d620942da86ed094a33740678f41051218740d78f6f007511ae05480df8b6a3df2054c5b5011228c425280890b6a28c425e80891e662cb436082c1148a3f842da8a150152037c48f84dd12221a246c640df8b6a28547f080891e66))) (q (q (ReplayFast.packedGroup 6 0x242c468890d1212055c36a8c650aee205c48b87d50112150a004c0091246359c4694009954220a443688ad11ae23542d58e0519aa204c40b88190c061de423687d50e4e09d46a6851b07362e5400448539676214c4bb4b8d923224c447f8aa111c52e2e037806d0c7524a649f830d12512a4e47f88f3152623d2048c09100cd031678e8fde8073031401c4b899232251c4c58cd512f92e0e18d889e96bf25ac289897a96a731044bc4b3d8a263cb2439c4af0b760ebc5f9842f10e52ce60d989d2824734ec02a81231a390dce0368372966f0a1c540813502fd2cce47f85e311f52c5658a8cac9647313c59c8a06962f144c5f8433d966e0cf4578c55d00de09621f6c30906160b7c1f64ae7861a1cb45c58c0e9507140c54147ed98f21fb4504407b8a8601ec2a04ae596de0862560c67d132d2a860588297153a2a845c24aaf955e2ae2545c4ab07f9027604e8bd48207040c24049f58b6227d2543cf9f12752a0e3748af094ff23bc47888f70a063ea229dc39f0a7529163698b0694871d340724a4199be25246608bf093d327a44f14a33872e399a3f2c6fd09f235d475045f98fca17e2510c2f9002128262d88c92899302040ab84c90a8d27ee28580a519d527d6649880d160d27ce2de8f4293e305dc67b4325864a2abc13749ed89362eba04ac6770cea1704386408581c60394042809493bf1be45084127828a003204fc09f024e11824e6c06f00e20cf24c2cb8f0a2922ee33f8b3a916f141c3f388b588f625fa459c95d17f22582458c60104dd18a64ae86e912750206374843d010104ce09989a6845b26a44a78921120e2cc449c41f1855632b403681411dfd05fe7648162803705fc00d8e5c835b00340d681f10c5208b2451c1ad044a160a441c3b505df1204291887285b700ac4e6806683db015c0f682ef05b521ce24285210901124e249897111ce12544af4835801a20ae2938483026a157227ac0a309ea1182403c8eb0bfe238a3ffc67b1b451fce4aa850712c51f9e4cf89870a0e25e231bc5831eb618da3ecc145100d1f5e37d8a208f9717fc4d940699af635c2033c06700d11f1e15c89ff05ee3f2a035c7f91456221c6be406980d601a4006461f8c3e187400647c38a26260a3e0c6f514451ef646f85a5119d1eb64c385a511f11e664ce85a51209067e154819e8db31b6433d8ea68f2f117c230839301460162088ca0d163216dc08885208f17306c09c4789826a120a3c2c0a1096e30623c0cc7b142e325a295c5130a5631ea003ccb91b261024003402d962e27a401647558cbe250a3a3c94f0d0a24fa10ac6a9042a1ab236fc2c514fd123e24785428d8b1be425a84f3183219d431fc25d1fd1189612d86a08a77144c6de44e5924209bc48743fd8de619c21edc91b122a163448b438b89563dea121c335001908664b489431e5e24b2100c2bd147107fe15582648257356c46f412989222bc208fc8e1134626240118958820b12941d785bb1632040e5748f448103055c24d854880eb3e744ab403d807e0ff2016c29917110096289810308de0dec1f4400d801a2f4200dc1ff03b5006627c86a080231c04350400f849e1c24560400d801e003400880810032006c01287bd0d8a1f2c3698200804b006c007800d0022020400c80250fce1b7c64d40258036003c00680110102006403a8d030dba320445b401b803622dc0078011001a04143e5803d0f7a00b43f388731e8222c418988830fe6009433f88b518f6204c3bc8cbf0f2e1304161853a820b1a440408104807b006c45b84b5003622dc3798011001e003401e8fc50f0100f6007800d002221cc415811f11061fcc00d88b70de600f405884130f2d00f61ed8789032a00b43f38291001e003400880810032166413b877b13ce277c094402d805a006c63a88b6806f325c2898b8c805b006c25a88b680370044007800d003602046348c9a803700b43cc800f001a004404080190f7a00dc3c48601110614fc3de800d001e0044040802d0f3200dc3c487f30a161d5401e802500361aa42c588131e8a11b426187ff0f2e2a7445840378b763d7200dc8830fe61ef428586a910262a9c44187f3041e142c007800d00221d5401b801b10e620ac3548243102611b423985730fb2047a016c8830fe6003c00680110102006401687890b2e04ac3de86011a5504ae007800d0022020400c802d0f12220c3f98685116a14543dd89e715ca04a634187ac805b003c0068011077a220c01689f50f0100b6007800d0022020400c803d0f0a20ac01682190f7900b6094803f001e0034008808100321e142d1843d11061fcc3aa8037003600b428587c309ca04ac5d7838b1516205440b8b0b0faa07f432181150a8e08cc5f6412b8a16168c21e87a30f3e1e9451587d30fd61ac408a81fd0bda190c397812a89cb32f43d18bdc82530f6c3de88830fe6142c09443db8022003c006803d17d5086631287468253003c008800d010200643e186a9001e0034008808100321e142d1843d11061fcc3aa80370036204c40a881708da2c2c3ea8c9303fa17b408a8541025231a438e8c970f8e1392100c0750fcd047e50387d681030044007800d0f16003c008800d007a00943e087990c7e22dc2e088350fce1ffc45887f3097235841ed87bd1146020408f82190d12080210cc011001e0034012887308ba) (ReplayFast.packedGroup 6 0x317c02480f30412351457580bf00b20da40b286f91bd132561558285140e05046934c93855606bc6494c799dfa34c4347818318f1324e1428a07190305040674b71896a31d409784f50272101420f44c189722dc212bc4c10825082e3838ca083df07bc10581750436095a63cc1ef02e91c965aa881308da2a9c23b8725156131ce26e8aee98df1bc465b4c6981c603940528093188e118a577c50315de1452632c2b50cd924de4968c650012198449b4c659a1a24dc499892d0cfa3b325c3c4bd170d314e25e8676864b165c192425984b201bc2108e78883b107410887388aa712bc54d804517762b4c2dd83af0206154c68c4b43862e2d0a561c609062a1aaa096c511025a150a28fc5111985046e2508ac30a3e13a4739811a85df0ebc25482ee885710ac2404c4585662d2a20fc259083e148c2404c41872e14042404bf3932210f44da460585ca1812322c29d0c890e8637483a095cf09b473a409797da025a504c46917e5214e248885290a31b4c42847ed8daa2b9a2cec6e90fd90fde37383f6805b1674016472d8daa1cb23bac6e9141104362488774813713cc70740678136019a064c0c900cd005600a810c8213005408440d1802a0342009c0130211033600980cc819f004c0674c31853a31ba615c9831322140c4b9413381b204ca612c9b5137a269c4c1896111d225cc60dc4950705303e3548e411c5124be04c88e4922f3da44de480b922e23f44a2880b125d30264c8894d02ae23a2602c6f514392fe642a894c950712445414bf39cd639942398add0162235a5f6c86311aa23c414b890a97d724ac489894111ba3cb44b34be18a26243c189893c92f7268c497897b11fa23844a28989047a2b9a5edc4951e592f5647c850711ed2f4e4de8937123e25cc4828aa111d10dbe1ba8bd306dd20964d38f1515662092423c84716ca019a07ac4690a7e140c07a8dc297a7087412944c387220e1216dc2c9097a28e207ac68512fd026625e80a108c6130c07a8bb101320b6a43bcd4500b10b6e05082c3097a339462e8877030a019c1c8809f00b1026625e8013002a026465c840905b52ec602480d317622b6a593c0a1164d03d607a84c3097a0adc33b8b770b96384437c813097a3030c62344c39d06130a5e5cfd118b9130e4da84b189863f04261841281eb03d45e586f91c2103d64c6880f096225bc53989c9009225fc4cc80f501a52f2e1618bc5897a19d2258c87309612efe375867090e716ec43944b18962104c655804917630b0c2588cb90182155e2ab8aea975b1a2c6d14b9989b22f2a5c7c2b709622e644e78bad108e2e3a5d6c4b1139e0edc5cc81451e712e3e6c3847f15fd2d7e79b8ac6964702846354b1589720252521c6850cfe290c6e94aed95da2622501c4b51406378a576cbc51325290e3428a430cfe2b5669986611ba92a3e2528fd494ff2d5453f8a8e958f12945cf8677058e1c3253fc501072e3132521c67f14850d8650783611ae129ce25e82cb191121ce4398ad4948701946d149cb86ea0db409b8cb09353322c7284909856a3222456c5db1e7921de16089ca868726ac4d8896d1342256c5c88e210a16165c612834290a7151c5768a9c90a3180479f48259d02269a37bc6f91b451b1636281371a751b1669d812300fd18fe1f28d5284eb25bc46c89670ad623d2062c67d13561b444c54009818a09d437b8ac90d0218fc36286f704ea2ddc46980090b6a24bc493867f0b1629f425a867b0cfa2cec49c8eb315f91b1631f86f704ea2ddc33f80090b6a170c2c582ab14fa209424584b50cf619f45918b3b03122c540b78a7504ce0b7404986c50c9e25d478e89088d8b23f44708945131226a401f829d17ae055c521878e8c9f0e7c76e463f84ea19fc00485c10b6a170c2c586f712b224ec5bb82ab14fa209425a867b0cfa2c8c4aa8b3b12c6256c0c486d514e509d600485c104ea170c02480d3115a09d633f80090b8216d413a8959122e2384062867b128a26a431f896b16be1254580463f84ea00242da86f70cfa268433d89a9018a251448b8681125e19fc4bd85c311fa238414b85c112b2265425286750c7e2624283849b19aa1b540ab88131022205c73a87790eba179c3ea8fbb015a2fa442842758d0219fc00485c10b6a170c2c5867b0cfa03142b2864f1216243436288d1124224644898fcd0c161b5457e8e2f04ea0e5c25287588c9f031400485b50cf619f434085c10b86162c429864f11e6258c78d895a90a719ec34080c50aca00242da85c10b86162c4298f8304ea218c1cf8ac7119e399c46940c58dee0312429c0090b6a1bdc33e867b0d0219fc2e085c30b16129404486750eb21594147863f072e214c1168f1313c621da437c287050a21bc00981b492ef13dc17e490992d629cc4b648ad8dee2b6a428cb95179a214231fc4f30c7e088243bc8f111fe1b5471748538ef61de44f388131a5221dc6e088f719aa23c23acc481090a3abc0a18d3508c509d649e890f11ea25ac4938b310ef6279c55c867b0cfa3bc2062c2bd157e0be413284591fd102262528b1a80131bdc596867f0cf61bdc33884a5096a2cec25e84b9091619cc147867d0d02199415582bd0432214c00489751e3a24f44878d130e36022440b87d5018900260048fe711b9002613a800914fd09d649c88eb0eb2253a004c5650012)) (q (ReplayFast.packedGroup 6 0x38ac09d8e8b1ac2374c364864b0d2a150a325c13b1d161b240478b1d10be1a4432e8dd70b821ca43e68a2b0dda192a3e2c6910cba375c42f808f163a358429487031c5604ec7458dd31aae0c0c6c685c10e8312e437645298d2219746eb885f011e2c7425c8ab686a70afc59141f38a463622087c52719e1023e348808f1c6504261548c5c811f04246ab84a510be3f541de81091aae1a440be8fe5011e07cc087872909b21374592812f1c563f4c6238fc71a31043e53d8729077a208c5998691011e36340be8fe50212355c09d8e8b13421d042f1889111723d546e98687126e38dc59882e31cce1de462087c4811f043c047427980aa112c2048138821f04242528d56811f1a440be8fe50212355c1de813b1d161ca442f82ab14fa3f5436086f10e062ccc04780491046374c71584e10a0e137474981570936043a0bec1091aae04ec745885f0d221a146e984a504f238ac0be8a8f08c62ccc047809306a614a47498157093600fc072874d0f1e2f64392c68d126d1c7e25286ec86a71ca40848d57077a217c547882302761a443428dd305eb19847aa417d90be04246ab872904f21a443428dd302763a2c364817d05ea229c56a86aa85eb129407886ec84f33be451f417d902605f43a681091aae1ca42528685077a04ec74586911c563194599808f04f22f446238e9309362e6a13cc691027604246ab8685094a204c0be8c65011e2ccc715874d1d16118c04985291d26055c24d886482fb04246ab885f151e04ec34886851ba6229c6c68aa70ef226840848d57094a2ccc04781951a5228d413c410982763a2c4d08691073e04246c6817d1fca1a146e988a706a6204c5538d291666280c715830314863a4c70982f486a704ec74586910d0a374c364871f0d5a38ac1a98efd096a03c4338417d8d2204246c689a102fa2ccc5ba84459d2607ce33082f482fb05f47158691021236344d0839f10be3c3c7498b4108da204c222813b1d16229c3648c7a82fb1a440848d8d13420e7c09d8e8b10be123437081f302fa1eec23689e7102634a438d8b33088b3ccc6e9410993420ef409d8e8b10be1a4422282ab14d238ac37087251fca31cc0ab8e93021204c402447258d2229a471581f302763a2c37082ab088a26841cf86851ba61c9453dc661132d07ce285850303e529a642f86938e0629ea1a9c85f0d221bc438183531ba5111642f848d092a38ac749870316ed04ee348865d1bae217c15e813b163a12e4643413b90be1a4432e8dd70112355c1de8b791d261254348865d1bae0af422286930e5229a43dd846d13ce204c09d8b611ba62b54354413b90be1a4432e8dd7077a2de44d080891aae0e7c15e858b0b8615d45998189032a363409d8c4e96f31c145bb8b870b862ec2534c85f0d2219746eb80891aae111456e89a0888b1a4432e8dd714d211147154a698d2219746eb8a691ba6217c28580891aad29a6348865d1bae1a147f28b791c56140c5348d5696f31a4432e8dd7088b198422249a19bf61ca6348865d1bae2de46c6885f1342374c39486c10e0a1c0c74588a71c5631dc7498157052632747f28cd510321c9c34b834a993b217c348865d1bae1ca43818e2b0e0a3a2c4d08dd316f2363463b8e930606355c1498157114e1b0434b834b0d1a2b9a63bc6910cba375c42f85b518d70b0c6294729934231ac63b885f0d2219746eb85b50e5131de3488dd31c56217c32e8dd70b6a2de46c68e93142a2e7c745830303bd268642f86910cba375c2da86f10d0e24dc3948e9310be1a4432e8dd70b6a2de450a89a1173e355a635c85f0d2219747f08dd685070a0c2c44b9b814a030c5cd8e9296f31a4442f865d1386375a554c59b1f552a363e38a01055a292c5b280cb019200341d88a8c94471954211863a93870aac01049a1801236347f08e2b15523a2a425cab30ec9111622282f51d26265442f869114f212d46c68c9d166631dc15e8d57193e2dd458e42f58cca1a446eb82c30d22375c42f8cdd0d222f146298b5b0d821bc4382858b0b86374c17a8e00888b3f8442f4381880e113a1a9c4690a160e02047ce3306a6023c6d18f2917621c145bb43558e0a2de21a9c08f051e368c1aa890506a625321aac08f051e368c599866112860d4e14f82911bae36345ad82f58092042605084bd16ee35143818c6a811f04245998e93053a3a2c0478d8d02123a4c59982a31bae0a3c6d187051446389c5bc858b0b82122c09d8c4f14de062405282f50bc612944d0896d1096256a17ac10916663a4c1518dd71b46023c6c68705144617044ab828f16f2265409d8a6f014a313c0c48e270916162c252884b12d104ee1938329001a1c1409d8e268213023c6c6828f1b462414474829d054625346eb870514fa04246bd8329027704ec17a8a7506a637b41aa844508b2116c4e1840a85eb061c66c8a07094a033a09dc70505ea09345388a7902fd04260478d8d120a23a41518dd714de029462781891b460a744a687051e1a17044b08a7d0916162c1478021134e12944258972811f023c482829711d1023e59982971d25004e047813b0025023e047813b0211326e25083b70901273e0c18268895b12b44e74c898a320c5c35646df82be1c2436f4103895e2eec1d78707020601141638c8882cb29cc079c80f176102fe155881d14e612f45bb80a1164e) (ReplayFast.packedGroup 6 0x16ec7b286a31b4619fc3238085176a16f448084391786126c283891b1542331221cca7900261a0448d896f126e0ff62898275892a2a82042cda30cfe15443238e210b763d942de86390bfe24bc48080850df212d4009868112de24dc289849515420ff2042c5511c4216f431c85ff120224bc14e85bb1eca00fc35180990682368c33f86471ec62f0c64285070936055c0428d3f1236204c40b83030e9a1f5413a80e51732150a042c5510c7217fc49786a31786055c71085bb1eca126c6d1867f0c8e141c1a08c850b7a240414e803f1186227430786110c9625bc33580af0e721d1421c87690ea21f540a980848873154431c86110bfe227430788c3125e368c33f86471c4216f448085bb1eca00fc14e849b02ae19ac05780610ec202ac052826d0a0e1a8c42c8f630ade162c0b581ef087205ec51381c083df1f4440981ee8cd730cc64b464b8aa218e42ff892f1c4216ec7b286a31786126c2de8901007e368c33f86470b1612940ab829d06821a8c3408a7d055624dc67a872d04c627c440946398aa226ac3698e211b4619fc32385bb0c72262c37c84b5002619d44b6828f0a261a0449b8bf110260b0c53e877911c639f448c46398aa238842de83411b4619fc2dd86a31ec6012429f83f10c7107be283849b0daa08dc0f78153172d191e4bf85ff12f918e64be85071ef118d62ed8f788c5b01d44ae45518ffe1542315c0af004d17f64ca89970bfa26622a8c9b71362176c7b1454b966e0874194817e89d3125464b447f8936140c08a8bee87e30b0c25e8d4516450eee25a8ef90ced0dbe78189a68677244c4c98bc313ad09ee21e8cf2843b0be41b7826283b3076436b41ef99121ce41918c4283db140c285874683b31a4420081231b49074e3ed88b0836f1a042b241ad997609ea0d2c9490d0637c20d1c09317c50686476890d0eea242a00dc1a30035004e30c84ab0246004c5cf867516e229f416084f11a6213cc2e58161185a0ed42bf846300ce097c74b8c7882c312ac68c84850a4e01ce69a8ef30056118a009c4ab09ea186402380131a32121429185270a9615440068c611a6a0aac37680730b9606c46ae822b0b1101ce0d28d05043a07640c2818100b20e4406440138df21b042558c7502460e5c03986ed0cee28c4147801302c21a2c37b41619b2224dc2b28b6d104a3e344598e1105c62b9c3ee880a802712ac039867711060edc009812f18c200ac12f8067080a228c41a40138956220c51886770dda1be427a8c750c32048c274854b09e234c44fb802b0026118c12e825f00ce34dc19d81ed03de1a3a039c6f9095613d430c8047024619ac0b0855108c63bf422f89f71a62004c039810f0342172c64d83b50afe00340d68067065a31e20d0ce591d9606940d081d280e73bf427883f1095613d44fb80131a621be4091866b18ea011c69b806f00da0cec0d685cb0776061400b81b703b2368c31c80730bb106b669886f902460ed42bf806703da31e20b0c6f9095631d430c8123185a0dfc02b84f1080a318477c80670c56148c293847f07763d042de8161175a0ce40d6868e8c5712ac27a8c7513ee3c2c63646198956104c7908cb91b26152c2788c2d1899158e67e88fa8a4b0654428446b896a31d21feca7d1235048e09186831fc21ffa1e7c0591a62156c202845e82471bcc25a867505820ff453e8c7508d6048c1e785cb00121864343808f1db510b64a6891f134e387c482422b8456385a091c4b50a4a048c6918123151616ec37984b5079e158c31a800d0c561ffa091c6f3096a0f3c54585630a4a048c317862d148e1b6c00641238de612d41e78a8b0ac6149468c842d024618d634186348ac7149431186210c8e00343c48562879f12d4379868718ea27f453e83cf0c96149435f8d190d8a0cdc2418fe11de9192e32586950de612d453e867b0f8b198448f4695896a31d432586950cc219ec4a646958c961bcc34384b518ea29f41fe867505820f3c3e2880d0d063f8461489fd0d2a1bcc3438937096a29f41e78c750c960ff433a82c10f8a20347f086c50a0219ec453c96117b623a234ac6f3096a1a1c53e83cf18ea192c1fe867505821f1434a880d8b96002463f47c58ade172c00486611db50f3e37984b50cea0b0414783fd14fa27f463a8687126e192c65185bb079e1984341867b129a269c48289b5123e0c1c3e2446b8de61a1c25a8c7514fa0ff42c586750582328c2dd864b0cc211aa3e2cabd0ef6279c704867b135d11ae33d89a7120a26d448f86831e2a06544d78e070ef50f3e37984b50a4a1afc68c8483079e050423546c58d7e35fc36247958bb625f234ac6830e51192e33d899d0c931a0c04741238de619d41fe85cb1ea2048c69d82c700fd14a62de8ad886e72034137432b8b6a1c1415883730656296c142886f036a1afc0678649193111161c38fc2811f1a4432e8dd7088a023c58e885f0d2219746eb85291ac2374a294c6910cba375c09d8e8b10be192c6c688a7052614a43818e2b02ae1a5c09d8e8b0d9226843ca8a7a8c97023c58e885f0d2219746eb85c10c96122c376464b811e2c7442f86910cba375c2e084b90dda1a4432e8dd710be023c58e8d611ba614a43818e2b02763a2c0ab87c50c96141c7f284b90b8219dc14786c91b1a1a3449b8ae71179192e0478b1d0d2219746eb84b910be))))) (q (q (q (ReplayFast.packedGroup 6 0x221401880350d0a048c444888d141e123423887bb0f3e15ae5b982e58b46224213bc56b10fa0b94436858f10e20a74083889504ee2eec44088910b5600cc01784a5158a22740098a9f0ec222322c7c107112a09dc7d8456b894a09dc55f42e595b609de51282770cfe222213bc107112a09dc439888084ef289437d887d0dd622a4004889d04ee22344488107112a00cc01785a305ca21b45c789f310ea21c41488cd513de2a7a172ca250dd622a413b888d0a0e1bec43e8009113a22442b58f3710e1040e2dd8f61020509de44887030df22262083c8790b1e041c442803300622e7c52e858b051e0b943f0877f04ee0aac43a48a189e628822c7c58f10f3232c450458f9122163c44e80090cc222922c7c58f1152224401985eb0c022b7c45289e70df61a0440a887d148a21e244cc8a50bd622722c7c6f11122227437585eb114915e63458936820f00c401a8107111228642bc88a90b1e283c0918479111a11b43e888990d821bac37888a5113a137455a859911023e2443848998b1e2864448858d0b26227459688708b1f228444c85790cf622a22bcca190af222842c788908af300d408388890062144c23c87bb13ce15e451ac89d001228964528661112128660838889006600c401a88cb1142283c62c8478941f144c28187450246223244cc65d1149041e083867f1149041e083865d1141041e08388991cae227433f84431149226634288a9006600d450787bb13ce2ac434488988af300cc01a8578941f1a14454888d0fbf142c28ac031006a11e2221c5eb1121041e2b78033006200d42c588cb114215d43ef8737088622742e088810a2a2224342810711523bf4446848d0a1611da28ac8cb1142110c44e85c1110200d4019858b0aea1f7c39b80310a2a11e4446851302461d12221c0350066162c44885750fbe1cdc46588a10062289401a80330b1615d43ef8737143215bc0188a0f18b611e4248850310da110c4444a278da21aa2512c88d024622a42f588a50cfe22242898478941f22042468b729197197c4484395835235c41538394918f25fc00489808f871f0c4b948c39322260c4a6891f11d22a0c4b9473b92822d3c4c645e39f1222ca02fc0a119ca06146b5405d85f237aa02dc67d0109013e02484bd07e2287c5d8404d871e117a025c04d009e016c02e805f00963d344638a0f009a013c02d805d00be012c7a6804d00be013c02e804b00b61cec2f188cb0012176c4614a1785f2336a507c67d1196017c02e805b009e012c02686611e99231e32f88c6847f307411f49fd92fe1fbc4b749f193061fbc4b949d5937a34cc7d149b180b234c4555435b8d12280a04fc2cb0142317465c89c908c6027c1ad49a18e1a3ec2472c38708cd22e6223842f0ca518160a980ab0c0922de1c780c8916b2c6450681430199228e05e8090910729144f7833090171aa440586aa90bf3ae430a8315167d1a566a8869516a521465a98513116920d645b835e843b0be410e826302fe01b4129482592fe141c4c6480d91ca252448d8a5f12dd202e5f08ed2900f23c4485894517722f023f8c90111ca246c550896e8fb7101c4344789819e3bea3a2c74515f51d8632387688e8f3ab40048c848e8b002433e8d7c81d303a4623471582ae0a7407146f7936e35f433e8d828de7050c69a854480e712946268485028601ca36dc68b011d1b1622586c48daf060c0ba46c589e204e234ac51308f50dce1b986428cd71c0c65143759aee19d2057c0af015627521aec6fb057a0be410fc36d06ea04dc1ae816283bb14a4507821f03b9192e3f88647853a00fc2d88157093610f43a88a190faa03945d780810c73024c5264439856e314a1c5c2c918a505e652a899e810b02140bc8da283c7251c4ad898b0102238a0bcc67b1af904a62818128810b02143518439125e192c4da867f0c8e05e448d81e3071625bc058851308e61efc3bf8c0717860c0c5da8b2b051e2e14662438b8872192c4da867f0c8e1a8c0428e2107162f0c28381e302f2246c4d5860f0c2224bc04c88c310b222745cf8a6116be1b0437d828f008a2ed469f81050d02204c40b88191eca24dc3bc87d50e4e2e543d380ad1671078e21c864b136a24bc04c8e210d4602142458f7b1786126c248895d12de2d7c022810482f310e432589b50cfe191c3518e21010a301c5e18507144a2ed433589ab0c1e184449788c310b2227434086ed126e122c25284b9061a1cb4520896f1eca204c40c84df09b61e042368639014a02ac1cd873913a616bc50387150e2624040c481e302f205b2335c0850d823c32325c6a30cc23d8a31ccb43142e14722a8ca99153d10e62ff843910be26ba21cc5ff1c421a8c04285fb0cfe10e45da8c071786154440386390a5202142ff867f08722ed460386a31786154440386390c8e141c3a085ff176a3cec5db46398d462e2448c8e9d10320c0c393896d1ab62d7c47f4551810a31aa21cc7d7010b368c2a886a3010a2ed437d8b690872201c49744398aa238846d18085176a1bec5b4867f0c8e16ec7b285bd087217fc31c896d0a26125432582b114f2152a325c96d0df62da43408b8c8c73368c2a880850c722ed221cc5511b4602145da84390c73129410044398aa238842dd8f651b4619fc3238085176a16f448084390df62da431c82b10a9518e64b785511c42) (q (ReplayFast.packedGroup 6 0xd12059c3fd0c520b640f381e909f202cc2b542ef8ece131c32f867b133e06745a989690cfa265c1f183e507ce1a04496884d14421e144a1834511be125c3678bf105ba06cc4098c3b0f3a11b455289990fde350c2d68595074d067632f867b133e19f44cb86811b36237c1748a210942250c71f845f0d9e0a84220850109020e5c1bf819d0dfa026c13b419d8cca26641778c8b1c5e204c4ca8aa5033a2c344ab44418cbe250c150867b133e1b3c29f87670cfa265c1f183e5125a213432e866517e2204c4088815154a1d74585834505ba0b7c17081b3187601443d889991ec61f2417784e7161a133c21f80ff0476190a177c58b0b420bbc4e043458cbe24b44a186cf17e220443ae87571c7e21343b383450e850ba632f88df0ece19f44cb83e307ca19ec4cf8681125a2134263865d130e1f9c42d86cd08820d0417c86a10dfe266454b88110eae1d745f485e1095618a43c382e90b670b541a2c2d309960d12220c6cd0ece0f8c1f2865f125a21344a18e3f0542055c39688131022205c40c8aa50eae1f5439386670a86151c1a5834f09960b7c0d9864105b21dc43d881e7048216cc22048438976119a3efc66508da2a946338667014a27042d7807c8f97055c1508c8d16191d9e6e5867f0ecd1d0e49689431c7e0b543a18bf08ecf197c4bc4761810a1d8224bc8df092e25a23b0c7cb135907ee1448287031207ea063c0c701210e864c789711b62140c3428980815f0e84057475f820218a435888110eae0b623adc75f0a2904f6063813c8e83250c18189868e7b18045688ba68e33163c28a41fb860a1c6203cc1fb00f11ce64cc800913391cd627c83fc8e3b1c74482473192ae19844b0472f91f6198448246798b8619e2390cb7512ad1c764b98f7f12c11c6672385728e2f21446a84605934e1f0c1b78ccf0e423e8a025c04b0c0902be025875a805f00bc02580ae83df012c01781ee88ff00bc025847e8c7f012c017863e883b012c017841c8367012c0d943ed805e0fb2389c04b13c101ee017807a804b012c01780248c8b00bc0258644807b00bc025803c874300bc02583a08337012c0cd471180961c5a11dc02f009608ea03cc02f00f11a9601788c8820300bc0258100864700bc025832285cf012c1734311809600bc1884629809600bc5bd4625809600bc5be458f805e1c622b5c02f0e21148e017804b13a51456017804b0e7913e6025802f0e71000e017804b00050186017804b00c112ae025871c88ef012c39a405180960142238c04b0e61110e025872e87fb012c3894345805e012c50d4261934e25cc4b08d3311d202c458841ed852e30da0dfc94103da24f2071cf99173a23ea01ac0351c661b04071818309f206fc3508261044106fe36081bf0cfe038c0c18d31006a05bc33d86810f0a095c24986a104b60d141e1c28919020a121a2c279066a26044b8891d126a239c59e89ba866b1b3c6e642798eaa252a13bc27708bd095e69884b30f2d06fe719803581c61b040c1816f0302005c091874504ae00d4200866b1046012413c83351fba06fc0698bf90d9224fc4a288d51bc224ec28986a515f90cd636084ab0cea097c6988c6084f33a4477e84b504ef09e401541bf940e313c5088c80806b048c3a286c100121a0433f8937006a3d3c13b85cb18ae3c44786888f1e0e378436981be84ef1b0425f84f9066900d627c80090c4a00d212bc0e302461d14360818303023f8465082570802315c34084f9126e19fc13b84ab066b189433a42779e9e324c78381bf0da624fc47883fd11a906fe497890107fa25fa071c16f0db21d1c071832f1c1609dc0df8f80865f1b6433d874685cb18a44aa42778e8e382c4d381bf8b6a1d9a071c6d90e8e06040bb856f0d0e1a0c33d8937037e038c13b894d120a267478a89af060e164c0ca82910eee1dec216875714da06f41a2884284ef1b643248746837f1b643a386c102de29f425e84a5020f281c6278335019d038e489890b0dd21b8448d8009123d03864c48ee9134900d63398675095e172a019ca2b13b221fc11640318a46149c006402f90f200bc2088277110a00c401a803311521a144448a0f08f100ce019888d005e104413b87df110900ce083889501c222042dd84bf1ef622947f08443113900be017887d020e22540708881057a2072017c74b01c2220413b8885020e22540df887500662234017880f10d900be017803102ae0a4c24880e2806706fc3b18107112a03844408033005e12fc4078fe11536218c44e8871153e169444841bf820e225407088810b761d02070c277110a041c44a8033005e28d4070848d092a22344368c3505ca29cc43e8871047a0cbc3b18a9f037e0a440bb8b2710e90cbe13b888501c21254436847111520cbc28989c911110cbe20882770a2a2212070c277110a11c44548a35077a041c44a8031006a03844368a7310e216c4197888d0a162ff45b9432f865e22942218a34865f28d423888a901c221b461a887d0da609dc442803113be1a0433f85650f022222070c471115209dc442802f006200d423b85130a1622244468efd065e0e1c04982e507861eac39f80e1051e0eea172c2e5146911de13b8885146a0ef4018803508ee1eec536879f0b1e15ac446458f946a041c44a8033005e11ac25a887d195621c414e85b1153d11c651a83bd04ee) (ReplayFast.packedGroup 6 0x261c32387930d2e3e92094c661122a237c0ef8333024604a208cc1df133a23a448f894d0622048c3a287c302310c46474891f016225344c188611322230c6158c0918a2137c42987bf081a1dfc1888712874f0b0c15e8cab0dda00ec11a43338cc2237c19988fa86f7198457243458e8a36d435440f581ea25ba011c8d9127a008c4a8432197da26344aa8f9b11ba250447c803f0aa10c0e08084ce85d3029c47342e789f60e4c224424391ce1a0449a86ff05f225c44178aa1123a0a940eec6a10dde09344e5417985f205363e384fb0d4104ae0a6812b0082159c4cd412b8d22162c0048681180e1f5c49b8179173e3cdc2528a611e421b04375882d08761bb414787450aa60c341ed8ae703b21ce44c3812b11f507660ec85a5104d07664808593134505e62c587d7180e00240bc81d9097212f4684882d008e0b0452786eb0e8a090c17385a3131a25244b789a30606077448d42e792aa24ec4a8895906060774486424391ae168c49741d982f21a0449b858b0fae301c0048bbf0cee28c43768745058610ec12181d90f7a24ba121c8f50b4a25ba0ecc1d9131a03d424887f083b316943d6830311d905e62c587d7180e1a4439c896902f22efc33b8a310dda267c16187bd02fb1d0448a41798b161f5c4a18c07130e1a4439c86e90d0224dc004848b097212f44ab882d11be10f452781570dd6267c2858b6717e105362c582430cc238cc173891502fa0b047c48a4f146229846298957091612d40ef88df029a2d3c7998741133d053633089870d8238cc4cc843d025205e42858b03153a214c236814d0fa2204c5c98cf30c660c841f5876d0a4504a636081290e1a1a1442b417d8cc20b9c48a8e3311f60ba415e82c311be05f44cc882d03b216644ca855303be0ccc342812310ae04a2199c1df03b219844cc8943122a38cc4cf8cbf0ef21e3c4098ce71d4a24dc3468b5282fb198471982e90586237c15e8943051e23ec17389150b1600ec4ca8823032a19ac6b08987133e1d1c1898a91155a1de456a878f0d16138a01dc6610586237c15e894300c623ec48a803b1fc2261c370812912d22e7c25286f1133e05f458c8a0d0a02050c5748bc90e4a14e20bec661057a0b0c46f803b1fc2250c4c386e1025225a45cf86f1133e055c4ab849b02fa25e43f38af482fb1a240be4129930e250c3a081290e8a1a144bc42e98b1619dc25c8823004220b2173ce330b160aac3768a610972077c1738823138620b2173c6610b161bb425c89570872011c46f84b509163c3436082ab053226642cb899506c2077214cc661130e01945a78f33132a250c4cf81570aee31cc71f868d12f10a063bf8b5884ab25542cf8988848701044dc824304aa269a11ac6710e0608d212ac99d0b1a16442c98e1112c2241425c8fd4848701044dc899d048612e44b085ab0b4624140328e108487162c65586ed0cee1e6416182bd1c223f8411acb1f0009069e14080908083197432f80411339068e20a840d078906761998242822f07ac0ba4087831207840ba407d920e1cb4477407b899602ca020c767098e197c332819d09e601045b7834500f6204c273407b8cf6197c02089690ece131c0ce84f316de26fc236846f06f61de41a2899900fa261c03d89430dce1bbc0fc84fb112e1364426899f095619f44088817132e1d743ea83e3099e318c247808712ae05240aa88cd07fa042447d856b1a9a245203ec65f033a13cc4c3807b12861b9c02089bf0ece131c5b7896909b2237c1d382a102521f4448a83450fbe266203dc19d09e6197c02089bf0ece131c5b789870dde07e427d84d9109a199417489990dc601f446f867b00f6267a03ec19d09f6225c6ec40418cbe067427989870dde07e427d84d90ece131c33283451332010408b867b133e01f40508d9f1b323c9c4ab85a111f6245414c849880fb197c4c389990dc6213433288df10b601ee03d87c711f601f4531407b8ff2200c51587d5042a054c03d411789e619ec3f340418cbe0d144cc819d09e6261c37781f909f6225c26c8767098e19944a184410a02105c3f38509034e010408b80a1191e129c240848306fe273c05e41178cbe250c47d829f133219940d389870dc6213432e88df10b6055c12a8667100620143a887d50c8e1c9c2a489571f4a0fec25183ed05ce045c75d84828083197c4c386e3037236640c288df10b639bc15081570cce245440188050ea21f543938081046a255c27c84a30e56120c13480410345110632f89431332199422084e7895619ec6e741a7834e01f224cc6e315c612643fe44ab8cbe261c4cc86e3152e2b02220c65f130e1b8c40888170eba1f542678ae3074e03e44ab80a1191e0e3c134818311450e9e4c388df10b62aea1a2c65f05d2250c0ce84f30cf6267c3b384c70fce18f437781f9109a197433e8681132e24b41f1834505c20bbe02885f885d3197c0ce84f3130e19ec4cf86cd0ece131c3f3863d0dde07e427d8897109a093437f867d0d02265c3e38dd9125a0f941f188fb11be216c4e582a3054a245443d88131022205c3bc8aa50eba1f5467c8af917d2064435241a78b1616844e0852f075e18bc0d3419d8ece131c32f86810cf6267c0ce8b5305de261c17486cd01423b144ab83a7057e0aa415d80e310fe1d5451683f6874f197c33d899f0cfa265c13287b505ba))) (q (q (ReplayFast.packedGroup 6 0x1a044b7896d1676259449b86d107c62a5c40885db0bc21d743318be900a10cc60018f8a837706ec33081f58e820c3a0ddc661000607d40dd431f8aa2282424688d683771984708830f03be35bc6d68957087a12540dd846d0fa2204c67987f712f21a2404241f5857a2d3c010860d0e5d068e0d186610d8e1b244c384b518ea250a0d1c6c1034612d463a8671129a0f6c2da85c310a9068e36086a31b6a26443a38b2d0daa285448285b50bf1068676f8c4680070fa41d3838d0006129418f8013072e068452e86c103461d140fa82010e5e1a5c18787311ade04ac12f8321852e00fc24d83c50f4628ac4ec8321175a24da190c87b174a2e1212fce1117e610f474741f583461d140d08a5d0d82000c1d3831f072e0e3400983e902561c3467a867d0cfe1a0434c8263010a2d1c097817710260e1c3d280c3125e24044c6895d09362f9a0d1c1a114ba0fe41c6801307d20e9c00184a50cf636cc3978e110666068a0d0c38d00260fa41d382bd034219ec3978e1107b60c440d1c961133a23a4198894c83430af41c6801307d20e9c00184a5190a06847088311000906861c680130cfa19340958003071a0e9c1f48013051e0af43a28c850cfa021434089370aca2d1c40a8b0b0642062440b87d510261de433f8691063e0fe41db83b5094a06845c280a50906140429c806d0c6e0ea412f806702ea07d4015845f09b2068c497895d093629020d1c1e30bb6068c47d4321955a068419043f980060e9c18f8397071a004c1f4812b0b9629845cf828f057a1b0417a867d0cfe1a0433d84cb1d610fa61c68f371f7a12941d3800319560c7c51883a91fa6117c26c82c114ba1b0479b8d73071a004c70887450bc619b47ab835f0c521f1c39e84eb01b10ea62528b250812118a1d3c4a50c320e9c79b809e874f000c5d8438d80060e347a38bb0871b2a3c0048089000612945f6831f072e0bd460985b5074d0bd63978697025635cc0ca85750fc21dfc139838d0d0e1a2c3a282f5122d0e3678a86611c6d0c7e252848500e61bcc24042e189362ebc3d1879f14561f4c6798132834704ac0d1883911aa24ec4a3893f128200fc24d850707c610f454b881310221e943ae838d17d21784028879a834704ac0208a45047a205458586430cc61ccc0d18b911315068e1fd8a4510221d5c186823d0bc2175416982e100a222bc42487ed1089000e252812b0082000c004867d0cfe1a0433d8f37143e004c04289370e8a012464284e1055629f434d826302ee030c42c892f118e24044a489ab131a25743f6803f0936055c14e823119ee07ba061c93700ea030c46e8941110623e2061c0c3119e2f5447f88f711e2126c54b8acf082d030e4fa8ddf1285000e25282ab0dda29f435280cb0af2384400981a312c2000c6b985cb01861ad435b8b651a0a3892061c4a514fa1b041f087450e1a1f1c546830506b21f747558dc9072e130c03340039b46129409586a5018623a44ce8a7d0d82384474f872f06622534602899109362fcc23485cf0d161a2449b898301b2000c40988170f4a1f545d78ba7070e362a001c7450e5e15bc24d8e11055604ac1a28c1f063e1ab420c852300060c143b687a1189e0ea40d7879f1df61f4c1bb8b9507d1068e2bc80131c22129435280c314fa1b04095866111be255c4c3849b087a1a7c74f872f062200fc60287450e521a2c344893712f21f9c67987d10f9e1f4c3e687a50eba2c2c51581a3175e2fa45bf85f3063e0fe47a6469f9c221b046b98fbd0c5319844ab87450c521a2470e4579894a1a940528a7d0d821bb409585b50d26022454786f11ae61cbc024874509c21a7c33088df12ae261c4a1803f09360a7438a874f0e961d344f38a2b0f1e29fc5ec8579132d1a962418a0714de12140a28d148d3f1294474896113222534604803f09360a74634812b0e9e1d2c4f38a2b14fe26bc3458689126e1cb44c14499954e2c2c56f81fd0932324207bc50b0aee03dc32746978f8a2452323c9a712c225cc615864e8c83122c4a88eef006e2c820f8c06703e2349a204c409185a01ca317cb25025e024c75d8c468c5319844c387e710ae1cf2306c159011235cc46f872103bd17e6474894d134e05644b08b75011225ca2d6c4a500e61a1c24280571bd2033469a8ca88b570b0c629839307ae21da2d1c501189a370a2cac4c9140d159e24d80228aa31244504454991c22624004881710321f543938d5b11fa3cdc7c4896b1b8a124408f452f93d23822273c75d17d1132e64289370e8a021426589e7102a1aa43558a451252141c4a044cb8e8a32144bd8937094a02142b88573072e062424084850a02050c7208539102627343bc8c4f09963b92271c7ed1315132e2ed8e008993313c64a81410f1112ae7c484b900123f046b4404b925e257424d8dbe8017002c02544a79cda259a0d0c1a1123506661f183e7025603fc08080fb0c7e18340cc4499841a1c42224c0a10dde1a7c206443b85c203ec5ef834a882f10f42644415830220ea206c2bf1b2d0fb6033846083eb015c33e81f484eb1d140ef893704ea198447489611b8e12545e9427591be23ec48a89571b5a09d21f5c8dd11aa1ba449743118cc2255c4a188fb11be004c18843db8802048c70543319322191c3b4856906610cce70886c10cc2237c47d89430252154c00989570623) (ReplayFast.packedGroup 6 0x317c20980a1058633d41df8d6a800f000c25c80d700c60c3c1618bcb000d035e001804b00f717047de40638006012c2e083db1c2216ec6b98f890e5e12e409583e10e8a3e3414e85250d2e0aac35280950196095c0f9800d00ae017c0c48c4f04560cb4111811b1fb5017e30085730fc2279c06d881518622c1c0bb82f1126d012e0018f89097219c43768677051e0b0c03182bd009621cc17a8397090a12041ee8ae90d6a050c2a785391a6a1354592404b800612e433b82bd05860a3c33886c10dda3e2402582351c2204643448cc68097077c34b8661025219ac6b081f50e89000e02587450d0619ec0018f331b45000e02587450cf6000c0ef807b0556017c25e848b00961d1433d81230d0a000c09580d700421bc4786832b1ade1cc41878d7301da191c0c48a07020e07c440f40ed8cc2215c4a189790dc2055c57740d780961d1434187fe80f7012c3a2867b0e62012c3a2867b0d2e035c03d82bd00be12f402587450d0619ec397830f16ea35cc1aa8da281af012c3a2867b0006077a03dc05f097a012c3a286870cf6048c34280030185017e02587450d0e1a0c33d81230d0a000c6d9805f01da01ec061cd6f03be1cc4246837b012d01ee7ea8da280bf012c3a28a7d0d061bc43ff404b80060f84351807b0556012c4e18e9f00be035c33e867f0d02021405f8c93103e024c0338c950afe0e1422d83910cea287c44b86c10df229d459d81770d52030c409898d125e25744b7890112921d342468a7681af012c02f807b1d3e01244e182ab00060f8439880d7096a30bc33a80f71926207c0338c950afe0e1422e8391022a04c41438d270c2e2bc2098c07b0556000c0258e9f0092017c39880d7096a30bc33a80f71926207c08a806707c232542bf8385072211740d889c30d462eb419e41159a4a04dc09a828681ef155c65c40d783be0aac3518d6f0a16035c25e8b7702120fc41b48aea81af077c6b7848d1386097c6da8e9f0e5e0aac09583e119260c3c40f803f00ce32540c4857f070a0e1c22d8391175e19d43d187ab0f3e1c3420880db0fa637b4239854702ee035c0e0405f80f6012c74f89c305561a8c00184390dda3c3464984b500be1c3408a8359050e02944278caf091604ac1f0845908b6019c07b838503be1cc4187872f072e11cc12f803f17f504566498e9f13860aac1f08e1b1bd6116c0338385192a0ecc0d88eb71af60034129813506d5017e03d8f0d0d821bb425a848b0006012c21c8c9313860aac35183e10cfa19fc3eb869b010a2cec13286a908b6019c4098817070a11b43ea839713fa11bc0118966809701ec35180030256012c21c86ed1e1a122c25a86c100be002433e867f0d021f5c59d89371c8236fc4098817154e1f544568dda80bf01ec0258f0d0d821bb425a848b000604ac02f40f78a02135c59d405f83be35bc6b980f70e61012e03d82ab000604ac025805f022a170c0ef8d6f1ae6142c3988cef091a11b432788130312313c50383050d5a1b045e284c8822b379402f804b000604ac3518db503be35bc7088d7311661814300876e80bf012c03d8003096a30bc34983db1df238446b986010d4604ac0ef85cb1ae622cc302871700be2bf445f404b80f60aac02584b5146d012e03d804b0262013a025c0030d4619fc59d8681126e002433e808500f60aac0958041016e1d1c7208813102e11b455387d5094e2ef4025830d0a9215cc0c48a07192a0f0c052808b03fe1a6c53e848b0c822b7401140b780120aac02e86fb06ba07442a5407b80f602dc25e8bb11972112420940b7816e01ec076c4bd013e2ec205bc07b00be2ec205ac4bd001213cc37c8c1908be2f140768da1184d01ee001807b03be002433e8daa80f701ec05780b7031a0454004867d0d0202d4042893712aa254c18d84b50df2144c33a86b3051e204c0c8c7791cf904560c680b7015e1a8c00181a3032212d463a81bb1026202c08a868b0aca066c3308d4a837702c43bc846d197e24ec274893e833712d463a8b53043212544ab4191815e01ec0c8418d816e02bc03d80030cfe1a2434681a3031a06460dd8990831b24dc25a8c75022a2d1c40987791cfa280c5f64115896a1a8c0428a0515a902de057807b11ae0c3c05ac0090cfa19fc3408085126e0c6c08a882911ba238c46d84b50df2301c1f283e70a2619d4359828f10261de45c28273033602dc05a88e10b7a233c0c681910e3104563408937001219f4042867f0082125408a8b0104c2144c46341158d0224dc004867d010a19fc095811508d61bec1ae82bd142e1f5c0e8821c822b125449f81150a262bf44a24261997e2acc5224115928224fc25a851319562a8447840af8d2e002433e8d9480f70cc405788d1121a124434b88310a16002433e867f0d02246c48c8085122224dc3688b0307c60f9c31980371022205c3ab875d0faa2fa42f0807b156902be198850b0a7e000c05788d709222a742368813022a002433e8f58822b02bc198853f03762582057c3310a1614fc35180030256123405781a3037623a406f8a9d057a11b440987650d5224dc345826100420212057c48d0a1604ac004867d0cfe1a04042893706361acc4098815102e11b458587d5153a146c2868e69105224bc46d83e3087a1b442f08115015e151a198c003108214fc3518041066225cc004867d0cfe)) (q (ReplayFast.packedGroup 6 0x62c7de86f1134e19cc7b682c90e3a247a0cbc03f0e29062e7de81970c46188400685fb0316063434386bb126e06642c585c3085a032c53741999f7a1bc45cf41979f7a1bc45cf8fbd03161a1c37881990d7a065c19b8a5d04fe27da0cccfbd0b8624140c5818d134e1a1c49b894d0de2258435f8ac9123e28cc2988fbd03161bc456d85ac832f3ef42e18905031606344d38687126e253437889610d7a067448f8e67072e120424487d915b619bc066c0cd1de63bea0c6c6f1024616d430d8f910f22160c2968655039a080a0c5c0891f7905e61eb846681eb03d44c6416d8b6a019401dc03b004105ae0b6898d0bba05ac4c5416d81ea1774070896d02d71a243418b3a81c3142c28187450d0a031a014c03f1f760384014413982722cec0a6c689011d04e609c86831aad04f63418dee827304e434280c70a063a3a09cc65d074104d632f895682630aec135412b92aa3e844c4411b92761b3c4b1411981262392088c2b301760a2204ec65f130d010e02182bf013a0d4a070c7490a29031e4bc8665018e231c07040c792f2031c23d4107817e2ec2063c0c712f103b609781a11649039e1658c5281c319844c140c78cfa1e5202dc00900b502e65538b08816701c403685348083038478280091345001e3008324800701040018007135a19f4719404b852e278a013cbe90ea6054a003c04100063054003401185fa0042003c041000626cc013804b014e2694003894b02560f8471986810cf61bfc17382f91b3e24d44dd87c718761a8448188210dde017c126891d054a272a053cbc7163228342db861d0a41012e0208003000e252c4d9804b05f230ec0208003000e252c02582f91bb226cc37f802707c2029c0bc80b309f61bbc1268f1f13960a9405c80dd0eb211647018183018d03765c0857b15ed031e1c280c71dda04f46c7861f0b11031e6588b35018d02e627d8457185a1d62059c2f91d8d029e02080030096001c4a582f913661bfc35086ff09f61bbc3e3824d0b9a3c7a02fcdff1705012e0018e32804f010400180071296000c0208971136638cc33f867b0dfe231c17c89bb0a26053402080031c660be46ec867b1376240c61d8242800f01040018007126a1a0471940078082000c003830d004d00a60ab829d0e2a02e407240078082000c0038027937619ec71940078006392400386a3059e0d0402080031366173c4c0868f0dfa009c02587830eae1d3430187790f4a11b440880a717e21acc3c28041000626cc2e786a3059e1a3c02f89030c16269430885fb0dfa26041f183e50a7e04ac473829d016625c406e895f092600fc28e87ef06460e5c3d785890052266c0c4856d038103762db844d0ca502ce020800311ce269427986fd068204ac1f084a10442044422f809312be0e1c01f80b3014a120c2428527072e349460b83c081670a745c280dd068e052c3ad816a814f13cc280851312e2128411084830abe039c09a8d2480bf000c02085fb0c1626942dc85370b0624740c48cf905261e14473404b8082000c42e82d505a603ec07f81e703ca18fa013c2dd1875001e0208003136621744c780071206012c4c080b307ce0f8c283872d1026204440c8aa70eae1d743938be9014e0b7c23880ed03ce07a431f858f029e009c02f82e881db0104001885d07c60ff41f382d901fe0664080863f0646269410b81970b720e5448e40b38082000c00383410db2263c35182cf0b9e21744c0868f07ca0f9c1f185070e5a1a4440888190eae1d745f480a705be06cc02887710cc60904108820d03ce1d7c2b4816c814f0104001885d0b65012e0018e48800f000c02080071c922602003c00306821b64020898f10ba0f941f383e30a0e1cb440888190eae1d743938be9000e239c025805f014e079416f82d2814f0ff427c832303ce085c0c5875e80bf000c1a086d90082263c0a7834f069a0a3c16e8c5c8097141c39688110eba2fa43ab881907c60f9c1f280410006217411882370c7e053c07f8027099e02cc26c8d9b12e1001e0018041131e141c39688110eba2fa440c87270eae0f8c1f383410db221743f681571f7608dc31f83fd01fe009c16c80a703d215aa001c041000612e400380090cfa19fc340867b126e1d140258f8901da1d1c02f88c7131a24bc42c89011356252441281570e5a0a743f6830d0876204c40c8231046e18fc3bc862b004e02b44b780a50d4a246a02fc003000e19f4025805f128e001c001804b1d3103b625c80638cf6012c004806309e6301c07683d108bd017e02f80030972001c33e8681126e19ec3a2804b001219fc031808502561b4c522823d102a2c2c321843301da041c2ed88df12f21fb44c3410792fa138c47140ed8df213cc06dc4f50271017e00180070cfa3e24610404b89720802003c003097204ac7c4872f009616ec2e08d731c22001c6d9846b0e8a180402f883501b60d14557869680bf1a24346805e81b7000c02585c11c2216ec6b984b9000e36cc3a28601057a27fc2358abf1f1204ac41a834510262a9c2b9857103120e5c1b28dd91bd6011406d87db09fd036e5038c4f028212e43cb845f1c46060c45b405f8d1e19a426a8ef6800f000c02585c11f7a001c001804b0b820f6c70885bb1ae63e2439784b902561d147c68063061e0a7429286970556025412b805700be035e0c4859480c7) (ReplayFast.packedGroup 6 0x36462689f7014a1c543a789e7072e03f44d3899d120a164c03d868913a9064e07988e900a204644b984a51c4e253429f807b18ca241414e8c0901fa269c4de819916aa1ab40c989ae8333204c40b874d0faa2d74317419380a21294713807b032626f208cc0fd134e046425c807b137a11a4667819b031206620cdca07189e0c144fd419981fa269c4ce8119097225842c8807b137a142c327411980f626f407e89a700a2389c08c87cd14563c9456b89af03271a2c71e411981e623a40288e27129a14fc03d8c65120a0a7407e89a7133a164c60489bd0a1611a42a184d902662584667803f0e461d2c3d180e502322f9a099c051020b170437640fd80a203f44e1891e81fb01442da826d142a01447f085b501e601ec11a84a501bd014603d80511b6a11ac200405180f6014407e81050b7a2b1c4398012820b03f4252805101e601ec0228133020a004c0c98004820b041458c8ad30b76153a0c9c4a500f6004c385413380f603cc02880fd026604761588045023a004c25286a5019605fc0c9848103320c9c1418d7b0c4e33420ccc4a50196064c2408fb90562298450e8d5d1f5e00340648427072237b417b8059040a37420c9caa3106e313a099c0fd00a203cc022811d002626444b08bf3136a1e6448284a511d201ec4de891f057a03341cb8320819b1204242814301990476105810481fb03f423589b5023a1e64482807b137a25cc02880f311d22674430894d053a04cc64982ab103e2074049806712c2325401f849503122a7c3b18769145632f43a88b431586039427c81510e2504ce66389730d1601ec48b891f129a03cc474893714be1de440986891a95047607e84b51956014207ec07b137a25cc02880f311d2264424880fd120a16f408e8a67058e041c0238193123e02c40cc868b0d1a02140994199923e16f403d89bd126e39143b28ced10260e5c3bc81ac83270b1c2de8360823b03cc03d870d196a037a07ec07b1b8e01444da80f3133a06e407e870d09823dda07ec07b1b8e25cc4de866501fa1d84344811c831f212c5c2411d80a2199403d89bd12e6371c07e8761136a181c30485fb037203cc47489910922267443080c70a66063c48f82b1103a25845f9819313e2319c1cb80a5118a047475b8067032f0fbc1e38430832711b43e885ef08fd063e4b9807b037203cc47489910922371c136868b17a504ce01b80c681fb03cc47480fd123e02c44c884910f7201ec69640fd936a26742d280f311d2264403d89bd00a22184158881d12c22fcc74380978922031c13783731606205c11c82330faa11fa028c9b501e623a44ce807b137a21844d3836f0b1a37940638197120a014404b89731162074c4098193032a063c553891f1d7a083c53c802f1322124401b409780a211ac03d89bd012e22cc25c805101e6065c02289051bca26744da89a70b1a0dbc4c8813310262a9c6838ab915be0e5c48f81891416120450e80cb0a7210841b2883f10d207fc6a080c8812f065c482807b1bca269c4da80f311d226f41de8c25002626445f98835012d01460cb8de501e601ec02883bd184a172c25280130e1a19c2028c197120a01ec4ce89bd134e37944a6885f136a08f4063858d06de03cc47488610332341c606805112e61a5445883731d7a083c40c83ff005e00dc248843f0f5e13e42b580fd0296332a0ccc9bd134e217c4da823d0b1a0dbc4f38aa7102a1fac09983a51912190c27c85ed1845014603d89bd116612e407988e9032e24144a6829d136a08f46f280c7133a269c2c6836f10c20e5c24085010d52205440c8b0b0e4e190c2f78da30bda103c34589371c7a1fb4089843f00a21eca0cbcf89032e3794079807b184a12940098c650009065e0dc807b1bca031c4ce89b5134e16341b780f311d226f44308341058e041c4b08c25002626445f9883502661cf4409881509be136c24c410789722d3207bc4a516be3194078812f09d61f1a079c4bd01e6027c03d80f314e631c436080e70b86162c1658ca5137a18641dd860481e703dc4d3807b020e03cc5bb86c1056e12f44de89c901422c9c40f818302de33a45038c4f12e61f0c05283051a96204c2368479199e2c542d58d3108cd03de08380f316ee0adc21c84bd00f616ec2da804901ee1c32083c0f30872065c2dd82eb020d065e0798a79132212f471384390b162ddc15b807b137a269c1b789c90142317406c881f06ca284c0fd40f3920a267403d89bd123e03cc4d38195032e30d45b489910d821c144da8adf13ce20544e48132832f03cc635807b137a2ec42e08e8c812f031c2d882e1088a1cf203dc683012e12e403d8b1f1b45062e0b781b480f701ec04bc12313221a144b08fbd0de2062c6158973091a066c48280970b1616d44d38e530c9e1efc0c481950e7e247c53e8cfb140e25340528197097a23a204bc19b120a048c4c88961031625cc2468685018e30ac7de86f10ce60a3c04b8b510f8223a4604803f0332269c7298ccf0b3e1edc3dd87bf0eba1e7c39f800317ce039431c84cc83331f0437881230c361ea468b8203076635b204bcfbd0de219c425e818b12e6247c7de86f10ce60a3c0cd8123132225842468685018e23a404b8c51016206643df861b0502160a0cdc687126e1a140c58973024630ac7de86f10b8629946378673129a247c16588a68333)))) (q (q (q (ReplayFast.packedGroup 6 0xb260038021131a261c15b8a5d0e1a19f44ee42b7800e0ad633d8d6e83e3207c0f88cac841317ac00240df800e082406f4281800e3cdc252866c84133cdc6b740df800e037c0bcc0091add037e003898d01be300414940df800e0d7c06f813d8cfe031a06fc0df0e8a001c3a3813d131a26244b3804f183635944aa413d81be001c4b3804f01aa088c63e80530ef2204c09e87450e8e37e209ec04f01aa088c003896700a61df439b80af052609847c4895481bf037c09e86eb1f6104f600380df0b7a013c06a8223000a04e409e8c6f163e122c5f5413d800e001409e80df800e259c02780d5044624dc3a280df000a04e405a88130ef2014c4e189a081bf001c4b38745044624dc4a0830d0e8e013c06a8009131a19f433f89a9018e204c3bc8053056a24242458a590f01013e00388dd009e29cc003817912ce037c46e804f194a2554004892f1282088c49b89890cf6165c1cf87450e8e0c34717867d131505e60278f3701bd013e06f800711ba12c402740e78cf6079206fc0df000e237400280e702f1037e06f800482f330044974161887212f4003822307e20284593804903fe34e40bc40df800e237425e82c307e219dc02489870b82037a0a6c7470cf60f6a091c23d044624dc3328d5b06a20c34171829303c9023e2f5829280c700246b9800900c6297437887450092001c1bc8223126e0014047868900f3198403c40e981fe0b5a03cc943130e23ec46f87e71791018e00382ab015e0a6403c40078446048c0318691000e1b0414083db1fc219e433584b5128a23c449d8675051e0b0c15580af0aca278c7c1877b01da279c2788d29072e0582003c223126e018c0918745096a001c7f087030cf219c433a828f0d260b0c057856501d2004c3bc878f1026222c54a85010cd2031c5a985130a3217dc47a893d108223642fa82e30c89004e1118937015e2af45c28bb313f1001e0a6800700c61a447c480131aa1001e0a6835b044624dc031869102461d1425a814d19563e347c488b3018e064424a892f0bd6001c4ca4191861a31ec409846d0d2222cc2958ccd17ee36e20a6c0631a220adc10481910026088c49b806302461d140a680c71aaa0b8c1868c7b103217ac3938f70829b0534031420984120aec4a4420980c6343c0c880630d22158c1118063096a0a3c33b85cb05220a7405780bf086d064625a80630d22088c0c88f8d05762ffc148829d015e3d5c5938109014234e410485ab08cd0aee497829d12010646031869102461d140c8881d1f1a088c49b8e1105c60c345ff85eb047a26541a48f011cfd06460c882b79d06018a0c8c12304460aac05782c3126e018c3a282b70322355215bc223126e0aac05780630d22048c3a28ae71f1a339c5ff41919a1e2ffc2f58ce711be06443c740e98e06297433c8b291fc2018c348826d01d213c45d88161072e35cc3488223126e198439787311cce250a03cc26d00f22ec45f640798e8e1d141368bb100f10ace34480c680f300241118ae704da03b426c830f0c7a088c49b831b0566250449d88f10936167c0ca804b007e2ab43bd877d0c2a184c53687d50382070c28f8078856700240028223126e22f46b740e9894a118409780e901d90a66341808f052719ec0024289927a06fc4a3894512922354608893a850709ac3db42818246018c364874484ff00241194273902209ae3ae820484c304e4449896680e7129411c846300560dfc039425f8a82150c21e8a8684b33b3c49742438806176211cc4a50a8908d633f8233811e0012115c005061e077c14c873084471b6c3408004842f36a44974211801237f20ecc0050012076439c89950b3223ea102c0030999080e246849b11b107ee1cb8db9189a25ba0fac937126907963a289ba83a701f447841d1814238620bfc2a5033e292c1b580cb02fd07360528afe83771dac13941b5814a11ca0d6c49f10c9013602683ec83471c245b1801083431c240d082fd09ee112c2b083670cb106860d0844b0e12347c00886510aa906863848d210d41067612782b906d9031e4bc80c70cbe26020cdcb19141a31842938d34833329ac1f6404390ce12ec0218ec4832717d432240e78b86039a099c3b1078d04b63c286d882333ad47d94105888e112c3848ec105ee09c409b815d159a3b0a081c503091d0186030877281fb200c3ea87f9145604b2079c0571fc5037e2f5892e81b31d140288e5e816b25047568bf081530dd40024063800a002437c8063016a02a41a084f3096a117c23080d78f16101412c40a9800a11ac4a1867d128e002472a4063897e018c002407b928e252448589450a5e23c2028c1030e1a2eea002c00501ae014407984b902b2170411a400581ae0144079896101b2129404482350b86258406c80510112241406b891f01fa269c0ca80f311d20a5c4b080d901da129403d89bd129a001454884f10ef605844f380a881b3035c48f80fd134e03cc474897301b22dd448240d981ae0144079807b169e170c11a84b501bd035e02880d70d26264206bc05101e623a406b848b093604144b040d78a7e03f44d3807b00a203cc06c86c11d5a32dc7138f6d02b20ac4252858b199e371c08c87bb13ce035c2ba411988de25ca06cc11912e60364252813281b304644b984a50a7e01ec0288e2718ca24144a680f311d2258401f81930a02) (ReplayFast.packedGroup 6 0x31c03a802300123c5c042804f000e1d143a385651d62141c556807b12f6004c019819501da1f3446788f309b20202032c67f0012008c003822300ca1b04375874512f619fc06380650dd61b0403a802300123c5c03c4065855600fc33f80750046002478b8085009e001c111893714fa297424582890cf61d143a38b3b0a660d0c583830d12f638bc409881903f62a9c39380651526048c46b407580ea008c4ca803f0466008c01f821080eb023403a80c6811b00fc11a4075807e01d47c484b914fa1bb4360858b0b823dd403cc03f010a0aac2638023009e001c11187450a0e303c4098aa70ae615c40c48397140e313c4e681410a72313406781f080eb3e24263803f00f223ec47f8075174501e6263807900eb00246b0807480f302bc011803f010a023403c8ab90b323842046c03f0046088c49b87e10efe3b9477385db1da901e63488009010a076455c40639f2e250a01fc03f00c63e24341867d00f1018e33e806280cb18046078813102e02e43ea856711b1018e00380630d061d1a031c683000a001c0318065044624dc0118745011a0b043368b2d1f1a354424581910565018e0328223007e008c00384a514ba29f414782c10d06018c3a287470aca201c34480c3018d0196002803f0046001c36086830e1a019404a828100c5025600286c10d06001c386803f011a0194336848b0455023601f80798d1201d603c800480271d14111856517da004a032c7450446008c003828f05820aac03185650272004e7a48012807f1a0c01f4053814212f41618c53000e0fc411183d718ba099c69c8466807f00fc33e805280b731c4224808c80a70b0c00384bd0cd900fe01f867d02c100fe161867d007e2d6c5d8403f8046001c3868d688077088c49b81e102e228f416940238076016c011803b0012013c111893700a602644a4892f10b2154c0ab895d09363cdc15d8901007e19fc063867d135619ec3a287ed0a0e08c40f78a410e9a13642124053807619f411189370076014c37587450d82008c79b8009016a154c416804f000e19fc063850700ca1fac3f487a514561abc478893b0d3210f4097838713da2352032c82d00ea10f432186351bb9014e011803b0012088c05a8553094a1a440278007126e19fc33e8a7d018e02bc03980a90cf613643a287470a0e275c40b87d504be078c2ed80750936237a011c03b0cca039c11180530076008c47a8065016a2362032c93d009e00244b78223126e08f43f6813c804700ec7d886eb0e8a32ac245800900a6013c11180b51f12008c33f8b44804724f4027896f0dd2088c49b80230f9a28ac43d86af015e17ec294403b80a6001401d80951a0100ee03285bd007602fc00380df0e1a2b6c1ed80050622384203cc745044624dc003807881bf192400240658e3e3f24790803b000a019434280c714c20694061cbed000a013c26e80af07b6088c49b82e30006030c45e88cf19ce1e9a061c223126e1e3c3c687790eba295c5d284cc80cb001c3868b9e8077001403285b5138600ea05fc80f0b7602fc2a9816d159502fe40780051f1220742608095055604a2029c0951bca025405f8053044602d423480070d0619f43868fb1098209d205fc053044602d400389371d3e1a0c33e874500f20012029c22300a602d605f816480a7013c029849111c602546d3892e80a7031c234804f000e088c49b866500a63a7c15589c31926207440f80850126019c1bb8c95031202d446a83eb125e233c46b89f50b3a079426e8292816b021402780b5128623ec4cc89570c961dd205ac82d009e03840038ea91e76055c2ed82bb120221644ae803f01ca1d3c3a58a6d0f3e10440e081c317ba319c0bd8231005d014e02780e108d2088c49b80af043202d403280c300a502d6111804f01c211a410c80af126e02d440e816d04b2030e7968ea8816b088c02780e108d2086400380b50012030a05ac0af009e03842348085016a2a7473485db125d02d6063804f01c211a411189370cca1efc236877f0fa2204c4068a2703ca19ec00283db09ba097a04ac16d0041014e0328216809f001c11189371282013c06a80df11f2025405a898d0226259c15580af00a61de43c78ce702f1044e00380b5029a199408982b703c9044e04a82ab015e044c0bcc005000e02d44c6867d1316176c4c34113844624dc00380df11f2250405a898d047a013c14e8ae7149102d604a804f000e250406f88f9053a212411189370012001417180b502261d143a3830d02f2262415580af1a7a20245738987155a08dc1a586130296064a0bcc09502db002400282ab02d9044e6b0818d00c502d60038009000a025402780d50446259c09c8113102602d46b08955055612545f540b5800e088c05a89368227001c4b38223012a013c06a87790556014a05ac0b50e890256003809502f2263204ac095000e0adc3a38745044624dc4a0830d02261ab40dec13911760012089c0df000e1eb44a088f9044624dc15b8745047a02544b3830d0e8e013c14e80d51026206430187790e4e014c1a482dd03fe29d40bb81bd0312281c64a83c3011502561118937000e250415b8745061a1d1c02780df11f20a744248987059226242c9885f012a26345d4823d148a204c40a8819154e2c2c39387f50c860d3c0898713081e052c27c4095800e002403184af0129)) (q (ReplayFast.packedGroup 6 0x7c019803780123a12019c007094a36cc3a282bd14ba1b041008a610042002400983bd044624dc05a8cab023a02bc03980cd063621ec051857b076a15fc40880670eae00ec0ba818300b200cc347824318161762019c4a500260ef400382bd044602d46d980091956047403980cd076a019c530857f0e8a24dc057831b00422974360887b10221d5c01d81750306351c77b40218012001c15e8223126e14040108033094a29745308c4d13ee36cc36087450a0e031c4e4866919560ed42bf811d0d123bec05780850636275c0788811025e1d5c6a3803b0dad00ce003846b02720a4c0194021800e11ac15e8665006e079437a867b14ba008201bc6a30066001c2358009094a263402989868067001c23581bc804304e4002401f800e11ac15e8013077a0084019801f157e080433b804b006e028406082390092075417b8130806f00247ab4033804200dc3a28009125e001c23580130066031c33f89c9000a0ee446e40338ade008401b80330e8a0024497800708d6004c02786c10df62c14246835e809f00dc3a28009125e001c235801316d22afc46e848b0da20e0a01bc013001224bc003846b057a1a1406386f519c636cc33d8a5d11ba007c002816b0dba13744c240218532008406a856f0012001c15e8013077a1d1401b804b14c2172c003856f004203543a28037009600242358db5000a00cc009835f00a203dc06384dd009d014606a856f0012004c1de80ed09b2013e39e8e10809700246a840378012001c23582bd00260ef411189370cfa1bec3eb835d009629742c5822f015e25bc4b3831b087a1b4471a4033800e11ac15e80330cfe1bec52e8b3a806714043a28009000e11ac15e8223000a04e453086691069008606a800708d60af40098223126e11a424a839f00661d140108305063602bc62782870312029423a846d1026012c00281390012001c2358db50e8a004c582898d006e1644327404b800e11ac05b87d6806f002479a80048067004c24a800708d611a433d800502722b743db8685018e1d74019800708d60ad2010c013092a11a42b78009000e11ac010898d006e012c60d8b05018e04e403d404b8d460024003846b002636d4062867f0a76031a010c6a30012001c235801301c233bc2bb846d1b6a0314409889e8013001c15e8021001235cc00380890012077c14c80071636122c50a858b08d60024002808902720af40108013077a2de43828b2d009602bc0f883c30312193a025c013000e02242358009077a2de43828b2d044609b413a404184c2237201fc67d0d0636d201bc98900260ef4003834104aa165c39d88f88027001c009803f02b212e401b87450082013c7c4846b057a08046cf8db514c201142c5804b00a201d46278a6f00ca06240658e4f189a168c6dd868900b501d67c480071b3e011425c8abf1af60d646c483ad0842386c5058869107e35040454065800e180415e8a610b16313c53781890196393c62685011a5d016e29c80710842062c4348dec80a708041044051800e056402789a3097208045fb80048097001c0ac804f097208040028e850e8a088c49b80af0636001c0ac84b9040211ac6cf8f57000a36d47c4804b17fe18040ca82971559012e3a28223126e02bc18d800702b20af4530858b097208042358d9f1eae36d47c48901032a012c3bd877913ce204c2ba80d9072e168a027c00704162eec37d8050808312e400381590402354201bc4b91b66001a019c4dd0409004e0038013006611ac4aa40338972001c0ac82bd000e19d451c870706bd004e23480070a7e004c158803f02b2041c25c881d143e301433b80050e8a162c02080c7006e02640198bfe806f11a429f8041018e001c25c8a1f0562041c40e8c05143a1b043a2800502b222fc0f88491078605bc0b98ded14ea015c1ac8287014a033c01b8e5b010a090c3cb4041800e12e41588223020e207450e8677139219a40f880b310de0f0c0b7835914e900ce0028bf50fee204c40885eb0be617c4553875d109a26541078c0d006500fe398867d001218b2019c0e1044624dc26e8302802711a4003801305b62da438288b3000e0e2c25e85c701a602841eb8462802702bc0038033002612e410084b9000e05640578db3000a14fc11189370e8a36d47ab80b103da063a009c0af0066088c49b80e10cca23cc00988d7107a02c414b803f018e319c55087b70f7e07943ae877f17d2279410983190d06256c33d800509ba13342f4863e807f088c49b86850cfe1d1400286c7031d00ce111893701c214fc0038b4f058e041c00988d7016200cc06386850cfe1d146da831b0f721ab2019c007169e0b1c083895d044624dc633846d102600cc3a286d10ec900ce0038b4f058e041c4ae808f12ad008e009806511b1004e2468032800f004c01180070956014a003c013000e0fc425e804900b6027a009c013058200fc02082811e6e3ef2020c03f151e004a01fc03f04fe010401f802300f2088c3a280811af2205c3ea8813154e11b403a804f000e2ef46f180c70c5a080c6d58ccd023d0206027800702722d1403dc67f000901e6009803f1e661ffa032c49b12a101060098075007e008c02780070d822cb4527808507b60b941f5858b05120104374896f01ea2bf2009c03f002608ca019c49111ad004e33d822300ca02bc5f6803f0cfe) (ReplayFast.packedGroup 6 0x12b403940fb80ae004c33d81e5027a03a40028031007e010c08585130136012c73b8afd008103a600980750062004402b867b0dfa1a8403d8681027a03a407d889705fe095c22580df0202046c12e84650722156409482a7007203ca094c00d0c3e2f9201cc5b900da357c12886590afa05d47ec80388237099c08a85611a36042a080c2ff04b604042dc8cd90786061a080cb4b0fc903ee3c2805681d31284053810f001a187c0d88d81023609da03dc071088e187432c8653040e16e4128405f876a0e12018c03100ad004602b8011006313cc009401180ae01ec00883571876004a008c05700f6056c0ae8709006231240258053002619ec00882fb0d4206840f2813d08960d9c30f83cf0cb600fc24584a100bd035629d804280f700c402b81a3002501e67218429081500c602b807500261c2403d8031064e091c50080d500221a84225865b1bee01e4019828509520d8c5d0407b8cf604f4384807b088e10bc6908a2081ab153434e837080f735ec085815b150101e612382290cb101d602b8013009e30ec17c868103ea04f433d81e51876014403280750916128425b8043167a010203ac4f30dfa1184050807381be225a037c4cd0ea6150a01cc0390519015e02b803a80bf010c2c5853a80af013c07480130dfe014c094805f05f21a84377824d09b21a040fa813d00f607942f385e500ea01cc6ec821f051e0a94028831b00ae09cc35940578636093437f85fb01f619543bb80570375017e009804f01d204a417c81e5007e1a040fa807b0dfe014c35086ef09f60934080806f00da2e2c40d8a23187a162c22785c500f2017c06a805082031bfc35086ef049a13f401f810100e2108c2c5812d1bb2058c538412d8d0207d403d80511966017c1b8836d00f20b140b141018dfe1a84377824d09fa136401f868103ea04f403d810100a209cc5c141019af60aba074c01301d204f207fc155029e1cd2074c01301d21a040fa40e980ea04a40f28065025a04a40f2807500e6014c2f285e701d203ee3ae85070c1e18442e880fb09be110c29180ff09a503a607480130d321f8c3ae875702520794032830d00ea141c05b80530bce17942ed80730d62204c40c87270006175c26681e709be134c23b82d10ee604040258ec500822f5c0ab829d1e4503a60298129009e004c340807b027a03a435084d904d604ba07dc60f0c22174426880ff01f61cd2074c1e500ca1a040fa813d00f602dc03a82dd0d3a225c096830d0bce1794039875709ce0ff407481310d6103a62e980e9064504c640c87271026179c03985e5061a139c23b87730fc6176c098804b1d8a0b9c02083e117ae055c2eb829d069a079c12041318eae04062f285e708860b4c16a85d503ce07a407f81010a460e241cc837c825f079403281f500ea04b6408872c825319ec009400b809e36746418503004617f44cb899511be083c2f085df0746002a091c4a308c1013e029804f0bb600ea08fc30b01fe0b5208ec9c500a20a4403c411b99d2089c0cf4113847e091202bc5b700ad030604080c08217131c29e4107898e14e200ac4c7002903de263810a81eb131c29940c789da031a06ec23103dd035e22e80d680af015c06e40f181a60862060c0c11fbd03b604286b8812f025c7c240c3818628a2072c6e70f95038604a833a81bf01543624083883e020a06cc4b3136100be15181ac8003000401740d5854a3ada069c4970075033e27d8c4a819b046c02540c5877a2aa2061ceeb03e9030624e8042817f216c01d4005800a2f3a05cc005025902de00286d8816b00142d440b3800a0e82058c005059902be0028c54815300142d0409f800a124a04cc0050b0d025e0028dae812b0014229408f800a373a046c00515c1022600286c2810b00144354081800a20ba03dc005104101e6002890280eb00144c74073800a2172032c0051295016e002870e80a700144d64051800a2472027c0051365012e002895e809300142624043800a25c2020c00511cd00fe00289a4807700144cd4037800a1722019c0050b99008e00289c08043001441780430d85007e0028d63123a3ed44a54013800a375a004c0051c65001e13c80058cca00ec002868303c9001601f80af000e00ec33e80050446007c05a8033004200242358013126e1a8c18d8db50d5a204c2368041004600fc0578009000e00ec33e846b0d4636d40108223126e0c6c35688170faa204c2368005006e031c00984dd18a22ad44974023807e02bc0048007007619f423586a31b6a0084111893706361ab440b87d5000a00dc063801f016a00cc00983bd12ce25bc011827a807f00ec33e8005006600246808037018e00ec33e80050092137401082830446007c05a803300260ef40248023007e17ec6498007057a00ec74f846b103e019c01b86830a661d1406380090fde325c1cb80a5032e3ada024c009000e11ac4c6803b0cfa3004002403f800e00ec23580090cfa00144e8803b003e088c05a80330d061d1474f800900260ef4003846b105a00fc33e8005006e012421e85eb11f625a446f884d012d012601d867d0012384201dc01f00763ec401d80091b46088c00f80b50012001c23582bd043a0d7201dc0091bce001a01bc0070cfe0014344813a803f007c00489a3132a00dc002867d1b6d00de00f80368067001c2528201000a))) (q (q (ReplayFast.packedGroup 6 0x38b440887e30006197c4cb8915132a27ac04385d68037006c340802f0102015c00f869100aa18f409e80030cbe001c047884d11be261c6d68969125a02dc0ab802705be01bc26d82ee80c735e40738e71037d015637b813d015a204c55286670b1602d41ca8022805f006c02b802b8cbe023c46f817d12d1006e00a8057003e13cc259804d0d0204f400d802b1876026c05a80f2805730ec02b8681027a35f46d585130cbe03c200dc65f01a5005633e867b005e1bbc06384f300ae0054050810901f6038c340809d0036001c1fb8134803715943fc8a2b14a2023a00ac02f0dde07e406384f309b2015c00f8085002a09b477080e30cce200c3a887d5003a027400d81030055006e00d809c80571a04402872710061d443fc8a2b01c6021404e81d30056258c4a788eb12722bcc2848505005100ae40187d50ff228ac5288507051603f471f8e7b1c7208543548b950a86189407f815311a9006e32f8062802b00bc3778015002f09a40c18092802b007c02b802f09e6031c0428017002a1bbc22c86810196011c3ac83b500ce060c04685b90035005e05486f70cce1fe45158d3f0a0e193200ac02f09e613f40b3808509f61bbc06384d900ae007c07a8055010601ac22e802b002e03441bf80b1067200540a3861f0182025c2c0858b00962bcc0034093812609a2060c99301322502058ce3101270614058406b80ae00bc279804908c6024c340806a8107021405d88010ff2200c4f384110faa020c04b831f0181025e281850712e9020e576812a80d7197c04b40558dee03bc003402f8cfa19ec02b8dcd00d6020c086813d0d02015c00f802f022100f62838d78805f0424042803d0cce00f4084808510061d4400e802f000d00f62c580e30b360a9c1ca805512b100be3fc8a2b100229b45528109005e024c755826902ee027439681d31262234c49280dd038900be40187510ff228ac01e8d790d5a0c1473d8d71005d00f63fc8a2b1912200c3a888010f3e18f404285010a0e1fcc28b898b11ba24ac58385fb15da184429b88f901da2c4c01e41118212021402b801f0152199c3fc8a2b000e044403a872d1c7e28bc71c411192562f0c5834083821a1a04035810900ae007c61d8221094202a4051810f08be01fc04180d58aba14046be8e0d0222204c55280d482232fc45da86a881071014041410d827a1a040358057003e04346e68109013e04444098aa50227199c05d858b072a038a088ce4b01cd00be186892b11de234c0ab802e821b01ac084809f027a1a0402b801f187603de05480f38cce1fe45158d7d015b02b44a3893d10662522056c0ad12da25bc6648926815b144c63d8bf11c7220cc499406b811e01ac0568e77013e04f40038057003e30ec077c0a90cce1fe451580ef0a2634fa077c96d121e25bc1898c8a815b01ac0038057003e0224340813d0aca02b40e880e30cce03a63fc8a2b1b9a039e5288c7b12cd02b6024809908c224844c988eb12ea24e4049810c80d7015c00f8d9b015a08842508c3b08be02a4340875906fe00ac202882b1a6e140403580d58cce197c46f849f12ad02b602b8d9b000e007c340813d011e0266042809d0aca294428388131022205c04c874d0ef21d743ea801d0cbe081446f8957122a018c49684db179a2cbc056834b069e06cc10685228197021405d87f91456023c062c56514a22bb45a340bb9f5a199a05bc30d1c9a2b5a059c0a10165026e0c08e6e80cb0a1c68280cb001a2d940cc806708b611f454440558b162d2c062403580aa105423283910192211c04884ef01ed007e02b801f0136012a00fc03509f6019400f828f164e028408480b7030211941c880bb0122048407781c9022102de02b8007053e197c47d40b38726210a032c78500ae019404dc2a10ea9019602b804b8cbe237a01ac057003e0a3c44b810904ca098c0518059030a0462002c0b709e600d40cc84a10086012c01080410cfa00ec33d80af03ca04f408080050a2600fc2c88afc804313cc5938109096e00d40cc8896803f0a3c00f809b1b321e140748021017203540328051008607d4059830701ce07943c0813c81cf035407940b3803e02943c280b70166039a07dc2ff081903ce341801081ab035400340b3851e007c074809b0f0a3664050800701aa0144059871b10221d5c0fa826501d70b7444b8b4909f603e4232839104ce060404840e985e6317206ac2951f6d026e08e89c700c901e60a8823a80eb294409e40339ab2019a00cc15f003200cc36f40618dfe0d5c372833f0d420e0413e40578cfa004200cc7011d7e092400c404f8a22143c353864303fa3074030811280671c2417e82ed12ee112c372827d024e068a018c4a31806364c1d78b19008a0f64203842108a10046008804e8027122c25080d48023015c03a8011006203a4009809b088e01c437e86a10cf61a0444b82ff139a03ac079825100663a8c03c865881d7111c03882a7050a0a1c07d8a231d46072c07540fb854e111c0e781c7117203ae41d85610ab603ac08a409b8062004c02b86fd0d4201d433d80e90022026c006863b112e0bfc22586590ca609440eb81cf14760504142409b80da01d402b80130cf600ec074803f0062004409e8125021603ec04d85910095049637e86a10942088422f8125025a115406c844d07963d4a096c4a10dfa) (ReplayFast.packedGroup 6 0x261c05f8997001a18c40038dad12d22a5c409881708da2a9c3ea800b0279001e00082f9000e3c9a006cd710b5e01a40d4832901160ecc2c48e9b1a4e10a402f845b0901001e15287c700662a341c88d7b084e04ca001c0031f7e0002001c005000602d445586810cfa197c04a80bf161e3982001c005007a04f43408007000a003433e8c390006197c4098dad122a237c4b4846d16d5003600080cf0f8d001e33e80a9000a025461c80070cbe0a6c3334007815206e4002809500020d0440087f9161628ac34088871cc2001c03a804f0bb62e42003c0e11255000e36588870a2625b449386cb0bfe000a002c8a10001000e5d584e4800319ec000832f002a003401086c10cfa02bc066813d1876225c06f800700a6079401d8003007e16440094003802a0034000832f015e30ec44b8007000a008436080df08960bfc001813d0d0213cc33e807b0236097415384650fca0e442ac80390251001e0008335000d005600080150cf602ba00ac001065e12cc27986c10172113406d400d8cf6000405780b90d0204f40018007013e0cd402881e5008207d459e80428007000405c832f0d8212840398c3a800319ec003801f00ae000c44b84fb000202cc6cd800d0112005400b87f9082228ac15482f3027a03a4182801b012e00744ba8bf1124d00764ed8c668037264c186892a802f02ec333858b188a038a00ac00305e6159444b84fb000202cc02b8d9b001a0224050801f027a023c0738813102211b455287570cce038c32f82bf130e25a448a892d18ce0294075400d8f0a000633d80150006225c00080cf05e60b7402b801f000e197c04788df130e25a405b892c8003001c001800d000204f433e801f002a021402b889709f6044c4018751003a201439387d50ff228ac3fd8757154a11a413683f505e60b7400b8305003623ac49c89631326055c08f8023005201f415380650069008e21a85050a8d006e182802f1cf638e41868d711256234c06180dd03a5005e04287f91006201451587510e4e00741a4834b00ee005c6448a510d5a1aac46e8987083a05442f383fc802f36144754001802a02140068003112e13ec1fa82f305ba015c00f8049033205a409e80250ff228ac20880270b9e005c49d894f11aa2504491893d037e039c18e8c83150a0e6c00040178ff2104451587fb0eba021400b8023005600c4186801b08361fbc49340278ff210445158027129e250449e80e700c6320c18281cc804f1fe42088a2b02d2021400b8023004e00ae49c896312ea264c18485031b3a320c1cd839d0001009e182803100c60c343538aff036a249a012c0bb0cce06bc2c583f2802f1fe44028a2b0e4e008c0738d8506950056001830105fe03640068003112e13ec17982dd00ae007c00a867d0dfa04f422580df0916128401287f9100a28ac3938e63002e009a012c897089604f437e80bb0cce040403d80e3054e046a00bc349069608bc0a4865b0cb21584217810b171605140a18a52802b000c1798057002e398c00a402391b2234c58b88ea80370c5c18a830d0a46249c3b68c970156009200bc003112e13ec054800d06020bcc02b801f094219f422f810f080a01fc06a40158006225c05483f505ba015c00f809f0cce1fe4401880514561d44393801d027a005400d8023002e009e4a78c7b1279005e1a480170695008e33387f914562a54047401b91b231ec4754017829601e200ac9b718f625ba006c67b0cfa000c44b8057001a0054006800305e6159416e8057003e04f4060801b002e0264003401b810a199c02587f9145629444b180e5129d005e4b185a7133d0056067802a801b000c179889700ae005400686fd027a037c250865f011e25a428980f0802b0c0417f80d8801b000c44b84fb001a0884250845f0d36035a006c00305e6015c00f813d013e03da001c67d0cf6005402b80030142042425d802703a2338400684d9018e1bbc0c18463071e06dc00b80bd141a023c6538e94802f373403380e6801b000c76280148007005400680270006031c377801b0946118c1c78269002e060c0648a0b090602441d6813f020d000e0068015024600540068023004e015c00f813d0d020994230846507920f541c7802b1d563734001802f145a0132001c8c1113616142fd81a701f200c4408875d0006197c6d684d2806309bc354850712cd008e011802789e612cc230400d802a015c00f80a30036033c02c800d004e031c22e80551dc2011401880a7009a1fe45158681005e023a018c4a3006200dc1ef4055804e031c26c8015001a028c00d80cf00b2015c00f8055014e1a0434c805b009a1fe451589d9018a08b202dc0a7030a17141258fa714461954112805a80cf20443ae865f040a141c4c3405b8946019c0fb83ab00e201b469a8107090d015600a80a3019e016402b86f7013a141c220403189460ebc01885bf0855009e00a800d0146006c067805900ae007c340813d004e3b8401180a7009a1fe4515802f1b9901366538667007b197c05f402f807a38ec4c540278146003400a801b1806033c02c84a3009a060c45a808d004617141258fa702e607ac0ed83d3079a195c61f84808047016c350400d8146005400d80cf00b2128c279804d03061a04011810f03e600340d58116804730ec00f8057002a13cc6be84a3009a066c2b280231c42)) (q (ReplayFast.packedGroup 3 0x2a844ca881312d2029c55280e30ccd001e0038001054a003600082f90dfe37640ee400b801619ec047400b800e0004351800b001a003c009804700021bfc17c8271033a04140ad827d1965004e00c8000801b002c351800700021bfc17c82b904e20674340813700c2000412786ff0b8a2d5c43382fd043d002e003800b00020be461d400b8002001c1568001049e1bfc17c8dd9043d001e02b80038cf6023c61c800105f2000c084867d00060004152805d05f2001404a8007016a197c05f88df132e23ec15186670ff228ac54b8c8b1b5a0c140bf82850436094a003c67d0006000402e8f27000a02540c0865f109a) (ReplayFast.packedGroup 1 0x24002867d027a004400082f9000e002c001867b0d0200346ec828f011e027436685071f6e197c47d8997125a02fc46f802d10f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176965 : (runProg 6 (evenMask 217) (s2176965,get4 s2176965 0) p2176965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h54 h58 h59 h90 h106 h114 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176965 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1089 70),(R u70 Z1938 70),Z2811⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3955,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1356,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z599,Z4044,Z599,Z599⟩,(R u90 Z1526 90),Z2382,Z3306⟩,⟨⟨(R u90 Z873 90),Z4137,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3899,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),(R u71 Z1993 71),Z2840⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3973,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,Z1394,(R u106 Z2250 106),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u70 Z673 70),Z4076,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1552,Z2410,Z3333⟩,⟨⟨Z926,Z4153,Z926,Z926⟩,Z1760,Z2658,Z3651⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,Z1186,Z2034,Z2878⟩,⟨⟨Z507,Z4006,Z507,Z507⟩,(R u90 Z1416 90),Z2268,Z3264⟩,⟨⟨(R u71 Z729 71),Z4094,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1587,Z2456,Z3390⟩,⟨Z975,Z1822,Z2690,Z3733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3935,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u90 Z1312 90),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z551,Z4026,Z551,Z551⟩,Z1484,Z2343,Z3280⟩,⟨⟨Z786,Z4111,Z786,Z786⟩,Z1622,Z2485,Z3505⟩,⟨Z1004,Z1852,(R u54 Z2757 54),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1100 70),(R u70 Z1949 70),Z2815⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3961,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R Z628 u69 69),Z4063,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1536,Z2386,Z3310⟩,⟨⟨Z898,Z4141,Z898,Z898⟩,Z1696,(R (R Z2646 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3903,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z2845⟩,⟨⟨Z477,Z3977,Z477,Z477⟩,(R u90 Z1404 90),Z2254,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u7 Z691 7),Z4081,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1566,Z2419,Z3341⟩,⟨⟨Z933,Z4157,Z933,Z933⟩,Z1772,Z2662,Z3658⟩⟩,⟨⟨⟨Z190,Z3923,Z190,Z190⟩,Z1200,Z2049,Z2892⟩,⟨⟨Z516,Z4010,Z516,Z516⟩,Z1420,Z2278,Z3268⟩,⟨⟨Z739,Z4098,Z739,Z739⟩,Z1609,Z2461,Z3425⟩,⟨Z980,Z1827,(R Z2695 u114 114),Z3749⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3941,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2170,Z3095⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,(R Z1507 u26 26),(R u106 Z2356 106),Z3284⟩,⟨⟨Z792,(R Z4125 u114 114),Z792,Z792⟩,Z1629,(R u58 (R u54 Z2559 54) 58),Z3514⟩,⟨Z1022,(R Z1875 u5 5),(R u54 Z2762 54),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1120 7),(R u7 Z1967 7),Z2821⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3965 u114 114),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1380,Z2230,Z3158⟩,⟨⟨(R u6 Z642 6),Z4068,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1540,Z2392,Z3317⟩,⟨⟨Z903,Z4145,Z903,Z903⟩,(R u106 Z1724 106),Z2650,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3909,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1168,Z2005,Z2853⟩,⟨⟨Z484,Z3986,Z484,Z484⟩,Z1408,Z2259,(R Z3236 u59 59)⟩,⟨⟨Z709,Z4085,Z709,Z709⟩,Z1573,Z2427,Z3375⟩,⟨⟨Z942,Z4161,Z942,Z942⟩,Z1783,Z2666,Z3690⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3927,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1210,Z2060,Z2904⟩,⟨⟨Z524,Z4017,Z524,Z524⟩,Z1436,(R Z2300 u61 61),Z3272⟩,⟨⟨Z751,Z4103,Z751,Z751⟩,Z1613,Z2467,Z3437⟩,⟨Z990,Z1837,(R u54 Z2703 54),Z3760⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3945,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1339,(R Z2192 u41 41),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z575,Z4035,Z575,Z575⟩,(R u90 Z1513 90),(R u106 Z2366 106),Z3295⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1637,(R (R Z2615 u49 49) u59 59),Z3546⟩,⟨Z1043,(R Z1900 u69 69),(R u54 Z2767 54),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1139 71),(R u7 Z1974 7),Z2834⟩,⟨⟨(R u106 Z451 106),Z3969,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1384,Z2240,(R u125 Z3187 125)⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1546,Z2398,Z3321⟩,⟨⟨Z911,(R Z4149 u114 114),Z911,Z911⟩,Z1747,Z2654,Z3625⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3913,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1176,Z2022,Z2857⟩,⟨⟨Z500,(R Z4001 u114 114),Z500,Z500⟩,(R u90 Z1412 90),(R u106 Z2263 106),Z3247⟩,⟨⟨(R u71 Z721 71),Z4089,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1582,Z2432,Z3382⟩,⟨⟨Z951,Z4165,Z951,Z951⟩,Z1794,Z2680,Z3719⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1215,(R u106 Z2156 106),(R Z2909 u118 118)⟩,⟨⟨Z534,Z4022,Z534,Z534⟩,(R (R Z1454 u25 25) u61 61),Z2329,Z3276⟩,⟨⟨Z760,Z4107,Z760,Z760⟩,Z1617,Z2479,Z3470⟩,⟨Z998,Z1847,(R (R Z2749 u113 113) u118 118),Z3784⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3951,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1347 u59 59),(R (R Z2196 u41 41) u59 59),(R Z3104 u122 122)⟩,⟨⟨Z580,Z4040,Z580,Z580⟩,(R u90 Z1520 90),Z2371,Z3302⟩,⟨⟨Z846,(R Z4133 u114 114),Z846,Z846⟩,(R u1 Z1644 1),(R (R Z2620 u49 49) u59 59),Z3575⟩,⟨Z1057,(R u6 Z1912 6),(R u54 Z2779 54),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1091 70),(R u70 Z1940 70),Z2812⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3956,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1365,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R Z601 u5 5),Z4045,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1531,Z2383,Z3307⟩,⟨⟨(R u90 Z876 90),Z4138,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3900,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z2841⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3974,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,Z1395,(R u106 Z2251 106),Z3211⟩,⟨⟨(R u70 Z674 70),Z4077,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1553,Z2413,Z3335⟩,⟨⟨Z928,Z4154,Z928,Z928⟩,Z1763,Z2659,Z3652⟩⟩,⟨⟨⟨Z187,Z3920,Z187,Z187⟩,Z1187,Z2035,Z2884⟩,⟨⟨Z510,Z4007,Z510,Z510⟩,(R u90 Z1417 90),Z2269,Z3265⟩,⟨⟨(R u71 Z730 71),(R Z4095 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1595,Z2458,Z3405⟩,⟨Z976,Z1823,Z2691,Z3735⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3936,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u58 (R (R Z2972 u26 26) u42 42) 58)⟩,⟨⟨Z552,Z4027,Z552,Z552⟩,Z1485,Z2345,Z3281⟩,⟨⟨Z787,Z4112,Z787,Z787⟩,Z1625,Z2486,Z3508⟩,⟨Z1011,Z1860,(R u54 Z2758 54),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1105 u118 118),(R Z1952 u118 118),Z2817⟩,⟨⟨(R u65 Z396 65),Z3962,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1373 u123 123),Z2223,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R Z630 u69 69),Z4064,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1537,Z2388,Z3313⟩,⟨⟨Z899,Z4142,Z899,Z899⟩,Z1705,Z2647,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3904,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R u71 Z2002 71),Z2847⟩,⟨⟨Z478,Z3978,Z478,Z478⟩,(R u90 Z1405 90),Z2255,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u7 Z694 7),Z4082,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1567,Z2420,Z3351⟩,⟨⟨Z935,Z4158,Z935,Z935⟩,Z1774,Z2663,Z3660⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3924,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1202,Z2051,Z2894⟩,⟨⟨Z519,Z4011,Z519,Z519⟩,Z1421,Z2285,Z3269⟩,⟨⟨Z745,Z4099,Z745,Z745⟩,Z1610,Z2464,Z3432⟩,⟨Z981,Z1828,(R Z2696 u114 114),Z3756⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3942,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u90 Z1321 90) u122 122),Z2177,Z3096⟩,⟨⟨Z560,Z4031,Z560,Z560⟩,(R u90 Z1508 90),(R u106 Z2360 106),Z3291⟩,⟨⟨(R u1 Z795 1),Z4126,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1634,(R u54 Z2560 54),Z3515⟩,⟨Z1031,(R Z1876 u5 5),(R u54 Z2764 54),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1127 7),(R u7 Z1968 7),Z2823⟩,⟨⟨Z421,(R Z3966 u114 114),Z421,Z421⟩,Z1381,Z2231,(R u58 (R u54 Z3169 54) 58)⟩,⟨⟨(R u6 Z647 6),Z4069,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1541,Z2394,Z3318⟩,⟨⟨Z905,Z4146,Z905,Z905⟩,(R u106 Z1730 106),Z2651,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1170,Z2011,Z2854⟩,⟨⟨Z487,Z3997,Z487,Z487⟩,Z1409,(R u106 Z2260 106),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z714 71),Z4086,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1578,Z2429,Z3376⟩,⟨⟨Z945,Z4162,Z945,Z945⟩,Z1784,Z2667,Z3696⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3928,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1212,Z2061,(R Z2906 u118 118)⟩,⟨⟨Z526,Z4018,Z526,Z526⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2302 u41 41) u61 61),Z3273⟩,⟨⟨Z752,Z4104,Z752,Z752⟩,Z1614,Z2469,Z3439⟩,⟨Z992,Z1838,(R u54 Z2704 54),Z3761⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3946,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z577,Z4036,Z577,Z577⟩,(R u90 Z1514 90),(R u106 Z2367 106),Z3296⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1638,(R (R Z2616 u49 49) u59 59),Z3550⟩,⟨(R Z1051 u69 69),(R Z1901 u69 69),(R u54 Z2768 54),Z3848⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,(R u71 Z1142 71),(R u7 Z1977 7),Z2837⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3970,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,Z1385,Z2241,(R u125 Z3188 125)⟩,⟨⟨(R u70 Z664 70),Z4073,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1547,Z2399,Z3322⟩,⟨⟨Z913,(R Z4150 u114 114),Z913,Z913⟩,Z1748,Z2655,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3914,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1178,Z2025,Z2858⟩,⟨⟨Z503,(R Z4002 u114 114),Z503,Z503⟩,(R u90 Z1413 90),(R u106 Z2264 106),(R u125 Z3252 125)⟩,⟨⟨(R u71 Z723 71),Z4090,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1583,Z2433,Z3384⟩,⟨⟨Z957,Z4166,Z957,Z957⟩,Z1795,Z2681,Z3721⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3932,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u90 Z1306 90),(R u106 Z2158 106),(R Z2911 u118 118)⟩,⟨⟨Z537,Z4023,Z537,Z537⟩,(R Z1475 u89 89),Z2331,Z3277⟩,⟨⟨Z775,Z4108,Z775,Z775⟩,Z1618,Z2482,Z3472⟩,⟨Z1000,Z1849,(R u54 Z2754 54),Z3787⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3952,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1348 u25 25) u59 59),Z2201,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z590,(R Z4041 u114 114),Z590,Z590⟩,Z1522,(R u106 Z2372 106),Z3303⟩,⟨⟨Z849,Z4134,Z849,Z849⟩,(R u1 Z1653 1),Z2626,Z3577⟩,⟨(R u6 Z1069 6),(R u54 (R u6 Z1915 6) 54),Z2806,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3864,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),(R u70 Z1944 70),Z2813⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z613,Z4046,Z613,Z613⟩,Z1534,Z2384,Z3308⟩,⟨⟨(R u90 Z882 90),Z4139,(R u90 Z882 90),(R u90 Z882 90)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2644 u113 113) u123 123),Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3901,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R u71 Z1997 71),Z2843⟩,⟨⟨Z474,Z3975,Z474,Z474⟩,(R u90 Z1402 90),(R u106 Z2252 106),Z3220⟩,⟨⟨(R u70 Z676 70),Z4078,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1561,Z2414,Z3337⟩,⟨⟨Z929,Z4155,Z929,Z929⟩,Z1768,Z2660,Z3654⟩⟩,⟨⟨⟨Z188,Z3921,Z188,Z188⟩,Z1189,Z2040,Z2890⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,Z1418,Z2274,Z3266⟩,⟨⟨(R u71 Z732 71),Z4096,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1602,Z2459,Z3412⟩,⟨Z977,Z1824,Z2692,Z3737⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3937,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3052⟩,⟨⟨Z553,Z4028,Z553,Z553⟩,Z1496,(R Z2354 u42 42),Z3282⟩,⟨⟨Z789,Z4123,Z789,Z789⟩,Z1626,Z2487,Z3510⟩,⟨Z1013,Z1866,(R u54 Z2759 54),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1116 7),(R u7 Z1962 7),Z2819⟩,⟨⟨(R u65 Z399 65),Z3963,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1374 u89 89) u123 123),Z2228,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R Z631 u69 69),Z4065,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1538,Z2389,Z3314⟩,⟨⟨Z900,Z4143,Z900,Z900⟩,(R Z1718 u42 42),Z2648,Z3615⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,Z1158,(R u71 Z2003 71),Z2849⟩,⟨⟨Z480,Z3979,Z480,Z480⟩,Z1406,Z2256,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R u7 Z695 7),(R Z4083 u114 114),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1571,Z2421,Z3372⟩,⟨⟨Z937,Z4159,Z937,Z937⟩,Z1777,Z2664,Z3663⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3925 u114 114),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1204,Z2054,Z2902⟩,⟨⟨Z521,Z4012,Z521,Z521⟩,Z1426,(R (R Z2297 u41 41) u61 61),Z3270⟩,⟨⟨Z746,Z4100,Z746,Z746⟩,Z1611,Z2465,Z3434⟩,⟨Z982,Z1829,(R Z2697 u114 114),Z3758⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3943,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1322,Z2188,Z3097⟩,⟨⟨Z565,Z4033,Z565,Z565⟩,Z1511,(R u106 Z2361 106),Z3293⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4127,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1635,(R u58 Z2561 58),Z3543⟩,⟨Z1035,Z1879,(R u54 Z2765 54),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u7 Z1971 7),Z2824⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3967,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,Z1382,Z2232,(R u58 (R u54 Z3175 54) 58)⟩,⟨⟨(R u6 Z648 6),(R Z4070 u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1543,Z2395,Z3319⟩,⟨⟨Z907,(R Z4147 u114 114),Z907,Z907⟩,(R Z1742 u114 114),Z2652,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3911,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1172,Z2016,Z2855⟩,⟨⟨Z490,Z3998,Z490,Z490⟩,Z1410,(R u106 Z2261 106),(R u125 Z3240 125)⟩,⟨⟨(R u71 Z717 71),Z4087,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1579,Z2430,Z3378⟩,⟨⟨Z947,Z4163,Z947,Z947⟩,Z1786,Z2678,Z3716⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3929,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1213,Z2063,(R Z2907 u118 118)⟩,⟨⟨Z527,Z4019,Z527,Z527⟩,(R (R Z1451 u25 25) u61 61),(R u125 Z2305 125),Z3274⟩,⟨⟨Z755,Z4105,Z755,Z755⟩,Z1615,Z2476,Z3443⟩,⟨Z993,Z1839,(R u54 Z2710 54),Z3762⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3949,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2194 u41 41) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z578,Z4038,Z578,Z578⟩,(R u90 Z1518 90),(R u106 Z2368 106),Z3297⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4131,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1639,(R (R Z2618 u49 49) u59 59),Z3572⟩,⟨(R Z1054 u69 69),Z1905,(R u54 Z2770 54),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3896,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2838⟩,⟨⟨(R u90 Z459 90),Z3971,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1392,Z2242,(R u125 Z3194 125)⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1549,Z2401,Z3327⟩,⟨⟨Z916,(R Z4151 u114 114),Z916,Z916⟩,Z1751,Z2656,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1181,Z2028,Z2859⟩,⟨⟨Z504,Z4003,Z504,Z504⟩,(R u90 Z1414 90),(R u106 Z2265 106),(R u125 Z3253 125)⟩,⟨⟨(R u71 Z726 71),Z4092,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1584,Z2434,Z3385⟩,⟨⟨Z973,Z4167,Z973,Z973⟩,Z1799,Z2682,Z3722⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3933,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u90 Z1307 90),(R u106 Z2161 106),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z548,Z4024,Z548,Z548⟩,Z1481,Z2332,Z3278⟩,⟨⟨Z781,Z4109,Z781,Z781⟩,Z1619,Z2483,Z3486⟩,⟨Z1001,Z1850,(R u54 Z2755 54),Z3789⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3953,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1353,Z2205,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z593,Z4042,Z593,Z593⟩,Z1523,(R u106 Z2374 106),Z3304⟩,⟨⟨Z858,Z4135,Z858,Z858⟩,(R (R Z1661 u41 41) u49 49),Z2627,Z3578⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u6 Z1918 6),Z2807,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1097 70),(R u70 Z1946 70),Z2814⟩,⟨⟨(R u1 Z379 1),Z3960,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1371 u89 89) u123 123),(R Z2221 u123 123),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R Z627 u69 69),Z4047,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1535,Z2385,Z3309⟩,⟨⟨(R Z894 u114 114),(R Z4140 u114 114),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1693,(R Z2645 u123 123),Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2844⟩,⟨⟨Z475,Z3976,Z475,Z475⟩,(R u90 Z1403 90),(R u106 Z2253 106),Z3231⟩,⟨⟨(R u70 Z679 70),Z4080,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1565,Z2415,Z3339⟩,⟨⟨Z931,Z4156,Z931,Z931⟩,Z1769,Z2661,Z3656⟩⟩,⟨⟨⟨Z189,Z3922,Z189,Z189⟩,Z1198,Z2045,Z2891⟩,⟨⟨Z513,Z4009,Z513,Z513⟩,Z1419,Z2276,Z3267⟩,⟨⟨Z735,Z4097,Z735,Z735⟩,Z1607,Z2460,Z3415⟩,⟨Z978,Z1825,Z2693,Z3746⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3938,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u106 Z2169 106) u122 122),(R Z3077 u59 59)⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,(R Z1506 u26 26),(R Z2355 u42 42),Z3283⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,Z1627,(R u58 (R u54 Z2552 54) 58),Z3512⟩,⟨Z1019,Z1869,(R u54 Z2760 54),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),(R u7 Z1965 7),Z2820⟩,⟨⟨(R u65 Z405 65),Z3964,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1375,Z2229,(R u125 Z3155 125)⟩,⟨⟨(R u6 Z635 6),Z4067,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1539,Z2390,Z3315⟩,⟨⟨Z902,Z4144,Z902,Z902⟩,(R u106 Z1721 106),Z2649,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1163,(R u71 Z2004 71),Z2850⟩,⟨⟨Z481,Z3980,Z481,Z481⟩,Z1407,Z2257,(R Z3235 u61 61)⟩,⟨⟨(R u7 Z700 7),Z4084,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1572,Z2425,Z3373⟩,⟨⟨Z939,Z4160,Z939,Z939⟩,Z1780,Z2665,Z3689⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3926 u114 114),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1207,Z2059,Z2903⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1428,(R (R Z2299 u41 41) u61 61),Z3271⟩,⟨⟨Z749,Z4101,Z749,Z749⟩,Z1612,Z2466,Z3436⟩,⟨Z984,Z1831,Z2700,Z3759⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3944,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1330,(R (R Z2191 u41 41) u59 59),Z3098⟩,⟨⟨Z574,Z4034,Z574,Z574⟩,(R u90 Z1512 90),(R u106 Z2362 106),Z3294⟩,⟨⟨(R u65 Z821 65),Z4128,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1636,Z2594,Z3545⟩,⟨Z1037,Z1890,(R u54 Z2766 54),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1132,(R u7 Z1973 7),Z2833⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3968,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,Z1383,Z2233,(R u58 (R u54 Z3176 54) 58)⟩,⟨⟨(R u6 Z650 6),Z4071,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1544,Z2396,Z3320⟩,⟨⟨Z909,(R Z4148 u114 114),Z909,Z909⟩,Z1746,Z2653,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3912,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1174,Z2019,Z2856⟩,⟨⟨Z493,Z4000,Z493,Z493⟩,Z1411,(R u106 Z2262 106),(R u125 Z3241 125)⟩,⟨⟨(R u71 Z720 71),Z4088,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1581,Z2431,Z3380⟩,⟨⟨Z950,Z4164,Z950,Z950⟩,Z1789,Z2679,Z3718⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3930,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1214,(R u106 Z2154 106),(R Z2908 u118 118)⟩,⟨⟨Z533,Z4020,Z533,Z533⟩,(R Z1452 u61 61),(R Z2324 u105 105),Z3275⟩,⟨⟨Z758,(R Z4106 u114 114),Z758,Z758⟩,Z1616,Z2477,Z3467⟩,⟨Z995,Z1841,(R (R Z2726 u49 49) u61 61),Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3950,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1346 u25 25) u59 59),(R Z2195 u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z579,Z4039,Z579,Z579⟩,(R u90 Z1519 90),Z2369,Z3301⟩,⟨⟨Z845,Z4132,Z845,Z845⟩,Z1640,(R Z2619 u59 59),Z3574⟩,⟨(R Z1056 u69 69),(R u6 Z1909 6),(R u54 Z2771 54),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),(R u71 Z1991 71),Z2839⟩,⟨⟨(R u106 Z460 106),Z3972,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1393,Z2243,Z3200⟩,⟨⟨(R u70 Z670 70),Z4075,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,Z2409,Z3328⟩,⟨⟨Z924,(R Z4152 u114 114),Z924,Z924⟩,Z1754,Z2657,Z3645⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,Z1184,Z2033,(R u54 Z2875 54)⟩,⟨⟨Z506,Z4005,Z506,Z506⟩,(R u90 Z1415 90),Z2266,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z727 71),Z4093,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1586,Z2435,Z3388⟩,⟨Z974,Z1821,Z2683,Z3724⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3934,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u90 Z1309 90),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z550,(R Z4025 u114 114),Z550,Z550⟩,Z1483,Z2333,Z3279⟩,⟨⟨Z784,Z4110,Z784,Z784⟩,Z1620,Z2484,Z3501⟩,⟨Z1002,Z1851,(R u54 Z2756 54),Z3791⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3954,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1354,Z2214,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z596,Z4043,Z596,Z596⟩,(R u90 Z1525 90),Z2379,Z3305⟩,⟨⟨Z872,Z4136,Z872,Z872⟩,(R u65 Z1670 65),Z2630,Z3579⟩,⟨(R u70 Z1086 70),(R u54 (R u6 Z1921 6) 54),Z2808,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176965 ok2176965)
