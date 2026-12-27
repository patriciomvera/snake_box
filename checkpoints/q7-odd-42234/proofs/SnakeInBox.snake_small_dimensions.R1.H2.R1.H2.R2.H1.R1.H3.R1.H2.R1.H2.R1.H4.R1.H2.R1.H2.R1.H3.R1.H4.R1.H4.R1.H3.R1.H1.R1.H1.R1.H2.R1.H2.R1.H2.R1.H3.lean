import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2464279 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033171985) (lf 286739) (lf 286739)) (lf 7449485359) (lf 6107586627) (lf 1085498367919587504)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (lf 8120705081) (lf 69825498701911) (lf 3416479)) (node (node (lf 12684861589) (lf 138555109113976) (lf 12684861589) (lf 12684861589)) (lf 9298023808193998979228) (lf 15638257831) (lf 3227975)) (node (lf 3154452519) (lf 963883583311200390) (lf 110016824881924623630434348) (lf 12885991488))) (node (node (node (lf 1613957) (lf 10201137176) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 6510272537) (lf 8121032761)) (node (node (lf 2080579607) (lf 15435874376) (lf 2080579607) (lf 2080579607)) (lf 136902151184553) (lf 122610245099727) (lf 3326223)) (node (lf 12819095703) (lf 106115691405471) (lf 66527500738633) (lf 3514795)) (node (lf 89464347826477860678582280) (lf 129207314784459) (lf 139104127590573) (lf 16912449541))) (node (node (node (lf 630801) (lf 119858042454056) (lf 630801) (lf 630801)) (lf 3959857203) (lf 12765570287405265141786) (lf 17114718399)) (node (node (lf 828746454143238280) (lf 125358956118106) (lf 828746454143238280) (lf 828746454143238280)) (lf 104466222637210) (lf 1013431976714698912) (lf 3195179)) (node (lf 1335331) (lf 106115691389105) (lf 1080992019110461608) (lf 3457387)) (node (lf 129204361732267) (lf 15906480331) (lf 69826438324271) (lf 1105992))) (node (node (node (lf 1433759) (lf 126455917625396) (lf 1433759) (lf 1433759)) (lf 846777897163456660) (lf 123709890977949) (lf 8389533793)) (node (node (lf 120409073901723) (lf 131956697071716) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 13134550210374361710628) (lf 3522871)) (node (lf 99517145063587) (lf 1613893) (lf 130857723322538) (lf 3391869)) (node (lf 7315234853) (lf 13893198023) (lf 9372026984762366017742) (lf 16912449543)))) (node (node (node (node (lf 1597575) (lf 15704342545) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 14765555860) (lf 811091)) (node (node (lf 10182728842672787832836) (lf 123158187999296) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737953542185) (lf 69825364451407) (lf 3383707)) (node (lf 1302559) (lf 35738356244511) (lf 66527500755045) (lf 3162443)) (node (lf 6912598055) (lf 4899528713) (lf 132507057873069) (lf 15033171973))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 91882494649641645491191824) (lf 8120967241) (lf 8389501021)) (node (node (lf 84023517438318590189256710) (lf 16912449608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116998273120764072) (lf 140202699612319) (lf 3211543)) (node (lf 87046200935750735069642768) (lf 140200551866543) (lf 66527500509225) (lf 3457381)) (node (lf 128105521160357) (lf 129207314768067) (lf 9298226494919463764140) (lf 139271))) (node (node (node (lf 1679533) (lf 128654135607336) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 999920078253801626) (lf 8523849841)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 7181475939) (lf 3522861)) (node (lf 6644129827) (lf 106115557105825) (lf 1925227) (lf 3482023)) (node (lf 102816082649251) (lf 14832738501) (lf 140203907735787) (lf 15033171975))) (node (node (node (lf 139273) (lf 138550545711156) (lf 139273) (lf 139273)) (lf 1396149973103820838) (lf 139103053766861) (lf 8121098305)) (node (node (lf 1286173) (lf 128658296356966) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 129757943210180) (lf 3506491)) (node (lf 99517413531813) (lf 13758931139) (lf 1941613) (lf 3359103)) (node (lf 11611234469) (lf 16040845519) (lf 9372022478413690945710) (lf 10200743953)))) (node (node (node (node (lf 873787397950718084) (lf 16912449553) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 14765555860) (lf 2089209)) (node (node (lf 10537312403) (lf 131954281152576) (lf 10537312403) (lf 10537312403)) (lf 35737953443865) (lf 123710025195727) (lf 3244301)) (node (lf 6375858207) (lf 4228341791) (lf 62129454243913) (lf 3490135)) (node (lf 127005338427555) (lf 50033081294923) (lf 139104127639757) (lf 15435874309))) (node (node (node (lf 1630343) (lf 136349643374616) (lf 1630343) (lf 1630343)) (lf 132503030849705) (lf 1794139) (lf 16980476092)) (node (node (lf 711652314142883974) (lf 125358687682646) (lf 711652314142883974) (lf 711652314142883974)) (lf 94902964506261946789871642) (lf 1843297) (lf 3178785)) (node (lf 123708011454623) (lf 1144019321196232862) (lf 136905372803303) (lf 3424615)) (node (lf 1400875) (lf 5167996997) (lf 69826572574827) (lf 11275395112))) (node (node (node (lf 647185) (lf 139649252048936) (lf 647185) (lf 647185)) (lf 11363464594523139899412) (lf 1810525) (lf 8523817057)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860085) (lf 6913024067) (lf 3391797)) (node (lf 93469629776035) (lf 869299194036617376) (lf 59930565173291) (lf 3473779)) (node (lf 837765199746654370) (lf 1695823) (lf 132507192058063) (lf 15435874311))) (node (node (node (lf 1319057) (lf 117660227125306) (lf 1319057) (lf 1319057)) (lf 1396149972701069334) (lf 15101304989) (lf 3162371)) (node (node (lf 6241361941) (lf 139653412798566) (lf 6241361941) (lf 6241361941)) (lf 139101174472885) (lf 129757741613220) (lf 3244351)) (node (lf 6641602578041397330052) (lf 1026932878448541828) (lf 59930565189709) (lf 3473791)) (node (lf 12685025453) (lf 132505178595533) (lf 132507192107185) (lf 12080783412)))) (node (node (node (node (lf 565253) (lf 92369177608216) (lf 565253) (lf 565253)) (lf 12819226795) (lf 12617996332616565440534) (lf 2089175)) (node (node (lf 12147990677) (lf 14362001480) (lf 12147990677) (lf 12147990677)) (lf 101716973658265) (lf 140202833862871) (lf 3162383)) (node (lf 14966595743) (lf 8523341871) (lf 57731273269289) (lf 3440987)) (node (lf 1035923583015338118) (lf 12175256455500821782594) (lf 132507057823917) (lf 16107044869))) (node (node (node (lf 684626317392527492) (lf 102265856147496) (lf 684626317392527492) (lf 684626317392527492)) (lf 132504104607913) (lf 12765570287955625001034) (lf 2089087)) (node (node (lf 88520954929301) (lf 136353804124246) (lf 88520954929301) (lf 88520954929301)) (lf 105016045559963) (lf 123709890896033) (lf 3408169)) (node (lf 123708011454617) (lf 96716463925156082222497824) (lf 132506789388457) (lf 3178857)) (node (lf 10994520702001000833058) (lf 7315497029) (lf 69826438324327) (lf 12483354682))) (node (node (node (lf 1695889) (lf 117659824472116) (lf 1695889) (lf 1695889)) (lf 103366442524836) (lf 68725718605853) (lf 8523620417)) (node (node (lf 120407060603027) (lf 138553498501216) (lf 120407060603027) (lf 120407060603027)) (lf 95509714830349899919622172) (lf 1876069) (lf 3359031)) (node (lf 29140078370853) (lf 6644392003) (lf 13355929156955920744490) (lf 3449251)) (node (lf 3020251173) (lf 14027448523) (lf 131407411994831) (lf 16107044871))) (node (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 3825639449) (lf 16980353181) (lf 3227907)) (node (node (lf 14832345243) (lf 139653681234026) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 13208337187768711561254) (lf 3547567)) (node (lf 8412526040113757855876) (lf 56630687899719) (lf 68727060930637) (lf 10201636888)) (node (lf 15906349229) (lf 1080978823360118928) (lf 132507057856721) (lf 1187912))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033573472) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154468903) (lf 6107586579) (lf 1085498367919390896)) (node (node (lf 29138736029715) (lf 12885491776) (lf 29138736029715) (lf 29138736029715)) (lf 3825541145) (lf 52232909938767) (lf 3449251)) (node (node (lf 14832345237) (lf 139654620758136) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 1071984270166769830) (lf 3375433)) (node (lf 56628003282983) (lf 1035941177349128326) (lf 132507057873125) (lf 1089608))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 8120885321) (lf 16712016057)) (node (node (lf 5838675991) (lf 15704342600) (lf 5838675991) (lf 5838675991)) (lf 136902151184537) (lf 140202699612375) (lf 3178773)) (node (lf 14966579351) (lf 140200686117051) (lf 66527500738601) (lf 3375461)) (node (lf 89464347826477860678565896) (lf 120410416439491) (lf 9298240007368016167116) (lf 16912523388))) (node (node (node (lf 9887797121271134814212) (lf 123156577386536) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3557187619) (lf 122610379350219) (lf 17114587327)) (node (node (lf 828750302635278472) (lf 126458467762266) (lf 828750302635278472) (lf 828750302635278472)) (lf 103366643761306) (lf 123709957996704) (lf 3244331)) (node (lf 2885984291) (lf 106115691389089) (lf 1117020816129425576) (lf 3178861)) (node (lf 102815948431523) (lf 14027432133) (lf 69826438291535) (lf 14362001415))) (node (node (node (lf 1695903) (lf 128654940913716) (lf 1695903) (lf 1695903)) (lf 3825623063) (lf 14832853197) (lf 8389533761)) (node (node (lf 120409073868947) (lf 136354743648356) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 13134568226422339960868) (lf 3359035)) (node (lf 125905424130211) (lf 55530236715075) (lf 1071986469458493610) (lf 3416479)) (node (lf 7315365933) (lf 14966972619) (lf 9372026984762366017710) (lf 16912539772)))) (node (node (node (node (lf 1335443) (lf 16107044881) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 1802388) (lf 811059)) (node (node (lf 99516071190675) (lf 125357211287616) (lf 99516071190675) (lf 99516071190675)) (lf 31339638497305) (lf 69825364451359) (lf 3178761)) (node (lf 2214846487) (lf 69823350956091) (lf 57731273498697) (lf 3359055)) (node (lf 96218610196643) (lf 4899512329) (lf 139104127639781) (lf 15033475168))) (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 106114751783085) (lf 6510157849) (lf 8389500989)) (node (node (lf 87421443301523) (lf 17046683720) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424494424216) (lf 9371954918371161129118) (lf 3227927)) (node (lf 123705863954589) (lf 140200551866527) (lf 108807751488355205487591464) (lf 3539301)) (node (lf 6789194545579406164104) (lf 981897982156300482) (lf 9298240007367613317292) (lf 10200743943))) (node (node (node (lf 918828892453732484) (lf 131952670539816) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464596172608782372) (lf 122060556427418) (lf 8523849825)) (node (node (lf 50031738724379) (lf 138553095848026) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 6778806339) (lf 3178801)) (node (lf 11208532131) (lf 869299194305118384) (lf 61030211084363) (lf 3359091)) (node (lf 129204361715875) (lf 15906480325) (lf 132507192090831) (lf 15033491552))) (node (node (node (lf 270353) (lf 139650057355316) (lf 270353) (lf 270353)) (lf 1396149973103820822) (lf 139103053766813) (lf 8120967233)) (node (node (lf 2214830107) (lf 131956831289446) (lf 2214830107) (lf 2214830107)) (lf 139100906021021) (lf 129757943210148) (lf 3522875)) (node (lf 125905692598437) (lf 125907840311491) (lf 62129722712165) (lf 3383707)) (node (lf 12684992683) (lf 8781650092566125297862) (lf 1974385) (lf 10201735192)))) (node (node (node (node (lf 73733) (lf 16912621692) (lf 73733) (lf 73733)) (lf 12819243183) (lf 1761367) (lf 2040039)) (node (node (lf 12147925139) (lf 136352327729216) (lf 12147925139) (lf 12147925139)) (lf 106115288703145) (lf 140202833862875) (lf 3260685)) (node (lf 10805829787) (lf 8523341883) (lf 62129454243881) (lf 3539287)) (node (lf 783718705347707014) (lf 58829979623499) (lf 139104127639725) (lf 15436128358))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 51133398278219) (lf 16980345020)) (node (node (lf 963857191810515078) (lf 126458199326806) (lf 963857191810515078) (lf 963857191810515078)) (lf 11584834534455804051498) (lf 794717) (lf 3178789)) (node (lf 106113677893785) (lf 1581121) (lf 132506789404841) (lf 3457383)) (node (lf 58827831877675) (lf 7315497035) (lf 69826572574823) (lf 12080021511))) (node (node (node (lf 385055) (lf 102266661453876) (lf 385055) (lf 385055)) (lf 103916265447573) (lf 68725987057755) (lf 8523817025)) (node (node (lf 102815008792731) (lf 128657893703776) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860077) (lf 6913024035) (lf 3424565)) (node (lf 1351717) (lf 869298094524989600) (lf 58830516477995) (lf 3506547)) (node (lf 1053937981860438178) (lf 6375989323) (lf 132507192058031) (lf 15436144742))) (node (node (node (lf 1450129) (lf 119859250413626) (lf 1450129) (lf 1450129)) (lf 1515577) (lf 139103322218701) (lf 3187075)) (node (node (lf 10805813403) (lf 131957099724906) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 1892455) (lf 3277119)) (node (lf 8412490009117514285188) (lf 1630279) (lf 68726792478797) (lf 3178881)) (node (lf 15906250925) (lf 132506252353743) (lf 132507192074449) (lf 12482723857)))) (node (node (node (node (lf 1122437) (lf 98966247473176) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 122060220711062) (lf 1892567)) (node (node (lf 6641530511650192507012) (lf 14630469704) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614280873) (lf 123710025162911) (lf 3211535)) (node (lf 10671579287) (lf 8523341855) (lf 66528037642341) (lf 3490139)) (node (lf 1384489) (lf 120410416455883) (lf 139104396091597) (lf 16107217008))) (node (node (node (lf 756683911430455428) (lf 105564391079976) (lf 756683911430455428) (lf 756683911430455428)) (lf 7084346957107568115856) (lf 12765570287955625000986) (lf 8523735103)) (node (node (lf 101715631349909) (lf 138552827412566) (lf 101715631349909) (lf 101715631349909)) (lf 103916399583387) (lf 123709958095056) (lf 3457321)) (node (lf 7084274890716363292816) (lf 106115691421881) (lf 136904835899561) (lf 3359083)) (node (lf 10994736874783114616866) (lf 14027432139) (lf 61030076833871) (lf 12885426183))) (node (node (node (lf 1302663) (lf 119858847760436) (lf 1302663) (lf 1302663)) (lf 103366442524820) (lf 15101305051) (lf 8389599345)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 59930162520101) (lf 3408183)) (node (lf 55528894308389) (lf 13356277955) (lf 130307900137643) (lf 3187075)) (node (lf 7315234859) (lf 14027448519) (lf 131407411994799) (lf 16107233392))) (node (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 8120639541) (lf 1826911) (lf 3260675)) (node (node (lf 10805813397) (lf 136355548954736) (lf 10805813397) (lf 10805813397)) (lf 7084401006900703232156) (lf 13208364209916567142438) (lf 3178821)) (node (lf 1368103) (lf 56630687883331) (lf 68726792429645) (lf 11275378728)) (node (lf 8707709976289488486564) (lf 6107619411) (lf 132507057660081) (lf 14362001425))))) (node (node (node (node (node (lf 1204359) (lf 15301640209) (lf 1204359) (lf 1204359)) (lf 4228243499) (lf 14832672917) (lf 1085498367650955440)) (node (node (lf 29139004465171) (lf 117660629778496) (lf 29139004465171) (lf 29139004465171)) (lf 8120639529) (lf 69825364451415) (lf 3482023)) (node (node (lf 14832607389) (lf 139654889193596) (lf 14832607389) (lf 14832607389)) (lf 4362592315) (lf 1908841) (lf 3408201)) (node (lf 6912548903) (lf 4899528773) (lf 139104396091627) (lf 14362001413))) (node (node (node (lf 188423) (lf 119856968712216) (lf 188423) (lf 188423)) (lf 1450033) (lf 5839069209) (lf 16712007864)) (node (node (lf 5838659603) (lf 16107044936) (lf 5838659603) (lf 5838659603)) (lf 136901614182553) (lf 122610245099679) (lf 3227925)) (node (lf 14966841503) (lf 140200686117039) (lf 57731139051561) (lf 3391845)) (node (lf 128104984289447) (lf 129206509461699) (lf 9298240007368016167084) (lf 17046683653))) (node (node (node (lf 1417373) (lf 125355600674856) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 122610245001371) (lf 140203706269886)) (node (node (lf 828750302635262088) (lf 128657491050586) (lf 828750302635262088) (lf 828750302635262088)) (lf 104466155389082) (lf 123709823778976) (lf 3309867)) (node (lf 6644080675) (lf 106115691323553) (lf 1117024664621465768) (lf 3342701)) (node (lf 129204227498147) (lf 14832771277) (lf 69826438291503) (lf 14362402902))) (node (node (node (lf 1695919) (lf 131953475846196) (lf 1695919) (lf 1695919)) (lf 3825524759) (lf 16980353243) (lf 8389402689)) (node (node (lf 837756402579759250) (lf 138553766936676) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 130307766132933) (lf 3391803)) (node (lf 125905692565667) (lf 55530505183301) (lf 129758144315562) (lf 3441021)) (node (lf 90673421238059478307651620) (lf 16040714443) (lf 8855513644349823500462) (lf 17046683655)))) (node (node (node (node (lf 1597587) (lf 16643981329) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 1605780) (lf 679987)) (node (node (lf 10268876947) (lf 126456722931776) (lf 10268876947) (lf 10268876947)) (lf 66524279119913) (lf 105784551419033653416149022) (lf 3178765)) (node (lf 6375596059) (lf 8523358271) (lf 57731273498665) (lf 3408215)) (node (lf 127004935774371) (lf 99135754491495030974873608) (lf 130307900350669) (lf 15301640197))) (node (node (node (lf 1237127) (lf 128653061865496) (lf 1237127) (lf 1237127)) (lf 132503030849709) (lf 8120967193) (lf 1711436585126035516)) (node (node (lf 118207768879251) (lf 119861129461846) (lf 118207768879251) (lf 118207768879251)) (lf 1116998273120665752) (lf 9371954918370892693662) (lf 3162395)) (node (lf 106113677910169) (lf 864796144299262110) (lf 132506789404901) (lf 3359079)) (node (lf 8560118009301034123428) (lf 1053955576194228418) (lf 1957999) (lf 10201653272))) (node (node (node (lf 253969) (lf 136350717116456) (lf 253969) (lf 253969)) (lf 11363464596172608782356) (lf 120960977551514) (lf 8523849793)) (node (node (lf 50031738740763) (lf 139652607492186) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 6778806307) (lf 3211569)) (node (lf 11476967587) (lf 869299194305118368) (lf 61030211084331) (lf 3391859)) (node (lf 129205167055019) (lf 15906611405) (lf 132507192090799) (lf 15301640199))) (node (node (node (lf 401425) (lf 105565599039546) (lf 401425) (lf 401425)) (lf 1396146674166186006) (lf 15101305037) (lf 7584096321)) (node (node (lf 1946378261) (lf 136354877866086) (lf 1946378261) (lf 1946378261)) (lf 106115557138605) (lf 1062977070777794724) (lf 3178813)) (node (lf 125906229469349) (lf 15369543875) (lf 68727060930667) (lf 3408255)) (node (lf 15906218155) (lf 1712209) (lf 132507192107241) (lf 11274616849)))) (node (node (node (node (lf 172037) (lf 17046683665) (lf 172037) (lf 172037)) (lf 16040468655) (lf 5839052823) (lf 2040023)) (node (node (lf 10537345173) (lf 138551351017536) (lf 10537345173) (lf 10537345173)) (lf 106115288703129) (lf 123710025195679) (lf 3293453)) (node (lf 10805829783) (lf 69823216705583) (lf 66527500755017) (lf 3359067)) (node (lf 1035920284480454790) (lf 58829979639883) (lf 139104396091621) (lf 15704342533))) (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 51133398278171) (lf 139104060407996)) (node (node (lf 1253401) (lf 128657222615126) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 123710025212113) (lf 3227941)) (node (lf 123705863938201) (lf 35738356260913) (lf 136904835915945) (lf 3506535)) (node (lf 58827831894059) (lf 7315529805) (lf 62129856897103) (lf 12080701492))) (node (node (node (lf 9961593105864873607174) (lf 105565196386356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716973625493) (lf 53332555816989) (lf 8523751521)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 7181459523) (lf 3473717)) (node (lf 29139809902627) (lf 1597507) (lf 13355938164705535475786) (lf 3539315)) (node (lf 1417261) (lf 7449731143) (lf 140203907735759) (lf 15704342535))) (node (node (node (lf 1712273) (lf 123157785346106) (lf 1712273) (lf 1712273)) (lf 4362543157) (lf 139103322218653) (lf 3195139)) (node (node (lf 10537361557) (lf 136355146301546) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 13208364209916567371846) (lf 3350935)) (node (lf 8412526037914533249156) (lf 56629748359235) (lf 68726792478765) (lf 3244417)) (node (lf 12684992677) (lf 132506252353741) (lf 132507192074417) (lf 12885426193)))) (node (node (node (node (lf 1220741) (lf 102264782405656) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 6510272585) (lf 139654621610198)) (node (node (lf 1237015) (lf 15033172040) (lf 1237015) (lf 1237015)) (lf 136901614280857) (lf 140202833862863) (lf 3244303)) (node (lf 12819095707) (lf 96114251527134608856825886) (lf 62129454227529) (lf 3318163)) (node (lf 89464347826477860678582308) (lf 129206509478091) (lf 139104396091565) (lf 16643981317))) (node (node (node (lf 237585) (lf 11274879016) (lf 237585) (lf 237585)) (lf 8855234388183685070992) (lf 12765570287955624935450) (lf 8523604031)) (node (node (lf 720660063086346376) (lf 139652339056726) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911211163) (lf 1013431976714698912) (lf 3522857)) (node (lf 8264866511433774596240) (lf 106115691421873) (lf 136905372803241) (lf 3391851)) (node (lf 96218878664867) (lf 13758980293) (lf 61030076833839) (lf 12886007872))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 101167217803412) (lf 123709890977997) (lf 8389599329)) (node (node (lf 102815008776339) (lf 126459138850916) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 13134568226422340206660) (lf 3424567)) (node (lf 55528894341157) (lf 13624713411) (lf 131407411765419) (lf 3219847)) (node (lf 4094042157) (lf 14966989007) (lf 140203773485263) (lf 16643981319))) (node (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 4362543145) (lf 53332690034775) (lf 3293443)) (node (node (lf 12684894365) (lf 138554572243056) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401632412) (lf 13208364209366475784230) (lf 3195205)) (node (lf 2751782947) (lf 56630687948871) (lf 68726792429613) (lf 12080685108)) (node (lf 1433647) (lf 5839151171) (lf 132506789224625) (lf 14362484822))))) (node (node (node (node (node (lf 1335431) (lf 15435874321) (lf 1335431) (lf 1335431)) (lf 7449468971) (lf 1802436) (lf 1085497268139327664)) (node (node (lf 29139004497941) (lf 119859653066816) (lf 29139004497941) (lf 29139004497941)) (lf 8120639513) (lf 52232909938719) (lf 3547567)) (node (lf 8117414157133615939732) (lf 35738356244527) (lf 62129454243941) (lf 3457353)) (node (lf 6912532515) (lf 40136939708425) (lf 132507057873101) (lf 14362386518))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 8120885273) (lf 2072701)) (node (node (lf 5838725143) (lf 16643981384) (lf 5838725143) (lf 5838725143)) (lf 864792845361676440) (lf 140202699612367) (lf 3277077)) (node (lf 1318945) (lf 140200686117023) (lf 62129453998121) (lf 3424613)) (node (lf 128104984289445) (lf 129207314800843) (lf 8855504637150434525356) (lf 17046741118))) (node (node (node (lf 1679517) (lf 126455112319016) (lf 1679517) (lf 1679517)) (lf 483379) (lf 122060556427466) (lf 8523849849)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 6913040483) (lf 3326251)) (node (lf 2886000675) (lf 106115557171361) (lf 1117024664621449384) (lf 3285391)) (node (lf 129205167038635) (lf 15906513101) (lf 132507192090855) (lf 14630469639))) (node (node (node (lf 927837191354318982) (lf 136351522422836) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228276247) (lf 14832853149) (lf 8121098337)) (node (node (lf 981871590655615122) (lf 139653278580836) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 128108474179749) (lf 3440955)) (node (lf 125906229436579) (lf 11953832472922519257092) (lf 130857655943338) (lf 3473789)) (node (lf 11879686315) (lf 16040714439) (lf 9372026984762097385646) (lf 17046757502)))) (node (node (node (node (lf 1597603) (lf 16644186232) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 14765555860) (lf 203416228479026)) (node (node (lf 99516339626131) (lf 128655746220096) (lf 99516339626131) (lf 99516339626131)) (lf 66524279119897) (lf 123710025195735) (lf 3195149)) (node (lf 4228112407) (lf 4228341807) (lf 66528037642343) (lf 3473751)) (node (lf 127005338443943) (lf 1663051) (lf 130307900350637) (lf 15301910628))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 106114751783081) (lf 8120770585) (lf 16980476124)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 9371950412022486253726) (lf 3277083)) (node (lf 123705863954585) (lf 1144019871287591070) (lf 136904835916005) (lf 3408231)) (node (lf 8560081976655523119240) (lf 1679437) (lf 62129856929895) (lf 11274616839))) (node (node (node (lf 385041) (lf 138549740404776) (lf 385041) (lf 385041)) (lf 11363446580124630417428) (lf 122060489179290) (lf 8523817073)) (node (node (lf 50031738707987) (lf 125359358771296) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 7181492323) (lf 3375413)) (node (lf 11476983971) (lf 869299194305052832) (lf 59930565173323) (lf 3424627)) (node (lf 129205167022243) (lf 8707854109071898132676) (lf 140203907735783) (lf 15301927012))) (node (node (node (lf 1187977) (lf 12482838586) (lf 1187977) (lf 1187977)) (lf 1396149973103722518) (lf 16980386013) (lf 14167666968140198969408)) (node (node (lf 4093878293) (lf 138553901154406) (lf 4093878293) (lf 4093878293)) (lf 106115557138589) (lf 127558718357668) (lf 3277117)) (node (lf 125906229502117) (lf 15369609413) (lf 68726792478821) (lf 3441023)) (node (lf 11879686309) (lf 123709085573325) (lf 132507192107217) (lf 12080021521)))) (node (node (node (node (lf 303109) (lf 17046839422) (lf 303109) (lf 303109)) (lf 11745452199) (lf 52232641470535) (lf 2089191)) (node (node (lf 12147957909) (lf 139650862661696) (lf 12147957909) (lf 12147957909)) (lf 136902151184565) (lf 123710025162959) (lf 3326221)) (node (lf 12819112095) (lf 69823216705567) (lf 66527500754985) (lf 3391835)) (node (lf 1035923583082487942) (lf 58829979607107) (lf 132507057823949) (lf 15704563818))) (node (node (node (lf 79791760533807327459983364) (lf 98967321215016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132504104607917) (lf 52232909905995) (lf 139104060407996)) (node (node (lf 13745439023113) (lf 131955757547606) (lf 13745439023113) (lf 13745439023113)) (lf 11584825526706189451290) (lf 123710025113761) (lf 3375401)) (node (lf 123708011454621) (lf 4362592305) (lf 136905372803301) (lf 3539303)) (node (lf 58827831861283) (lf 6241755205) (lf 62129856897071) (lf 12482723847))) (node (node (node (lf 1302673) (lf 12080185396) (lf 1302673) (lf 1302673)) (lf 103915996881045) (lf 68725718605901) (lf 8523751489)) (node (node (lf 102814874558611) (lf 136354475212896) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 7181459491) (lf 3522869)) (node (lf 55528894275619) (lf 5033730115) (lf 13355938164705535475754) (lf 3252619)) (node (lf 3288703019) (lf 100949364644900102929465414) (lf 140203907735727) (lf 15704580202))) (node (node (node (lf 1812111379) (lf 125356808634426) (lf 1812111379) (lf 1812111379)) (lf 3825639465) (lf 16980353229) (lf 3219847)) (node (node (lf 12684861595) (lf 138554169589866) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 13208364209916567371814) (lf 3408193)) (node (lf 8412526040113556504708) (lf 56630151028807) (lf 68727060930661) (lf 139269)) (node (lf 15906218149) (lf 1008921229322190992) (lf 132507191877809) (lf 589841)))) (node (node (node (node (lf 1351813) (lf 105563317338136) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 8120967255) (lf 2039929)) (node (node (lf 1677910035) (lf 15301640264) (lf 1677910035) (lf 1677910035)) (lf 106115288604825) (lf 140202833862815) (lf 3260687)) (node (lf 14966579355) (lf 106115691405487) (lf 62129454227497) (lf 3342687)) (node (lf 89464347826474012186542088) (lf 129206375243971) (lf 139104127590605) (lf 16644087928))) (node (node (node (lf 368657) (lf 117659019165736) (lf 368657) (lf 368657)) (lf 434227) (lf 12765561280206010400794) (lf 1720444884026638398)) (node (node (lf 828750302635278484) (lf 123159932829786) (lf 828750302635278484) (lf 828750302635278484)) (lf 104466222637226) (lf 123709958095008) (lf 3162411)) (node (lf 8265006124671624773776) (lf 106115691421857) (lf 1117024664621465828) (lf 3441003)) (node (lf 102816082665643) (lf 14832738507) (lf 69826438324303) (lf 589831))) (node (node (node (lf 1695879) (lf 125356405981236) (lf 1695879) (lf 1695879)) (lf 103366241058964) (lf 139103322218715) (lf 8389599297)) (node (node (lf 120407194820755) (lf 128658162139236) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187741) (lf 13134568226422340206628) (lf 3473719)) (node (lf 88255274378863047984037892) (lf 13624729795) (lf 130857723322570) (lf 3375485)) (node (lf 4094009381) (lf 16040730831) (lf 140203773485231) (lf 16644104312))) (node (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 4362543129) (lf 69825498701915) (lf 3350935)) (node (node (lf 14832378013) (lf 139654083887216) (lf 14832378013) (lf 14832378013)) (lf 9298010295745849426076) (lf 16040927463) (lf 3342661)) (node (lf 56627600613411) (lf 98530627489893313900199942) (lf 110016382146554406048989228) (lf 12483338298)) (node (lf 3288719403) (lf 5839151123) (lf 1085498367919587536) (lf 14630469649))))))
set_option maxRecDepth 524288 in
private def p2464279 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f400146798cf6000a338c679000516d62d985b487f3131c4f443f7804e24d21bfc0170ce10d9e2678968845314344e640a9804a02a2094c06d045101ae035812881130054044415f802e057a01bc02906fd006600c83668027004c01b4383852e1a821c0c03113010dc60188380847b00c41c1403b805600ea11dc07507ed026e03a83f8803b007404d407380e608f20cbc073047504ee038813a807300ac01c413d80e204f2058c02d0161064e017819682f300bc0c940b3805a02ca00fc01f02f104fe038813e832b00bc0ca4199805e0662010c02106e105de00f817682e7007c0b94175803e05d20b8c01f02e128260388a0893d70ef44f54671898e1344269800302be19c43ad86b2946b0e9c2234a338a7a18924b6c2e112da0d4a518c53b0c4928be09c84c4945b125c2614a2b82660d4a514c3e907ba1812513c60107be181a2ecc3a70bb2157a3a4c27912611d063a487408da71d64369473d8ec61cf2512c1bf0445288e08f82c094430fd4260496d8c6225b43194a1f8b0e16240254a1d8b2218c250dc1c7057d1a6634c805494330e742af4a1783da074a4eac37913a90836106820b04d1021e04382d7049903c6078824c8d2b010c38e8694942b18041e38604942704dc1a746758cea000a508c1cd057d1bf63ae86fc941f07a415f498f830e134c27b45b58b6a16dc02a898f063928360e782be94170b6c1a64a09822603cc09e46bd858a0afc07b89248b4b166435e45a38b4601242d24a07848e0c4c15a4a05808e01142d34a0388ca18cc500c44b088e07e407b83bf009527fe23c8477009527f62398475009527ee023804905f527e613e8247060a09a23a6c74d0c1d24e6267893893ef058c275496f805e25ba4fac01d004210324f9c15b129e27324f8c6110c3222e24f7c4c7099223a24f6c971033d1a663ad8698929f253c12549eb86ba0eb24f4c4f5132213724f3c01d020225e24f2c01d0042103a4f1c2410495278628384dc8e4f1d64393494582b625124efc4cf0b722722370c6f90dc127762d6856093b710a4401493d8ad6132426f469d8d3a0152409c52d09d112ae2b484ea80af12ac3fe8057101e108c3fc40578c22015a02cc60f033e24f43a540578956016402b84ad08b612ba255c619102e12ac4098647138d26d626389b493b3179c2af44ab80b2015c232846f0955275e2d789d5899e13d24e9c23f04952746063843a939f02044e742ad8552025c15649cf86c210324e6c15b1275272e2b484dc9393061427b49c78c2a203a340c1850c1e13dc340874c938b1dbc36ec7590db91cc63ac87309387117c31949c18b7213d24dfc37909f126f62dc84f686cb0d9426e49bb87fa19ca4dcc56f0c5926de182826a936b061427c46758eba19d2347c68f00a926ce11f826a9363021c126468d8d1a010a4d7c47b0c7d248618182be8ce719cc49049ad836606dc21d84390196033c1cb83931239256e4d589510b36256a4d5c6330c6211e44bc49a9898e132447685c711e925ee1fa897a92a30bd44a849a5934a269e239859f0c5d26964ae862f0c6211d44a849a3877e0eaa4cfc99d0b3e16844cf49a1933a16742cd899f8e76012c17a8632933b18bc31882f30e75266e4cd88a10a4a211a4cdc50b0a1a20f2495c11502420d3a39dc46b12551a261f283d90c0910de316875f0d121cec3a58555086e183a4ccc29f0272030a4cbc4970975255609c895492db03fc1e6896c8e0f1d24383499583ea012a3b4c6890ed218fa4c9c227034526463968722931f1a7c3a386f2931b05b429c84ea9317167417b863093130de427a49878526259238fc29312a91a8616d82588cff1c7c02a867f0d41261616882b493070fec23e843a93030d6c1c1497f85ce18d24bec2e10c651af62cb804a8d0f1a1c35e497b8b2e181a4bcc59b12d91a0e34186d292ef16cc4bac4c709e925ce26384f892e31c9435c496f843a019a376c6ed05b11b463b186d08e4b1d8c392496d8b3a012a4b5c6d90d6d25a62dc84fc8d5b1d6c356496785e218ca4b2c23906a1258e1f986028d770dbc02546858d0a1aea4b0c60f0d9e1dac3a5495f86d2101a4aec5a10095256e23b862e8ec31d8c3b049598db21b3a4abc72509ee1a06340872e92ab08e41a9495388b6112a36bc6870dad2546179804a929f1ca436a494d8ed61da24a5c37709e91b8e34486e29293162c31847018eae1c024a3c24105a2092a4a2c23f04ee061412784f912871b3c396c76b0e5924ee26384de8e130bb402543bf877e24ea37dc7090eb61bea4a0c4ef09d60f2c2cc804a927f13242b78554927b1dac35b493b878218ba49cc26909ee24de36f87338e921cca49ac1870312245648a80029267038c22547298d0a1ca2498c0a304d524be0c28268925b1a04368824c925711a4025492986520b12493c2eb0b2124962b0856703f20f04025469b8bbe1582347c69b0cef010c33b868e924716bc27b49218ce2000a48fc3a90ac9247600180430ce21d6c34646d98ed61b6248dc1ed057d16462c98591009524661d38917894e111a48ac0550cea1d7434d49138d360152341c6830ec924461ae855e921f024c206490d82c20972485c0970819242648388af08522262483c41f0846227228dc27b05022152287c50f11c623b428388fa8a1f146c46e850f11c1146e284851b11d5) (q (ReplayFast.packedGroup 6 0x255e0c2895695f3044c25e41478406051c0dc4a1785820b0c10c8a1695ef05b42754af58cfe116c54c844b0ef21132579c11902752bc61d88018958b2b1426e4aef9006001c002874e8163046c058420984d608241364aed8106091412646bb8816103408286ba8e1324d43844923899e248a575c007001200b2574c153128d265e1f9899695cf10bc21288b895cb109c44c4ae386c2101a570c36f10252b7e24288b095bb1a4c367824e95b70fd42624ad9846e180a56bc13906992b560a181d903752b4e0a2815e95a3051c0ce4acf8cfe2322566c0cf01960222565c139097d2b260fc82fa8cff116c205451f8a3e24f2246c67f09192b1e23a8632957b12fc26283dd013524f60ad893c93e727cc23a8abc958b1ca43484abb82b6067a4aec59f12b9068e0d1815b100901d6211889a80e303ec2624057957601c403a805709892b0e0408ac188de102a55fc42f105d2af64f98a1d05e627f255dc07100ea130a345c46f0c65004e34c868b00252ae62678714956f1dac4604ab5830a26d2559c4d302fe13da54eca9d0ac12ac61ae8aaf877a0082556ca99081d2a3e54788da94ff052453f4aab877a1132554c61b0f852a9e0408a9095372a6c2234aa58b0613a2551c1eb0ac12a763ae84ea88ab115454e4aa191ea13244714a9f862624c254ec0cb08752a6e08f844c953303d403e801c81e309040784a978b1618d2078c2cf01e126c612082cf13612a560d8856095270c5c18a89129483107442b47f1848e29021ddc3bb04751c763f880050012001c38e4a9188a2102a547c8ab0c2a107445e4a8d898e14342704a8b84f22062544c00700cd2a1e003874c950b18543fd4a83846e0d42540c5b911d929fe2a881ba94fb055448e4a7b86da101a53cc7330d2129de31986310b421cea53ac8d114e716e44694a718c2a22f2537c6930e46137a0d1c06900da068a100c20104160672536c615116d29ae0e2856094d304641a7402f801200140174a678b06298a532c58f09e1298e29684ea946f186c45d44e382b6138a501c24d0102102a500c633140218ba235c9f308d211ac51b49e587c627aa1dfc4650c6618bc0fc89e514062984080804b077e113403e87b894c311942054a5f851a0b3612082cc94bb100c33845818b02010c3a24807900e1f443474a5b82b6273e39286d109c2273c1274a5989aa295e200871494ab060c0bf891494a7240c46d8429115505c627784e903ee05c2166c2cd02b2092a4d1c58b134627fc3174a518806100406689149347168431881f503d613c42b0856506da0f944d14a4f802a005c1274a4d8dce1c644d682b29497236c45e841d11552926040840c948f162c275862f0c6207d44ff4a45862624ba521c2a30c492906189826a947f14dc275441f9206236c20f88bc920f241c48488b8920f28fc48388d6947f107c20e88a6901f0c5c18a868e8f3f1e7c4078a3911e928f6067891c94770c1444b4a3993e611e423b8a378b22254431849f38c5e18cc17a859093d3131c38a49cd850a09ec41b476b85921daa4dec9bd139a22fc24288ae939b11fc24088ac937b236c45e847d119926d61238268930307042b1497791ae114c4644969839e1af249ac09905de096a3f3c287050a20623f1c843085220f23efc8e70a4621423edc11902791f5e2d2804b06de13c23e9c21b043e05423e7ca1f0abd1f2e26789bc8f8b234c22988c48f6b1ed43e0c8f90ade239a3dec5af0aa91ee608f80e48f6b23e43d688e68f6327bc2b784dc8f5b132426e47978f2e23cc2b788e08f47239c42889b511e11e6e03084ac8857017c02d84ac80df01bc2158429085e209a215c89d085a2082037c8d7106210ac453403b80de00ea3cbc56d0aee237a3c9c09508151e3e05188248f17103408184068f0f079c2b047838e9e107c3aa478186ba0da43c0477b80161dea3c0c55f0ec616aa3bfc4f10ebb05343ae477d82b6251a3bdc09304ba096c0fa81728ef30ea41d084430042101a3b5c2410512056c12547638abe07b42b3475d83d205c23adc91106de0eac2af47598a1a27ca3abc50712ed00463cd80108eab1e1c3ac47538f021d5a3a8c7a30ea91d3e3c587528e9b1e7c3a8474b8f4e1d3a3a3c7970e991c863c1874a8e3b1df43a3471b8ef21c8238bc7930e391bd63c7871a80cf1dec38b402b8efe1bd200dc01b005500ee00d803a8073006c01c401380d2008c00940098012019a003c00700cd0016002806680231f6c00847598f8a00423abc7bd00211d563f180108ea71f2c00847518fbe00423a7c7e700211d363eb80108e971f0400847478f6a0042390c7ad00211c763e980108e371f3c00847178f62004237ac7b90021017602e801080b7016c008403180620042017c02f002100ae015801080bf017c008402d805a0042021c6f500851b1e37a86c680071c7400140558e8e015233dc7470cf519e63a386788ce31d5c33846b58eae1ad2355c7570d551a963ab86a48d831d7436046bf8eb61afa34bc7590d2d1c563b1874c8e231d8c38b46e58ec61b92349c76b0d250f5e3b583d68df31dac38a41e58df20792375c6f90dd51c2e390871a8d931c84388460f8eaa183a34fc7530c1d1a5e3a7860e8d271d2c30746918ea2183a1ebc70b07ad079636481e480ab1a7c02a40438d2e010a33ec691008519ee34980428007) (ReplayFast.packedGroup 6 0x2c2a1abc35715e1004e308801287c3076c53f435f87c20d7a0a6c14d165102c603f80b093b7015c003800500121c5a4e3c057000e0014004875292df015c4b7402f800e00ba401c24704d91fe618989b480af015c3fc47fd85aa09d44e94057938e1ff402b841d1005271e4ed89c696c7025c5b0c29904b9276e02b89da83bf077c0ee819c962b2c5439b4b5f829a05ca5aec1cf0ac12d6e11f826c96b30a541804749847e1d2200ec021001a00725abc4c709ed0d7e1af823c96ab1614317499385aa08fc126478186da1e02148c527006a0a444c94b538752111a5a8c56f09bd2d3e071844c969b1c5436d893080f70314061807b01652d2e04b840a969308e43004b4785ea16425a2c56b0aa92abe4888aae9687073c2b24b3b84ba09640808b3a9683096459fc2e305ca012a59ec25d04b213ac277810107962cee0fc804a8d37073434d4b39839a0afc1108560966f0b04162810503d6012a59ac3cd020a012a52ec40114b92cce598847513fa25e41748630966318cc31782eb12f12ad62c882f90c650d962bd8364948f1d1444a865312091d16323865f112d010e02187450afd039e049809901cd1fae523844a8e371fac0038009000a1c6a51dc8b3156a21c24fac9f514752a764fa8a9c8e1327d4384417193ea05c2575c9f515d525764fa895c932b27d44ca4a1d93ea287251cc9f514711e9e4fa87a68d7727d435d4a0193ea280253bc9f514ed11ae4fa846a933b27d44ce402f93ea00ba3ebc9f50fad268e4fa89a292d327d44b4405d93ea0172215c9f508551f3e4fa87ce80b727d402d402d93ea00b202fc9f500bd00c64fa803092db27d44b649ff93ea27fa2d2c9f50b4927f64fa89fc8d7b27d435e4a1f93ea287a4d5c9f5135525e64fa897892b727d44ad499f93ea267a4d2c9f5134925464fa8950934327d44d0473b93ea1cea4a0c9f51281012e4fa804a924b27d4492459193ea1642493c9f5124d16d613b85b4965f0f2c0104b2d877a0eaa595c46f0c5d2ca60f481d0964f03ec1a74b2581f2039a591c10304b6097c14d817293e727d44f942018306080427b4b218bde130258fc6490021132e1b184cb09c12c761f985fe9637111c1f4855e897b04c425e4b1984420cba494c1cd125129f622884be8ddf056453e4115822a02ca050c31b014209aa16cc2d90cf61bba58bc6d10ef90e661ab8398962b1b841364b138952111a588c2db057d1a062d784cf0d01063e0c7822f04452c3e1868268961b0fec21c44cd899613343394b0b86f2275a523c3e3089926562c7858d009524f60c284d104da02943384817853a0c0604b825a82e30bdc17c804a8027184c30a88bd0c4609cc0b88301127a20d415280128f4f18c431784eb020a2652009c8f110a206141b0823f102e1e9c51d88cd07f6004c4738a4711f222ac26783790a321c5439784f8927b185449e88bc953b0ba41758a9c95ff0c14106826a953b27fc02583cb0c5d28ee1df84650c6618bc17482eb0796012a180c615117a28ec57f88e70c462a742b484eb02a6241411f82490c2623c413982a5054621443ae8897030a0b5412586cf0db209a4181830511020b1415f81f506012a764828a9d11fe2c0c1518b098cc6225a581c615160328ec45e4a9d95fe239c482823f0492184c4788615117a188c13988ab06f22c0c44b8b01054a21440c28519153a2c243974a9d89f613e42d684cf11f2160c54e4b0985aa1d84368892d925a280a581c615117a0a8c580c42510692bfe13986130c2a22f40b8836100260a9451dc835127b1094455492d88a218b2106c7150db5004e47884c709b208fc40a87e510a206140ad850d151a1c8c395872d0db21a1c3d184f704da067c1bc837d041a029c051801282e308fc124861311e2188c139892d120a2c0c15282a310a2225c0c28aff05aa092c36a86cf0d0a1ccc36c826906060c14440817111ce131c3ac850d0ad215dc0ce84f711fe08942d6860082e313bc0b881650eba0afc162830181ee0c02496c23f0c2623c430a88bd0c4609cc4968851030a2bfc49e8881160215a451d86331612239c3ac822905921c8c44b86d9054609b405188349613205c3d385a113fd28ee2b48185047e205c3d382c704961d6436788e70db2257413482f514752c064288aff11e208fc31884e9058e239c125850d0daa1ccc58087a2927b205c3d3893d0c6218bc17489fe927b24b4428823f0c2623c413988170f4e15a449e82c705d61d644ae88e6927b24b431182490c2623c440b87a70c662c24473878b13562c2c50e88ff127a23e2496c615117a09cc15082a5125a225a584c4ef12ba1d7407c82c295ff054c0ad8b08925b08fc12488170f4e20d40518a49125a220458686db04d60c0c57f4b0d9492092440b87a70da2093416386310c662c2e20689ff153207b4161492d847e0c14164826b125a1b6a584c4ef11cd2c0e41a8a490c2a22f4051823f0492184c4788273120a2c0c36786d904da09ac206878b030a0c0c54c885105422c14583c897060a2202582c2c1058a07ac1804b03847e188c139824f049a054c16a84ef112e239c150815b10a12c061bc88aa95ff10342038a9913fe2bf616081eb05892bee22884068b6b08fc28384c704521d640c2872305aa1cb436c84f704da09a408785b4927b16bc28384c9053a0a944358851127a))) (q (ReplayFast.packedGroup 6 0x29d65c888428737197446d411b80ca046c3f582bd0736139c29c852d17d90e6e3f582b90c6a046c007830306c214141cd853d0a62008402483bd1686245c223847b094212445f98153003e205c5c98a7511522394427883311de06141418035066929d653a8c0593de1c9c39884e118052e4e455885111f2241447388bd11e220d41bc87b1030a028c1418b930e452fce298853d00ca2fca53ac76f0c7e192c53a4c0193de3002601c8df1162237444f83791381300627087b110c6056c424441f917a107446d439b8fd60ae431a839b1802128424881a5083d0d061a08602834b300c0d289009807191c32888d8948f1d145234a81950223d21cdc00f0736245a0d2c64b11ad046e032811b0fd60af430981a517eb139c29d8bec834b046c30987eb057218d40d28361180212841f1849116861414330c66116cb2fec45446618cc21e5c47f88eb11e6238445b8bf516c93006007839b088d077647287e1102223bc4278869047e07725ffc8150fca214447388f10b6a21aa5fec4fb11460de445a4bfb91762fe620e88d897ef22a445d842510652fd6475837911492fce22682bd17d927be4f788df099e23725f8c66111fe192c46a46618c9219825f6c19302a1198633088da8a0323fc3268890823706940318bed09ce1fac1b782bd0572036c0a8804b0a02046c0fd82350a892fb65f6800f07370e6c01044819172120446b4bed8fd60ae431a844709222faa0d2c61117da139c3f5836f057a0ae406d86170a8a054402581a503f52fbe211885697db185c29f4beb944623f4480866711b12fa602e805b00be2a1c30d84230ea92f9e06d810105852f961fb8268885b036c30a844b091e12940028aef150e102c04a842d0e352f8e02583a10f9d046e10e832e80ff046c03f80b297c3011c02482fe97bf056c144819e861f0c3c1888912958f1cf439749a5958e26920c1c1830b7a13da5eec49b092e2f060038bc097b70f0c1e484c493af133c4eb4bd98fd627ac2264a7788ca29dc317858b12ba03dc0808bd78fd611344f5840e97ab19a432d8897133e24125e9c5cb0b9a2baa5e8c6030bfe083c0f38539032d2abe3e78a1f155d1d163a288930c9a240a5e7c3c905dd0986485809708160f244ff817102d2098251ec0cb14792f36317863305ea25725e5c03903552f2604d84c4978f196c47f4bc58426180a5e1c38f08712f0600280090e952efe44b866911fd1ad635a867c977b173c3224bbb8012001400387549773197c4774bb7879a012a5dac04b17670dbc20343db965e103a039c1ef00e50dc61ed837097632e2c2054b79892a2de25d7c29f027202fa177c2ef05da012a5d6c3cb00952eae225844701b60e840254ba9850e0a0440f4af3898a2bcc25d4ba593562e94318862f08ee05c25d3c6330c5e2e962cd817092c31dac26389608397072c0034ba385be0b740254ba185d62e7e174804a973b0e4c34742ad84b20ab412f4b478b96173400245238a46211428b88dc8a471424291884680af015c5a34b3580ae2cd259bc057166d2d0602b8b409667015c5994b3180ae2cc259ec057167927ce02b89f293eb015c4fa4a9d80ae2a720b8c05702e1257602b895c932b015c4ca4a1d80ae287251cc05714711e9e02b87a68d77015c35d4a0180ae280253bc05714ed0efe02b83be933b015c4ce47d780ae1f5a4d1c057134525a602b89688f9f015c3e7400780ae001a002c0570009002602b800892db015c4b649ff80ae27fa2d2c0570b4927f602b89fc8d7b015c35e4a1f80ae287a4f3c05713cd26ae02b89aa92f3015c4bc495b80ae256a4cfc057133d269602b89a492a3015c4a849a180ae268239dc0570e75250602b89408073015c01c404b80ae012a492c0571249164602b8590924f015c4934b2585860afc08e8b249737015c233846300952e6607e83008e13025c3844b5189922d425cbc05702e218c45cac1f704bd2a1e02b8009150d2cee23e89f095ef015c0b68af709de0f2c59d4b938e5a1b645be860b04d92e460c288d0971f12fc26183c501352cfe02b8b3e8e13015c180825d0e120bf60fa810505f92e3602b85910ac12a2602b80091511288e511865b0cba2352511c8d70cc223ea4f6c65b0cbe2242376c12514450cd64f68a8c83bb09dc0c2850d098e056c27087230e561cb436c86870dae2d5c27c826904da08040ce824b049e0f5408781dd066a03bc34c86ec9717015c236847100952e26231844c970f15942af821b03a100ae02b8007000a00240154b858c82157a5c1c21903a12e0630b888c956b015c55a862e96ff223c32988f4948f291c480446b80ae11aa5bec1850a3213e2519c2a114652dee00783a503a52de602b83a10096118406a844a96ef049408e844a96eb04e42614b73824a13025b8c0570c0217fc11b83f513fa254431b43bb87b20eea138c313048e09c2055c0ab00b52dbe324886496db015c25b8137143e180a5b5c31316d31c543b6863e96cf0de45b2c5b907f12d161bc850b07f12ca61238852936f09d44db4b0b90ee056c41c4aeb80ae001457549e1898e27824ebca7913ad295602b8007001200143a8402f843e015c01745b58aee16d2340c5130d011ec62a487b08bc7015c07a804a8bc3178403285e2900f009c52a47918f22201a578c4c916892b862cb8ae09383133c4e04a7f8a22) (q (ReplayFast.packedGroup 6 0x15842058b87074e072c64881c11895072e0e5856088572aac21547b9838a1592215c42b1652321c0238049077a1ee46444a6b81aa037c535804a96532ca42154c93894a1872648c04b03a2024402e4b87888e322c2264b299562150c2e3855e8f7311343dc800b170d29ae535805a94c308fc594442b885611943b48bd914c2322e08f8c0a88573224215845b1915323e4118423104132362e98c80991712444f5849518861132215c42b07351dee189887e822b03143bd81150181322655880210792111a641c15b10d132061198602980b00140724a358926116c25d4769888e205c03189ea8857185c55880210a86011c1e183c91712245c58980e5000a175c118860280e332241b68070865f229445b8425105d0ae615c85b30b6223a215cc8eb0b7223ca038cc8100e2116c23283eb0ed2320464480711736101422d8c05146a003c29e861119060cbc16e82b902ea0d6e14b825a857301c45cd8769190232246028a3506ba0d6c308845b19060cbc30a846508ce003c006842b0571322603883c919020af422d846507d7184461642bd8a6e0082109c219042607ea15cc44f057a0ae40fd85fd07d530161ae85651822244415e844f024a301242fc27b10bd0fae0fd8bc50bea0fac0044c878a720082642c61b120d28d60928a34990301c4232845b19020e6a641c065187a2f12058c0b108353206038845b18d531f663e88d9120219ac44a4c7f8b92158263ecc7d1126199446b4c7d8cba197c4444c7b82422baa63cc1250661046e00683a9023531de63b8c7911aa195c4444c798caa19644484c7791b623fc336889698eb23ec32a88d698e7194c327889098e311840254c67867e130a081c10318cd1da60388c710ed231ca216c063085931ce232845b18591da6638807108ca1da422d8537073531c630c861100e231be22d890698db21c4051881c98d718644834c698686130a633c10504bd319646b88fb0cda224a631cc6313db27b447d86631125318e44a89010cd223f2602c3e900112e0e0f585648ed301c422d8c05170604943b48615180a01c42328c6188b60e6a5e2c2211789317e177825a98bb317446c865911293176326864b111130163218b8380e22e0c006835d02352e0e0388aab8792008251ac063023a27ac2274769895a10b603283308237113c07c811d01c901c608d8769146a2e0c2738c1106da2ddc1b78c0518be317402f8721155614dc297809b0bce15840e3804b085a12b4038840a98bf301460889331756112c02f81c7057215840fd85f509fe179a602c643180930ee59f825e970728d43b48ab117052ffe5ff88fe980b2eac0e386410ac12e0e2b282bd089928d65bb8769182228d41984aab800a317a51acb770ed2046c3218c11089628d40728045170615843208330946b28d400248179872112a3b4cc3b0ed218d415c82e905d62aac025476982361da42738c3b180a205c1b68bd918a2038c390864318be14dc58f4c5f80be1d3421184291776123c5774b1f8ea22c7c3a54c0580ca086410989eb169e113402e82b901b60dac6024c5d800a0f8c5a74c5b8e9a31663aa84230e4131464998c51088d315e2a682b298a723dc47789df109d312e1cd8491178200240028c35986a2952623cbc7120a240432788fc947728ec41f4c1785de097a606c87d10ce090415a4c0583f6012a40bc06313d630323b4c11b06060d842828b7718762f6407182b901b618d4628844708f6205c18f8323180a305c21584911782002452a87470dea184c3d889db0e4616e43b4442b86c21414256842b07d20f741b4804b0c262b643304c17920e12446258bc0980b123c2508bc100122954325874e902f30ec08d8bd901c63144223847b057218d406d82bd16ee0c0c1b08c17065e2c64032821300ba0da402581fb18a6291c3098b0902a6141429e8175102e2e4c5fb8c050c9a1dbc6234c558b7218fa629c48f0c3630f430a86030a7d31464f5835d00bd2c2e5858852989f238c47a8901114e22e44768b678ade2d9a4e2c64718411d2647b8869117623bc41985b90e92271431f4c4d84f621aa625ca550c8e2a1a1fcc8e7120a22f445587c111e20de41fc4c498816302c5ec4c478c7e311644785b91119310e605867e988323dc2dc88ee987f0a6412d4c3d878608ea61dcbd9023a30e6605840a986f00140084c358c8e1d32619c185124530c628d8275112530be32888d4983323fc46d866712052f1e5e38c191205302e03e8c0a930b2614375860e985b2fc448288fd0caa236260cc64911f530561e186028237046c5bb8007183230546088c2c982b139c60a4c2d9832046c5bb800706522f6415c8635063e084c110800f18522c26280890511fa195c44a45018a022c2447f4c2b91ce21ac42888f1112e1f0411f827705aa1d62614c6030786008260cc11b16ee30640034bc78c8e2f1a613c8a7184b22e4611c425106130864548c1f884622ea60ccc11183130764558c1b884622f260cc0610016102c6058bd8982f190c2234c15843a304e0e481508a0319242804c118442303e10c8560981b049408e8448981703d40724b6597e22d92604c8591483290442e4c01914e22e420e88d687370694481839b12091ed63da8c01180f192c46747eb90ba192c435411b8236018c00587eb01ca03d42054bf3848226125c8c4cf09ed) (ReplayFast.packedGroup 6 0x5ce0c981c7077a0af40388b0903220b74506401f831a18440c9818d0c5e08c44f28a9b169e01c41b082eb0c26007c5848c2d0bc2124400381c9057e2e8c1b78541045e062a00fc193031a0d840b9862f046227945a782eb0c262a6c28285370a7a0af402483c3003e084415781c9000e128424881dd0f6a1c8c396844511e222ac45e83790f45111632588d314ea1f2c46842eb8a0a1d1c3a8874b0c92192c008874f0a6e14c424786f50e421c5c5b387548463063430880710326151c0c68173088a08c41758b4f163d111629b82bd15620f0c5a787510e96193432587530e9e28bc57a4211941e08420c8c3bd057a0e9c02e81910ac108c60c9823100e2064c0b983bd088a2e8c20582bb82022c120c8c5e70a5e2ac20c6c19300e2063415d855d138a2eac0c882dd18c527163178917988e124c5f5455d8c6e311c48b8645088e157415f42bb831a064c03889c5152e112c5d5819105760b7463f8a46952f01c40c9818d138a08c41de8a9d1746291c2498c7c938b283431b891712662eac3a68751038e191c63f874a922f28341758b4f15361d343a8805d0cba312c249874e8a8f2d0c22282c48947128c249890685d711141604231889a0aec2b2418d8c5e064c48b89e5089a036c54d8a97031a08c4175854700e20d84282839b148e12442478007039208cc15f82dd00960f0c30185ad07f22714627418b8316088a48bc547191108c61758547032601c465780e1152e2d045588917000e175c0e4818b0462088a5a0c547031a150a589c5d719012a5e2a3818d0a7d151e0c684e705d6151c29c8b4103262a5c4f28a9b0c3a07442508b1297d322d421188a29683064c64f8a97094e124c589cc3d04212a5e223878313d6070c507c06517d9151e2a3862f188d1e0e223844b077a036c025454783260bac273818d00e232bc0708ca7088e129c609800703161512175c19318a227945a78a9b00ba0bac3178c4a85d71d3425184930f0506460c98a0f175506360c6819115622c4a0c8c18d0326064454b82e905d613fe1b7804a8323185c2968c46831b2d040c9818d19122ac454d81730a662d3c30b84ff0042012400f81910942124448344ff80ba312c54e8636831b2d040c9807117b20384071861717d2151c6448c85031a124400381910392069c27f4191982606440034be98e9a0044327874a9683064c2968bd906de036c0258617188e283e17486348d0323fc428823f0d01282e475864911e125fe641884e858b073c1624173832601c40b983c9080a2e6c3edcb3f141e30ea0b9cbe90c2a2fa40c9897f168205cc5a58071081632245588611185a02643ed802100922a6c256806507d214f43118c291416065a0b9cbe90cfe024c04c80710c222d2c0c98b4112fe2ac40108c89153601241e18491197e2c7c29e817307062bca65fc00703920afc16d8af29683139c1b78623168132f616d8b5898b7222c2b7888e97d32d2c037840b012602645a5819312fe01c465f8c5b17d22ac40108c89153607441e18cbd094a1d3265ec491197a001c1198af297d301c40c9897f18b6102c65f80931562151c6448a9b092233045f48720998305840c68c1298b7102c65f80931696330455885430072322454d81d10922316c0b080070392062c11882bf04a606aa660c53f197f02641b78b3f00960afc16081c7037e070c0708c510926312a65ec0070322072427fc4ff044508460038c130fa608443014c139826001a650c8a1084622ca3cdc0650f35064e0c98ab100420f245c3cb870815324e5cd8c6b8c4632840fa825a832729dc0c9853718d6324c22d861516c93286311825c99270dbc0c9852f0a6e31ac64987691636026c2058ca1089630b4262848f02722c04197864917ed32ce42b84251035324e0c9853718d62c22647cb8717b227ac0318c0a93b32e2458d89d898d718440c94c5991ba211c446876b10c1312645288d5083a22da61ac30511192ca61a5834f054604f20c9c19308ca064c6308b2918d527e60c289f8968f04b41554b2988b6064e3178192962713fc2af4ae78bfa0d42572c47b097d12966478ae715c912060028c5883a3123c2234193832631240c981d08857120448141d180c627ac54d4193962610ac2738cb306de2c6c0c984a50ac2072c0e8844b16362ca4252c5cd168e001c61a8bc0832710ac1b78b13196614b429c84e7032629ac6494193997201840c98a9b0aba32f422584a5120d324e649844a997b037c0a8805a997712dc1a741d183a21f5c0e08c04997312542258a6b022617cc2604cb7812a2ec258dc3a7163532d611581fa994332846054cb39626311a658c3a70922111a657c44b089a129c4f54c43856e0ad410281ba9627310c2548c9f00c62c4c22583bd0226186404d84c1120d327e25480631626112c1de89eb0b9229aa621cc6b0926310c22540d9800a036464f804a995b124c6538cab8b921912654c871110a0c1451d4b2782022c9a0e8c04501b201740e84ca793d6325c2538644994b1b743734b898abe086c2b24aab88b6205a215caab08562e2429f4ca384f60932650c0610bce29aa64fc5df193b07042b04c9b81be016a5c4c5d915620084644855f1712011c2ed811f18092aae5558768993305a412c47698ed22f64645840a992f0f944f54c95861a21b2648cab11535321e16882b69653)))) (q (q (ReplayFast.packedGroup 6 0x268423d850505d6224c22f848f1172270c43e830b16aa2dfc2dc863f0ede1cc44ea88a68bf30f3c4d08753079e0bac22f862f0bf22f544bc49c388be2cc23a9c3cf13421d4a3bcc12514d11d4e4e182ea879f007c5c988e311da131c282839b148e24041e78bed08f6123c2488495117227940fe8543114e0de43bc88f5189e1d4c2b785b906c61cbc39987250e7a1dc45a885570c7e07640a18c25062621f2612c7dd0f3a0abc16d81b910ce1b1400183ff048a1a423bcc49509221de44f24c1584821a4a5f6cb9312020e6c00f88e311da141460a8bec924b07ac4924c158736291c60a83cf948e0e6c00f8b93079e123c248849513ca08cc2a188a7182630925b6c2330b9a2db21e7c39b17262404523801f11c623b42828543079e2fb647a856f0b722ab6453845b11c623b4263844718720e3c45c8555158e27521e7c239182600e422d8cb116a60f3c2258c8915592f5e39b86e104dd0f3e11c83cf18561c7c5f6896f026e06ac0254b93972603de23289ab16aa18bc4bc89e701ee2f5a3bcc2390b9a2db422d84c50ef217e42af4c15879e254c5d182ef01ee0bfc50f8c1495df00245774981943e17344c04c3b97460c7c1a741ab852605a40d54c3988b607445588782985f01c43c14c2b879e30a611c829305de0d2a1e7c3f5079d2eae1718c9894132e6c504844707422eaa60ac04908b6254c5a98cb91871304e14f8b6182720d4a045c08b16c12fb6098871e97ab03f42604b5f8b860df427a499f9746267a544c005151128465d18a1093971734119831f16da0d3a4cfc2c1057e036c4cf43cf8b0e04ec1e7499f838e012a1e7c587074211741e740718a0a0d844e5807083d307a45af43bd847e1c521b5c15b16a1007e00f836b12062f544cf88ff17da0baa1b5c01f133e0bac5f6836b0779300e232840697eb12542254bed8b2a117c3174bbf86fe1c52227c0f9089d2eae2f1840e973f09ec42b4b938736291c32388a9085e108c41988bb091e2d9e22d8aca927b0b4412082b289a7134c49e4b4188b62d2a58fc45116952c6e2728070803f318458d84e5003d2c6e6308406960b10bc41a4a97879a101a48dc2dd123508461088902950f175c1198222944b22a41bc88ba941f175430143f187e2180a39dc73b0c5d24ce0c289df047e24dc58747b581c61ed44994a0d9736101a504cb9b089527960028a86938b2e6c5d54481800e0024240499d88ba31c248fc3a70b96157a1fcc31f07f1245e3c189088fc705bc61d47cb82de13c23dacafd17351b2e34c86cb02511e6e09d878388b6101a1d1c3a300111da642189df11a5086616082c30432074a3aac3f318d11d4e47689c111e904ee038861302751c5e00480e1089d1bd62eb864485ab224c16a886688870c4c58342bd907e22cc45a8185172104662f984c281cb12e41a740718276184400f845b088604ec08c801f079214dc15e800d1562116c2328b9b08ce01c422786f50e2e03940318061187a17a456c818a8e2f062c11b8ba3069e0d2c1518a088deb04ec29b8ab10232113c00f83c9057a116c2328b9b00e2244448f8b890b9617d40f5800902260d3c0c54665898e2622330c5c9122100c6018802d083512b611b8ba303f5110e616899d18ed046609d801f08ca116c22186150231110e29886171859046609d8611003e116c2328b9b088601c40c58c2d0f3608dc0c68c3d095a2b6408c85e917060d3a32cc86f107a22844fc88828abb193c617452f8cce224209dc01f08b6119409d86190735124e14287e2827731bc00fc01f06ba18bc223813b0926007a250c9ef0ab906a614b8258827706a4308852f003e0d7454d813b02e606a432c835d1536002425083610a0a0db430986608cb3019430a84ac8a5f007c1ae844d01b62a6c09d81a900e2184424880090a5e2c222f0c2db052e083a2aec7270e62137460145478c261502107c2bf041e0d2a297c369046308c40df804a87f308cc1a7413b803e0d740b987690c5e04ea0c5cc5d120a236c33288968277007c1ae844d01b60da40d4861102e604ec298853d0a6e01c41b085050c2a062c62e890517262d2c615418b80962e8c11b8623069504ee317801f02760d745c3413b803e0d7424a849100122e24247807103521844298853d0a6e141422680db0a5e12dc0c582af001e0d841b4804b046208b409d8603169616b40ba81dd07f207ec32682c71116223c446883b10aa15bc13b823f0eb114be1ae844d01b6125424880090a6214f40078369098a012c0ca85fd0be628920d4c01f06ba111c00f81a909270d740b9876887bb0dac48183bd91f6195c449436b98e62efa175c2eb1206224c32c88d685d70bac329865111110bae46d866b112d06a600f835d089a036c0d4863506d22e7a0d4c01f06ba113406d8a9b001e01c448b82eb0736291c6258233035232341e184b717460d3a118cba3057d06a61b5800f05d6312c48b8a47046601c41b4854300962e8c11881a906950dae175800f09ce0dac118804a85d7245c2538493001231f461e8b128463291c6258ba3037e32d2108c30d1125072644f84231161070e0ad884c83270a04142883a8317083c0c54191837e0afa0c6c3dd07d2180a0c5c1bf04363054025417395362c6c5c48008803f064c0c6862f003e24cc22387830c2205cc62889eb1562184c0e1806517e9) (q (ReplayFast.packedGroup 6 0x220a666c9330e8d332e0fb81768027004c435422b845630ea664c2a3027201ea563cac70aa91a0647c868110d5331e42b881b084a2162662c649105d13be27781f709d12dbe0708bf48533264414c4b4f90d62dbc4344aa5808e01142d5478d8f2a1f54404868e842b1e343e688050d1d065e30385ff042a065a3b4c8d1108614643b449b38a32277a4b4c5a509d109d613a827d106d24a613a89b28f6b01140b789408e972d3c3a5471789e204ec27544a98a6e2a92162c32b0589038e4b480e312510b1607082c500c212a43da83a90e2d25a62ef81cd12d20ea42b34af7853614ec57b4cc38e5e2df2235c46b1175320e29e8c82854f0a9c31244a18c7e12843b74cc1917a192445b4c8f80261892619c14d0ac12fee3b5895913f11c860028009000e1c825d3c583182129de3a086908ccb04bc25f45138a16199214cc5131865098614c8260934f17ac5fd49a394ee268a4c5c98b13fa2e9a4d2c9a5134e25425f2c26b014e02945f243358a1a0cd2504ca0914851b2e03686ca92670a24499420f863e083a5cbc049172d113e253844e8bc30c7c2f044ad809212b23edc0490fb5321e2028c8e8307133c0c149b7847e26da3c9c4670f252606022898092d3177c4b441ab846a06aa5fdc4f317f531262ce8ad898630904643411b82362d4a221c2af0885245e1998c488a5f245c2974bdd849230c2252c61f09492dee24c8bdc876301945bd439987620e62596c35d16592cd60fc8b34997f16f40c48b90997301dc62143c18782169a65ac607144e08ea657c24d182a1b3a653c93709f5324e64985190a22212a649c8a50a2620f24ddc3ff13752cf60b38b3c99230a743124c83854a1892624cb6504fe206a61bc9410b4a07bc3034c2f971205342b24c258c2223c25b2c27504f2207a53cc247041a27e23abc1f500951d3e2868b508a7f0a5c312441f8a322112015c02b08ca102c225840701ea04ec2c88c8e805714fc01588ef083e282a015c02b0c221d3c3ab8b1b083e1e0c5b24989899e205e53c89888eaf00ac30a853f083e205c47e88e51152241445d84c706f21d5c397841d0e4a30bc46c4817883e205c62486491495205e22d87831922205a605c41d11a930161e685aa97f70ae42d788f8962f001c61b425f83de07c412f4ae787421174223466d8cda220252ac611110119b6324887a883f00ac308841f11e223bc336864b11a1107e015861114aa22ac3368615083d29560158a55115219b430a8bfa822b025c14e811494ab00ac3368537180e00ac30a866d0c2214f4282864b1086227443a88af06f229543f58a7512e609dc58b872e94ab210c2828a5514ea209c4b9831315cd273e4e7872e97af109440c4ae781460a0c5eb4a55812e324c5a54a098a7a00ec15181390186130c03d812115cd1d3e30a802a8cdb116c4a984bf1816102a2dcc8a30b7222aa29fc611005511ae43f88a9109e301444a402b803e00ac29f845f0e761d3c47d88d70cda11ac449474f8e76245c235852e8a7f00ac3a78a090a7d28360f781f5069d1d3e015801f0b92191422780ad141a2c6c64140ad8c8a31f463480ad14aa001c00280090e9e19744f2402b805628062328a00922f19a433588d48a5f14bc444402b803e00ac6128619122e150a625c8bb0cba22ba612cc4b003e18646124c6190fe197443a4c5d91a219744774c258a72241c506c45b088e2ac4506832d155a175c2f98112955b320c3224a0d88b631a461285f30baa044a2fac8f30cb623da2f6c8eb0cb623ba015c8ed11ea133c6258aad0a86213400f861911722404476887d0a0a2c6c453837918ba16b42fa85d70be617542f6898913ca31843978c7d0da20c9c12384f102a62834433802b04ee092a62ec87d0c8a0c0c62e818516fa2e6c39b85990dc213c44da816f193f09dc4334c3d94f22df2556c01f0c322404282853911c615bc483845b12a62ab422385ad156230f2625cbeb003e14fc58d8c83189617943224c998dce0ad2646c325064e2792642c3e50759117e22f8a008bcb018c03085e4983f22a430c8c1e9907116c62e4c81933a2de42234a09963615145048a6582d6299206cc1cb01b201723dec4cf0f7931ce30c890898e3045c09080c298bf0a4c62f4a55864a0c9c52a4c6f93f223b2634c5d7064a1912602c379168f27e449b8b7c8f6b0cac3da805a8227112c26080f3822603cc602402b858e00ac1a78b470695318622d8953081e1304605c113181528360b78a0c947728ec142883e80571c74168802a98a317242c18c50922f2c6c48b4c5d8896103c08e8c0a98a330442b0814d09e1313e1e58406889f0e9c48f844f12311d8e1d387628e77161439d4c4b88b62a1a48fca1f123d30f6322811d150d30ae1238714984b02b45434bed851a1df2196c06300ca1754196864497ab21144fc888a979f04dc2604b93964e102a5bfc29f06a125a6194896900b92a1e2258c0b081d1cee543873a82e70ea40b94a87808a17245c681eb0c610c2e1928a86815b0c9c2548644805b02b4016401f803e0c2c29f410b821601aa10bca9917b1053e10b814f0331041e04a81068ec71d8c4e24a699932012a529c90b16962f3c5ac49d584f626ca4e1c8b70c9222ea4d0c9e70c5d0c2e185801f120622ac5298c3918351d4e41a85f992060f3e21788aa86172e4c47683cf0bf2) (ReplayFast.packedGroup 6 0x186c60d45d397460c841a745d18ba617440024359890a232a0edc9510699052637387190eca0ad415984390c5a05241ac83b303b628f23a6c4990c891c86241830e82f3115c316414b829605e238ec09715811c6e4ef893700211bd6012802716b5164e14f896488cb1b0433a82e7819e310a16cc3fb102d08666488b4b012e31ac5c541e38c72323a09fc58b020718bc27483c90f4d03be3198475143903064438ab71081017e317809515910176203840b0796178a018c2e70c6600c4232805c80630b9c3188633079a00c4005805f143a012c50b807d172d017e0228b2280bb0b9c3188633164a07b44ff405b80be017402d800480630b9c3188633129225742d080f90206059c10c401b849e092c07781e305b1004614281850ff1002655689270b25001e1208960800b00c400280110c222f02002c9db0e3600140038009006218545dd801b19920302008c0310c2a2eec00880c195de10743904011806203044ed871b053a0a944e38005000e00243a686f50022184c38e864d0ea211bc5aa40c1938e276c38d874d0dea00c40088009000e001400d8aeb0c26030c06080970c9a03ec3a8813f08de320c5aa871c93b700c430a8bbb084a1c823a6c7210062002400380050036184430a8bc1177610742128aef0e36332432b89c68903025409a80bc80cf1a2c23781f90c5d00c64f28007001200143908481085200c45778b8316f500463a689db00222e644f240118e9a276c0038009000a019c00885110e41019e390874d13b6002400380050a32019c30a8bbb084a320c38d474d800e00240028bb90c261d325dcc61b09012e6628a8720972b290c29f8a98971f16543174b838ca6271c0048007000a193c32386f512b61d425bfc42110652d5e1e183c90981282630a8139141233240318b8e96a70e542dd855486bb2cd408283c906ba2e0c025474b82e61d2a3ffc7ff0056205258cc3cb12a113962728782962f048c06145478a8e290a588c1b50565047616182bf023a2c62583c303057e110e583844319292c0e4da8c6d04dd1f063e089048f1f1e3c4564af9917619344424af788de336a2c9c6330b2627f2538c835084a29c2573c8f1158f06145ad4abf86ea0ddc48a40b7847e1c8c39586d90d0e1b5c5ad819f016e093a556c6310c5e0ba44fe4aab94ba1a72491c8fb11da248c47a41ab8356012a543c097081a2d2c1e48c5e803f00ac00f49c3938622f2535c00d01650f7e1ef83e90985280657b8b030076271604c829d173203124bac42511792466318862f0f0f11cc0b840138536004a3a3c10112b91cee181813916fd15762ae8c1884ff09fc41846ff8b121e1c30046fb83e607e41a746f580122c5a363c009000a001c3a345b7825a2dfa290cc4b11710ac612082c90561146e2db844e894f06140d044a384f6216222fc27b10c9113e0c48b56875b25040b5804a81fb0d2c1a88ba305de07e407e82fe8747338c450852111b90e663198c650c5d0b1611b86008577093441b40bb869e02ec1a5411b966a2e52089c8e512ea23ba079cbdd0a36219a071c27b050e206a06fc16b0359036615d82c081ab1b1c37f40ad86ae1bec1cc402b8c2203cc25180e30b921cec015844f015900ae07980e30b92037c01584a30c22116c4a98ae712322d4c06a8aad13ca32242c180d881c7037c25180f30c22038c573845b08be246404d8c6302260c942ef864481c7184401588a711ae186420e88b881bf00ac079861101c6129c16289e48057128c07986170c22280406f85c90c8a113c1d180ad00562b9c556811b08b6254c6448b770b0603641d640df8dea03cc2518cdf08b62d4c4a98617138a00ac5358c8101be163c672805a94d7128c4e28aab19bd27162518cdf01e6116c48c895301c6038430c84808deb03cc66f845b1232128c22383a10136254c57c84a319be116c4e286f501e5271666f8c3901e6116c48c80e3090103565a9844708960e8406a8a1f14d51bd65a98c89150d0eb661984ea8747334c4e241d38c1a0ad2079c6190946280430b861119ba116c223838f01e6074c55f88a711ea23b448088b90dea23ea0e9c45b088e074c01583ac83a731a422d8acb088e254c19180e10c8a32b41d185d5190a001c207804903a62c4454c4abf8946337422d80f315962804563865b157e2292563c8a9085e20ca079c4a319ba116c2238953140218440798c62946b2ee444643ad875a325c20343ad88b6111c5568645133627aa079ca35075a03ca37ac4cf0b5e15b45638a7e81e70fcc4f58aad0bae03cc25f43ad92a6038422d8447146a0fd41f983ad07460ca437a4ce582ca13aa671c5090a2a227a670c2ef16b1337e30c8cdd8c22241a251c611094531965028ac88a5f14bc6324cdb953a18ca66ccba305811396272813a8ec723d4471856f1201129e25385dd0ec5273e263823f16fa056c4e74cd7811a10322b3cab10acd2eae14d8baa99ab223440f888511062c5441d446b88d623ba62ccc5910f1300e4fa8c02962b0de40c2828301462c545be4c3b896e30ea28ec8ff11ce14744554cd3838e16242b045b98b7222825e9cbd3143e158a662ccc510653346267855693370fcc2488605046e0d144ce84c0883f266c20f889e999b04dc262441f883e237235ec1cd0d792a26326888a8e3b1c7454489c7001233344ed4ccf8c9a))) (q (ReplayFast.packedGroup 6 0x35c02d40b381ba016a046c08d00b501f603e805a8017002c059458d918e232c32488cc8b1722744138425115d0036006882e86d30da4308858b132a16342c18c2d08e21e0609b8abc86d3162c30883688eaf11c452b415182ce05421b4c5831611078e4ce8b78811f2cf4047825a82db19fc4ca80fb0b1e2674658858d0b062f22045c3cd069a0d2c07f81f30095017e3088b08801b0034432816d01160da43ab88d503c62c242378af70816017c34547578eae22921b4c36905f11d5e20e8a6c8c1b0de41fd84cf1572330a280c4bf098a127404d436982da2244045800d10ca184c31c8c77161211bc57b83690a762b0404a862f0b220e621b4c50511d6212c2a08933134623ca0b6ca430c2a22dc0b6808b06c2229430988eb06d2231c09d8b1b0ad223842d1878109df16b45a243698c2a22dc006886502da184447f808b047e184c47588a507f60da426388e10a7600ec60583018c2a0a8c18043698a0a22944758615116e0de440b87150b5a0ae439789cf16fa14ec425416d8c2223fc151808b001a219411f88a50c2623ac30a8a3913ea189445b88f30572231c28283fb1311022e452808b11fa185445b816d080d022e3088627011600ec47f864d11220a8c30a8c2d060304e46648b171411022e0068865047e229430988eb080e1e2c04588e10a16131c30a8611116e23fc18088fd0a0230b43c18b8b118e08d416c8c130b5a249415c4301916e05b62378c0a811714ec2778bb709d1003604b840d022a003404b829d16c60c04306816900b60da45b9804a801b002c0068cd701162d2c0b683c9121d045604b829d007627144858615022a0dbc180875704b9273e55889ce8f0304ec3c08b2e939f1e04597855e924f08fc26382770a1a296a48bc18504ee143455d45e1882a25ca039c2db0d42178403983528d1f033434742e9922e0ba449389ff0c5d245e31984791439243611f815b14dd236e21088b6854b236c4684217921a14f431282a50536085a46dca7311b5243660185a31219085e33f878308b6085a486c02b185a2c243c182a102761892430c279104d183614d890c8a63282c4774417998a20d213ac5dd0bbe0012081c91716ca215207bc39517390306120869e800f105c4f3853d007614c4081800712b6322430a8115192a256c4f3853d020600ec0038615022a03042988c89082e03dc282860d0c22325c2428274800f2e9400342c9917a2c5441a4007991203dc4f38531000e18541648c6b1849001e4f386150a7a001c422c83d17ae20fa003c615108a131c5308417030a001c44c88571042028c13b820d04d9001e30a8845098e2984003881b00b32c5442c400793ce14c430a8845098e298420b853d0a0a056c13b8059103a001c4ad8cd480b3061401a8058908b040c44f88290c2a109445846f988e6254213ac8c11082230c466888710b608fc0c2827d04ea2c3a20bcc8901ee279c29e803b0a621414081895b0df21854306811507f60304460889b1082216c461841704ee273a37cc95b191203dc4f385310a7a141408185850c2a183644288b1113220fc459887113f209d45d288588b0b183430483fb113621044128b1511850e1e45e83fb11990b264ad80c0857727bc38a40c18c2a030213ac6df0e661a1436d8725098e06145be815b17be0e1c54640c181ee279c298853d0206322453080c1113e226444d88a10cb20fec263820c818332244f385310a7a040c060884510ee22c444588dd06f22d1c4f7841d16aa11bc46740c19912279c298853d018221c442c8885107e2fec45940c1991229844f3853101ee14f408180c110c221e4461888d18b230d41fd82c90d9e1b8c37c8693056627bc0d88b550b0a15942288bc28183040c4f3853d0a6203dc64480c106f2131c5308b7d108220e441d883707f60c1413a82c90d26183c20e86cf0dc2210c56182ba81831cbc3688cad07f6216c0608872995b1ccc2638a610d21325e43588e71102225c428800711e1325644f885710de20f44418007114126864d5846f13422b02644cb31135531b603180610bd1279e6368c890c66279c2054c8998da16762ce89fe990b0c9c1a74c81910209044354c5586263152636c62f08ee18bc3188105009607c42378cb498d722cc24288c295bf2b7c46042bb94c2316449782ba8207165429b810298cb0f340fb8a1f0b4a16a262fc233064a0d42625c36d09e103e61e68b3501f130e62378636956b185c4764787956a1e1c07742f98c2223fa17bcbdd05ee0be44ae8c3393fa18ba5eec6310c6616844fe408f811e016a5dcc49d17712f06242863e9777160c51f4bb9893e00125dac70b0dd12e8627484eb185e1d7459683e50ac12e662e585cd00092de65bc8a9a926f24dc4e44b9797162f3a4dac247041a26d25c1c12500092dee54c82c096e70254082840a96632e8423b8b30964b229432488a886530cac194800481f30b0448d80f90095295e556840b14f60246048805a89a3134452b4b23864e0c940024aeb905e109c45b44bd893612f2487c021121e016a564c4a5184d2ade21288a6955b2e2c5da44ff89d613a40b784fe952f0264534c4710815285e5178bea93cb0c8400249db850e20ba4e3c13116e60d322d8c5b111f525962998239035925861e58a9692930a4c49a82ef14d1103e1e5840e8f4f2d8c41a47519156) (q (ReplayFast.packedGroup 6 0x28cc43c8743049a01dc07681550102054c52787610dde19c422b86c30c5a15a42b98ad50406081c13486dd0ede18fc51f867f14b51ffe36882d104821d0c1268947149e0b9c372876110321ebc4238841140e0c4c04184d1127a07640a18a3d0ce6115c359862d0af6057a3a1c249153e2a2a2e6c64d0da20b442e6864b11121d0c467878713c609dc421853d148621823c3c15b1466210a3a1c5cd0c9a192c44485371486162e30a858a8b9b18e45f842e785ce203429485cd0c9a1fd22e6c2e7101a1b443a185cd128e28cc3f6815b100a14dc30a8a430fee1dae3fd84250fd11d0e173880d1016198630886491029173630888150b9a192c40045cd90f209e43f442e78da20b4412082e70102328a173c76105a20b9c2b4857f952218b2173c2d10ec20b9c205840d08a20f24316865b0ade191c40588150cc20082173c2e70c8e1ffa173c2e707f61fec323861910290b9e368876105a20904173862d08a209ec501454788461fea173c56904821c5426c87a900a2013c02680410eee00f401f86e50da20b4432d880b04f6251c0a9814514c61e442688ab90afe1d0c35f82e70ce514a6308881489b7136c56943b787720edc3164527846604e45b08351166a2f121aec02b08b62a3a164c01300110b0e29488aa85630024428828d12050a461428850851314b400f425b8a66007a113c2cf188506ee18f8b890742267a0c0c40b081a0d74010417d88b62dba0b2c1f50202012a093c5cd0ac207045f1410b82ca012a004c6150012292a075c0eb031503be04b825a81d7001c63b4073924e1cba004c8ab0012045453840099156214400188ff0c2623c428c8007120a00ec4358c8f0a6e239c0ad8615117a0de44ba883506021e8c44b872f0da21ff2001c8ab0006239c30a85eb0352268c01d8975106a0c0458440038bd606a42a488ab10a2149c01d84b10f4a1f940398905001227cc07787870222225c163886b044e056c144876b0daa1b3c36887290d0a1b6437186f709960a440ce88350c2a110c45e89b702fa060419c809d014a049c05e86730006040435886c505f6042c0ea80eb03760ac2039c6150bd62b0c26c85470bd62b0c26c82c914020a5c1c182db06b601cc0f482c30262039c4f08782940317ac16482af09b2184c5ff42c9822222ac428861311e2131c12382c889df0d8426c81a91156184c4e784ef11e127861b088ab10a2149c2bb84d90c2a22f430988f113c20de4391872d0f45176e09885d28acf0d8426c88ab039a159c2d685db168a23c24d3c007001206a246dc277127a329449743e58ac215941f283aa8fa71f4c2f3419780920f340cb46818c9a215217bc23f0d2506a654781a90c2a086458041a983520bdc2d18a8f10d623e4647879b0a0a08fc47384c90572185430988bd070e23c440b88aa85ef06a454782f7073311bc499840719b60e6217bca8f02e311bc203868b12320f2c0b841a9951e06a417b8681151d06a654781a90d0321ac647861309ca14ec47886810c2a0e1a0d4ca01151e2ab458482ed02de06a246ac2c302210be600688db11a90ae630982f9134e0ae461249a78c22269a17cc2b905f11aee326888c84bb108c452425b84ba05bc35d825a9587189c02f40018112000465c493780962e2c25d83c3080d215e44a88ef109e131c49b89f8906f088463d481b87f62d3202cc8571036016441b4abd8262001255dc8df14fe238254fc2770506206a4eccc0711cd15be2b78c5b0c4e276432f8762841713e410584f494ab011c1fa83c915e527663138a550ade193462d49c5948614f408a47c197162b2a2b7c6270ade1d8c32387c113b2108c4e24a738bae150c30049e787e6283a20ac41509f1271630c89e68adf15bc4e247978a1a08fc0ad824b0daa1b3c39986d9139218ec497456f8f2e189c43c856f0c962952536c1310bee0fd42e94a0b893e282a2f4c601144e17a24e2c9c50c2a279c21289d894b7185456f4a558c221f02518c237171528762e88b1d13e9282e1938bbc9413125c24d89f58ba200141198600878b0f1411d456f919e15bc46949e7916a15bc45849d9914615bc44f49c5905a15bc414499d977219124cac5ab180a313a487c131190921ee5ba8b13177121de2e1894a90eb14cc5a4486f8272164a41cc57d0cf910465c58410903b13ac27f816f02ce1d5a088c613022113861b48ba08223138443d86111102195c4368839103a21bc212811090732674487887710e91386308800710fe138429b88390c2a21c45218994907320e4440499d933a0a8443689c510f6184432b8880938b21b4003887f0c9a29524ceca3109c318442704995903a10944374879946621de01d830090a72d6c336c9270db51386336800710fe22042708a331073193443644e190f221dc41c850d0c2a21c4263886f06f210945be881d0e5e1cdc08a87250d0e214c585891707161382336c66d10fe220443d89890caa21d24c4c46f1582101c319862f020207e45d6493388de101c3198b190c5d243e30a8871083a21ba479c5c916aa11d44fe892501dd1646080859082231854438410d821a04446064891848e19c433a869d061e2c42432c40b14f6023205bc283016d134e30584d28e9700ac3a5471b8056276230fc247153d157628b871a8a37133c5a940dd8a0e146a049c61f0ab9016e049805a81af) (ReplayFast.packedGroup 6 0x128c15dcc690baa2af4590412b848204cc15d87150cbe080c000876105a215a4316812b08a2185c1a285cf18d2128e32283270945173e5dc85cf098a2db409b85a513dd173e5dc8325078e17ec25b85ce868b223426784c7068a160c44545cf8df62e4c02544a3800a0fcc25d42bb8482080c01586190c2e23b43c488f50e2a160c26388e2825711442e485cf0baa175c2f78bb9000a130409585a5057504ce0158203048204cc25185cf0f8a18643c447c5894617542eb80050b9e04cc01582030482197c3e28327111a2ae430c87948f8b212430c87c49093128c2ea85d7000a173c099854900021b4416886270482092455c82bb146a04c408c815313c609cc1a88239139904662eb8bb90baa046400247c58cbe128c099802b04061e5400085d50bae00140988bb90da21d84168824104f62ba42a4827b049a0204261840b0be61144275856f0c591e5636283fb11091e2647488c88d8f1f743ce89148d8b232432f88868ab31cf437287dd0f3a23244768a59019a033c51e88910ae6146a2a9c65f1171128e099800104061b441688241049218642a986c51172128c2ac46c58c2e080c01582410d8a23b444488c88d8b000436882d1048209ec2acc24d01020b345dc8b13096a102a166c645059a2c8a2a9c02b09b6197c443888507f62ae45c044db80560e9646488b907f62ae455a41338002080c168824102660d142e483a511261b9418284da874b172430c86e50abe0e3c01587110cbe221c44283fb0ac206c415983030c8a11ec24e8439165a2bea1a2c8f50cbe223a099c0010056080c17386e50da21d84168824102660e9447a856f118a1f543ca88df068a2fb431689471092115c22c815d0cfa188415d85330a43282c50e43a58002080c37285c90a6a185c30c899d074a08cc5398441853e2b221d2c5c9195626745b68c5e8267080c36882d1049204cc0a989e312ea0d1613d88f4826700040998327064a00145dc82cd93ce0fcc147c345098504ce000813318d232ac32285d50d8e04662758131023104ce0008499093a2ee42eb84f10056080c596855f17d223d2000c02b04061b9436882d10482000451183a511ae233c452828f0266234c2e4855f0ac206c4159830310c232aa099c28f0da20b441208203074a235c0998843051a251c0aa82cd1446189c00088cf114a1e243e4802b0ab20b9c3b084410c5a15cc34a871507f6186429044418f121f2417386e50482115c22c867d14c6188455c88d0851f0e9409988430da2080c46b828d128e05541668001119e1e243e4802b0ab2189c51182e70e221b943b082d1048215a42c185a50c5a1f14074845714b219f451e8621056a30c455c8715060631742a98bbd08f61102099c203074a235c00088cf0f121f2401585590c4e31f451182e70dca1b443b082d1048214e411c813306060c9c192893d17e62bbc06680cf04f60f4451389470ad2160c0a1862d0f8a296444841338c4e080c63e8a23047200041d288cf0a721b4446b88a500561564173873d0dca1d84168824102661b142b485830b2e18b43e280fd14b20a7c4138aed051e19143028a2904750a3e3c487c90b5a173c2ea85d711a22bbc28d8cd1021206dc4484133847214e4139828f06a2209c0998940914b0b440a9827b13c50e96101802b0ab2189c63e8a2300021d8416882490cba114c471862d0ad20e9445288f512eb17242b0875d127714e45a448a5840600ac2ac865d04822292347c2030f3a1f7417386e5127a2fcc0da80cb0d1d0e96101802b0ab2197412083a5114a23d2474c8b9111223b2452c61711da27c4444c3fb15710e963b082d1040600ac2ac84530c5a15a4000865d11c6189c63e8a23074a1724655855f10c30f8c59684f08d8b14e411c886109d91ad6214889a8d2b1b9452c85510d69188621a8a5d028630c2000c02b040600042acc8c90cba22fa29ac30309b72a5449e40018a6a1364388876105a2000432e84530c5a15a42b785c90abe0e3c59d8b0d13e10e9637285c90abe00ac1018303191a24f41d2839d03620f92000c62704061b4439282d111ae2224000815d13c6188449d861718b900063b082d1111218b422b84590f121f2401582e70e7a090433e80010f8a132438a843314ba06dc2ac40018f121d8416888890c5a115c22c82e70cfa1a9434a86c50d1a080c46b87c90dca1b44120854904f6251c12681570002297457684da9113189c1018c7d0a6a1b4446b8bed108608e43c487c909b20b9c37282d1048215a42b7857d0af617245a486030a660eec13d88d10ac6251c26881b102ae1ad651e82b68a6b288c101c6110405136e266871486bb078435a84da84070d742e68203048200244738c8f0a6a1854478838713d1004e29e80130c490d762e6820306ba0abc2038ab1170d21861b78cb48fff24bc0c28ca68b9b080c30880090a76323a101c63904061854103c6491982003421288a48407173432686d105a209041018207111614dc3128273128e09340a980811009081e2e686130c9a080c44686d105a209042638715040e20ec13b877c840f092464186150206221412683fb010219fc44342038b9a184c17386e50da20b441208a3310f21d0c4a3824d02a6020433f87ff0efa201446082070f9a281c18982031279201629b8a691281081e2688a5911ba2eec47442038da2))))) (q (q (q (ReplayFast.packedGroup 6 0xabc0bc81e1021204940ac8a7d0c5905662bd815883c304e44268593043a0cc20bcc203109a0a7c005815305fe23ec11c87dd05ce1d8439282d1048206b44b288a70a0a070c47688c906fe03340bc836502b218b2044c2d105ce080c17f800b02a6005c00a86470c4e00041cd815b0da209040ff8273049a1b9450380ed00ee23ec4718155016a078447a85830fba022438b86a3119205dc33941e181021d842bf88fb0ae607820ffc20300020054313839b02721b44168824104ee0934040819b0076031200fc49b0009005600082030c4e311c1018627034a080c00f86471062005410182d10ec2002c0a9815b11c61b44120828b049a0204576808705ce078433f88c908ae12ac31641e182b6238c3ee801702a61bbc567817789a229644768a6711e900561018647106209e43b082d104820b9c101800b002a007c32386d11062021c576824d0dca281c189893d028607640bb8aa70c5905de42682390fba054c2b48b49007206bc017810902b215ec27588e282b3005c33d867d06ba1abc33887150802034200fc6470a0a0054005801704060b9c37287610e4a0b4412087dd1062070c464801f109a14e429988e3114e23b40ae815709a2131c38a836514ba28f4361867d188611644dc401f8406002c0e188c90a0a0b9c368876105a209040ad828b11c6021c576852d02ee229c47683b708ae00d431683b50766007c1bb84890b860f5c381838c803f080c00581c30da20904168815b11c61d8446482e70516021c576817708ae18b42b481530ae623d42788b2d02b2005c3ee81550a5a23b426886710d861b9462180cd0cea229c01a85051526201c363893d03fa07fc2e281b1000a06842b181310d6e17cc4a6863f08f6130a00ac00b04061d8416883d1002a191c00f862d03c223240e1c28904b6070c47141e184061f74005801705ce1b94168824108b2115c0bc82b518620764407417988ae116410187dd00160b9c1208435019e05dc42685390a66238c476815d177d05de3ee801702b61bbc471852d09a223b200fc3f3002a191c10188310fba0f4403186d105a209042b48629003e23240bc80cb02ee15cc2bd88f511c62e6429c8ad9109a0a2c1268081176105e6005801705ce1c4437282d104820ad4618863d062e0c540a18aab087505de00581e10ad2080c3ee801705fe0b9c407868f11ea010c5cc815b0c0608e4426401f8ad20a2400f85d90add0056323820310620fcc031800b02a60b9c37286d10ec20b441208a07062609e4063893d028607640bb801511c61df442682390d12181c30285690b96174431688f508a211242ac4177892e2b2200ac3f3002a289c276823706de2e2c5e7804a8017000410186d105a2278c1d2800b04f220c200ac599172e1692005c00104060b4436889e3074a05e4313800104060e6c3a281390016090416886d113c60944040834504e608e429c8593072200544b780df1761005609c80150b25002e000820304820b4436889e304a202041a283a51206189c1cd874504e60b9c372872504920abc503827704f203b403b884d106208e409c8351085a002c00ac121175d002e418813904720d445b08081000a25bc110801500162eba00ac8a711c6020400a80890d4a05dc28284df06ca20e20bbc1ad0c02332c59a800f07b5002e47184c711da14cc4fa89650c3607e40058176872304e41c88b60874b09243238c4c87230fcc513860514522cd45904345840600045e342ff8002080c31385eb188d000609580010c4e080c6314145910a108c44140018406020c00086e50ec20b443138241055e051430c84db11ea09e441882ff064a32345dc85dd0a6a15a4316845115950bfe139824902720d441a681f105fe04141a28bb9097d0d16117817984ee21320a2c6190482080c041802b074a020c101861711da1b444a3802b0406020c46488b907f6090438a814511ea04ac47d879d0fba0b9c38886e50ec20b4426881790c5a07842bc8465147a0ad4390843a82f3020c101802b119222e41fd82410e2a131c47186d105a209340408001114e05e403283250bbe0f0c6114179840600042288bb915962b22041c001025600ac17387110dca1b443b082d10482020c13d8a4f128e0d145dc84a30c2e186432d87d9118e23ac45b84d107f61c540a284c711c20e442ee8645060614d449e8bf30ad207640bc8a3c8723231c1fd87d902a600140988a7d0c5a15a40f084f108ca2cb42b281b105660adc1878a3d09060e4421c44a38256020c31385f4868b04ac04186270bea0c9403286d105a20904000812b04f6093401585df0c2e18641a280810c4e196c2f688c7116e0fec38a84c711c20f0e09c8bb1081a1bec3ad43458256196c575408384f600ac09582d10ec2196c463879905ce1b9436886270482251c12683450c5a115c22c80830cfa076415b84351572185c2f64083825600ac46384510f321f64040824114b2000410186e50c4e188438a84d70ce2020c4178139142e14041e18408868b04ac168865b0f321f6401588c704820b9c2b981330e2a0fec30c88b68267135c2ba8694825700ac101812b02661b141fd86190aa61e52099c76105a204cc2b4862d08a20004313824104920abc1a28bb9064a08cc2e782730945173e1a58be101f9128e3688a02868b1d8416881330ad218b4228800118d2) (q (ReplayFast.packedGroup 6 0x3e606987dd0052009c28280030f9a25cc39a86c9004a0fec20c80f1890a184400440038f7e000c076c41d0f91000e06987dd0a6e1f6429d8505004e00940148611000616cc27d87350d9213943e383fb090a1062074c41d0f7d034e21187be8167073c0e380b301a60e7c025406d86b222ea01ec06d101a00f44088007101604843fa80e9102a1954499880081d301b4308880c807b01b4406803d0fda04cc3fa86611466202a06fc59512a230e206bc0df0f8103462368ada80db1fdc06887f508461fec30c88150c8e193c03640d18ca6205430c854680db03c4408406985c225f407c863080a3035c025404f97620254556404d853e2b5a020c3f518be0c9c5dc800509820f34507403f812e2d8c0b48bb0807b01b44068069007e00f43238810807f01a4036880d0c9e202a01ec06d101a01a4026804f007e014401e804101a21e4432986510fea20044f98b330f1a15743f9406980da20340af87ef02561fd4076880b01d22044026804f007e014401e804101a21e4428b866b10022ccc3f9806912d627e20afc0ed101603a45d28810825703a440880ed01e3256c40540e980da203407487ef051a197c076880b102a0134027803f00a200f402080d10f22145c3d48777030a08fc03486b90d6e04ac39686d916b609a418e86190de21fec269841481d301b4406865f0fea205407887e9052a03a2078c80d084e18643fd40e980da20340cd865f0fea197440081390fee00ec07480c481db03b4408806d0cb62032076c06d101a03b433487f481db03c4076815988de259a078c0ed009a013c01f8051007a0104068879100da203428b87ef051a19a40ac87f502be27cc40440ed80da2034333880080db03c4408806d100224cc0788811000e202c09087f480db03b43fb4069809a013c01f8051007a0104068879100da01a413b84a681e304cc3fa819b0fee00ec078861506021daa0acc65b0cd2199c0ac881082c72924127415f80a2013c0268041007a00fc10a81a312e2147a0acc7f5134a2002099c64d0a51048632b852881d310bc07440f1900203b620e8a8481a3184c06840e9812e1fa2068c80d0fee186c2a3408999362fd2042c05b081501e609884b91732180a03bc2930d41005e11a804a802713a4275836f02c605ac3ab804a8013005c5478013035201dc47f88ab0012185430982c9117a0e1c47886250a2214ec47384c7010a21ac11f88170b5a157c2b08425156220d4203846f171624140f581e700f1021630988f111ce131c00988ff1156144430a88bd002e0e1c5478077001224644828577011213bc123840711022eac5c540138026002203bc6131156005c47f807709b2147430a88bd070e021443588f100ee131c26c8569151e002404482471102269c5d5899481131a4c39184df084a054c3d3408580ee23c42638569151e002411f8ac506c2101c212846f17162cd441a890503e601e63318c13112d01de47380770011005e004801711ce01de29d82c90c49010e0b1816b14ad005e547878308b6002426c8217156232c45c38a9b03a2001445e85670ad22d0c3a5401585d20efa005c5a50b3232da000c2d10c4e09043b086d10dca0b9c101800105fe002c0a98017002a240c3f288ff00ee2144158839b17da055412688e7010201e402180e901e226c407680850b4a18b441a82b518620b0c09c82050cfe22ac01d8a63119a02f4478809d09a22b9c0c283110ce21b7c55f86c30e660f8427c404380f21b4416882410002005403b82b1049a0204101890310a22fb4473800b02aa297c313839b05fe23fc3f2801702a60b9c3b0808901a219f452e87150afe04cc02140d188620ac4126808108ae18b42b4857311f222ac01d84f106da10bc41a8139017a108c45e840b005a02bc5d88471038a2e6411b8bd30c060f6459640898da20b441208001002a01dc158824d0102080c313839b0cfe233203cc20300021d1203bc001040601e403b874480f300041018627073501de00080150406240c1248c4d00020bfc00a88ff0016054c36882d104820934040807711ce102c29c8471128101de000801505a2002c0a9820305fe23fc3688241049a034403b8081047201e4173815d02ae02240ac883502720a7c4378391035a25bc09080be82b3080c00080150bf10346168824100020bfc00a88ff04061b9415a830301a1050e1e788348113066c3f280170e4a141412d85390a6623344738089115503464378752811323c41bf84d106ca247203cc00105fe005447f82030dca1b44168862704821d141cd823900f209344d880ed106a1cec15a40798002005410189030492313200ac20300021d14005801702a60bfc00082030dca189c12080150c8e23ec1cd81390112213411c829f0b260c0c49e8bf30286076403c88e302be14e43598391035a25bc092815901a2033c5b388c881a304e42c98239053e14e40d6839112de042435687dd0ce605dc06841598196232422d8b7680f31b9410182ff11f604e4426859306062fcc063829f04722d84005815300f2056406588c903860e440d6896f024a254a03cc6e5060624f40d88bf30406002c0a982ff11f608e41208079019e1c5446484c91352070c47a899b0ac206b44b781f903c5056600586e504060bfc47d8139109a164c181893d03b2050c5f980010fba0b9c3b082d10482) (ReplayFast.packedGroup 6 0x1ce308800900e6192c2c540738c2a017400a8bf680bb185430986110012300c02e845b185a03ac03e88ef1176236462088f7099e2dfc30988ef1466213c0c28a430a0a14dc08a84f711ca01cc434407d98061844309861500ba116c61680eb1466002432588af11a2210c53a807d0e5e1cdc37081210c7a07dc4138a430a6e27644e2892710b907de051828304dd048603e87330ee2184c02e845b0c22002432588d3054a23446018c2d173603ac11b846308ce18fc62a830302222cdc07082dd165101f630880090c96184c02e845b180630b40758a330ed2227202ecc030c2a184c308800900fa01740c58b0915f219fc3c182170102321c1b08bd9055e0384558841f088e11ec248800502422d0452a85e3037e08b40fb8b3f160e15a42508c410c9a31120fbc13b0c4a095412981fa8243107c0ee8ccf0c9a2a2444680f786f2048201ec03d0d8d000e01e800301ed079e001803d157d0526001803d0291006e01e801a83c700f45f241e1800626ea0ecc03d0b01074600186ca839f00f4001848c838b00f4001830e8387000c01e8a3c8377000c26641a9800629720d1c003007a16d20cbc003007a2a4a0c0c03d0006203a0bec0030cf105e6001867482ef00f40018a4c82eb000c01e8a5082e7000c338416d800619ca0b5c003007a244a0afc003007a1a7208fc03d00061a6202ac003007a015208ec03d0cf903fe01e867681f300f434640f5807a201a074c003007a26b206cc03d07ed0176203840b17b2017409d8b9480bb184c203840b190e0abc5ec836100fa300c30880090ad2168c02e8a3303ee0e0c54c81dd10f2192c3f580d90f0e233a06cc41f13de2764074844480fb300c308807d185a14dc0758a43080e102c3128bd9052e2a6203ecc030c2219fc3c184e517b22e5403e80f50b4a2c2203ec0f514f62ab4672807c8113184c22d8cb102fa00140e6806d0cfe300c30881730e36304459c81bb0ac20e8406c81650fa601f2036c78308b601b40b684e514f60dbc5dd8013103a1d74044406d80da320c29e862505362bd2036c78301f21e4c0368aae81f31e0c22d8af515622a5c54d8b990f9d0036212800c818713a41b7836d011213ac30886150c2631b407c8b8b155a102c5f380fb018503e6308861303ea07bc08e82bf063e17a2044c3e50ac2116c5cc808919ca078a036c61300da2e62076c5370b4a13fa061c3df095e12fa038c537054e01b430a861101860f7c2578070818712e407f8197186e012a038c537054e01b4312800707be130c00285ef043613a42758611001204cc139803b0c2a16b45c5840503ea02f408e8b07013a29840888071109e23bc51285190ffd01c6139868104061b6c135406d80760c0430a80070c2216b40318c6d025e03e406182730c46047c26184bf0bde116c0368bbb09d21d74596856480db001c3088009097e04ac30a8af90266130c2f785f707ea16b4076807102ea01b209fc64d117504ce66788a88257222c32688e480db01b4091c6bb11dd01b620f83790a261ccc3b88b8b038e07ec0c0808102421934186806d0c7d04862638855128a20ea038ca6102222e8420f80710c9a221c446888b110a220c26382d8823f187401d8301025e002423d8495024a048c08f80bd01b2110c088863f0ede1b4c36e8731195219642708c590a262f52076c00f098612fc1fa85ef07561ee45c540c3825e030c076862481f304bc14e8c91018603b62f98123098503a64c884de80e3215c4724067848e21f2014c12d015e02fa013c02d017d008e2b4838f0ac5007e24b801e80071efc01187dd00061f442118aa8804b019c237868b0e3a101c5b98a9d05f5008e00186130fa1000e00187c30c2a1f7400187c301da008c32787d88047008c3d5842f0f7d008e01180e90f91008e07c8071004e009401186df04e21edc014827304f60a0414287b30f761ebc16d895480530094013864716b61f844c587b28047009c01180290d0a1ccc1b3897309f61f543e685ad0b06180c2ff82250a721ebc14281a081f3009c011802907da1efc28a81210d0a1c1c39980f9071a0d9c4b983610faa1f342c1890b171613c43d98a6502a609ec0cf87ae8243009c01286df04e21edc3238b330fc103e628a802300521c1c571838c81db18643f240e988521efa069c1530ff9000e00187e50c2203a4069400381a6000c074c7dd00e314543df400380061f2432a87d9000e192c3f040038052009c03887c707f6009424284190e1e1ccc1b387d5000603e427e84c701da03a43e640f98052009c03887c707f6009424284190e1e1ccc1b387d501a6000c2d685b30fb203c43e6850b0f7d03c61b484a90bfe0fcc596855e81db00a401380710f8e0fec012848508321c3c39983670faa1c4c37080030c16131c3e683690c9219343ec87bb14861eac136827905061ecc4c687ae81a701c43e383fb0006009c01180250052034c3ee80f108321c3c383873312e613e427d87cd099e16b43ea836909d20d8430887e50b661f642ff83ed071a1efa074c13f0fc101c603880d30fb901c601587e5000601c407687d901d2000c52186570f7503b633f808108b6001c31287e104e603a45a58a430f661eec37a8959132503a63d584250f7d01c607487c8800713cc01380290a0a000c3e684c712e61cbc39287bf01f21f1c038878301d9))) (q (ReplayFast.packedGroup 6 0x208200ec00d1481001e0038247022200c411f8615001a3022003c0070c2200340754015883a2282003c0070c22185400a800d137a00243098059008628e400e82b90c7e1dbc3b687270e621cf417c806d0caa22ba036c2f90572182403683fb117e230c462841d0a0e15ac3d68af116be02b2036c8dd1576227a021c059000e010c51c82b880b318440048303062601a408840438c22185400a800d137a00245b48613003a28e44f7401d979a11dc4ff89510b4218c2009c11f01f1003600a8613001a007429b807300b2004c641800b009e13a42758ce506da07bc046860100e2102a009c05900e6003400e85370c4a09cc00380150c22002430a861300720a9c00983690b4a11c42058043020203ec26284bf07e617ec23d84af035e1bb40bd811108862c0c3a486db0b9a331a02cc073001a185443c8cc70c2a184400a801d00da003443c8a33000e2fdc02c88450a6e189413980090c2608fc49786db0dbe1b742e687330ede044404480b71132226c2dc8bc080b3184c30a861100120054039806d001a21e451983130222022405180590e6e02dc44c88a30b0a133c30740b7816e20fc4d988b4814708fc6634059801a28cc308800906260444044887900da01cc30a80a310c6133c02c40a38dc21a1c0068a3310f201b400e85370c4a09cc30a80c31132208441e80a3158d030e0068a330c220024189811101120c0c43c806d003a14dc3128273002a185430980b7104620fc01a81850a32067c0d08153044a20145938940816f16141bc8bd7084a30f4267882c811301cc006801d0a6e0054078836917761d74061406d801a184400380090c2a184c47788b311421aec43c806c80e700740068a9701d90076309801d00e608644158615011222ca039c00d003a02dc10c80150c2a184c039853f052e141407b818502420d6c12c815303d2040c44c889f10421614263828302460674112834b06a60c0c08b89b501ce2352091c61511321ae435b8c2b0db2044449081f68207003400e80b700e60a5c090825903d2054c07b81850a7e141410c8a97000e185408188b11176208c26380350506067c19a86b90d6e0d84392872d080e2d4427b8c6513ba22d2090ca97001a0054308861505de0bb40688937022a04c41a4818d095d040e0c282970c22005400486130b0a0de42128825105212142638973187a1cbc39a8737048e1c94364868702221064350826302a62a341c5819e81ef003400e80b70432185442240b78a7a0a6c3124073801a007410c8611000e002430a80b700e6333c5fb40b7801a001c30880090c2a2be2039cbf7084a193440f401d8c22003400380090c2a184c00e8c8310f204ac57c8133024601cc340886880e70de4308800900be20ec326884e80bf131c4938cc2803b18543098073001a017c00e83331466049c1fd8cb3047e1d0c05b8821105220641bc84c7187902de11f80a3016e131c30786e104da10940c2883c816f109444f401d801a017c003861100120074263812a803b040c00e8b8b08a2003430880150012184c05b812710aa207c24283fb047e2d3434b830308861c644e88afc816f001c05b80a30c9a20ca05bc30d0241017e003861100121854458885910462be413c84c70c2a001c45d8611001228cc41f818502b6143405b87970c5608a200ec00d0c22005400486150c26101c1b0805f003a22cc458888510b221e45198823107e06140ad850d016e2a3200ec6130c2a18440048015001a101c1b0840b0102017c00e8c8310f22234445841f01ee220a00ec6130c2a18440048015001a101c1b0840b0102017c09383fb1532007444688551116040c40f823f098e028c09d860e803b102c54c86130c2a18440048015001a101c1b0808100be049c00e8a3319660fec309813f011220aa09fc743047e04fc05188191052056c2638adc827f08fc09d87130c1e10642638379113d04ee11f861100121b5c370824d04d61fc4163830305820442093c00d002a185430988c11186221c42d887914661d0c3c78841030a214a00ec47b090a12fc25d8887027204dc1fa801c80bf001c09f830d000e017c090c64d11de23944658869098e0fec11f820d1251017e19980070146193447788e51066131c64181dd055e11aa006c611001a017c58441159716044e627804a80bf017c560817108de18bc31985910731017e02f807d958211bc5ee87470c5d017e02f800d9266003415186150c2201f2044c4251141003649986110c2a00340cd803b060201f65fb8207001101ce45088b300db1094415405d91361094412400d8c2a003441f803b107a10941808818801b189428289330a7618440048613164a18544e180150b1a14c424283fb06f2003432485b311ca044c26387350e661b243b884190c7e099c16c400d8c2200245928615001a270a00ac6110012017400a807300da2c2403e81150542022431241159096192442740898c26017400a861100e601b4584845b19621e0c272879b0c46273c55883cb0b56179c5c381f9041d01f602e807300da184c0cd807d00ba01cc03686150c26005430885310336324c58481150012189429f827315ea0da419780890c9216cc530877b144a1ffa08aca4300fb13942a0407380ba00543088c2d01d628cc03982a314861e4c01d891f143e049c09d8005080e04b46388a831735) (q (ReplayFast.packedGroup 6 0x17c42cd897912a211d409b834f0982088409283e9000902b600b805d0be2001c4648647119a175c2ea8bb9000a0aec59a890e80bb226c05688cb08de02cc02e80e9000e150c05688cb0c6e030c1fa860706922b6a02ec0071192017405688cb08de18dc17080c30472005c110813d01ca0cec0208c78827b02b4465833f187103a600b85d1026202b4465846f15b6030a072ca21018502ce05681e8813f1fc4050809f01b102b600388c90c8e020e21180ac80a301442af4017802e232c041889b000e23243238423119a1d34456405d90de10bc41240178106005c463805d01ca03a405984b70bf60d3a074c0e5002e231c09e81ff0c6d039600b88c712a211cc1fa859b0c060d24262405d80ba254423983f50b3613041a4860280bb017405989790bf6284a059c3f516e2030c2fe80e480bb04f431b8bcf12f1005e07488c50166232c041815910b6001c464864f119a269430c86171182230c02e801710820a6428f4017853e005a02ec05d1159005e00b80470092045461940e9816627cc46540b3800e196c4644051839a071c0598005073a0ec4028401792a2076c1a58137002d020e00388c90106233407481f283ff33344bc40e981062334074895b118d07de18f89e481d3001c32788c881070c0c1918327064a2ee44398005010603a41f789510d1503a623783251772130419f86328107001c464815910b6232c04186db13aa07dc5ba80e883ef001c46483f30cb6231a0f9c647119507c600388c90c9e231a0f4c9a5119507961f983f5000a0bbc6348325046632ea0d9c23905260d2a07fc57b01fd056600388c900ea2334323815880eb186403a88ac82b30564465417792be02120a6c2570815048609c80d119c1030606088be815b02b445640e98c321e3a060c0070d6a2322056c619119901d6015800700ea232202ac31d00aa1bca02bc08d0155007605180570182028c07488f50c2e23b464685dd00ae0c8c033887d064a0c0c51c8901003a131c47180ad0b0621342b0855f036205341ec88db06820964433401d805624044bb88c90146323407488f50c3222e41fd801d0bba015c191887d00ce0c0c09080238c1e1a7c34b86eb0e161d9415984390c5a06c401141219172028c46b82d110ce10845ac883081d300ac46480a3064621f40338c8d07a20c0c46b879d0366186445c801d07f604844ad890112ee079438c873f02ee1154074843908760b4c31585570726033407c811f0b7a2ad20f2c02b11920fec19180670d2d06ce02b80a3018302645f540578182015c47a8121899e2ad202bc0c101460cf464686170bba23b402b84c717d6238c2c181208183028c19e82c7005623241918c8d018223d430c85dd11720fec02b890117d625dc09085690c5a00c43af41218c060eec2af405792a2015c50c40c18c320b1c01588c901460c8c43e8067191a0f4418188d70f3a22e400e83fb02422fac4a882f1075e219c060860f0e161bac22a8c0d056603340d981b50025048601588c911720fec051801d067a0c8c033887d191a175409089510b360fc2090c2c711920c0c3ce890112ee1a5c0bb40a391ae224c63e852f05d604841638b3110fa07a43178b8f16aa15a455088f5174a00ac4648b3b0c32219c120879d11720fec34b84b302ee0c24471886701821c2c12086970c1e1e740bb80e901460cdc0ae81e483d32e94598887d13f611e42ce89ff03e207ac30b88ed03d223d426781f703e5028e43382410f3a030434b870b02ee1154051843883ef063419641f3974a185c4768867048200ac46481f30b5a229c65a850505b227c20f9c23b0c0507a62e48b8c83570fec4f8411787e60fd461482ef0e3e045c09b896f035506de36a872915c6138a0cfc00711d9062e0c5861111da04e40ccc82b085e22820c5c325064e00141f98bb9098505f611b85d282e308fc104413f853e28aa09ecc4913f904ee11c8c12826705f4353412f847e19b4497412b8d8205aa093c3270b6d048e5d98950822711bc08081f9022504864d58c7c82071af44ce40fb898e03de13b879681e3180c1f983f50bb60012056c5830a72157c1ec85fe8133185c30c86330c6215a451c80990d160c8c033887d11ea23ec47685af099e00ac46484510f3a007445c83fb0d221a5c3a0871901590266345808b11ae03c44338295013220c2078c08b079a03c4471847912b903c647a88fb11da16bc267856909b2141c50285a703e61bec078813d053e21344ab822881e317943bc8644812730640498c7481db20c455b89f081d72e445fe40ab825e02ac05e40e7850624ba061c9510c6d000e0da81b3000502de0318061047a003c0cc40ad81d23342051c3070005026621089f0811306dc0e14073812e30fa038c007120101b604c87cb009501a602480471559017e317863108ee2542021c2b90085016647a827b10c5010e2d888f48063019c349401d91ae22e4215847d0056232200ac9cd193e2132006c32300d1001e0038611002a00340c540158c22001c0048615002a22ec006864b115d00560068007002a2fe44544015803a1844003800d001200540188c2d0c9628cc41388431486227429b837900be233a018c00d00b100560068613002a234200ec01d0062010a02cc421084a2272021c00d000e0faa018c00d0062227421289c5104d00c620e8421138a) (ReplayFast.packedGroup 6 0x22631c836f09ce022411c893b054617a41108a128113139c0a98639033e0dbc1b68203041a14640c289df0e6e1a1c04486010bd208841a7834b026e04e427f81f28113089411b819d009609cc047801480c30dbc1b6852d14c62874098806108e22e2c20282a309fe08dc672803b06a602ac0f94061943a04c403084bf098a1de450485f704720dc40a585028027080c065826706de037c03885730aea08242b482c71746030403380890026182426a84d70aa2153c0e182b70dd21c2c314843e81130dbc06f807105de07045d180c100021db4101813d055a0024205816514c6067c62a847b09762b2c1f98a9913d60a12009c36f1746019c0f2856900260024179819f011212645dc81d70bae183406b408983ca02240b68619084a075a179c52d0a41022643d87c107e607d413081190c89004e1b780df00e20bbc0e08ba30182000439786db00ce0b1c0f282090ad2004c23d848503ae022404e841b0c360dcc0cf838116fa0f9c06bc93b041902260e082710fe205ec139801504f214e411c80d702d9004e18985730aea0224314801284cf032c2b48b2b04cd0b26105841d03ad032e06581e900110a8616481d680d708e40358964840b14e44fb40cb81960692095c2050255048e1b684e881970a8405180cb014e15a409186348543028c4ff82f30ad2256c15042c9883a079215ac5050a5a0ad2081c10309d50ad64ef819e856718c431782c912a1032e26c82f904ce256c05140138b7e15340098bb5056e0acc0658180811318fc5b4876d08021b9415a808905650bf61448c8b002d0bee30d81d6802716fc2e0854b087a0334065801283a71c4437284550196074a17cc20303e215ac05342eb840615b40f84281899e16ec4a5427d8c3221645f781c082030a0413e820c817f0a7c1a98101017d0ba61208cae8293182c0a4411382262caa028cb5d00a10b9e21884ae85ab10c41d54017889a005a169c44b002d0b36231801681b7036c00b40e181c2005a164c469002d0b0e24a80168577124400b42b9891e005a158c461002d0abe22e8016855b116c00b42ab874e005a154c3a9002d0a9e1d080168227044c3454047808e1e02152ca3b03ad0a2e14587a2854714e41d642a18c620862045cb35011508ae024822a853b28d40cf429b98c2030214cc5ed033d0a5e5cf81e4851f217c053428d989a0022145c7df00110a262238016850b112400b4007800e2a0200ec0070039028e00380a280b3001c02c40f3800e03ca00ac0070029026600380988063001c01840ed800e03b2033c00700cd00f6003803c84ff001c1ee4277800e2a82086c007021909be003892284cf001c3b14263800e31ba130c00719190846003821084b7001c16a4257800e318a12ac00705d5094e0038c4684a3001c1cd4249800e3032049c007012509160038c268477001c156422d800e27b210ec00718f9069600381a48433001c5f54217800e288a10ac007148d01be003806e841f001c3cf420d800e2132105c00711ad0826003879c840f001c4494203800e23d20ffc007055107ce00382aa83e3001c47d41e5800e229a0ebc00711710706003886682db001c4184159800e1872081c0070a89029e00388e280eb001c2a14073800e143a035c1af053e00e2007c00f19bd00ae0038906804701cc5a5400f800e18640078023028a224a011c5c90382186400788f30056040c30b805d00d6008c43f406b8cbe001c2e481c10c32003c479802b0206185c02e887d00470c14011405d800e0172015c617000e00ac30c805d994223b2015c303001e17240e0805d065223cc011c619005601d42a4806b08a207c4003879d00ce22e4453889310fa240447183fb0a160de416584c70e2a1a4c34b80230e5e1c8c3af86e70906121c10583650c5a0ad408f857d019603e2035c007005601d40ca80b5096207940f8879d00ce22e4453889310fa240447183fb0a160b2c26389b502b21c5434986970312061c05380a50dee1c8c373836505660ad4065816d0d6203e403581d7067105b635f816d15aa132a0f8c14503e2108c32f88a883e3197c45d41e5800e03cc5a5819483b7001c5d4827f112506560038ac880bb12741f984bb0b92003c24e805d0659003e0038195001e185c59183f30b92190c0e08543051e18120cac00f16460fcc321823913ce287c09b84c2801f17244ce8233001e26043e78b271761003e00385c9133a32ac5b68c5f093a070430b86190056076c2c3855b07560c2c00784410329076e00382330c0211042a141c18b9200ac2c181db0abe337c0e0893b03e232ac4ce83e3093e2c4c59681e50efd07c62e48cdf0382160c32182cc8383337c2e485830abe076c0158bd107e62cb40e08ba7000a0cac62841c199be17242c181db17a20fcc2af802b07ea0eac4ce81c101d107a630c80071801076e2c18c7e80a301442b041cd800e26745f541c79732334a0dcc5d7000901ce48583c900e62d8c1308b3f05f905ce213881e82b3091c57f413d805601d2001c55700061552095c12b0371044604d84c081d3157c488839f0f16012a069c241019a1a5c64c40c1822221f2004c009120502ce1228172815b034c275408382f2071200bc0c1000e232444d8083002e221c0038653119101766698b8a802f005c03a88cc802f07c400b805d016602b446540b38bde)))) (q (q (ReplayFast.packedGroup 6 0xc51c80710c36067c070813912aa21bc1638027051e00a430183f507e62e8c02982b9097e059c158892480a7079428584c703820304000872f10ee1b6c1818413047e082405a80b7019a1b9c34b80d900a6171407140d98802104c05a80d90212303c00240d981b2057c13886ab015103360e080c100021cbc43b86db0412092449e80cd0362038c2b185c505aa057c1aa86ab01b202a413840b78806033c4c2402990de255411c8b990b9620dc24d83210052106c5ba8be102ca02dc2f981ac804f04e401340e181e6000c51c825080b30aa42af40278a72009a001c61b051a016404580f30026104c0e0823f00c2067c00384cf034e0304001862700020b440d2864b0eda04e462a847b097e114431684370ece1d7c3a086e30aaa155c08683d3036a073a001c1050116011c030801501e601c4001813901c203944374003820a03cc04580710182005411c804700c209cc0018353069604b40dc40038116082c079807100b2067c14680070026082402382c705660c4c267847f18aa1db4372873d03a6281c066800283730cfc21683310c6e0f145e241a7811604140798015047209cc0d3896d00e1069e146801501e6041411c804700c2189c0d2813910de07dc18f813f87be03c208ac65503e1044615581f6820b0414023805f01e5041604581e503e2070411f8253027a041402c81510c2e1864397819f1112075a082c06101e6022c03882170272094c0f281f1038208fc023801504e6185c0cf8511022a04141308b850c860f642614105869a0d445f08235045e012c0e68bb9020a1774088411593e2185c0cf8619027a0c8c34d8115069a0d445dc85ad17460b645ab84c7014e04fc0d384f082a3185c30c819f14fe075a09fc69b06462ee41a68ba316ae13a208ac69b0646267416440e3931e13dc27a818903cd009e09189f7011a009a070cc130c6e08d44fe405181c22e64028408b84f6022c434827d0187191c435408b84f6011c03080f3052e10a442e813908de101c5ed80c2808f03cc00a8061008e022c079801500c2011c0fa809b827203440de804a811708e466f813f04a1018607180610381011e00a80f30116024c09c804704a5022e045801501e6186404d8aa5005607d408a409b827a026c30c81d707f6022c0f281c1047e07c40798a39041e09dc348873314fe03f630b819e813709ec14b81bf013600540798139008f07d44fe8151008e0f1c025409b84f609f45a7408b852e022c13d80e3013606e42d2409b811609ec07180fd01e6117c04d81bf8852217204dc139037e16842cf809b02a106e621481bd10b9022e0dc8595038209e40b6808b051a002c0d241b98116094c0e0827902da03f400a80f304e625742cf82f5037211d4609822f000a026c4e341b98126022e07980fd04c2070413c816d002a09cc0f4813906a2022c11780051772199207ec01501e603f413e827b04f205b40dc849d0f8207d611a81f9182506e613e827b03d103f607e81b90962024a0dcc0fd01e606e413d845f10ba26940dfc65b10d106f60228cb6837303f40dc895d04a506e61058045038209e4027816c81fb00540798273047214e42ca859701fa06e40de81c1041609e41c8816c837b0054079823904e6038c13d839110b906e614684b1034903f6139827d0baa09ec07e860507e600720d0c2391692289c0dc418d85ba0b7c55640e592a20bd417089790df20fd42168bc5170603920a8c9fd098904fe2cd897912a204fa02dc05b152e05440de8aac82cf0abc158804a829704840ca4101945e0652076c233043e180a06fc2330436180a01ac03505060682034c53900d1035e07082c305a5032e1f982bb098102b618c811e815714e411c813112f6174a042c2ef07ea2dd2034c2b50419018613c816c8027032c2b4826700c201a4009852d14c6048c3da816700b62ec2009c06900c2004c13380cb0ad202ac03380ad02de059c5c58a7b010902b64c6823b05c60b943eb40ab840601a42b480cb04ce004c0308b2b00e2081c0f280ab01820b2c4c68305033e083408082630a32061436d89390dca315a055c19f040e07944c6820d020214640c280ab01da2d2c04b804f08da1f8a055c19f040600241088007127101a610185690196099c0098061165601c410381e503821934004813d047e186430b81d7033e0fec30684cf0d2608343678539015901862b482eb00e22cac065401384ce032c00982eb134a01c2009c267019601a42b482670026032c03084f103ea059420840619026067c030816d024204ec27881c1041a0054044c23f02a604e4203840d17160204506824f06061b3c36c892e80c3204c0cf820300c2075c206878b010201b40e08619047e09e400484f109d20a8c0a98505041a093c4a189de80c310940f2401384ce0dbc065856900260184004808f13ce243c044800509ce175c300408f846e08cc5c5804b177204dc25f408993ce243c130800502320d3c32284b7162501861b78061033e07941018639000e0224047820d0a3206144ef87370e661b843b884eb0156037c02581fb01ae101460b81c1002a08fc4978303069e0d2c09c81f281af035c098813902da0a0c3fc80c1037e03c400285f3031a12ea06fc13708e2035e1a784bf060626ba055c2370bfa2e2c66687d6811f04ec29c8239127600e42f4821f035d) (q (ReplayFast.packedGroup 6 0x6e600681cc836b003420b41ad801a0a720d3c00d05350696006825683430034129419d801a08720ccc00d0431062e006870882ef003410a4175801a1e820b8c00d11ed01c6006807082cf003444a4149801a21a20a2c00d106504be00688fc825b00344774115801a2362088c00d1209043e00688ba821b00342d440ff801a213a066c00d10fd032e006825080a315f407f401b8036072430c800d0036239432388e6802f01440658111002d006e00d8c73019901e6203840d08a2020403c40cd801a006c12840cb80a2336416685870195006e00d8619022a033432d80e4819b006c06681150c32036e32f8144819b006c06d827d022a1864066819502720a7c4378c5f16462ee41f98b74819b003c2b7810d0c32033439786db0d720ccc00785eb0a1204b441f88b502b608a40c1872b057a1b5c11f812f030a16ec12581df04da067408781d0825b131c284813d07f6108c486883c819b131c09e872504521864066883e822b003460f801a821b003414c800d053a062c086886f03310436006800f11de15bc4f7813d0a46211c30c88b307f6243200dc00d04a6003400d8214819b0fec1de401b81b6059c00d88ab020a306a00dc16710d61e940a484c70a1204542a4801b0472043409686db115610bc41a813b027200f4437811314c20b1c181888113aa09a404e8187175e02fc040804b049a075436a86cf0e521b8c3498365080203320b3c6470219057e30180f107ea28420a4c10d01b6191c47840e1943e11c409b82df01c212fa08ac0db022a041406d810d0c8e23c443587a50ade27bc00d8239025a1b6c455842f106a04ec09c803d10de044c1638303110232044ea8269013a061c5d780bf0102012c174807903aa06a422b8459023904b600088810226050a08ac10d0c8e3072089c13b007a2e8a086c00d003621a44828253042a22a4086872f0e6e1b44370842f106604ec43782c7060608fc4ea824d013a02045d7410d801a036c079810511de142408685c5089d043600688a901b623bc28484c710ee21a4089800d098e1e8436d842f106604ec01e886f058e2e8c181823f13aa21fc134809d030e2ebc040824d0d9e1b8c08686928227003445480db11de1424263887710d21e8436886e5085e20cc09d803d058e2e8c11f824b10fe1c540ab810d82ea281a082c2ad05722b2c058401b81b6006c082864711e2214408686b90e5e22ac1458389122d0436323885102b623c439286d1045218ac4e94099973217fc30083f301310416061801b801a036c43488ef109e25fc48284c70ca6193c082810d00361cbc45481dd070a2df200dc00d109e23bc3d087250da208a454683b9003504360068549109e043436d8010821b00343d087250da208a45468a5f13c60ee416781d8820b0034482865312fe036c4348523020a1cbc6294105801a041447b884f11de1e8439286d1045215c400d4105801a23dc48288ef0aba213a00dc23f00350086535802081b7185c06d86470ea103d600688a8817302e425f40f3801a3082072c25d116d038e29985690ade171c5a440e19396007a06dc00d1152108c51b40d987e6009e09b8026813308cc002409384ee0bda03ec127034101e612686830c59014606d8a1f00a1017e168877d06261b4c0a44043982a1b3c3be402785be03ca012c079069d003607a800d01ca017c0eb81e500be107403e820a801b017c0538043033e131c03980e503ae08240f8802501c6004c10185af004e002409e83fb01260704001823f13ae205c38a8691158a00341be837b0db61d0406081e315e2071437e83568127017c01282f10131009e02f8043033e038c10180a701ca075c31c809300be07c42d784c7004e0092021c0e50056017c0128617001203940eb80e104ee010c013c0d908de0fec242897d004d039607280f592b60092079c1f7069d03964c4861900be002402f81150415017e012805f01ca1a2c23789510796044c20440e598e6262404940e394720092058c28905a60d7c05840e193e6009206cc02508de25f44f982b3134a1a2c0fc83c112a20bf420740a994ee155a051c1790d5205ac0548170804b036407080250145038606c8c7301b2009630c802481b309fc4d082548167090c05940cd848206a40e186c3044e0472065c2a700a2005a012c0250329022e0d4815e80c3079402cc42502d9011e0bb804a8083001c289819e807b04e406840378412057c01e80f50e022acc27e8519006d009e060806716d500562828533121a0832001c0030056009c156808b01e60414139801500c2255409c8027027a21bc0728071038201045d180c100021cbc216804703ca0a3400181d7019621d449d819f051e144c0038059004212fc161840903960232065c08b01e60414139801500c2255409c8027027a21bc0728071038201045d180c100021db4181828d0b5a2b9431f4041855e2f8406581f6804f005407981050472022c0308273004e01c4066813912aa21bc4a8804101c90336001802a804f022c0018027018203cc00a8061020a09cc015813912aa03445d140278116000c0eb80f3002a018402381c1020a009c146848507f60004386872f0eda0c4c31f85ad10ea2d2449d81e5033e14141478379098e13e41328418804f08e401589e704c221ba001c619002a03cc08282390116011c0308273051a) (ReplayFast.packedGroup 6 0x30c01480cb001a191c4788881190222ac00086db0cbe10bc44b8423106a04e445e8b8b001608dc00b853900762144573809d125e02f41818405141a13c200bcb8b002e33940918607144e00b425a8381083500a60148c1d0c8e03ca035c19502020fcc1738aca805305dc014886b00bf191c0a440298196010c006805f11e204443d28881190222ac00082d10a2a1b6c397842f106a29ec4cb803d08160b54002802910ca020402981fd10a2050447c892f099e0ba414083110115017e02180cb001a191c06680f5080e29ec4cb836f05aa014c0b8805f00cb10bc0a2405f825a00a42ae80fe80a700142c18b888087014c0658043001a065457082ad0016102c5318865012a042a029c61b0087010c06540518a2e145441e404382b20ab420582b900860a241af80b90835010e15682b9016100ce0ca802980160814432401b8b06026200bc78b12d1003600686170036029c0cf81bd003601c400b825b001a003c1338277038208fc09e80a7003318640eb83fb158a0d8403c40178036003407e833300360034007826704ee080c0e0823f003a04f431c80a7041201c425885eb002e08340f2866f0a161dcc3ba80190182044c00a401985a2000436d872f050232fc08f831101a609a40c381a8802f08fc09e815b0a1a06ac53740158c320652006c00d0036002400e81c1014e01c42f5801509e605dc00b819b0032030411f80d90c36044c10182770136075c0b683fb10361a4431d831b06321d04212893f0a560e5408f87388033006c00c82fa802f083429281e4802b003400d81be801b05dc00d8009003a070405381a1002e003430d81d707f600a406080330076065409c803d00822e8c022823704560d3c2e981f70ba20fcc07886050ad2287c13b801480832e2c09c803d1746012c240807f020d00ce11f80c107f6029c03880e301b2044c101827702da206c53786910c760c6c0ae81570e82155c0958395127d00a600d861b03ae0fec242801d0382029c038820900021b6c30f87f102da0274052803d00320834021803b00be06ec240845708b2012c0ea80f88033006c0e0806b0039003600d80090382029c038819f001a080c00c820d06d61c8c39689de8033006c004800d03420074019801b0012003400382030026029c0cf84c70342005c00e81c100e2082400c80c1022605b411f804108a22e2c0ea81e500521cfc3b2851b19a21554316839305ae03e435f814712720c6c05640298da6021c0144041803a265c0fb801d0036070411f82390406029c0388041003e014c028891b189e0432029c3f5187501460898041003e131406f80ed057e08e416383471796054c4a78b508083265c25f84bb026e04c41fa8231000900960c8804a8033006c03881c100021cbc4e0876d0db6090420980a7098e08240f2828106ea0c4c020898f18aa02dc24580a2801b006c053819f0012068400b8071003a0704006820d0032075c1fd84c701f618ac486401980320304010c0e100ea0264098849b0642009425f4019841a029c0cf84c700e20b4407b400d8036067c00481a1001a041400c400d834208e400e800d01c200840fb815f173229b401284bc804301942e580f0801b006c00e81a103ca08e40cf8009002e0704053807104120304168804102da00f414f8c1310de0084006842d166a014a020c0010db61fe40c484c70e5e21dc12080a1013e05ac20083630d262b14367808700a1008600d80c100e2070400086db0fe20274168801d0472067c0538139007a0a7c565886f017e003424b8a1f00a5005e00e801b0382029c03882ad002e080c0498041013608340ad836b00761cac36b89470182035c11f824f0102065409c803d017a0084204409b8036007404981d7055a070411c853300d6030406b85d1143a2854302810d07e607b40fb818f000901ae11f8533047201c400083130db609a4135893102f602740b6806b007a304c0b28bae8083006c00e809303ae005c00981c1014e067c04d820d04521c8c39680408137005c00d801d012600ce01980c7018100ce00d81d70382029c03880010e5e010200bc01d055a006c0e080a700e2024c00b81d7018200640cf81a7006608340db877c8067171c00d80710382000436d801d0a661bfc30f809a8033006c03881c101820b4412081d7003a029c00c8759041a00cc0f28589084a026e04d816c8033006c05384c700e2070406080010e5e075c5af86b90482192419982090ad215ec019820d02b61df410086d50d9e1ca43718693151a0ff41ff812901921bf40bc801902fe26fa064c07103820304168819702d6032412441298efa1b3c371815b0af615f400086b900a2060407c86cd127a07840948ad08067006c05384c700e20704000872f03ae2d7c38286db04820074104823903ca0de428985ad0c76180c1f687f1084a078c04e816d06c62664019838c808301040f240d98b8e08e429988750c0a036450f41a78b8e029c038856901c6158410681b10efa0c4c36786e31279005e1568016804b2e2c11b82dd0049041600e80c782260652049c61b0209007600d81c101960664007823f04ee004c00e820b00e204f4229861903ae0fec34f80930e161d7c4c1862d018e0b1c16882c1034d06fe053819f037b142c0f240298e4e0d9426f84dd023a055c1b181a901661a5a006c00d0051))) (q (q (ReplayFast.packedGroup 6 0x9c01781ac80670054008402f805e0044007802713de04f432f886d111620ec0c282470c3222141fd87150db61cbc2f08802805f0044013819d005a186432f8173110900b601f80008053186400840278002004400f81210029007e6398010803b00041498c7302422a5c0ca8039000a000c24c811718ce096200dc259000100660008a97155a0124176816f0b4a08dc62581fb029e305c02d806d003e10144cb8abd097d005e000829501dd004600080cb00220444327812f02ee048401340118002032c0bb81a10c8e04840a14005800205a40b08b8b008d000e000823902420a4c61481b3130e0fd42368961029a04c44cb8603005e2f2a000c005034a000c00086170051000600b819f005204f400281f1038218640eb83fb047e00041018ab90e5e05440f24001800200a41918017002200b400c861903ae00145c5801a800300a400b819f0c32075c00281f1038201c406080010e5e00741018a7f03c9007600b80c1002e00a400880710382000436d8241003218640eb800500362e2c030858f033e04e400e820d125e0c0c5068102803b08d40938c1304ea2a8a00dc1e5084a05b409c804f00921402008c017041600441504019802e067c014813d000a07c40e08071003a029c03984c70aee006430c81d7047e0fec38a8a6f0d222b14397815d0e82006c101826f02a216bc05487bd028e03541ab401b800a005c0f880290382006406084c7027a18640eb83fb047e1c5439780dd00e215dc5628361034608341918639066600cc0b6881b003616b413a84f502120df402a4033809a0b1c03c401980e215dc263813d04820b4400c402d85ba286a014c0050341005e00b801101e5009e0298144804b1864213810e8037068435e81b8802f001432d80e50023001430c81a0801b1864087400b88520452002c003000a185c00680710016096c002800f0026080c13e823f027a067c267801103ae0fec349875f0d9e24b2006c01101e6004406d800b800a09f400680110016075c0158617047e01840cf800f040604f40f2860d004a0832005c0050c2e00440ca802700360034008800504fa005c530805d001621ec01e808f13ce04e400b800f17d204f4267805116460d3c1638b73009628340f581190c8a267425a8223081621940bd80810282093436a86cf0e661b6434984f901d60fec201840107aa1e1443880830549009e00d800d002200140ca8025847214e4005807c80372424008c619000b006c00680050022032c013803b03fe06540128ae10a5a174403d81350b4a250402581ef0c01009e006800515c2004406582a308e200ca00dc00d01960014008801b032a2b84012813b16e60a8a012c52d0076002c027812319ca015a00dc0cb001a001400881950ba214b4027800b0589004630d80058036002400282070c9a01c2002c0050022032c0068195002f044c02f803b0081001600680cb0086004400d819f001207041048071008a063401482030026001c002845108e22e2c00b85a5046e00943978068804b075426787610da21cf43168cd10aaa0b5c0d88393072e07ec08e80b302a6139c0b14005831a01144cb8407000a07dc1b78233004e009200dc01b02ed00a62c18b99038e2d745d88aad01d2024200dc037183a00440658045006e003406580111156006c014818d171608dc0168b04806f0044065803700c60034055803b032a0106098803d02fa0102031c0370022032c006819500bf044c09c803d00762e8c02083f90b3208dc09f8004806f00440658045006d014e21780f4808b126c09880d1097e28c42e940378022032c006864701ea006c0c68029171608dc032802d82722d841fc834f000a007c3aa4029831a265c205800503ee08cc05d81f30695006e0c685390226005c4cb840b03ee2dea008c1770022030403881c100021c3436d8241033e002400d80430196003409881e50052075c24283fb06f210640ca809d01a200b411c80bf054500a603880010db6090424d8131033e002406884bf08e22914151820c802305dc00d80630196003400888f110d622ac2178835084600f445e849b015e013c005841b008a08f41c082a318960224428401180be006c0658043001a00a409880630c8e04b407a8423021e126c06884bf08e22e2c2d28237054603fc008855d058e05c4495841b06be08f46178c4a802303d400880fe8053191c066401b803603040bb800d0196010c0e081e500e2000438686db0482067c004802903ae12141fd8379083201ac0ca809d08e216940168539040a2ebc091808c805b291410640298196003402181c103ca01c4000876d0e5e0b44120819f0012104c0148451002e141429c820d005a080c0098007099e060c14089c1086e18b41ba863f0eca0c5c34b8403006d00b623885a517162e6456c83f3193a0012014c07105a209040cf840b080e29ec4cb808106de0b5412680530daa1b3c36982030026001c3a08765099e30542aa84330c59006e01680f50846043c00680cb008600a4016814902ee2e2c11b84710b4a03d409680170a7203fc00d82c700ca04e41a783310426139c044401b8a7203fc0668111002301941208175016a004436d86d10dca13444f1824d140e055406781331599005e5c5823708e2169400d86070c02289c2f48017097200bc110803906a228340d781f2805b) (ReplayFast.packedGroup 4 0xe0138002801701c4002c02900161292000c027000200bc002400b801a069400e800b004a008c484400180ee000201bca97000100be49a8000805b0b6c000402785260002012c001012e2d2c5d8811b0fb6097c194864112c5008e30c801d801a05da008cb1f000100360008cbd00170034005802d03b5002e006800b0fce009400584930019002e006800b004e276c006865b0045002e00e800d0016064c006800b03b60044005c00b001a1f9c016c001001a09cc5a5890b0792062a005c02f001600340168287036900be013806e80470a1c0a2400b801600340ed81930023008c000400b805e03d4008800a805f007c01784a4803f0004090801e805f00340178647052100be00f800d04e6000e000802f04722a5c0028003179610b44b7813101a22522017c001027221bc4aa802f024a0cc417783f50a4e2b6a017c001010a2552013ca870001007e0008a5300dd0046000842f02420512006c00d034205dc000801102962422006c6170019004630d800d801a00a4079400d801a08b400f8011002b0054012c001012e0a5409c80c5007e00ea006c02f025a009407f802702ce00440078171099e033409e8a7907f60032012c02f00220094000802700450096012814480670484000402f805e00a406d402f8066000414a80ef0746)) (q (ReplayFast.packedGroup 3 0x186c000c003032a00140058001027a000c0eb83fb000e0024103819f001e080c2678013004a00c4060875f059600443164009800a001c001801c800f00ac001c619000305dc00280010006075c00281e5002e0162001c0010032032a000c177000a032c001800100120034002800b033e029c106850d005a131c01082030026001c4ef872f0e4a1cf43a787b10aae054c1b081b10036101c5c584ad123607dc1a183f31459007601982448007000c065800d80660652001c005019600cc0b680c1033e029c263800900ce00dc1898003041a14340c280e70dbe1a1439989df1392080c2d68a1f03ca01d401a82250c01) (ReplayFast.packedGroup 1 0x1034a000c00a80010331000e0d080018002000c0ca40018002185c00f81768007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464279 : (runProg 6 (evenMask 217) (s2464279,get4 s2464279 0) p2464279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  intro h27 h44 h58 h61 h64 h100 h106 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464279 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3999,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),(R u57 Z2081 57),(R Z2907 u128 128)⟩,⟨⟨Z421,Z4089,Z421,Z421⟩,(R u27 Z1382 27),Z2388,Z3331⟩,⟨⟨(R u70 Z676 70),Z4165,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1533,(R u123 Z2629 123),Z3645⟩,⟨(R u27 Z903 27),(R Z1794 u100 100),Z2777,Z3914⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4020 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R u44 Z2230 44),(R u64 Z3070 64)⟩,⟨⟨(R u27 Z480 27),(R Z4107 u100 100),(R u27 Z480 27),(R u27 Z480 27)⟩,Z1419,Z2419,Z3390⟩,⟨(R u71 Z729 71),Z1563,Z2661,Z3763⟩,⟨Z976,Z1886,Z2797,Z3935⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4039,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1223 57),(R Z2302 u61 61),(R u123 Z3255 123)⟩,⟨⟨(R Z577 u108 108),Z4133,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1477 u89 89) u125 125),(R Z2485 u128 128),Z3519⟩,⟨Z792,Z1618,(R Z2696 u100 100),Z3806⟩,⟨Z1034,(R u70 Z1941 70),Z2821,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4057,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1321 u122 122),Z2359,(R u64 Z3278 64)⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,Z1511,(R Z2565 u58 58),Z3579⟩,⟨Z873,Z1693,(R (R Z2748 u113 113) u125 125),Z3874⟩,⟨(R u6 Z1076 6),(R u71 Z1997 71),Z2853,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4005,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1127 7),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u57 Z2926 57)⟩,⟨⟨(R Z443 u42 42),Z4094,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1386,Z2396,Z3341⟩,⟨Z686,Z1537,Z2649,Z3661⟩,⟨(R u27 Z916 27),(R u44 Z1808 44),Z2783,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1187,(R u44 Z2240 44),(R u64 Z3172 64)⟩,⟨⟨Z496,(R Z4111 u100 100),Z496,Z496⟩,(R Z1423 u91 91),Z2424,Z3424⟩,⟨Z761,Z1575,Z2667,Z3780⟩,⟨Z992,Z1895,Z2804,Z3939⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4043,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R Z2324 u105 105),(R u64 Z3266 64)⟩,⟨⟨Z583,Z4137,Z583,Z583⟩,Z1482,(R u57 Z2493 57),Z3534⟩,⟨(R u1 Z811 1),Z1627,Z2700,Z3830⟩,⟨Z1041,(R u70 Z1949 70),Z2834,Z3963⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4061,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u27 Z1344 27) u59 59),Z2363,(R u64 Z3282 64)⟩,⟨⟨Z633,Z4153,Z633,Z633⟩,Z1516,(R (R Z2588 u113 113) u122 122),Z3595⟩,⟨Z882,(R u106 Z1724 106),Z2753,Z3880⟩,⟨(R u70 Z1089 70),(R u71 Z2004 71),Z2858,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1142 71),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u106 Z454 106),Z4098,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1392,Z2410,Z3375⟩,⟨(R u7 Z706 7),(R u27 Z1546 27),Z2653,Z3722⟩,⟨Z937,Z1854,Z2787,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,Z2276,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z521 u91 91),Z4125,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1449,Z2435,Z3469⟩,⟨Z775,(R Z1586 u91 91),Z2678,Z3787⟩,⟨Z1004,(R u6 Z1912 6),Z2808,Z3946⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4047,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1294 u58 58),Z2329,(R u64 Z3270 64)⟩,⟨⟨(R Z602 u5 5),Z4141,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1488,(R u57 Z2502 57),Z3564⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1638 u128 128),Z2707,Z3839⟩,⟨(R Z1051 u69 69),Z1958,Z2838,Z3967⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4080,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u27 Z1348 27) u59 59),(R u106 Z2368 106),Z3317⟩,⟨⟨(R u6 Z651 6),Z4157,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1520,(R (R Z2592 u113 113) u122 122),Z3609⟩,⟨Z892,(R Z1742 u100 100),Z2759,Z3884⟩,⟨(R u70 Z1097 70),Z2040,Z2889,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4015,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R Z2196 u59 59),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u106 Z466 106),(R Z4103 u100 100),(R u106 Z466 106),(R u106 Z466 106)⟩,Z1415,Z2414,Z3382⟩,⟨(R u71 Z721 71),(R u27 Z1552 27),Z2657,Z3737⟩,⟨(R Z950 u91 91),(R Z1874 u5 5),Z2792,Z3931⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4034,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1207,(R Z2297 u61 61),Z3211⟩,⟨⟨Z554,Z4129,Z554,Z554⟩,Z1457,Z2476,Z3509⟩,⟨Z784,Z1608,Z2686,Z3793⟩,⟨(R Z1025 u5 5),(R u6 Z1924 6),Z2817,Z3952⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4053,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1317 u89 89) u122 122),Z2339,(R u64 Z3274 64)⟩,⟨⟨Z613,Z4145,Z613,Z613⟩,Z1505,Z2541,Z3572⟩,⟨Z856,(R u1 Z1659 1),(R Z2725 u61 61),Z3861⟩,⟨(R u6 Z1063 6),(R u71 Z1988 71),Z2844,Z3971⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4084,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u27 Z1378 27),(R u106 Z2374 106),Z3321⟩,⟨⟨(R u70 Z668 70),Z4161,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,(R Z2618 u59 59),Z3620⟩,⟨Z897,Z1754,Z2767,Z3904⟩,⟨(R u70 Z1103 70),(R Z2060 u100 100),Z2897,(R Z3992 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1122 7),(R u57 Z2083 57),(R Z2909 u128 128)⟩,⟨⟨Z424,(R Z4090 u100 100),Z424,Z424⟩,(R u27 Z1383 27),Z2393,Z3333⟩,⟨⟨(R u70 Z677 70),Z4166,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R Z2643 u113 113),Z3652⟩,⟨Z905,(R Z1795 u100 100),Z2780,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,(R u44 Z2231 44),(R u123 Z3087 123)⟩,⟨⟨(R u27 Z484 27),(R Z4108 u100 100),(R u27 Z484 27),(R u27 Z484 27)⟩,Z1420,Z2420,Z3412⟩,⟨(R u71 Z730 71),Z1564,Z2662,Z3775⟩,⟨Z977,Z1889,Z2800,Z3936⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4040,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1225 57),Z2304,(R u123 Z3256 123)⟩,⟨⟨(R Z578 u108 108),Z4134,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2486 u108 108) u128 128),Z3521⟩,⟨(R u1 Z798 1),Z1619,(R Z2697 u100 100),Z3810⟩,⟨Z1035,(R u70 Z1944 70),Z2823,Z3959⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4058,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u27 Z1325 27),(R u106 Z2360 106),(R u64 Z3279 64)⟩,⟨⟨Z625,Z4150,Z625,Z625⟩,Z1512,(R Z2567 u58 58),Z3589⟩,⟨Z875,Z1696,(R Z2750 u125 125),Z3875⟩,⟨(R u6 Z1077 6),(R u71 Z1999 71),Z2854,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z450,Z4095,Z450,Z450⟩,Z1389,Z2398,Z3351⟩,⟨(R u7 Z691 7),Z1538,Z2650,Z3680⟩,⟨Z925,(R u44 Z1814 44),Z2784,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4026,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1191,(R u44 Z2241 44),(R u64 Z3173 64)⟩,⟨⟨Z501,(R Z4112 u100 100),Z501,Z501⟩,(R Z1425 u91 91),Z2432,Z3425⟩,⟨Z769,Z1576,Z2672,Z3783⟩,⟨Z998,(R Z1900 u69 69),Z2805,Z3943⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4044,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1291 u58 58),(R (R Z2325 u105 105) u125 125),(R u64 Z3267 64)⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,Z1485,(R u57 Z2496 57),Z3545⟩,⟨(R u65 Z821 65),(R Z1635 u128 128),Z2703,Z3833⟩,⟨Z1043,(R u70 Z1950 70),Z2835,Z3964⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4062,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u27 Z1345 27) u59 59),Z2365,(R u64 Z3283 64)⟩,⟨⟨(R u6 Z635 6),Z4154,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1517,(R (R Z2589 u113 113) u122 122),Z3596⟩,⟨Z884,Z1725,Z2754,Z3881⟩,⟨(R u70 Z1091 70),Z2005,Z2859,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4012,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),Z2170,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u106 Z457 106),Z4099,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1412,Z2411,Z3376⟩,⟨(R u71 Z714 71),(R u27 Z1547 27),Z2654,Z3724⟩,⟨(R Z945 u91 91),Z1860,Z2788,Z3928⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,Z1198,Z2281,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z526 u91 91),Z4126,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1450 u61 61),(R u64 (R u44 Z2447 44) 64),Z3488⟩,⟨Z777,Z1587,Z2680,Z3789⟩,⟨Z1013,(R u6 Z1915 6),Z2811,Z3947⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4049,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1307,Z2332,(R u64 Z3271 64)⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,Z1490,(R u57 Z2503 57),Z3566⟩,⟨Z845,(R Z1639 u128 128),Z2719,Z3840⟩,⟨(R Z1053 u69 69),(R u7 Z1973 7),Z2839,Z3968⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4081,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1375,Z2369,Z3318⟩,⟨⟨(R u70 Z661 70),Z4158,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2594,Z3610⟩,⟨Z894,Z1746,Z2761,Z3887⟩,⟨(R u70 Z1099 70),Z2045,Z2891,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4016,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R (R Z2218 u105 105) u108 108),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z468,(R Z4104 u100 100),Z468,Z468⟩,Z1416,Z2415,Z3384⟩,⟨(R u71 Z723 71),(R u27 Z1553 27),Z2658,Z3739⟩,⟨Z951,Z1880,Z2793,Z3932⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4035,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1210,(R Z2299 u61 61),(R u64 Z3220 64)⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,Z1462,(R (R Z2482 u108 108) u128 128),Z3512⟩,⟨Z786,Z1614,Z2688,Z3801⟩,⟨(R Z1027 u5 5),(R u70 Z1935 70),Z2818,Z3953⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4054,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1318 u89 89) u122 122),(R u106 Z2356 106),(R u64 Z3275 64)⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,Z1508,Z2548,Z3574⟩,⟨Z860,(R u65 Z1670 65),Z2736,Z3866⟩,⟨(R u6 Z1067 6),(R u71 Z1991 71),Z2845,Z3972⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4086,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u27 Z1379 27),Z2382,Z3323⟩,⟨⟨(R u70 Z670 70),Z4162,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1528,(R Z2619 u59 59),Z3632⟩,⟨Z898,Z1760,Z2770,Z3906⟩,⟨Z1105,(R u57 Z2076 57),Z2901,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1124 7),(R u106 Z2161 106),(R Z2910 u128 128)⟩,⟨⟨Z427,Z4092,Z427,Z427⟩,(R u27 Z1384 27),Z2394,Z3335⟩,⟨⟨(R u70 Z679 70),Z4167,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1535 27),Z2647,Z3653⟩,⟨(R u27 Z907 27),(R u44 Z1801 44),Z2781,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,(R u44 Z2232 44),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R u27 Z490 27),(R Z4109 u100 100),(R u27 Z490 27),(R u27 Z490 27)⟩,Z1421,Z2421,Z3415⟩,⟨(R u71 Z732 71),Z1569,Z2663,Z3776⟩,⟨Z984,Z1890,Z2801,Z3937⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4041,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),Z2317,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z579 u108 108),Z4135,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2487 u108 108) u128 128),Z3524⟩,⟨(R u1 Z802 1),Z1621,(R Z2698 u100 100),Z3817⟩,⟨Z1037,(R u70 Z1946 70),Z2824,Z3960⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4059,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u27 Z1330 27),(R u106 Z2361 106),(R u64 Z3280 64)⟩,⟨⟨(R Z627 u69 69),Z4151,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2579,Z3591⟩,⟨Z878,Z1705,(R (R Z2751 u113 113) u125 125),Z3876⟩,⟨Z1079,(R u71 Z2000 71),Z2855,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u106 Z451 106),Z4096,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1390,Z2404,Z3372⟩,⟨(R u7 Z701 7),(R u27 Z1541 27),Z2651,Z3718⟩,⟨Z928,Z1822,Z2785,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4027,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1193,(R u44 Z2242 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,(R Z1426 u91 91),Z2433,Z3441⟩,⟨Z771,(R Z1581 u91 91),Z2674,Z3784⟩,⟨Z999,(R Z1901 u69 69),Z2806,Z3944⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4045,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1292 u58 58),(R (R Z2327 u105 105) u125 125),(R u64 Z3268 64)⟩,⟨⟨Z596,Z4139,Z596,Z596⟩,Z1486,(R u57 Z2497 57),Z3546⟩,⟨(R u65 Z824 65),(R Z1636 u128 128),Z2704,Z3835⟩,⟨Z1045,(R u70 Z1951 70),Z2836,Z3965⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4077,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u27 Z1346 27) u59 59),(R u106 Z2366 106),(R u64 Z3284 64)⟩,⟨⟨(R u6 Z638 6),Z4155,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1518,(R Z2590 u113 113),Z3598⟩,⟨Z886,(R u106 Z1727 106),Z2755,Z3882⟩,⟨(R u70 Z1093 70),Z2011,Z2886,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4013,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),(R u44 Z2179 44),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u106 Z460 106),Z4100,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1413,Z2412,Z3378⟩,⟨(R u71 Z717 71),Z1549,Z2655,Z3733⟩,⟨(R Z948 u91 91),Z1866,Z2790,Z3929⟩⟩,⟨⟨⟨Z161,Z4031,Z161,Z161⟩,Z1200,Z2283,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z527,Z4127,Z527,Z527⟩,(R Z1451 u61 61),Z2463,Z3491⟩,⟨Z778,Z1589,Z2682,Z3791⟩,⟨Z1019,(R u6 Z1921 6),Z2812,Z3948⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4050,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1309,Z2333,(R u64 Z3272 64)⟩,⟨⟨Z610,Z4143,Z610,Z610⟩,Z1494,(R u57 Z2505 57),Z3568⟩,⟨Z847,Z1640,(R Z2721 u61 61),Z3841⟩,⟨Z1057,(R u7 Z1977 7),Z2840,Z3969⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4082,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 Z1376 27),Z2371,Z3319⟩,⟨⟨(R u70 Z664 70),Z4159,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,(R Z2615 u59 59),Z3613⟩,⟨Z895,Z1749,Z2762,Z3889⟩,⟨(R u70 Z1100 70),Z2051,Z2892,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4018,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),(R u44 Z2228 44),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z474,(R Z4105 u100 100),Z474,Z474⟩,Z1417,Z2416,Z3385⟩,⟨(R u71 Z726 71),Z1558,Z2659,Z3756⟩,⟨Z973,Z1881,Z2794,Z3933⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4036 u100 100),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1212,(R Z2300 u61 61),(R u64 Z3221 64)⟩,⟨⟨(R Z575 u108 108),Z4131,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1468,(R Z2483 u108 108),Z3515⟩,⟨Z787,Z1615,Z2691,Z3803⟩,⟨Z1031,(R u70 Z1938 70),Z2819,Z3954⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4055,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1319 u89 89) u122 122),Z2357,(R u64 Z3276 64)⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,Z1509,(R Z2562 u58 58),Z3575⟩,⟨Z863,(R u65 Z1673 65),Z2742,Z3868⟩,⟨(R u6 Z1071 6),(R u71 Z1993 71),Z2846,Z3973⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4087,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u27 Z1380 27),Z2383,Z3325⟩,⟨⟨(R u70 Z673 70),Z4163,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1531,(R Z2620 u59 59),Z3633⟩,⟨(R u27 Z900 27),Z1763,Z2771,Z3908⟩,⟨Z1110,(R u57 Z2078 57),Z2904,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1126 7),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R Z2911 u128 128)⟩,⟨⟨Z433,Z4093,Z433,Z433⟩,(R u27 Z1385 27),Z2395,Z3339⟩,⟨Z682,Z1536,Z2648,Z3656⟩,⟨(R u27 Z913 27),Z1803,Z2782,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1181,(R u44 Z2233 44),Z3158⟩,⟨⟨(R u27 Z493 27),(R Z4110 u100 100),(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1422 u91 91),Z2422,Z3417⟩,⟨Z739,Z1570,Z2666,Z3778⟩,⟨Z990,Z1892,Z2802,Z3938⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4042,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2323 u105 105) u125 125),(R u64 Z3265 64)⟩,⟨⟨Z580,Z4136,Z580,Z580⟩,Z1481,(R u57 Z2490 57),Z3525⟩,⟨(R u1 Z804 1),Z1625,(R Z2699 u100 100),Z3823⟩,⟨Z1039,(R u70 Z1947 70),Z2833,Z3961⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4060,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u27 Z1334 27),(R u106 Z2362 106),(R u64 Z3281 64)⟩,⟨⟨(R Z628 u69 69),Z4152,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1514,Z2583,Z3593⟩,⟨Z880,(R Z1715 u42 42),(R (R Z2752 u113 113) u125 125),Z3877⟩,⟨(R u70 Z1086 70),(R u71 Z2003 71),Z2857,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4010,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z453,Z4097,Z453,Z453⟩,Z1391,Z2409,Z3373⟩,⟨(R u7 Z703 7),(R u27 Z1545 27),Z2652,Z3721⟩,⟨Z931,Z1852,Z2786,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4028,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1194,(R u44 Z2243 44),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z507,Z4124,Z507,Z507⟩,Z1428,Z2434,Z3446⟩,⟨Z772,(R Z1585 u91 91),Z2675,Z3786⟩,⟨Z1000,Z1905,Z2807,Z3945⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4046,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1293 u58 58),(R (R Z2328 u105 105) u125 125),(R u64 Z3269 64)⟩,⟨⟨Z599,Z4140,Z599,Z599⟩,Z1487,(R u57 Z2499 57),Z3563⟩,⟨(R u65 Z830 65),(R Z1637 u128 128),Z2706,Z3837⟩,⟨Z1048,Z1952,Z2837,Z3966⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4078 u100 100),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u27 Z1347 27) u59 59),(R u106 Z2367 106),(R u64 Z3289 64)⟩,⟨⟨(R u6 Z650 6),Z4156,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1519,(R (R Z2591 u113 113) u122 122),Z3602⟩,⟨Z889,(R u106 Z1736 106),Z2758,Z3883⟩,⟨(R u70 Z1095 70),Z2039,Z2888,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4014,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),Z2181,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u106 Z463 106),Z4101,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1414,Z2413,Z3380⟩,⟨(R u71 Z720 71),Z1550,Z2656,Z3735⟩,⟨(R Z949 u91 91),Z1869,Z2791,Z3930⟩⟩,⟨⟨⟨Z163,Z4032,Z163,Z163⟩,Z1204,Z2287,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,(R Z1453 u61 61),Z2470,Z3508⟩,⟨Z781,(R u64 Z1596 64),Z2684,Z3792⟩,⟨Z1022,(R u6 Z1923 6),Z2813,Z3951⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4051 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1312,Z2337,(R u64 Z3273 64)⟩,⟨⟨Z612,Z4144,Z612,Z612⟩,Z1500,(R u57 Z2506 57),Z3570⟩,⟨Z854,(R u1 Z1647 1),(R Z2722 u61 61),Z3854⟩,⟨(R u6 Z1060 6),Z1979,Z2841,Z3970⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4083,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u27 Z1377 27),(R u106 Z2372 106),Z3320⟩,⟨⟨(R u70 Z667 70),Z4160,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,(R Z2616 u59 59),Z3615⟩,⟨Z896,Z1752,Z2764,Z3899⟩,⟨(R u70 Z1102 70),(R Z2059 u100 100),Z2895,(R Z3991 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4019,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),(R u44 Z2229 44),Z3052⟩,⟨⟨(R u27 Z477 27),(R Z4106 u100 100),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1418,Z2418,Z3386⟩,⟨(R u71 Z727 71),Z1562,Z2660,Z3757⟩,⟨Z975,Z1884,Z2796,Z3934⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4038,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2301 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z576 u108 108),Z4132,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2484 u108 108) u128 128),Z3517⟩,⟨Z789,Z1616,(R Z2694 u100 100),Z3805⟩,⟨Z1032,(R u70 Z1940 70),Z2820,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4056,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1320 u89 89) u122 122),Z2358,(R u64 Z3277 64)⟩,⟨⟨Z619,Z4148,Z619,Z619⟩,Z1510,(R Z2563 u58 58),Z3577⟩,⟨Z868,(R u65 Z1679 65),(R (R Z2747 u113 113) u125 125),Z3873⟩,⟨(R u6 Z1074 6),(R u71 Z1994 71),Z2847,Z3974⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u27 Z1381 27),Z2385,Z3328⟩,⟨⟨(R u70 Z674 70),Z4164,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1532,(R u123 Z2625 123),Z3641⟩,⟨Z902,Z1768,Z2776,Z3912⟩,⟨(R u7 Z1113 7),(R u57 Z2080 57),(R Z2906 u128 128),Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464279 ok2464279)
