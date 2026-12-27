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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1720445434923302974) (lf 155653) (lf 155653)) (node (lf 127004935774371) (lf 11275378728) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421857) (lf 139103322218715)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 12214255633) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 141302345490649)) (node (node (lf 84628054144109948558278664) (lf 3506473) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1396149973103861782) (lf 139650191573046) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5436465227) (lf 16712016073)) (node (node (lf 12819112095) (lf 3391835) (lf 12819112095) (lf 12819112095)) (node (lf 106115557187757) (lf 138555109113976) (lf 106115557187757) (lf 106115557187757)) (lf 122610110881943) (lf 7584211049))) (node (node (node (lf 1122437) (lf 70927023841345) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582308) (lf 15436128358) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 15704342545) (lf 11879702699) (lf 11879702699)) (lf 114912455614661) (lf 9445746396616225063072)) (node (node (lf 50031738740763) (lf 3506487) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558553) (lf 126456722931776) (lf 35737953558553) (lf 35737953558553)) (lf 14966972619) (lf 7584178253)) (node (node (lf 53330676293657) (lf 3424615) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244527) (lf 53332287234073) (lf 1153054011731804336))) (node (node (node (lf 7379382255801213173892) (lf 70926084087873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 11274616839) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1459208065340948484) (lf 123710025195679)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 119856968712216) (lf 62125695672361) (lf 62125695672361)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (node (lf 101717107875993) (lf 123159664394326) (lf 101717107875993) (lf 101717107875993)) (lf 101553901283135817486237712) (lf 62129856897071)) (node (node (lf 2885984291) (lf 3506545) (lf 2885984291) (lf 2885984291)) (lf 106115691405495) (lf 16711885001) (lf 136904835801273))) (node (node (node (lf 1679533) (lf 141304224555201) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 15435874311) (lf 102816082649251) (lf 102816082649251)) (lf 56630687899719) (lf 9371950412022486253726)) (node (node (lf 118209782161559) (lf 3277089) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855301943827497320592) (lf 128654135607336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436448843) (lf 66528037642281)) (node (node (lf 12684861589) (lf 3195211) (lf 12684861589) (lf 12684861589)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (lf 14832672917) (lf 132507192090799)) (node (node (lf 11611218085) (lf 3359103) (lf 11611218085) (lf 11611218085)) (lf 9371810785588751483038) (lf 14967087323) (lf 1144052859522465978)))) (node (node (node (node (lf 1204359) (lf 17249067247) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 12483338298) (lf 100617059360931) (lf 100617059360931)) (lf 106115691323553) (lf 14832853149)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 12885426193) (lf 12685025453) (lf 12685025453)) (lf 8486466157489772093574) (lf 141302345474265)) (node (node (lf 84628054252200188107194376) (lf 3260715) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015777091751) (lf 119859250413626) (lf 105015777091751) (lf 105015777091751)) (lf 5302214727) (lf 136905372803241)) (node (node (lf 14966579355) (lf 3277151) (lf 14966579355) (lf 14966579355)) (lf 12685107357) (lf 122060287959190) (lf 62129856913457))) (node (node (node (lf 73735) (lf 70927023743073) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 16107217008) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933327044768) (lf 69825498701903)) (node (node (lf 15944596496403) (lf 3260687) (lf 15944596496403) (lf 15944596496403)) (node (lf 11745452199) (lf 16643981329) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 15570862244)) (node (node (lf 87421711769747) (lf 3440955) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136281) (lf 138551351017536) (lf 66524279136281) (lf 66524279136281)) (lf 16040845519) (lf 8389533773)) (node (node (lf 123705863954589) (lf 3391851) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211743) (lf 14564384969) (lf 1153054011328954544))) (node (node (node (lf 630801) (lf 141304359002305) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 12482723847) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 140202833862863)) (node (node (lf 30238650343447) (lf 3473689) (lf 30238650343447) (lf 30238650343447)) (node (lf 91882494582086001678942224) (lf 131951596797976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113813212455107) (lf 130857454854310)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (node (lf 12953526425) (lf 136353804124246) (lf 12953526425) (lf 12953526425)) (lf 132505178595529) (lf 61030076833871)) (node (node (lf 11476967587) (lf 3342709) (lf 11476967587) (lf 11476967587)) (lf 106115691372703) (lf 123709622395033) (lf 136904768684216))) (node (node (node (lf 647185) (lf 141303419248833) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 16107044871) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 98530627489893313900199942) (lf 70925010329633)) (node (node (lf 118209782210711) (lf 3195173) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684927125) (lf 139649252048936) (lf 12684927125) (lf 12684927125)) (lf 6241787981) (lf 16712016103)) (node (node (lf 1302559) (lf 3490127) (lf 1302559) (lf 1302559)) (node (lf 1414164371814563866) (lf 128658296356966) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14765555860) (lf 140203907735759)) (node (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (lf 35738356228129) (lf 14698504347) (lf 1024093)))) (node (node (node (node (lf 1597587) (lf 17114718399) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 13422862408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 139103322218701)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 14362001425) (lf 3288719399) (lf 3288719399)) (lf 57729796874311) (lf 141302345474209)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552431766) (lf 131953878499386) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731143) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 3408225) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980123837) (lf 1777753) (lf 62129454063665))) (node (node (node (lf 1122439) (lf 70926889590881) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 16912523388) (lf 128104984289447) (lf 128104984289447)) (lf 5033730115) (lf 52232909938719)) (node (node (lf 10268876947) (lf 3391763) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 17046683665) (lf 16040452263) (lf 16040452263)) (lf 128107668971721) (lf 61029942616103)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279021593) (lf 123158724870216) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412361) (lf 1639378441600598060)) (node (node (lf 123708011454621) (lf 3285391) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148527) (lf 136904298930391) (lf 8658034777))) (node (node (node (lf 368669) (lf 141304358904033) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 13422362631) (lf 58827831861283) (lf 58827831861283)) (lf 1646789) (lf 122610245099679)) (node (node (lf 47832446984211) (lf 3195163) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751783081) (lf 100066832859176) (lf 106114751783081) (lf 106114751783081)) (lf 129206375243971) (lf 1908841)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 16711622809) (lf 126458467762266) (lf 16711622809) (lf 16711622809)) (lf 8265082710607389065360) (lf 69826438291535)) (node (node (lf 24741763391523) (lf 3424633) (lf 24741763391523) (lf 24741763391523)) (lf 105015911309487) (lf 1794139) (lf 2072795))) (node (node (node (lf 1433745) (lf 9482770506746634698944) (lf 1433745) (lf 1433745)) (node (lf 4094009387) (lf 16912449543) (lf 4094009387) (lf 4094009387)) (lf 118210990497987) (lf 106390194929471084095471648)) (node (node (lf 7896026205551422750854) (lf 3211559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12617810068) (lf 117659958689846) (lf 12617810068) (lf 12617810068)) (lf 761933) (lf 132506789404873)) (node (node (lf 6375612447) (lf 3342673) (lf 6375612447) (lf 6375612447)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 52232641372183) (lf 131407411994799)) (node (node (lf 30239724216359) (lf 1105925) (lf 30239724216359) (lf 30239724216359)) (lf 35737953509409) (lf 68725987057755) (lf 17249050845)))) (node (node (node (node (lf 73733) (lf 2105473) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 14630821978) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 9298167940976811278492)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 15033171985) (lf 4228243495) (lf 4228243495)) (lf 99135754491495030974873608) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3359031) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855785096552431766) (lf 109964048269376) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 61030076604459)) (node (node (lf 53330676293663) (lf 3514795) (lf 53330676293663) (lf 53330676293663)) (lf 16980091037) (lf 66526426882121) (lf 141303419314385))) (node (node (node (lf 40134926082057) (lf 70926889394241) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 1105937) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 10537345173) (lf 3277077) (lf 10537345173) (lf 10537345173)) (node (lf 35737416622121) (lf 102264782405656) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443769480) (lf 1612345848116068390)) (node (node (lf 981871590655615122) (lf 3506497) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622839) (lf 136352864600136) (lf 16711622839) (lf 16711622839)) (lf 62127843418185) (lf 62129856929871)) (node (node (lf 8265006124671624773776) (lf 3408241) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705567) (lf 136903762043033) (lf 13872528070709319761976))) (node (node (node (lf 1417361) (lf 141304224751841) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 100615582834835) (lf 3440927) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607917) (lf 117659019165736) (lf 132504104607917) (lf 132504104607917)) (lf 1053955576194228418) (lf 66527500755017)) (node (node (lf 14832345243) (lf 3457353) (lf 14832345243) (lf 14832345243)) (node (lf 136901614182553) (lf 138553095848026) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609772716176) (lf 110621361574202983892762670)) (node (node (lf 11342749859) (lf 3539321) (lf 11342749859) (lf 11342749859)) (lf 140200551833759) (lf 1558297154291458122) (lf 2089147))) (node (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 10200743953) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 123710025212113)) (node (node (lf 48930482233367) (lf 3375401) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772698647) (lf 128655075131446) (lf 31339772698647) (lf 31339772698647)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 6375858207) (lf 3473751) (lf 6375858207) (lf 6375858207)) (node (lf 68723839311917) (lf 139653681234026) (lf 68723839311917) (lf 68723839311917)) (lf 1540279456911376406) (lf 9372026984762365821102)) (node (node (lf 56628540203047) (lf 1187973) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268288176160) (lf 68725987057693) (lf 140754468700348))))) (node (node (node (node (node (lf 286725) (lf 14093889002892771967038) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 12214255621) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744829) (lf 123709890977949)) (node (node (lf 1187857) (lf 3260675) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 12215001142) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 123710025179297)) (node (node (lf 84628054252200188107210772) (lf 3522857) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1396146674501730326) (lf 105565599039546) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 5436465223) (lf 16712016041)) (node (node (lf 14966595743) (lf 3440987) (lf 14966595743) (lf 14966595743)) (node (lf 106115557187741) (lf 139654620758136) (lf 106115557187741) (lf 106115557187741)) (lf 119311441649815) (lf 7584211025))) (node (node (node (lf 1220741) (lf 70927023808625) (lf 1220741) (lf 1220741)) (node (lf 89464347790445215167578120) (lf 15704342533) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 15704662122) (lf 11879702695) (lf 11879702695)) (lf 119310502125765) (lf 15637979301)) (node (node (lf 50031738707987) (lf 3522871) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023607) (lf 128655746220096) (lf 66524816023607) (lf 66524816023607)) (lf 16040714443) (lf 7584178221)) (node (node (lf 87045020344130017658339344) (lf 3457383) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244511) (lf 66526963769369) (lf 1085498367650955440))) (node (node (node (lf 7379454313395251101828) (lf 141304359002361) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 11275395112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13490495683) (lf 123710025162959)) (node (node (lf 17044108140563) (lf 3375385) (lf 17044108140563) (lf 17044108140563)) (node (lf 62126769446957) (lf 123155503644696) (lf 62126769446957) (lf 62126769446957)) (lf 58829979639883) (lf 128108608413863)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (node (lf 136901614297257) (lf 126458199326806) (lf 136901614297257) (lf 136901614297257)) (lf 101553901350691461298487312) (lf 69826572574799)) (node (node (lf 2886000675) (lf 3195253) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 14564270233) (lf 140754200363224))) (node (node (node (lf 918828892453732484) (lf 141303956250849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 15436144742) (lf 129204361715875) (lf 129204361715875)) (lf 56630151012419) (lf 1843297)) (node (node (lf 100615985488019) (lf 3391779) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685090981) (lf 131952670539816) (lf 12685090981) (lf 12685090981)) (lf 5167996997) (lf 62129453998121)) (node (node (lf 14832345237) (lf 3342667) (lf 14832345237) (lf 14832345237)) (node (lf 1414164371881812010) (lf 136354475212896) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14765719748) (lf 140203907735783)) (node (node (lf 11611218085) (lf 3383707) (lf 11611218085) (lf 11611218085)) (lf 9371810785588483047582) (lf 14832853147) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 17249067231) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 12885426181) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744817) (lf 15101305037)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 12886089792) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 123709890961569)) (node (node (lf 88520954929301) (lf 3309867) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 123157785346106) (lf 105015777091735) (lf 105015777091735)) (lf 6375989323) (lf 132506789159081)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (lf 16980091067) (lf 118761685827734) (lf 62129856716849))) (node (node (node (lf 188423) (lf 70927023743041) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 16643981317) (lf 97318121824421) (lf 97318121824421)) (lf 9445602263833815416992) (lf 69825498701855)) (node (node (lf 1243008891726479364) (lf 3293455) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819226795) (lf 16644186232) (lf 12819226795) (lf 12819226795)) (lf 119311039013061) (lf 1605796)) (node (node (lf 102815008792731) (lf 3277117) (lf 102815008792731) (lf 102815008792731)) (node (lf 35737953443865) (lf 139650862661696) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 8389533741)) (node (node (lf 123705863954585) (lf 3178861) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 16711885015) (lf 1024121))) (node (node (node (lf 237573) (lf 141304358969585) (lf 237573) (lf 237573)) (node (lf 58826892337187) (lf 12483354682) (lf 58826892337187) (lf 58826892337187)) (lf 1614019) (lf 140202833862815)) (node (node (lf 47830836387863) (lf 3490073) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494649641645491191824) (lf 136349643374616) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410416455883) (lf 127558852591782)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (node (lf 16711688377) (lf 138552827412566) (lf 16711688377) (lf 16711688377)) (lf 132506252353743) (lf 61030076833839)) (node (node (lf 11476983971) (lf 3252619) (lf 11476983971) (lf 11476983971)) (lf 140200686117047) (lf 136904298930329) (lf 1153058409375531192))) (node (node (node (lf 647215) (lf 9482770506747171700960) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 16107233392) (lf 1417261) (lf 1417261)) (lf 98531217821732469624815622) (lf 70925010313249)) (node (node (lf 6715326495144419672198) (lf 3227941) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12617973924) (lf 102266795671606) (lf 12617973924) (lf 12617973924)) (lf 663629) (lf 15638257865)) (node (node (lf 2214846491) (lf 3178833) (lf 2214846491) (lf 2214846491)) (node (lf 12819341499) (lf 131956831289446) (lf 12819341499) (lf 12819341499)) (lf 120960776175764) (lf 140203907735727)) (node (node (lf 25841275035683) (lf 3506559) (lf 25841275035683) (lf 25841275035683)) (lf 35738356162593) (lf 999920078253801626) (lf 1024061)))) (node (node (node (node (lf 1597603) (lf 17114587327) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 14362001413) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 139103322218653)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 14362484822) (lf 4228259887) (lf 4228259887)) (lf 44535120453641) (lf 141302345441489)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465954168998) (lf 136351925076026) (lf 104465954168998) (lf 104465954168998)) (lf 7449862223) (lf 7449960523)) (node (node (lf 1318945) (lf 3440993) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 53332287348809) (lf 111225898279995991730552880))) (node (node (node (lf 1237127) (lf 70926889590849) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 17046683653) (lf 128105521160359) (lf 128105521160359)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 10537312403) (lf 3178773) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 17046839422) (lf 16040583343) (lf 16040583343)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 3408193) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526455) (lf 126457259802696) (lf 12953526455) (lf 12953526455)) (lf 62127843434569) (lf 1957999)) (node (node (lf 123708011454617) (lf 3309935) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 123709622509721) (lf 8658034745))) (node (node (node (lf 630813) (lf 141304358904001) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 13422878792) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1679557) (lf 140202699579599)) (node (node (lf 47832447049751) (lf 3277083) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849705) (lf 102265856147496) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461699) (lf 66528037642343)) (node (node (lf 10805813403) (lf 3375433) (lf 10805813403) (lf 10805813403)) (node (lf 106115288604825) (lf 128657491050586) (lf 106115288604825) (lf 106115288604825)) (lf 8855378520966094717072) (lf 69826438291503)) (node (node (lf 1315075282931302404) (lf 3449251) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 105015911309471) (lf 52233044189259) (lf 2072763))) (node (node (node (lf 1695889) (lf 9482770504547611443392) (lf 1695889) (lf 1695889)) (node (lf 368683) (lf 16912539772) (lf 368683) (lf 368683)) (lf 127007083520195) (lf 106390194929471083827036192)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (node (lf 103366442385556) (lf 119858981978166) (lf 103366442385556) (lf 103366442385556)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 2080595991) (lf 3359063) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026797) (lf 131957099724906) (lf 35738222026797) (lf 35738222026797)) (lf 1540282755513507910) (lf 140203773452495)) (node (node (lf 56628003282983) (lf 139269) (lf 56628003282983) (lf 56628003282983)) (lf 70922862469153) (lf 53332555816989) (lf 17249050813)))) (node (node (node (node (lf 172037) (lf 70927023841401) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 15033171973) (lf 26940786663433) (lf 26940786663433)) (lf 106115288670369) (lf 1826911)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 15033573472) (lf 7449468967) (lf 7449468967)) (lf 99135754527523827993837576) (lf 9445746397716005191840)) (node (node (lf 7969822190145161560200) (lf 3408183) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465886920854) (lf 117660629778496) (lf 104465886920854) (lf 104465886920854)) (lf 14966989007) (lf 1630363545428901930)) (node (node (lf 35736342732825) (lf 3539297) (lf 35736342732825) (lf 35736342732825)) (lf 9298023808194401632412) (lf 48934106505241) (lf 141303419314353))) (node (node (node (lf 79790579942186610048679940) (lf 70926621089889) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 1187975) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 10537345173) (lf 3162391) (lf 10537345173) (lf 10537345173)) (node (lf 62125695688745) (lf 105563317338136) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443753096) (lf 13208364209916567142438)) (node (node (lf 981886983952629915) (lf 3522881) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192781) (lf 62129856929839)) (node (node (lf 8265006124671624741008) (lf 3441009) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672815) (lf 15101272265) (lf 141303956185305))) (node (node (node (lf 1679505) (lf 141304224751809) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 14630838362) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 9371954918371161194654)) (node (node (lf 118207768879251) (lf 3522847) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607913) (lf 119858042454056) (lf 132504104607913) (lf 132504104607913)) (lf 1053962173398221003) (lf 66527500754985)) (node (node (lf 10805813397) (lf 3490121) (lf 10805813397) (lf 10805813397)) (node (lf 9150449853405433495704) (lf 139652607492186) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14832836805) (lf 132507192090855)) (node (node (lf 11611185315) (lf 3187075) (lf 11611185315) (lf 11611185315)) (lf 7084410014100092207262) (lf 1558297154291458074) (lf 1925339))) (node (node (node (lf 1433759) (lf 3195139) (lf 1433759) (lf 1433759)) (node (lf 368677) (lf 10201735192) (lf 368677) (lf 368677)) (lf 118211393151171) (lf 141302345490653)) (node (node (lf 48929945346057) (lf 3408169) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 16712081641)) (node (node (lf 86441664369572614550798358) (lf 3490135) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 136355548954736) (lf 68723839311901) (lf 68723839311901)) (lf 12617996333166656798742) (lf 9372026984762097385646)) (node (node (lf 88859811084653856798556166) (lf 10200743941) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96718788228421268019740704) (lf 12839492374438441746460) (lf 2089087))))) (node (node (node (node (node (lf 548869) (lf 14093889002892771967038) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 12214902838) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 14832853197)) (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 84628054252196339615170568) (lf 3162411) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11437260579666835849238) (lf 109963645616186) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6376005711) (lf 15638012073)) (node (node (lf 10671579287) (lf 3490139) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472891) (lf 139654889193596) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143) (lf 7584210993))) (node (node (node (lf 1351813) (lf 70927023808609) (lf 1351813) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 15704563818) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545760) (lf 69825498701911)) (node (node (lf 84672462880915) (lf 3211535) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 16107044881) (lf 12819243183) (lf 12819243183)) (lf 128106595147973) (lf 1900740)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772715033) (lf 131954281152576) (lf 31339772715033) (lf 31339772715033)) (lf 14966972615) (lf 8389484621)) (node (node (lf 87046200935750735069642768) (lf 3506535) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956091) (lf 66526426767385) (lf 1153054011731607728))) (node (node (node (lf 237585) (lf 141304359002353) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 12214255623) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13490495683) (lf 140202833862871)) (node (node (lf 30238247673875) (lf 3408153) (lf 30238247673875) (lf 30238247673875)) (node (lf 62126769446953) (lf 126454038577176) (lf 62126769446953) (lf 62126769446953)) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (node (lf 136901614297241) (lf 128657222615126) (lf 136901614297241) (lf 136901614297241)) (lf 123709085573325) (lf 69826572574767)) (node (node (lf 1306066984232058915) (lf 3277173) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405471) (lf 16711884953) (lf 140754200363192))) (node (node (node (lf 253969) (lf 141303956250817) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 15704342535) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 53332690051105)) (node (node (lf 118208171532435) (lf 3522851) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685090965) (lf 136350717116456) (lf 12685090965) (lf 12685090965)) (lf 630859) (lf 66527500509225)) (node (node (lf 14832607389) (lf 3359055) (lf 14832607389) (lf 14832607389)) (node (lf 1414164371881811994) (lf 138553498501216) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14765719700) (lf 132507192058063)) (node (node (lf 1384613) (lf 3408255) (lf 1384613) (lf 1384613)) (lf 9371806279240076607646) (lf 14967070923) (lf 1056893)))) (node (node (node (node (lf 1597575) (lf 17249067199) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 12885991488) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744801) (lf 16980386013)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 846773498580123812) (lf 13422362641) (lf 846773498580123812) (lf 846773498580123812)) (lf 1646665) (lf 141302345474257)) (node (node (lf 119309428007063) (lf 3440943) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 126456320278586) (lf 101717107859607) (lf 101717107859607)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 14966579351) (lf 3342687) (lf 14966579351) (lf 14966579351)) (lf 12953559213) (lf 999917878962077846) (lf 8657969201))) (node (node (node (lf 319495) (lf 70927023611969) (lf 319495) (lf 319495)) (node (lf 101716168335525) (lf 16644087928) (lf 101716168335525) (lf 101716168335525)) (lf 1597507) (lf 52232909938767)) (node (node (lf 86321931657363) (lf 3326223) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 16912449553) (lf 16040452267) (lf 16040452267)) (lf 128107132035269) (lf 15570862244)) (node (node (lf 120407194837147) (lf 3277119) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524816023593) (lf 117661166649416) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 1639371844128178220)) (node (node (lf 123708011454623) (lf 3309933) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 14564384921) (lf 24965513336))) (node (node (node (lf 368645) (lf 141304358969569) (lf 368645) (lf 368645)) (node (lf 58827831877675) (lf 12885426183) (lf 58827831877675) (lf 58827831877675)) (lf 13758963909) (lf 122610245099727)) (node (node (lf 47832447000599) (lf 3522841) (lf 47832447000599) (lf 47832447000599)) (node (lf 106114751783085) (lf 138548666662936) (lf 106114751783085) (lf 106114751783085)) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (node (lf 12416524441) (lf 139652339056726) (lf 12416524441) (lf 12416524441)) (lf 132506252353741) (lf 69826438324303)) (node (node (lf 93469629776035) (lf 3375481) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117039) (lf 136903761928345) (lf 2089213))) (node (node (node (lf 9961593105864873607174) (lf 9482770506747171700928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 16643981319) (lf 3288703019) (lf 3288703019)) (lf 98531217821735768159698950) (lf 106390194929471084095537232)) (node (node (lf 7895918115861830975622) (lf 3309861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12617973908) (lf 105565330604086) (lf 12617973908) (lf 12617973908)) (lf 6241755205) (lf 15638257833)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 136354877866086) (lf 12819325083) (lf 12819325083)) (lf 1761367) (lf 140203773485287)) (node (node (lf 30239321546787) (lf 3539327) (lf 30239321546787) (lf 30239321546787)) (lf 70922862583841) (lf 1810525) (lf 8389369917)))) (node (node (node (node (lf 873787397950718084) (lf 140203773386943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 14362386518) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557105825) (lf 16980353229)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 14630469649) (lf 7449485359) (lf 7449485359)) (lf 99135754527527676485877828) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 3260721) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954168982) (lf 138550948364346) (lf 104465954168982) (lf 104465954168982)) (lf 100949364644900102929465414) (lf 7449960491)) (node (node (lf 35736342749209) (lf 3473761) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 66526963769431) (lf 132507192074449))) (node (node (node (lf 1368199) (lf 70926889525345) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 17046741118) (lf 128104984289445) (lf 128104984289445)) (lf 1450199766641705027) (lf 69825364451359)) (node (node (lf 10537312403) (lf 3195157) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 92369177608216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560226109437932765320) (lf 1612349146718330950)) (node (node (lf 120407194820755) (lf 3440961) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416639145) (lf 128656283091016) (lf 12416639145) (lf 12416639145)) (lf 62128917192783) (lf 62129856929895)) (node (node (lf 7084274890716363292816) (lf 3342703) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705591) (lf 136903762043081) (lf 8121032793))) (node (node (node (lf 9887797121271134814212) (lf 141304358772929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 14362001415) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 140202699579551)) (node (node (lf 84022336846697872777953286) (lf 3359007) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607919) (lf 105564391079976) (lf 132504104607919) (lf 132504104607919)) (lf 129207314768067) (lf 62129454243913)) (node (node (lf 10537361557) (lf 3408201) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184553) (lf 131956025983066) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 110621361578709332567638062)) (node (node (lf 95119098552483) (lf 3473785) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866551) (lf 51133398212635) (lf 2089195))) (node (node (node (lf 1302663) (lf 9482761497348356702400) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 17046683655) (lf 3288703013) (lf 3288703013)) (lf 118211393167559) (lf 106390194929469984315408416)) (node (node (lf 18143619768329) (lf 3260711) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 136904835915977)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (node (lf 35738222026781) (lf 136355146301546) (lf 35738222026781) (lf 35738222026781)) (lf 12617996333166656798742) (lf 140203773452463)) (node (node (lf 56628540153895) (lf 1187845) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288241712) (lf 68725718605853) (lf 16980353213)))) (node (node (node (node (lf 303109) (lf 70927023841393) (lf 303109) (lf 303109)) (node (lf 57727649128487) (lf 15033475168) (lf 57727649128487) (lf 57727649128487)) (lf 141300197695665) (lf 53332690034775)) (node (node (lf 1234000593027235859) (lf 3260685) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7449600047) (lf 15435874321) (lf 7449600047) (lf 7449600047)) (lf 99135754527527676485877768) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3424567) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 130857655943338)) (node (node (lf 53328528777241) (lf 3359079) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 66526426882073) (lf 132506789224625))) (node (node (node (lf 110512261243017) (lf 70926621089857) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 10200743943) (lf 128105521225897) (lf 128105521225897)) (lf 111063963566275) (lf 123710025195735)) (node (node (lf 1253525) (lf 3211543) (lf 1253525) (lf 1253525)) (node (lf 62126769446959) (lf 109961363914776) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 1335331) (lf 3457393) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 16711950553) (lf 141303956185273))) (node (node (node (lf 1417373) (lf 141304224686305) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 15033171975) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 9371954918371161129118)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (node (lf 7084346957107568115856) (lf 123156577386536) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173263995074) (lf 57731273269289)) (node (node (lf 12684894365) (lf 3539273) (lf 12684894365) (lf 12684894365)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (lf 14832836757) (lf 140203907735787)) (node (node (lf 11611185315) (lf 3219847) (lf 11611185315) (lf 11611185315)) (lf 9371810785588751548590) (lf 1558296054712582170) (lf 1925307))) (node (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 499757) (lf 11274616849) (lf 499757) (lf 499757)) (lf 127007486173379) (lf 123710025212065)) (node (node (lf 48932092846103) (lf 3424553) (lf 48932092846103) (lf 48932092846103)) (node (lf 11437260579666835849238) (lf 136351656640566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 990906280989769924) (lf 16175145161)) (node (node (lf 10805829787) (lf 3539287) (lf 10805829787) (lf 10805829787)) (node (lf 11658900734477227884572) (lf 138554572243056) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 1540282755446259734) (lf 9372022478413690945710)) (node (node (lf 88859811120685952352403462) (lf 10201636888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96718788228420168508112928) (lf 15101305051) (lf 1720445434923434078))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 12482723845) (lf 127005875314855) (lf 127005875314855)) (lf 106115691389089) (lf 16980353243)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 8486466154191170060422) (lf 123710025113761)) (node (node (lf 84628054252200188107210760) (lf 3195179) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1396149973036613654) (lf 117660227125306) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7449747535) (lf 136905372803273)) (node (node (lf 12819095707) (lf 3178845) (lf 12819095707) (lf 12819095707)) (lf 12685107373) (lf 122060287959238) (lf 62129856913489))) (node (node (node (lf 1613957) (lf 70927023808577) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582280) (lf 16107044869) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595480224) (lf 53332690001951)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 16107315312) (lf 16040468655) (lf 16040468655)) (lf 128107132035271) (lf 1900708)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136297) (lf 136352327729216) (lf 66524279136297) (lf 66524279136297)) (lf 16040714439) (lf 8389484589)) (node (node (lf 87046201075363972919820304) (lf 3539303) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356211759) (lf 15101272279) (lf 9445818464106941382832))) (node (node (node (lf 368657) (lf 141304359002337) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 12214919222) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931139) (lf 123710025162911)) (node (node (lf 47830433718291) (lf 3424537) (lf 47830433718291) (lf 47830433718291)) (node (lf 91880723694654925561987088) (lf 128653061865496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12175328513094859710530) (lf 130857454854342)) (node (node (lf 2214830101) (lf 3260741) (lf 2214830101) (lf 2214830101)) (node (lf 12953526441) (lf 131955757547606) (lf 12953526441) (lf 12953526441)) (lf 123709085573321) (lf 69826438324327)) (node (node (lf 11208532131) (lf 3309941) (lf 11208532131) (lf 11208532131)) (lf 106115691372719) (lf 136904298930377) (lf 140754200232120))) (node (node (node (lf 385041) (lf 141303956119745) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 15704580202) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 53332689952801)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416491669) (lf 138549740404776) (lf 12416491669) (lf 12416491669)) (lf 5436448837) (lf 16175145191)) (node (node (lf 8117414157133615939732) (lf 3440975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1414163272302936090) (lf 139653010145376) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14497120404) (lf 132507192058031)) (node (node (lf 1417381) (lf 3441023) (lf 1417381) (lf 1417381)) (lf 1581121) (lf 14967070875) (lf 8658067517)))) (node (node (node (node (lf 1335443) (lf 141304358756543) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 13422362629) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 15101304989)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 13422960712) (lf 1433647) (lf 1433647)) (lf 48933703852103) (lf 123709890896033)) (node (node (lf 101715631349909) (lf 3522863) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642742935) (lf 128655343566906) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 9150666052579047833768)) (node (node (lf 14966841503) (lf 3375457) (lf 14966841503) (lf 14966841503)) (lf 12953559197) (lf 122060220711062) (lf 7583965233))) (node (node (node (lf 581639) (lf 70926889590897) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 16912449541) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 69825364451415)) (node (node (lf 10268876947) (lf 3358995) (lf 10268876947) (lf 10268876947)) (node (lf 12819226791) (lf 16912621692) (lf 12819226791) (lf 12819226791)) (lf 119310502109321) (lf 1892455)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023577) (lf 119860189937736) (lf 66524816023577) (lf 66524816023577)) (lf 53331750412365) (lf 1639378441197944876)) (node (node (lf 106113677893785) (lf 3342701) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 123709622509769) (lf 2039929))) (node (node (node (lf 630789) (lf 141304358969537) (lf 630789) (lf 630789)) (node (lf 58827831894059) (lf 12886007872) (lf 58827831894059) (lf 58827831894059)) (lf 13758963909) (lf 140202699612375)) (node (node (lf 47830836371475) (lf 3162395) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030849709) (lf 139648178307096) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 130857387475110)) (node (node (lf 6241361941) (lf 3260743) (lf 6241361941) (lf 6241361941)) (node (lf 16711622825) (lf 123159932829786) (lf 16711622825) (lf 16711622825)) (lf 132506252353737) (lf 69826438324271)) (node (node (lf 1351717) (lf 3408249) (lf 1351717) (lf 1351717)) (lf 140200686117023) (lf 9150593986187843141784) (lf 2072811))) (node (node (node (lf 1302673) (lf 9482770506747171569856) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 16644104312) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 106390194929471084095537184)) (node (node (lf 7896026205551489900678) (lf 3162407) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12349374612) (lf 109963377180726) (lf 12349374612) (lf 12349374612)) (lf 630853) (lf 136905372803303)) (node (node (lf 4228128799) (lf 3293521) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232775720983) (lf 131407411994831)) (node (node (lf 56627600613411) (lf 57349) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 53332555817037) (lf 8389369917)))) (node (node (node (node (lf 1089541) (lf 1153061708313116862) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 14630469637) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197728433) (lf 16980353181)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 14630920282) (lf 3154468903) (lf 3154468903)) (lf 99135164195684672269221896) (lf 9445746397716005191888)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167352037526) (lf 139650460008506) (lf 101167352037526) (lf 101167352037526)) (lf 14027448523) (lf 7181262891)) (node (node (lf 53328528793625) (lf 3490145) (lf 53328528793625) (lf 53328528793625)) (lf 16980091053) (lf 53332287348761) (lf 132507191877809))) (node (node (node (lf 1630343) (lf 70926889525313) (lf 1630343) (lf 1630343)) (node (lf 101716168319113) (lf 1187847) (lf 101716168319113) (lf 101716168319113)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 1220755) (lf 3227925) (lf 1220755) (lf 1220755)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (lf 8560262138234951729288) (lf 1612349146718330918)) (node (node (lf 837756402579759250) (lf 3473729) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416639129) (lf 131954818023496) (lf 12416639129) (lf 12416639129)) (lf 53331750395977) (lf 69826572574827)) (node (node (lf 8264866511433774596240) (lf 3375473) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 119311441666201) (lf 8120901689))) (node (node (node (lf 1286289) (lf 141304224751857) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 14362402902) (lf 96218878664867) (lf 96218878664867)) (lf 43435608825923) (lf 9371954918371161194702)) (node (node (lf 84023517546408279781031942) (lf 3408159) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833321) (lf 109962437656616) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 12684861595) (lf 3424585) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906933904) (lf 110621361578709332299202606)) (node (node (lf 11342749859) (lf 3506553) (lf 11342749859) (lf 11342749859)) (lf 140200551833775) (lf 52232909840411) (lf 2089179))) (node (node (node (lf 1433735) (lf 3162371) (lf 1433735) (lf 1433735)) (node (lf 401453) (lf 17046757502) (lf 401453) (lf 401453)) (lf 127007486189767) (lf 123710025212121)) (node (node (lf 31338296188951) (lf 3309863) (lf 31338296188951) (lf 31338296188951)) (node (lf 34638441930775) (lf 126456051843126) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311931) (lf 138554169589866) (lf 68723839311931) (lf 68723839311931)) (lf 1540282755513507862) (lf 8855513644349823500462)) (node (node (lf 56628540137507) (lf 1089553) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268288241696) (lf 68725987057741) (lf 141304224522429)))) (node (node (node (node (lf 565253) (lf 70927023841377) (lf 565253) (lf 565253)) (node (lf 89462576903014139050622984) (lf 15435874309) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197695649) (lf 53332690034767)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 15436226662) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 99135754527527676485861384) (lf 9445746397715736690848)) (node (node (lf 50031738724379) (lf 3473719) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558569) (lf 123158187999296) (lf 35737953558569) (lf 35737953558569)) (lf 13893198023) (lf 8389533803)) (node (node (lf 53330676293661) (lf 3408231) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244535) (lf 66526963769417) (lf 1153054011731804368))) (node (node (node (lf 6198790635083801870468) (lf 70926620958785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 10201653272) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 123710025195727)) (node (node (lf 1286293) (lf 3227927) (lf 1286293) (lf 1286293)) (node (lf 35737416605737) (lf 117657945423896) (lf 35737416605737) (lf 35737416605737)) (lf 50032947060803) (lf 131407277777095)) (node (node (lf 1286173) (lf 3424579) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 119861129461846) (lf 136902151184567) (lf 136902151184567)) (lf 101553310987325458780586000) (lf 62129856897103)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 96111964126363120197550110) (lf 15101272217) (lf 141303956054201))) (node (node (node (lf 1679517) (lf 141304224686273) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 15033491552) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 9371954918370892693662)) (node (node (lf 118208171548823) (lf 3211553) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855234388183685070992) (lf 126455112319016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 66528037642313)) (node (node (lf 14832378013) (lf 3162443) (lf 14832378013) (lf 14832378013)) (node (lf 34638710399003) (lf 128657893703776) (lf 34638710399003) (lf 34638710399003)) (lf 14564237461) (lf 132507192090831)) (node (node (lf 1351843) (lf 3416479) (lf 1351843) (lf 1351843)) (lf 9371810785588751548574) (lf 1558297154224209946) (lf 1794235))) (node (node (node (lf 1695919) (lf 3227907) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 11275477032) (lf 97318390292645) (lf 97318390292645)) (lf 127008023044291) (lf 123710025179345)) (node (node (lf 84626873552489231146975240) (lf 3457321) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1396149973103861798) (lf 138550679928886) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1695823) (lf 16175145129)) (node (node (lf 10805829783) (lf 3359067) (lf 10805829783) (lf 10805829783)) (node (lf 12953559227) (lf 139654083887216) (lf 12953559227) (lf 12953559227)) (lf 122610110881991) (lf 1974385)) (node (node (lf 100616656707747) (lf 11274616837) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421881) (lf 123709890977997) (lf 1720445434923434046))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94c1b081e901f203dc060804d009627cc001800113de287c6048a0303fa23bc47888f311ea21e443e8881110a261c4688907114e2304093825500da035c261862d0cd630345fc4c0f9416068450d4c0d8da21b8451386c90d961ccc3b18455146615cc4038c0b92ee274c4f3466b809e012c00e8019045223e447f8893111a25fc4ea85d917d228ac3dc866b0f5617ea604ca1f03d203e407b8193018227d44f8804f13e6007c00c89ef019a284c48486d117fa28ac600cbdf141e1b8c51386c90d961ccc3b1876708aa28cc3348765010227844498953092e300403688a310f225ac2a181a11416301e1a588650f8919a63ff8807103219a43e185b1143530062968531143616c443186470d3d2ff636886e5141e2f9e23c86ca9213284c50f89f3003e007400c800513de08a4480888f12b62f745078915093601b423688a70f1b272c4a6476d82e60a5c129836103d203e407b80c10096000410e8909024e1db45018be714261e345fe889312e62ffc6008bf8980b283c230849a980327cc4f7806d114621e44b58be30f72275444689590f5628bc600831698071d1c3ff4c01809e27cc00f80190666282c0d082c51436289c2a1860d10ba127c3fc8a0f05c62e6a5ffc62d08ce15ca5fec2b7032627345f48a2b0f7220641f987ab141628bc5edc33317b51e36501829703d227cc00189ef03fa23bc47988791102229c03684ff0c5a1e345fc4bfb88aa1b2a3c6c9f513e22f8c3dc89cd0636224c4f088010f192f9e501829703d2030402689f3000600044f7856d01ae22ec45e88bf118221e443e8881110a241c45388f504aa01b40fe84ff0e922f9c5fccbe914552fde22a86b497eb17b42ec4be793ea27c45f187b9139a0c6c44989e10ffe1e3651983d907ae02023b6c04b02e6000414b82531212049c10e836103d203e407b80c113e6007c00c800513de03340fa8a13143e1e34515876d00da228c453887911022f8c4a687b908da2754446895909362f865078bdd88f224162d4858a8edb033450981f5143e087414b81e901f203dc060804d000611ac5118255120a21e45f187b9139a2754449888d13c2256448a8a0f08f22f8436788010eda28ca235c0cd142607d410e81e901f203dc06084c317ce21e44a5846b10320fcc5058bdd141e24544a9889312fe1eac517839117e617642f687f897e7186c30f85890b4e286a5eeca13143e11e437586ca88d7130c5098a1f056e064c00289ef0f7227344ea8893111a25944f08959122a283c235847917c220045198bf30a2a2fd45ee8a0a97eb14b45fa8a1b0a6a289c42986f10ec61e9a5fac8550b5e191434f4bf38e661ce436686f1144d2f8630d861f0b1a16bc50d478d9426287c15b825306c2064c026804b13e6007c00c800513de2f7c507878d00da228c453887911022374488894d08da126c4a989571126222c4f0899317de282c0d382cb069614f45f08beb8c362f4a3c6c2b70326013402589f3000624544a989571126222c4f089930f1a2fbc12a8a0b120a0d2c43c88dd1222069c16585310c3e2f865f58bf0922b007c00c8be08f1b130c15b8193009627cc00f801917de282c3c68915110a23840d385310c3e127c4a989571126222c4bf89e113262fc433585d897e30d2c33688010be228cc517884f17b70e44215478d809a27cc00f8019059614cc24f8953112627843c684ff056e27d44f8804d13e6282c165834b0e722eb4519884f08520f3c1e680809213087414b81e901f203dc060804d13e6000c4f788cf11a2234c43c887d110a229445e88f1121201b412a8be714062f6c4ce8893139a2fa45158be30f712fa619c831697cf244446e821d03d203e407b80c1003e006406681f51426287c5f48a0f17ce28ac5f187b913aa22344ac8be097cf2f9c5f7c1a1058a286c51385b10dde2fb643187c297cf0adc0c9804d009627cc00f80191416069c165834b0a6a127c4a9889313c22f9c5f5c819106a10ac1c88a2e97d3244423c8bdf14562f8c3dc89cd112627845f382c517ba289c39986f10d992f9e02689f305961ce45d6871f14662f963e68a2e97c7244446e804d009627cc1f981a710760b2a5f0c49b0a06127a5efc4790dea1b2a5eec1a107e6286c5d685af146619142c64bdb800600044f780d703fa119c3a486b484a7013402580030002049412988d3136224225ecc9e313392f5e229855f05e20e3c5eac38d00c52f4e2d5858897a3257c4ed89409797149c5e54bcf8eea149c0404bcd85661d940404bcb856602025e4c73516b92f1e4ce8bc593c623e25e1c2ff0d6e2f0648f8bbf937e268a5dec0cd06012eee0fa82fe977322945dbc055113321f444c4bb58e6a1ada43bc877000d2ece003805510ee276c44b4bb193c624625d7c99d0d692eb61da87fe975711e42c34ba983ee07e45d3c00700da21ec4ee88a4974b22940364ba381c2162a5d0c2070d952e7e0e786aa973b112c3554b9b88a21aaa5ccc1d705dd2e5e22886a4972b02f42b34b91972e2c945768b91064e0ca418e8ad5172a2aea5cbcb9715f62dac19187b90da21b643528451166d2e5e5c8831d06460cb41978ad1156e2e560f28b93817a0bba5c8c7b90da21b4c36f8b8f8d4a11445994b8d95da2e2e1968ad0971302fc05e806314f62a0c1908a8a970f2e1c5a0859f16592e1e2ca85991661) (q (ReplayFast.packedGroup 6 0xc0668a0313fe07a461e404d8dfe1a9a001c21d13fe07a40608c45009a284c10e89ff01f205cc08e80c105ea0bec0018a2b0da207a40fd82d1143d233e1aa82db04890b4607989f113ea005c5ef8041032630cc505835505a107ee3688c3314160d543e287c910ca16d451386d5141d000e36889ff03d203cc6188003189101ae29687a88007064c0d08a1b07ce287c36881e9023a27d44f8804f009627cc00f8019000600044f786cb0d92115423c84810e66283c36f8a270ece1d8c0408a330c8e209c0c887ff07ba27841ae8893024a254c46788d1092e21e443e896b11e2150c03581fa98631b440f480f30db2283c6188c499356282a623c39300c5013610e89ff03d203040268c45940630f619a8316809b284c10e89ff03d203e407b8173023a030417d804d14561c0c61e4c4390b61f1a620c8590f8d30fe22a858a987b064c07989f513e2005c6198a0b06aa30ec50f8bdf00820b4612282d113ea27c43e487c50d96102c240857f0322020261dc01f00321f243e285b10b6a213c4328a1b141e28cc513853d0e7a127c3348c39983a254a619c1a11436309e2d88c25869e1f22026c9ff142603cc02681a1143630940f48c27186627c43d58a2f0b4e18342c4858b0c8630de2428c358896158a619ca1318630684617ca1b185b16bc615c7ab145e30a6228860d0ac5309e5ee8a0f003e006436586c908aa126c4ac888d13aa1ee4413883d14661d8c5134c25803e00643768a1f0e0a1bfc5078a27107a308c3dc8a3313aa19144468959093611542c74c2390461cf43dc87ff1843273460ec9e313c1013650589ff03d201344d54baf83ca0baa4d5c9f513e2005c48a8c1b008124560f28347048501364ff804d009627cc4f789150dda287c0fc806d114621e446e89111356069c163804f009a1eac60e872e922b1bb450f8705141e117c48a86ff12a6289c449873f175d307e35a8bd91399307638286ff141e289c41d853d0e6a1ee43c989d113a626ea60dc1e5180311443544bf993aa1ee247ac45f0d6911ae4df89d4843b07a407c80f702e603042358c01019a280c10e8bf891df1f4c517421d9406087436881e9032627d44f886e10db61b945138a1f141e1b2c36484770e661d8c3b388f5010228cc50388ef181a0a6418d83c9141606844138a1b0ffe153c4f0889312620fd41bb8a2f10ba18342dd86a0981b27cc00189ef00da07f445388f3939623ca477c6db143e1b845138a030da207a4364876314661b9450786cb08ee23d450389f513e21d9c040856d0326047402589f3000600044f7806b0c6e07f447788f110f221f446e88d1024e1744606839d074a06440d386630cad300623581e902e6030450985fb145630045f48a029833216c60ac33f0f8930060f485fb14561b4407c819313ea27c402789f3003e00644f782fb03ea07c46008a1e97fb0d2c3e245fb8db62ff450f446b83d2030423580cd140617ec5fc48f591ea0c6a5f1c9f513e20cfc18c83c9078e02022fdc46b019a280c0f480f901ee030400e8019182a11ac06680f901ee05cc02589f3000600044f782910bf6281c09288cf11a221e443e8be3114a23c43dc806d03fa2734449897317fe25963ef8a1691eb27d44f883d307a202022fdc46b019a17ec07c80f711ea0fac1f783f30f722734449892506c523d650181e90182282c199831688d717ec0f480f901ee05cc060804b000227bc2358a0301ae22ec45e88bf118221e443e8881110a234445388f5129e0494093896517f1305e42d8c09867e1f1a4b2ca13140607a44f9801d003227bc60481f300da259460ac22911fe22344ea87b90f5628bc18b8bf30666282a4b2c91111ba2f8c3dc89cd13a22754449888b111a24944b2899312b224545078c1707d6305260bc04d009627cc0d382cb0c3e1cfc29a866d0baa145422a8904982b0fbc1b14c1388a212ea604ca13003e007400c8005000627bc50f81fd17ba01ac1488a0f08da08a45f8c49b121319ac480446b942617ec0f480f901ee05cc06082fb03ea07c450f890908d628ac5ef8a0f056e284c50f8193009a012c4f9801f0032001400089ef181201b445188a5114e21e443e888111ba2444468894d024a049c236849b12a6255c449888b124a27844c9836306e20fbc50581a705962fac29e834b17e220642154c09856e064c48a8953112624944f08c1506c6281c5f78a0b18120dfc6094c15856e064c1b883ef14163024609c34b0855304637487c29813206442788651466289c3a187fe88d703040b980f701f207c40fa8909143e284c5ee8a0f08d627cc00f8019000a27bc03688a3114e21e44408be3129a1ee423689d70edb126c335c88f12b511ae0f882fb01f203dc0b9804b000224544ac888d13aa1ee45f187ab10f228bc4678125024e11ac3e78a228bf707a406082970eda19ac0fa8a030bf61b6c5fc49078b821f0a2fdca0302e603e407b80c1009627cc00e801913de08a447c88ff112622344b9897f133a27545f48a2b0f721eac51785fb120e01b4451887911ba2fcc50581a70666209418883cb14652fce41389878f9a28ca483c4670ae6144c35a45fb940605cc060804f009a012c4f98003000227bc50980d7117622f445f831710f221f44408333130e234448388a71416049c12a806d0342130c5f985fb0bb119ae3b68173052e) (ReplayFast.packedGroup 6 0xa44503812511a221f43ec87dd114a28cc511806d0e9a1ffa639c8cb111e275c463888b126a230c44989e1009627cc00089ef18e61f345198789145633142d88a1b105a0fec40087ff0522144c3108cc780da049c45289dd11a13316464888d11fe330e3e387c3198333041a789fe99831b4400e801903ea08a450f82c50dde289a3c4c82707f61ffc3dc82b70e661b443c487a1144d31ce40c83fb05220c4460dc2e514650c4640c804b13e600044f788010ffe144c03688a510fa234409386211436216442e8a2b144e1e243dc42e59032210c4228a2b144e1ee416281fb8da21b7c4ff8c1b141d000e06080f701f2000c0fd80cd05ca282c501819313ea27c400e801918e6286c188839d07960f1c1e48a330102189465e8a2b067e32fc517881f100227844f38893111623e44bb8cbb0f8a1b443818ca099770cfc1e58a330c4a27d44f883c70792020400b84030ae6115465d4cbf867e216c3e289f507222fa4175842b045e0a1c37d82de997b18944fa89f1002e209440089e7111625dc3d58573145e11541c8833319770bb417580b7017e079c0ef801500c632ce22584c908790c465058a03062228ac19f83148623282c5018cb713ea0e441998cb108420bac188885f05460a1c11582de98e7282c501819318e632cc5158ca5867e219c6524cb3996632da65ccc21100132ce0c9886113ea27c41e383c901020e44199842b05d60c5c14381c704560b7c109854b0dce2f343cf4c73940631cc6598cb78f5628ba65ac89313c22002659ca0b14062184658c391195f0ccc2124bf385b610a21f6ca0707aa28ca172c1a1143607ec0668a03000603e407b80c117e60e741f68c73073a0b925f9c1a1143607ec0668a03000603e407b80c117e628ac6448caa995b0ce43e34cab867232962de87c69913213451985bd17d20ce43e48c9b0dd227fc6448a1e97e7068450d89f5002e1eac5178bf30c1a3294513885d0ff20e5c1cc80631953114c2b48ca785d21aaa652c46b194731844ff4ca1844a27fa64fc8ff07ea3276446893699371b444268a33040e1c3450f8a0f190211844f48c99977e1ae264bc49b13fe11841038a1e992b079438286a699272efc35b4c8788a6158a172c7ab145e18344fa801718c20c544ff846b144e21743fc82e5072e0e642b48c7588a6018a235c01d00320b14370821f08d61ee2639ca2b17cb0ce418a4669911a23fa13fc7ab17c907ee5098193023a03040fd839d18e628ac3348a0b18fe28cc13f8c7498ff213c63d4c7d888e158a63dc34b191531ce0fd839d01821eac5178c7314161f3451987d318eb281c1da8c67140531ce50980c103420b4450d8c65146530ee37b8c2786aa1f12607c81910ca1ff43a18a2684ff0d2c1bf842106de0bac3ee827f054222160e482668cd3284c06081a114360b4462b8a3285a305cc025800113de0e941d5812501ae23444ee88bc83f7284c00180f702e60304025800113de0b4451581fb143e19a417f8a0301ae22f443e88d1024a221450589f513e22fa4633820f0792020424085ab0b152fbe37486c6910b0d740c989f507ce068450d8c7b18f919a644289ff003a006448c891d1126222c47c89e7043e089415b8bef0da2282c6078a330cd21ccc3c48a2710ca1e82607c88518e627fa4a7c8670f85221637b8c27143606845058355192107ee1688a2b1426000c07c80f702e60304025800113de1abc0fd8a0301ae321c45d88bd117e2304519887910fa220444288dd11a2229c4a78125024e303c4ff8c3b143606846468a0a987716c46444c0f86ba284c6438a3313ea27c402589f30686303c50581a70c4230ec27f8be3040602041e48c66987727cc00289ef00da1d4c40389e71116268435b86bd0da211a43e286d518e9303e1f381a118fe286a0fdc01d00320bfc48c889311f207ec4ff8c0f044907ee17f891f111a268c48c889312a6007c00c81fb0d6e324c505835518761c343848a0f144e1e0c24f4c938e0630ca648c5ab0f91323e14a821e98fb16c45f48339062a083c63e4c8d867e27c45f48c67055e084c0e382eb0806322e2d587c69913007400c83390f921f1c3688c81044a2f165e289e0990f315c50d81a1190b282c19f83cb0629320e10383169903206443187ff0e7a289a63fc5b106862fa418a820318fb0f84323858898f716c442686450d3e163434d851908f213e43e186ef0aa531e62d58c778dd21f2263ac865144d31ce00e8019043e08945f786d1141631c64278bfc981f1b4436b86dd144e283c2da87c310c621946074c638da21b5c36e8a27141e212c2da87c298af16c463142d19426000c07c80f702e6030402589f3000227bc1688a0301ae22ec45e887910fa237446881270f56318451789ff18ae224c3e689e1146631ac0d38c6f904a31b6310880098d706844138a1b1002169c634c61b0b11319e199831498cb169c631c6450b1131864fa80170f5628bc19a81e505d60e5c1cc8c5f80c6317622986aa98b7089462c88f885a30b444ff8c5718b3224c48c82fe88d711ac47f4c57803a006447c822518ab1b6c3728c5397c2287a628c6510b1d313e4138a3285a30bfc48c8893139a0b44626c6d1189707943534c4985b610aa622c1e50d5930c639986c891e3169c2c442d18f721eac51781e517e6282c1c8821d868e0baa001c0c1043a))) (q (q (ReplayFast.packedGroup 6 0x22f443e88d1024e049445f8881114e284c00180c10b1a2fac18e8ca11915336e1578080999f222c4c94ca197d627cc4f788191942219c42d884f10ca286c5178a33144e18842f8866f131e224c4f088030e861d140364ca19032282c19589ff17ca341c519880f17a52fae00d80190212231c445893513262fa45f282af17d631ee2d58cac97d720645f583cb10ce216c5198a1b145e188462dc5f10cdd2fae40c835d14160fdc1bb8a2f10860f844d5c18f17a51636515804b02e600044f7825305ea035c45e887d11a2049c2e88125142603042c8858d067e1f1c19f8867109e31cc507890517a6149432e83c9062916362c88a2b1426163465649158dde1f0a2c6c8ef0b1a28ca477cbeb17c916363fd859106ba2fa45f282af07c20bde0c7858884a7284c00181731406094c505858d05ee0bec48a89ab145623bc617c27f146523be1da8a070f5623ba283c5070ff926ae505801f003a006c00c89ab0212232444688ff12b22ff43688965044a283c4ff849f06aa1c243e38a270b6214f450d49ab99b6282a4b2c01d00321b443868ca0922b245451587ab145e21243e98a33076a281a48ac819009627cc00089ef10ce216c4278865143628bc5198a2707760ed4503812511a221f4452806d0c5214d460789e11126263c33885f112c91636001817301e6030400d8019199e316c17c8d170212230c46488cb1126223444789e112b2275c48a8a330b1a09fc51545fb93ea27c400b87b90bf61b444d5803e8b1b007c00c8ce5141e2ff43688c2f0936286c22a86450b621632617c01f00321b4466e849f0a7a289a48acc7b1456344c50d81e913ea27c400b8c2f008217ec40d8a2f0c1a34222fdc7b90da217ec48a89fe9a2720946894c2f9a3620946174d1d8c7a162268dcd13185d346622a849a99cb16d46724d1799b634566158a2a8e17153c38587a899b7164466ac34b0f8d330e2c88c650b16286c23c8cda98b7333c0018c5b18b20c741948c8b1455316e66780c10b2203f462d8a2b198633545194cc38b22316c51587b1198534261c887f898b7007400c87c70f860d543688c5b13fd33ce5d888f8999f000c0b980c10036006440c8cf305f2333c08488c3112627846848a1b1a2a344e02589f3000227bc40087ff0c52188414d8cc69a1321844338d12999f31cc5078591199e2f7e4828479143e07d44ff8bdf06aa1f22679c003018233cc6848d15946621244278d13945e34463d58a2a9a1f0424686c9d71a1726644654d0990323164192832913fe28ac683c01f003216ac5e98c250b16186c368870d08aa34164008a0f0eda27aa62cc01b0032042462c88c299e7030407e8cf31466213c66a8a2a99e7164440c8cc2999f28ac2d18a1b10c232da661ccf30b1131ce2d085a51436219c51542539406284c00180c118e6094c66182d1073e33366678a328d7b33545158819199a212c4268a2f144e286c2d08535141e24145e9845508f2186c3278a1f142e1cfc2f886710d7a33b65ec898e9987280c5098ced1985340e3e187070dea33c45138a1f1a031cf43ff4cc38642330c5198cff99aa28ac2c8801d003231943e18a1b0da2168450787070e1a289c4ff8841193b089416288ff193a0fea661c3e719fe330c5154cff8b220c8467d4cfd8e0e1f0a67dc9f117a61f0c30d858b0a4a33c44008c37904220ac4168a2f144e286c38386ef0c1a30da676ca0319da284a5f0c5a117c133e640c8c811002287c30d84790b1933b66768a33064220646158cf5145533de3a386bc99db0c846158a2b19ee28bc40c8cd119d933de40c8ccd146633d65e98cf38c362004678c9e71116247417f4cef889a158a676c2ff07ee33ae48c8ce993c624c2129ca1318e6280c001817301820bec1294cc197a61f1c3e1861b196a3302669c59119a533965ef87c299b716845074cd38f862f7c50785a119a52f7e0f48bdf19c9330e6618cb698af222c4e84beb8b22203c2c442538b220c8466d8c5714662fac1298a2e99cf27444e9893484a7208412985891262186c65a4beb8b220c841f38cc314561f0c3e38cc11126278466e8a2710562faa66ec6ef0e12337450f4cc191f23302661c59101e627d42d185a51436283c30685630aca24142c484a10c8e1a840ad81b498af16441908cd514561f345178cd118ae0fdc49a888b11fa330a672ca1f0e1a33760fa89fe99b71644190881919ba28cc6158a2b19b628bc1298931112627845f5cbeb1001094e02589f3000227bc1fb83fb06ee0a44503812504a6234443e87df0fba22942c48a17144601b430d874d098620044f28ce3911226a438d4cdb83d2164442c8cda99c31f4c5034c2b8b22168c2d28a1b1856283a66fc4510ac533760f4859119aa28ac4268cdb943616845078bdf143e07d466cc9ff19af1c346124cd58b46334e6328a1a999b211c4218a1b0b4628aa639ca030642000c00d801918e60422665c8010a261ffa639c8c3112624640608c73199a28bc66588c7111624d46688cd318af20cc41c8c571455334e1fb839f199d33461bb8ccf8fb2281a666c7cd199728cc662c3ab05fd0c4614a831083f7206442188451456289c3dc846b03f531ce0b980c105f631cc5178cc51066208441c8a2b1466315e62b8a1a999316c42c44cc5918e222c49a88c31126278402589f3000227bc1fb83fb06ee) (ReplayFast.packedGroup 6 0x164440c8867109e21946398a1b1466289c5078be1120a11d45e98a1f08aa186c35ec73d0ffa27844f38893111623e44d0831114062f7c35d89650dae1f241aa89fe86230cfc5f187c903d22592092cbdf05fd00160028a03024a0c42234c9d311f90c462c88cac824b00145018a1301fa0304689812511de28ca092cbe9067216443e486d103d2206400e8019024a27fc11288f9112627846348800800b284c0028311073e0eac666431181fa03e406083111466334c67f431181fa164406087c3062220ac5138cdd19f50c4607e8591018233042c88cfa800b032450980fd01f2164406089f3000a27bc18882fb07560e9c51986bd19862134425806d143e286c51388a70b422204507894d08d2336400e801918c60b14111887d978e1ae2188c8190b220c445198cc3109a212c50f8a1b144e16845078cd9003a006463181f519390c4640c8591003a006409289ff0622287c5f08a1b10c6289c16283fb126224d4449888b13c223f467c82290dc6283a188c12513fe20640fa8cf485a3159c17386ac824b1644001c703184900060018173018204940668a0304a6000451582d1062215be198832f13fe282c18e856e8623006400d81091192223447f839d18c227fc5f5801d0032089436886e5172e283a168c2d1141621f41688a0b0622006c00c81091192223447f88d113fe0ccc4fa89f1003a00646338317078e0f2c1e481e914660204112821f197a1b4436d86e1056e286c50f8a270a962f343d348d1867615ba188c31110fb0c74198856f13fd1e261e58c668adf2ebc1c88cb68623206400d80190212230c44989e104fe1eac5198a2f1002218464d42d18036006419781091186231c46588931116223c4f0893513ae0b443c48c2e85a320643dc87ab0ade28bc5198845144e318437089fe800304940668a030182344c09280cd1406000c129817301820c441688a33000232143b6c31d003e006419589ff17d2081c3e28a1f0da21c3450784af9a461184025c76d13490006188831d13ea27c440c884f1086212c4268a0b145e289c50d832b13fe2fa45f281e9040e080c1ec83d5143e020450384ff06ee0004449899d1a46309402585c11a41012e36a8a0f03ca2ebc177816107360a2412384af0d59000602589f3000227bc498898f07f20af403688a510fa2344093861d18b50b460608173000604940668a0304a60c4418e8c811a2e282c68f8893133a27841684bf18f8a30ec368870d0e12287c5078a270d17118439e86b485a305cc0608be917ca32b40f483c70f8a1b4469189ff1a4e287c37a86ef141e289c1688829103a286c5178cbf07221a2c3fc42d182e6007c00e801910020b442b88bf10445349e4ff81e913e2007400c86af180a084c4ad81c7111e0bac4808391044628bc168881f1a4b16f450d4d238da207a4103870d143e348650784610d71347e18e8d1b92a623e400f801d00322fa465681e90f8a1b4468d89ff0446301450f86f50dde283c513878f093d301600f80190b82301268dc6d1003e006461d870d180a287a68bc31d003e006419589ff17d2081c3e28a1f0da21c343848a0f144e1184415873d093630e43ff4c8186220c7440c8c811416219c4328a1b144e189440089e11126263c339853d141e331e2e08c8f8e021f22640c81906220cac4ff8be9040e287c64788011902326e3128a1a991f081c50f81e907ce206418e89e113ce224c4458931131e268464783f9193628bc42c88571436289c312873d0ce61e4435b4c9b840e287c0f48cc7193633462de8c24998f1f8c4f3888b12ee1fec50d88710c4a1c2461285c1141e325e2308572991f0dc45d743118036006408488c3118e2324449888b111a278449a88ff12b20c442c64c2b87820c5260dc2070d91163600f801d00322fa419c81e90f8a1b444b28225192e283a2b7c2d107f50c4640c83111416219c4278a1b146611ae3128800862320641fb83fb05a228cc4218cd1145d0b4602589f3000227bc40087ff0c6e18bc14a8cc684a7033450180c10b2216742cb859b0ade03f45158a1b141e32b4689881910ce218c4268a0b144e28cc40089e1112624c41fd82c519b1049600181730182012c00089ef1426094c17a80d7117622f445f887910fa22044b588d1114e0494093858d18560c44235839d0182319c505827f05a228ca235cc1b01e6006c00c81091186231c46488cb1126222c446888f13c224d447f895913ae345c5058c67079628cc23588251046323a68bc78914661f34517883306ee0fda647ca1b13ea27c402789f3003e006463383c70792020427f86430a86163c22a84750bf7125c507446b93e6007400c89ef0ffe20042fd8c610c6607a44ff8c8f00d90c46615858d009605cc00089ef04a60bd406b88bd10fa234409381250006030440c8311073a11ac18e831488d70e7450980030182006c00c81091196223c63389d7062a0c6c50587b9066a07a416886d113fe28cc36d86e508d6287c5078a270ec6328e23c86c686230c4460dc33119450c4600d80190212230c46388cb1126222c44789e1126a275c1888a0b185e206440087ab0c4228bc4308a1a862320641fb83fb06ee28bc60d881906221ffa615cc2b0b1b094c0608a2b0b1a344e1ce8be49a0f1ff4650cc1d131d2fae0f4831a8b1b28ac0258173000227bc12982f501ae)) (q (ReplayFast.packedGroup 6 0x285c5118a070c5e0e9440089e113ca224c44488c311f22734493898102121ee41b483650bbe1b6c12783ef0986303410f427f88c21ad20fdca1301ee28ac06089f513e2005c0fd8a0304fe282c6338333078e0f2404087ab145e0e4417682eb017e02dc0f381df002a018c1f6c47b196501360f2804c84ff07ec5018a1301ee28ac00280010182007400d8019065e31844ff8c5504fe27344ea89d711262234447892513c223fc4658229044a04241f583ef03d231ac1b283ed063509fe3dc827f189d0b96282850683f703dc5158005018207ec1728a0b0f5628bc1c889f5002e1fe430a861700c6079c355856105e11af61a38bf28d630d1c62444af8c1a1fe2172ca130f5628bc4c3801f00320eac2578193034231ac50d89e1185a169c3068893141e162c350895305c912be41383290036006408484af119a1ee444889d885cb1154296849683f703dc5158a13000a030440c81fb14161ac4517884910c2217c5198a1b144e0ca417287b90da61b7c62942e5803600644e689d513ae224c446888f13c22564465810905ca20041da8ce08d6303dc68845fb86fe0baa172c01f0032186c33385890b1e16a422a85fa83f7206407b8a2b0652284c00280c11a2228bc0fd81a1143609fc42e8c2d1466289c50783ab0dbe1ee44e6889313c231aa0fdc81901ee28ac19480050036006408488c71196222c447893513ae1ee42578a3303f60b942c6c2fb07f512be368801900360424461889313c20eac62c87ff03d21ac439986c9143d0c464c6812580da221c45640f7818204940668a0306220c7400280f7095e1db45058d1f11261f1c07989e11a4a2f941e58a3307920f1c1ce89f50cc611ac40f8a2f072232fc176815b036d15c629e8672895f12bc40c8be5073a15c45058867109e219450d8a33144e189423589e11126263c339853d0b1915c63dd831d065615c44ff458d8b82283a2b8c1e505de157c35644af863a1f24368881913e2007c00c8be517d20e7415784af13fe0cac5058867109e21942018a1b1466289c175846b038e278410988930dea254c47e44af8da2007c00c8cd70dee283c2578a1e87ab26744f18952862304940668a030182001406583110d7a1634505833f0f8a1b4400c801b0ae204240c9801d18ce2fa468d839d07960f1c0f48893146632fc4ce8bf1145e27fc1128901111e256c6028a1f0dde1bd45138a0f103a0f522c6c58d034234922c6c01b003204242b8c8c9111a23fc4ac858c87ab007c00c88f91202224c44789e112b620042b8849a8623280c1888a1b17ca2fa41ce81e919110c4640c8a0306221efc1ea81a11416213c5198c67073a11ac4f3888b12ee32ea1eac8190036006408488c3112627841ea8a0b109e28cc689846a87ab006400d8109118e222c49a88c31126278418a8819073a0fdc2358a3310860f545178377140d0c4650183110342282c427833f146618943e486d1109e28cc19f8819003a00646338be9073a100c0f4880105d62784117889313fe23e411243118032006c08488c9111a23fc463888b1326230c44989e11032280c1888a0b109e219419f8a33144e1f246158625140e200433987fd181e0edc29e873d181a259450743118032006c08488c9111a23fc463888b126a2064501801d00322f945f48339073a07a43e483f70da20dc411282eb045e27fa092ca13000a030409280f7062216ac18e87c6862316ac40c83111416219c4328a1b144e0c44505831d003e00645e9858b0c361f2422a86d1129a283c29e849b0ce627be6678956929b1bd438689ff064a3234501431193ea27c4190832b140627fc5f28be90406162c2c48525031e0202092ca130b5604941888cd514150c460928a13000a030418846bd995a280a188c01b00322f4c2c5861b0f8e14944a6888d119204240d08a1b18ca28cc18883ab0d7925363e186d10b16115400f801911fe256424d8a0f195a25946728a02862311543e189f1186e0c42481c43709090c463e186d1003e00641888d048d7b0ce450143118f861bd43868cad143e27fc50181f51a05049650985ab024a284c00280c10622282c4328a27109e28cc42d8a2f10ce286c40c89f513e2007c00c8bd30b16186c22a85250d7a283c29e849712ae222c4c9866d0bda17c42b18a17086e194424280811206280c1078be292070ed43ef8a068d7b2f4c2c5852508aa186c23c86bd143d0c4640c8a13000a030400d8019062228cc4268843143628bc0d08109118e222c4c98bd30c36193c33785f1142d0c46092839d01820eac5f28a0284a71d443fe41259032284c00280c104a6282c433884f10ca286c5198a270b560494507853d003e00645e9858b0c36115424b8cb512a504965e989050c36149440089e113ce224c44588f9123a0c440928a0284a7284c2d58819000a007c00d801904a628cc426884b1436289c0d08109118e2324445888d126a25641fd82c513fe309466b86d111fb283c29e849e91df0ce43e442539032284c00280c1003600645e9858b0c3611541298a0f11de04240d08a1b10c6289c00f801910022784449895309361b443718c3313fd23be65a88c284a7186c40c801b003220044f08893118604240d08a1b0cf6337a002c0f904a60012468c88113b100160028d149103089407ec8911205001650980fd0b2203040028a0b19aa) (ReplayFast.packedGroup 6 0x1cc0378cad0b7a1f5c32c4893877e34b45558815154e32243278a930c3617b4699867b1536224c2cb8d999b2e29ea449ca8b1b2a263c44989731b2e34a453d4d97811e02341a885c51b053656047808d0cda19bc29e81a1151e29ec2e083511b0534ce3278a93077e2a2c6968aab1912186c2f68d330b221f0c2a2870114f6166c5474d339b2a1f0c3e385450e021c0c18e8a7b151e29fc694803912fa03f46994d958b8a16f453d8a9b1b2706846948d879afe19ba1dfc88b1a5a2aac40a8aa71912193c549861b0bda213c6b98a8319aa16442e285c10b7a29ec5478a9b1a5214f41df89769afb1ba43534d73909e024404783cb1a6f0cfc2144d2d9afa3612676c323065e34dc5418a7b01b202f469648159afa2abc44588151096360240acc891afa222c3278a930c3617b440a8a8b1ae62a0c6c28aab0df6024c04887c30f8a1e9c2c885c50b8216f41a187330ec629ec5478a9b14fe2a7c0d084610dba19bc67686b49ae717b43278a93111635f464488151516186c6b98d85155535ce6b18763153e35cc53f87090f8616442e285c10b7a29ec5478a9b019a0684230866f0af635fe1f7898e9ae707d437d87c30b2217142e085bd14f62a3c54d81a108c21b743378ced0d71205655780930122023c40a834b1b0132266be8aaf1b0220646be8aaf1116024c048808f19121f1c2de8a9b107220d45458815154d322640c8d7d155e024c0488d730b7a1f0454d8835191135f6327807300de181c30686589ae720643e1881919aa2a2c41b86fb154d222e327807300de197c2fe86608c9f193c5598d73155e222c40c881f1036208454d8aab151616f466a488b9afa222c6c38c8b1555222e6be8d7f0c9e35cc5578ab30c36222c6c04d91939a224c4f087fd1b1f1ccc3d2488b950616ac3e186d11116162c22a86fb0dd21c0c5538a9f14fe1cf40fa8d8d8ffa24766a286ba911716ac3e1831d1506030437d86e90e062a9c54f8a7f0e7a07d43fe89e7111624741814d7d8c9e01cc0378d7c9b1727846c4c9e3136d361e3278d731b0b1eac5574d83817a046a6bfc64f1ae62abc6bf8d818f562aaa6bfc64f00e601bc2d583390f8e35f633d8d7b8bc219726bcc71f154535de047808d01c235d61a281189ae701cc03786070c1a19726b8c7350d6935be41d853d0b3e19b26b6c0c1187d348622a8d209ad702dc1784d69811e023418e8323065e2a0c53d80e10b5a0462327c05700b6191432787cd0c312f8e0708be29acf02f41ad4d65887e159a6b1c09301221e92446c9a3111a247c17f4d618b7215126afc6ef0f51357604980910f45356e37d87a89ab3268444589e70ff9355e23c86f50b6a12e26aac5b50f91354e0d0866e9aa329fc6a7c1f50d6d353629e866c9a9720ac1d58cf1111135264f38d4793a624726a2c9e71a87274c4d04d41811e023469fc0e1067a046269ec091011e01c40378bdb07ca109a69dc0e102312f6e048808f17b534e64bd8999124134de047808d063a0cbc69ac11914f5333e66789d09a671b4437486fb153e2a9c0fa8d31858a089a697c33f151534b6047808d00de28ec07680f1066e046a695c3ef139934a606685769a4f224c4b985769a4b0e745f28a829a47024c0488819198333043fe4d218e661ad268fc7370ff9223e416888e9a370cfc5414d17869e1f1243cc091011a0c7419488789a2b08343674d13841a1b2a688c1a10ae134163e987d1150e2a5c681c3a518d924ee4f683f71123224449d4cff88c233ee3a386b499f318943fe4cf586720baa1c2c39d076a109c1c28a8699cb1d1c35b4ce18e661ada66ec0cd19b30e7c1804815885220543d24cd38bda10fc2b44ccd820e246648c89e31185330e05382ee99831ccc3d1487b93ba21ea65fc19f17732ee403643a983320ea41fd4cbd869e091a65dc1e90d6d225e44b8054996f024c04887a8993b186c4034c9b8e3e2a9a43cc245040e2a0a43bc87910ed323638f8c898f522a9a642c3cb0851320612682510bb6176408f8123098a13045d94c7390560e94401495f93b6257a635c30d05dd31a62a687a898c7081c1224c47872a311a630c4f70d4931663b3820b0d91315619d8312931b12044c64c53825a17aa627c01308fe1b1c3658767042131263b387a6986f023c0498a93153616c434f4c33954e20a45594c2f80720422616c5ab1699303e3e687d1170618845ab4c0d906a20a45c087cd170530161c882ec97e311dc3634beb8ec61b1a5f1c5ad0b152f863b1879e97bf190c34b4bcd817a16fc08a4bc7873e0fda4ffc1d90d4d27ce0ff831692b326fc4ac498d8eca1b1a4c3c1e90d9d259622586a492b707a417f494d876a11aa496c3ab0ffd24961a887c48097012c35a48ff83d20c5a47ec89312e615ca465c893133a1ae2447c62511130eac40048878c4a11ac3b6cc0b0ae515be4e989768a8b0d443e34507978e08921f7c9e312e50efe667866c83f70a2c17740f7858a08a2000c0f7145615bc000400580da0efc45489b1125900060fd80cd140603dc51580050182000450583ef0f1228ca1f7ca0b13ea27c400b87ab145e319c1998391073a0f1c1e4831705da0bac04080bf016e071c0f38cbd002a018c50d84490c2a13242a284fc800307ec0668a03019603dc515800500021eac6308a2f13fe30bc413801d003600643e887cf0fa6)))) (q (q (ReplayFast.packedGroup 6 0x1c40378a3b00e62a7c242873d0daa004400986b501d6268419c89d30f92279c38187ff04260e741894d638dd21b226a8c5a50f7127461df809307d2023c02b805b0eba186434f8aaf13a2193e3278ab293a32a5c54983bf01260fa4047805700b61d7430c869f155e18bc40c87ab1556218c4338d97154e2a2c53d89d1151e32263808c1293a3166c6af8a8306721f243748d95153d1fc636886df18262a3a3aec7f10eb926f669587b88ebb26f4555875d07d22a5c1df85ed1ac62a9c6448c13151e1b7c4e88d2f989629fa609c093011a304a644c6d11a5e2a7c37586ed151e29fc4e8c093011e1a7c54d859f107602443e68ab30c4235bc4c9899713a626644e889eb0f72200418e832d073a3222697c093011e1a7c54d87cd15661cf441d8093011a18843fe89e713c2274c4f189a1131e35bc547845117ee12ca4dec3e9152e0efc049808f12c62a9c3e78aa31b5a1b4438086e90e062a3c54f8a7f0e6a36bc54d853d1b6a1f1c3e68aa70e022a3c29e870314fe1ba454f86d1156630cc31087fd13ce27a44e989bf134226f46a8879315060b146974db59032210c42d8ab3151618843fe82c513d236ce3c98db1937e26f26d7c8590d3d36b61f487f10f8536ae36a827e9aa31b443818d509b3f14f424a475d87d21d746cf8aab0f9e01c403987790eee210c6084d9f8eba2a9c3998a971b3e2a7c3e68ab3104617b43068a9b0c421ff44f089e3131e35bc5478da98dd62e5a6cfc0730eba01c435787cd0ef522b66b78d7f0ae51d7639983e9152e0efc049808f0bda367c388875d0eb62acc54f89631556369454d88ad0b3e2a3c6d3c6fd172d369642e869e92c7024c04888571ab522b63108a370122023404188250ffa279c4f289e113a6277c4f189a113a226044c7866d0cde36943dc831d0d6e1ad42ec85db03d2140c21984e102d6131c4b1892f115a01b40f98a7f0dfe09126d2c6d10db2368e3528da188a22a3a6cfc73307d22a5c0498091011e02342f68d9f0dce1d8c35287a91566206442b885f10ba2aac5458a9b0c4211442b087fd151e279c4f0859f13a6278c4e8898f0cde068453d811b063a1ee4372834d14fd367e03880730f9a1df26cec4550b0d366e0f286ed0d5134ce1d287fe87d30fa469985bd1555365639e84611b231db43fe4d5f819a0c8469483ab1abb34e41804d338a820fa2453c8a700d92f6e23085788abb1b9c35245418f56183455743e9952e023c046805700b62a6c30c855d17b61504088831d07d21ac2248c34915150fa62e28aab0b5a2a4c30e85c3151e03cc2c885ed07d220942488aa70dbe333c6b74491904a17b42c8861d092211ac0ba87fd053a1ccc51b80831aba1b443dc89cf139a277c4f1898112e617642ed85730a12026c03688a91a6626c442f88c11516222406a449193ce27844e989e312ee27444c785730f7212443364d33904a16440498091196e1b446c887b88a832a6c2c88093012217b42a08aab0b8216ac5478a930c3a1f3469988571abe215c2c8809301222a7c230857312f626644f587a510ae2acc0498091011e1ccc3fe8807105a0e743d48a8b0f8210a2699cab30c3a2a9c619853d0cda265c4cc89eb1a65363e23088a58ae625e43c3c9bf13461ad22a0c5410d631f34559454194f6156c54d85910bda188441285410b522a3c3c389d313a21ac44cb899913d62292358c091011e35bc3378aa703422a2c42f839108561ac418e8a7f1a7b1b943dc48a5904a18843c389d313a21ff439988a5154e34ce68f87cf154522966ae86d10f720cc437f8a7e8f0f209404980910bda264c4f38d6f0cde1ff455381a10e662a2c42f87a48a832a6c41286210f5e29ec2c88a930b9e12343c389d31326279c2a04787812602344bb89d10ae6115425a86d10f720cc43828a7e8a83209423586210ffa0a7451b80830cde19b40cb82e500da229445189dd13b625844b58787139e27344ef89e3130225cc2ec857309c210cc2a08d1f098d1e1e412866f03422a2c336846b073a1ff4048808f1a662a0c1c88329084e1ee442f8787154d2f6e06087cd15662f6c1f4c6210b2228dc04185ed01e616b42e185c515262a3c55588250aee25d44b9897b13be278c4cc8981131e27344f585db1ade19bc336846b0ffa2a9c0a0816b05ca1ccc14e8d5d00da1b4445487b913620fa447081a297b71f345598621018216440498091011e01bc51d85ed14f62f6c54980ef0aee25cc4bd89e31332263c4f58d33155634f440c882d18662a2c19f8429073a363c4034d3d8122023c235866f073a0684545885b1a6d34ce048808f104a11ac337839d03422a2c1c8833308412f6e53d8ab30ab616442f685a90b562a3c5558bdb0fee34f46998a8a9a7b2094048808f10be2a9c36f8d6f1326265c4e9899913a227ac3dc8801063a0e742104d339ad2349c36886e50d5a079453f4bdb95662aac53d85ed17b61f4c3fa8d3d05da0bc40f2835a97b720945ed8a8b03423414696cca10cdd349e0d0883f0cde333e66787b890f30cc443c8a7e991310a454548939332265a445c06f147602f405b80ea902b12cc547480f88961a9435f843c8c9f21346c043bf8bda186c3278a931116322440a8aa71a5a2aac1df8a8b11262a0c6cb8a7b1a6619ec4078a9b17ca165c6ca80c11a4e263a699c893150634b4555888b0c9e) (q (ReplayFast.packedGroup 6 0x220c003487f90fe001a5ebc02717ad2ea60068c4e971300b45d44613806e184a011c023171133b66b48cec979f1c0c613446d867a376a165c037179d0b2604482ca83a7022416441a3810e068a0d3c087034d069604381a48157006c055401d803a074a06bc02b01ad035601580d483fb00b40fe4441805e11b200fc01f088114fe045853e8077006401d45438116150a6aac7011aa937ce1a585fa9bb30d1c6f94d778b7235da481c0371205303641d8c0c8aaf024c2ab448b806e122a241c0370905121e01b8486891300dc2444485806e1212021c0310085156604985588aa3024c2a84555812615522a9c0930aa50b7e04882de85bb024416e41b5811e06d20ddc08f037500fe018803e808300c402041b7811e06da5e5c037179503ae01980ea81db00cc07640ef806603ba10ac0350429084601a821081e300cc07842e181220b820dcc08f0371085e01a8216842700d410949a389e6268a6ebcdd91bad38be38187c89c5b16746944e2b89021b3a714c1b30d41389e3d0851d0f51389616d87330f41388e65086729c4330743fe4e1f807a046a5fdc1e917f538764e68c1d1a3d386e0f186a69353277c4d44e19888a10f2451c8a300d9385e32488169c2b127424f842f0881384e14e829b05fd38463158800913f01544c5889e9c1f18bc2b94913887e125244cc1b1084d21ee43d8006858f0b1c02a8899122525164e589449c1b0a4c14882fe928727744a14e0b88aa1b1a704cc0b1a51381e2e687c89c0b07a418141f783ee1ada701c44f0d5938063a387fc9bff115429684b29bfb1c243e24dfb8e061f124bbc9d312ee15da6c4c2db0f4126766c4899c9bf31c346aa4df78e1a1f226fac4d308791e9e434854f0f4d37ce0f285fa9be3113c352494b93b6252a6f7c207062526864e989a10d6d37b61da83649bd72eb43ff8d5d874a2bb2674c20d063526ae0668d5d1bcd0f7e0c589aa87bb0f7c03d83dc92e733a44b94de98c7220026f3c0cd0b3615e26f2c7870ffd378e35d89a113a6279c3ff4de1858a0e941fa4ddf820a040c0d08add00722cc2309c4830a32149c3d144138c2e185403142398c22184c0314237847208dc25d44038826100c1894ddd831e0f826edc3c901ba0c526ecc7d70fbe2c5a6ebcb5b0fb22c226eacb0f06ee2c8a6e7c31f1b9b0e7c17f4dcb8e12345a6e1c1f51785012e01c804a9a4b1b74446c1f5111a1ad266dc03519b533f62da8cfc996f0a943d24c898b5615924f0c18b0b1d228e4ed88a2934710e426c499796ae170459748c180da035445489b111811a2668d85728c9f36d402b8aaf0bfa2a6c4d18aa70c9e206441c8a8b0df62ff2327c9a3154e015c2fe8a9b11161a2454f85ed0c9e16442e285c114f62a3c37d846113c22acc3128cb710ca2a2c0d0866f1326265c4e9899912ee27ac2bd846b1112030469249e18126024442587a88c9f268c55386fb0c9e2acc4dfc84b0f85193e4d18aa70bda015c44586890bfa2a6c37d8a9f0ada26fc54784610b26024c048808f011a18943d487a310ca1ccc5458cf913ce278435289d313c615844bb898f0af619bc06081a10c9d26fe38384429347015c3448a9f1b861a2454f888b0bda2abc02b85fd153626fc4d148158126023422a84611029268e41a8c891b2e2a3c53d85930a7a118436a89a30d6926fe3448a9f0b822a3c36a888b08c2015c2fe8a9b0a7a171453d8591155e20d42f689a30daa11846e186b4934726744d189e3137e263c4a98979093a15e407a86749b871cd46e14d5b812602446ad46898d121f6c02b4d238b82322264dc5fd00ad1a263748689111617b43e188191936218c425886515362acc54586251a4627844f1898f1b2e29ec2cb8d529a47218c54d884b1566189469146898dd2164444585ed1b9620643448a9b0b8a29ec64d884b10ca2acc5458625034219bc4cb899913d6348a64dcdb5155e326c5514dcb9b6a2a8c65b8aa70e3e2aba61bc56f0ae5222e6da888a918f274c46347878f0e27a2445cdb71556015c1df8aaf1b96222c40c8c37103e37326e5cdb7155635ce2d58a929117015c2fe8a9b1b6e2aac1df8a930b1235cc6cb888b14f6159c6e68a831b960ed43ef8a869b9716240608aaf1b96373c6e9c86519a9373e5418a8b03420c843ef8a8706ee0fdc67583009b972a9c6e587ff13c2278c4988dcf063a0d2c1a78a8b14fe06846e8c2c507f5373e3e486a305dd372e55387371b8535ce02b85fd152636dc5558057077e16ac5e985871ae6372c6e6c7d71565372e2d587fb195a0ce44388dad8df61f226b9c5ab067e1f1c4328d7315661f246bb86e9191236b4553495793a6255a6e4c5a91755371e2fe8a9a9b8b1d1c6a74dc38fb62a8a6e0cd470601248e49e89229b7f11546dec0c10b1d36ee0f286aa9b73079411f4db79b0a36d630380569a9b15840894d1b977e25e2221c093011a28ec03984b90976110c24543858122023c1ce83851a3610a21c2c091011e0e124e8c5931a991d765c98a7a8c9f044c53d43e998ae1ee202bc3e9077e024c047805700b61d7455786190d3e193c1f4875d00ae016c30c8aaf13a20efc6c08093011e1a7c40c807100de28ec431886717a62a9c54585870182365c6448dad0dd21f24612831d06722a0c07583ab0602003c4918211127a1b244f68daf8e661ffa6d6ca8f08aa) (ReplayFast.packedGroup 6 0x27440a586729e2b047c2ed4f138072126a788c1890149068e0d18f0f913a2382274c67309d219ba786c20f0d9d3c2e10483129e130d94783c92712653c1601c8e8f893a3a3c24f4e3b805e00a471d8a509e072c6442f8b369e031bac6514eff918e264a77ecbbf0d75390e3a28e429df70ee41db8ba49df314c422e849c9def0e947794ef58b86337a779c3771de306841fb4eef8b2a2d32776c9e7186f118461b412782e6026c0934eeb8072041a774c17502de041a773c00b12d13b964ac84949dc7002c4c54ed795fa3b5c5654e7b924e0d922fbc5f71cf53b8637d8c149dbf0b643d44edd8e8e2db276dc8df174a068c76cc5310ce53b5e30d86251d0a2d2276ac5ab0b8a2afa00dc01b003200040824ed399be2a32768c6d915bd3b3e22a84949d9b1d1c5af4ecb96c21cdc5af4ec983ea33c667887fe9d8f072c1324eb38b9a3aca762cb2b073e2c02760c0e11d813b0e75f820d0b1e19347564ec18b6e11e42c54ebf841a12047564ebd810a02241144ebb887e1aaa6bbca8314f635dc5494eb98b6a38e275bc73d16413ad6591873716493ace38087c29d3b0d5c74e4eb1819a2ad2757c183084d3ab6006800900693aae01c82269d53139438d4ea78072127a752c6e70d4d3a8e3ad86c69d431ba43524e9f8e6e2eb274ec5b90f8d3a6e37486fb1d332d7439e8b60973f10fc5cf4e978e7a2eb274ac6e916413a4e29e85a10cd93a4630d80c117a53a3e21784409d1b30845184e8b8b561f0a744ca9d14c22ee2743c5a1007206840834e858b5a3a0e07085889d0307cc0f78ba69cff225c73ec5ef1cf714dc3364e7998c2154273bc2c507e939d6070831483fb08a411381bf03f939ce16289dc9ce32dcc29e8b349cdf1ba437d8e550a7a2daa736c8930cd939ae494898319020d8a734c43f039e1aa2733c2111ccb071c3534e638ae639866bf89d09cbf302c3fe4e5d912227b272dc6fb0d4d39661da8bba9caf07d45904e558dd21c045994e5386ae1f2a728c3b50601393e4f287fc9c9b149c2414e4b8f9e2cd2724c6eb0d49391e225843c9c8b2e943918bb69c870aec3c94e4187720edc5dc4e3f8dde1f1271ec5c5068a1f1a5d9c123176538c62e28e309c7714f424e4e398dea1f0a71bc08b010e19ca54bca97001a0024005892e9c6b0b144ed4e3392460bfa718c3570f8d35761a287c49a0b068c44188e0981f303c6118b4f189f18bc5a04c238c42189459f4c0f96ce2d3430e8b5a9793303c5b14bc796c617c45ab4a778ca619540064a738a36149425c453b873e0ddc1fa45358a7614d45dc4a6f817e0e3c1764a6b819a15ea533ca6715a20cc455b4a6786520c9c55a4a63866200e41144a5f96ce17c45ad4a5b855a0ac40e64a5784161b3a529c6f10d8d293e29285210879292e01b80330b15291e38f8ac89487146c2ab4a3b96be17c45a94a35947628d251fc3a5076a2bb251dc8011462357251cca3115f6347c57c4a35960622245754a31876a2002516c53d00721272514c6570a52197403d818d0ef61afc2c5465b80f6197a32bc65b00fa195a512c18d01d9288669c83029413282450eca1d0b3e16945614a1d9662168c55e4a0996c62b2c2d08b3893fb28244fe4a1997922d7a021c08d0085285650a8ad106422ad250ac32b063e2ada508cac1019a2bca504ca09168216745614a0d8ace058c2b14a098b2a168c55f4a05933216544e34a01925e17c44cc49fd96c62d242cb8aca93f300dc01a86ce93ef0c741a8833915922bec0d08bc693e317044f1c6f50f91277e1cf831f07e9135626a843c93bb068419583fc93b70e7c18f81f505fe33ac1fa49d3905a34124e5c6d31845272640f8cf8802b28a400a49c7942a274a4e2ca0d1395270e50289c8936328c44e34999943a27124c5ca2d1385261651a89b0930328944cc497f9422262a4bdc9fd130925be510898092d328044bf4967941225ea497ca1912dd02064fc8968806327dc4b34021804200c200bc017125d010e0108042807f008401f40418042010201dc085005200ea006c00d0101002e005808080130024040401594d600524e9ca570029272e52780149393291c00a49c794e600524e2ca5f0029270e5378014936329dc00a499994ce00524c5ca530029261651f80149303298c00a497f948600524bdca4b002925be52d801492d328ec00a49679472005203bc077002901d603a8014806f00dc00a4035806a0052018c031002924be4f8801480f301e400a40338066005202ac92f00a901b64c5806c92c3262c4b7489d93622272441c9b11105001e4d88006928f26c44a3487f939621fa475c9cb11d522fe4e588be916f272c45b489593962252471c9dd11c524fe4ee896091d3277447448b593ba22d245dc9db117510d64e98434838b277c0e2409d93be027249ec9df1301249e4ef8926915f278c45748a193c62282487c9e312fd0a7e49e829e916324f4458417b927a05ea466c93d119914564cc8514921b26644c248e5933225ea3d6c9c50f59238e4e187ac91b727243d648d9938e1eb228ac9690a29235e4b38514886b24fc21a429f921e0a7a46ac90d053d071647181c4916323940e2417b91b605ea457c8d502f522ae46b817a915323640bd409d91620272450c8af013901b6455806c913b22a403640559142015244dc89b00a9220e44e8054800f))) (q (q (ReplayFast.packedGroup 6 0x3afe162884113b52f565dd8b4285870b0c5dc4025804a2f521ccc02507313ab60128f589b7300947c54c75804a31d2684c0251d7d317e0128eac988f00947614a4b804a317a03bc02500ed01d60128074806700940194079804a01e201ac025006928160128a4a806f009401b49f9804a27e2209c025082508e60128238909300946234063804a018a257c62f0ff90be601280350066342418b84af1092261442d898b10c220646dc89c30fa6259c1da82f893330a0c13242f9804a26144cc801500ea00d4019803700ee01e43e887cf125e19744c087790c42163c3678d1f138e28144b786d31396279c2b78d4320420be46724d09895e21844cc8849130a216c4c588191b72005418e834706920ccc4b4897b13861b842d187b9139a30746848e8d8fa6259a684c025006a00dc1da8bad13961ccc367896e895f00946dc8015072201dc03c84af063a0d2c1a48333131625ec4e187cf0ff21f343e989850ef2259c1da89f90c1a25bc4cc85a3139512be25783911a12009404082eb050e104a257c025006a00cc7468317004a12bc03a8077209d3a3601284af00ea01dc199904e880f0e44203815b05d912be6dc80150722108c213831d06960d1c1a48333131625a44bd89c30dc212bc3e881b1208e24bc4cc87d30f9a168c4b389850f72188474644af804a0e4403a84af036d36e6012839100ea01dc42f8db920960d24199904d00ba1fe482784270c1a06da826c85f07221fe40128db906660d24040904b10be0e4403a807704724134213904f8f9a1f4c1f2504d82be06da825c85f07220b640128081209536e6012808110be0e4403a8035006601dc6dc82d92097104c3fc4db990be0e443e984230f9a0c5c1f24505868e36e20bcc50502f14126312866ca08f208c41790071309143e2bc850f0aed411638385c70f85410e2e38e38a0830614076503f8c5e347a81ec6f3183540ee23090398c3a15ca81bc0c1063540d6065903482f704841d1817aa06b18c42bb5029807240a2819c0e906353b3e7678586a06305fc214502f8a5a0adc3d148ff818223fa816c62f0aed40ae2a5879ea053116c24d502781820e7418a50258b7a21343e350238c5e2002810c61d0aed407e42787c4a03b216c3e2501b82de05c44005019854a0b8280bc1b50d3d405668d8578a0270abc109501188c23eaa807c2b104251c5638a8362a01b06b434c500b866a0bba804c29905220fd2354c6e70d51401e3e689b0a00b11840fa873d1bc5400e16290018a7a1e4a7fac0c11fe93ffe13a83f49ffb16b42b34ffb8de61b2279bcf3700753fe628786b49b8303046e04ff799ce0fda31bc63708ba15ca7fac19302253fce39b87fe9fe31bdc3e44fef9002332c1884fed820a24641814feb8e9a228a1dec3bd060205dc4004fe9877a3f9e06483008d5b1bfc356492b910624aa1ffc2ef07fe0bc27f2c1e914413f8e49183029fc3034c2bb4fdf97620c0a7eec4611bcd3f6e1dc8e109fb338343c94fd78c3a27427eac3fb02920fd26c8c6371b213f4e30e8fb29fa30eec70987fe9f9f067433a4fcd8b623f2e4338cd49f9319ac49c4fc78d8e1b2c3b382109f8b037c0dc4fc386b21f1a7e0c07d09093efe34e87bb0d313ef616289de9f7711846b84fb98236045c0bf81b89f6f3cd41fb4fb5830606e27d9c84113a13ec62d385649f5f0d447d6c0bd05d93eae2bc8fa99a361ae27d3c3d509393e960fa80cd08c21b7401c8de712f225f433488cd1246089c08383eb06093e8e2328467174d0e661cb839900c5122e21b848a9f430ddc71a4f9f858a1b843c9437b86f6066c1fe4f9d830606d27cdca9b001600244cc4f9986720c4a7cbc5ab0b0d3e560c280ea82f305e45d24f9386020a641814f9188b215e2770c8651dc131d62b2856702ca31d25eaca6f17a93e3e35184fc9f1b11347964f8b801600340194bdf8a962f7a7c4c58b0a4a240a7c3c5a50b362d227c2c6fb0d493e0e14386a69f031b9c5b64f7f88a615727bec08b010a127c5464f7b8c661ff27bcc54d0d413dde16c87a49eeb21742574f738c1a17f45ac4d918e8611746c84f7190ce38c27b7c107119a25f27b6c86718113dae38f8b749ed3242424c4f6780fa03b27b2c1b30d353d8e28b85529ec317f42b24311862218ea7afc43b0a3e120a7aec69b0d42146c2a94f5b9a8609fa7acc6470c863ab27abc08b01121e4a7aac3b71ea71d143ff4f5182b61a821dfcf51011e024c1df86a09a7f18342b24027836616cc69f4025804a009c3554f51811e024c34f4f4f8a5a1a827a6ce5d10013d2e287849c9e9316bc6144f478b763d162fe8cde975716bc5d54f438dde1f227a0c32b1ded3c162d08f049e3b14f42d08e930bee19cc2fc8f1c928b007c4a2889a9e7f23a4372801d14c50a6e14a829b044d3cf6113822504ea0b2279dc32b03420fea79cc1ef0d6d3bc61d28ef09e6f225444d4f359122266a799c4590ae53cc62288f2c9e5f029c2b44f2d8b52158a795c5ad0ac90a4e14982269e53181c2b24f0f9e1e0692793c5cd191d1e1e3a8845f0f0e094a792c4510acd14d604585349e4715ec1f7895299471bd465149e38b9a278a6bac0e10b7235d2790c1cf1af9243e487898e9e3f0e944004f1d832e2ee278dc5c119bd3c6628f84d8935b21ec77d472f935a1cba78ac5f31e293c5e2c9814b8a7a) (ReplayFast.packedGroup 6 0x33cc1125087804601bc03985870fb619727a6c27704fa0ff276cc4f109d619d26c0c0e7014935de3148ed89937248c662497792ee279a4d0c1f513411e46416862111110efe21d848481eb18942cb8bbd1a7229aa011c023151e426402bcd231555008e02b8aaf1b02015c557909521362a1c1bb83bf2126326c049808f0b7a2134431869915662a9c30d83a521422a4c82f8c89087e35dc5418a3113ce27b46a389571122008c29d8d9906020fdc06080f901ea162c22a849b0f22125a011c3e700b2016c0114d77a142426c5439095077e213455983a5011e326c04985bd0d32186c4318aa700ae2abc1bb909305ea42946bb8a7f210e0b147a683f4a143426c5439095077e213455983a5011e326c04985bd0d32186c4318aa700ae2abc1bb9093100227b444890a1214a29fc16283f5210e3662852c5bd21470d0c71750a1a1362a1c84a83bf109a2acc1d2808f1936024c2de86990c36424c40089e71a8e01cc037856d0cc23d8454183e700b2016c6cb80230fe229ea84fcf5b13cd42762df8d82a137426455583bf10c62a9c02b8aaf0fba35e284cc0571b09425e3178c96a12b015c55783bf1516219c6c043bf80ae0efc557509380ae2abc40c83bf877e16f46c05091868a1f22847c32306090b0e15e82c2a11b1ba43e2508b91fa254a844c0c117c9421e048808d063a0cac53f81e50e06091a842c0cb0c7215da840c33b1bdd37460ef82f099731b8c07bc039065603da423c1cf04490de61bc83f48c031cdc69940579972217442c8aab108e206404780570126180430d86991ba2169c5494dd19972206442c8aab108e2174300806f00e201cc559862f1b8f1f4454b4ba18dda2e8265cc7cd00ae024c047869d077e01bc03987d10b4e19823f8c3ab177918064308a8b15661fc41d287d3150d015e30080568fe32acc4308a8b154e1fc453d880113ce315c65c831d065a29fc0f287f305d532e665c8a93088616442e487b90dbe2a3a65cc5b3017a34fa3f8c86115160cbc65c8a930b4e20044f38c570fe23d246a88a8e9973218454584430b3a32e419787b90dbe16ec5474da1832e19ba69ac0af022134b613b83f499db0c6c11983149827015c44585951b8d21e62cc8d8e8ebb06846964541814e0422248c6d520c1110e2218a9f092216646098a8e8923110c54f908119da2a3c3ae80c110f21b443768a7f1a6a1ee44eb88e509221504799449190f21b44840875d0182110c54f86ed14fe34d43dc89cd0a8221e436890810eba03042218a9f0dda29fc69a87b913aa19a424886e7154e33b45478c1d1b4223cc54180c1146e27d48428a7b018e00e443f908703fa0b145458f4518cd36868408ced151e110c54f88790dce2a9c6608c1d0da21d7406086ed14fe34d43dc89d50cd212445418a37010637446d0908514f6032c01c88a7210f0aec0f58226a10b023c0468337023137460608a37011e023404180c7019e29ec45381190e8a0cf440283ad151536863ae80c108862a7c43c86ed14fe34d451b89f510f622f46d04d35811e023469a4da1a10233b45478443153e21e43738aa71982307424886ed14fe1b443ae8a3701061ee44ea89d90cd222446d080cb0072229c3a282bb100a0a641134da195060304047808d14f6035408c817502da0cf46e88a8a8923110c54f88790dce2a9c3768a7f0da21d740608ced151e420451b808f011a020c4fa80cd01a603441938a7b0f7204644e68c1d17620fbc24885411e6633046d08ba689230c9c0f68cc5092136861dd8745100933061f7863690f31eac55786a50d4e112c0ef8081016e159479480568ebb36dc3ae8da10aee33b45479081012602442b788e513ce275c43c86df19822a9a43cc443153e4204047808d0f720c7443c8d8314f51d763ae8db70ac51d763518443153e1bb453f86d1210236dc6d0857711ca275c3dc831d06621d7269ac31d066234d27a2c39d10013686049808f0c36189434c8a9a99db110c54f8c138dd6304a221c56d210a150467689cd1b4220542218a8e902b0fbc64b44438d5e15b422186fd08a22a9c40a873d20c936863fd856d0126023c03780731b4133b63fd856d0126023c037807319da36862ca859915362a3c7a2866100ae1a62676c5410ada42148408091011e1ee43d5831d155e33b454583910856217c553873d114a11846d08814a10b1abc049808d00e61b4436c848b151d15063128a9b011e186c04985410d31420e05e8564891712e424584baa103206441283bf153522161e0833300ba41fc0aa815b06de10843ee82a1110a0baa83fc33305d941f61bb8aeaa0f71c241a187c4a0f3208c3fe507795d62c5c6e28b0ea0eb27b444883f4a0e70c5c8098314a0e320dc29d506f873e277c783cf0706c541b6175906b870e0e240315069824a26d2833c6f7184941965ec86b4a0c70d3c1a8803e921b24344f550618b36363a82fc5ab0ac5054e2f587df02fa054c09b505d8eca190c295505b8a9e16ec34b50598de6081610286c8a0af2be438f8afaa0ab213c61d50539506002c004800d138541462fe8fb0a09f413459488271709413640d88331655412e5948b151b9a2bfa823c54f10d21a827c5c9fb14f2227a396c055135e1cb24c3c3b5175a0bfc39989869eb302dc05f813892f729ec005800d001225ea761cbd505fe0c040fa80cd1589)) (q (ReplayFast.packedGroup 6 0x1bf4553883b15661cf40498a9320f227246bc8aa2812715b444580591e622a3a041c3b505fd01ce02c8da280af0164547805700462a6c2d18c1314f501be02c8d23151d01660118a9b0126024402c8a8b07e2200c557881515561bec6ad86a70f46212c0e787331566020c0378a83197a0ce453f87c90b2201cc0d0832b0072193c4f389c91ae5193e4638469020e23fc1124073902a3664555406f80b22a2c40a8aab197a29fc18f806f13ce231c0118a9b1b2e29ec0d08039215901be4018aaf102a2aac1f88d5b10962acc04880930df61e8c399802315360164545883900e201bc0398d330ffa2a1c31090b2810720545558cbd14fe1b7454f881515560fc437d86a703be32f44018aaf1ab6212c559864f00b22a2c041844b010202dc85a8564902b3614401c0231536016454583f112c62aac41f807100de01cc3e687d10fa62acc54b8a870c423c7c4f38c5710061b443728d2e9007008c54d8059151620fc2cf83f10f720cb40268a7e87e301645458083091a008c54d806f00e62a9c40a8ab307e22aac4018a9f12061b5439e89f5155e1f444e9865d13ce350c13f8f97152527d640a8ab307e22aac4018a9f154e1cf40118a9b00b22a2c420807100de01cc38f8aa30fb61f7454b8a870c4217c463989eb1126365c7498a7a87e32054559802315362a9c29e80591516167c36f8d8500462a6c420807100de01cc3e787d113a62a8c54b89e713d227ac39b862118ae36c444987b90f260fc433948038106112c40a8059091a008c038806f00e6193c37486a7100621c43e787d10ef219745f786c90906071c85b80809007200c374864f102a2acc02c8a8b0ff21f0c5578cbd2169200e37486a7102a016401186b105c61f12358c7f310e10e16230849520ca254a02dc199197d016635880930122016437d88650f51016604189f515661ac421f8023153601c40378073154e30cc29e805915461cdc38f8aaf10b60e143e88bcf1c622a5c53f8a7b0c421b8c2d0880318723a9a02cc08313ea1234039807100b22acc54f8aa70e7a1b544818023153614f4619806f0fb61f3c54b8aaf0c421ff44f389eb1a86224c13f82c115261644843405980b63234358807100b201cc37486a719c2003c3ee8c9904ca1f6c39984d70e39326664c8d798f9e2aba670c1df010132660118a9b154e14f44fa8c3315661ac4327807100de01cc3ed8a970cba17c485b8a930b2627246509048991b112c0414a378dd22ff24fac6b1109e024c04889f50f9a1f545578c8d154527d635886fb102b1f346bc8aa68d632aac6c287cd15562acc0118a9b104a167c3d58aaf072236d43fc885f154e1b7c6e389e718ae32643dc8a7f063a2eba160c6210be219b210dc7251771052e01c832b0451020e35286b11556338454980231536164c3748a9f08c21b4437d8aa70e0629fc0418ab300e601c4037814b134a23942b9861d0fae2a5a0a5c08315663eec3ea8aa2810711840118a9b0a7a164c51b808313ea20a4312873d20ca263c4db8953029619cc3c9849d092a0aec16282c109de00e410d8bb70d763b6c5df816f13d22012358c02319c22a4c368848d0f5e205437686e7154e1ac455187d51566110c2e78db7214d1ac653f8023153620ec54985930e3e2abc64c89cd183a1ac483cc6251a3d32663dc831d065a0cc45458a7b07223eb240ac6ab102a1ebc24681e50e1d20566708a93153e11840118a9b0b261b4437f8a7f20f22a0c1938815156632643dc8831213532660fa8c9913a941e63688ce115262a7c0118a9b0b26118437f9079102a2acc862c7cd1b09430e2c98c96902b008c54d8593104a18943dc8815139941e653f8a9300e20c741968a8b0d56077c109802315360c4c18b839d0796030455988251e5f18942bd8c0b08d5338683c8aa70df61bfc3738aab14fe338418e8331064e29ec54180e11ad21aac0e3907299c341e455386fb0dce2a7c37f8a7f0da201c435581df042633842b6888b214d35a60708337062d338635581cf00462a6c555859f14f600e467081f51ad22a0a670c0930122089447c866917b227543dc881919c21e926b4ca7b00722aac0118a9b0b3e15b444590c3151620fc0d08d6913ae342c7978108a18700e40118a9b0b3e0ccc18b831301820e741e58ab3104a1ee44ea89cd13ae19a44ac8c1d1a1608943ff8801020e1acc333849ca0f315b4445907920be2aaa83cc6d120f2315c0118a9b1076167c3dc856d1116158c2d68a7b066236ec53f4d699ad21ee26bcc7d51af22aba83cc9e721863612314c6290e8641e2861c023153620ec6e3c7cf0f9a2acc0118a9b00e201bc0398aa31a3e18846e350c18df6301a85fc3771f7932f63818091011a32f285ec0bd21770d341774cbd83ca32f285cc1e5043942de644809f17a542d60118a9b103e348c53f807100de01cc2c885c50b5629ec549832b034218944b284830d8e1ccc3fe89eb13da224c448866f1dee17c454390b38fbe2a5a618c1e9186142c60538d0b021142be7f189a6a15b008c54d8d23151e16843278109020e029c0668c891525394e4328e52a157213c71850a9818224ae2ca902086fb24ac1be50a7817a15a2609c5911826420a852c1ff0625387e1a685c3017a387a850c0c9020d41a644188b901551d668348758a1371f3455750998796315284ac3032127) (ReplayFast.packedGroup 6 0x83c18d913f0b0a295a8a8c0e10b6616228a7c71f16dd11d62d48474a29b17b42b1514ba28a44fc1eb8811223a1b3a53bc00d08f629da7fdc7631ff5452623f8036a28f03a4876513fa28a0c6c6c290ed227e00ca8a2c3d92065450e07483c9063544ce24083c9078e44ca8a0c71f170944fe23f86cea27b1a843218552a27721243fc5069905e2dfa274c4130ff1053e59e8acf1aa2275c4498d0b0b222ac45198b67034227d408484e9029e41a2340c6810cfe1e9289cc009001a261213cc279057e08a289bc0e70b1d44d61e4806f06660f1c5598316a267002c88e51318ee21dbc559512f8eca1d9c559512d965620f45bf512b8a9a44a61cc87f8a24f23ac44d51258e3e2b82891c65501d21b142c751218ec6214c40b511f866a37ba88ec47f0902002401b4e2b841a002c3b98e2aa23705740da49c7801a002400589c699070cd46414e17841e01643b98e16a233083c684858ea22f025c06b51158ed22a8a889c3750a694446264852b09ee10f2887c38f036d44363708ade99cf168c3708ce721a10b861228243050e0b82885c335155d321e6438062a20f017c0ad9106a2130e6c02f815d02ca441e2a98698a20b0cc401c87b91a1a0412881c331007223443dc510196762cd438f8b36a1ff1b241078080a1fb0a1c16f50fba1de2d2a87cc519090543de2e78564a1eb0b7430950f38b7e3b6c2b250f183be0bba877d0d9168943b63b98775156543ae0f386aa94ef29dc2c74ce799ce1ee2874cb711b362ba2873c2a305bd3fae3a78fea90f31d1c43c50e581720bb23cdc79b0519438e1c7838d00c5438605d8062a1bf1c342e083430f91437686e8abb06462ada86ec32f06522bb27cec6a11f3a1a5a86dc5c10e0e26fa86cc71f168d435e1428268a1ab0f5c869c20f0625434642090d09d8f3b1c3fe4d598e8e356467250d1858a3cea726c6c91c9a1b2a867c1df0d55098e131800aa19b0ccc53750cb80fe296c36786c90dd6120a864c20d03fe1c3a863c7990d350e0e38f8b4487030e0c1c08062a18b1bac04050bf89822ee26b3c2eb1ace0bc27ffc4610c5e2cba696c27d1a5909e613c8ffea0db0c7c0f68cc4a0c70c7417740238046418a756c02320d9009601180248733008c1cc4d3b80463ab263ac02318e934260118d08988f008c6234a4b8046292a005c023001500260118008801b008c0064a77804629da209c023082508e601182389093008c4244bd780462f5a165c023059500fe011803e8083008c0204bcb80462f2a031c02300c50d061a08d3aa16f008c304860500c542d60ae8faca1670cbc2ce87b897b716645ed50ad866e3e9605e8fa4a1371f343e88b5a9dc7008c0068ee2a10f14942948d14a0f3008c83c86550ca6002283cc0230caa194c0058a77131541ae5bf83ab164941965ec8da2a0bb2bd40fa8b5ca0b30eac1804de58e7a1b546f250418d361a7c27c85529f77008c8354fa580463eb417780251f470a2c0b2839a9dcf008c0068ee6954f008c18b86cb154e1b227cfc1e505dd3e5638f8b689e833d04417883116c13d065b1883516f53be6417883316493bde2c48ef3813e03aa298c45f0a621272778c2b104213b6e011860b0c1e018a763cd450d6d3a2641583ab10093a06011800b001200344b34dc7855609926dcd04f170136de5818827162536d64d288e50b26189464b4da383ea1b7435c4d9988c2166c4458d1b9a3615ea6cbc51f0876135a5f3c6f917cd3616073831a9af3076452d4d7380f601fc2418d5b802203b25f8c18517e13506240854b20b934d60ad81b49a5f1b9c3644d278dd61b2223ac4750b0d348e650846a99c30b3c3d24cdb80463ddc11c4cbf80461e843cf82d90a9a08e442487f8997b039403a4c998aa61a5a62ac20318a932360cc853498bf16c42c34c39841e1b22619c52500dd304e10581cc97e3028c09b4b9386420e7c5314ab3804600246dc4aaf84060c4a0ddc1b90376056c01e81169557008c005800d001226c2553c18b17952a8e1588058953f03a42c4405980460162549c59b15251fc619087f093eb168c4fa4a9b905241e2549c31f1f492a3e0178fa2951700b474048798db221e2543c73509212a0e4168f4094ff20b47784a7b90723bda531c8391de5068e04381a2943f287c74449f5865e349a4e9c837217d271641e8f9e9333164c77c49638dca298a445c6d51f7520563b3905882f3022c0bc45b78b4e34fa221c2a91d8d0efe28f83be87e307244cc409381463e52048cb690e3e2daa047c02300160024006896e811b008c0058009001a2712040cbf100e101ce051904080e3008c004800d001627e2037c02319b501660058c5e80af0d147934023804601bc555807314fe015c1968a8a80af01bc555802300e629fc1988a7b063a015c0ef8b9280af02340378aab004601cc53f832715060c7402c8a8f00e2020422286a50dd6084c02b83f11565015e0378aab00b22a3c0398a7f00ae2a4c011833114f6170c221408d80de2aac011807314fe0cc453d832715060c74047808d01b234d2039c023063a01645478091011a0794382824680af01bc555802300b22a3c1938331150629ec2db8d40804701645478d2300e62aac368805700462a6c02c8a8f0dfa2a9c41d87b9139a3074862809290070ccc1f8c3cb0625024e5558059151e1bac54f80231536))))) (q (q (q (ReplayFast.packedGroup 6 0x2dac3a38b72a4b30aac152828ca4af2b8459a8ea7158d49563b4852aa4a7494c5b28b81107e2ca2929d253164e20e45b15253906220cc58f430b8fb60c2a928c9c9160d0f964278cd486170f942f0830aa48349049278b6110562c7a927c829105a2c92920cb6716fe210459551f3904e208c59246038c06018a185c44b0615465e8cb91f2a47f11846f243dd82c60594178430b8d460f9427d85fd0ac2156c30387d724820c2c1ee86a3238648fa185c5610d460f742b086a3216e0bbc2f182f106120c2c0528285039a493c4c552418fae0f942b086a30da21b9c37d924107bb0ffc1ee524189f6470c2fe8607237e11442ad8561073a49042c3922d249f42dc30382ef05e20c241858285039a178c3d580a513614906242807d0a324902926cb07019a2ae2925cb7716762d2c5b7888b16f94606871918099cf0cbc6735249a4923be677c8b7b106e2c9a924cb29170220f45be5247866e0bba922c187014a01d2921d0e305e549061f0886f196f0acc65b523fa4760f7291ed23d16ca20b4594523d9042207c58f523b90e232b275fcb1516ca2bfc5948b6f16fa3afc573523996ca16545a5522790b63a721f2c7db07c947667dd82f087cb1f7c1f2496f938626c44c28981002a25a44b7881d24061a066a28c0287cb114c22587d70d02489c35191d924720f9403b8d6ba1c635aa91cc4530d021a8c8e14025804a0baa025cb7516722db45728b4915961d1c230804aa3a72cd45708b69168a474c563523796ee2bfc5b78dc515cd48969128b84a0ef2c3483b8ad2a46b1de40385069a0d22e145c0882316f948ce586873d162147be5f885ea97ab2bc45ea8ad8a3d32d845ae8b5f15ea480c56e5157a1c60bc2340d157244e1f5c1f0807f23b20a9415782b307ba1a8c225845100ee02dc2b291ef0bce0294185858101b21b3c32f80410d0208fc2de870ea32f465c8f48837165548c65a3919d0af948be38f8b7aa42302cc05251d388c23c4a8abd2270fae0f8403f89a323b20a9415782b307ba0e7436885eb0fa2476c2b2844b08a2164490880771b72028c18b831d187a0cdc8ab92150d9e48b43dc87ab139a2ddc8e98b84a45b2e0c5ba8b3916922db460184611a8a33ea00dc01b13f5455e6dc8591087e1b44828858f2416115491687b913aa25643d59157167548b65938b3916c62b945bd8acb007243447e4849aa4572c8c38f8b24a4532c6c58c8b2111162c92913c07d1346477a912cb790e3e2dfa911cb2318062c82910c07f07b5487e3a38806a43b169c90b521b8bd6476c2b2521990ca302290bc5890b0e2acc073847b006d48562529212a3d747ac78f5213886e120a908cc890b8a1f0418b920f814603b2906cb770e8e2dba905d2070f4a1eec4375193a3262c9441c8b60a4130d341765207895a13dc2a8520580120052901c1f5176948064128b60a3ff2dfc5b3883b170541a68348b83103a2dea8edc0a123b547f65be8b2910822d928fdcf6b170147e68cd8b8516fa20a45b251f782a61a628fac05f00c20e6a8f9cb8516fa20ac59451e583b60a328ecd1d923ca002c155806f0d4607328f8cb3b16ee2dbc5a58b7d159a366457f5069903641a26ccc0cd1b3147be2bf8482a3cb063c0c391e50bd547b643887c6a3d73974541426184c207328f4c81d232d474e8e98b6ea3cf35146e251e58fb6268a8f1c8010ffe46ac39e91aca3c321a43d251df831e061c2f551dda38602fc0ed8062a3b7055409b51d980fa1f7c03f87d707ca0f848ebc6a308a6470a8eacb8716722d242c98b62a37f46e45c191bf1709474e60e8c02a10f01fc03e800f0fb608340e6908704d2017409b85eb0a3e148c68a51d1970a2ddc6ac8b6ea39f1c7c59151cd87062d2a8e5c71f170147263d58b7ca38f1c7c5af51c5a0ba2b728e1d0e323830ccc17551bf90622d9a8dcd1bf23722e028dfc81b104a2d92826c3491f5936e68268db89dbb3b745ba51bd970646ee3d58b84a373207c5b151b785ba21bc3d251b583ea35628d3cb3b234e2df28d9c34f05d546c65c291af969618945b251ad96ba18945a151ab96fe2d1c3128b60a3532dc45908b5d16862b7c5b48ac51536397486851a7970a2d2c5bb8b6516de36d444551a5968e2dfc5b58b73233a468e3a388a4a3432dfc5b58d5916e5467e0668a47158d46765b58461166d466e8cc8b7f103e2d828ccc81d106a2d9a8cbcb7f10422c927b5cf6b16f546565a4862516c53bbe5b38eef1705464e41b8835163d3d067a08b7d170220ec5b251919a6a1a628c7cb8905fd46363d58aaaa317154c34c84d902a546263768c4aa30f18246444beb8dde2faa8c2c11b1c5e010a8c1c3b107662e928c0c1e5068e0bca8bfc1970cde05dc083517d83e61d2c35b517b8c8e190c89cc00b22713de64348f78a2f313dc27d86a0a2ef0f1c21451758ebe1d84559504da09a2c9c4108b82a2e7018c87190e4a2e313ec871516f8c3a16542b950ed81d643b400786c70d9e1bb4108516d81ca163a8b5c43f1b3545a62d69082a2cf16b48b080bd0aca13ec209839922cb07841794f37833e068479b5163902e1f3443a5161817a3ff2646cc8d07f5457e37686c89767047c5d9515d907a0cb473b515b855e08428a3c655228d45660858ef2a28f194c02c5123902e451c18d91232231455e5739155959a2df45168b64a2a7) (q (ReplayFast.packedGroup 6 0x1eac5948b6f16962cec5bb8acd21661d1c60f4f63a4e63e1c2ce8b2c9bc32c141d28b18988f16fc84145e7900249843a38cec843b08543ed87d70bce114410e8c4698a71494242421d98a6114c351821d18a641a435186d1237a47ec2298d6b196a45a45048a6701d61ee44e68c1d1472186c5eb8588996b18f42d3921b1346147c2c34c53a0d21a8c368886d1bc21bb48de8c53196a47ec8b490dd14121ee265ad25b1969314e82880bd18a5378643690690da231ac8dd916906b643746298a090f72273460e8a350c360bbc2af8ef6996b273460e926b1bd61ffc95e9056988f114483486d11ec6311a10ed0e30439311e22886d1188e47ec91291d520d232d2623c451188e1a8c36891fb20d248943d58de116962cec30d85991472308495d4de188a635ac5eb90e3243637848c585170d32107c1754a3994724ad45875087814e0bc2623c45120d21b446238f638dda46f493887ab16fa2dbc5a58b3b24de48fa6f0c6971ec6486a623cc4718d741a45898b7515ca2e045c18b7b164e2bf439b8d331cba274a623d06923761eac58a8b7d16522d2c5738b3b16ee1cdc699832d0b320fa61f489e68bcf08543ed87d70616179c2288c4725121c3a629d0510c7a169c628cd350d35311e351830b188e039c0199087134648d452d8a570b0a160c90d4c4798a2311c18d45e786164a242f345e98e3e2b1a2f3c6a308a6470c18586a30fae1f6c10a845108a61c3c62985590bce17a48438079252a036487b45e99346197c91a85eb041e432c051c0a30065179e6748c51246a01e418d80b70d861b0405285e90bce14aa629c7d706161a8c3ed821508a2114c3878c531bc218fc8438079252a028c2f592870a3e31ac3674de190da1c3c83486d11346485491a8553041e4ab436785910abe16fc399920f0bd6186c18982f1063a0dc491287fd13ce27b462b88910f722c4c5728b7b1bc22c9a629c30b0fae1f6c10a84510e1e41a421f86d119d2314491a863f00f20c5418d80b7063a1b0c3608565014a16442df85e90a5614b49128c530f7247ea8dbc66b1381314e4ea89cd12b2307492b8c530e6e1ffc38f926498a72cdc5718ea715913146107831a842b1f6c3eb86a306161b4403e807b134640cc62986fd0dce1bfc2428c5108a6474c10a91b7240e46fc8ea91bd196a49c2903c64110d2438c95b51b780f6314c37f86e70fae1f6c03e89a320661bf42428c510d46474c3be922d0bd6190490391b710de1e941448d66a45b01ec10a813500ea073486b8d669d8b3b1458b51d388a61a8c8e1807b0dce1bfc03e89a320660c2c18d8213001e0c5418e81e90dfa10fc3688db923a647548de9267235f2c4c8d7922ca4cf1ee44ea89cd177e30749339274a3a736e437386ff0dfa1b44320815324f61e648e9869aa4f719046dc86d123ee474e2c885bf237a012c3dc89d512b22efc8e9926799ca49428d7c3a5164d33b658683a51641314e3ed807d134640cc3eb86a306161b44834845308a2154c62986ed090a33b462891bd235e49c45eb92a70f56469a8d7c86d256241a48d391af237a496c67c51afa3aa279c62b8b9120ae2c4c93d922ca067063495c4c538fb601f44d1830b0fae114422986a30e1e40cc8e191af0ca217ac6298135030a018c03a858f24ce1b0c43592b7050a07328d7c45120d21a8c36891af23aa46f48fd8cb58f564aec5b28b4b24de27343128cb4a57f256475351af80fa1144229855317ae4a9a819c30b0fae1f6c228870f00fa268c229855300f61de4368886d256240cc8d786510bd6314c09a818500c601d42c785890d86157c94252bd87562c0a8d7d2bd232a46f43d591aea32b46545c152bda3aa41a48de8a3513ce27b462b889125762c4c5728b8116f62c9c4e98afca5771eac3dc8ae7064e2bfa941d14116f140ce03e928309061b0c8195283a50604d407180b7014949c6589927124594ae60c285eaa563190495885eaa5274a4c3fe52b78bd6314c09a817d00c601d4213828103994ad668f8b10a4a31eac5b74cf999f234cc58a925116154ace0b38062a56305f434e42cd84b60b341464eb79d6e2c92957c08d1d023c7c89c52ad8aca1a8469a810f0162042c18c90c900694aae19a82eaa55343cc1ad52a78c824032952cb5d04fe2cc2951cb431a522b12950cb451a522b1a13bc2770f25307e2308c1ea53f2efc6d14bd5960e2bc458d839f17a94a765778c9715ed4a6e5af8bb516b938de71b8a98a5332c4c5728b6d16f62c9c7d08afca52f2c941cf8afa94af01c452b89f8a52b027c0195293a5221cf457d8a3116214a465868a3115ed07560ea81cca51f01ec3bd528d826a01d2945c1e105d54a266768335062608bc0ff8035013e402a943c52313454a160ed81cd050a0bc2941cd1513f14a0658183ab15d549fe0d69046a4fb162c04f8a0499f32cac58d8cf9163d49ee1cf8b26a4f32d2c5b78c97167549de1cf8afea4eb2d145af926108d549ce55f8599157949c61da8afca4df2c541da8afea4db2c5459d8b6f17022bfc5a58acd076a09fc1948bc1177949ae58a8b6f16ee2bfc3a38baca4d317ac34c817d2435499e2d38d1ca4cb2c541d28b28a4c71d1c6995261961e0e94591525f85aa1e92185c7df0615497692d87ff1a8a497292dd25b0e7a1cdc5b4525d8ffe27a46d8879316d62cdc13f8b46a4b7) (ReplayFast.packedGroup 6 0xc940608acb03662f32969c59901964412968c19b177143de3d590f6996b20043fe8cb50e7a31aa967d25b0ffd485690a8b82a59b2cec2308b4aa5971da43d252c98ed2205a84fd09f0ff94b1e85b8568a58b2ddc6b88b7ca2e70d248b94ee380123b8a961c00b001a00244e3859912fd180e2ff8602a5831ee43d58ae706622b3295dc5630ad202f42e752b9a13e272295bc1e723b10b26451891105914ad6267898aa5632b745af8dc515e94ab640d9236a54f2db467d8b74a53f28fc762528995b22d0c6a78af08d1f1a3c2135277a4ee2c5293dcb5f10822c8a939cb7115d22de45958b01162e480c5e08dcea3432b8c5b58afb03ea468268dc27f08c2346a938c4270f7a1082936cb0515ae2ccc5778dcf16314806411920099c31dac670526b8b8a420a933c34b05d5498e2948778a45348a4591525fa47a2e145b388391655495e3fe874723f9490e19a82eca18f431c34c45e78bce1ff28f9d12d17062dec4158b26a25b47cc896523fa46a2e0c593882d16c548d691a8827104a2c7a91acb67107e2caa916c80123fa347c65a521595fa0eac593520f932619ba012c44b00492e365c6920b86460c9c56a52078a3614a43d251fd9646222457c51f79b6a09fa465c8cb12a547c616e87a4a3df496c3fe506b8ed6214c92f4fa195f20eac5914f6784ba073275fc71f234936668a78b6a9a472df439b8b84996b41ac57d4c6b96420eac57b40258fbe0092523c37f2099196e005820904c117964f38d4324950986130800a8bc340cc076430b80fe196a025ccb5170900963e8804b0e021c0c37486fb0d461f5c22980250ab61584368830b0696490a185c5fd23f221c465685450f8e0c743ed830b05e217841b88f970b123afc22a80c1196a496c2f28ad3161a2c0c57581f50756378a2f2d25b1bd6279c6a38e5120ad0c2e8fc8a47234d0096229804b0d460c2c1a580248617012c38086e90df61a8c3eb830b0bca3d9c3ed8fa10e021ba42b29083017e31ac69186510c9a3bcc242858a98d71bec380845320ee420c37491970e061b446358d98a0ef154c03e851b243531ae2298565017e018c05b90830dd21bec8cb87010e061a8c36891f71f3a186c3de91f118d60bac65a8a3f06e20a144b781cd03d2468438f8fb396462be45b48e3515c13d9e185804b0fae1a8c37d86e90e02179438186d1077e1f6c4d1807d0a42145c7cb8f671f43157c3e082ee9ecf465c2b29083017e06d434c8d9990e2469c3e3831d148f32d492d8cf913ce27b46a38d4311222f5483b905720a228fc5de8a46996b2c5c5b88b7f15d22cac7d08b008bcb2f9419c82ef0abe02f405b87db195a21c42f29033196a03b22f2c7db0bca0efc4d185871ecd348e8f7858898d72c145868b11160e2ae45758d99161d27e6590839f15ed01c68c991fc80971f44025855b09f61a8c90386e70dd61bb42b090b70bfa1f5c038915716722dec5b1853d17062c4c7a085ed164e0e9415a82f105de0a143ed920f18d50ad65b191d51692348c82440718fae481c02585610ab613ec351830b22ae17f485b86eb0dce17b47d982f105120a142f085890b0e1b0c35f8481056a4a144fc80e500e13ece7a091bd0f562d2c5be8b6516762ca493286251a463eca903c04b0fae481c2fe91bea40f1f5c025855b09f61a8c36892070dfa1bfc2b090b70bfa482c5898b6d17062b948ab8b27074a3bb417882ef050a483c57e81f51b9e247c5df87db19ca2dd2907c5e10b12039c18681cd13153bb65b18b39170647545a491951dda11aa905c5fd237a1eac8ab8b6f15ce2d9459d8b2924ca167c19687b9139a307460187db16ed481e3eb804b09f61a8c9038b1317022db45c18b7b0e7a114438785610bfa2d8c8c0900b164e37ac17790bb06ee27b418e8acb112229fa903c7d7009613ec35184510e1e15842fe9181237a1eac8058b6f16fa2ca45b28b3b24ca2bfc2cf8323139547ee39e8d32a3a7373c94f891e9b9f07d46e751bb92b22fe28c5c0dd1565012e3e8804a983f3974699421d83fa00e40d242159e3e3adc3fe404b8fae10fc36887db042a087437e86e70dfe307c0258cb5237e46f487b843f009632d48df91bd10f31eac91b8d4524d5012e8de804b237221e4938404ba37a462c5898b7516722b945b68afd169249c42308747076a20646dc888d00960c942c890831595462e8de87ab188e2dbc5bb874724d944de0668e50a1ef2c4c5ba8ae516da2bf43a390cb9b8a35145d64c1f8fae1f6c10a8c1f0d46087437386ff196a46fc22986d1238646f48658b1316ea2b945c08b6d16c62c9c3a38d3313ce27b46a1889119ca2a0c0f48d691595432e36887d70fb6087437e86ff183e1a8c10a8cb508a6470c8de91bf22d2282486587b90f562ca41968ae6a197114c35191c30dfe1b9c4ea89cd13b22efc60e889120a2432c87b8b0d16de2b7c5908a83158943de22986a323861b443a38cfb19ca1ff422a81e90c36161c2c791370abe00cc94281cd04d20ab403f82a12415432e5ae8b0b24c62c7a828cb0f16ee2d7c5918ae115062b1a60fc7d7043a1b9c37e87db0d461b442298c1f238646fc82891af170541468de88798f562d945b78b4b16762ddc312887880972dd45b68b491672118467d89a50cd6012c24a85bf03663d3a60fc6d10d461bf43738453238636e48de91af188e))) (q (q (ReplayFast.packedGroup 6 0x4dee1ac8dfaa6d34da45a65379958620e455d51e38ff6478a67cd23d19f110e621c9378a36f003c8db4f37810e3cda673c83b19cd454e1eb9152a20b169488251038dca440a901c6d72405459e1a69166a6771dfc99d4885871222128c7c30101a603448c74f1d906a3c72916c7fb245933e63fd8cf8a6f310dc723536386664d8a443c593110d4bae01092eaa3d7207c8f542c981120b22969c6e525a53cde00c8f36a2a71dd48a951058dca4412881c5a52205441e0b19106a30b3c9c8c24cdb90d2336a814c6dd20510b0640f82c0997f21a465f533b8d5e4cea9bbc64522a140ee2c9903a9a13083c684529f86ba4a7a973c85f25cd4c06429930098ab0f1c62a5375866630127b1c7af1ec545ee322917aa6e7021c04483fc8e7f1cfc5d2537183f21ada9b7c6251c0149ce5b892730dae2ba2951d2a315ed4db62dc87c8a3cf2dfc5b5925b23cd4dae3d48e270aa14da658d882d16814d9e82b8afea6cb2cac5b38acf1d8a2c04574932d14c54d8e0f292ab082e091a9b0d3610dba1b545715361966e1b5c56b535f95fe373c573535d95ea373c56e535ba38e2d829acc86717f94d5e0f292aaa6ab077c35350918b9642429a9c2870f514d4609880a4a69f0d44793534d8e3e4c3a9a5cabb073e2ada9a4cceb19b94d1e19c87c499bb0c8466e404ba32e012a9a2c69f0d2e057c9a1c17f03694d060fa8faaa6530a2c03152dd86b21f22947cae91ca22b42934cb5d10822c8209bc7d1026d46de0739072a0ef41dc93450898fb63e527e4c39d211125be5be82c516ca2b348aa8fc913b91f068db849c8bc32df439e8b8482a701f494741378fae4c5c0129335258e1c0c38085e126521b443ed933f25ba158c3e087bb21d6018c4b785eb02a604dc1cd807d05d6155c7c7496f8d56077c2678967138625bc1da898482a7054c2f5813700f6061c16f8428a67f009499ed0eb216d4bae01b807925d54cee92d873516f1178698b8339004a1c0c96390eb216e018c82f92dd0ac6171499d839b05d6077c8398033099e178299dd0eb216e158c2e292dd20be433c19c907301da4ce603d83c9266f084c7cc53358bfa16f42b1520580164812984d309161d479e5b98ae315f6479c96d4fa79f4e1ad2999c71f16694cc65f48be503d20e743408bb4a65f0a1c14482f09987073c6614fe3934e0c940668fe2a65b33ac6e7532b9a920c12443c461110d4ca637d9316a64f0684084532588c24c8e2c988a4a64313842a1531f8bfa16f40128562a63b0044075531b969a1d1c5a25319966a1d1c59e52fd962a2cec5738b2925fa2bfa98bc7d704354c56066832506050f361e683cf1dc54c4e5b59311964a2bec6e78ae2a61f2da45918af91b9e2b82986cb5f03422b1a985c1e52015488603e9220a61337547d953078a4e148c21e80788eef01f403d8776a60b06040c5811895570f341e78aaaa6071ae44d288e5192d4bee97d8b6ca6031dac97fc3cd102d4bf623091d297f3368c1938bbf17f1076e1c381daa5f7373c57e52b5953a4ad454643db80fa01fc3b483db102d074e01c81d2a5f306c434e52c780ba4b1a97bc0db00654bd60b681a4a5e7279c6a387f0927724ec60152f190f605e2977c2a90396085a976c28b051208fa975c55509654ba65b285a3159945c68b08ef522e241328fdcb7d165247ec58a479b82b6057417641db84ba076c3cd4eaf831e3aba973c3930ff13e6e0068f9aa5c32cb43128b30a5b3022c0438674a56b022c0428a9108c21272953c34d159549461c3928a807700ec24f522f86a606cc21551e58ea2119c35a51af84be47925fbcbbf17ed43de043808907f53b9e0048ee6979b0304081498b805e00b435c4379857e0de243cc5fd20b5086e10d87d12379180e0608c66860f0304083421b8fa21f7c3ed80250da2086c8df90691b721bfc43c830724a20ccc875860314de4b740318a4b09fa077c95a48798dfe0094368881b179a0ccc92890eb0c0629bc96e8063149613f40ef84cf1361086e3e887db10f22e045ba922f0fbe21e43e887db004a1b4437f86fd15ca43dc10d833321d629bc85b92dd0ad2018c52580bd03be41cc4c58bf1099e391c2f585850bc1086e59c8b6d0fb62dd43a387df16261f445c08aa914da28ac59391af06ee0e9469989e713da11a46a1889122fa4a9c35b845f03d235a45658039065609e41fb81950336086a87bd0f7170121e60128dbb10f21f443ed80250da21c3c87587ab1e8e4b6485b8b651e5a4b5c8d889cd183a47ba43cd2e10fa21f6c01286d10dfe1eac906887921d642dc2b185690b2202f4960525190d20ccc2a6879d0a96438c89a8422997744d418a48798fb61f7c3e88879066627544e68bbf183a1ffc1ce925119760c4a970c02525c236ec3e887df004a1c3c8e487ab1e8e4b649328b2915ce2d946738acca5cb0cb41978ab4a5c7473c59452e1804a1b4437f86ab0fa21f7c3ed81e70f5642dc5b78b7724ca2ca4573856318060cb496fc59107d14b7605b8568a5b72c445d68afa951f031c54752d98b862e5296bcacd0b464b0206cc0d900654b568928ae2a58f02fc9634e33824a25c471952ad82ee4ab2149c1f305254ab60b881069c67126c24e84e70a852f365738b6f255a2bfc93789a7064e07d4719430796262b945ba8b6d15fa37140fa83b5134e248c17f8307063a) (ReplayFast.packedGroup 6 0x2cf405f805f0b2216f42d58b67034213a49a88b0126160ce457482ed258e0cac01c83991f762d6c6078b85162e17c433789931336231c44881071f92298a9a8d4630b7a13a49a8946489d3017402f881924be0e642745351a8be2b3c61680cd28c62cac19085bd16ce06842c88b3d0ba24b1c1a78ae90072041c4618bb119ba375a963c7d1258e00942de8b67185a518c595945f159e1f14438946126a151962de8b67185a16ac2c894631656517c56780bf00be303ca2c8d93170a17b41cc87f90f7e0bb2a31c34b14dd4d465cb8b7100ba4d42a30c56d167a168437d80bf21822cac0d086a518961a9c2258ae903be2614195803928c22c04066810711862ec41f78cdd2042375aa30c6fb1896430402e833905da055c05280e3280e44bc03f90f517dd517e9e6804321694d4659e84610b261a9462586a7087e114c2258ae90086077c03189850dba02fc85a8acf03420cac01c849b12a625741f788cd2076041c5ad80c126a142d605f83510b8a42d408d44aba8ba1a9403f82a709561e7aa2ec6a51c4e1ea4255c4ab1cf14f7e2c480df27bd516e5a68c2d282e417aa2cc6630ada2d6c60785f11b25515e3eb8b08a8ab18bc3108b070b4e2c2a10dc7d70436009482f5201a40247fa4a2c16f02da0c02273c4e7128948168b48ace906f2c54588883716053c3e1908aca82d70034902414182d6050478754538e4a1c9c44d4981801a00240058980a8a32b541988abaa89f073c0a5544d858a07c478783faa8971bdc68b499d933a353aa24c6e70d8d511e5908b3320062b7a7fdc1e91ff550c6a188ba4a6bb4d745ae53df80124f7aa22cb7d28871b4c35b54418e3e2ca2646cfd519190a0e1418266a8633f54a18543f840e457aa11c0dd284550f6587839f15f150ee36f94398dc22b5aa1bc1a1157950d65858af5073e2c7a7f0c6a703c6018a313c6271fc12e2e1918b8aa8671c849c95431a1ee0b0c5db837307e950be1b98bb6a85b1ba49ed48c180562302a15c6f7040950a65ae86d91661509ea0f8b0aa54f484c3524e2da54e2ccc36f8b6a89272c4c2498b2689db1eac5a58acd1c5a2bfa273c4ed09ce19b2993caf5156e4c9c57654259cf21e8aa11c33706293d962df8f64a54f1b4c36c8b3689272bf497d8cdd254e2b92183c45509260c1a179c0bd05e522b65b78b4b1676118445641dd83ba1a9aa10d11d0d8d044605e8110a83f2bd46e68b1e915b2df45b28b4b115a2ceaa0ec84b1c7d50565be941516490b8610382e0a79b17149e6541b9afe29aa058c0b10acd50662e28351172a505e01287c899af170466b541595922bec5b08b4716224d269a48b92a6274c4c6758b92a82735fc33954118ee225eaa07c771157126764ce9002a81b1dc4773540b96422aec58d8b1915aa1dc4576540996ba20e459052fda5fa2dba386c5c10e1a1f0a7f1c7711599241e3808906945b165c36b8a2c8ee311846d181f51fc508163b88204a80f120c9ed5405840e0d0c5538deea80721643e15401960a2c443718ad2a7ff147c21d93da93c70d444f153fd8f3606e24b7cb2915ce25bc59d53fb8ee611f436353f990ca30529fbc2dd0f454fd662c800aa7e72ca41d58afea7e3149429486c6a7df0a9c15186c88d0b19fc34287c2a7db0aa415686c8a7d72cdc39b8b34a7d32cac73b8ae8a7cf4f6c0378bcb0d914f963b387a0806b00d401b86caa7c72cb45988b3715362cd29f0cdf100c54f7e006800b278d4f7636586c705621de2765cecb16cd4f6e3658aa30d8d147e291851f0d8d149e36485270d954f6628c869ea6334c645995175a2ea1c72496d19716de2e145be8b2915ce2bfc5bb892d1a8a480a9ebc1f50e7a33c29eac2a30f414f4e14487a8a7a32cdc4158b18925b496c4964a9396962dbc59d8acd15ce2a4c57f53cf83ce0bc29e6c3591c5d4f2e16a87a082bb0b541e3815ca793288c5328aa117714f1e01b80330b1d37f61aa88651bf94f160fa8ad4a7872e149af93c19a9228d29b2d365162d4d76585935d163d4d7e58a935f16514efe38493b4a77b1ea43cf82a705b94ac65ae8add0dba4ac2340cb6f16522b9c59d920d16ee2bfc36e8d4f07561a029ddc0e915654ee692b8c6b10014ede25c84b709ee1552989d31316214db61a8936ca57b0c0472892bca76b0d649b653b38e06090e1a78242955f2abc59153afa75e2fa29d8cb0520062b4a9d7c06f17c94eb602c82e0a6c34d845b58adf0dc62cca9d5c3ab19e14e8e9d18b60a61b0d0c6fd4307860e163a557cb5f261a39c433943d187a22aba9d4c68119f54e9e3398ca11c0146d65908ad5236a2c8a9d2c4370d4927ce07089f282bb10a4211815d036d4e8e8e38b64a36707948d953a19096372a9cfc3d301c62f929cec1e70d4d4e6e1a893999f763ab417681e721c14e5e35580250d4d400636a9000a72b0e9c15e83faa72714f41618792a723119435a4a2d88c228b29c7cb350dba2b829c6c19d0cdd4b764f389bb13264b74339538b833219ca96ec80507d61e4a2e6c5cd0e1a4b72703c7071c0d122e38388630b8e153c3e580230915323e2e38c8e848f1c0c625424383ca4d5412382430546085a9c4c521270f0fc438e5385824e37b29c1cd291a72337297ed2fd16954e060f48f989dcb25e421f8ee4a6ff0d5438687caa6fb2b3c6948b0092ff0024006800b12fd)) (q (ReplayFast.packedGroup 6 0x1644006800b001228144e3859b12f60d442aa4d4d8aaa1644005800d001200dc0108d4d255e1ef40b552af920e15526a6ccc70aa9352e3178d4a8aab002c004800d0b2228147718591138e4b0c2ce897b096f02f479244b58cfa35320b5c451096d00d60068009001600d2018c5910ac5005e6148da700f201d403b845129be271c00a8f9b002e017c03093e11b521c14380808f262e3b9c7718a9705f21f4c41d861d011a0cb40b589e70f9a4aba00bc07900ea01dc22894df138e00547cd80370062008400b855525d612d42c885c10b861b4437587051dc625ec04793171dce20ec1988a970f7227544e68bbf07de45bc8108bff08ca031c0658a8b176a53863e78980a9bf3cb42d4861525d530a62dd8c2882d7315c2b7807500f201dc2ca903b0f7225fc3698da702d54f1e3d58ee2a3db00340058009100211ac30d93c7138d1a068f68681016621c460851ed869e30948f654dd8df63e145cb8f88a7871f745bb468196de497c9e18b85125a1bec5cb8680a787497c5b287dd27861f6ca5654db8ace13ec64454d983d23932a4dcb4b24be526aa59c4f709f61a7206fc7a129661e7a06dc0df01b64fd401953e5a7de4f92a6bc585031a4f6aa6ac39d27013f162d58351216a02f4a5c81170236216c7e254d386a235d473a818127f953465f78ef19de21b2aa67cc1d1759361601f84ba9af32e8423f82070dda149ca1f8d85006a33a46bc93baa99b20b458382ff1a8e279c23554cb8d2e1a7ca64c15f03694dfe43385c726fd531e54a87d715615316312861d16021f5c57954c3991252dc2b354c18b3e1ee2736ce6d13d551d6a3a8a2ca97f0b1436a853d0072068433a8993132a11a44ab8db11a6212743599000a97b1cf436a92b8a97718bc6ca54b98b8a42d4a0c9161210652de27d8618a96b16f47b054b38aa2018416e54b180ba18628feca350fba47f2a57c1a1160550be1ba942ea95b2e143108b58a9571c4c2ec549ba9362b32a54ccc30211529e58f8af515863374585549b9652526c57f54a58e66382a6efcb1f15ba377c56154a395822c7456d8ddf8656377aa50ca5f1709527e5a08b4b0be22cfaa4dcb852362526aa4ecb0725e74bcc447549ba5e62222a4ccacd15ce2d945948aff16b22cec5a581a128ee00e40668f6e9f8f10dc7e353a592ae3a9a07ac45501e94e7e377928190c616f43e1507d95da41f457f52119f8e203e24190f9101d3b16762929f2501477e5818821162928465088b3ea2db2bcc1d58b1c816702cc0ef8ea4901f1d943cf40b38dde02cc40793a517dd203e40780b29e872afc5a08d53163531265a58821163504d694f82fe81671bbc1238f4301664d1c3e18fc70b8243e424181350422149a09ad3ef189102ce7a186ef006a091c059807d00f604d48ef80e304221b2c5cb8482826b02cc03d807d1096215c7a186ef006a091c9ce80630d4a113c27984831d461b2c108939f026a1f82059cf430dde00d4123939d180e03bc90880b300c61a94227916d2425509603f82dca4231b242938767001103bea248765285902ce37780350166017c42588571e86091c362921106720d4410880ef00fe4fb4052812f0262135c38e87e0a4231b1405982470dde4e7460382ed02ae0294908934f010203bc15790d2a423120c8b6c07f21e93d0e3778035131a3d0c8b693db00122a8c23c93ef24214a1e1c4836ea4231e8c3d088631cf145b6377898d048e4e74603807b01ca0b748b68cc91e0250927a1c6ef006a1b243658767223a03946648f42a3bf04a49084cc98c8e33227a1c6ef0b5652647a1516d81ca1b1410891df22d9203e3ad86ef0d4a4a1c40751df831e2f9209ac0e3026a2f9405291df016613ec03154999d4a26340ef82e7006a3c449ed800908f21d9c9f794249e2303947888588984b1c2461254978c8a1a5aa4acf89120601f47795493970a17843fe54919282252445180550a23144413b548f8e6a1f545bb548d84064262a45caf50c422bcaa44c0eb031a161aa43c931183a24d46a38a351d224af2a42d47b1de5520e38194818b5630926f5cdeb25021ffaa3fd28b00c53e262d58f88a8fb0d3c3e34f899f122f4aa3dc07d031a51e64818f9698a72f4c629858aa8ef03342cb9020816317140584fdd8ade3f72206cd75081a39d2a3ac95307de40eaa39c5bd280551c60f38062a8df4e0c580546d8026071c726546b8d4a1eec3fc538d88aa2fba982c45b08be2e9a902c5f327193bbe5b385a3240a3bba117c3451f5e38f405e85c5217a1f24117823b0626100c982811a8ad711342b5546987224132a33c7d316214c1698293fc8947128c241855f1f61147e28f84d8a5a30fd41fb82b925a151860c68658a403306c5d083c91795197e05e81168cb319643eb865ea36748045bd8c0d16c544be2e180bd0ace3bd427d9180a0cb2d545b09021168d37be6f78207154d3f2615c83a11e75261628e85290d3d13a627485c108a22832274c0bf00ba2cf4a2f8acf28c62cac7e492c716020c84a3082f12366077c57480390aca17b42098edb216e05645b384e90b420684506844b0d4626143e180a510e2030408388c3118e264c33786750c36303c296858701ca11548328b71225e4474a32d3ef0f4551867e480bf26a3017463a52c7817e0ce447782ef05da1a8c0b2856a9f93518c595945f159e) (ReplayFast.packedGroup 6 0x2b541ad8a05165644b491a904f0fa21f4c58e8ec51b4a2c6c2ce80cd177a34e48164da58a9e16bc7738e8d0c8e36940bf85889d1b00243218e8c9dcf1f3c59187d3160601ec77186a104720b3c3d287a90ece1b440dd8b209dc71e6c0da4e8d9b4a3a0ea6486969b5f2814026912c80d7353440c8b19140a2cac8969235209e208c412804d0f9e2c8c3e98ec516062cac55d8aed15aa1b940dd8b211b5e3a943e98b030e663a0c4ac8e8d15da1f3c59186e503762c843b28767001205a401c87d1163a169468081cf12c6089415b829100d61b942d28a89149a351c4f388070c3618cc3178a971636169c6ce406b8eca1d9c00487d3160639445de80c11636191c2c784550d7e01ac24e4e8395da340448f89e91d053a365768d0111f230745d88e83900e39445de861b018223c458d4e59838e08426d7caed16562b543e78b230fa62c0c37281bb16422aec01c87af06b634046d781cf1a5e07a484981349b5f1f4417782eb072e05841cc87f50a9a3e743d282dd00fe01ec151911b0d9e1a742bf86609a9b28146a64be18de22f826bcc0c118c9353691a8bcb209d3406576920b21ba2fce0f290bc979702f45cfc5bf1a7d2ace8118c0b20591db6317876d204529ce472902c94af42dc77a4a058f9a271e3d58b289387420c8b084fb1f490d060608588837737145e089bc83072cac3eb8b1c807b00f474180e10682060c0dd49b1a87e35e41038ba11796062c18b49818caa194c502497f805600b41818a44853b1ff414e880086a70d4c5f9497b8e06407a4b3c62f23451a36371866912b234c45fd849a89771c046638451120e008c25d868d1e3524be42687c28aab16c4a0142f987b20022047c34b188502369398b7e80b30ce41764037958e2be401ac5971b25005e5628b6b16ba344459940158b5611e437a8dc914e64eda006c14b173e3a9a005c1a10b4219d2004c0090016003401a80211dc60054413897a802b0084771918d12f60234047800b001a002401b80150e66295a00ac0211dc60054773832d002e273460e8ab3001a002c02c800905f1005e00a8ee700423b8c2aa800d0016002469e801712fd0be63ff839d07560c6c4e1408d801a002c0048ab300b228144e18967136244e40108ee3002a3b9c17c808d065a1b6c2aa88270f72273460e800d0016002440091ed1a02271c601898120461f6c4974d019f36186c00680090016281490e89c2952f00e47194a0580423b8c00a8ee705f2023419686db0aaa26c489c88270f7227345d881f5198926f61938e589363008477187cd231925ee17c808c92d31b644de8bda802b002c0068009002a00d689c88cf200d00560108ee3231a2acc006800b00b2002401a89c312ce002c004800d12f600544b489cd183a008477182f9011a209c01b805913621b3c680808e936325a44e68c1d00423b8c17c89b1011925ee17c808d001a002c004897b074a3a324bdc969139a30740108ee305f20234413897b140900d64b489cd183a008477182f9011a209c1d58035140b023c60194e0806b1bb401a49b1904e36ba4bdc969139a30740108ee305f20234413800b001a002401b80590de636bc366496980423b8c17c808d104e15544b48323189a1ee24b4c00b001a00245598059187a270a4b3c39d0635233e01093c6911720ec2b842f980423b8c006800b00121eac17c470b90c21fe20b5c2db10d21c2a010c00b001200340b580150042222c89c881d136220ac4b3465f86a2197a010c88b22722a5c0468ab3275e414c1d5800b001200340b58015006e0084773831f12d25344467496995664ebc8298a97011a0084773888b22720eac95789c700160024006816b002a1b443748701011e40144bf4021952e05ac006800b001200841a787032759233e9eb808e9117222c7cd85bd11163e6c426800d00160024467947d12d1233e0058009001a2acc02c897b119d21f643e8d3092f74abc4e3888b1f36213450280cd0a8a25ea344c6890d752816502808f03ea2a5c046831f00160024006816b002a1b5c181891f177e2ed46a64a97952e222c7e58f9a9cbf40b43178e5e952f222c2de8f9a9117222c4bf866302d6002c0068009006e008454b93b7111617044bf4a9791161c044bf488ba55e271c0058009001a05ac00a8a05011e1b5444591390e7a47da445c00b001200340b58015140a023c95789c70fae2a5c81d8979177e222c6a6c7d513012816006800b001200dca1642f985f226c2423c669108d28063108d070581259e17c808c919f2fa44e1416b801a002c00488cf12fe1c1c01080370b8205aa467c00d00160024500897b119e4f344b448cf940225ec2e280090016003450289c7006e03bc04784611a9a414c467808d23a6259c5ca845327352806005800d001200dc077808f140a271c6a69053281a1c245009139119e02346a6905325e63e6c961c8630b7a0d3c3e54a01801a002c00490070fae2a5c004800b001a28144e388cf011a353482985550df626fc2de85c51f3628044bd88390c3a364a957c00d0016002450248cf80b2003400580090042233c77388651a9a414c0598c070e0e25fc9578a05138d4abe0478e312821233e38488ce9a9b2acc02c8be8940b16ac50245558012002c0068591140a271c6a6897f0aaa166c4bd8591001a002c00480211566197a2aacd4d12fe)))) (q (q (q (ReplayFast.packedGroup 6 0x186ca518341181d444e1d083a306e6444a778cef10d8d39761d28d031cba3cea7dbc1a106423eda85dc0af2175364e30e8d92a863264449e94aa87530e7c6a3893507521c84a184e6d9cda3c7a69cc0cd064a34a469c8e50a9d3279c4ab8ea7087e1a929d2c7dd162947a637193a497834d745e091e8a9cf2c2c5818ab915a62c1450a94be9f673ecc58754a39bbe1884a515437a86e2c62a72c6b7288d364e4208d92a02b118480a496788c2259aa71c82b1a65493e3818d168ebb493c592875d1e3d483e327920e895712aca70c28705b9537e5e08bbaa99307cc15c829e90af013486088570df61f0c9ce912b28ba12ac16e549393ce351c97d54898bda176a4d7c0b9135d44ae42e823922564ef24d7c33705d91cc64d78730a8ff188468f547d837e0072a2dc3e9204551661c8870aa85b31849de53518c924d42801c6e3200550461a885cb18ed50360608e5ea78f1bec9a353b7a46a06842e98672a75f51c41754c9f903a1b8c19582c506ee0e9464f80f6a75b109421582a505bd4e968018d8b1a653ede7db9234a7370d8c39982490e394d4632580089a8b09fc6a284aea6734e944c953378a4a063400452f98f921f1c3838870a5d720e42cb94588ec3041c08480970155149e29392a70d951d7e3af876100114b8e5e08d4ea5b702ec9a8465f8b8a197a52fc5ed28b6297a957c77f0cc62cac9209002a53f01f403f83e0a53746245745273858a1b8c0064e619cc240ea6fccdf90081498e39e84ae8cab19540045235908248d291fcb67165649045bf92358a7a002a8dbc5bd190e159461a80b5816a01d24d0d49316dd13565b88b2b16022ba46e78b1689a70ce4839807b03164cda0a5c5ab0295100e3cd81b682971ba410c86e31a8648d45b38e9b02960d2c66a89a115ea134c0f483170626100c89a82eb05da077c351929508f6293c2c344d38dd20d2c8db8b5d16ce3a6c94d86bb08aa48fc0ef86a3267201d421e84d50b0e134c32e523f98ba470a4d0cb5d0dc626820a5d23516ce3a6c3748b5d0dc6350c234877f163e0b140a58d4f15e9052e58f848d0432010ca698cad06722b0c0a581cf0d620baa91ac6e9091a086402186e308d21dfc1f28b1f246a2bd4a698cad06722b0c01c832b1a6207a44068312a46b08646a18d4705ea4d743ee91e8a41721a497c51ed8fb6365c38e51b596561f5459151a38802446a806c64720193d8e030825d1f760dba788c58b29ae161a6c0cf6316922b2c2cd8b389ad716446b58f7f0dce4e740318da9227228226b5c5911b52282489c8c8703ce1aac2c88da9141244e48ac844b1b022b2c2c88da916723e1c6b58a092272321c0f380610dda00948f64d6b8b2236a45049139190e079c03087db0fba1aac8c48d6b0d4d36062c891a30dd61bb45048f632272321c03081e724161f6c3ee86ab1ad7112c8da80b71ad63c44177835b027636028dac07504be46d2643cedb190d482e8d186eb1ec62824376806103ce1aac012844b23db47b42db915723b20bbc17887e106b60a14632830d039a452a8f6c0611412164405b856100ea46d40e5825723da12042a9800923ef191c2c4817f0d3147b62c386cf0c8a498a8dac1cd041a1b0ca44858aa34716446d48a09231b44e48acc6a70d4a079c8a4c45300c544e605f860f0ac944b65678737158d424e9f893daa0a74b6c5bf504f9662188459e5017840207321e2c3c50011401e5c18b491cbe2d5a802c6c90a4e1de24f0c18f13c13e9642d8bfc80ef1cdc5bd407580ea01da03cc34714de438ca3f407780f201dc0044ceb97062b2c5ab8afd16262d243178e09146114ee5958b010f9e1f745c28b170a7633ac09a4f9b8de636227a8c381078a109a6d7c7670eca00226d2cd3b0b1d34063178b5894a7169c2c34a3f88ee294a4e3cb0d16422bdc66e8ac4930f213c60a428185020b7a478c3371ce9205692987cd247d0396a4b8c650c8a183c074901680d70394592806b130d1ed62dd8cde80d723c458c80e5164a01ac68087ab16521f342288b2b253e20543da87b913961b845908d9b15a91ed63d58b290fa22c743e68b2b11e22c646148b1f0c421f3c0358aed0f6a2e5c6d48705236923c60728b2511e22cac3e687d525c523c60728b2500d634044788815130f2c0c3ee87d325c523c636f87ab1aa21ee47a88b28902b28fc0728b2500d6273460e8ff316461f3c4e340e59b5e03946d38b1881cb2bb43d58b290fa62c0c3e68b2b0f9e2c8c0728b210db206ec40a40e595da1eac59487d316061f34595806b1a0203943998bad13ce315c7cd8815809a2b52072c7ab16521f3459587d31d8a2c0c6d28b1b00d6340457689871f362b5440a86f3131a1b24363800903d2080409a91491a8e03944f38a3518de186c4788b1e9f371b9469e8d511ea3167c55d8bcb163d261e57687ab16521f4c58187cd16563b143e78b231b4a2c6c3bf806b1a022a2452689d5139a256460e8bb11bd60ef451a8987199631bc09a8e510e9e186c22a8b1f03d203042c485b30d92164455d86d10de62a5c56a4d4197ba37243788d4129ad3b9e2d3885118ca191434d817f22b13a364288645102d36966d28daf963a1f444e34da580d634043d58b290fa61f340268da71d8a2cac56a8b19204616646a6cc211a7928167a88f9c80d720646808aed0f5e353455d806b1b5e) (ReplayFast.packedGroup 6 0x2c345888ad30dae0b1439e8db707ce56344f48db10f264ec4296870100ae17042288d84ab1b1884919558b83660cf421455898dfa1e7a887d457162d144e2898295114534ee6b49151040634ea35ec2db10a60f2c3c495890d7a05fc887558987960cec2114de9875e37a2ac1c745075a1ffa90dc61b0c4a3a1458351df8c56406c3374da18c563682819c6ed240242026dbc3e723be36dc415901790ae2c4268ec5a71a3a18f42fe903324353c4605d86a508a6112cac180628c2f1a9c8ac81e7017e159430b90b70fc10816376820513fe3c420ecc1d9202d561e0ef8074ab0b34fc30680bb186a321cac1c1dd015d50865bd957f16721b8c6268ae49e233c4489894209e2301f47888cbcab030634898557f8da22e5aabec0332af704a405255798aa614643218586aa33186c2c354e796ca14f45be54bf8dd239bc5ae54a3997248d456e43418ff60d02a26c31f28994b4619592d0a8672104a19539390824e4aa4cd50929cd521e17a9486991b2104646496f80e225ba9e8d553293136d66da8b84915b2e1c45653b190824ec29d5c7fb196903de9b080f6a53b15b494e52eb8b2e546294cc82b275539764168e5c9cdb20b47365003a7a2528a7dbc8411f6d3f1e42094be9df33be494c4eefa5e64baa681ceef170525a62cc8968826b0bd409a488b80263f1a0ddc6db0375122e4168d02827b167c44541399082400a05bd39f091501d605b8074825f04bc03a4129825201d2099c13300e9039e0738074815b02b403a40af815e01d2050c0a100e9025604a80748023004409c400f801e04f2abbc00f027103ae00780ea81db003c07640f795be2b145998b6b01ee2c82ab8cb7d2ae22b9aabacae722062ceaa5fc32b297d55ce5be8ae7165255c607b8b3aa27b2b3457391051675056e3078fb102b644f2ab7c7d520d155b65ac8b650c3a2d2a4d0d4ad134155ae30e929d0ade264cab49559167555a630e853d1fae19cc2f8955caacf2d545ad8b51165e52f459f4d939612542455c85f11b2555965be8b8516de2d6459d8acd1696558e2cd94baa4671ff410a9232aac3111c56453d795b64f5c5a8555f895e118448e53f3a7e62e12aaecb6516520684566555b909e3022549ca93165155665988b2f157a2bbc58c85f12547165c6c9529da5464a742bb8c97019a2af2aabc60f236d5556aa98d470ade2f5464b89c6aaa7285455d8ad5064a2bb2aa8cb0b15ea2c7c56193831681553e0ef81ccaa9b274c55a554b8c5e2bc41d58b1aaa932dac5868b5115be2b145908b5d058a3972aa3c59b270555163108b50aa872b743108adaaa832b0c3108ac0aa7f2d5456d8b5b15822c2458e8c9f165d54f6215953d08493a0e5b7935f1a923a0aa84d509160936d639e8b6516962cec6da8daaa9672c5c5828b0b297a2c1a098c13100e94c1e9aa80b505d908ae2b093cf216d027ea9f90e3071a0c4c3c484150546439c9a8911f214a08ac40b94b30faa1ddc5519307013e0bbaa9fc31308460a8c175822b21f92e662b686630c3a2e648d5553d854a43f2994c04329a542ee30e93029ac30d5c2e28c4297331f5c5aa44478b8a02f42b3934f172a02c46b080bd06a2171485e8fad1732078403a844725b6018a6b0c1e5217502c605e8351008642d405884531f5a4ca417740f1aa623582058c65f06a217146c1817f016245840784b958b8a2e542e283450f921a8c923c0bd248d03860708f88aa771f5c4268b550be22d82a9cc701172d54de6a48bbaaa6b1ba44924e659cca149aa99c5c50f8d54c61a885b921063f143488d829e2311fc788552fa2660f243659093061e4462a96c18f27cd54ae3ef8136a67b1f24012933d0ac554a605e8fb8aa4f170497c4ecd96ba3b345b355258e1221946c4552396be2da459a92b9168930962d58c24aa43380467d951f8c3611547cb440b98c6102c88f551d9b5e1b32a62caf5298a2bc27f8c5c506b23fc293acff324e92e661a78b98aa3711fc36352dd96e62de45a28b69166a39c492d86250daa3d6c96e55198ce635fc694499d90822672a8bc71f16a5545637d89bea7571cf49d5551380fa06b432390409d0747ec5b749859932261428e8e82aa2332640c090409933410464c81b4aa1f121428c807d29954ed65be8b29159a2d9491a8b3aa27b44f434d400d8a7a0b1480189bb08d2255c0064df98e064ed49d9834f1bf154363108e00a17f130c85f550b8f9e2dcc4148b5eaa132ae42d08b0aa6071184981550795b618bc5744a25862a0c4c512800f0425376e6ed8008aa0b16ac6e9550395ae2b6464b8adea8df2c5c567946f1655540603e807b0ef94da658e83a5161133fe5708ad719fe2b62052c0a500e93d0e1e7842681c74da47a1403381c600caa7fcaf916462d7c3c88b52a9fb2d0c3178b50a9f718bc9c153d585624f52255d45d09561a9aa7cd42f174953de57194f5a24a2b9a64cd04100be057c64c54f3836621a4215415d80f605726f8c6fd1be153c618a8cb102fe100aa77c3cb062653bc9a8881722421da45518213035a071c21491c30f2e182c34e54efa60245dc343c68720d553b63d184170f3d45de16a9176a9d708e4a2c54ab95c62b4c570873729c5528e59b8b351bc23fca893cddd07c21a6403e85528a73006c7be8b7f159e2cf457480391d4e03dc29c8109003a066c89343418bce)) (q (ReplayFast.packedGroup 6 0x2ae40dc8aeb13de1f5c421884f162a2c0c6c98c79160d27be0dc8aeb0432206429d89f1160a02cc5888b0b0a7a0df458b86e919224d547788b0708aa4124312941a883314ec2de8c76837314ec19c8e390372157c63b440b93de3a4a0dcc53b067227c408b8041157238e4059837d05da0bbc1458dfb0b2216f40dc86f72896447c631840b203106e65828b11161614f40e7843f15a65004753845312ba256487180fd132a528c5814117867227c47f885c51c7a02f49238faf0086045c14590b51b0603740318419037221648fa4e399d4214ea710c33906262fa40c58d5a9b0b0ce41068d849bf70ce463b4d8586262fa4666c18b01d90df61be853b194b16f4587d139106f1ba48ac44e78b7a3f2c82f91391f3a13dcabc437d86fa2c44059853a86fb2c2c2738b17106e13c41be4b0d962e2c2c29d8ff12906563241bc5f90be6563c58a44e796161f5c58485f1106d0df629d837d1606329458a885b09ce281e2e08e3889cf0df45818ca5162a216c7188ab916161f4458486210bda1f3c5878b0d15a620a43bf8a07150a2c14a0095090a7a00e46668ea7093a10fc217905f160e2a6c39189eb1126139a666c737161218844148e2112a5329658585f116121c7c6524b0d86fa2c0c585853b06aa1bdc61d8ff113e240740208b150be22c24205853b0dee0d544f88ff1203a2c54a418b072a122c2c575924d161a1cdc652c7db161d2c36312897713910df6585837d160a2c3455c8ca515a6437ca41949d15d532965858ab90efe14ec4f88219007e005458392f306722baa5ffc56f17db382c2b94b0d93c614ea1bec48d16161dfc29d837d1fe2500458693b10e6e2c3c1f387fb17da38f43e7887086fb2c34585853d091a0f9c414877f0a762ae4020950903420df437b9483160e1894979867315d6263c1a18c1d05c22a6ca158b0e86fb14f424688290efe281c5428a4915a650049d880390e8a0df44cd895d14021274a488e1486fb0cac16281a1112227747a687ef06f92c36585853d091a20a43bf85ed0a7626ec4e0895711262c345ff8ab9034219cc30d8625160e16ac82f8f97087e419c22a940109292ffe2468b0b0a763fc42e2804317da0d1490d86730326360a5f6c53b1fe202c2586c48d161614eca8485931fe22c1c02180f0940318ac9c5468d865600e4334868d1cd232e2344c5cb0a89197e8be8bfe8a772c346fd8ad30a76197c652833f1dc22c2c6638b111ca62c1455c95090a7a1a242d5955b1812310c58b8819162a1cf499e8a0116111a26a2b8b048cbf1a245f6884d162e206429d85bd129e2c446fd8b0d067212ec47792c7160a010c98f8b090cbe2c1ca988c8700c2079c875957919ea0bbc2258f89050a158403a80e9039a3b8c10486990c863a0232fc4610c5e498cab189e7157215bc32f80c10af92fb63448cab0a75253e37d8bec8d132c0c29d8b0b1bba54e419c86890df623bc9a385c5109652bc55c4689961654e44a78b150a760ce45868b110d121f5ca5985ab26791a265888b0b2a72253c58a8dfb00862c146ee853b15a62c345848d850be22c5c3448b0729722ae4a848fc6929f14ec6fd88570fa236143e68b16906f1f3458a46898b2611843eb8b0928ea40e455c856f1c7a264c4218fd70be22c5229dcdfb161a333458886890a7654e45818b0b1bba2b4c575831f0dae07d458280b12932542455c85ed00721dc40d08d31160e24048588c888a7733345888dfb15a61a2458182c515d60c7c58686d703ea16f425d8b0501622ae401c8d3111f230745ec9203161e1f3c41b87d50a761cf46f54689961a37ec5698ccd16221b5c57581f50696503c6638ab9160a53742de9025129e3f3458b931f160e1cf458484610b3618bc34454dd8696331c582940f157233345888dfb15a62c3458594dd0b56515e583959128ea515aa6ec34b198e2c146668b11161614f4a07950907ca2c5c4148c43267a2c54584862105823284949540f9ca63dc45854ccd95d637ec5698b0d0df6333442590db137e3a2c58285c5281e2c1a666cccd299b11447c24ccd9bf62b4c575956b10ca2c0c18f886316163b1458b8b0d03ea2c1405895091572533401c81a129ba03046668304aad71bec5868dfb15a62bac7458907160e2c14058940e9bf70d3caca8703161a331c5828dfb10323244583956b109621944318b171d8a221c585556b8e0632445838dfb1032331c5828b0d2b2a2bac588956b1616213443393cd162e2ae439e8deb1fba279aab5c663162237ec40c8cc7160a56542b685932b361f5c4bd884316124f34ab5559b8ada2c44ac88b0cab2b428c1a190df261a4f342de85ab160a206455c8b072b2a52be2de8b0b0b562c1c58b8625161a2c1423085912b322c3c3e78b150fb652cc5848b112b2e3b84a5755999c02279c2b78d430af623fc67b55978be2361aacacb0b261a2064851859106862c343eb897b20f6210c5848b112ad2564e6bf903aa0f7212c83d50179f12159a6c3c61d1b0e40ea5ffc59b08c225544ba857917fe032c7194ddd9072210480b430b86163774512558da93a2ae280bd0171629394eac686fb0b8a394aac6cb1106ae2c34855958d198e010c0789591962e20a45828663160e52cc2c98b152976563e3e88b08ab1b17141ab8e2e9b6f17143e44c518daa35122a9c55300fa146c6284d859612) (ReplayFast.packedGroup 6 0x160432c807f14494f66ab08701166e1c0c57180392756496c5bf93130fb206e43448b610b421f5c5aa85f116d62dcc3a58aa5144e29a43688071164a06841958d87168e0ce468c90730182041c46288c7127a24d44c98a63001619bc39287270e2605e49ec85dc9a33077c87885ab014e32b4084880b0d5623242c3843f12b23462989d25b16fe1a245b093ab15f65004a1582190fb22c9457d9561262606e2a00c701280250ae3818ae2a803496c5bf8b6b166e55843b88c7f168d4f6608f8bb6a7572dbc5be873516ed4d0e2de931f0f9117862f08b6ea6733074995caf516ce3b2c5d6523fa47e2cf25e8cbd1098d4bc6321800885130f2c19e81b32b16109414490e70625488e1c8953d05d533f667e92489ef7360c4518feb1ef5486e17781e718ea0bb28c9c7ab205f116459441838c3a18940c14cfd8fc6465c344919290f318b431888a6826b0ce499e40b78b8202dc576870111dd02de59087d705ea02dc4f38d472832335caa98ad503ea04d490d40b78fa21f5c595902f2446206491e8cfd10f218fc05b4a6b88c2166c53552238fb64ee2817cb2b27563adc8cb88070fa63b1243ac819163e16840798ad524462c9c43a886f06624b04373876313aa34bca24866912b207a422a902ea44702cc4388b2924432c94814c7d5239d2c0e29e93392ad1116622c89ad88260e5c9104459a052029c05e8abb08b2158c35586a5039e079417382e915aa51ac3fc87cd164e206403588ff163230a437e887291ff441447f910288b340a405e8abb017e029c3e98b03149a282c544843f08a61144225855f0732018c58c80750fa21f343fc81e7273a0bac0de8b1d16562064368831d0f7a2c9c03585a51aa20cd44ea89cd15aa256460e80391d4e441424d82e5018211542c58b1b08b2408c06389aca0531f4c5268a0b0aca15a42c8843f08a61144225839916321f3417687cf0ff20bc4595831d0f7e20640e781e503be1a8c5938ad5012a01ac69e86e5249a27544e68abb0cd2256460e80391d4e440c4b1849b03d20a4422a86cb1642179c911902903de4bc2910c41303ce0bc48c2c41303ce1584355452f8c3e17bc297866ca29f2b44577813915d94106228870e9fbf14f49754fbfa6561e426f3cd311fbe23e269dc9e90ffd32d6a8b8b5499331a442d8905f1f6234d435091792af1317e2d891391f962f4c9a18fbe8d2316c42a28351210602f4348918493e727cc69d484d83ea4a623a0d197196a279c6a3830306020eac9e28c6a8d1321343448740930b19142c393d920811d063a0892f8b7a3f2a3a0c7d50b7a24bc380884d1822253c3a086450fb2317c91087771309317e32285bd125e1c04426894f153e317c64c851929951d0642685bd18221d045b485bd109a30444a78b6b0f9a453a3a0c5bd125e1c0c38086d1109a30444a78741164a2c6458d922916462aec56a873508c2269401c859b114a23947d3861b1bce14b457694cb00f61ddc1ec8e688e8316f44978703129e1d045718ae10e3e50023a0c5bd129e1d045a28b470e3e1f345a547418b7a24bc380894f0e8250ac59b871f0f9a2ceaa15d42b0fb206e2a15c4610e8216f449787030e022134608894f23a650ac65687cd152550ae38f8cad15f51d062de892f0e0221343e38b35158e1dc419c8af88e7f1d0439f541b80c63b6c34b84f70ac5503e59d9547159950063e68ae6a443205c9109510a7ab06b40044e77865639da9e5ce670a4d4ec661c8e6885bf06b42128429071a0b7a9c5c6f718354b2e6c584aea58f07a40608faa8cbf00e44cf865e8f97218c2de87caa54717044774e11875e384223ac64308e92a7e3238a9ea49b0cdc7d6521b8fbe06e288ac5ab11dd410e4318caa8cab194c32a4c858a96410a62ac34705b60f2c62a8c851cd20c4c0d69114a21f0d446db43cf8c960f3a301c39d0c0640b2817c6e50b4a00e4113902f093942c618786cea08f00e40fe504390a64b2a1f6c07918aa0cec63390a501d2039c1f68008a0571e84713877ca04b44dc80ccd491299233e4348daf2056233a1e7c3cf22413fe643486430c8e233e6d793cb119d036e23f848101b53ee62e490469e87072c3c487e09c7f219471f4edfa26a23c2703ce07008602f42e28e3d216a218c7dc4e8190d2438c212842303620b640314e69a6a2205a729c7630dce3a944298e399a5e4f5472c41cb86fe221419983c118560c4c6fd836f0552072c14185fa9bf737ec0c295769bf7028c0c28010990b21546424ddd8b4e12042c34d93835a3d0a02dc66d0cde13ac02d425384a61d447fc4aa7954e0c4a5d1c5b31745360e31a83af10010d4e0d9886906a52c3676f8eda95d7216482149ef8b96500a29dd23506fb1a344ca41b98a7606e41be89e39fe216364f180b086fb14ec652837c88331a9c8ac81e703be555a1bec41906962c0c1a78023063a06e4575853b06fa02cc588437d95722c2c0d08ddd15a60df429d877f058a27bc5838015160a5004a848039246a264c4cd88c708d22244083858d1a6127be97992a3221d106620c908d0a75106629d89f1160a02cc5888419161614f4a848ab903722bac1be881913de2b4c37b90670b562c1c6c18b17161a41243128b031326263c42d856f183a2c5453594a51391360e1be853b0fae415458492a3160527be29d89f10832542458580b31622))) (q (q (ReplayFast.packedGroup 6 0x55747ef4eb58b2655a2705cb350e3e2cea605cc0b158d375619580390dc606842d0853d1a1619ac44981091d4e48d4669c0a719a522c637186c711621b22679cca3049631fc5958b3d1d9633cc5748dd51bd22b3c01c832b0e2a092c59e8ae90dc608045a685930a7a1d3463f873317de149c458c45503d222c26f4c3451b6d375638a824b167a33cc57486e31d9608045a685930a7a328c9208b2b0e9a31fc3998b011baa2b3c2e287c310e21f446078bef08aa1a9477285729bab1c547658201049614f40d08dd50fa24892679c24b167a3b2c10087150a7a328c9208b2b0e9a1ccc7f88acf03424e2c5808dd50fa233ca6eacb4d181e4baa651c74d049631fc651905506aa40749124cf384964892651cc7f0e9a0804651833f0e661b245f786a5242601fc7334ca398fe092c80e901f244928ee1ab8db694332d3498a8b00840331fc1008fa50e2a092c1a5901f2505080663f820119211d7644983a98e3e08b65918b3516be48d4563420198fe3a2c51d820110162f4a100ca3b0e9a31fc399951b0fb206e436481e91946286434480710fae0d4438a875d0e721cec18e80c1061a08b494a82010752510443ac87515ce2b6c56b8add15a20ddc2f8839f1f6d21d69b382fd858a0e7c17e8d47126a41c48688b6487532b0c53c8abb13f628f455b8ab526960b141d482fc845b28ec3a68c7f0e66328c3648e8b14321a241a8875d0e2a32242f686a7045a21d4605c71f159921d643a871f16ca2cec57385a10a7521d658c8ad50dc621d251dc24b14321c548a0875c94330d4418e874d0e2a092c63f87330aaa1f345958acf1d96520c7808bef15d21b2459e845503d2168437180390a7a22c624e89091a611d761a88ac70e2a092c5bc868924f62d7c5918339069e2b84162875d1e761f64a1e475d958e092c5bc868916be1f5c591874d0e2a1ccc49c88930eba2ddc51d92351e022cd23aec24b0f9a2de23a6c715049650043a687cd27551d363ae8715049650043448a19106a31fc39a88b10e9a36dc8558359068a4c223a6c7150e6a2b1c12594010fae1a243a68c0b143233cca2f9235166a20d463f8dd50b82335c4778fb299e7092c38a940118fe31c2605c7150496500463f8c710e2a092ca00868914321cd44cd8891158e20d463f945f0f0a22c46ea89dd1c1522c638a824b0fb250023aecf950e291d3650c8a3b0be21cd45a8471584962dfc3eb8b550d122d8463f8b730f9a2df42f8956118e233f459281a10e2a23bc2c8874d168e1874a18866e8e9b31fc88a871598fe092c5bf8c7116e61f345be868916c2558438a87d9162100d630e80348e87030408e80a48e2b2bec592929706ee2e4c499837d924e1c52125cc7f0ff60df4ab0874316fa1f44a4c824b15f61d743a68b47019a18bc2bb897d124651cc76592f31d6a407418e8e5128cd1d361be874316fa1f44a4c87fb18fe496c2aa8ecb0c421d741258afb16e61d343a79561088e2a945138a691d163244a41881910b60c7401f8eb5245a00543e989e713d627b49f581b91a8e224c4488e7d13ee3fa4a7c475d86fa1d0c5be9561088e496c3fd8c7f0b22500c76585a10b2e2cdc5a39483007e0052125c37d0e862df43e894990ff6496c63f94731d96188460c8eb518162dcc3a6874f2ac22a945138a690fa623bc0dc85910b5617041d2848b0eba2d1c9f589e713da17cc2f78ab30ade2abc06080c71e66228c5d28c8317d221ec44b8ae303d2092c0e888b0981731fc40c93468e871d0c75a946318fe45623a1c7e30ff631fc1f387430f86106443847438ff60f9c3f1837d2ac231fc2d585bd168e3b2c43892f3268e2bea1bec7fb18fe0df43a18db70b8a1f0c1ab88710e86504492d4aaf9bd2302c842478399e634c23a1cc7f0e6e1d0c5af85bd0f924d6475a87fb225a1cdc92d8c7f0e661e0c3c08bef1b523a8422a8d630d4e4fac21f822d039e2b8465c80391ed11d0e3fd912d0e6e31fc55787431c17312c5704aaf98fe2abc75a8a23869617043e4474398fe1fec8968aaf1d6a0d2c39b837d16ee2a845118a650e861d149f586e30072382c4ac872b132a3c743128c911689382e39b8e7127d631fc92d87fb225a2abc75a834b0f9216443998e0b09392abe331873706fa1fec63f83e710e21f0c9a38af925e616ac5a2437d8e6e496c3fd8c7f0e661f44a528eb528e63b2c887912d1f424e2c63f87370fa2529475a94730ff63b2c887912d1f42526431092a30e6e2b843fd912d1d963ad4415925b27d616841be8aae9f4353fc57c8fa113da4bcc4488b4521a2520c570510f98fe443aa52cc7f1f49528e317859b1a7131fe63f86e924b5527690287609cff264c4f38e7ea05b3dbc8164e7f8c42168441682bf1ef6481473f549996aa1cdc5a9545f964a2c8c39a8b2098ff517c3e68c7ea923032c0bd546b966e2dac9818b46a8bf2dfc3749400a8af53c491183c9080531fe3748c7ea7b3166c5595313963a17c459450b586a2171485a952898ff1c0492d93ab26264f6438194010fae1a2463f8a191f2a010c39a8ae1164628eca158ac70b8a0d44a2f9528a85716847e35401a6762dc263fc70126264eac7ca87030e6a2d4c99d868914321cd457093d921562b1ca3a8c7f16894f66599873516694c4e92d931316fe1a2422387330e064f64aad833f0796213c40b8315031a) (ReplayFast.packedGroup 6 0x2e0c7228b3d23fe2dfc4398b2b0f9e3b247a8933b1dca2b3c5038dbb15d13d4629e859f21d20cb469e89d50cd225649398acf1dcb26b48534ec9935a3ade22991289c8b21cc6bac451135a329e2b48ca70ff123a64ec889118ae0af480483a10e760ede12788d4829b434c8c5831480a71b943dc89d91122273460e89d50cd200e4685814d00a601441db87ff10024ab4968829b13aa19a401c86e500a20b244748ba4876f1b943dc89d50cd200e41dc83a5076e3bec16488e991d2258ca3e8226829b05240a68108978b538c5e28cb899e70a2c0b0806299570eac8114bef8ffa2fbc3ff4c7f8722488c175840318c701ec87e4c5f96aa18845b04a238e02288a61dcac9164a2bec66e8b4697df552c8b64b9595aa2bb45908eb71d911dee3bd9386951f1b5c4f38d4322fa3912514ccbd2af50236a9c808c81e3165c4c9899b0ade224481c903520423f2454740ef89f212ca046cc3b15d203bc51480f1159e2cf45b38b95169a2dc436e8bef1dc22dfc04694750fb62d6a078ca29159e30ec5b38b3d01de2d342c98b2b034203c45c2925f172a2dc4acb8b5b09d313a43ed808d18131bec8ac4b958dd213a48ac4a5f9baa2402514cb95016108ae115925e8ae302f490d422b90ae4902078c8570f9e0232077c04301e203ba0cec33926aa41ca077cae9167a2b3c01c8c3b16ce16842d580ef033a162c7cb80c10c3608ac59581a10b0a231c4c9857111031bec477457196ce2dfc920857084573e5c2d5858b01d2302419f921910b620646488b8518762d9c59e8b7f0a7a1b44046861b0b4215b45748a5f0fba19b44c989571d4e04d421f865d14521aac03f9388833b03bc5748b3d159e00e461d8b670b4211540ce843f04562dc47c486dd0182126c4ae88cd0b0a2cac19f91d7192116160d0832b020d08ae077819d087e11542d58ae9159e30ec0598b3d00722d9c2d08b7f011a1b8c3ed849b0f9e2564a508995247e0cfc63b419d9d4203bc56785ab06721f1c40c8b3d15d22dc436e911520be17b4506856708aa00e461d8b670b422ac45198a750df646148758b7f026a2e14031853d16b6137c24e86ab12b2077c4ca84d320e63a4c33a872b0b0a188c30f819d176e485c1478ba481df2b3c59e8ae916020c94077845518be2dc40fa822b1f0a2ba45b886dd007230ec5b385a116fe14f424e86ab12ba073c440422b98be03bc11594951911317e2d58c3b182231dc059808d0f9e102e1a58870845703bc22a8ae9159e2c0419285ab1876158411588570df62e143e18865016613a45b894c30fbe4d92115c5610bda10fc2d58b3d159e00e45b385a116fe1b8c24d8959132a48fc1a5921a81df16ac61d8b67167a2b3c2d08ae91f2e162c30d818d1de632242b385ed087e03bc5bf808d0dc614f43e78ea723f2102a077c5ab0b163e5c0c68ef30ace114c6448ae9159e2c041928c3b10ae1bec0778b850f862dc4432936509d23eec11594c29877012c5bf8bff8b7a253a50cc54d1431012e2de8c3b17fe219c59588190efe02343e79539167a2ba437181df0d4e1aac37487bd21e20bac053837102c2114c05e85610fba321c567804b04be00e4195954f03d2082469889010cd2342c49b93e9073a2f9406081050b362d34abc917b18bd30ee5ff84e90832321c3de81e724361aac2258074985b02bc2b24bff8b7a32b4a9c8b3d0b7a30445b88bff15d21b8c5f780b1159d2fbe5a6859b17dd2ffe2de877f011a1f3c6558fcd18221dfc04687dd00952fbe5a68b01019a11849a04aeb835a3d4250cc60b1f391c5603a82f08923296c3bd424ba5961e4a070c8632089023607085bd244a21643e9890718222f2c656804127663f2c04640e196f22dfc8a08b6716fe08043e8824b16e212440708ae919ae520c59e8b4d181e1b5499240e196e21f445b38b7f04021b5c0708b4d181e54e49928b3c81c32dfc913953916562dc436b82190b8a2d9c59e8043133a2c040708e851aea28347da449184962dc43e88b6716fe0804567849115d21c546169539167a023c503471584022dfc3e88acf09222ba45ad8b6728ea54e459e449199ae520c59e8b4d181e1242125c6e90495101e06580c7174d0b8642d834b07220a9e211842b0302101c0db424b8fa20804125924116562d9c5bf871519ae520c7f88b3d00822d346078acf0a7a06849758b0106864e2c63182a705c11c565b38b7f15d21c546f48acf140e36a459e4a0796561b8c95789ef9baa270238acae916562d9c5bf871519221f4c9b680231d8a2b3c00a90d1167a244e6ea89388e2b2d9c5a68c0f0fa61634489424b8fa2216c60a8a3b1876281c74587c3159e2ba45a68c0f0b224df44be89230a4e07a450c420184961c543c0868916f21c7c100474d80fe484a100c24b0f021a2463f8b8510b23e941009347160108063c0868904962e143a68aeb167a31fc42c87c5280616444f78acf04022d3438a8b2b0fa60d3c0dc8ae919ba1a3448f4913959e165ca3747818e9a36a438a820119e61f348e6873318fe1c543a6820119e61f343eb8bff16ca2cecab694e70b262fbc22a857312f225643c089130d492ffe38a91c70e2a4ccc39987150e9a328c67987d718fe1f340388ee52a2e164c30e85f11fa62ffc4c94ee5963a2c7c58c93130306164c7eb89930ade4e342b94ecb96ca2cec57f956d159a)) (q (ReplayFast.packedGroup 6 0x343c3dc4f4987224702703c5a50b3a2a347a48a9093830ccca7744e78552499c55442a993822a6449782a9155a270454c8859015e1f4454a806500ce011c03480450092287c42b8aa50d122ac439e860d2a721b5c044808b151220cc1258a910d22139a4e0c2a9155a27046bec7d1152927063319539151a0194033804700d2011402480af143e0aa45568857154a1b5c10c8089011614ec53c9475152216ac0478a89106637544e08793173f1f3c100453b8086171485a8c1701610aa6a9c853b15220aa4552900900ca019c0238069008a01240578a1f0dae1f8c10c8087151a2e7c54c8d7d297a565ca634b9f80ca019c0238069008a012450f846101120214045868915621cf47ab824b13762a544ab9335087e126229dc2a9154a40240328067008e01a40228049015e287c36b8089010a2e7c234853b0d123f345588a890e7a3d5c4db8c1d0d221ffc53c839d07560cac5409381044d14ee5cf84692276255c1548aa520120194033804700d2011402480af143e1b5c3f18219010a022c29d8ab10e7a3d5c4db8d55183a2a346be87fd2a3e127229dca9905522a94804806500ce011c0348045009202bc50f86d70fc60864044808b0ff6531c2f88e071afa4b644ca8db10a761e4a89dc06500ce011c0348045009202bc50f82a9154a1b5c0448085063a0ce411381f5150114ee5cf895708d20aa4552806500ce011c0348045009202bc50f86d70fc6086404480850116381c5468d7d1efa127421f86b30a761aaa703cb9f08d20aa4552806500ce011c0348045009202bc50f86d71aaa1c0418e86a7039e3af26beca8d00864a0a5cfc2a9154a40240328067008e01a40228049015e287c36b8089011626ec3c982010e7a49ea3e0c73d04950aa615490c1151114ee0e78222855308641f382a9063a0cac18f8a791c0e2a02154cfdf015e086429d937321ee0dc41bb839d150a35f467a80591f322f940e3821309a64a54154836f0fbe0554008453b80ca019c0238069008a01240578a1f0112021449a84690a761b4436e8a8d0b821a9c47781cf150207d410f453b88d2231c0328067008e01a40228049015e287c0448085010e3af411381cf03d207d4540833917d20bbc06080a701fe2e7a1cbc44b1dc902be1cb81cf0a760224042808b1b522a340578aa90dd244ec55282010dc64abc75e8223063a07a484687c90d9620642c884550f823d5a957c6e90112022c48084690cd626ec3c9881918221a942c892aca27702bc0598aa8815f02bc4178aa51efe499c40dc819104e209440d8a8915322ab4306913a815f02bc933cab118c31eac236c7cd155902be6d48a8d0dca0e5c0e7804700d20124033804500ca14ec9e48089010a1fec0578aa50e6e3d5c4dd89b708d2307475e82231fe60c7419381e9073a0c4c54040af9b522a343728397039e14ec37380af1d7a19a43d589d5155a1ee43e985910c2d02be3738397063a0c9c196833115022a2453c81e703be11b48b98daf18c21b1ca7686a505da10dc057482f905e208c511ca2315593f7e41c88211fbd35f654083ab0fb22ac2419c82b10823f7a2e5c39124cd0e5e1cb8d7d15510e5e1cb8aad008e01a40248067008a019429d85ca872f0e5c40c883315124a8e1c88c75935a1fe21cbd223072e31d294bc37107224dcc5445223863a0cb41758391151131d663a89d512b21aac353843f0da21bac7be4c758f7234f43708a8d1b4e2a92419c83318ea2ab21cbc7af072e365c5468d6b0dd602e49ce93e09b2f16945cf4c75904e288e3e68ab0872f164429d8a23155a0bc41cb8c749447011c034804900ce011403285cba7921c7c7528aa48a77488c3e78aad1b2e14ec94b8a230b9515ae871860b0ad545c62cf85a30b2a2a348b88a7894470d2c63893590f921644951899312ae288c75092ad887e3df2951c59115322ac471b86250b562a4294bd219252e2aa229dc7cf155a14ec2e5c7ab155114ee2e587cf155a488c0598aa515322a2410c8da9151a010c94190b514f214ec2f887db15294a5e0598aa50dc636a454645cb9512488c9cf8aa50b964a5c3718a8d0b8e12ea2e5c31d06561f242e58a78a52f4e7c5528a8924461f3c6cb8aad252e4dcc1bb8ea38fba2a126cbcaad1b2e2a2467e883310722aa49cf8a989b2f20645fe8aa9103649ea279c6a50eb61f6c38e84f31b2e3a8a94bd2230112021449a893708d236c41138c311ead45c68b88a90a5072a642d0859314f252e4548527b8faa2ac291fc47f0d9e161cac0858aa44f16745cfc0bd14f1133605e8b9f23fd099613284cd0e3948963679131062d488e3748aa924331f3c8ffc7ab1559475e5aa8e0f168d471e1a494f299df018c76d8ceea3170d6405e8fad210650642b392db296d0236123808ca30b1c2462551418a9614a43cf512980660022887c0e701491a7e3b593510ed20024353869f0d552e9e5368a2b174d0f3e1e788ce8d3f21440d687950d3a156c34f4d898dfe3622874c31315f9429e5ab8831169d421629e8e14a0ab4fc4a965045968e20d45a0503996ba20d45b5501d86aa38ba804c835103a3f7e558868915313f4e3eb8a589f6b1b9424d4fa19ad2404c73a4f8583ce4e5a7b4c5610ab6486a7a8c6e7262d3b26379931681df16a48b08f2d0ace283401f807500c611c40774e458dd64c5a503d1bd16ce) (ReplayFast.packedGroup 6 0x11c03480450092206c50f808901161f023e5c0af14fa00f4554834f007a2aa40578a7d09cf1c0c648446d807a2aa40578a7d09ce2ab442b8aa510662a241aa846d156220a454c87cb152216c462147cb80ca019c0238069008a012440d8a1f007a2aa42738aad10ae2a944198a8908da2ac44148a990f9e4f240578a7d26fe2a343e88a95103218bc543937b14f111b623684e7807a2aa40578a7d1fbe40245448aa506aa1c242738a99103e407c55844e7807a2aa40578a7d1fbe2a248048aa50e120d543e544cd810e022c1e88e2308d500f60578a7d192a02bc53e8a8d03ca343c552806500ce011c03480450092206c50f86d3105e00f42738c4b0d5608cc21f84cd23763df240dc0af231229f2266c0af14fa07946cb82ee840721247ba403d899a00f440c80af14fa20bc552820315323184558882710362a2416d8c6892033b9c2b244cd815e29f437f89f3007b02bc53e803d0dda02bc6258a7c807b30f454c8901151a00f42d284cc9063152c00443538c163de2122c855130900f60328067008e01a40228049143e00f45408831154a34ec1a98ab10fb22a1454e839d073e09145444a9d807a2a0461e8a9906a62ac454e8a910c8a240454686d90116021427387b913aa256424e8455139a2ec46de830086a720c45528901151a1b6427387b913b222444e68c1d187a2a640578a7d06a62a244348245073a38943ff4353807a2a042738089010e0eac1fd4245920230f454c80af14fa0d4c16d8041068e091269dc06500ce011c03480450092287c4188aa5015e1bfc53e483192022a3436c84e70f7227546d88f5710621cd455887d515412a764808a8d187a2a7454c4c838b7e561254ec03d1502139c0578a7d0f562ab45e58a79019a25a454e4c3d807a2a040578a7d010e022c61e83d10f564bac5568a7903ca02f45114c3d92022a342cf84e7015e29f4042808715221eac55681e5135a45a453c8a23014e042402688c9154a1aac4ac86df2559288e4d6856908a60e6417849f3905e2a92480c0af192a29f2418c4e70112022c36c87b913aa1cf46d9456b9532187471b420390622094511403d807a02bc53e81e5248d00f60578a7d192a139c53c8087010a00f40578a7d2616029c08488c912b20cd4034806700ca0124022808b008e2a3410189b1143e1b6424f843f1b750f4630e8625298d080e53c80af14fa080c88f8c830316356c07692952615080e546803d09ce02bc53e808500d2019c0328049010e01140238a1f0db24ad44ae88cd0212029c985403d815e29f419a84e7010a021c2c8803d14f2168c2d2859d15322a345488a9f08ea00241e8910b04060f5c1ce9135187a2ac454480c1104e43dc49a88c701fe029c2b28d3f05de3e8c176403d815e29f401e8a910b2a0aa454c403d8b2202bc53e833513e62a648b8859f0079139e0578a7d063a139c54c890115120cbc1918a79150215ac2c885950b3e2a4401ec03d151915ae2b58aa51a1f02bc0268a7c8ad72404544832315020cbc53c84e7153220fc0578a7d00d2019c0328049008a011c6878e07152223c46b4839d040e287c369873d0ad634ea703cd0f12022a241918a8109ce2a6441f80af14fa021c04586250ce626542b586df192a2a32687c90115120c8c540832f14f2139c54c883f063a02bc53e806900ce01940248087008a022c0238ab1298e343c548861d0ce6264c4ab856f204203046418315143e0f6436992b527fa387a687c90115120c8c540832f14f223c46b483d7228e3a12480c7ab12022ab2622c1e51e9115ae6d889590ad5240618e839105d602bc0f28a7c8ad715ac7ab44e7815e29f42738a8106520c8c53c8a8912020b6c8e3839123fd240693380af14fa2a94480873d153b462454e4901904602bc53e912f151a1b7c044808b0f2626dc60e8bad148e2a12273c0af14fa139c53c832f151247fc7a481e129d51be642a83cb291a39a22b5c733015e29f4042808b0e7a2a7410386cf1836115437c849d1519139e05782a914f90e2e3828c44855302f485e81e121e502be1548aa907160c9c196833115022a2453c8901152202bc2c885990b2a489c5468a990ad64932057c90115220aa455484e700ca019c0238069008a01240578a1f010e022c6878a99104a18949d392191541343e1548aa907160cc4266c4cd14f124061548aa907160cc453c832715020c7405782191ad23e840e3922323fd0e2e1548aa923fe139c1548aa900ca019c0238069008a01240578a1f0fa61f3c54293c90e8e0e2c54488271a663084687438b89ce011c034804900ce0114032838b15321f3c9e482a9155202bc50f87d3150a06ec54087470fa22a5436d8085010e4dd41998f49014e073c75e88f9120230745ec8d0b19ca07a41898317073a030440380ff0c3618bc53c91511521343e1c58a9900ca019c0238069008a01240578a1f05522aa436d87b91c0e2f2c53c438b89ce0194033804700d2011402480af143e0aa455486db104a0e2c33489d50f7216442cf89ad1da50e2e27382a9155220940328067008e01a40228049015e287c36d8089010a089c75e81f5039e2a047a48a891a1e4a5c1c58931150a307424593971529343e0328067008e01a40228049015e287c044808505522aa436d822703ea2a0475e81cf09ce209404382eb05e20cdc0538a790b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb1404588f91a62088c18f81cf248e2912045c21f14aa021c2cd8a3d096e29d4045862f28322962045c3ef043e022c52a4087843e295425b8a75092e12340258a61005600bc0438a3d1fe22904371857514ba18947918e3a8aeb125c0258a61010e28f47f88a410dc61714016802900563dc452686e918ee424418e8de71489021e25b8a75043e2954014802b005e021c317862514b2297499a94b5087e029c2aa849b12ba2334082831d2685155624b86d10dc633445204087843e295424b848d005600bc2bd89790cd225642aa808714b9155624b804b14c200b4014892f0b7a29348338a4106561b8c69844b7892e123410f8a55005600bc3eb868914b2297425b85930aea25e44ac8087810e38ea24bca69009602cc53042fd9fa629d210fc4970672125c18e804b14c21ba4016802905fa29c442b94830aaa29a45208a5d043e3ae46088a510b221a9c37181cf1c762424112421f85fa29c45228843043e29d217eca450fc6125c18e804b14c200b401580b306a20d2c1a78a69147a2934520821f14ea1a243ec82fd1491087e24b834f1482012c53080b314d20d2c52682c5063a00b4014802b07560c1448f86691e42087a24bc04b18f22982043c04b14c200a401780b314d21b8c29e8a4122d6125a025c70d010e012c52a802d00563a2c64586d1063a262c4d3892306060ce4522470d810e012c52a8029005e29b43d58a71135a35d48b48a51147a1b642d2898b134a19ac24d843f194d194e19e83cb1ce9173632992c8899b153cac4421b8c1a5162043c08714da086c266886107a1133652e84cd010e29b40258a550b52337c4d683d0899b1c34266808714da29442cf8e3b0b9a254a386c08714da086c534885f07a1133610d808714da1b4436c86db14a229040f28347175e380c871421b810e29b42668a4d010e29b410d8a45064600b4015802f215e1ae210dc21b14e229340438a6d0096295401680290f821f2c52086db103621143868a689037086c538881b0fa6292240dc08714ea29b43e58a410db6086c5388a4d103200bc1d293a90f9e29923e5c21b14e207943f992aa8f832934536832f065a28f48b38a40843702bc043c247148200b4017808714e2215c421885b0fa629a453a8a4d14921cf436b891d29c5021e1238a41005a00a40438a751096213c5348a4d0dae086c51e832b0e1b34c447c85cd97b2262a10dc2470d12012c52a934f00863f12043c247148220640258a55005a00a4017808714ba218c4338a69149a1cf436b86bb134e2efc07e89e91a621ffc195831f073a28f44788a44810f012c52a86af010e2964a0c8a3d0b9a4cfc10d45cd809629542d5802d005600bc64888ef063a0d2c5228a4d07560c1448f8d47177e24d467b8a7b14ca15ae3ee81b8810f20640258a55005a00ac31085ab010e3244477831d0696291452683ab1f7d021e016802f0da21bec534873d1b19012e025808714da133636986d914d2369c5284087809654e452882470dba2902025c04b14b200b4015802f010e29b425b8fa90af912de317861d011a1a2452e446d8f561f3453843d18f5629c2025c04b0fa229c21afc8e50ae5012e02580af8f5629b2025c7d714ea012c0168029005e02bc2de93350bfa10fc9408a690e7a311c51e835f0d7626943358cdf14a2166c24d435f8daa337c52840af8fae29d4016802f015e25e45df8cf70fb62992057c7d714ea2974312808b805600bc2be408990521ff2025c08914da1b44016802f0df61c04534804b14ba232c045404b811229b437d8a690e061b44016802b005e1a24025873d0d762694472931f14b218bc2be408b94a2164c71d40898da2021e016802b005e3eac042c59d147a166452880698b2212da033c5db06be2002032c131014901265aa885716ad011e6808b4a808b2c7c6fe8b60803300f400c8029177100f60448a95015e00f47a38a8c807b022454a803d1552206c0579335087e52d405385bd0b9a1f2c548806500ce011c03480450092287c0428087011611842cd849712ba2334084831d282d02be01e8aa9103602242b58aad298e17343e58a9108da0194033804700d201140248a1f015e29f4043808b15320f442cb8e37274e13344c78aa1183a2724399873d154a549454483a51d4502262e6856b155a1f2c548846d00ca019c0238069008a012440d8a1f007a2aa40578a7d010e022c0448a9907a24bac2f885971502361c86f8a8c811300f4554868915621c340578a7d01124b0c5524089807a2aa43448ab1015e29f41a780888e1b00f455480af14fa1b44384882e8b9b29e42b58aad0f962a44236806500ce011c03480450092206c50f803d155202bc53e80870e1a1f0455886890b9a2a6454685932b2d1f06386803d155202bc53e835901122a943848db681130194033804700d20114024881b143e00f455480890daa1f02417c08915491f066638a8c8e1b00f45549419152915ae6be87cb152211b40328067008e01a402280491036287c01e8aa9015e29f43e08a79105e2ac4344884315321c342cb8a8d2b2615aa417c7c114f200f45548857154a1f2c548846d00ca019c0238069008a012440d8a1f015e29f4ab18cd715191f0601e8aa910ae2a940578a7d06b217143e08ab101121b443e447c1807a2aa42e280af14fa210c7e140898f962a44236806500ce) (q (ReplayFast.packedGroup 6 0x634572865d03ea146c57e84b317c600fa094c8f3114d01be240847f00de01d417b90ce80df120423f806f07fe4f9c37486ed0252039c97b858306db486c2b3835b08a61a8c8ab412988fe01bc1ff80a506da04a42b481590bc604ea094c06f090211fc22981290d7d0ffe65e924480df12040ef806f05e2288c1ff818b031e0f7c1b8836b23ea162435f85910b4e16b41ee856907ba11e422a91891d4a1a9c368896f0f562aa456542f780ea157c037818b05ed01be004806f0556553a35fc06303ce11fc17782f123b2288c8ab8285231245649cb86e90d861afc94291ed0fc2452c409835b155b16b497b858895532c9c572832b08f22ce4240847f073a017405f846d0aca2d8c40a8583034204a40ef82f106e20fdc49c8dd502af3a945bd4129814a055c09482f10d464f9a552c0cd163e2cc41d593d895432d3c7778b1c953b1cf46838e92953321fc45349c7938e2d0a54bc81b16592a563179507165e1dc45604a9184ea0b2210bc21705621e82547c877112d2a364518896951707d418f9298951320ac39e81f5063e378c7ff95371d111c36906870c950b2b9c540cb4b1fc62cea53acad914ea2b6c56f8ae3156a558c56b4a7d96662d0c5a88ac5019a166c72f4a7983ea3b1a53acae3103a2b9a01ec03d174d1cb601e872c80a700f46824029805200f40294a71805200f45474879805200f443c40f1807a03c2203c029007a101a536c029007a3fba02dc029007a016a32fc029007a197a534c029007a3dea532c03d005239fa39fc029007a1cfa530c03d005242fa289c03d0052144a002c029007a001252ec03d285d2966014911294ab00a401e93048eb300f4014875894a300a401e92d0949b00a401e8a96828300a401e8140949300f4014944c948b00a46464a41807a514a51ec029007a50ca510c03d231d230601e88c093e700a401e9392858f00f416342c3805200f416142c980520b22188c03d00520c424f8c03d005238ca4d8c03d0052460a4c5c029007a2eca4c2c029007a3faa0bcc02902f125fe014803d1e392576014803d1df5247601e80291c81068e01481a28a6b00a429a40078052001a43dc02910f5242601e80291cd521fe014887e90ef00a443b48d1805200f45d248a7805200f445348a3807a00a44514125805200f4092489d805200f444e406d805200f40364883807a220a44fc03d113d015601e8054913700f444d48cb807a2eda44bc03d112d223601e8a8a90c300a401e8c80908b00f45c4483396de2d2c59d920d159a20be0668d1a816f02dc0c1cb1f03062c6a411c44b0262456240dcb1925e62af23e5c6dd04fd1f0636e81f5111a33c42308c488e1b2b9c57f8b6f16764b3469246a98e3a13d48f6457b8ed63a322bac7a5196e0b722aad2070d2d13560fa8ae6896f01fc3b4854b23e1125e18b8ccd062511b676d8fb0889b558457194a316a90f463178d38872b20543e6822a87272fa47cc83d901d90cee57a8aed108220e457d885715fd0bf660e8bb1146a1352150ca390c425262140c6db16d505160fa8b6e824f439403140af85420a02045cff323562002043c087071a4132043c5c3017a45cc2268566810b0d8c1b48145024d012e3218647001100c60d98fb88053021c536802907a100b60f38f690d5500ae05a812902cd00a60148a4d009629840158da9005a29a442f8f7f0dce2124017d36b0ff20b64209402d805629740438a6d009629846d48a510b3e20ec36f8e3b12a630743e787d10f9a299452c947f14e900ae0148a4d10c218343fc804b14c200a452687cd14ea1f3c53287d114b218340438a6d005621241c983951efe114c6438a690062169c41187371cbe2952014c08714da0214522832312fe00bc0438a6d010a2914191804b14c200b4014802b123e19a40458a691d4a369c0e78a510dca4252045c02f010e29b40428a45064600b401486e11a6100be0578a71148200bc51e808714da0214522832300962984016802900560c0c4908d6b03ca342c08280a7144500be0438a6d07a2022c53a87d714b2021c5368085148a0c8c016802b005e2f2c8b38a5d14aa28848b7408b817a0214522808714da00b401583ab211e24846a388e513ce0aa452e879114b202bc53891671e5229542c8808a815f021c0574085810a29d4043846d14d902160438a6d005200ac017882705fa2904196808514aa125c52e85a7096e28f419d8a510dca44142d28d51014e27544ac8d651f6912de2d38a9f009629845f18d091ad1125e0438a6d010a29540258a61092e167c2d18a511d8228f224bc08714da0bf4520832d104e00a40158497147a161468589d70aea1ee4abf8a50892f021c536808514aa0bf4520832d104e012c530802d005200bc7608a510dca34f42aa8496810b0bf45208085010e29b441384b68aeb012c530808714da0cb40168029005e1b9469e91030aab27540e7866912b234c47da8a69087e1aa225bc04b14c2021c536832d005a00a419d8a510dca34f424b89d5039e19a46988ea514d1125e0438a6d005a00a437288d11a790216043808514d90cee0258da914c10bf6025918914c108e619d89b084470b6411c4087809629840438da914a1087e1a589f0811700ac017857b2042189417e4087843e29540258a61005a00a424b80870b26166c52e8a3d1ee215547f88a4d1482) (ReplayFast.packedGroup 6 0x34f44e789cd124e30746998f1f0e32175c1b446cb88b20d04229839918ea1f343d7887317961b2c4f38c5712de4b9441187b928722cda4b7c1e523124aac5c84823a5ca1ee469e86df15c51b2e3e687af0682114c1cc8c7510e62f2c22c87cf089610fc3e990030d961ccc92d918929564b943728d3d13aa27344ac83ef1046018c0f38a231ace01d468a84551e2644b456448239796112c89c88050b4e073c3518e4d0d8e07a422a91031c1e2afa365c7fd0c3612bc22c8d33135a1f4c1a08b071bd62c2ca2a84531f6255e454f9190894f018402f8c86854316443d789ad210630d42b18565143a36046b58453017e01d41cc806322b2077c7ba870f05d655e4955823d23ee0a3477b825725e1053e3d78663029e0a848ea8a1d135a45a2150c591135a337a0a7c065097a1b2c0a784a718e9053e4d686630ba220643e98341087e1144229844b0f9e1f344b79169029e217c3b380790666208c48289d5139a256460e8a430dbe14f424f82a1159e00e457442a18ba2188415087fc94872dfc1509052920b1d9c18e89051485208e59b904f167a208c59a414f935a45a43f987cd0f9e1f4c40c86630f5e1164439804d25ca2ac44ea89cd13ae276462b866912b2307468588911712053c8278b3d1e3e2c120a7c01b0cc61b945328acf034200e47898ea70b0a042422a83070182025c2c5861b1e9a053a532c621053a200424585e724c22ae47528a65289d2e26574848b15a52ac63d787b90da2456435380bf260e077c1ad8a2915522ac469e8ed095632ccc36d8ad6955326346d78c39001125be3e6834108a21f4c40c87af169a303c5838b2d12de11644398f1f009a279c56c8c57065a34f24b7c7cd169a1f3c5a283410896206442f8b471047387448246cb8cc601943d784bd0ada18743658d470ade315c2b984551c8e208c40c834108a2114c4b783e710be1d9c48280791e060c74521cd3d15c525be3d788230fe61f343e787d310321164439804d12de0c747d692e492df1ebc3dc86d10c2e1a9c2e781df249a3bc49368d3d2a0524163b3831d068e0d043dc84512875208e4d68d751d6e4aea3b3c391180a561c17547058baa033a365c4bd0cc6019430e89e70d96464c2b687af135a0e443e687cf0ff21f4c1a0881910be1144229844b00f241342e78565014e01d48ee8a39167a2ba4567870516011b2e25e86cb094f129c1cc46cb80ca208c2f6883f13ce187433184bd0f9e0f9c2b687af0ff21f4c3e688731b4e0d04026844b0d9628d42f3924d0dce173c30b46cb9b4e2cf4574832d1a7a27341f78573192e11545b894491d4a1b9c3b38daf03be456436580b52afa0842411c83f13ce264c032861d0cde068441187d315723c7c3e68ace904720fc4c9861d0cde064c4c185db023a208a430c45309f9208e4d68ee5017a114c511839903ce4aca409c83b1ade167c667473180aa1cc23ccc19905851a0e1278251080d033e44b891d06d2093c12888a3019e21da2abc36506c6175443042e383420cbc7fb8d5080cb01943e882e2894f114c1a042e380ca12f44d6834108a60b8c1cc88190ff10d064d685630ad202fc8ac86ab03ce077c174806300ea1fe427e8e470f32129c34985190aad0b8e03289ad0fa62c242288453165e0e643e787f921362d4c171806322b2079c3688a2305d602f42af831d158235442d289cd13ae3074685834116aa3a7c7f98af306664da21a0ca23017a029c3e98ea510be2174026834085c701944d6845307321f3c5a9909b0ff21144597844b0fa62c243d7813f017e20142b282ed03ca077c3518591063a2b6c69e89cd183a0b8c42f885d08b24da45a78f1f1a66300c611873316a245a451486c70d9234241ad42e396a6285c5aa8d1f0e463fcc390850b123901963d584bd16b225bc03288130f5e1f5c8de87ab0bd61f6c9cb8b7703ca077c17186a50ac615a43688f510b2202f48348d230ffe308496042e3804a208a032c8130f561ebc30d896f14864e5c0f28ae700ca0b8c05f890485c71ebc3eb91bd0f5615942b4859108a2114c59d806314de36e45948801065a3532032c1df05ce0b8c2b2856908a2114c2258063026201940b38581021a1a0c2e74a4392de1ebc02e890492df3e1485b48138f5e1f5c8de87ab10261f7c932926f066629bc4828605216e079c8e14905a72e45640f380251ea23914031856309fa19fc52148138fbe0e74932926f066629bc9cb8c6703ce2fc485b85ea8a2f2d2c2d38b64803f138c00f441f8bfa204c26c851700fa1a5c34c841f1a69204e2fe907680ef080403b4805817e288a382c0cd220901de03b8b748d7f214c1e588168ce31c9c392889687ff2d8c5a491950c3a1f5c5ab41498f9a2e0c3e98b130cc62f245ab877f284228ac49389a907fe3aa438d8b390e46130c3fe89e913d636c444981490be6175448e8368829314f474986710292048408f85e3947a014a0a4c36706d2052448e43ff8cc61f345e48b8307fe36a45b6451b9316247440289e5124e0da21ffc77f16c63034a108e0113ce350c6b88d5907fe146c64a8ae48a372d8c6068e0113ce350c39b877f28422d249c891e516ae1fec79c917d0e46146c6068e0113ca24f451585c319be17b42ed85d90982262c58987d32395146e5a48a2b159627f4203900687ff11543fd8451172e16a448287050b0e))) (q (q (ReplayFast.packedGroup 6 0x41a4924828906661e2440183cb14de43ac8738c870852169c0d68d5a842f12a40a787af03ca085c923900b18961bb437f9069249255bc3c490990df20f2c864877700ea0fb46ad42178f5e053c3d581e50f6212a40328aff042e3b6c1548acd0f1e08f4229806300f202fc59482f11f6247641b88b4b162a1edc9c1839f1047246c2eb8e7a8f1f1ebc92482d780f2114c6dd421780c2079440c80790552492402086ff05ae3a940ee8217048100a6331814f0f5612a459d87af00ca00a40f2878f08a6112c03c8b2905522b3402085a5065e1ee44e789cd124e30745d883ef10f2145c5a59139190e208c98582f123b24cbc57f8371162a412c1cf8cd903d20d9406082410bae319437686ff252646f2411c26b029e1eac03c8b2903ca28bc0328075037a208c57f88b512da553c7b3824904be2c545bb839f098a13044c5836892db08cc8ac48b59d5a4a2c82581e925d921e60a787ab00f22ca4566832f095201040f287b7014e02fc03a8063037a0274411d2ab066a13b60ff92ec813b15b40a787ab09522cec56685a5145e019457f84ed019a175c7c98f91013a21fc43c47b783ca4c2c8ec8aff19ba2c523c7cdbb00511ab63d585170ac508f60f286ac805312f411e80290d67066c2b48291a1d63b6a0a0c60b0281066e05f86ab03ce3b6c03181418a9a13f2014c23d0f56053c57384a9167610fc22581410052029c05e855f00ea44f456692c103be03044ea8ea512b22dbc7898c3f259900a611e81410f5e053c3d58453087e1dfc254804315ce198c59d8a2f00ca1acc56692c100720cc44ea89cd13ae2764334895907de342c4488ea71e261384280854312d625b44b888b5052247648ab8b1516521e3c13588cb1d4a00a40cd8b6f237a041c6bc92cc8f1f28bc2368063169604fc81a805511460e8413c42918f56112c2298ae71676073c0f381df2aea258c2368063012a0a445a5813f01564b4c45146b38b7e1acc0f390f28d671eac573924723b20bc48ab8aff20c62c541b88b291a7a0e7c4e689d91762224466c8ff507ed05060a787ab08a62b9c33184a9167616443db85a5159a420c2b880bd066e0d2476d8aff1652079c75291d905e22dbc58a837126be474c1cf89db1236351c28482b9124e24d41b2814107ed08f63d5814f15ce12a459d84bd16fa1e3c39988231486114c11e85910b4a2b348418571017a491c1a48edb23b20bc457f8b29162a0dc414282c50e3a41bc38c8b76847b053c3d58a430896114c21f84bd09522cec5738b7d0f1e208c2868a2f00ca08f405380bd0abe01d489e8acd258206f4060803906622754334895905363c4c22a84330b16101c5a5423d8f560bbc8ec915705e20c7458a8b2906e234f411e82c513aa2764334895911223ef48ae8aff0742491c4538acd11e600e478981fd0d6634c2521c7ab029e12a425e8b3b15ce2df43c788230d5528760a787ab09522cec01c831d0a1a1e2c162849f093a464c217801f0666250457f88a31dd23f9a411c7ab039e079c0ef8edb188e2b342d28039066235444ea866912b2258c3c58a1c8f1f053c3d58b7d15ce12a459d84bd1046073c0f381df1db6311c56685a500720cc46a889d50cd225644b1878f143b127c24e843f08aa15a44b7ce4700e9208e3558453029e1eac25486ab087e2b9c59d882321c6470c5eb9157209a2bfc53380a7159a44f42d28d51018203344ea8b4b12b2162c482c4551e25208e0a787ab16fa2b9c59482c5065a1ebc25486ab08962cec353870f104634f46b580bd248e47641788aff162a0dc483789df0e2e24c45bb8c1d0faa37ac8de4823829e1eac3d789cd183a208c5bb87d5237a34cc9d2482393ae342c4ea8669065a13940a787ab09522cec51787af0e461c5c41180a7017a01d45668d6b037a00e465c8109003a066c474c8eb1135208e4e78927065a1eac0a78a2f00ca47641788b1506e208f44748367023e2982402c4530896018c04a813f151d1b2e2cc85a516964584566453983ca2b9a254c14f08a21ebc25485390d961d9e05f90eb00c51b2e22885670b76369c7a0453980c211446d38f410b763b6c2b144a98f56053c6d48b6f192a2b9c36d845100ca12f4365805f00c22e6c0ef80ef169614e405e8075159a2e5c723859d08aa12a49608c87139a2d941f7916e8a731eac0308c9508a217445cd81df01de2d2c6d48b6f15ce1b6c2b485670bda182c2c885c316ca55b496089cf139a24f41f785db22de408408e85388d97053c2288065097a1aac3d58da916de325457386db08a2079c0ef806301de02fc5068b4b0ad216442dd85c302b22d9496089cd07de45bc810853988aa030472380a4847b0e8c0908f0922b9053e25e814f08a20d020a7c4bd0682114c1cc8c75103212f41a08453073231d44d687cd0f9e112c3e982a1029e08f4a2c885f00f21d9c5858b31120a0ccc99c89cc847b12f41a0845307321f343e7844b087e0a840a784590d962de459e8b6717963dd45678b7f065e1b7c3dc89d513ae19a44ac8bbf1a1614e40f291891896201417582f116e25004031823d00ea157c13f8d71051a2d3422a825722f6161a29ccb3d16fe1b7c567832f07322ba401c8cb91a62073c0df880505e2018c053826b0a711b2e22c84bd0682114c1cc87cf0fa60a840a780650d963dd40268b5f16162cc456e83a5065a) (ReplayFast.packedGroup 6 0x2743dc89cd07de307403285d10226025c57f87af0f2246f411e80d6822702f47fe85ad22d2114c225921b0c320d341ee815f0086077c97b811281af053c3d5802916ca01942548b3b0b3e02743dc89d512b202f42e88b7d29ce035c30d956d1ffa16b421f8ece81af053c3d5802916ca019404b8aff09522cec2cf809d0f72273460e879113ae224c1f78bb113aa36c45178813027a39f42f685f3033245a45a5903b22de14244f98e130e261d6204bc09d029e1eac2548b3b00522d942cf80650ba212f40028b29012e2df406b80bd248e0f5498581cf2ada2b9c19682c50f72204c4ea89cd0bda36c433483ef0ad204e411092790d4630c206bcb2916ca167c566955d065e1ee44eb8893246a174c09e4097829e1eac25e8065095200a404e800516520bd459d8b650b3e28bc0268ae7065a1ee44ea89cd13ae2764334895907de342c449889102de08f42b683d5159a557401c85850212029c04b80d71e26127c284830709c2186c32a809f240a0a3c45988b71136228c774827881af10fc218801f0ad225042f688bb22fe035a1eac0bd066e16b490d423d96762d942cf85d1169655b493c916f03471d8c0c8c455289105be0a787ab09522cec0148b650b3e027425e8065000a2ca43d7804d15ce0cb43dc89d71126342c4e683ef183a17448de94ad1b060a742458c6f0ffa2c541ce850d114622cc04f83371cea4e647bf9278813f2d94566955d00725272002c7af0f562cec5b2859f0ba20f9c1998a6f028a114c002930b20fe0bbc1bf81cf162a15a42f681911efe027c8de94ad02de2b3496b9575139a07a460e8313073a31ba0b7cb3b16de1e1c0799161169649e46a28d87110e25d43a9816f127a3c540d141918f5e1eac1998a6f028a001422990f10ad217b483f837f162a0bbc0e7930b15ce0bd459d8b650b3e17445be94e7032246f4a5688131ade0cc44c98991132a263c566856f127a36c460e91610bb6390c3148fdb1696048c460902083230ccc5378789100607a4aba8acd22c20364ab68e47115a1b0c8ac4145a8e2470a002c7ab017a029c5b28b3b09be114c0a294e7000a1e240608dbb227900163d58b7d0f5e0f9c17a91bd1b761eac05e8acd014e2cec2cf8a2f15ce44f496b803913aa27346d88959183a390c70a862918de250c0ba895d0009051603087ab017a2b34053833314de292c02681cf11fe2b9a04ec029029e1ebc40c8f41237e494c04e8333100629bc04f80bd02ba1af48ac86e70426077c0a291dc813f0ccc5378803261641fc878821721c615a47bf84f920d6084a04ec0290f5e053c92987b30f5612a459d8b650b3e01942e884bd013a027c0ef8c5d22ad05160308a4a813f2bfc92991bf1e82206459d809f169655b40a282170ad218647bf8b6f009a1354981414596962bfc92991bf1e822cec02f805d23022b9c8b98acd1ca61dc45b7409f95fe2cec04f805f23022b9c11e85690ace3ff40ac815f159a00e40a28e4708f6160c2bf8aab2602064453b4145a3022b9c57f80a522ae03042c08cbd0b06073c84a930121da051211ec05f0896455c53786a326d60b542028a290b9a002204fc09f042f114c87193cf00c5027e2b48ffd0c322b347bf84f916de01348358ae7130200e404f8e470b1e32f492a8008813f07d404f409d8f56053c57f80290f5e494c8df8f410f6612a459d8b650b3e28bc03284bd014e02f4566804d1ca62b9c5b780390ee207d45a58fed0faa030406480c516ee1314261809d00ea391c225809f88aa1aac6d181cf0a0d02760de81df10fe1aac5eb88a70b120a3c4c04029829e1eac2548b3b0f5e00a440c87b10f66085c573809f15fe08f4229844b07aa0fb405380bd017e157c03a8acd00c606f401c809d169614b46dc90e3085102763d5814f159a2bfc066809d020914b64809579292d10a63d787ab03be46f483482d9235e0a347528b7704ba2dbc0dd8b1487db0f54225845315fe2b9c59d8fb116960fb48ab90e3039e1a8c8268acd00721dc40668b6f29b242521f6c3d51f62112c40c9249188e0d6c54990f10dce48421eac45315fe2b9c59d85610ab63b6c0f391d922ae2c546dc8b2924923a945b792fd23a619146ce423d852208f204ec8c5013a230a144d15706b508f63d5814f042e2b9c3d987b1029e198c35687ab15fe12a459d8c470ad22b340538039019a04147f688c5118607b404ecbb107de027204fc0290f622064331814f0f5612a459d87af047a41a492483330f12200c1e580c103d2027c2118429071a438c0d68edb08a6385c356901116dd08f63d7814f0f5600a410b8ae70f6212a425e83d5047a0ccc537806308a6050211ec4bd0f5e1eac0a784a900521ec410b8ae707aa3b6c11e881900ca36e43ea8b77098a130c1f687330ed61d8c3b4935116de121417c800928462b340cd843f14a60a221f6cedb07da066e0cd856887db3b6c6238acd15ce198c21f845300c602fc89c846d0a2e0fb45b786e7101e51221f6cb3b145e4b34789895317b20fbc35c8579206a031c44643d590322cec030805d03ce491c8e18ea5159a36e45b780390d5610fc9ce83d507da1e9499785610abe3e721f6cb3b0a5a152c24f895307de0be474688170c3649e217cc3d705f10f5656687330f2a0a24072c5a701c90a2659d8b4b259a1f2c1ea8f12847b112c359844b1032)) (q (ReplayFast.packedGroup 6 0x1644368857f268e1f6440681b917ca0ddc06085d30dc62b2483281a100720cac7b745d38b222af44cb8b37165a40844b98e728aff00d43719559165900d65648b4716aa00d457d45398fae170442584f90b8a16ac2de85c10da202cc9a3853915ba2ad456c8adb006a2b4229cc50702ea14b436e8abd132e00d4577452d958a2d4457b80358be200d227ccb190a722b52270c14f0b8a16ac2de85c10b22025c27084f90a5a2c6429cc6dd01662c82296c5910b8216f42d585c509f21b44059850702ea1894282929d0ade279c51a87dd27711416059833926aa134c8398d5b00ea1414176417582ea2cc2283cb2d0dba2d0a282c339016641cc06086250aee15bc4f38f1f03720e261c48c0889f32b5456e8ad7156a2b6405981a10c4a4bcc56f8ad108c2565c19c8adb2b321f6c9c744e18da217042d593610b7a1fec43893470951135658c86e3164912a635286a70896077c7268ef10e9a39620a7c14f0da210620a7c6d10f920c743e18819012e55fc0a788ef06a20d2c43882fb07fa1014214c7d5266510163eb86e30a7a2b5455a8adb15a206842d085f10cea266c44887d9172606e21fec7d710322b245aa8b2515f654ec01a8b470fb206e4405839f172616246e0893485f72cc456e86e316c1053eabf80b3029e2cc456e81758dba2d720a7d57f029e112c36887c3103221944df88ef0f920d44059808d063a302405f856507ba18240ac81df014a030417189e702ea31ac6368b5082eb1b443e4831d11de0d4417189e70f8620640ba89211a1608dc17d954311122b5217dc6dd03ea2cbc0b78b1882eb1b4447787c9063a1f0c40c8175042e1f74a4593b885c7231c6a381e3042e08de55b8aef15da3a1c5684217860641649e241e398d60c0457b4175837249b495e928f0dba2bda0b7c7911a9233120a7c6d10d4902765069158812f1b440148b81013a2dbc0a7816f15ce1b7404b416f8da21f245b790a3203a040c5be86d5167611442b18a0d02de018c0f18c0082df114427c82371801040e3e188630205053e0148b81013a2dbc2e08b3b0dba1b54573804d16f90276014809d1701040e4df868081af15b4765409f9f061e8a04ec6d101662df40328ae70dc6025e5cb8b3a80cb0794833834f1b36157c17740298f56053c2548b3b00521b9436f86d915ce2df45b781e51d4900a60a787ab02de2b9c8c487ab029e05bc573809f014e01940148b6501ae2b3404b8aff09522cec2cf809d06521ee44e689d71a162ec460e89d51b6201042e88b6f020603240ba410396de2b345b28303020607a4aae804d0a0a2df44d082b7291e40020bac7ab029e025c57f80d7159a0ca42548b3b00522d942cf809d0f7227545df89cd176209d404f8a2f097a031410b81750a1a1ad213ace1326e1085e3d5814f012e2bfc06b8acd018a027c2548b3b00522d942cf809d06521ee44e68c1d13aa2efc4ac8a2f00ca12f403689b302ea1ae435a82fb108a31bc26284311b3e1d520bac45502e905be04f80a7029e1eac2548b3b00522d942cf809d012e2bfc06b8acd06521ee44eb8d0b139a2ec44ea8bbf12b219a45178065097a00e488283ed0212032406281a102de2dbc6d18bbb08aa0a4c0bace4714aa06f403a416f81921eac5b28b3b0b3e0ca43dc89cd07de51dc60e89d512b21ebc357817502de0bec63791bc82eb1eac59d80390432167c19487b9139a2ec44ea89590cd255d41138e0d04ea049416489510a7a3c1204fc065029e1eac0148b6501ae2b3404b8aff09522cec2cf809d06521ee44e683ef28ee275c4498d0b176230744ea89590cd228bc3d7809f042e481473e82e315ce00e40ba8b6f07da10141fe9575044e383413a8a8c880b2ec48bf8ee9128a03242ea88ae87fb07c40f48039145e05bc45191bd12821ff470a87331a5e539a1f6c5090a021272171c7ab03ca0d1c59489f50bda15a422991d9162a0bc41cf837105c505d60a787ab09522cec0148b650b3e027404b8aff01ae2b3419487b913ae342c4e68bb113aa2efc4ac86690f5e086401c81f51776353c1ad85312aea0c0c1138175052628741f38a90842f027c0a787ab00ca00a45b280d7159a025c57f84a91676167c04e83290f7227341f794771696276444889d71126342c5d889d5177e25643d785d10c36142c2e98623295a085c5b783ed15ce07d46d18dbf06050fb60208acd16ca2cec0f28347165255749da800b0dfe0c1c35c81e904820adc1fe837105e1085e59d87d9042e2b9c1a393b51ff6412a10bcb4b159a2bfc10c835b02de0c0c17f80c1073a163c890845522a905be3578b6503d207c40b7409f829e1eac032802916ca035c566809715fe12a459d859f013a0ca43dc89cd07de51dc4eb88931a1627544ac86690ba20bbc0e781e52aea2b9c0f481f503e2258c5b7809f0a16188ca56816f824a254478294e702271d8c697409f85de07945738acd16ca28bc2e892051cfa044c594809f057e057e45b889a82270bbc089856908a6112c10b86a321c64c1a089cb650bda19b4a738f7f14de186206bc7ab029e025c57f80bd01ae0c74193853905dd035e01480650ba2053c3d584a9022655b45a580bd013a2cec5b2859f097a1ee44e789cd127a0fbc810916f01ae030422a91931c8e0d2453790f1042e02942b4811d2911035e0a787ab09522cec0148b650b3e) (ReplayFast.packedGroup 6 0xa8c08043a98b423a9c4a98959183a265416089a085470cfc64885ab097a063c90d80bf01d206dc0a284530d56077c17480e71c8e11ec89a80091f320a8c938410185ee22b42d58b9b0bda2e9c0808b6516622d844778cad029621c44c987d50751040645682f7174e16ac04b8ba904022364ab08b25166e0ce4656818f2436068401c85a118f221c406080a702022dac40588c917ee3e5a5d4c2f7115a16ac3ea923a91b3080445682f7174e01c42d58339195a31e4438880b1f2e115446c4ba78b56428c5738ae3195a21c45d2c7d522492e6e17b88ad0b56428c65688710faa53dc17b88ad0b5632b443887d5274616ac65682f7115a21c44058f9708aa1f54100833918f2322461a807500e2025c46c9561164a2cdc0d0832b0072168468c48d99816382c04b853d007216840068fa7164100362d0800c85ef16ac5ff86911eda2a7c46c8c8920be30d469a84532af21a6432182f700112e46ab98acc85ef0ce403a82f71e15236646c8eda95c30ce4505c1e71d59236619c802c915b16ac42b8c17115a183442c8a9f193122b63e6808d0fa606e442b87cf040216ac60b87d10fc6428c02194d324822b8446c8ab515ae22b456e48d9812e23645058abb16322c8c58e8b1f0072168431084c10a7a347c4f389e512ae24f470a8f150e462c1602a894891b3025c01494e3058a27a46d8879311b623645828e7116bd2c1627294e313ca249c1d282c50e461c5c1b1837500aa3e2c50d8e5d142d2b8642b87cd248202343e981b90fa21f3c3f18029144e55840248ae3164a2dcc5b08e5d0982068419583a5057e22bc564c05511b522b6aa18ae115b62b542d08d1f194222b20c7c58917d22f942c5818f18652ac640f8625110e53549814aad910e565c76287df15e526de4dd89b71a863074a904a93959a2dbc59d8b4b2ada4182547c591165a4c6472f8996951b039c8394a7780ea134c6ad4a65a8f63e22521c99b11221c7c5c9856b15c128f6644905f014e2f347c44a1d8df62ffc5cb804d156a2b9c56f8ad515b22b7456b883925e606842cb808d2b2e1f5c56d49f5a39e27ce0fa80970402353c4d38923064a0c0c06680c1134a224c3f4871f168a24bc5e9953916be186c7498b348383070400e49b385ea07d482e8ac525e62d0a49fc5a10e8514262cb929c852f2b145ae885713d627b4449889121a22b7ca418cd7168646b42cb8016809f025c4f389e51a86249c35b86b506c60d942848433052e070c091812111a224fc43d804f098d26ae0a983e08e5f227c3974981a9be480a4b9cb2f0c3a2cc24b6cb6b15f62b8c971931092c7558459b85a1234924069528b4091f31974a3c48c1a29e2bea45ac9270e2e0d8a3fbc121023e24241d08a608827067c0cc8a3c869b02f420987f7069922be1ba811f1e120fda456c53d276d05be0fa816e8f671ed40cd87b290f301fc3b493f68f7f0184a5847b788c21dc46d18acb134a02f4472903b16c616fc2b34275807207d41928097212a089406480c511f623e45ec8bb11b46353c13a8719038a29523d9c70f0d491ec63a38d4484f300a45b18b39097a391c3148455169247541ff8e6282bf09e40af87608f1f079c3518edb0ad114061d58500869b0d348b2478780ea15923c1cac315762104ab04071a32e1a24038477790e24d1ca4d475980fe01eca034755811a47e43fe474d97322d1a3a1cabf1636344459646f9aaa62d84598941f15862c7c56e80390f05092e89b82ff13f62aec5608ab503d207c47de82c50d920dcc3998a4504951af64c585da8bab183c8ac4501863e00a459c8b4916c60ffc15a888f0a02279c6a3856f0ba91ace17485688d5b02f482685690d03114c87145d59e66175204bc0290d0228ac04b87e30da212f41a087ad0fa21f4c228845316ae1f3c5898b390732312c8ac8b7518ea2b9409f84c110321b74441942116da093442f8b27082e0afc1b9906f15f91a0604b86d1097a0d043e9845308961f3c3e6839922b2185c63a87bf260d184ea9c8aee82af1f4c0dc40978da2312c04b81570da200a4572957f16721b8c36e8b7b16da105e7bf939d00c602fc352844b1d4a077cabe8aa9280e36bc03f944921f2184c3cf82dd082e41fa314c47f1c8d174e4c989910ade24f42bb87430bb5055e36885d317e62e5c01480971672174c05e86d115ca1b8c36e8b7b16da3dfc9ce815703be43cc352844b22e6154443784a910162ab22a8d3bd26d650942a845d585fe0c040f681f101a2034c01e415796722b9436e8b6d0dc6055a2e9c029012e1b446268ae52afe2ce437186dd16f62db4144cf7f273a018c05f857f05120bba2bfcf7f273a018c05f81df0afe112c2e985650baa169c25445d58b9e26347788551145244746d794648ba7077c2bf844b1efe4e7403180bf1ed2183c0ac835b014a12a44c68cbd1de2154488e8daf05aa1e8a2bfcf7f273a018c05f809d0ad2183c0ac85cf17523bc42c180a489c311844d54097848e025a26ad3cd06aa331c0208bcf00ca4d8c9d940978da2025c202c34b05f729bc8ac414f9246381204bc14f0b7a170404b82fb19fa13e441c8add016605d217dc14f0b8a16ac2de85c10b22025c01484e1011a14e417d84050afe1352202d36105f61f5c3688ad715c62b6456d84051d6a18749a389930ade20245f6457f8fae17142d585bd0b82)))) (q (q (q (ReplayFast.packedGroup 6 0x25c206892f10b60b841a585cb1f4a08d463f440d8b362c74206862f20c22c82220c7f11a92538a206cb1f163a16f431790671a722b52151c24b0202025c55b8aef15ea0a8c42b87cf0fa251cc1008af30c5e41843748af6854716f455b8aff048e2ffc89c8fcb15a22bec64380712aa609ac151883715ed0a8e5768a03012e1cf4426871f17de1f6c57c424b8ff6092c1518ab715de165c2068aff103e110457d90c101662bb457b81a1155911061238ad10c4a52f438f8af715f21ba43ee91590372518c8f58aec881b280c31288570f9e1f443e98afb15f2080457981b91052364426084c51536397c4f289eb124e24f44498f150e461c144e842a384961894331810105462af42cb8d290ade279c20688570f9e4f8a206c2a30496198c0458b3a8547092c31286630202025c2c982a303c6022c5668d290ade279c4a687fd03721f7441980b304010a8e2c98625012e215c3e787d10fa608040dc83b5100e279c4f489eb0ade36c44498d290c6e189c95089fb2ac22b04260853d10521c8c78b85e30ce5092e0808a130cc61fec014824b1696215c3e787d10fa62d1c5a28c0f167e06e441484c11a3e2794391893d11b63c5402a424b82022cb45788abf0cc61f8c1518b1b048e28541d58ad904962d0c0598b4712264342125cb1b07561fec3e0816f26361f6c59f408b82020a8c0f1808b152e1894123824b2aa602cc171940b143a26cc64d897c8497025c1239553081a2ad455d95610e3e1e341d5888f158e2b144f389ed0fba1f6c3748d471122092c0dc440d8b2618949798d29164a15bc38f89e723f9022e3fd8ac316622d045528b1f048e03342cd8b4f142a0eac82c8d5f0fb613846a391ad16be279c059808a854704040f190c1048e0a8c5618b3116822b743b883fd16b90a8e123810105462afc5968b4715b2168429e840d1326279c1608b3f0fb61f7c1008bad0371103601c8325012e351c4ab8d431fd23a9c24e83ed0862138c00f89411296257c451844122fa131a151c6250546279c2b782e307fb1ba420242e38a124a742c98abc854727244a6856b1945078e3fd81e323f2430411541e3903216f47e587c30df601c2080c2a3020216ac25e81e30f9e1f4c3e689ad0682322430b86e905ed078e0f185ab05c6206466a807085c7091c15181e3020216ac04b82e3011a1a243ea87d907ca08040dc83fd178225b42068875110223040fa94f4910326ec6a3930f0e3e4d7a43ac097158a2b7c5998b2113de511a206d553012e103448f934d209510366d88bbf29c90ff608082a3048e16ac171808d07ca554c3ec81b903c61f5434487d7012e3044404880b1ac62f4c0f480c10df210341818d47126a21d41fe8b7c90eb1034aa9888110ea5534566488196521c7c8da440daaa62adc57d887515d90b8e12382a303c604042d582e3156e2bfc5778ad10072103489c8fcb190e554c1358881194a2bda440caed15f6280c04b873d109a37ac3ee9056909b0b144f389ed08d2350c4488cb91e720dec00e84e511d1103657d8ab70ff616ac04b8af50a7a16842058af70e7a3e9c22a858b0b0e186c0c68a9d1de617b4644440b8b56102a171c7fb048e0a8c0f181010b560b8c206840b15ba2b8c56b8ab50ff616ac56f884d06963244440856321d617b485b95431539213656b8ae315ba14f455a8ae70b5621c456a8e8b148622048a6800a881b078c12382e315c62b5c3fd82a3020216ac89c8fcb190e554c2068ad500c20eacabc888d08322b7c3de8de5086630fa171c2470546078c08085ab05c655844448fcb2aa62aec446884d158922362d58b0e91131fec2d5878d158a102e63c840b18211e36ab087fb012e1cf46a78bbf13d22eb43aa81b90fbe5502171c7fb0546078c08085ab05c610343c6887118223a2c440856705ce1aaa440c5ab004a1a8c7c48a651de632241ee94c28f1b32940f185ab2272321c030957903ce040415187fb05c61034192824708321ef4219877b9f121aaa219c7fb01821d0430d9344881b16ac63c8c8b243621c405f8c8721d60bdea428f8885c70c943fd824703c604042d5856d012e0f9c497834b19aa31e4648921b014e0bdc01c82e3081a2d942f08b6f29ce16840fa8fa71ada3fb2171c0390b56486c0538c79064a091c15181e30202025c25e8b6116d616840fa8fed018216247c4858b0c36149417191a100f61f743bd86aa881b10340dc87dd13ea3e52206c32506ba0ed420687810e7a3a643ed94bf0b424f5c31082c119424a42206c3b500720c9404b8cf1175a47140fa81f113ce39bc2d08d4712ae3fa41f683459e0a1e3445342f7864a078c59d8b371caa27d40fa873d0fba33c41da81b885c70b8c2928ef685c71214481931d0ac616244058d7a8547520c08080b083c704040f193bf0161078e61281012a0a554c2d58bff0df65454059822b011a302404e80bf230e10fc2258f8914ca322447c80c101d617b41ee84ff012a073c0f18ad115ba2b54aa182e313ce22220f1d553042e078c5778b31165e2c640b78b32842f2aec5618ab7158a05bc56041e3aaa6025c01c81e315ea471484a41e38072554c04b82e30b42264c6d082a31192230c33489591762089478981e30866223410b8a028547554c11b85851cae4252080c5ab2146010c17b82a311020402151d4d31d3a0d14206410185ee) (ReplayFast.packedGroup 6 0x1ba463841bd96ca025c0148b030f5a251c00f400d812e022c04687d504021a243e680d7220216446c7809126b600e40a9833901ae1644045808d0fae025c0068b550dd242342f889870d4e206459281cf06560684907400d811602343ea8097106a080438f800d0dd2261c591415381ae17142c8808b011a1f5434487d7012e054c63881bd04962bbc55e897315ae395469490c103ea25e41008c92849706f4045808d02a631c406b85910faa1a2408080970496531486086e90402363c57b424b837a054c045808d18e2035c2e285910faa1f3434487d70202025c86086e904022a4c048919f202a09fa0dec08b011a054c63880d70b8a1f543e6868902022afc5788b4b15b243043749045168e27cc5a1415381ae17142c8808b011a1f640dc87cd0d121f5c08093d12aa603c40a98377037a2afc5788b4115b2527c5c9839f126a3edc6a38b4701663b0a0dec1530202022c04686890fb206e406b85c50f9a1f5c2c893d101e21f540de8af315ea531419d8ab70be20684acb866f15ee26540598db1040223020a9c10101ae17140a9940a837b0404045808d0d121f640dc85c50f9a1f5c2c893d101e21f541bb839f037a2d3ca5388232aa106f60dc839f06ee1714aa98591269227ec5608ac70be218744848d470ade555417f85730dd22fea078caef157a2cb459893491631035e045808d0fb21f543e6868902020f94078824b2a2a50548e6808b011a0f9434487cd01e2092c3eb81010fb21f54123951500e2505406b81b9037a502c1bb871f1f6506f608080f1048e054e37484a881e3091c19c808b011a32b4406831501823e640f487d51096080440c88ef07ca1f640dc87cd0d121f5c0808097008642d4374921b152629dc0de8153141e2af45968b3112e62ccc56b8b19165e03c42cb81a118b5054e04b8153157e2d0458d8ad9001a2d1a0a9c09702a6164c1b5901110e90dae5cc946a82a72b0c5ae859b202104d66ad8074811704d4374808b026a02cc19c87fb11de4d1c2de836b01164d1c40c88ef0b7a164408081351bd2361405983390ff612f43e787d11f4a1fcc1008c0f05da1ff42af807513ce27ac21e856f112611548eb85730e862d0209ac08b067212f409a88ef268e054c3f982ed0abe0d020a9c08b026a4d1c47785bd06721fec0a9836b85f621c20a9c08b067204d404b810111de16442de934710324d546f487fb097a4fe40268c0900be02fc83982ed1f7603040398165037208bc14b8153165a2cc42828b18852f2dbc5ae8ac515be47ac590422f8c3617ac607415391de16f46f48153157e2d0458d8b4b23d62b620a9d347103223bc2c88577260615bc0f489e71e8a3e6209ac6fb026a08bc04583390ff6040404b81530fb61f7c09b8201234e548c30d933d0b223afa0a9c1350ff608bc8fc808b0202025c22382472aca29d40a9850d04023a6c3889567046a0a5c59b873d16650a5e22387fb23f20a5c2d083a9297e14f45588b46852f2afcab094bd158908d621884e317a2007a0a9c7fb020204d411791f9012e111cab28c0f0eaa279c4f58d4311262404ab385f102a62d0c5998e6f0b2641220a9c9e71a8615bc04583390202025c35b81e91f322fa47108497073a030494a923100b20dc41b581b90e3e013a09ac447048e16f489c808b20863db411783390ff6040425e81352436321c0308ae103ce43ac3f08cf508963da414280750e3a296c0a984910a3a26ac5129190845f022c19c822f0b7a3102117c08b046a08bc29d423582021fec3e88c0f0fa606e442b87cf0402022c19c80970052043c115821513ce27ac2b78d43112624049148963074a0a5c35b81e917d2388424b80c1252a01643f98cad0b222a3c64b8742821f215c19c8f4910b60b8411a94568117022c08785c50162420c1a6854485473c442b2410f821e022c125c5c5231602c2087c08b055202c2068c5c510ae183442c8d3f0ac654cc08791791eb9022e080824b01162d0406881e3a66a009420c40d1849604040458b41167e03440f188570f9e1f4c5a382010372538c4978b1a83c704040458b3f01a2092c5a085bd17fe078c89c8fcb168e2fbc39e80f9a2b21ba45a140d1849604040458b410b7a2cb45788abf012e279c4f684691a8e255c44880d1048e2ffc0f191391f962b64aa98b47190e2c6c01c82c51fd209ac1d58cb907f641648368cc5003a03e40f888e707da228a068c5bd14261f3c3e98859168a06e43e384c3098a0ed418e82ff06023fa4062884518222d0a045c24b05461034220808b10ae1f3c3e980d1040206e45988b2f076a16f442c862f0f8e201c18e89e71a8e44da045c441081a0a8c080808b019a16f47e591390ff6091c5ff91592aa61ba43a08a9529f9022e151824b0115110620682a304961f443ed87df03c61104045c08b16c911060dc85bd1f9611046f589e71a8e44dc18e8e2f2aa511065ff8200881b0a8c1258abd158603442de8acd1f96091c5ff8abb156a554cab0840d0fb617a2206c3ab0202025c5608a891a962b140f486e90a4d034642b87cf0fa21f4c10081b9076a10344fd8ac3158e2b042de885928e6130c262862f0f8e201c18e89e71a8e394417f8a2101a6034456286f7156a07b40f88a98881b1f4c0dc88570f9e08043e880290b3610346af84410c5e0122206c7d30372215c3e782010fa2)) (q (ReplayFast.packedGroup 6 0x266006939d07ce173c04e8453009a154202dcda7001a00a43ec8b830fbe2d5c1f3805b16c618843e98b81178e13042628db902160f5404c80c319420a72085c00d00521f645c187df16ae2d8c31087d317022f1c1f38db914562bf490a879113ce27ac4f68d47112622440618bf3017a16b48b0857121062b9427d831d0f7e41b41bc91d903be2012061cb63159628246a940998052003459c8b630c4201341ea8ae51596282419581a1007219bc4c98991131e231c49e8c1d0212176c5348099028622cc055405b801a169c89c8c8722b2013403081e7070e47643558d67249a15842258a9f00ea06d432d81db0a961a8200fc029001a2dec061839d07460e7c1d083a515fa2e0c02d88511b4e007c5a480ff9d1a169c2e6876b153e002200fc56d001a00a4061839f15fa2ce400f85911b02033e19b8570803f00a400680c3074a2e0c3eb8b5709860e8c1d088a312d613045bd839f00b6198c2a18851098a23444a1801f073a025c067861b102e1ccc3b1838516d9033e014800d01860e945c187d716ae130c1d183a1114625ac2608b7b073e016c3318543098a23444a1801f024a26d40268ae506ba0f9c04b80cf1a8e255c2b78d431d4e325c565875701fd033e014800d01860e945c187cd0fae2d5c5c0892906ee00a40068a2b0e4e1c5c3f487f706cd016e014800d0fae2d5c26188a7117e1f345c083e714562d8c40a8bc7019e15b430e8da716724754085856f13261c9c02d40cf8052003457e804d15ca2d241ea8da7001a00a45b18acb03422f1c1f3881506ee2d5c59c8a090072032c46288c7124e264c33787170bae0d9a065c1a10656161488b810881870d741f38029001a2dec0618b830fae1f345ab8b8106ee05ec4948d470ade350c0658bf315ca1c4c07f8b631b4e2ce40858b4907aa033c3b192fa8217003401487d716ae1874861859316da068c2b940ff801a1f3401480ff0b7e311c5a485710c1642b42ea86e70925033e014800d17e62b941ae85ad07aa270c57e92fb063a256c69740cb805200340618b830fae2d5c3e68b8106ee05ec493893307ce2dec565810b16c62144067873301962d242d386451d1a44e42c38c8700de369c0f38b9d2a1d032e014800d16f6030c5c180cf0f9a2e043eb8b5706ee05ec4938933021624a46a18469009a2b9419581fb032218c40ca8121019622aa0fdc00d012e00a48be829b16da00e46d48b38832300a40068b830fae2d5c2618b7b012e04944da87571b4e197c59c40cf801a00a43e68b810fae2d5c1bb817b124e24cc0858b631252350c2b784c109861f94067410b94c60cac0268ae4819f00343e6802917021f5c5ab80ff019e369c59c40ff801a025c01485a70c8a44e42c38c8708aa4e7435a8f80819f0ddc014800d14562d247c39035009a2b94195837914a1030e1ae83e7005200345bd84bd0ff6030c33180cf0fa234742fe8b811b722d241bb8c4703363d1c565843f1672360455780ff1a6622d44f240ff805200345bd80970e6614343a38719130a2db41b1896b289224a422a895726421252067c0c30ff60d741f38029001a2dec3888b570fc22174067817b1252249c46384691a8e255c2b789e502163c7c4038bcb005200345bd87110ff60d743f081fb15ca1d1c5b6874f0e6621745ab84c301fe2d240948d810322383a094c6f10a9e1e7a07fc029001a2b2c5b6860d10ba0f9c04b84bd0b4e16dc6a08563014e2ce421f803901fe03042c4858b0c8e115469a8f4f093103fe1958e5101fe0fcc0ca812903f9042e306861b0c5e2d242d385b70b121a6c085817f1a6907ee00680290e661d1c5b686f3207a1b2457e81e901060c845e58aca82f700a40068a2b06ca0d8c08f8121049e093453040cf86e23dd2061c029001a2dec0bd8029001a030c0678ae482f700a40068b630ff60d743888a2b16ae1f84260862109161f8c4f28927127a3c540bd8373159105ee014800d1456155a067c00d1d92312a061c00d07ce20540148b630ff6030c5ab87d1170221bc1bb8f51273a42dc0bd8a83019e2b2c15b945d210505ee4998931124e30741b187190ffd033e00687d11ea24e740148b8106ee08641f3881516c61fec54189df15962bf452b83d5082e3bb45b640c3801a0f9c40a802916c628ac26184c50982188424589e513da249c49e88911e2a030c56580cf02a605ec126837306c505ee44b88a3130a093c14f81eb0a35054e00683e7102a00a45b1819907f60fe418e83711f59033e310848b13ca24f478a892713da130426284c30052003451582b9057e29840cc812102f6176c06785ed22d22d22061c00d00522d8c310848b13ca24f478a89ed1122249c26084c507ce20545158e5d03423f2415f8a61112e04840bd83690186094443b41018f9a054c42b81010c1a51cc0fd84ad0ac507ee42c860d22723e720a9c5c1011d0036a9c800c82033ebc2a280bd06a21ac40fd90f281170d544bd400d848e022c04687d50f9a04040a9800d16962d140de90d8801b054c045808d001a06f642593c6801b022c04687d50f9a1a243eb8101001a55b49ad861d2a2e1d3206bcac10c3a2b0a006c08b011a1f343ea80d70b8a53dc0068acd158e1c7cab0400d812e022c04687d504021f5c34487cd01ae171488085911b1e00345b78b7d16b22ddc262824b00e206f2125c08b011a) (ReplayFast.packedGroup 6 0x247c6a38927127a2efc4f38d4f0d721ccc39e845516f6369c02d871d169209242d3858706c6186c3f687e700cd054e04e80c7001a0b5c25e833314de0514229860b0f65027606382d7097a36a404e8153066629bc8ac814500c2114c3058c870d5615a47c782e902f71a4c34a953c82a700a4006800716ea1f543e780c71b520274834801f1ad60b5c3ed87dd19d6169c89c8c8722b201840f390eb071a0db4abc82cd0ac240340a0d2f11ded031e014800d000e2dd43e782d715ca007c56587db16ae1f7458987d517062e045b191bf178e18840638afd076a28c44f389eb1a8e15bc449947716920c9406a830116da03045ee8b39013a3a4c5bd40d5864a2eea063c00d0052001c5ba87d517061f6c5ab8b630c421f3c8df801f0fba2c4c25e833314de45640a2806108a636ec35581df01320c4c18b839d0792371c40081b722ea1c744358733226254f45b68371009d0266221871d0d82403a00fc029001a001c5ba87db16ae1f545c187cf012e2fcc572801f1b4e2ce404c86e716da031c82686ad06920e3476d85711ed22d8c8df85910b5a18845a48eed26061edc1ce81e921d1031e014800d003e001c5ba87cf01321b9c5b68bf315ca02f43ee8b130faa2e0c25e8b271b720e9406385bf188e43cc3c7860b0ae242b4178831d15fa0a140fa871d0e6633c2063c029001a001c5ba87dd16261f545c18b27074a1f3c6dc801f01321b9c5b68da717e62b943ed8b5716c63bb424583d5292502660068029000e2dd43e7801f1b4e2fcc05e87d522b24e7402f90f322e621bc2a8401f805200340038b750f9e2fcc57280bd0fb62d5c3ee8b130faa2e0c5c08b7b20d2007c8ac805f00ba43cc8b98b63178e2c9c24583a513da22444e98afd172e0f5459c853d0569007e014800d000e2dd43ea87cf20d22dec5f980bd0fb62d5c00f8b27209a1ab41a490e30bda3da42b890f10c1645842c885c316c62d241ff8b390e1e09e42e989d0803f00a4006800716ea1f543e7906916f62fcc57280f30fb62d5c3ee8b1317062e0451583a506ee0b1400f8b630c42122c4f389e513da15bc493893d11220d9478a89d307ea054c272872b0246232c57e831d117a0f542b880d516921644810401f805200340038b750fba2c4c3e78b8106ee1f545c183a5017a12f42df90f30f1e15c41789247063a0a1457e83f50e3a24c439994ce800f0034014801f0282001c5e591ca800f00a400680990f9a2e0c565819102f62d243e98b130fa22d5c00f87370982131426187e31456092c81f8e5f13ca031c49387230f5a238c003888312ba094408f8368849700343e681410c1a007c3bf945923e507ee49e897483230504006802902f62d2400f877f012e12f42c881fb16da1cd40c88b130fa61f643ef906904962e0c5ab9139095e36043178c8713ce11446ac81e71a86159c0f48d711ece11544b741918322092e0fd85910282007c3bf800d210602f45f985d52082159a0c8c01f005200340a0817b1b023d1c5ab8191001a05ec6c0835d02821c442e88c290fc107ee0068099028205ec6d48bcb1b0105ce0b98a6083473c5448792048283007c014800d16c6303404c87d10f9a2f245c18d1f0e2605020bdc029001a007c0bd81918f9a472a0bdc029001a007c3bf8b830e6e05ec2d38b6323661c7c5c087d1179206420bdc01f001a00a40bd8b570fa2472a0bdc00d0052007c8e585d1003e00340148b830e6e1dfc0bd8b63179246cc0c8c1411a3d05ee014800d0fa62c4c3f184c1003e1cdc515860d0ac6114c0c88c8704d6066c59383a529c62794493817a83372124385417b8f5a05ec1ba8882832302fc2db414193ca1c5c0a44099805200348e5801f801a00a45bd8da7013200a40068b7b003e2c9c085c85f25450266014800d1672026400f8b2716f61c4451584bd013a2db40268ae50216017c0308453149645648b08141039e077c98b8acb04ea2bf41998f4303962a3407487e11c8e11ec0db885322ee0022085c00d0052007c59381910052003400f8b2721c641345658b7b013a01345728b6d167202643888a2b15fa09d40e79157017e1a9c03193170d560b645eb844b051a01d412e82570fc241e4061c5871f823bda04ec00d1efe1b9c03c90e3273a413403180bf22ae41fc2bf40998052003400f8b2716f61c445a48099013a030c0858b6d1efe1b9c03c90e3273a413403190cd00b5042e00680291692013408590e3209a016c0c8c33314de0512085c029001a1abc0268ae516722d2404b84bd00be114c8ac8141262e47541ff8b570fc24c0c3db81e910062bf2061c029001a007c593809d16722d245bd80970fa21f340248b83005e2db44b385911b0247540d982030c1a3de2017c85f1efe1b9c4248203005d0276014800d1b4e2dea04cc00d00522d2400f8b2716f61c443ef8a47039637646d3805b805200345728afd15962ce43b88b6d0dce0a2200fc029001a2dec04b83e7003e2c4c3e987d90fbe36e45c18b5700b62d246d38b3901321b9c3d88b6c813300a40068b491b4e2ce43ef8b570fb22e0c31784bd273a026476d8c4703362b2c6c084530896357c0318fbb260e2bf405f924305e20c7457281df007204bc05281670182064c816409987ce00340148da70fbe1f645c187d31b722e044378bc723aa02645f98ae50a022bf419b84ab0ae1))) (q (q (ReplayFast.packedGroup 6 0x1bec82240d78642186c06b9121060a1f5c024861d06bb1f549ad40d7860a0c843eb80490c3a2d7406b89730e0231c206bc7d50fae012430e8b5f07ce118406b94c52ab60cfc4c3859106260c5436892c681af012430e871f008a2b743b8844701ad0c8618287d7009218743ea881907965314855808b120e43045fe80d715ba2cc4374877101210c163d583fe85e70d2417942cd9d320b3462f42f797062cf45b88acf15d22c040fa9102859b1cf4aa242bf88f637d215ac7cd23650a7e45f88a6851311dc2a484b880d31ebc4fe8069170d09d69968b9284bb47842a5854d15d600220c8c5ab2475063e3e68b5882f31f541004157a0be0bdc644409d86b236da033c3bb1ea5016e7218d8b1ea9012602487dd00b501260338049163a219442d809c80b7019c0248b1d10ce2d3c432885b109e54e45ac81570dd2559c3de87bb243602fc2238ac1011a2d443818b2f16aa20640dc805b15e605140c787e100c2114c07486ab20be077c2f684f5153a026430d8f99078e485a02dcadb064a016a0abc06700922c7442d8865109e219ca9c8b2f169e2d545ac808d103228ec56085a102ae16ac59f956709aa4d5438f8b5322b21f741c780bf037201645798a1129a20ed422a8f2e82af012458e834b0f9101260338049011a212c5aa884316b21c7c3ea8b5282a71a9c0e78a5f1971015e02b85b921464ca2070c1e90e6634ba024c447048e2b6c0248b5900ce206450b8ac1065603844318b55058a054c5a886d70e7a0644ac187ff0ffa055c3348469126e26ec1bd87930e561ca4465817882af2b041238adb00ce0f9c07081532a722cbc01c886316aa2d4439e881903221ffc1ce832b02ae1b5c65c8d31039e07a418987bd0d4d0646033881907ce01241238adb15820cac070886316aa054c0ab8b510e7a1b5c1628b59142e279c4f684691a86224479c872b06f61ca444f88ed00ce218c5aa801d067232e46478b2e82af2bcc8b693d682a71ba403380e110c62d54123804916b21fec1f386a71b52073ca9f87dd2a2d038602487fb07ce019c43880b315822d441f3806700921fec43886fb169e06841238adb06562d640708af322da2a8459f85ab048e2b6c0fa832b02a6351c6a18dcf060a06e406087dd0b162d4c22a8cf682a7091c56d832b00922d640338819126a279c53d8c03051206e2070cb5115b61fec3d7833911de32449aa90730b22265c59f8c0f018200e4230810711fa230a024c24700ce20641f387d326d221645a78153167e11ac4f6889103721ebc0248adb21a22b049a78b2f01c247a20a9c7d30372019c42c87af00922064a418adb02a62cbc07091e9169d054e4d68f1a81c3215c5cf40c79a8636aa033c067018e02340c8815316a20384927815681c3054c5a8825d15820644063806716b209d45aa86fb0f8a0d3c56d829f167e2a843b880e1165d0a7e13a8b550df63a2a144c7dd16a509d6063808d00ce2c745ac882102a62d440c8825d15820c841d5873d0ffe279c6a38bbb249e2b6a0a9c25d15820644063808d00ce2c746088275167e4bcc0a942758dd23a2a12eceb326f6064417a80b082af1abc58e8adb063e1ebc024882b00b6055a0c8caf303222d4437493468323031c0468275167e2bcc9868adb0f5e06445ac8049120e2cbc3718067163a20ac230825d26d24ea413cc7cf16a509d663d8af284db073c5e2425d8322092e3e98b5883232bcc63d8af3278e031c4838339195a4234ab381538b7a2d3a063c0c70df6054c7458b3e82a7019c58e80c710ae2d640c88689169e054c5609349037a2bca102c8a30ce106463fd8dd682a7031c37d85c5137d031e5aa87d516a61f3404b409d996a2d62033c0670faa2d4c03390c10f9a2d5404bc71f16b1019e03390c116a9019e51b8b51179e2b6c4838b2f1c622b041a58cd5125e322c2c88b4f167e303c230908b1459016e1da93d6809f14f4a0990c2805f01fc03d86588053369c017401f8e7a3142006c6e709e5001e0148097001a28ac0038b750f9e1f543ee87db17022e0c5898b57003e2b2c02d8b271b720e941bb806712ae013c6b5809d1e3e2794493836506c6047c27282731b52462444d872d16722b9447581c1193d02765ba87db16ae1f545c1861b0a1618bc310823516922d8c0638dc90b4e081459c8587120a2b92027c029001a001c5ba87dd16261f545c1805b164e0e943e78db90fb62d5c25e8b6d013a2bf4027848b1a663c7c8118b630e7a186c5a485a716f62a7c0639139190e161c6d3917503ce43ac142825f120611ec38a404f805200340038b750fba2c4c3e78b8100b62c9c1bb87d517060e943ed8b57097a279402789272735027604e8029001a001c5ba87dd16261f3c5c0805b164e0ddc3ea8b83074a36e400f8acb0fb62d5c515832119ba373495e8fe9169207e406080c5018e3c7c4f289ed009e249c448850d06ca0d8c1fa884511a2047c13684bf1195031e30d86210b12169c5b14067805200340038b750fba2c4c3e78b8100b62c9c1bb87d517060e946dc87db16ae24a4033409d805200340038b750fba2c4c3e78b8100b62c9c1bb87d517060e946dc87db16ae246c6a3892700cf279c1b285d71e3d016e014800d003e2b2c0038b750fb62d5c3ee8b130faa2e0c3e78b81012e12f416b8ae5018e02745b6815315fa0ed40fa80d51236) (ReplayFast.packedGroup 6 0x15c07a809d29362d2c59d8b650b26497c1c28b8524ca3cbc0608c4b0339040e08180f5013a557402b8025169654e459d8b650b26497c8d88b29170a1f7c0dc8f1f13d6224c33980b329cd040e02b804901ea0274aae802529362b345a5953916762d942c9838516522e14625877706724d540598ae720e60cac01c80c1205902761c2809d1bd22bfa04ec38502060274573410381ea086417a8385004a54e402b810316de54d443886a511161d649e5410381ea2ca418f821900ae2e141d582f516ca0094a9c86af02de040c38640f5804a54e402b80f516de24bc1c283a91dc237f44328aff15ce1f141ab8a8081eb1ba49ac86e9180e00945a5953916762d942c9837b15ce053c57f86e900ae03d40248b8516fa47e43718a3b159a51dc06689791cbe2564399938d22a90dee37484d4829f1ba402b80f5009200945a58b85067e305477087c91032219c2c8814f2402306c1038733281a0c620a7c6e90f9201242e28b7d2a722cec57386e316ca1ba43e4859129ce015c5c2802516962b3401c8ea1087e127c4a98c1d07de408c813902081eb00945a595391676015c5c2814f16ca0e1451d8acd06f62dbc1f694e701ea501457387db16fa1b8c2c98b7729d22a6a07ac14f070a135457f837b16de053c1c28a3b159a2d940128b4b00ae2e1457383250fbe4d5493780f529a10fb60a78385180d0dee0a7838514760094a9c805707523b846fe837a875336d45be4385804a54e402b86fb0dd22df46da8b6e829f4c7c9ac41038fb62d62012c0250df6301c01286fb0206009437d9114820716ac0814025829e3f345be9539167616ac0a7901d15ce1b8c0218057170a2d948fc94e7070a2dbc1f694b9159a009482f85ed153a52b430d8320804b10fc01283a900910fb60a7834b19210e1602b840a829f16ac5be95391676015c5c28b2900e2053c5b288710f863044368870316de178457391e902722c544db93c2829f01c402b8b8508321ba4381814f1d061f74496414f88321c0c374814f06b316ac89c8339190e2a340a9c44b21d5053e5948691159a10643818ae706562df416286e916de01c42d58057170a44e40ef8c8719ea0184570837124ca41d48fd40df838e084a02bd5390d122d943eb8b3b00ae212c0a9956d1696164c1ac8ae701be1b443778b6f24f24c0c4be81e903ea233457f8cad10062fa459480c106f2171456640df86b22b9c3448b651676054c5a585930fae0124ab6805710961f1418e814f1aba261c566955d0072037c5b79279259a1b744ba897912fa24f44ac88cd000e3c4c0848cd30bb1037e4c3884b0d121d8c5f58c3901be0e0e23e880e829f015c42587c30b8a054c5a58aff00ae212c3e2831d06b21a245b28b3b0b261f5c0248acd27a251dc066838312fa1d8c0a786c886b31f640dc87d702a62d2c344956d00ae212c3848c2720f61f145948aff06b2503a1c1c15300ae212c5b787c527f20d5c1bdca8515fd0de601c858482a7015c4258e8b0df6015e1bc805721562ca202bcb3b16fa054c5b786d50d122d943eb87d50402015cab68b4b259a4c8a02bc15316de1f541008b3b16fa1b541f3868916ca091c02b8ae7133a2bfa1bcc24715ce1a245668379165255740a9832b0d122d9459d85a116fa1b8ca7387d700922dbc7e394750bda2d2c51e905f119210fc95f4379959a2df41238ae716761a245b287d70092213c0a9834b16de51d46458b4a82a71ba41238ae716761a245b28c7101662ca45be844702a62b320b1c06321c6058c17640d781ae43041b6436b880a0c86374952a81af035c60787d50642035c607884b06d61d345b0436b8e3e0de206bc3210fc61f5c43880b301ae0c843f187d710e21c2404e836b19ae01049d940d78fbe06e41b594c50fae060c04683a506421f8c43880d706f60c7c05991ad283207d46e78cf11a8e24d43ed874720a10dae1b587db06f10dae1b5837b03061f5c04687df03720e9406b861b070604dc8d68de90e8e300c4f38d430672331c9aa92e120e6134c36e87cb1ab64ea479c917d14262d0404a862b14a90e0e3eb83210fc602cc438436b86421f8c3eb918510e10c86190836b06f10c861b683210306035c1c2837b07da53141f98c0f0fb206e43e183f9081a02cc1c1440d83720ddc4ed82b70f410fe6a628183181e0dec3d780d70e661d8c1c181f51b9e247c5df85390d6d0fce1f694c5070a0dec1b683210306035c3eb808d07561f0c05991ad1806279c6a18dc50b821b7497043ed86424d1a1c2cdcb06d90e0e5ae836916850dee56e836915b10de65af836916890db61b68b610e3e0dac5af436d8e9a1c7c1b48b4506d71f6c3ea8c0e86d3189430e808d0fae0122190c61b06420da4607808d0c4a0dac3a6871f168a1ba43ee813686d70da4607861b0dde54aa1b4c6fb06d10a7e01c8fc9053e032a1b4c3210fae012430e874d06cf1f541c1432186421f643ef8c0e8643186c1908c0f0dd204da190c6fb06b90c1638f87d516bd035e3f1830501ae060c67e925f10721f645a086fb1072186c190940910721f8c92f87d71032345c492934715ba4de419d87712a7225ca190c7e324be33f440c87630dde507440b8beb063a1f0c36484550b2207a4184833b284e24844728579124a03349bc40d7860a20645fe830501ae1f8c37d91f881af0c1463880d7060a)) (q (ReplayFast.packedGroup 6 0x198c2568b590fa62f2c56084910b4a27343dc85018da21404353452785e20bb40f292a88a03140428ec1e515b5146e5f98ada8a1701245ab87ab0a1514362a7885117c1142e7b987b48a13001c671450596aa01245ab86e10dbe1b4c56d8b2f17ce2d421e2c869078a2124308854d0d3a10543d243c5878a15344348cbf03361e7434743c590d214121e1c3c30789141666d87f88a0301245ab86e50db62cbc6d48b50868f0b6c1a3842289e704bc19d44e5895a1392273c945034d0d0e0248b570dc21b7c56d8b2f068e0d0a272c21b16b1138e0268ada89232ec460e804916ae3f4424841cb8fba072a237c46f1965138619991350842100c0bf8cba89a731f43c34353836616fc1a990e32099131e0248b57065a0cbc56d82a91581009e0218026898701245ab85a30983413456044bf8f562d6225ccb59095b01243d58b5688f32dc43eb8b5086770a741b742d19b5e431214ed3ed04cd090e375847901d2039c22293ff0879056e02f85a702b508de511855f0d55087e39d88d0809f12e458084ad15fe013c19d881f125e2bd2027c447009e087ca9c8aef156e08dc578859b15ee118456886dd0072090c57d86fb17fe301c57a94c515da554c0d088fd131e230c4a9866f264e334c7894243888e087c25684b92a722bbc55b823715e2166c5808aff15ee52eca5e804903c62bd211bc21f09722c042568aff15ee013c5688447046e1bec57d829d0e7a0b443ee824315da554c6f5907d1d8a0b1483a4243843e08dc2568aff0df62bec14e8447097254e40ab85ed15de2c0457b8ab7069624bc0168af5216e090a168c2370df612b49b34237843e111ca9c82d11f1203040ab8c91063a16ac3e1881906964e7457685ed088e013c25c953915de2c0455b8edb216e2bd4a4581a10b4208dc77f866e85a332442d582d08973184c2568aff0d122bd43eb8af30be2087c57b804f15a2111c55b80390dba168425c86fb10963a2c57894c508c240ec4ba8979127a25642ec89991e2608d436e84610b421c4c45244b995fe1f5482b44adaa721f343f180d115ea111c55b8aef0b42215c57d8b011052087c57b84ad02ae2bc4a628d94895b1f8c0688af510ae2bec5808829043e2bdc2238ab70bda181c121d48b1539087e0598afb043e090c14ec81d106a2c043448af484872bfc06887cd15ea20a4580421f8486087c5778243053a2bfc3748fa4853b02cc57d824306c62bc449794c515ea14f42238ab70b42013c56886e30072280c374935518e23bc45808455093a254c4ac8c1d1982265414e83658e5625fa1b1c34b18f1090e652824285c71a344f4424381662bd402784472aa62bb457d8ad1156e1ba45cb8aef0072168429e88b10e6627bc8a7404f80ca013c57a819d8b7a000a027caf70cc60b8c02783551bfa0d940238afb298a2bc45778243033a2bfa121c5f1297a12b4024404f99ae111c55b836315e2165c33194c515da068419d8af715de090c42b804f15f5090e1b18af115ee2bbc223804105c62bfc2f880490fae2c04a5e8afb0e12090a1b1c2e30bda111c66b815685c737e42238ab705c62bb40d0833b0cc6531457885970cde264c2b78cd725390b8e1b18aff0cc6111c55b83551bfa0d940238afb298a2bc457782e3106a35fc74944ad8fae2c021b2c35509cd0d8e2238ab729062bc42cb8663298a215c57d8af7033a2bb419d81a119ae013c577419da9062bc442b8afb088e0d543e7804703390cee576833b01a21a244108b008593114c772424d83ea1b7406a83250072246c48f89270cd22efc1b28363044e45f4090824d059112ae75286e703ce44aa254c6e71d4a1d8c71c4499a1aa4fec00443a7a5ca51420fcc1f9074e0bfa14cc8a3053214fc249c3311d5512465608b09065244dc1da8fe914d911de29b866714ba0fda235cb21088e2b143e6868916ba1f5c5a88b6f0be21a245ae846b0b422ccc72a8b9688d71a245ae81a116d611ac33a9235297e2e3a235cb6b132611a44ab868916ba54e41238b3315be14f4939444198aa2702218c9d71126273460e91de88330ccc2a6854b226a3a0220bc2db245d10360d9860d0b7e0d4c97390e10ac910160048643299506ae0d580dd0231008e01f80231f3d0fe68a9865487e71204858858e87db004c242438586722a3426988ef0fba0afc89a865d1f32161c1df809886872ebc6cd844f21c5040658f925f1e3d0346012885710b20404068834307ce18342de85630aca0dee50284f70aa50d5e180891902090d0e012892f08b1067657c8ab715de2a1c57b41018b8e0404012414f96462c945768b2113022b5207ac0f50349040e3a281f119e1005600a8dc91aae1bd434240f5913a238204ed0191ca1015e29f805512e1011e2e08df6804b0094652809c804b015c07a804727e654e40128b6f259a027459d81031709011ea9c802516de4b3404e80f500ae2e1459d804724ca040e5ff8b7d00e23792023cb6f013a03d40128b4b2a72015c5c287df0092011c2c8894f16fa01c493187dd0bc9011e01280570fbe2e1402380f5020620649e3919682072dbc02b8b850206279c70093c282072dbc0128b4b2a7230dc59d409d81ea00945a595391676015c5c28b652362497c2c9809d2936040c5b792cd029e1f745bb920d2b324dbc1a189e715ce1b747ad414faa7200940818b6f259a) (ReplayFast.packedGroup 6 0x284051824b202d05560aa87df1bf655dc0c48bd287931d64108438993ca0de649e822c8687226c062887e806b32941fe87d3004a1f74059935b006a00de3ef8048806b17443e987d9004a024492f80b300ca163420585f10fba024406b922b006a1c7c01b8b4486832ad4a3b8ad886234d6c012430f816a28a2168c66d0cde14f4a1b42a18fa60a5638f802484f313d438e41cb8b56536a048c7df0fb202440dbc7d3004904e656c8b2d02722d1a048c1cb012105560aa8159191105fe0bf81b6845b001c2ec40918fba1f8c13c8295054254e4438930d01220646046804926b618842f887e310e238f491e91ef13d6224c0c8822d16e506463f181910fc6023491e804926c24d6c31091ef13ce350c67d86570e3e063a150c04d0df6445415042a78b420de2150c6fb1bd20a5419c935520e629dc1c482ec852b09e402486e9052a02cc3f18871268d0a566d487dd011a0cfc71f8c2b194631e463b919b0182164472f90ee84f30ce413c8edb236e077c10e82ea84f30184570418f88aa46747cb8b4682e306e4589410b811a2e0a04bcb8915a90126024818f161101260248b57012e2c74085832d065e2b6c5f98ac0821712b45ac804916ae05c45a7810b0b3e168c5978ac1135a3bd20e9c337073226bc9d7410b821612b45ac8097163a01245ab8171169e20fc18883a50ff6285c28087b9135a27344eb89d90862307444988911a663c7c6658c0f1e6245a45978ac10342002c1fd8477052a2342085c4ad16b2025c58e804916ae05c45a7883f06220e943fd85ed021614043dc89cd13ae276460e8d0b112238446998f1f181e19948b483f707f62b041b98375052a144c45989110ec201245ab8171169e025c58e883f0f9e3cc45a98b2f1fe6074a125c5a91e4907f605e920880a714d40298672838f1c8444b410b82e22d3c0248b570b3e01a47988b2e812f01245ab84bf04f2025c0e3834316aa042c25c409782e2012404b90a704962d6204bc31100922d5c25f809702e22d3c1508af3167e01245ab8391054e273460e8a9b03fa2d540148b50854f124426042a180922d5c0b8809700d22cfc5a784ad16b2063c584824b2136308c4a689e70ade315c69487b915820c9c28d424b82e22d3c0248b57104a426a0c7c4ad0495025e0248b57097e042c5aa80970686071a04bc171169e01245ab8b551076063c04b839109860a9c15089cd183a3a7c3e98b08854f2d5484d8096854301245ab87b9065226b48b48ac08487077caa782eb0bf6435a0e3cb5100920b445ab418f82e22d3c0248b5715e612ac0f4824308aa071c1538b5109c61ae45ec89cd031e0a82153c333090211fc106820f223a00cc65d42a189222b0474285251dbd071e121845509562bcc0b88b4f00922d5c5aa883b038e081c5a886d31ae22efc4ea8491158245a48b084fb00f1071e5aa824309562bcc04b81711e920e440e381e721ce0a848999012848712ac579817109ca081c10784b91e920e4412190fd054244d41e4830f2a5e4464351852106810a8619988f118ce10840748402848701245ab8171169e2bcc1508b5b104a12ac1038adb048607a442f84c71e92073c1c8833302e201245ab80f309220cc44ea866904420adc15344e582e22d3c0248b5716a213940c7c825214e063c5ad44e595e612ac0f4824309ca2d54199817117c62b0424889d5177e339435b8b5b0e66214c35f815d82ba1952272c171169e01245ab883b176a2efc4ea8491098f2f8c560424380922d5c1218b5105a3138c3698b5484871b442558af300922d5c68982070686083c56d8b550dca2cbc168824313c2319a255caf30956131c1d7914316aa1b4489a84e309025472271c04916ae2d4436d84e2898f2bcc199880316b601245ab8171169e20941d79135073a0c5c6b48ac10922273460e87ff0e66131c5a98c0316a2120485844c78f9e12e2255c33310062d6c0248b5702e22d3c41283af226a0e748a18d6915821dfc2828491139a30747f987ff10022d4c1668481244912460b88b4f00922d5c2d184ad0f722d64198851d1e910ebe199831283fb20949b7417183fa05c4188cb5b054312b40c7421d99523eea0fec4e5098e2c720b8c4e5163a01245ab88270a1612ac0fe817113a907f6597804916ae1b7c15041718cd2124418886af09ca2c74255853f058a142c597804916ae1b7c3bf88270cc627344ec8c1d1122560c0b8936903fa1f74a4c41fd89ca01245ab8663163a142c5978827092212ac36f853f058a0c443578669139a30744ec88912b0605c41d78db115e6271429988a711e607f401c8539158105c67ea880119960fec0b888a3114e2374479821c862312ac2728b1d00922d5c413850b16a21cf42a189d5139a30743fe8bbf06221ffa2a1cb2f00922d5c36f882705431eac3dc82a116b10c462558b510e7a14fc0248b570a162cbc2728b1d075e0eb43318db1138a14cc3e583108a7f142c597804916ae12ac36f849115e6139458e882715b6312c29c930b066a1bb456080bf16a216946a889cb13aa4da45df868b24a22cfc29dc5a7190d12ae5aa84e316aa124457984e5163a01245ab88270a162cbc10c86e50a722b046a889cd183a12fc2728b1d00922d5c41387d309561f3c9b48b5118062d4a29cc5bf019d14de2d28c2e892301245ab84e5163a0c8c413850b165e))))) (q (q (q (ReplayFast.packedGroup 6 0x168400589dd1f920e8c1d28f4d1db2005c0a884790c3e287a07cc93501ef11a446380d516662b7c00f8b5d1642034402194d306722b1407b832b0342168401c94a881ab007c0688b6b24d21ebc06a846b0215035656f8b21009e0c7c01081b913f203445b582c5003e49a45ae80d51e76111c56240d58042521a068c043003e00840dc8857004a1bec0688b2128122d742d58c912a2a0c740469115009e521c5c994b91589034637d85ab2a2a324400f833901aa013a00fc0d10fc6007c5ff8070803f2ffc00f402d804206e40278ec31ca23ac45ea401f833a00b401081b90d1202340f183a52a7216f407c801f2ac22cdc0e680390b3606dc02788ef0dd24c7c8ce876d009106deab0859b0d1202342de8021037211340668f61014e0d5a07cc4470ada16f48c680d10fc61a2404686e9263e29d200fc4470d12023401081b901a20ddc1d285bd058a03e447786e9263e012481189ed11220fd41958abd003e2b1207cc4470ada00840dc80d106ee1a2404683a5009e554c7de89351a8e3294761402daa7216f40168049263e085c4778ad901f22d1a016c5d1004206e406881e306ee1a2404683a52a7216f422381b7005a23bc56c8b47157e1ba4162832b16860fd439e8c1e836f111c2e880210d1254e406887e32aa606dc12f8b46836f111caa980d12a7203e456c81b7224903e62de802103721a24046804f2272111caa980d103c60ddc7de8e35290e03e20f1d5390b7a008406887e30d12023458c8b2515aa078c02484471576089c58d802d2aa6097e0db87e0844f00840dc862f003e166c74a8d3911de013a10bc5bd263e1f2499a84530bfa30d47b080210d2218f43ed841e805b1a442de80d10fc61a240109139190e0184abc802d0fc10736ab0832b15c506de5ff80d10fc61a2404685b10d2244e464380612af200b48ac90eb009e1ba47c4815708661ef47b4402d8b6244e464381e7153e0ce463b8ee306b200b412f81cd0d32082402540d585ea0354058955281ab08ac04682f5016203520c1c7db00910356010948705ea055c2f680d5156a085c3048c0881ab1dfc01081b9076a060c58f8b1915aa168436e81f501aa00e4678891f12421d4c3a88669112608941138da11521060e42b802505ea00840dc8b9315ba05d4598905d26ba00e448f88471cb502863ea80a103061f340db82748507116c4c54275804a4b5417a8df8836f16aca8a418381422b649d08b45168e03263e6829481431f5405080b78f9a0092050c2190d120bd40508b41016e02c456140b78b561a240ba81f5043200840dc82f501e602dc1f395150df102de3448b3100720c940ba8b1f016e541410040a1804206e405081b704ea032436e8182836f16aca8a8155aac21c7c0aa40c9804206e41928275030600e406441838b560f9458c40c98b5602dca8a8200816f07d435b89a701fa248c1128303039e03043bd40a1843200840dc82f5168a02c455f827516361c7c8608b468123065c06483b302420c0c6a388a8806b00e479e40239636060c5918b21164a2aec5438b188043008c2238020804706740504021804602dc55d80a10b7a00d45908021163602440278ad50ee212ec58c40b7925e028601180350122008402780a1016e20640db8b1b164208ac6e590db01622b5458c8771157506de05b80210142215c01280d7006a1f74048804f0fb2374c603808d0b221b44383881f148e2d045ae8ecd158620bc59840b78142430401080a110ae009406b8023006a1f74048804f16362c840db87d7016e13a4a0c8b1924ae2aec4f3856f14d506de0118b1f006a2c840108b1b0142215c01280d700924c4ca668b19031340ec1bc89748143008c3ee80a1164a0a8459140a18fa602846f981e50042009406b87d9011a06dc1a58a47198e1f741008021006a0244027933d031106de3ec85c10fbe1f740108035004a035c04682010122013c058818994ea29f49b08a7882cb072414140a18fa61f648fc402380460f9c05087d90455028634480d110420232011c7af00461f640854023836e54e41f38091009e0eac0b289e70fba111c6a18035004201049d9802304024d840c489012512035c1ef85930141008e048803507ce013c2238041276600845ff83df0fbe0f9c048804f075605944f38d43006a1f745ff92b1088e00840248023052314b45a140239a8600d45ff80910fba4ac4223856f0ff60084027829120764c6c01143df952e2cc2148cd430ade1b741a092b083131f7c2de8d430122013c01080350fba111c00184bb14fa353c67f402387ce00d40488021009e111c0758023276654e4944890125e6206c13f8ac482cb00d404880210fba4b3c9dc8bff01ad05562238ac681d702fc60440a38a0e2b62050c56f2539008622385ab014230d4225856701221f643ef80a31eb23bdc527865d00423b6c12c838703ce49641b740a38142112c2d585670fbe1f4c61a80130fba01ec1ef80eb17a633240c480a281d701ec3ef87d30ace1f7404880930522028e3df82670d560ba41b740a1806a024405095391bf202c405180eb00fa06342428f96814716ac62940a1814216ac01a87dd0122028c94a8cbd0496159c2b2815500ba18240b2860f0fb223e403f826706de518c1f1415581464a540e592b700c5028e2d5803517a6162c2929539090902862d5803502aa) (q (ReplayFast.packedGroup 6 0x13c00a80210372351c2b789c7068251dc6e78aba82a3007c06b822b0059025ea9c87cf012d031e39e923313ce27ac0638893127e2afa04bc01f012e1f5411540978faa025a08bc015164205445b540e3802a17c400f80d701c62cdc55e8b1915ae0b4479a80f681c700542f88e612b2e2c940d09560812f045c0aa924f00ca0234012801f01ae00840dc8447002a00b404b82970fb632b491980490b22038a08bc1550042111c032801f0b56322c656831d069e1f54068808d04563b145ca87db022e01220aac065003e1f544388155290603420aac8190faa007c438804d012f009400f80d700ca023401081b9088e005414b802d0fb60124080848b012e2c6c55d8b190dba165c5584101804a00540248065011a00840dc801f01ae0a5c07c80e30b2236b2071c9ed112227ac44989e70ade17c4071903b2a062af45418b18805b02340108ec52aa600b207cc08d0042019400f831d069e0ce40688ec501ae00b69e0802c81ab067c3cc40b3a6f60d3493540658166019437480210f9e16ac3e68616816701943d781e30042035403280b315b2040407c8abe82032c6c00a8857168e00840dc82c51cba085a059c0652896210c04690670b22215c06a8015004203e466b80b30fa2308a059cb1b002a2d1c420802103721d0c4c78c1d146231cc02787332715019606a8015003e00840dc80251b5204045968b1b01ae03e4059883906ee2afc5a385a10e86266c4488e7300ca2b62080c6e9222a52049b680b3004a04043eb80491922488408bd553004a00542f8804f00e200840dc8377000e045c5c98ab513a627da08bc021037224d44998d47127a336474885d88203007c4388e8a81ab03543eb808d004203e42b6801f00ca02cc3ed86e904021f4467c802510e227b49a38891282a1c7c82840d5804203e42b68015003e06e402480d50202013c05980651b521f3c0128071282a03c475a8993133615bc44894770682274c55d410181aa007c19c80b30faa1f3c438908c81ab008406a80f9822e278a06ac01501aa165c2c98da915790356024801506d215b400f802103721ebc03280b31b52080407c804f020234a4950834115761e0cab08abd0e3e47a406a4101809200541b4856d004206e43d7897d0ade248c4c989e71876022408587cd004a01c42f882d081f302cc10086e9002a0da43d79347103203e45f280c12042397c2b7810b13261f3401285f102aa19bc0d0922a81f32064010839d101a023494f876d08aa4f7200ac01f004206e458f81b701e6091c56e822702022d8400a8b410672013ca538d47126a274c01287cd044e0ce4027801f02022d8401081b9163e091c56e81b701e600545a094a71a8e24d44e9802513ce50d4046822b0f9e49d200ac01f020203e43d780150216007c08087d50f9a0c4200ac2270672013c00f824715ba2c7c0808b61036e0cac00a8b5d238a4a6200ac5ab044e0ce4027825f004a1fec00f802102022d840db80f3048e00fc56e81b9002a2cc43e7932b13ce052c30b425f804206e400f824715ba2c7c0808b61058a06dc195948720e104061238101016654e40684101803e215c0128227036e03cc0108b4101ae097c4f3810121b62cc419c859b2aa1040600f8021020206e212fc01f1682008411381b701e6351c19c94a6820304040464227844e023400f825f168200840dc8b1f074a08ac0db824715ba0cac50d827516ba0a0c5b08e9923c60b1436b89e713d227b46a18db111221e4c1fa83fb1faa34b42758377032a1cbc8f28a708507007c13a8b5d044e023412f8b4104562c7c01081b910ae1bec01287c901ae164478f952713ce30dc5984275803e09d40598b6084eb31dc2c8908d0dd2089c046801f04be00840dc8b1f074a08ac1238add036e1dfc43885c10f9e2cc4171927484bf31e400f824715ba06dc6aa8b31044e023458f80210372097c5b08e9929c62f144f381cf02961a9a12fc01f10ae03442da92f8844f089c6458843004a007c425835c844f007c113941d16c2423442183050049089e00f8b41048e2b740db80f3163e2d746638b3102ea00e42cd877108c2013c0de8b61044e07a45f48393018229dc2bc82ef12f2073c3348cb8844f0cac43e42178fa2012207ac93513ce3f541fd8ccb1b0603d20f1c7cd021506de00f819d888e2b0a0a8c77f108211aa05bc0d1003e02dc07cc22b0f9a01c205bc33901a24d8400f8021037203e45718b25039a558459b81a10b4200e405b808d074a29fc1b88cf5039e193c4f38d3324664b3c3ed82cc816f034407c8b252ac2068459b81cd15c60ce400b9361016e0fdc1ce8c8b1f322f940f480c1054e1f5440588c90402063c77e40f9867203e40a887cd205200920a8c0d1003e322c22c887081f30ce4021801f29a6005c01081b901f22b5c55a853d0b4206840a8808d0e7a34cc4f588930ce6186caa18137192105463e68ba5004903e6021801f29a6005c0689361004206e43d780f7157a27ec07c810b0f9a00940bc87af004206e407c810b0fae01241629001137626e46a1893d1e7200840dc85f1000e1ca439586b50506177205bc02103720ddc05b40f98e7a47a207bc2c5004206e43d790d113ba0e941bb80d5816e042a00bc0d10086007c01081b916422d7456f8b6b24d22ccc29e82c501aa03e4a6980f7158a264c19590d10342) (ReplayFast.packedGroup 6 0xbc0468ac3008a009404494bd1daa1f22022c02f011a111c35780150fa2216c022809d00910226051802d005e0234ab08015125e111c561873d004a52f455f807300e2012404480238be20e22001c015125e0d2c016848d0046000c76a8cd50f92025c05080bd1f8a072c021823b21c60bca050c01501162ad2001c023005e02340519561002a24bc016800300921f44a0c8025297a2b0a001c6af004600bc001808d0146558400a892f005a027440c8d950b26067204ec02f011a028cab08015125e00b47188cd51586164441494ba805f00b40519561002a24bc1a587d70092213c85583e50f9a322c5618ed5004a0db441a85f11cc1008e07986af002a24bc1a5802d091a008c04e884f18e20284645804f15b2200c1e5823128c600ba04ec02301e61abc0518015125e00b40468003008a00948fc8097048e2b8c56e8073013a2a7204bc01515b2022e38184d4808b028c00a892f069600b4246802103721f3c42d8fa505c2025c64586d1056e013c5a38b41076a14f4414925c80070054497834b00061f4442d8c8b181d000e30d808d002a24bc1a58021004a035c2d58c91026e000caa1402381e60054497802d004206e42b6859b008a023401183b5009e025c01280d70146005449791f9011a00b46ca808b16c1025e00a892f021e3e92045c08d014600540168025297a0b5c5714045805a166c00a892f0ada1f3401280d7192e25d43eb8049127a025c00a892f01162b72011c02d0b3615b435780a3002a24bc0588b61008a02ccab18d950092035c01140b38ff6028c00a892f005a47e4a8587d112ce0122058c7fb01460054497802d06d2430c443856f23f2542c4f3921e8147430400a409d8be20122023c829153901165ae802d091a00541f381750daa011456e402f802a0cfc18a817f1a6d00b6a9c802d002a2cb42d5802f2ab6213c0278047122a02845994047805e1f5459a80c9166d00be0168b2d0b560054046802f166254141a5808f166e324401291f9008e2ccc39e80710ffa279449e80730092025e2f8822c80e716ac00a834b267901c630d862106420122023c02d165a0054a82802f0b56023c205402f805a2cb47e68014805b00540169539125e2cc2016c015008e0cfc6638015008e0cfc1b486630ada00840dc8a0f005e215c3e887cf1ac2392c60c8781166e01240168abd0da201c459987cd114a0234233846510524f8c72f89e50d061422038c01510b64232017c02f008e005419f8a6f106d00be2238025002a011c7708b370852009400a80471dc22cdc41a824726c22b5c2b68b33141e0cfc331808d0e7a27244f389e51a8624f453793911e721ca4395814500c2114c0388049216e1f6c2b4836b166a1adc017933103d2090c53b407186d200840dc85f10d79011e023934f17e602c2023d539009e011c01081b906d21ebc56b802d157a283c066832500e201248108d3912ea25f4085893d12463c545de8f9307661f5459a87cd004a17c42ec872714c101c601081b90fae1f442748025103e0272023c02103720da433180151bfa0d54023802d157a033403880490fae1f4427491f9076a25dc4004071802a37f41aa8047166e00840dc90210ade279c038808d10522532038c08b002901961bc893280b3262c2ef402d8b2603c200fc8411ce5005600a83511e4e005400f90b50b8a010c059918a80471f440124015848e005200bc7d700910056a9c8065002a00b4012801701a2008c3eb805900e201cc1488b2080e7007c00a80652a7200b4012801701a2016402780230fae01242f880d702aa0282038c8392815016600b81bd004700b4012801f00ca54e400b80d101ae025c00a80210372023411581510bce03e414b89ed1122414437d88ef0b22008c27c80a32b32118455e8a8315ad008e03280972a7200b4012801701a2023400f822b02a2008406b85e713ce350c4f6889120a21bec0dc82970e8e040435b81e917d23e6471080eb0d4e01cc94f805928c23e8c8fa84d90bd5005e0168025012e019400a801f004206e41008071004602344388017016e16ac6458cad063a013c7628cf1029e521c0fa8b93156902de00b801f005a008c43880650042009404b953902a20ce40c89347061604da00bc023011a54e404b8065003e008400b8b6b19da46a2011c065022e00b401280150fae01242f880652a7201c4063833900462c94ab08b3715c607340d080390b42361c5a380b70b5624d446385412435008e0168025002a17c4a9c8065012e007c0718023016e1d7449c402380462cb456c942b157d038e0168025002a17c403895390ada0da40718e6101e3165c55e40c7804a00543eb80490be201c400f80210372013c050856d06d203c47309414805b1f3401080c7009e554c04b87d1009254e4032885726c2080400a801f011a08ac76291e70c4233c40a79549005a0bf40fa8157131e2ad456b85ed2469031e3e8885700ca007c01080c71032210c0469549002a025c3e88049018e210c0468621103254e4032885726c2080401081b908b208544f389e913da15bc6a18db1112202dc67f8139207603dc4b140c78672025c3e8953900ca215c9b08201002a007c01081b9195a322c2c880230f9a02341158c0f0cae4b7469983a52a924ea44f389ed031e350c44880c719fe03de07b8abc82ab05544c1822c82ab))) (q (q (ReplayFast.packedGroup 6 0x4ddc0724195832a0d3a1ffc6431bb90ff62e8866087eb174430c43f18ba21f821f2c5d10cb9003e2e8800e8023174400843e38ba213721efc5d109b50f362e884d68277174409d4049a51a0122098c13100910efe302804887271824024412d825a01221c2c4cf00910dee328804886f31904024436d8c7e01221b5c63d00910da62ff804886cf17f402443658c9a01221b1c4cb00910d76009847f1de10c1e247830682931f440a441038776040a1adc56106f50b7e03d82de86b320a48f44355901e121a1a8c10f1bbd0d3e318949082df0c7c0b7434da5ae028a1a5c851096d0d060ba932a867f017c50c4339aaf21562190d57501450c4619e8dda861744f405143058cee12d217ec43709450bdea2280a285e706448fd42e387f2448a170c5bb19dd0b4637f8fe0859b1b9424942b5866214da155c6cb01450a8636f88128003000420342979056560a14ac82d14010a26025921c844f1bc41444151844e0542148c85108810a0e42a8d9284f30ccc65d42758eca28fa137d2e9014509ae30a8f8c838309bc0e0425fa472028a123d42901ad01ae03580c8848706048d1423b8bd6012211ac7a30f3e0b54056404fa5ee013a001c0031db908c600188148457000c293422780060ad210cc00307fd05260018148842b000c17b42018006281a01ec003007907f600191f283c7000ca1041cd800636020e5c0031ad506f60018d028373000c97d41b780060f320cec003242906460019248831f000c95d417f800641a20bcc003237d05d600191b282c7000c77c41578006359a0aac003237105460018f40829f000c8ea414b8006458a09cc0031b7104de0018f86822f000c76b410f80062822080c00313f903e60018bc881ef000c60640f180060d6a075c00310d9038e0018ae481af000c5b140d1800628aa064c003164d031e0018872816f000c5ba40b380062bf2058c00316f502be001886a815b000c43740a380062e02050c0031671027600185ce812f000c5a4408f80062b2a046c0030e1d022e0018b6c8113000c86e8afd1e1e2c9a039c0030fae01241ff8b81178e1762038c0031ed5013e05680a4808b000c40c8e691e8100be428869c805b458427d81fd217a459c7dd8fa2804b000c8c98b268043000c436837a802b000c5a48f871a51000e00a83fd000601140244003800600845a18015125e2d74016859301462dac29e802f091a111c04580a1158a4d8456f8025007240e42f88fd7132626444ab893d1d4e26642ec871f0469011600180a316d61f448448024804301cc00180a3008a2dac00a892f16ba16ac047802507ca02341a58c8b103200bc016848d004201242f8871f16d201c40279161158a3a4c4c78c1d2522022c35581df070901c602280150b56023c497802d091a018402e87bf210605140ab404f802a0d2c02784fb02c5013e64480bf229101161b18014805f00541a58045005e16ac64883e500e20232017c015125e00ba022c015125e000c5ae8015125e0d2c63c802f8142035c012400381460054497834b005a123401081b90d5e000c10c80890142009404e87fb23f200bc30d80d700e23e5c09b85ab16c23a640a583bf2436279c05f8e970ffe013c1ce81451f321f840308453219e0262017c02f01460054497802d012e2d842d080a30d5e008404e80a1002a24bc3fd91f9069601142d5921b017e02c43998201015e263c60e880125260e740a28f9900c2114c221827920bd02be051802d0006086404480b1040202743a887530e660284012804500e6012400a892f012e2d842f88a2700421fec8fc834b0b56486c05f802f0bee48143378da10326228c44b826b00c6114c82f86ab04f20ba405783f1055649c2058c0a301420094022807300920054497809716c202743fd91f90047008c3fe4097814600b40018089008a01cc02480a1002a24bc04e87fb23f20094017873d0ffa279c0a585f115390116051802d0006028400a892f013a1fec8fc8097004a00bc01c86dd004206e45a38a1316821cf429e85a10089027604b80a30142009400a834b0f5e042c4278c8b06ce2d1a04bc0a3005a000c0508025005e1b7400a892f0f5e15b42cd80d7012e042c3b88c97009e25e44018bbf03d205e435b4097802a24bc2b680a3005a000c10c86af0142009406b8461005e166c01c84470dba0d2c01087fb23f223f44a9849b087e02c404b89e723c64a4c1ce83150d56077c53b4097805a028c00180a1004a0274a5e856d08c200bc2cd86dd012d02c6016802f0b36000c01c84610dba0054497856d01460864050802501ae0274a5e88fd12a6126c21f8021037243ac2b490b7089a2ac402740a1802a216c951409d8d5e005449780a31d322d843fd856d005a000c36e919901ae427a044c02d00061b7435780a3002a24bc1a58c7117fa3e94648808d1032009406b8089013a3a6484f409d805a022400a892f1f4a00941a58c9101ae31c435787c90b222ff440c808d00061b740518021297a02744f38ab125250276016808908c200541a58c910f921644638808d00061b7405180978ade3d6c8eb87db0401022600a892f1f4a00941a58c9101ae31c43e4859117fa20640468003005a00bc01c86dd014600840dc8b4714262d0439e853d008b1ff402d89e713d6255c449853106c900be22380a3002a24bc1a5802d2ac2) (ReplayFast.packedGroup 6 0x24f413e80f683d7025c368896680b302dc4d681710fc6035c06881a5042e01644f2950c834b206417140598c42001c3a3893d135208b42ef8f150e3613c4090824f04e609441b08731119614d402c880711a227ac2318514822f1bb470d40f9816e035c0648231034a028c0f5808f061a022c08b89e713ca15bc49e80f9042e0d942f6822c86cb0d9477a80a086cb40ec8b48096864313c4398430d83d6023c0d281d3014509f6128805883a736a45f980bd05920e5c77289ad14463cac0e981df0d460f2472641eb834a028c11887fb01ae02dc07987d3135a0b8c0b8815d018e07ac0458da923123a947bf86e703be0e6435291590c2e112c983809d01e20c3c55441eb853203241d281a11276300c1ba89eb03d6224c76c41eb8efe03440f5827d0e610b8e63a82c399520e620f5c0c9074a03443bf82990e6229fc1398f06834b1fa403881eb034a023a08bcc031c020eac08b41a59b4e02843fd87e3015a032406b8bf3034a038c04580030dba4ae404b83d50166067418f8dc283d702dc03881c705321fac0f5429981920cac13dc04d01c507ae3fd87e3015a069404580c901ae068411881eb127506966d49189034907ae06480d7034208c41d2817103d619bc4c8893d045a00da0f5c0c9074a05c406b8621006d071e0798da7021d06fe46380ca834b3a947bf86e7034905ce2d484511e5a433c50689ad01de01841fa41438dba00e419581a10cde264c4c8899b118e350c49e889102120a9c8be85db0bb23d340a18172834b079c2a8416d8e46071a0aec59119be043a0a5c4530d66292a088cdf108920e1461a818f1efe10f42c19072808b0dec1b28008804b1f4c0b8401b8ca61afc199885305220572002c7d50f9a1f64002819f05c620240cf911f07f23c0400d8e8d02261b9c05a9121041e4e7473c93f680373c040cf83f9003600941d7913f06364514367814b2a9e077c2c1800904ae44241789107190d00960cf88f105c6206488f83f903d2083c00480e90f12163c36186a7039e0c8403882bc8037067c1fc807d00fe120471586cf0b1e0c34073843922220ffc875806314de052a002c7d90f9a1f5400b816d223e069400d807d00fe13fc3b990c5016a01141c180051a2a1b3c36390fb0f562ddc5178b1516fa1c8c3908025066e0c5406c924703ce1a8c527911100c645cc09f8b290222232c1d083a311a100963e68b3b15ce07a40348acd25820af4198803913aa073c33481bf1a621e2401241bf861a356c94a82ee800b01f403f8773218a02d40228525102e1eac002406980d2066629c81cc800b3d7c88f8383002e2d2c5be8ae7167616640cc8d3d25820cb429c8005004906662cc8017223e2b9c22a89d5139a0fbc8b7857916ca030442a831b062a2ca436183370d1a2b3205ac7730332512200ec8511cd1006e16187750012006c3758e49088a113c35381df0169006e0b682c30eea0024a1181cb1012447c0f587d50f9a06941c183f3075e064496089d50cd2006c3d58b9080370f5c0b682c30eea0024a1181cb0faa1f340d2911f03d620241f98313063a0e0c1d781912582275c685801b13b222444e683ef13aa19a46d8831b018205a4399801704f606fc00e88e711da104c4b08b7716962ca45be8ae7159a1c84287892b058a271414c8fd5113d0f5e3ea87cd02da069488f81eb07060b0c3ba80092846072c40483f3075e064496089d50cd20f5c209c16d0faa1f343d581a487e7508c3ba911f03d21b0435381cf21fa0c8419990310f110c860c88320870750ec57186e5166d0b0e0b6911f03d61f543e681a50586345478686cf0d8e002402281e90da21baca1181cb2582275433483830f121eac1ebcb2916fa2b9c59d8acd058a0b321c1c009284607a43e68045006610e435581cf06431eac15e42c38586002461c820f21a61bac18d83371ae50b0e88f81eb0586484c35286ab0d860ebc189831b05ce06343c7814a85871bac7248d2708e6113c353820d016b079c05a41eb8ec6044ca2486e718720834352939d001210dc909803309421e249fb41a5814601c43b1811328921b9c61c820d0d4a4e7421b8199090600246f880b580c602d4abe41998a4a146489082c282db1f343ea82f907ae203440883d902da028c03890c5064105b617c84ff07b2204440683d707960e743ec87cd0faa005c8c490c506420e0c8e68111832204443d5819128762ddc5178b1516522b9c59d87230e420cb416285990f7227544e689d90cd20fbc448915d1faa0fec52e889f11be23b40b685770af218c422a81a50d9e07a4166416d91be2cec573816d25ea2344ab882cd03d60072088d43b0086198c2ca87ab16ee28bc5948ae71676339c0cc8acd01820cdc9fe811087071f348e44321a8921b9c1c1419f85f21dcc1fc83f2833314f430e902112f215bc6d889930ce606640cf42c3a3121b9c9ce8878857b0c84566421f8a420f320cfc7230e42067c20988cb043d03563a488f4807714f42cf883d138a1e4c15e842908be107c31188a7112a0b0c06a81a109de00ea161c6751db217cc16144298a7a20f43c982bd04ee27142cf849d092a13bc79b813d0cea188c30f85f30031107e29e86731cfa0352205c8530ec63e6c72944078ed21afa18fcb8b01660c7c07144038de22a9a1a7c4eb0f2505266b482af11e103de07b814881cb)) (q (ReplayFast.packedGroup 6 0x25c0e68fbb011e22dc0668171007202ac1cf8356822f02dc01480b301f2009406580a301920194050811702e20ddc02680b3073e022c071831f03721b740fa891b06fa2f0a08bc08b01920284059804d01c60c7c36e81f50fb2022c059810b033a000c5e140cb81921f343068f750fa6042c10b81710196158c2298398804b03e406480b3005202dc03880b101461f34306810b033a07f47f989e71a8e009461a856308a60e643e9908322721e1c0b88617011e022403181df05d60c0466e81570466030404b81d50b12095c02540258b4e16fc04b808f19ba009207cc02901f201c410d80a281f300a408b84a7022e03e43b38566822f03e42ae8065014202cc01485a70b7e025c047808b0ee209ea07cc065005202dc229820301461c9c392811721c6157c22980a122ae16fc04785a7012e156c2af859108a6080c05180b301a21a8c0db82db05b2038c0318325007204fc0d881671196237c0b4810b01f21dc40454169827e1a8c05980cd08a6080c05183e70cc6068c4678169025a069c81641b7819a16444348e270f421ea44d1867f0d2a109c21581b707860acc18e810b02e2002489b8187124229cc11d411788a600a443480650d02045c08581c7190a0a0c0df80090d461dac3d041c790d20b6416a8edb00c64d440d8869a837f21a46428283036e002434f84270d0e205a08bc4530406028c08b808b10d2028405980b70ff6000c0d181bf01c61b740fa8dc5134e2efc49189e90d4e071c0f18063051a07242b09156839321a40e481ad0366023c192808302e2096412e80090f2a15520f1c1b10c1e0726213869b073a32720e3c86905b21e7476d8a4b03621a820dfc869082e1bfc16d8d89008240ac158824083471fec22988690d46068c16d8d8905a240ac159889883471a8c0e787fb0116114c2258869016602dc07186dd03ea37144d380fd03461e8481582b3084e06c48ac41a3856e0b641108063063a4c1a08bc44b0dce3a942ea88cf035a01ec434869b0d423abc7fc879705b643e472c86cc81f31b9c1e740cb8b22169c2df809729f6023a039c33f073101960148da700e230a405140298052042c07c8065016e00a408581170116005c06b80d10f9a028c39387250be2001c3f287eb009a038c6d380a10dba01cc3ec804f02e2023c08780390392260c23489571a8614c48be81c7034606fc06541c78142038c01c808b0dba0f9c3bf80170c36188c0e3806d0166245c0fa83251e7907263ec81710142038c00383e70efe022c00b80d1045a177430d861f023e071c46580b313620932039c01701ae025c03981fb2075071e980840700124514074821307da163a0dfc671032e228a0a1c1210409019608b808b0052042c00b80d70f9a028c2f88065012e086406b822d130615bc81d81339b4e0282032c0290216005c3e680a3016e045c045804f00ca1f640b840cb8bb2243c337404fa2c2112c0274065800e15b406b85f104620324068808f038e019414c82f5009a038c0b980a1028600e4311861f02660e8445388a3117e19c4065811f118a24f42ee413383421fac45783f70ce224d445d81be80cb032404781a10be20344059839f01122e4c49a8065115e351c311861f0ce207e4451404f8b5a458484184fb07ea0f740ac81df009d04ae17682f103ca03c2019c6ed13fe50fc1038ba10d4a1dcc21b82cb05f200cc18d41178052042c0028117016b46243738ea502261d8c35281df22b60844a2480b527de1e8c2508e78822f00a408580f980e21f3405140599de24f6c07482788093081c80240298ff6035c05b80f90052028c0aa807100b205c4024808b0006369c09580a10da21bfc08b80e3012e432c059833307e20446537814508a60efc8678111151904ae0458da70142013407186dd22b229bc18e812b066602ca095c3b51b85045e04592b90dba09ea024cf7f00f23a940ef86e712ca3dfc0b881550ff6035c024809722b24e7403a90e314de45cc83f831d011e409405940498dce2594352812b1552045c1f88048825736a4373898d1cf225947788235061e456208bc6e71552039c03d80a50abe0fc4022858880b300a4051807101f21fec02c8da91efe1b9c752838112ca078c4c683c31cf2045c095827302662aa2095cea50dce07740e493f500c604ac1b742739de208d4099c07b026605941b742359b5e08d488e41178dce045c16889ff09e5078e6ec80f79b523dfc373896501ee1b9c3528ea51b52078c909946d1de1078e03f87651cb21b2207bc3811d4a1b9c1e087591cca05941b78133025e36bca0380632892146404f4059805202dc02c803680b707d498a40598116055405180d70c4217c41c4950c80531f4c07c80b70ff6035c0b88059011600a4058817500ee085c310805b1c9e1c8439180f70e2e09ca02dc0b701f226b402c808b005201dc05887230e4209f4229843f0ff605d40b8821703c6035c3108da901420344262805b01c640cc08b8a3900c6279c4f2813f086a24f407b816d08ae177c12781211145016e06b8da90142034426286210a7a1ff402d89e713ca10d449e84570bbe3c5409088a302d909f63fd802902ea035c10b862102e20e4435286ed01c6158c2c885690052078c05880d71b52028429e80d1209a433c0c7808f00ea00e42168629097a09cc4aa89911c2a4814582427381a2) (ReplayFast.packedGroup 6 0x25c23088a50b22033c0e6412d8dfe0b4c3d04117812e022c6d380a10c3601cc05180b70192000c4108e0113ce350c3e5827a80f700ac01480650116032403d881910a2042c001804d01c6045c0b880971b4e028409687ca822f025c0458d3313ce350c3e5813280f70134014802500ca027c01580730146045c0a9817102ca042c0718017012e022c064877f0cc602dc03d80a1249a023c0e68185029601f42a5834b02c21a720c2c32b00721b7423087cb20c226944d38d430c6218b433580fd149a093c14982b903e623520b2c0970116032400188211a66279c6a1935701c61f2c03d80a082c301740da4153812e01cc04587d9021604e40018da70142118401b84af13ce350c0b0827e822f025c039808b022e05c43ec810b0272000c0a984610142153c266869d0d2e54042e4911a82a705c404b815302c31b4404b8da712ca028436e80e313fe00dc31784af13d60d7c2c88c2d0399054e0b886b5025b2efc4f484af006d045e04b8073016e022c064877f0cc6369c0268c470142038c04781cd08c21b7414c8039022e005c09688170e661f2c45289a5134e18c4316866b01fa27c41278293299104b617c82430a9600ba08bc0c9021604e41d293a880f701342a786fd273a4ef2039c7cd10ba1fe40858003042e01ec3e6810b019221743e98171074a022c6d380f90b4e01cc8a88c352a1d03e605080970c5e201c4f3856f1a86425c13f81cd0da2320a03dc7cd021603243e98171074a085c045861b100e279c2b78d431b4e028403d809704fe425c36885910546073203dc64310ba1fe42d385b70ac60584039890305c2153c25293d280e7169c42e8ba300e500ae373939d1d4a00a4012806501f21b9c0cc807b02ca054c04f81170ec615747bf8063025a06a4689802a825b01f44d186c5025a0f4c0c2836e825b0fc41bc823b025a2fc40c3831a8057259401541178dce066403d807d207a0b743d087a30a9e1a4c54f8116833336bc81e8c390012152ca7087a2830b061418d415380520094032815281031b9c6d7903d289230e4040921308fa43d20a9c6e71b4e3dfc4b28ea5051633cc031846d28da39343ac957d040e0b740048daf0a961e8a07cc09f005221743fc8f7f0731027e014860d02a6042c01480f90a9601940128139013e022c00181ab06da190c6d38198813f01fc3b286e7287e1e8c04f82dc8357054c0328139021603e403f807d004a00a404580030356369c1b38edb03320a240ee81db07e106de19b9398835704e4085854b00fa0d9c6d381991d0a169ca6541998142025c257862f13ce15bc0cc8c9682a700a407c854b00fe0194012801710a24d443b48e690f4a1e7c26686e70dfe15d4030828701ca2e7424383e30a5503e60328025005203e433d86770cf20d9c306860b1db60f7c6d380a102a606dc0d58ce126a106ae04b861b07fa04e40d541b78dce4d4c75241ab821602dc04580032a0238043cf89e70da23d6a0a9c61b016e19140258647021604e416781a30f4a1ea40458003055a0ac43688e0113ce350c35a84551c8e162caa780e681f30194012802906ce1834307860b1db6369c07c85a714a62a7c0a981a38dce2aa20a9c153090905a617c857a81f3369c0a58539012e028404781cd01f2042c09c862f0ffa279c2b790970116079c75240f985f203e43b182d10116038c23080390f961b744d2866b03ce3aec24d414b8e66045c001810b05f203e208bc55d2426512207cc851102d01960148065004a183c305814480cb0194014802501f2045c1e39135080210242a591e10a4621840d14117805203e40d681b110d2019482d80a1016e045c3e6819b25ce1fe41e2810b042e153420a8daf28361ea404585910b4e07aa09ac967012d045e01480f9035a21a4032905b0146045c09a85a70b0e1a5c61a854b090904d60a5802901f206b44348025026a002416a8333084504d60a5802901f206b4051811700ca21a47b2802500fe0ccc8e0834720fe037c0ef81350631052e01480f90362438c1c6814a81f30194014802501f221a434e854b226a153421382d5034503e601490e3071e0e34305814a80cb00a401281ab036e03e4206806481f31f34434804b078e0b540df819b0ff2153407c81690b020c4c2088f78837f19f43fa8426836f21a42a786fd1be21ea4111819a80cb21a410b809700ca1f3430d81cd036e450489a83fd035a32c20d5c029004a0a4405181bf0da21b9c045810b0c3602dc0d581e90fca35620d5c025037e1b4437e86e701161bfc02181ab078e0eba0d5c0b7014200a4434802526a2012c0858097035600242a5836d0a523ddc4b38edb0b2238a40e641ab86f2259c2c881cd067a06aa0dfc025005221a48a080a3037e071c00482d508321ea20e3c0b7011621a403e807b0c960de432395010216025c6c484cd01c6028436e8967062207320dfc8cf20aa063463341b78da21b9c37e808b1b1e02820d1c1a3036e44d20d1c1a3001206de2a5920b0289068e43481ad195d03e62a68869062a0c6c207841102d203e434e416985aa0ac43d241178dce233a07cc54d18d21e9490386e70ef9032e21d8f1880cb1f34085873300061b9c65f4025816600a405b80d100ca028407c80c9004a032c05181171efe1b9c752918912ca45649ce81df01c60c7c03a813f012a11b411590f31482)))) (q (q (q (ReplayFast.packedGroup 6 0x6f45bf86e102ea0cc43dc89d7112627545df895916ce28cc901802b167a14f401c807d1d4e1c8c24e843f085e1aac2b481cf014e1d9c881910509be07b41a14143889604c2090c133024203e40078391188a4dd47a48333135a29bc0ef821722b2051403a84d3028241cc046817308de356c63184e0828336a404e8629099201ce89a80728243043453380f902ea26b40ae87cf0fa6085c09089e718ae1ee43688b97070504860ba812081bf052406f8d68826b44d40a64133a8d2003a090ca390c420d04585410d801e0e4485c40f98436003a073d2a3001d038631189450cdd031e3ad8d2e81570e1427e409f983a2ec46f580e105fd02561b5858680af0d3c02b879280fb17cc7e7400f801e0e5430681a4801f003c1cc8615058501ae22e862d0ae5003e3e6806b001e31d46d380c680d730a4007c9ad001d017e30e86211699003e3e787cd00fa017c035924d0fa6085c007809f021e02545b38acf167a2cac0d0935715d21b9469e89d513ae256468582a7056a03040538a231ba215a40e786a3087e112c88191591d4e3c4c51481e9060e0c6c94f83e4812b01ac926809f021e003c10b87d300fa017c07c80950f721b4400386a50c2e456435389650abe077c51480e703460294123811d0c42177c48685e6812b01ac3e98217013e03e400789cd183a025436886a50c2e456435389650abe077c51481a3048e18842f34095842e01f403587d3001e027c07c8459139a30746c189d5177e4d5c926810d014e288c6e885690d46112c8ac8a29012a04fc0d180ab0bce22cc310863311462d7c56e917d16b904364eb8d0b139a307409085e710020e746f0911f021904864e68c1d1b06275c68589d512b21dfc087861b0c42413c3198b5f15862c2c69987331d9a1d3c81e8add06a236fc52640f9818e31d204fc00f0fa601ac9268f750b6e169c05f8a9f0ac606d404f869900964d5c61a8617016e01d4106808c813f13dc19c400f842e1f4c035924d00fa017c0e6809f013a1594053800f16ce2b3c59e8b2b03424d5c5748d3d1a1a0ad2007d24d039a03e404e8565017e063c61a84530c2e01d41f186d10dce003c3dc822f139a30742f3410d874a2c2c5698ab903420ad207cc201021a0fa407c409f80d649340e682170fa601f402f8f75021a1ee44ea89cd13ae19a460e8d0b01f22b3c59e8b2b16fe4d5c5748039197234c40e781e914462e743558237013e02dc0538453032644148939036821b1b44625838281f303e45918b1b207e2c9207cc0f9168a2d1c3008b0681f318bc8118f1f24c240fc588406b80fa017c035813501f21f4c62381cd021a2c045678b3d169a2c5c0668cdd12d2248c5b889d91a7a4a6a086c13501f2311c0e6821700d601f402f8c750256217405f91590da21ee44e68c1d021a18bc916410d968a2bc45a383ab1fe503e609a814f00fa03e484180bd03a62fcc1cb82ed1ba2085c08680a5023a04845808b3d16e22d3457486d908c22fe2090c133189e048209ad169026a169c2b185b7017e3dd461a8c8722b2114c0f3815705d60ce411991f7016e050209ad16901f104ce3108121a772279449e80070bbd03e6087807d00be1f4c63a8ec5018e085c026812b02ae02fc0e791590da21b9c3dc8215139a30745d88c6f26b9017e3e6807d02860e9c09a861501f20c743e9805f04d6010409084d303ca08da090c1d70241017e18e80f900fa050c1d3805f026a325430a809d0266134a0a1c2c90269017e5e5807d074e079409a805f00c208dc643413580fa03e418e8399249a0bb417580bf00c607841d3413383fe125a096c38500e904860ff90a5062e08fc0c582a507c1047e3ea802482130c7c5c680c881f3022422c8bf3063d03b61068496817713d41f1409fa10e042203ec7cf004901ee36a8121023e048c465889b0e7e07dc43f845b0d6901de2d9804b27bd00ce64380bb08d900ae0ba84511b522dc45b586e100561ee44e68c1d1a3e46b479689ad1b3100ae6d4831d06622b142e1857080530d9c3da402580520094015807101461f3408580770c1a02c43e98171013e03e403d807d00fe00cc09685631a7e30d4229819b253e074c03a80ed19d104b60718c290266028203dc7cd01f230a4050810b00ee02c403d80e3025a04ce2df808f0f9a042c3069459046e09b4064412d81f230a43e6860d0ac634fc61a921300ea083468a80b70ef103e630683ff0b4e16dc54f8009186a083c05bc0752272553c12b8c86813f30a405087d302e2085c3e6810b00ee02dc30680b101161b5404f85631a7e114c0cd80c903fa0e949d480f908aa2e8c1ad87f30c2e4d5c046409f8b22169c09a407b97421bb495340498ade235a019c0330dda0122039d0d327760c52032c6cf216234547868da4805700940148065013e00ac03d8073022d00be428807d00fe152c3b4802f0f4a1e7c0da86ff00ba0b7208bd1511b4e169c7d88a9f186a161c69a84850a961a62039c073019f0dac321804b0c8e19146d385a71f62158c61a890324fa08241f881df04c101ee014802500ca027c0158073014602dc04580d1012e01ec30d8da70142118408b810b002e21443ec864926a205c417c828f0ed604b407186dd019e1c4c3a481330d7207a418d80c10afa25d449e85d90bbe17d40a14133812e26944728573188e0732067c0a10dba) (ReplayFast.packedGroup 6 0x2a42048c623012103162cf8771021a07d401c86d905fe0c0c1d883b3018203140b486b9134a269c33580fd02df14c41128a91059905a649e817508aa29542c782510c3607141168f1503a20c8208bc1490b3e052c36c80171006006c0f4811681ff04842cf86d9002e03fc0b081f50496045e85d810c81ff200c3c4865303d2030408682051f5502e642880b901fd03a60278016812b14e42df88510c8a45842c383db1205015e42886450b4e31942c380572a1e062c23d931d02d208da00dc8530796200c3c4801b01d2173455140578c8a169c7468d210b0d00a601481390f56052c0728133033602541008153037e1b4c4e589e713d227b46a18c571b622244a2186b503ae054c369902f02ea039c4e2915d058a07cc6968503091e0dd45228056812b1eac0998029205e03940a58139012a369c090811702c2013407381c903a605bc8e98d470ada085422a89e72a3228d208bc77f009a039c36d81330272045c6a8827f0a72057208bc6db033640bc07289d5139a19a44ac8bbf183a094c11e82351e3e122c81183d50c3608542c3815d08aa169408b40958f56052c04a82638db21b6c0ddc121192a039a04ac7ab012a0584099802901ca052c09c8183035e05946f581bb04c6279a04ac7ab026600a40cd902f01ca052c09c804d01ce1b6c0c181af02ca34cc9d489e718ae369c0908205012a09fa061c53903ca325498586ab0abe0082014c7ab0296030c0a986d3040205fc09980e5005205840d18e9719e2279c0fa826398ae039c0ebcc9517e6048409bcd5102b900a63d581330052030c0bf82010296054c369812d825a04460a486210ffa279c62b826d0f71030e3d5804d01ce052c06180b71b4e0d4c015810d024205743b8816081871eac02680e7005204cc072814b02f2052431080c302c226f46a48a3081871eac0998029029218840bc814b009a039c36d826f03ae369c3dc8d2b035500a63d5814b0222054c099826300520d9c0908c4702ba030c09b89cb025a068a131c7ab0222054c099814b04c6068c4e5826d83ae092c1104263815e052c0a986d3040205fc0998273028a114c1df85630b221ee44e68c1d0ffa06d416b8263011a09b2088c7ab01ca052c02680e7026604440b081bb0503060c0b2427f82f253040a4412d866629bc13f8144823306cc1a485b302310446096811104f509fe229806105c206b213ec44f071506b68ac86ab03ca0232055c453077e15a42b18b97219e12c40558074805721a4199841914de0514229860b219e15a427e807509921aac89a82e9084a108c0d6802a8287050c8ac827d04d7114c22586a304d509f61b386ab0ad21d9c03a854d070a3e3a0a1c36703620e3c05f81670ad237440a1412d88320ccc5378367028a114c86784fd025a15a213dc33314de051422983bf1b4e063a13cc28115c509ce199805d071e1e6c9ab93ac816f169c89c8c8700c205141c681e710d20b645ce828d25de455c05b876700961a9c2b08bdf27aa431a137c04d066629bc0a2806108a6433c5468965044e134415f8099226a0eba061c5a706d602541b38c3501861592136c33314de4d540a28a8d20e60efc61a83850b06391a088c04d06660442135c07522ad092e1a485ad0ae1032e228824b04c61d9a04ac5a706ce15942b1836b153e02548ed823b0306268c1b180ca84c70efc7c640df81be491a130c3cb2101097e46e84e68013215432285a707fe161ca89800905964bfa11ac3b9046908e680d90a0804f08e4760802684bb14bc1a24055a10a25044a488a30a22015212cce131fb1093e1b59150832f0b947a5413d8c720ee440040e181c2188c0cb813c849b1f540ff413d827a17b47988120848f0d549fd82f884871954890424188e2386211fcdaf21fd08f60cd90230219045e526803903e60a6c35d400f8b4e158c2298c351f62045c321800f12060f343af871d04c649f211bc831080908d631a8800819f261445183bb0ffd003e00780ce8467003c11a404f801e013a117c00f0579089e00783f08447003c93b4221801e09ba010c00f0041086e00783a8842f003c1554215801e145a104c00f0479081e007834c840b003c9664203801e348a100c00f0bc107fe00793aa83fb003cab841fb801e0c2a0fcc00f29cd07de007955c83d7003c9f941e3801e523a0f0c00f2589076e00782f683af003c12f41d5801e47420e9c00f25f90726007935e838f003c55541bf801e0bca0c8c00f032106f600792c0836b003c8d841af801e48320bfc00f02fd05e600781788357003c93c41a9801e48da0d2c00f2495068e007926e8337003c9324155801e055209cc00f0271061e007904a82eb003c51740eb801e03aa0b2c00f16ed02be00780ae815b003c0564161801e2bfa051c00f014505760078acc82a7003c5be414b801e2dba0a4c00f16c904ce0078b848243003c59d410d801e2d2a07cc00f0735039e0078ae681cb003c58a40938126162205cc2f90a960392018c8690de200c42a78b0c80631bc42dd803124fe00fc6d782270f4e00ae16a8008801f1f3c00780e710be00943e6802a814f0d240d780b9023500ae00780f902422d9c5bf8175135a04cc3e781bd042e2b3c5bc810d15d21b8419887b9139a0fbc0158b0126ea3d2419980a7017e073c0ef88ff028a01d459e826b08de2d3485482788057)) (q (ReplayFast.packedGroup 6 0x5242b686df0d5e0f9c08c815d039600e4747878b1e7e014407f405b82c21b7c099805b021a16643dc89cf139a249c60e8bb119823d5409e8ff30106394444e806d11a6242c042405b82c21b7c099805b13ce351c62b8e5104fe1ee4060836b0b22162202dc16f026501163d5809f02a605a409086df0266039400086af05ea46240738045004e40bc0cd805b1a7a0194034405b858a1b7c4e68c1d1eaa332c11a8c6f00da23dc02d40659a7a0f540e5405b93aa315c334904701e9009e0998027021a01a431787b9139a30741f786031001009e8c480e7024204cc0b5913300b6279c62b8d3d04fe009c0e5405b873a1ffc637873300ca0522022c7ab00024624073809f02a605a409086df02660394022902f0336016c03487b9139a30740b7405b82a61b7c099818302ca080c7f9835913ce052462b824f026d01163d5809f02a605a409086df02660004022810d00d21ee44e68c1d1982016c1ce816f9fe60a0202dc0e5026604f4199815302ea319c1d790d3041a060c0b28a9b0e461c8468f814900b6186c09f814517e20da411d838506c644a2022d18902421b7c0c1816502d60e741e391331fe6011496f858682d70ccc63383af11e203040f481fb198608ba042c0850386095413880512709027e000800d044e1eac0b4813302d600043d5800d02c2068c02c81210dce4e747bf8063017e0e4c2b481310896046c04f8c59139a09a469e81d901cd05ae0008169001a1b9c9ce8f7f00c602fc1c985690896046c1068dd118b2435caa741699b5200020afc74f0ffd016e44b891d00b502d60029189016a21442544143815a50b42a84141815a1542098c5912106072a08dc131014a147c11d93f129ae0634a034117913a2384273407990aa01e207fc4e70ec103a622990e3089602fc2af807500c6077c8d782eb083a106c7ae40c7a19e1a9435590eb1db615a42b180750ece0b9c17484d1018d03562b485650d462f5a063c17b1f1d02ee00b80af066609cc0a283bf09a615a405e814100e902e68c486e710a6044c01d93e50421029e2c880a7039501667bf90e30dce4e7403180bf1ba246240a183930ad20bb42b2844b069204c404e80a5131a160c02c400d8dce4e740068443018d02563b1819f1d1901e619983cb10060b7c70b405b930a1ffa010c5a722d23ec40108562807f1f540bf403182d600c201dc76306661e2435f90d5031a4cdc8494029931a0162000c0790f56052c01d812101720574014800102a61b4c01f81911aa227545df87d5034900fe0a58205024204342ce81530da600fc0b0877105ae039a01fc803258e1e2201dc7ab017201e40868029000200ec0ae805b205e054c0a586d30b3a06443dc89d5177e36c42dd8c9508a2039c01f87d503fe07846ff89c480b721540ae859d02a6052c36985bb012a05840668c9508a2039c01f805b03ea247c4908fab177e239422a94430aee12cc399861b0a8e071c40b40798f5602e40ae800102a6052c369803b005202ec0908079032235444ea8bbf0c8a052c2d3858708aa1f540f04079824216940a9814b0da61f5442a81210c8a169c632858702b6030412284552836064c0f08061134a01e46858eeb01cd02ee01d85af22720b8422890ea817300043d5815302961b4c01d8091032202e40868057024216643dc89cd17622fcc29c81c881730004014803b00ae16cc32280bd18ca45842c3846d086e4bdc154808d03b902460438090812b2154139814500c20b82048c5bf017a0d240d9811b0552010a01dc7ab012200a400080e502ba088404a902f0296054c36981510f72276444889d7112627544ac8db10292052c0a986d302ea005c05c80e7192a00ec09040b982ea007c8688a5903c6271204ac3e70296054c36981510f72275c44989cd07de2ec44ea8bbf1b6205240ba8017012a04840fc807d0172058412c87d503fe059413b900124061c8416340b98296200c3ea81e903fe076a04ac149002e02e40b09477012a043205cc149002e1e2464a80c1125605cc086405580aa127204acc9502e5024600081510052005c3d581750296054c0a486d3012240bc02b81210b3e1ee44ea89d71b622564449803b849a00ea048c00117e6015c046802e80af02f42e18f24805f0d2417d400180521eac0a580e50122035402680e70db602546d380010392074c48f8bbf00ad00060ae8121007216940a586db0cc640bc3ea81650efe005c05c810d040a0614399874b0e9200044a989f1032a25f481a4001802e04340a5820502ba04842d286db0faa2f641f786b903562f6c0f481ef0c360304000831b085a0be4243854b0a5602ec01740958f56013401480d50122369c29c809503a503563d58091205e00a43ea816501ca052c0ba80170462052402680e70db603a40ae81f70442081c4ea89cd13ae27643348bbf17620fbc68588931122373c6d381210072035481d82a7053e05dc1d18e7d240a057a074c7ab009a039c0a480910462052c01480171b4e04842cf8d3d139a0fbc81d80e9021902463d5814b00520244148816106a6057402680e71b4e04843b880c5816e0432048c3e70f56052c01487d502ca03943bf80170292369c09086d90b3e013407380ff02ba00e408b816103ea02440b4891f05fe03141d888fb12aa05ba0b4c0390b3e1b643348959177e0894166853122fa) (ReplayFast.packedGroup 6 0x12c0494011a3120dfc19983c1110a41fc8e080171856434c0ef90fd252a099c210836f02fa0042018c0f706fe1b9c9ce8f7f00c602fc6e88885231200a41ae829d00de04bc943402f800a0004373804d1efe4e740788fbb00c602fc176401d8b4e44e429d401780c2282a009c3ad02bd00263ee8000800b004c3d58153000a0074370918901cd001600087d90f5600c40868033000a002400b8013032200bc3dc80570b320482018c033000200c4027402f939a307462b87ab02c2001400b801302a640bc0c880f3026607ac14b87910ffe1e1407a400980261eac0a9800500022fcc29c83d5249a00bc02b8009029208743ec812100be17b4150401d802638b464a805d04f1004e00087d9000a00040208013003a01043d58133000a04e40a580570242012408682050b321db429c81ea809301040188000803b0074020c7ab009a001400480e7006601040a586e7273a015c0a1404182921b6c02b804f0242043413f8d2b207500ce01b80008027004c373939d017a3dfc7dd822a80271b9c3538013033100c62d980bd22c200cc22992b6805f06dc92683bf043900761b38c4680270f4ca114005948e0006000831d000a004c1d380410111004e5f980010026001616b8001003a0b5c0028001063a1eac02480bd21e2092c02b80bd0f12200c018802f01b2114c06a84f5087a1b0c109807f091100160008005002600040028bf301120c74020c1e5261632549ab8b9d017e010403a84ed01f10176369910c8063051402e9172800b000401880050039014e1ff8072800b00c40028001063a02f4043804300a2092c17790f103ce1eac024821b029645cc0298135044e016e03f876f04c9014e05d845322e501460d9909c80634624028803100020aa40294051a6ae438c1c78005192a0142018d18900022fcc01880538f560112018c005015e00c49ab827321c6014622981ac80634d5c13e90e2800b00c400080050f560126073832702c101160b0832902b900168c4800480630004018831d000a01140248539074d0126002800100620c7402280ad0dce4e740a1831d0dce1a9c9ce83a71be2100c13a823f024e083c0a680dd03020ba416e945d022901163798dee80630014000831d14de3dfc0a2401d8f56006e073833102b9005e817832302c100160028001009a004e3d58009a05e0cb4073400580021eac002815d06620022002c7ab000200140b0832700130134073400586a61eac043804d024205242cf80df249a06d48718007035609ec2298975031e24f45fa400180021eac0ba80e5000a007400b8009021a004c0c8815102a60f9c33187d502ca36a40908599003605848c480e7012205740668039000e00c44618105020e051c02280491242351c4729035034e237445183b10e760aec0f883b680933e4c4a28116808b143c316873908ba14cc0244031819a2ec41f78bbd06063e4c03590351f2226c40f688a310f6048c45080a902d9006e1308078802700743d58009021a000400288190ec6006c0908599006208c408986e7289207a422a803b030e248447285730c360f6c40b8c4b0906004c8ad403b8ec64ec41aa83d906121262018c11301720834205401b9032006c286823080371bc43b1803b02c2021c094815d019a005c0a494771fca044a004c001003a001400d819102a219145d580088037001400e80010ec6006c11880951d1a044c3739189055e399a00dc001003a006c205401d80020074002817f027200341138058803b00140bf813902f200c400040058f5603940ba8001008a005c028810d02d204842cc801d02a61b7c3dc89cd13ae27645d883ef11262244002816100d6014c81781870446337466c80d32312039c1628fbd03e23f541b988a31492225c2f78fd680a70f9c0028161024216640a986df0f72275c4498d0b139a0fbc5d889d51b62005c8c480e70faa05940298663012205745de80cd206a00e41d8850f03f6041c451814704bd014e0a98175029207e4a3b861d1e2e189c12c87231cfa014a00ec7ab00a204340b481210b32011400081130dce07a400e840b030e248c4ec8d3d00ab312c073401d8ec65124373810d0242166400b91891872039c69e89cd07de08244288247003901463d5806501ce05a4090805102a61b7c000804500b61ee44ec8891139a2ec4072800502c2005c02a902f04460b1466c83fb0182319402781f680ab04840a986df00b61ee44eb8893139a2ec44ea89591b6215b400b81750d5e0024125814903f2057412c807d0072038412e805480cb4624000405b8b22072c2cf8149042e31941ff80770066112c97b81e704ae304a028c0010f5601140b480050242044c37381e9131a01448c480e71a7a27345d881870172071c62c824280a31d8ca2486e70396167c06d8c65029101163d580e5000204cc04f815302d2048436f804502c2068c02d8051021a1664a2d405182421b7c099805113ce351c62b8e511aa209fc3dc80c102ba164410b8bf322d21624021830480a3048436f880118de3fcc3ff861b0292059439980511aa21ee40ae859107fe085c05e807721e6161c229825b23d901466658f55046a04944a8889d11c222e43ff873311a231bc09089d5139a275c4ec8c570cd225645d88d0b1122020c72881e922be039c02181ed00a240bc16280f522ba0dcc79f40518182))) (q (q (ReplayFast.packedGroup 6 0x23c00b801301c5005e0018001000a03240c88e768027000c19a80c31ed236ea007c0050002001c085808b0e7a003406494e313d6224c008800f0142035c29e94bd06b2025c07181830026043c160400f801e000408f400f801e11442dd90eb22720b82007c0050002022c085873d001a32540018001000a001c02b808f01c6114406b80c90322433c87580ef012e27244f589ed1126224400787ef003d00360018007000201c43ea8003000a000400b80b30036022c00680a10daa042c39e817f05ae038c0fa80232abe025a011c0030002003404580a100360b5c046939d0216000400380050496007404780d70c4217c402340178006003416b808d002b0ccc17d400d800600040038071001a000c64a8451018d00360018005000e0004045810b0e7a05fc06b800d0c42008a006c005000e000400680b301ae022c085873d00ae023c06580970432040470489c8801b000c057827301560512002c003000202c2001c00100061b9c6d48f7f273a001403180170192009400e8edb012e00343b181130fb22144a248171007602cc8799139026215a4047938305fa186c1ed400d8002000c373939d004a007404b800d002e03246d480a1000a042c09c862f004e02cc65589e70ade0054879808e804f000c373939d004a3b6c00e80171efe018c0028da90ad2112c726820d2afa0202006c0030dce4e740128edb1efe018c0028da9001a15a422593550235009600180b50049003600187dd0019009600b80030dce4e747bf8da92312050200bc00100063dfc373939d00c600146d4918900b2438c07180431ba241fc05380b90166042c00b8091003a3b6c0d8808f012e15a40b383d1089604bc0b840178002000c6d486e7000a3dfc8718dd10172042c83f80b3273a018c8c48043014e038c02c817922e6023c00b8097013a03341e88565156605c40ac839d0fba0cea00bc0031b521b9c0028f7f21c6374405c907f23124e74031898d06ba00a473c830f0465000e000811f0005003e000821901ae023c0808d528007000401287dd000205c4085808b0006005c06481391a66279c6a38d430022009c04b80010192006c085804d01c606e401585a7001e2a7c3af4003800205c400d810b011601346d380e30142005c0648139074a000c04b846120461db44f3814f039a351c29c81b8800700040858003002e032402680e30e6605c400d802b0b4e007403081e7173a003c0ab82850e3a47b4016400f803a079c5ce86ab00c2169c6d3801b153e003c2b082f1050a1aa438e802d843e161a015c0070002035c027862123d6023a00bc0011b4e006c085808b002e025c01680011b4e028402680e3012200ac0478771016500b60008007012e18bc05080d70be2062200bc00102e2006c13780b7049602cc06b8179002e023a013c001009a369c07187cb0141006e00081830049005e000804d01c60c9404581f507ce042c3bf83b505fe33c448f8d470ea21d4c33489e71fb6369c03680a1122e1b7401a4013805a45a2008c0010049002600080d0800f028c000c0010da21eac00381530dc20152003c7ab000e00046d4804d02421b94073400780021eac131814a800b02fc8ac400180021f643d58133000a001c0e58011008a004c09c802f03d61ee40a989cd183a3fcc004816480271eac0028011008a05840038da90242072c099815d02ea00046ec80e70072004c0a9817f0f7227544e689d712b230746858067047200240b28d1f0e461c840cb88a3113a250444b8989210a052400d80cd021a005c31d401b824205740738039020e051c0fd4013800237643ee803080231eac0038da9024200140e5813302ba00048c480370012039c00d81650072004481781390f7227544e68669183a004c53488e7004e054c0fe872328fa34c2013c01102721eac003800902ca00148c4801b03961ee44e68c1d000200dc099902f002629a445989d71a1627543348da90242057407380390dce3dfc9ce8fbb00c604fc05f876105e207dc0e7801d045204341f5902280231eac00280072312006c0048001006e36a4099802706660f0400881551efe3a02003c7ab026600140ae814b000e40bc197804902a600cc0b081eb13962a2c2d281ba8067001c02480eb0f56054c002815d205e0cbc09c814b02660004004816500660104025805d021a42cc610926280bb0014000801d0b4e0e1c0f382f100ba02341ad86a480bb00741c381e705e2169c54f806108ea0f7c32d824100e9012e64a833524a2048400e95630219012601980050f560574003902f065e04e40a58133001205940d780411b4e04846a885a512ce27544e6810d177e307435a87fd08aa186c52940418f5604cc002822102921ee4610950c800f1eac0a58133000a05740008dd901ce001c0aa817f0056369c05b816102421dc408640078f5600140008dd90036039c0a5813302ba01041008033009205840fa800902ca06a40ea899f134e2efc31a8633135203f449189d513d2033c00381bd11ce0c0c38d81c101f60892024c7ab0266010410080050002376400d812d006501063d580050002376400d80e7029604cc019804102c207d400481af03aa044431780c4808300cc3d580050002376400d8133005604443ee81ae802f00041bf800507fe00742d383c300c2079c1ef82f10c5201d47b3820b1ec6) (ReplayFast.packedGroup 4 0x2cc0858171007e035c0c185f10c420e24518400d800e001400080030012003c0b8800d002603ac08580c9074a0ddc0c1800b01c60284371803f0a72023c01c832b002e24d44988469183a34c481181e9012e007401085a702b643ac2b0923f153e04ec942910e8027002c007800d0086002400183330016014400a805301da09ac063400f800600040b880af001a003c06480050002001c06b800d014214f408581830be21884009814f1cd9004e0008183001600ac071400f800609cc004814500c20ccc005915908a6433c0078073226a063c1d784f50131003e004806100b500366d4800880174624004c0070002000c0388001000e000c007800d00121f740b1400983ca2fcc64a86ab00161f5400380030002002400284530142023c394872b001e02cc00681910116042c0ce873d0ffe279c4f28d431fba249c04b802106ce158409591d906e205c403d8dec801700040f286ab087e312c3688c95014200340078bf30112023c06b810f0faa000c0008005000e003406481a10a7a1ca4395800f01660644045810b033a1cf43ff89e713d627b44ab88931122127c00582951aee4e542fc8018801f000c003800100e21f5400180070002003c0b887dd00e1003e00380050002022c085873d001a03241bb83a529c627b4448800f0a72)) (q (ReplayFast.packedGroup 2 0x3405983b5001203240848377058a274c081906f126a24cc49882491a8e249c60e906d19b233146f68ccb077a03040f4811d0136553c01e842d00ea0292004c001021605c400680b3001e060c00080090006002c0718da90122023c0e583d1012e007403081e721d6455c2b080e8801f000c0038001001a) (ReplayFast.packedGroup 0 0x443ee87d500060014003800102e2002c071803f0216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  intro h54 h58 h59 h90 h106 h114 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3234 u59 59) u61 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,Z3906,Z928,Z928⟩,Z1616,Z2358⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3322,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z3985,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,Z2467⟩,⟨⟨Z549,Z3514,Z549,Z549⟩,⟨(R (R Z1345 u25 25) u59 59),Z4076,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u7 Z1962 7),(R u114 Z2687 114)⟩,⟨⟨(R u71 Z720 71),Z3735,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1509,Z4165,Z1509,Z1509⟩,Z2203,(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3268,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,Z3928,Z973,Z973⟩,Z1634,Z2385⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4005,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1826,Z2487⟩,⟨⟨Z596,Z3578,Z596,Z596⟩,⟨Z1381,Z4096,Z1381,Z1381⟩,(R u71 Z1999 71),(R u54 Z2756 54)⟩,⟨⟨Z758,Z3787,Z758,Z758⟩,Z1536,Z2241,(R Z2907 u118 118)⟩⟩,⟨⟨⟨Z189,Z3284,Z189,Z189⟩,⟨Z1000,Z3945,Z1000,Z1000⟩,(R (R Z1718 u42 42) u50 50),Z2412⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨Z1176,Z4023,Z1176,Z1176⟩,Z1860,Z2627⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1409,Z4124,Z1409,Z1409⟩,Z2034,Z2813⟩,⟨⟨(R u1 Z798 1),Z3831,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1561,(R u106 Z2263 106),Z3098⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3306,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z3967,Z1041,Z1041⟩,Z1754,Z2434⟩,⟨⟨Z510,Z3472,Z510,Z510⟩,⟨Z1213,Z4043,Z1213,Z1213⟩,(R u6 Z1909 6),Z2665⟩,⟨⟨(R u70 Z676 70),Z3663,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1442,Z4143,Z1442,Z1442⟩,(R u106 Z2161 106),Z2836⟩,⟨⟨(R u90 Z882 90),Z3880,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1584,(R u125 Z2305 125),(R u125 Z3155 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 Z3239 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3912,Z935,Z935⟩,Z1621,(R u106 Z2362 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z3989,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1797,Z2473⟩,⟨⟨Z553,Z3522,Z553,Z553⟩,⟨Z1353,Z4081,Z1353,Z1353⟩,(R u7 Z1971 7),Z2691⟩,⟨⟨(R u71 Z727 71),Z3754,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1513 90),(R (R Z2219 u105 105) u123 123),Z2866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3272,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z3932,Z977,Z977⟩,Z1638,Z2390⟩,⟨⟨Z422,Z3386,Z422,Z422⟩,⟨(R u71 Z1148 71),Z4009,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z607,Z3593,Z607,Z607⟩,⟨Z1385,Z4100,Z1385,Z1385⟩,(R u71 Z2004 71),(R u54 Z2767 54)⟩,⟨⟨Z769,Z3803,Z769,Z769⟩,Z1540,(R u106 Z2251 106),(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3294,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z3951,Z1004,Z1004⟩,(R u114 Z1725 114),Z2416⟩,⟨⟨Z480,Z3436,Z480,Z480⟩,⟨Z1186,Z4028,Z1186,Z1186⟩,Z1879,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u90 Z1413 90),Z4129,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2043,Z2818⟩,⟨⟨(R u65 Z824 65),Z3849,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1566,Z2267,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3310,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z3971,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1768,Z2445⟩,⟨⟨Z519,Z3489,Z519,Z519⟩,⟨(R u90 Z1312 90),Z4047,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u6 Z1920 6),(R u114 Z2675 114)⟩,⟨⟨Z686,Z3686,Z686,Z686⟩,⟨(R (R Z1454 u25 25) u61 61),Z4153,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2840⟩,⟨⟨Z898,Z3884,Z898,Z898⟩,Z1593,(R u125 Z2322 125),(R u58 (R u54 Z3175 54) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 Z3252 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3916,Z945,Z945⟩,Z1625,Z2369⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3339,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z3995,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1805,Z2477⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,⟨(R Z1369 u89 89),Z4086,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨Z735,Z3759,Z735,Z735⟩,(R u90 Z1520 90),Z2223,Z2878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3276,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z3936,Z984,Z984⟩,(R u1 Z1647 1),Z2395⟩,⟨⟨(R u106 Z451 106),Z3403,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1155 71),Z4013,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1842,Z2601⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨Z1395,Z4105,Z1395,Z1395⟩,Z2016,(R u54 (R Z2779 u50 50) 54)⟩,⟨⟨Z781,Z3823,Z781,Z781⟩,Z1545,Z2255,(R u58 Z3064 58)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3298,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z3955,Z1022,Z1022⟩,(R u114 (R u106 Z1733 106) 114),Z2421⟩,⟨⟨Z490,Z3443,Z490,Z490⟩,⟨Z1194,Z4033,Z1194,Z1194⟩,Z1884,Z2647⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u90 Z1417 90),Z4134,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2059,Z2823⟩,⟨⟨Z846,Z3860,Z846,Z846⟩,Z1571,Z2276,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3314,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1065 6),Z3975,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1774,Z2459⟩,⟨⟨Z526,Z3500,Z526,Z526⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4067,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,(R u54 (R u6 Z1925 6) 54),Z2679⟩,⟨⟨(R u7 Z695 7),Z3696,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,Z2188,Z2845⟩,⟨⟨Z903,Z3896,Z903,Z903⟩,Z1604,Z2332,(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3264,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3922,Z951,Z951⟩,Z1629,Z2379⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z3999,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1822,Z2483⟩,⟨⟨Z578,Z3572,Z578,Z578⟩,⟨(R Z1373 u123 123),Z4090,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),Z2716⟩,⟨⟨Z749,Z3763,Z749,Z749⟩,(R u90 Z1526 90),Z2231,Z2902⟩⟩,⟨⟨⟨Z161,Z3280,Z161,Z161⟩,⟨Z992,Z3941,Z992,Z992⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨(R u90 Z459 90),Z3417,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1168,Z4018,Z1168,Z1168⟩,Z1850,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3618,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1405 90),Z4110,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2023,Z2809⟩,⟨⟨Z789,Z3827,Z789,Z789⟩,Z1550,Z2259,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3302,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,Z1748,Z2430⟩,⟨⟨Z503,Z3463,Z503,Z503⟩,⟨Z1204,Z4038,Z1204,Z1204⟩,(R Z1901 u69 69),Z2655⟩,⟨⟨(R u70 Z668 70),Z3656,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1421,Z4138,Z1421,Z1421⟩,Z2063,Z2832⟩,⟨⟨(R u114 Z875 114),Z3864,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1579,(R (R Z2297 u41 41) u61 61),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3318,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z3979,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,Z2463⟩,⟨⟨Z534,Z3508,Z534,Z534⟩,⟨Z1330,Z4072,Z1330,Z1330⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u7 Z706 7),Z3721,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1496,Z4161,Z1496,Z1496⟩,(R (R Z2194 u41 41) u59 59),Z2856⟩,⟨⟨Z916,Z3902,Z916,Z916⟩,Z1611,Z2345,(R (R Z3210 u118 118) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3235 u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z3909,Z929,Z929⟩,Z1617,Z2359⟩,⟨⟨Z315,Z3323,Z315,Z315⟩,⟨(R u70 Z1089 70),Z3986,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,Z2468⟩,⟨⟨Z550,Z3515,Z550,Z550⟩,⟨(R (R Z1346 u25 25) u59 59),Z4077,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u7 Z1965 7),(R u114 Z2688 114)⟩,⟨⟨(R u71 Z721 71),Z3737,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1510,Z4166,Z1510,Z1510⟩,Z2205,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3269,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z974,Z3929,Z974,Z974⟩,Z1635,Z2386⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4006,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1827,(R u114 Z2583 114)⟩,⟨⟨Z599,Z3579,Z599,Z599⟩,⟨Z1382,Z4097,Z1382,Z1382⟩,(R u71 Z2000 71),(R u54 Z2757 54)⟩,⟨⟨Z760,Z3789,Z760,Z760⟩,Z1537,Z2242,(R Z2908 u118 118)⟩⟩,⟨⟨⟨Z190,Z3291,Z190,Z190⟩,⟨Z1001,Z3946,Z1001,Z1001⟩,(R u106 Z1721 106),Z2413⟩,⟨⟨Z475,Z3432,Z475,Z475⟩,⟨Z1178,Z4024,Z1178,Z1178⟩,Z1866,Z2630⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1410,Z4126,Z1410,Z1410⟩,Z2035,Z2814⟩,⟨⟨(R u1 Z804 1),Z3843,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,(R u106 Z2264 106),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3307,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z3968,Z1043,Z1043⟩,Z1758,Z2435⟩,⟨⟨Z512,Z3479,Z512,Z512⟩,⟨(R u90 Z1306 90),Z4044,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u6 Z1912 6),Z2666⟩,⟨⟨(R u70 Z677 70),Z3670,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4144,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2837⟩,⟨⟨(R u114 Z884 114),Z3881,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1585,(R u125 Z2312 125),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 Z3240 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3913,Z937,Z937⟩,Z1622,(R u106 Z2366 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z3990,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,Z2474⟩,⟨⟨Z554,Z3524,Z554,Z554⟩,⟨Z1354,Z4082,Z1354,Z1354⟩,(R u7 Z1973 7),Z2692⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u90 Z1514 90),(R (R Z2220 u105 105) u123 123),Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3273,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z3933,Z978,Z978⟩,Z1639,Z2392⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3388,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u71 Z1150 71),Z4010,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1836,(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z609,Z3602,Z609,Z609⟩,⟨Z1392,Z4101,Z1392,Z1392⟩,Z2005,(R u54 Z2768 54)⟩,⟨⟨Z772,Z3810,Z772,Z772⟩,Z1541,(R u106 Z2252 106),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3295,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1011,Z3952,Z1011,Z1011⟩,(R u114 (R u106 Z1727 106) 114),Z2418⟩,⟨⟨Z481,Z3437,Z481,Z481⟩,⟨Z1187,Z4029,Z1187,Z1187⟩,Z1880,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u90 Z1414 90),Z4130,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2045,Z2819⟩,⟨⟨(R u65 Z830 65),Z3854,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1567,Z2268,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3311,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1057,Z3972,Z1057,Z1057⟩,Z1770,Z2451⟩,⟨⟨Z521,Z3491,Z521,Z521⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4063,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,(R u54 (R u6 Z1921 6) 54),(R u114 Z2676 114)⟩,⟨⟨(R u7 Z688 7),Z3689,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u125 Z1458 125),Z4154,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R u106 Z2169 106) u122 122),Z2841⟩,⟨⟨Z899,Z3885,Z899,Z899⟩,Z1595,(R Z2324 u105 105),(R u58 (R u54 Z3176 54) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 Z3253 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3919,Z947,Z947⟩,Z1626,Z2371⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3341,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z3996,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1806,Z2478⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨(R (R Z1370 u89 89) u123 123),Z4087,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1978 7),(R u54 Z2703 54)⟩,⟨⟨Z739,Z3760,Z739,Z739⟩,Z1522,Z2228,Z2884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3277,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z3937,Z986,Z986⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨(R u90 Z453 90),Z3412,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1156 71),Z4014,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1847,Z2613⟩,⟨⟨Z618,Z3615,Z618,Z618⟩,⟨(R u90 Z1402 90),Z4107,(R u90 Z1402 90),(R u90 Z1402 90)⟩,Z2017,Z2806⟩,⟨⟨Z784,Z3824,Z784,Z784⟩,Z1546,Z2256,(R u58 Z3065 58)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3299,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z3956,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u114 (R u106 Z1736 106) 114),Z2425⟩,⟨⟨Z493,Z3446,Z493,Z493⟩,⟨Z1196,Z4034,Z1196,Z1196⟩,Z1890,Z2652⟩,⟨⟨(R u70 Z661 70),Z3652,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1418,Z4135,Z1418,Z1418⟩,Z2060,Z2824⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3861,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1572,Z2278,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3315,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3976,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1775,Z2460⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,⟨(R (R u90 Z1321 90) u122 122),Z4068,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u7 Z697 7),Z3716,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1483,Z4158,Z1483,Z1483⟩,(R (R Z2191 u41 41) u59 59),Z2849⟩,⟨⟨Z905,Z3899,Z905,Z905⟩,Z1607,Z2333,(R u125 Z3188 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3265,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z3923,Z957,Z957⟩,Z1630,Z2382⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4000,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1823,Z2484⟩,⟨⟨Z579,Z3574,Z579,Z579⟩,⟨(R (R Z1374 u89 89) u123 123),Z4092,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1993 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z751,Z3764,Z751,Z751⟩,Z1531,Z2232,Z2903⟩⟩,⟨⟨⟨Z162,Z3281,Z162,Z162⟩,⟨Z993,Z3942,Z993,Z993⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨(R u106 Z460 106),Z3422,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1170,Z4019,Z1170,Z1170⟩,Z1851,(R Z2619 u59 59)⟩,⟨⟨(R Z630 u69 69),Z3619,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1406,Z4111,Z1406,Z1406⟩,Z2025,Z2810⟩,⟨⟨Z790,Z3828,Z790,Z790⟩,Z1552,(R u106 Z2260 106),Z3095⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3303,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z3962,Z1034,Z1034⟩,Z1749,Z2431⟩,⟨⟨Z504,Z3467,Z504,Z504⟩,⟨Z1207,Z4039,Z1207,Z1207⟩,(R Z1902 u69 69),Z2656⟩,⟨⟨(R u70 Z670 70),Z3658,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1426,Z4139,Z1426,Z1426⟩,(R u106 Z2154 106),Z2833⟩,⟨⟨(R u90 Z876 90),Z3866,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1581,(R (R Z2299 u41 41) u61 61),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3319,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3980,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1783,Z2464⟩,⟨⟨Z536,Z3509,Z536,Z536⟩,⟨Z1339,Z4073,Z1339,Z1339⟩,(R u70 Z1949 70),(R u114 Z2684 114)⟩,⟨⟨Z709,Z3722,Z709,Z709⟩,⟨Z1497,Z4162,Z1497,Z1497⟩,(R Z2195 u59 59),Z2857⟩,⟨⟨Z921,Z3903,Z921,Z921⟩,Z1612,(R Z2355 u42 42),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3236 u59 59),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z3910,Z931,Z931⟩,Z1618,(R u106 Z2360 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3324,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,Z2469⟩,⟨⟨Z551,Z3517,Z551,Z551⟩,⟨(R Z1347 u59 59),Z4078,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1967 7),(R u114 Z2689 114)⟩,⟨⟨(R u71 Z723 71),Z3739,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1511,Z4167,Z1511,Z1511⟩,Z2214,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3270,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z975,Z3930,Z975,Z975⟩,Z1636,Z2388⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3384,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),Z4007,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1828,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1383,Z4098,Z1383,Z1383⟩,(R u71 Z2002 71),(R u54 Z2761 54)⟩,⟨⟨Z761,Z3791,Z761,Z761⟩,Z1538,Z2243,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3292,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z3949,Z1002,Z1002⟩,(R u114 Z1722 114),Z2414⟩,⟨⟨Z477,Z3433,Z477,Z477⟩,⟨Z1181,Z4026,Z1181,Z1181⟩,Z1869,Z2639⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1411,Z4127,Z1411,Z1411⟩,Z2039,Z2815⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3847,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1563,(R u106 Z2265 106),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3308,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z3969,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,Z2439⟩,⟨⟨Z513,Z3486,Z513,Z513⟩,⟨(R u90 Z1307 90),Z4045,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u54 (R u6 Z1915 6) 54),Z2667⟩,⟨⟨(R u70 Z679 70),Z3680,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4145,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2838⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3882,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1586,(R u125 Z2316 125),(R u58 (R u54 Z3169 54) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3241 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3914,Z939,Z939⟩,Z1623,(R u106 Z2367 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1105 u118 118),Z3991,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1799,Z2475⟩,⟨⟨Z563,Z3539,Z563,Z563⟩,⟨Z1356,Z4084,Z1356,Z1356⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u71 Z730 71),Z3757,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u90 Z1518 90),(R Z2221 u123 123),(R u54 Z2874 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3274,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z979,Z3934,Z979,Z979⟩,Z1640,Z2393⟩,⟨⟨Z448,Z3390,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4011,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1837,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨Z610,Z3610,Z610,Z610⟩,⟨Z1393,Z4103,Z1393,Z1393⟩,Z2011,(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨Z775,Z3816,Z775,Z775⟩,Z1543,(R u106 Z2253 106),(R u58 (R (R (R Z2972 u26 26) u42 42) u50 50) 58)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3296,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1013,Z3953,Z1013,Z1013⟩,(R u106 Z1730 106),Z2419⟩,⟨⟨Z484,Z3439,Z484,Z484⟩,⟨Z1191,Z4030,Z1191,Z1191⟩,Z1881,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u90 Z1415 90),Z4131,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2051,Z2820⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3858,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1569,Z2269,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3312,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3973,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1772,Z2456⟩,⟨⟨Z522,Z3495,Z522,Z522⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4064,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,(R u6 Z1923 6),(R u114 Z2677 114)⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u125 Z1470 125),Z4155,(R u125 Z1470 125),(R u125 Z1470 125)⟩,Z2170,Z2843⟩,⟨⟨Z900,Z3886,Z900,Z900⟩,Z1597,Z2329,(R u58 Z3177 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3257,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,Z3920,Z949,Z949⟩,Z1627,(R u106 Z2372 106)⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R u7 Z1120 7),Z3997,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1820,Z2479⟩,⟨⟨Z576,Z3548,Z576,Z576⟩,⟨(R (R Z1371 u89 89) u123 123),Z4088,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1979,(R u54 Z2704 54)⟩,⟨⟨Z745,Z3761,Z745,Z745⟩,Z1523,Z2229,Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3278,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z3938,Z990,Z990⟩,(R (R Z1661 u41 41) u49 49),Z2398⟩,⟨⟨(R u106 Z454 106),Z3413,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1158,Z4015,Z1158,Z1158⟩,Z1848,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z619,Z3616,Z619,Z619⟩,⟨(R u90 Z1403 90),Z4108,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2019,Z2807⟩,⟨⟨Z786,Z3825,Z786,Z786⟩,Z1547,Z2257,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3300,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z3959,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1746,Z2427⟩,⟨⟨Z495,Z3460,Z495,Z495⟩,⟨Z1198,Z4035,Z1198,Z1198⟩,Z1895,Z2653⟩,⟨⟨(R u70 Z664 70),Z3653,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1419,Z4136,Z1419,Z1419⟩,Z2061,Z2830⟩,⟨⟨Z872,Z3862,Z872,Z872⟩,Z1573,Z2285,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3316,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z3977,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1777,Z2461⟩,⟨⟨Z532,Z3503,Z532,Z532⟩,⟨Z1322,Z4069,Z1322,Z1322⟩,(R u70 Z1940 70),Z2681⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1484,Z4159,Z1484,Z1484⟩,(R Z2192 u41 41),Z2850⟩,⟨⟨Z907,Z3900,Z907,Z907⟩,Z1609,Z2339,(R u125 Z3194 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3266,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z958,Z3924,Z958,Z958⟩,Z1631,Z2383⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3376,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u7 Z1130 7),Z4003,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1824,Z2485⟩,⟨⟨Z580,Z3575,Z580,Z580⟩,⟨Z1375,Z4093,Z1375,Z1375⟩,(R u71 Z1994 71),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z752,Z3784,Z752,Z752⟩,Z1534,Z2233,Z2904⟩⟩,⟨⟨⟨Z187,Z3282,Z187,Z187⟩,⟨Z995,Z3943,Z995,Z995⟩,(R (R Z1687 u105 105) u113 113),Z2409⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3424,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨Z1172,Z4020,Z1172,Z1172⟩,Z1852,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3620,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1407,Z4112,Z1407,Z1407⟩,Z2028,Z2811⟩,⟨⟨Z792,Z3829,Z792,Z792⟩,Z1553,(R u106 Z2261 106),Z3096⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3304,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3963,Z1035,Z1035⟩,Z1751,Z2432⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,⟨Z1210,Z4040,Z1210,Z1210⟩,(R Z1903 u69 69),Z2657⟩,⟨⟨(R u70 Z673 70),Z3660,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1428,Z4141,Z1428,Z1428⟩,(R u106 Z2156 106),Z2834⟩,⟨⟨(R u114 Z878 114),Z3868,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1582,(R (R Z2301 u41 41) u61 61),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3320,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3981,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1784,Z2465⟩,⟨⟨Z537,Z3510,Z537,Z537⟩,⟨(R Z1343 u25 25),Z4074,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R Z1952 u118 118),(R u114 Z2685 114)⟩,⟨⟨(R u71 Z714 71),Z3724,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1506 u26 26),Z4163,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R Z2196 u41 41) u59 59),Z2858⟩,⟨⟨Z924,Z3904,Z924,Z924⟩,Z1613,(R u106 Z2356 106),(R (R Z3232 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3237 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z3911,Z933,Z933⟩,Z1619,(R u106 Z2361 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1796,Z2470⟩,⟨⟨Z552,Z3519,Z552,Z552⟩,⟨(R (R Z1348 u25 25) u59 59),Z4080,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u7 Z1968 7),Z2690⟩,⟨⟨(R u71 Z726 71),Z3742,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u90 Z1512 90),(R (R Z2217 u105 105) u123 123),Z2865⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3271,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z976,Z3931,Z976,Z976⟩,Z1637,Z2389⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4008,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1831,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1384,Z4099,Z1384,Z1384⟩,(R u71 Z2003 71),(R u54 Z2762 54)⟩,⟨⟨Z763,Z3792,Z763,Z763⟩,Z1539,(R u106 Z2250 106),Z2910⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3293,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z3950,Z1003,Z1003⟩,(R u106 Z1724 106),Z2415⟩,⟨⟨Z478,Z3434,Z478,Z478⟩,⟨Z1184,Z4027,Z1184,Z1184⟩,(R Z1875 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z644 6),Z3637,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u90 Z1412 90),Z4128,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2042,Z2817⟩,⟨⟨(R u65 Z821 65),Z3848,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1565,Z2266,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3309,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z3970,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,Z2444⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,⟨(R u90 Z1309 90),Z4046,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u6 Z1918 6),(R u114 Z2674 114)⟩,⟨⟨Z682,Z3683,Z682,Z682⟩,⟨(R (R Z1453 u25 25) u61 61),Z4146,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2839⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3883,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1587,(R u125 Z2318 125),(R u58 Z3171 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3915,Z942,Z942⟩,Z1624,(R u106 Z2368 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3337,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3992,Z1110,Z1110⟩,Z1804,Z2476⟩,⟨⟨Z565,Z3543,Z565,Z565⟩,⟨Z1365,Z4085,Z1365,Z1365⟩,(R u7 Z1976 7),Z2698⟩,⟨⟨(R u71 Z732 71),Z3758,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u90 Z1519 90),(R (R Z2222 u105 105) u123 123),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3275,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z3935,Z981,Z981⟩,(R u1 Z1644 1),Z2394⟩,⟨⟨(R u90 Z450 90),Z3401,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1153 71),Z4012,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1840,Z2594⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨Z1394,Z4104,Z1394,Z1394⟩,Z2013,(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨Z777,Z3817,Z777,Z777⟩,Z1544,Z2254,Z3052⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3297,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1019,Z3954,Z1019,Z1019⟩,(R u114 Z1731 114),Z2420⟩,⟨⟨Z487,Z3441,Z487,Z487⟩,⟨Z1193,Z4031,Z1193,Z1193⟩,Z1883,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3647,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u90 Z1416 90),Z4132,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2054,Z2821⟩,⟨⟨Z845,Z3859,Z845,Z845⟩,Z1570,Z2274,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3313,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z3974,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,Z2458⟩,⟨⟨Z525,Z3498,Z525,Z525⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4065,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,(R u54 (R u6 Z1924 6) 54),Z2678⟩,⟨⟨(R u7 Z694 7),Z3694,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1475 u89 89),Z4156,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2177,Z2844⟩,⟨⟨Z902,Z3895,Z902,Z902⟩,Z1601,Z2331,(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3262 u123 123),Z35,Z35⟩,⟨Z950,Z3921,Z950,Z950⟩,Z1628,(R u106 Z2374 106)⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z3998,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1821,Z2482⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,⟨(R (R Z1372 u89 89) u123 123),Z4089,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1988 71),(R u54 Z2710 54)⟩,⟨⟨Z746,Z3762,Z746,Z746⟩,(R u90 Z1525 90),Z2230,Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3279,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z991,Z3940,Z991,Z991⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3415,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨Z1163,Z4017,Z1163,Z1163⟩,Z1849,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3617,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u90 Z1404 90),Z4109,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2022,Z2808⟩,⟨⟨Z787,Z3826,Z787,Z787⟩,Z1549,Z2258,(R u58 Z3068 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3301,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z3960,Z1031,Z1031⟩,Z1747,Z2429⟩,⟨⟨Z500,Z3462,Z500,Z500⟩,⟨Z1202,Z4036,Z1202,Z1202⟩,(R Z1900 u69 69),Z2654⟩,⟨⟨(R u70 Z667 70),Z3654,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1420,Z4137,Z1420,Z1420⟩,Z2062,Z2831⟩,⟨⟨(R u90 Z873 90),Z3863,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1578,Z2291,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3317,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3978,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1778,Z2462⟩,⟨⟨Z533,Z3505,Z533,Z533⟩,⟨Z1328,Z4071,Z1328,Z1328⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1485,Z4160,Z1485,Z1485⟩,(R (R Z2193 u41 41) u59 59),Z2855⟩,⟨⟨Z913,Z3901,Z913,Z913⟩,Z1610,Z2343,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3267,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z972,Z3927,Z972,Z972⟩,Z1632,Z2384⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1132,Z4004,Z1132,Z1132⟩,Z1825,Z2486⟩,⟨⟨Z590,Z3577,Z590,Z590⟩,⟨Z1380,Z4094,Z1380,Z1380⟩,(R u71 Z1997 71),(R u54 Z2755 54)⟩,⟨⟨Z755,Z3786,Z755,Z755⟩,Z1535,Z2240,(R Z2906 u118 118)⟩⟩,⟨⟨⟨Z188,Z3283,Z188,Z188⟩,⟨Z998,Z3944,Z998,Z998⟩,Z1693,Z2410⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3425,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨Z1174,Z4022,Z1174,Z1174⟩,Z1857,Z2626⟩,⟨⟨Z633,Z3625,Z633,Z633⟩,⟨Z1408,Z4123,Z1408,Z1408⟩,Z2033,Z2812⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1555,(R u106 Z2262 106),Z3097⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3305,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3964,Z1037,Z1037⟩,Z1752,Z2433⟩,⟨⟨Z507,Z3470,Z507,Z507⟩,⟨Z1212,Z4042,Z1212,Z1212⟩,Z1905,Z2664⟩,⟨⟨(R u70 Z674 70),Z3661,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1431,Z4142,Z1431,Z1431⟩,(R u106 Z2158 106),Z2835⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3875,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1583,(R (R Z2302 u41 41) u61 61),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3321,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1084,Z3982,Z1084,Z1084⟩,Z1786,Z2466⟩,⟨⟨Z548,Z3512,Z548,Z548⟩,⟨(R (R Z1344 u25 25) u59 59),Z4075,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1958,(R u114 Z2686 114)⟩,⟨⟨(R u71 Z717 71),Z3733,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u90 Z1508 90),Z4164,(R u90 Z1508 90),(R u90 Z1508 90)⟩,Z2201,Z2859⟩,⟨⟨Z926,Z3905,Z926,Z926⟩,Z1614,Z2357,(R (R Z3233 u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
