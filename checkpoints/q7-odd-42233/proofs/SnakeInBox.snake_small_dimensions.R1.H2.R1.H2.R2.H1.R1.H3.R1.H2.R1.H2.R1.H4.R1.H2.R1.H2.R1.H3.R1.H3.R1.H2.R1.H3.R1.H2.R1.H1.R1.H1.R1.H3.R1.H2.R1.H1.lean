import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2476951 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (lf 16040452263) (lf 16040845519) (lf 139104396091621)) (node (node (lf 1187857) (lf 327687) (lf 1187857) (lf 1187857)) (lf 4094058523) (lf 15101272277) (lf 1666396739890462770)) (node (node (lf 85837127663781805736280084) (lf 12214255656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1153027620231151776) (lf 9298167940976408625308) (lf 9482770506747171700928)) (node (node (lf 10846928735012546469894) (lf 128657491050586) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 128107132035269) (lf 130307766132901) (lf 3424567))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (lf 1080961229026328720) (lf 132506252353741) (lf 69826572574767)) (node (node (lf 84672462880915) (lf 16644104312) (lf 84672462880915) (lf 84672462880915)) (lf 4094074909) (lf 52232909840411) (lf 1925339)) (node (node (lf 6375858207) (lf 119858847760436) (lf 6375858207) (lf 6375858207)) (lf 46734143692867) (lf 140202833862863) (lf 3547567)) (node (node (lf 7181017131) (lf 131957099724906) (lf 7181017131) (lf 7181017131)) (lf 120410282221763) (lf 15973531814) (lf 3211591))) (node (node (node (lf 79174032212100) (lf 3359103) (lf 79174032212100) (lf 79174032212100)) (lf 103366241058964) (lf 12544182333624451366932) (lf 17114718383)) (node (node (lf 954848892909928580) (lf 14228267092) (lf 954848892909928580) (lf 954848892909928580)) (lf 1135012671898681500) (lf 51133398294605) (lf 69826975227967)) (node (node (lf 87045020344130017658339344) (lf 136351656640566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125907840344261) (lf 12986944728738332016672) (lf 3227927)) (node (lf 4094042157) (lf 7315497029) (lf 59930564976683) (lf 3342673))) (node (node (node (lf 253969) (lf 12214902838) (lf 253969) (lf 253969)) (lf 8120623145) (lf 14899937430) (lf 132507057856689)) (node (node (lf 6107160603) (lf 17046839422) (lf 6107160603) (lf 6107160603)) (lf 140200686117047) (lf 123709890977949) (lf 141304358969569)) (node (node (lf 29139809902627) (lf 125357748158536) (lf 29139809902627) (lf 29139809902627)) (lf 13893165251) (lf 9445746397715736690848) (lf 3408169)) (node (lf 1433647) (lf 5436465223) (lf 68726792478797) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 26941189365801) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 663569) (lf 12214255623) (lf 663569) (lf 663569)) (lf 4228210715) (lf 16711950553) (lf 2039929)) (node (node (lf 14832345243) (lf 14630469672) (lf 14832345243) (lf 14832345243)) (lf 1597507) (lf 53332690034719) (lf 9482761497348356702400)) (node (node (lf 12282290339) (lf 139652607492186) (lf 12282290339) (lf 12282290339)) (lf 8560262138234951729288) (lf 129757943210148) (lf 3391803))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (lf 3557187619) (lf 8855446076609906966672) (lf 13503584176538449985582)) (node (node (lf 46731190509587) (lf 1187864) (lf 46731190509587) (lf 46731190509587)) (lf 68723839311925) (lf 12765570287955624935450) (lf 208915598770236)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 46734412161093) (lf 14967070879) (lf 3195149)) (node (node (lf 96218878664867) (lf 136355548954736) (lf 96218878664867) (lf 96218878664867)) (lf 1053955576194228418) (lf 16712081641) (lf 3408201))) (node (node (node (lf 630801) (lf 3473791) (lf 630801) (lf 630801)) (lf 12752183462) (lf 121510599237781) (lf 62129856716849)) (node (node (lf 10256632915856606773254) (lf 15033573472) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4362592311) (lf 68725718605853) (lf 1720444884563640382)) (node (node (lf 864779649745649808) (lf 116561118134336) (lf 864779649745649808) (lf 864779649745649808)) (lf 8412634141899923931268) (lf 141302345490653) (lf 3277083)) (node (lf 90673421238059478307651620) (lf 13758980293) (lf 13355938164705535475754) (lf 3473749))) (node (node (node (lf 647199) (lf 14630469637) (lf 647199) (lf 647199)) (lf 8120705077) (lf 1777753) (lf 9445818464107210014928)) (node (node (lf 120407194837147) (lf 12885426200) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833759) (lf 123709890928845) (lf 141304358772929)) (node (node (lf 55528357437477) (lf 138551887888456) (lf 55528357437477) (lf 55528357437477)) (lf 44535120437257) (lf 6778806307) (lf 3162411)) (node (lf 4228243499) (lf 7449731147) (lf 68727060930637) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 62128917192781) (lf 9298240007368016167084)) (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 1414164371881672730) (lf 136903762026697) (lf 17181909224)) (node (node (lf 12684861589) (lf 16107044904) (lf 12684861589) (lf 12684861589)) (lf 5033746499) (lf 69825364451359) (lf 3219847)) (node (node (lf 2751782921) (lf 136354475212896) (lf 2751782921) (lf 2751782921)) (lf 58829979623499) (lf 16040927431) (lf 3350935))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 1482805) (lf 5704933395) (lf 16175194319)) (node (node (lf 46732801187861) (lf 12080783412) (lf 46732801187861) (lf 46732801187861)) (lf 106115557138605) (lf 14832853195) (lf 17249050861)) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (lf 97926681079912863791333380) (lf 1843297) (lf 3326221)) (node (node (lf 95669055742114) (lf 139654620758136) (lf 95669055742114) (lf 95669055742114)) (lf 5436448843) (lf 132506789388489) (lf 3162443))) (node (node (node (lf 9887797121271134814212) (lf 1187973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4362526773) (lf 120960776315028) (lf 13577312605488510795824)) (node (node (lf 12282224791) (lf 15704662122) (lf 12282224791) (lf 12282224791)) (lf 69823350956063) (lf 68725987057741) (lf 14093884494345342271550)) (node (node (lf 2885984291) (lf 128655746220096) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 123709890961617) (lf 3211553)) (node (lf 15906218155) (lf 14832771277) (lf 1941613) (lf 3359067))) (node (node (node (lf 1695889) (lf 16107044869) (lf 1695889) (lf 1695889)) (lf 4362412057) (lf 66526426865737) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 15033171992) (lf 1286173) (lf 1286173)) (lf 1144019320927797406) (lf 139103322218653) (lf 141304224686305)) (node (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (lf 12101460469257547055112) (lf 59930162520133) (lf 3522861)) (node (lf 11879702699) (lf 14027448519) (lf 110016382146554406048989228) (lf 3424613)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (lf 132503030849709) (lf 132505178595533) (lf 69826572574827)) (node (node (lf 1812127763) (lf 15301640199) (lf 1812127763) (lf 1812127763)) (lf 4362575917) (lf 52233044189211) (lf 2072811)) (node (node (lf 4228128799) (lf 100067638165556) (lf 4228128799) (lf 4228128799)) (lf 13624713411) (lf 123710025195679) (lf 3416479)) (node (node (lf 10920688686960707141640) (lf 131956697071716) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12175328513094859710530) (lf 15973810374) (lf 3195205))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (lf 12617949348) (lf 48933972369429) (lf 17114718443)) (node (node (lf 117108525670547) (lf 12886089792) (lf 117108525670547) (lf 117108525670547)) (lf 139101174472861) (lf 53332555817045) (lf 139104127525053)) (node (node (lf 53328528793625) (lf 123157516910646) (lf 53328528793625) (lf 53328528793625)) (lf 117111747289283) (lf 53332689952801) (lf 3260687)) (node (lf 3288703019) (lf 5436448837) (lf 1925227) (lf 3342667))) (node (node (node (lf 1417373) (lf 1089576) (lf 1417373) (lf 1417373)) (lf 4362526761) (lf 14967054487) (lf 132507192107217)) (node (node (lf 84628054144109948558278664) (lf 16644186232) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 69823216672815) (lf 105180088500219139439820828) (lf 1153061708313116862)) (node (node (lf 11476967587) (lf 139650862661696) (lf 11476967587) (lf 11476967587)) (lf 13893181639) (lf 9445746397716005191888) (lf 3457315)) (node (lf 12684992677) (lf 15906611405) (lf 62129722712109) (lf 3277149))) (node (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 11511308769138040963096) (lf 53332287234073) (lf 974899)) (node (node (lf 6241361947) (lf 16643981336) (lf 6241361947) (lf 6241361947)) (lf 141300197744829) (lf 8265136760400524181660) (lf 141303956250817)) (node (node (lf 1026919682631049348) (lf 138552693194836) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 119310502125765) (lf 1603336999258325028) (lf 3309873)) (node (lf 11745452199) (lf 14966972619) (lf 132507057873069) (lf 3391851))))) (node (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (lf 16040583343) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 139273) (lf 1105960) (lf 139273) (lf 139273)) (lf 4093992987) (lf 14564368585) (lf 8523817079)) (node (node (lf 10805813403) (lf 12885426216) (lf 10805813403) (lf 10805813403)) (lf 9445602264933595480224) (lf 1826911) (lf 9482770506747171569856)) (node (node (lf 10846928735012479320070) (lf 131956025983066) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 128107668906181) (lf 128108474179749) (lf 3473719))) (node (node (node (lf 565253) (lf 3375481) (lf 565253) (lf 565253)) (lf 1080969475564880016) (lf 132506252353737) (lf 69826438324303)) (node (node (lf 1220629) (lf 16912449543) (lf 1220629) (lf 1220629)) (lf 8389107765) (lf 50033349713947) (lf 139654890078426)) (node (node (lf 10805829787) (lf 123157382692916) (lf 10805829787) (lf 10805829787)) (lf 55530236715075) (lf 140202833862815) (lf 3383707)) (node (node (lf 7181033515) (lf 136355146301546) (lf 7181033515) (lf 7181033515)) (lf 120410416439491) (lf 16175145189) (lf 3227975))) (node (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (lf 1499191) (lf 12544200348022960848916) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 14630469649) (lf 1237015) (lf 1237015)) (lf 1135012671898615964) (lf 68725718605909) (lf 69826975096895)) (node (node (lf 123705863954589) (lf 138550679928886) (lf 123705863954589) (lf 123705863954589)) (lf 125908377215173) (lf 12986944727638820388896) (lf 3424537)) (node (lf 7315267629) (lf 7315628109) (lf 61030076801099) (lf 3375445))) (node (node (node (lf 385041) (lf 12885426181) (lf 385041) (lf 385041)) (lf 8120623129) (lf 14497136790) (lf 132507057660081)) (node (node (lf 6107127827) (lf 327704) (lf 6107127827) (lf 6107127827)) (lf 140200686117039) (lf 121510733455565) (lf 141304358969537)) (node (node (lf 55528088969251) (lf 128656283091016) (lf 55528088969251) (lf 55528088969251)) (lf 1630403) (lf 9445746396616225063072) (lf 3424553)) (node (lf 3288719403) (lf 6376005711) (lf 68726792478765) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 62128917192783) (lf 139104127590605)) (node (node (lf 1187977) (lf 12214919222) (lf 1187977) (lf 1187977)) (lf 3422904347) (lf 16711885001) (lf 206716307161176)) (node (node (lf 10805813397) (lf 15033172008) (lf 10805813397) (lf 10805813397)) (lf 4765294659) (lf 69825498701903) (lf 3162371)) (node (node (lf 12282355879) (lf 125359358771296) (lf 12282355879) (lf 12282355879)) (lf 8560262142083443769480) (lf 127558718357668) (lf 3440955))) (node (node (node (lf 1613957) (lf 3473785) (lf 1613957) (lf 1613957)) (lf 450611) (lf 8855446076609772716176) (lf 16175194347)) (node (node (lf 46732801122323) (lf 327697) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311901) (lf 12765561280206010400794) (lf 208915598639164)) (node (node (lf 10671579287) (lf 136351522422836) (lf 10671579287) (lf 10671579287)) (lf 55530505183301) (lf 17114587343) (lf 3244301)) (node (node (lf 129204361732267) (lf 138554572243056) (lf 129204361732267) (lf 129204361732267)) (lf 1053962173398221003) (lf 16175145161) (lf 3424585))) (node (node (node (lf 368669) (lf 3506559) (lf 368669) (lf 368669)) (lf 12752183446) (lf 119311307415701) (lf 1657386792662171728)) (node (node (lf 100615985488019) (lf 15301640209) (lf 100615985488019) (lf 100615985488019)) (lf 8523358271) (lf 53332555767885) (lf 1720444884563509310)) (node (node (lf 1008894837821505680) (lf 119859653066816) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8412670170696942895236) (lf 123710025212065) (lf 3490077)) (node (lf 11879686315) (lf 14832738507) (lf 13355938164705535279146) (lf 3490133))) (node (node (node (lf 9961593105864873607174) (lf 14630821978) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557105689) (lf 53332287332425) (lf 9445818464107210014896)) (node (node (lf 120407060603027) (lf 13422362648) (lf 120407060603027) (lf 120407060603027)) (lf 1144019871287656622) (lf 139103322218709) (lf 141304224751857)) (node (node (lf 55528894308389) (lf 139651399532616) (lf 55528894308389) (lf 55528894308389)) (lf 12101460473106039095364) (lf 7181459523) (lf 3195179)) (node (lf 7449468971) (lf 7449731143) (lf 68727060930605) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (lf 62126769446953) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 1204243) (lf 14630469639) (lf 1204243) (lf 1204243)) (lf 1414163271698956314) (lf 136904298930377) (lf 17181909208)) (node (node (lf 14832345237) (lf 16643981352) (lf 14832345237) (lf 14832345237)) (lf 5570650179) (lf 12913153249393756454942) (lf 3227907)) (node (node (lf 3288670245) (lf 138553498501216) (lf 3288670245) (lf 3288670245)) (lf 58829979639883) (lf 16040927399) (lf 3522881))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (lf 33538661834773) (lf 6107586627) (lf 16175194287)) (node (node (lf 83417800140907063963435012) (lf 12214255633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115557138589) (lf 14967070875) (lf 17249050845)) (node (node (lf 14966841503) (lf 109963377180726) (lf 14966841503) (lf 14966841503)) (lf 97926681115943859833552900) (lf 53332690051161) (lf 3162383)) (node (node (lf 128654538801323) (lf 139654889193596) (lf 128654538801323) (lf 128654538801323)) (lf 5167996997) (lf 136904835899593) (lf 3195211))) (node (node (node (lf 1286289) (lf 196613) (lf 1286289) (lf 1286289)) (lf 3691421737) (lf 118761551593620) (lf 1657386792661942320)) (node (node (lf 819742003734659206) (lf 16107044881) (lf 819742003734659206) (lf 819742003734659206)) (lf 8523341879) (lf 68725987057693) (lf 17249067247)) (node (node (lf 6644129827) (lf 131954281152576) (lf 6644129827) (lf 6644129827)) (lf 1468216364241534982) (lf 141302345474265) (lf 3277089)) (node (lf 11879686309) (lf 15906513101) (lf 62129722712165) (lf 3391835))) (node (node (node (lf 1302663) (lf 16643981317) (lf 1302663) (lf 1302663)) (lf 8120705065) (lf 48933972287513) (lf 9445818463007429755056)) (node (node (lf 2214830107) (lf 15301640216) (lf 2214830107) (lf 2214830107)) (lf 1581121) (lf 139103053717709) (lf 141304224686273)) (node (node (lf 125906229502117) (lf 128657088397396) (lf 125906229502117) (lf 125906229502117)) (lf 12101460473106039095304) (lf 59930162520101) (lf 3522863)) (node (lf 11879702695) (lf 14966989007) (lf 110016824881924623227781164) (lf 3457381)))) (node (node (node (node (lf 873787397950718084) (lf 3424627) (lf 873787397950718084) (lf 873787397950718084)) (lf 132504104607919) (lf 123709085573321) (lf 62129856929871)) (node (node (lf 10134659219) (lf 15704342535) (lf 10134659219) (lf 10134659219)) (lf 4362575901) (lf 51133398278171) (lf 2072795)) (node (node (lf 6375612447) (lf 105565196386356) (lf 6375612447) (lf 6375612447)) (lf 13624729795) (lf 15101321423) (lf 3449251)) (node (node (lf 1400875) (lf 136354743648356) (lf 1400875) (lf 1400875)) (lf 12175328519692063694914) (lf 15973810342) (lf 3227973))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (lf 12617949332) (lf 46734814781461) (lf 16040943823)) (node (node (lf 117110136283283) (lf 13422362641) (lf 117110136283283) (lf 117110136283283)) (lf 139100905971885) (lf 53332555817037) (lf 1153060608667254972)) (node (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 125907840311491) (lf 12986944728738600517712) (lf 3293455)) (node (lf 3020251173) (lf 6241787981) (lf 61030211084363) (lf 3457357))) (node (node (node (lf 1679517) (lf 12080021509) (lf 1679517) (lf 1679517)) (lf 4362526745) (lf 14564253847) (lf 132507192107185)) (node (node (lf 1269787) (lf 16912449553) (lf 1269787) (lf 1269787)) (lf 69823216672799) (lf 123709890978005) (lf 141304359002361)) (node (node (lf 11476983971) (lf 116561655005256) (lf 11476983971) (lf 11476983971)) (lf 13893181639) (lf 8302034753247350751392) (lf 3227941)) (node (lf 15906218149) (lf 8707854109071898132676) (lf 68726792478821) (lf 3277151))) (node (node (node (lf 1695903) (lf 1187975) (lf 1695903) (lf 1695903)) (lf 4228358187) (lf 66526963769369) (lf 811091)) (node (node (lf 2214830101) (lf 16912449560) (lf 2214830101) (lf 2214830101)) (lf 106115557105825) (lf 9298167940976811344028) (lf 141303956119745)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 128106595147973) (lf 13134568224772871192612) (lf 3391797)) (node (lf 12819226795) (lf 16040714443) (lf 139104127639781) (lf 3441003))))) (node (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (lf 8781505959783715651750) (lf 1712209) (lf 132507057823917)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 4228276267) (lf 16711885013) (lf 8121147447)) (node (node (lf 10537361557) (lf 13422362664) (lf 10537361557) (lf 10537361557)) (lf 1153027620231053472) (lf 53332690034767) (lf 9482770506746634698944)) (node (node (lf 100617059360931) (lf 136354072559706) (lf 100617059360931) (lf 100617059360931)) (lf 7969930299079227113608) (lf 130307497435301) (lf 3178809))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (lf 1080969475564863632) (lf 8265082710607389065360) (lf 69826438324271)) (node (node (lf 15944596496403) (lf 17046683655) (lf 15944596496403) (lf 15944596496403)) (lf 8389107757) (lf 12765570287955625001034) (lf 2072701)) (node (node (lf 10805829783) (lf 125356405981236) (lf 10805829783) (lf 10805829783)) (lf 46734412128323) (lf 14967070927) (lf 3227913)) (node (node (lf 7181000739) (lf 138554169589866) (lf 7181000739) (lf 7181000739)) (lf 129206509461699) (lf 16712016101) (lf 3342663))) (node (node (node (lf 237585) (lf 3408255) (lf 237585) (lf 237585)) (lf 93696104730988573316399126) (lf 12544200349672429617172) (lf 1974385)) (node (node (lf 30238650327059) (lf 14630920282) (lf 30238650327059) (lf 30238650327059)) (lf 1135011022027194524) (lf 51133398294557) (lf 69826438225983)) (node (node (lf 123708011454623) (lf 139650191573046) (lf 123708011454623) (lf 123708011454623)) (lf 125908377247941) (lf 123710025212121) (lf 3162395)) (node (lf 7315234853) (lf 100344827939109294114947140) (lf 61030076801067) (lf 3391829))) (node (node (node (lf 647185) (lf 13422362629) (lf 647185) (lf 647185)) (lf 4362510377) (lf 122060287819926) (lf 141303419314385)) (node (node (lf 10404368998033204142098) (lf 12080021528) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117023) (lf 139103053766869) (lf 141304358904033)) (node (node (lf 55528894275619) (lf 131954818023496) (lf 55528894275619) (lf 55528894275619)) (lf 1695943) (lf 7181475939) (lf 3506473)) (node (lf 4228259887) (lf 7449747535) (lf 68727060930661) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 53331750395977) (lf 139104127590573)) (node (node (lf 1319057) (lf 12885426183) (lf 1319057) (lf 1319057)) (lf 1414164371881738282) (lf 123709622493385) (lf 141303956185305)) (node (node (lf 12684894365) (lf 15301640232) (lf 12684894365) (lf 12684894365)) (lf 5033730115) (lf 69825498701855) (lf 3187075)) (node (node (lf 819750800901554310) (lf 128657893703776) (lf 819750800901554310) (lf 819750800901554310)) (lf 1663051) (lf 129757741613220) (lf 3506491))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (lf 417827) (lf 6107603027) (lf 132507192090799)) (node (node (lf 46731190542357) (lf 1187880) (lf 46731190542357) (lf 46731190542357)) (lf 68723570810925) (lf 12765570287405265141786) (lf 1711436585126035516)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 55531042054213) (lf 17114587295) (lf 3260685)) (node (node (lf 129204227498147) (lf 139654083887216) (lf 129204227498147) (lf 129204227498147)) (lf 1053962173263995074) (lf 16712016073) (lf 3457353))) (node (node (node (lf 630813) (lf 3539327) (lf 630813) (lf 630813)) (lf 12282282134) (lf 121510330671253) (lf 1657386792662171696)) (node (node (lf 10671546515) (lf 15302008932) (lf 10671546515) (lf 10671546515)) (lf 69823350956087) (lf 68725987057749) (lf 1720444884026638398)) (node (node (lf 1008911880453062800) (lf 123158187999296) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 8412670172895966150788) (lf 123710025179297) (lf 3522845)) (node (lf 11611234469) (lf 15906480331) (lf 13355938164155175485482) (lf 3178841))) (node (node (node (lf 1302673) (lf 15301640197) (lf 1302673) (lf 1302673)) (lf 8120606761) (lf 66526963769429) (lf 8892402629997261095088)) (node (node (lf 120407194820755) (lf 14227767320) (lf 120407194820755) (lf 120407194820755)) (lf 1144019871287656606) (lf 123709890928797) (lf 141304224751841)) (node (node (lf 88255274378863047984037892) (lf 119860995244116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 99135164195684672269221896) (lf 7181459491) (lf 3309867)) (node (lf 7449600047) (lf 7449862223) (lf 68726792429645) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 1335443) (lf 1335443)) (lf 91880723694654925561987088) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 1414164371210584090) (lf 1117015867454554312) (lf 16712007896)) (node (node (lf 14832607389) (lf 16912449576) (lf 14832607389) (lf 14832607389)) (lf 6644392003) (lf 12913288357382577569822) (lf 3326211)) (node (node (lf 26940786647049) (lf 139653010145376) (lf 26940786647049) (lf 26940786647049)) (lf 58829979607107) (lf 15637995687) (lf 3547567))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (lf 11363464594523139899412) (lf 6107586579) (lf 140203907735759)) (node (node (lf 83418980732527781374738436) (lf 12215001142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139101174472885) (lf 999920078253801626) (lf 17249050813)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 117111478853827) (lf 53332690051153) (lf 3211535)) (node (lf 128654538793122) (lf 6241755211) (lf 136905372803273) (lf 3244363))) (node (node (node (lf 1417361) (lf 1089560) (lf 1417361) (lf 1417361)) (lf 3691421721) (lf 120960574849172) (lf 1657386792527724592)) (node (node (lf 18143619751945) (lf 16107315312) (lf 18143619751945) (lf 18143619751945)) (lf 8523341871) (lf 68725718556749) (lf 17249067199)) (node (node (lf 87650737709102135901454371) (lf 136352327729216) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13490512067) (lf 123709890896033) (lf 3391779)) (node (lf 12685025453) (lf 14832738501) (lf 68727060930667) (lf 3440987))) (node (node (node (lf 1433735) (lf 16644087928) (lf 1433735) (lf 1433735)) (lf 8120705049) (lf 66526426865689) (lf 974947)) (node (node (lf 1946378261) (lf 15704342552) (lf 1946378261) (lf 1946378261)) (lf 11806208975238779502624) (lf 139103053717661) (lf 141304224555201)) (node (node (lf 810742502000967812) (lf 131955623329876) (lf 810742502000967812) (lf 810742502000967812)) (lf 12101460473106039078920) (lf 1603340847750594628) (lf 3178801)) (node (lf 12819243183) (lf 16040730831) (lf 132507057873125) (lf 3506533)))) (node (node (node (node (lf 73733) (lf 3473779) (lf 73733) (lf 73733)) (lf 132504104607917) (lf 132506252353743) (lf 62129856929839)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 8389140541) (lf 51133398212635) (lf 2089195)) (node (node (lf 4228112411) (lf 109963242962996) (lf 4228112411) (lf 4228112411)) (lf 111063963566275) (lf 17114603743) (lf 3482023)) (node (node (lf 3154485291) (lf 138553766936676) (lf 3154485291) (lf 3154485291)) (lf 113813212455107) (lf 15570878630) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 12148048020) (lf 12544200349672429731908) (lf 16040943791)) (node (node (lf 117110136348821) (lf 13422960712) (lf 117110136348821) (lf 117110136348821)) (lf 139100905971869) (lf 68725987057755) (lf 2089087)) (node (node (lf 53328528777241) (lf 128655075131446) (lf 53328528777241) (lf 53328528777241)) (lf 125908377182403) (lf 12986944728738600517664) (lf 3326223)) (node (lf 7315234859) (lf 7315529805) (lf 61030211084331) (lf 3178833))) (node (node (node (lf 1679533) (lf 12080685108) (lf 1679533) (lf 1679533)) (lf 8120705079) (lf 14966907031) (lf 132507192074417)) (node (node (lf 50029725442067) (lf 16912621692) (lf 50029725442067) (lf 50029725442067)) (lf 106115691372719) (lf 123709890977997) (lf 141304359002305)) (node (node (lf 93469629776035) (lf 119860189937736) (lf 93469629776035) (lf 93469629776035)) (lf 1646791) (lf 9445746397716005191840) (lf 3309861)) (node (lf 15906349229) (lf 1695823) (lf 59930565189709) (lf 3318163))) (node (node (node (lf 1695919) (lf 196615) (lf 1695919) (lf 1695919)) (lf 4228358171) (lf 66526426767385) (lf 811059)) (node (node (lf 4093911069) (lf 17046683672) (lf 4093911069) (lf 4093911069)) (lf 869299194305052832) (lf 9298167940976811278492) (lf 141303419248833)) (node (node (lf 30239321546787) (lf 123159932829786) (lf 30239321546787) (lf 30239321546787)) (lf 119311039013063) (lf 1603340847750348836) (lf 3424565)) (node (lf 16040452267) (lf 14966972615) (lf 130307900350669) (lf 3457387))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 4228276251) (lf 15101272265) (lf 8523800631)) (node (node (lf 12684861595) (lf 14227767336) (lf 12684861595) (lf 12684861595)) (lf 1153027620096835744) (lf 69825498701915) (lf 9482770504547611443392)) (node (node (lf 11745419427) (lf 138553095848026) (lf 11745419427) (lf 11745419427)) (lf 8560226109437932765320) (lf 129757943210180) (lf 3359035))) (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (lf 434227) (lf 8855378520966094717072) (lf 13503521126143666798638)) (node (node (lf 46730922074131) (lf 196625) (lf 46730922074131) (lf 46730922074131)) (lf 8389107741) (lf 12765570287955625000986) (lf 208915598770268)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 55531042021443) (lf 17114587355) (lf 3178765)) (node (node (lf 10994736874783114616866) (lf 139653681234026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 981897982156300482) (lf 15638241481) (lf 3375433))) (node (node (node (lf 368657) (lf 3441023) (lf 368657) (lf 368657)) (lf 105015642742935) (lf 121510599237829) (lf 62129856946257)) (node (node (lf 10256524826167014998022) (lf 15033171985) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1564735) (lf 68725718605901) (lf 1720444884563640414)) (node (node (lf 123708011454621) (lf 109964048269376) (lf 123708011454621) (lf 123708011454621)) (lf 7822338331541218279556) (lf 123710025212113) (lf 3195163)) (node (lf 7315365933) (lf 14027432139) (lf 13355938164705535475786) (lf 3424597))) (node (node (node (lf 385055) (lf 14227767301) (lf 385055) (lf 385055)) (lf 4362510361) (lf 14899789974) (lf 132506789224625)) (node (node (lf 87421711769747) (lf 12214255640) (lf 87421711769747) (lf 87421711769747)) (lf 140200551833775) (lf 121510733455517) (lf 141304358904001)) (node (node (lf 29140078370853) (lf 136352864600136) (lf 29140078370853) (lf 29140078370853)) (lf 1646665) (lf 6778806339) (lf 3522857)) (node (lf 7449485359) (lf 5302214727) (lf 62129722662957) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 62125695672361) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 1450129) (lf 13422362631) (lf 1450129) (lf 1450129)) (lf 1414164371881738266) (lf 136904298930389) (lf 140754200363224)) (node (node (lf 14832378013) (lf 15704342568) (lf 14832378013) (lf 14832378013)) (lf 6644342851) (lf 69825364451407) (lf 3195139)) (node (node (lf 3288670247) (lf 131956428636256) (lf 3288670247) (lf 3288670247)) (lf 58829040083011) (lf 1062977070777794724) (lf 3522875))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 417811) (lf 5704933443) (lf 17114734831)) (node (node (lf 46732801155093) (lf 12080021521) (lf 46732801155093) (lf 46732801155093)) (lf 68723570810909) (lf 14967087323) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (lf 55531042086981) (lf 9371954918371161129118) (lf 3293453)) (node (node (lf 129204361715875) (lf 138555109113976) (lf 129204361715875) (lf 129204361715875)) (lf 1679437) (lf 136905372803301) (lf 3490121))) (node (node (node (lf 630829) (lf 1187845) (lf 630829) (lf 630829)) (lf 104465886920854) (lf 120960776315076) (lf 13577312605488510795824)) (node (node (lf 12282159251) (lf 15704342545) (lf 12282159251) (lf 12282159251)) (lf 69823350956079) (lf 53332555767837) (lf 14093884494345342271550)) (node (node (lf 1335331) (lf 125357211287616) (lf 1335331) (lf 1335331)) (lf 8412670172896167501956) (lf 123710025113761) (lf 3178785)) (node (lf 12684992683) (lf 14027432133) (lf 1071986469458493610) (lf 3277145))) (node (node (node (lf 1433745) (lf 15704342533) (lf 1433745) (lf 1433745)) (lf 8120606745) (lf 53332287332377) (lf 9445818464107209818288)) (node (node (lf 86871888846994) (lf 14630469656) (lf 86871888846994) (lf 86871888846994)) (lf 1144019871287591070) (lf 139103322218701) (lf 141304224751809)) (node (node (lf 99517413499043) (lf 123159530176596) (lf 99517413499043) (lf 99517413499043)) (lf 12101424440460528091144) (lf 1876069) (lf 3457325)) (node (lf 91277957943850287122169894) (lf 14027448523) (lf 68726792429613) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 91882494582086001678942224) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 3422724115) (lf 15033171975) (lf 3422724115) (lf 3422724115)) (lf 1548349) (lf 1794139) (lf 2089213)) (node (node (lf 1302559) (lf 17046683688) (lf 1302559) (lf 1302559)) (lf 13356277955) (lf 15101321435) (lf 3350935)) (node (node (lf 2751766537) (lf 128658162139236) (lf 2751766537) (lf 2751766537)) (lf 12175256455500821782594) (lf 16040648871) (lf 3178821))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (lf 103915996881045) (lf 1744981) (lf 140203907735727)) (node (node (lf 99516339626131) (lf 12885426193) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472877) (lf 1810525) (lf 16980353213)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (lf 125907571876035) (lf 53332690018385) (lf 3244303)) (node (lf 1417261) (lf 7315497035) (lf 1117024664621449416) (lf 3260747))) (node (node (node (lf 1679505) (lf 327685) (lf 1679505) (lf 1679505)) (lf 8120623157) (lf 14967054535) (lf 141303419363565)) (node (node (lf 2214797333) (lf 16643981329) (lf 2214797333) (lf 2214797333)) (lf 8523341855) (lf 68725718556701) (lf 17114587327)) (node (node (lf 11208532131) (lf 138551351017536) (lf 11208532131) (lf 11208532131)) (lf 13490512067) (lf 141302345441489) (lf 3424547)) (node (lf 15906250925) (lf 15906480325) (lf 62129722712141) (lf 3490139))) (node (node (node (lf 1695879) (lf 17046683653) (lf 1695879) (lf 1695879)) (lf 8120508441) (lf 66526963769417) (lf 974931)) (node (node (lf 4093878299) (lf 16107044888) (lf 4093878299) (lf 4093878299)) (lf 106115691421857) (lf 9298167940976811344076) (lf 141303956250849)) (node (node (lf 1026915284114751620) (lf 136353669906516) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 114912455614661) (lf 1603340847750594596) (lf 3211569)) (node (lf 16040468655) (lf 13893198023) (lf 132507057873101) (lf 3359083)))) (node (node (node (node (lf 172037) (lf 3506547) (lf 172037) (lf 172037)) (lf 864788446912544912) (lf 123709085556937) (lf 69826572574799)) (node (node (lf 10403111059) (lf 16643981319) (lf 10403111059) (lf 10403111059)) (lf 4094074925) (lf 52232909905995) (lf 2089179)) (node (node (lf 6375596059) (lf 116560312827956) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 15101321375) (lf 3514795)) (node (node (lf 3020251171) (lf 139653278580836) (lf 3020251171) (lf 3020251171)) (lf 129206509478091) (lf 130857454583974) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 103366241058964) (lf 12544200349672429731860) (lf 17114718415)) (node (node (lf 810733704834072708) (lf 14227767313) (lf 810733704834072708) (lf 810733704834072708)) (lf 1135012671898681516) (lf 53332555816989) (lf 69826975227999)) (node (node (lf 53330676293657) (lf 131953610063926) (lf 53330676293657) (lf 53330676293657)) (lf 117111747322053) (lf 12986944728738600452128) (lf 3277077)) (node (lf 3288703013) (lf 6241755205) (lf 59930565173323) (lf 3211601))) (node (node (node (lf 918828892453732484) (lf 12214255621) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691323417) (lf 14899937478) (lf 141303419347177)) (node (node (lf 6107144219) (lf 17046683665) (lf 6107144219) (lf 6107144219)) (lf 106115691372703) (lf 139103322218715) (lf 141304358969585)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 13893165251) (lf 9445746397716005126304) (lf 3227943)) (node (lf 8707709976289488486564) (lf 5436465227) (lf 59930565189677) (lf 3342687))) (node (node (node (lf 927837191354318982) (lf 1105944) (lf 927837191354318982) (lf 927837191354318982)) (lf 4094058539) (lf 12691900403601361141784) (lf 679987)) (node (node (lf 4093878293) (lf 12080021544) (lf 4093878293) (lf 4093878293)) (lf 1153027620231151792) (lf 9298154428528259072156) (lf 9482770506747171700960)) (node (node (lf 30239724216359) (lf 125358956118106) (lf 30239724216359) (lf 30239724216359)) (lf 119311039013061) (lf 130307766132933) (lf 3473717)) (node (lf 12819226791) (lf 16040714439) (lf 130307900350637) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p2476951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152457b8ae893db023c046825d13da22e257bcaf3156b2ad445c4af580a6214406780c095e7023c04689ec95e30b2c3654ae980ae014c280851709fd1c7e56f871f10252ad613a88a88d731ae41814a499492209a3f9c2130c991fbe196843c8f271864363471b91522b3c23487930fe62ad43f788d911a215945678489119223742bb87f10e3620e435384cd15951fbe46885650fde23843418a7f94fe15da3f7c8d10aca023c04685770fde1c64412868b0d0a09d445a88b905c20bf255ac69715692b6624288d8956b23442348acf01461fcc4708565156a232434d88c515d2230456c87ef0e3220942428aef95062362576c1890b412bae0c4859c95d3159421684b90e392ad655a869b11892ad624080a308d223042168a1315691c7621f871d0f912b9e42087230fda15da56ccacf11a22b262b285768fe723442ed85d311ba23543f986eb0de62b1c46c4ab1859628723f9c7930ba223442ed88dd0ba62354048808f00ae014c4288ab10cde1aec34d84490b2213e406085450136119a3c9c8d10f26236456c85db11ba2b243c987f311b12b663c988d9159e2b643f9c26f11611c7638e87f30aed2b6614b88d10aca15dc3f8871b10722b64564c2b5158f09d445c4a1395720cb4509479381462b3c468856508d212242428ac7119223043c9857b0fe61c743e48441088a10b426688c50d3623723c9cac911a11c863908792959f2b3c572c8ad11722b8e13888a8959f2344567871915aa23644058ae50d221bec37188c911c22b8c37c88d495c7174c30c864b08262b8a572c8d1159e1c6456a88d9115a05ac458880b011e02343468307060a0ad446e85db0b522354572861911c20b8445a825f11512b960c9864c936f26dc3f84ae3891622f2570c4130c952b7e209865495ab2b544564add865615d256ccad911a12b6e37886ba95b3237456bc5db0d512b5613b88a8959f2b3c4544ad3885e10c44e34acf915a2b3c13b88d895a315942ee832f0ae92b3e3f788d10aca2b1c2ba8ac98ba2176c2e988dd15922352566c5a90dd61a42565c48511812ac6048808f0ba2174c5584ac98122023c37585a90ce52b1e2458485117a0cb44604ac58aca174c2ba470f90621c3a561c263115127264e4806a9567023c046826904ae2acc45c4ac18ba62ae2393c72700a126e64dc8826957f0a8c3554abd815e10fa55dc27711592ae61968574956f0a8c354470d942615d2385c70d0e152ad624388bc95672abc45a4ab18ce62352557c2e106090aa615486aa955b168c4664aab8aea2aa64dc87f0954f15d4508843c900b01ac313873b0fba2012552c1a1034a129c25280df01c60e541c889c695470b2c36647b1905e1ec2160c31907920d3215fc2c100b20afa50bc15704790ae615c8a1695430f4c1e78586953f18cc0c3859a94ef0d9453b4a9d81d212d254dc3d5068d2a661b18a990b32119c319863101a201fa54cc01906c616642ce863303192a5e244898a952b122c244895e95270f541a64a918c6619c2547c08d012223242448560951b12144bd4a8b8d2e1a6c4d88507130918de17186370db12a2615a823a950f0d6c2cc4a858c5e1662541c6830d152a0628d855894ff27443454a7d904a1a2a53dc84714f328dc34547ad90221eb253bc6310b3129d62e8858694e706241264a71941a2092537c6a714db281c4194a6b8d0e0b343654a69880a157a522c3e31489298e011801f14c51cf616986ca8e2f01ac38b873c94cf0a8c1474a6594820dd23e2c7c5106e1f8a531c4cd08892986301805e8ecf1c843b34a5f8bea19b252ec5a510d91d8e414876294b7281c3f64a599426279a367c50b0d9d295e1a18586947b181c51e4a5585c2092a529c9b70f8d29461ae8598949f1b1c526ca070fc1292e0ff807e94931c6c3f24a478b521a3a522c3e50d8d1dee41b877a9487145c2304a418f5228fe41b87ee947b182402f4a3b8b5a1a3a2dac5b50d1d11961ae846494730cfc2274a378e36209a3a2c82f0e8928d636583ed0d911cd603580e50e6a1d1e418874694670ad41804a31846e1632517c29d0d551836306805e945b2094515c837106928a62d28598944f122437d868e944b121434a4a23890a1a4a4f8c023003e27c2510c485143f169434a4a1d8a0e1b2a50dc4810a3a118250cc52908cd285e15b805e8f971c7c3e54a158dda1a4a509c44114231fcc40887c8941f1ea4506c8370f89282e1a184eb089d28264118a0790862102502c82710522032501c4bd0d551d7e410875e94031bbc34847878e461e1a4ffc6ef0d2527f61ae89ee93f712144fcc5a50d1d1ebe38f87ae93ef1be434849f580d60d4c4f9c7370f4720843d149f1885a11024f7c48308c527b615a830693d712244f4c5a90dee1a3a4f3c32d0af12796216868093c7121423049e18f6220bc3cb49df8b1616241eb860500bd27762c5858907ae0d1a4e9c3ff13a5276e32083ff00fd27662b285d30b91275e34186c893ab15942ed85c68fef210c3fb49d3840601fa4e8c7ef106e20924e7c8f1015e248a4dec9bd000d2736051843e93971c743f949c98e6a1ca602887118e221ca2385c70b000d271e00380510e1620bc39349c58d0e0b4c36449c386ba117a4e0c32d12bd26fe1d1831c937b01ac38788310e6926ee39a806a93731a9c4dbc71b107126d645a825b1171) (q (ReplayFast.packedGroup 6 0x2d210ac087042905b6010816c819300bc0644181806206020c1c03103050cce01983528663008c198403f80460cca00ec01d007d105e0448416882b022420a40b3803e02ca5a1c5b315f92a6e3778af2952702445a14a5f8b46297a015c02b153510ae0158a92869700ac1a54429812210aa212c0910849109e0488428844b024421340bf804e02fa060c027018108860478220843f023c10f4223811e088a0a4c08f044901060468148806b00d4020414d811a0532021c0350085052e046814a93a700ec4e940d3806e034a0c6c03903190d1e015834682f300a40bc434d80560d321a4c02b06910d3e015834e82ef00a40bb4175805205d25b1c08d16c527b61e489ec858300ac1604b8186ca16821fac66b07ea19ca3fec8110ff92dfe50387928efb20a43be47f9906e1fe22fcc4210abd17de2fb85f900bd2df61b284028e671ccc0354b7b8a421b625bcc37306ea0c2c19942af89a60abc35542db85b62dde28686ca8e5f01443ee872e96eb19ec2ba4b738baa1aa25b8c4bd12d9203e40788110fcd2d665ac864a96df051c181470f8e1e001a3bbc4bd155d1c4610a80510e221dda3cdc8210f351e66418879896db185c5b5c3510b312da658d864c96cf12f43534b3f8a0e2cfa5b2c31f0af12d8e091810302952d8614b86a896bf0d7c22f4b5d874a0c725adc64d16b31aa45abca2b101529861a085868c231814530460f8c1e0174308479f905e1e7a5aac22b05a60a3a5a9c9c50d922d4616589308c27062412742ed80b6016430942eb85da01e41754b4f90721f9426986ab01fa14f258ecb1d13892d3627a84f300bd2d2e27784f100bd2d2611e8239022203025a3c29d12a127764ee8b458056162a5a1c3d308492a9e216846b154d206640c8680968310f4507ca0f06e12cf65208370949700e45254b1f804e00ac2294b1988d610b43f745b5891616d2587c48508a1279619689e50aea272c40e4733905e1cca4f6c3190751200641788008dbb1b744f68b0f11692bd62ed86a6951f084c32a4a5f8122023c3158a5e94f3179419689b58d4e294c21e47c790521f1a3f8c6a7136e15da3a1c8290fe1014e35c869b00a51c8e414874280a71c8c56a88d900a6015c24284890a01214637186928e47214439188b5116209544544835906e20d455f47238d722a3c56a88d90a8a118442884b7163e22a42298a79116a0b4c45a8723136a21ee37c86928e471a1c46e887b0d921a5411e87230b062332547c54515aa236435c8851116a2374048808d00a6015c25b85010ac21bdc37086fb11c222e434382cd10f62c64364487b91aa186435088d090a32b5446c86b90a8a214429884db09122a3c23086fb15ea22a445c805500a6099c45882c30475214646e8ad511b21ae42a2805300ae12dc4648501090a278c22f80cf167a29e435e806f00da214443d8363003606241778248967b121434986f911aa1a54454835101162cf423c88bc967b022c2d288bd119a22b420985e5007a1a9c59dc37310721eae41487aa9657120c4e14ab58122023c2e8866f0ce618ac2d188d10bb6233253cc69f11c11ae62a28091011a014c02b8a790d7213e427f85611656209e37a8ab48d732cf446c8b3b09d6232453c88c50a8a1a5c47086830a0e117c1ae88bd08ee1a2c41388290d7222a259fc68b14121b1a59ecb3d14f21a4a59ec6b3167729e42a28091011a014c02b84fd0ac22b5446c86fb15c92b8e57188ac9673024404785d10bb619b431588d0966f20dc41a8a2e966b16942cd4ab5956a2362599c09f08c12cc630c8b1d0f252cbe4248653165b20444074b2b8dda1582594c6970c8529c63458a7108792c9e2d38a56964b16bc3394a798a8a014c02b8a790a62154c547848111b22b1c27f4b238b4619ca564c2cb0d912ace2e98ac893db2acc4f688b08e6f1cdc0354b2193721a2a586caaf145a1a2a56cc5a30b0d29e6462805300ae13e427e8ad914f21a5c4704a79915223242348483117a1a0c2838a790d731a0c048808f011a12dc3f28847161a14f436386cb11aa04fc30b82c711721bcc35c4ac7915209bc4588af3158d1ae635c866e949b293429e47e98fd61fa258fc06d10f602ec0694aaf8baa1a9a420c6e3011e0234557472390821c8c41986a70bca16a446a4b1d8c962c6e420884310112c664208723106628ba58bca6d0d552c2e53686c69587232423d88a88a8b2b0c58588dd11c2151428184b7162e1524047808d1632210439188330d560a5c183829d11712c66047808d0d960b1c18282cb11712c5e561807100da12bc2974719915a09c445c454595862c2c47085450a0612dc34188d9090a022c45e88a90e3215243494719919211e438c8b158b521a52589ca2b0fc51c6646e88c911aa104c29d87e30e3220d435385e51623287c4664b0b8a8a01c403684e509d614ba561c05300ae147429384fd0a8a2c2c46c8b11158622d2588cab5161f023c04686dd155d292623b8a49161b104c23b853a96171b6c511471f8e3e1fa2584c0bb047d151602b80530a8a12bc27c4b078b521a42582c46d0d152c0e53d8792960316942c349f393e601aa524ca490d15022e048808b15ff0d742d6848b07152bf6245869495f711bc57cc13f0a792ba623584130a7515162a2854915d21a4c46c478190521e02574cae911622bde13788a895d3) (ReplayFast.packedGroup 6 0x1d7c0c088250aca089c3c78bd3086a1c4c0b281a50e752f9e23d88e297cb141c4ed868b0c4a188c4118737140e0b5c3654be3882618643254be1890a1a3a5e3c26d04d6288c47c4af7925e2f1c51189b093f716b44b5402993f600a457b4bcf84da2642014c02913f62f3c2838909124209b44c24bcf93f62f3a5e9c56b08661e3a5e8c1410a8500a64fd8029179f26c45e6c92f178f09b448b402993f600a457bc90b132209b4491402993f600a4496891504da26ba014c0291256248457b8b1f88f6239257bcbcd173d09a6206853a805300a41348be080532bdc0148bb7106100a657b8b1f108e21244258a37165a1fa40148bb7965627f45288401026214ba014c0290d1623644b38955177e2edc4d486190826192c29d85d1096e2f8c2c34bb78052180453b858715420d1433982b9043a2d3435d4b1f95ee1b2c3638bc70c2e29442cc80290b360d441b2836315422c0c58f8bd117a62edc20981890d1620ac3d6836b063e2dfe2c5858703b605d258fc6c70c2e1b2c16385b910fe062440d8802960718043344aa19542109257bcaf70b4e20c257bcb0316fe168c2d38bd115ee211c51b868b177d2bde58f8bc7179e113c1a2857f15ee2e7c15c86ba979f12dc5248bd296ff2f3c4c2868b0b46208c5bf8982979f168c2d38bce97c71aec1a282b89607120c5814be184ce23e2581c46917c2168c5e789851606260a5e7cbe312262f3c4884be38ade10dc5f288471092212c3d58a37165a1fa434588c510e623e44b389a9007a104c30c853b17c6192c25f84bb0f3a17640284be584da2f1a5f1c53b09762de25f0c4690ade10dc2d18bd10d32268c4378981121e258c5ef88f50d16276c524803d1056187c25d87ad06e60dd45bc830b06661e7c3cb4bdf9342104c4b14bdd8f8a10f25edc699124d2f663c587d5154a0a325ebc4b9087d2f5642286c697a71a644b14bd18d3226825e6c699124e2f344948bcf8c32276a5e6c85d11621a644938bcd0c0216242c3834505721aec4ed8b4d0c2e074c3354bcd93b618642d189289797084c56f4bc9867a0c725e3c6c70c2e2efc3c989a90c02168c2c386690b320d0c1a283f108492f162098bc38416194a5e0c2d705aa27225dfc69913452ef63c985a912512eee07189c69773104c1b94bb785a61a6449e48c5811202142a04035918a004c007801100692ed6113878e97671dc43fb8aa50b912ec639e878f10892ebe0a087150ea51ece0a083990f661d4a5d6c4cb065e10f23dac3990e261ed25d1c56717452eae43e88a711e22e9c4774ba98e9e05025d3c42d097214ec29e8a450e5a1d4c0a080f301f6129c21f87c70fa92e96440885711561a0c36582d705aa1a2c25c8825105a28343c4878f0fd210fc25384a50ace15a429d809507be26f25d1c56913792e863ca8398973f2e7c139826911fd2e7e481826d12352e765ce826104da24625cec8ff04ae2402545ca8b13212e6e4c884bd13092e661f983fd07152e5e208840b13912e5605e8b93856608ea5c8cb91120209dc4734b9184c609844714b8f927a176c49d4b8d921611dc48246858d161a0c34289449717265425e89889713184402f83450b192e1e0fe820102b92e160c385a0970716ac2cc4b5187fa0fe418e4b45807600dc2314b3f8e7a239a450c8f7151e238a44ac98d097a2602445c2cb05a624c2443c6cb0e7a2d4243ac8751107269c2ed899e90ff1cf449f8793127921d64d38861133d21ae2ed857490c315942ba481f903e26842ed8998805300a45a2473d8d0e1cf2421c413007a0dca41bc4010a5e04c42c88462804f00a4013823c906320c441b847708fa23c241bc95f08f623aa418c99111f211e44b3482f867e0e12414c33507092086410890104b6238a410c27104b2239a40fc5d50bca265a40cc8190d4d20762298113089d206e067824a90331aa41518923097a248240bcabf0d4e1794492481180b603ba401c03b007216823f5c23d047607640bb47dd89221f5e2d686948fa712443e8c5b30d29006e430801a8f7721d43e947b790ba1f423c8c8550f7501fe42c87b6806b21ac3c84025804a00d2021c02500850076041802d0039004e009807e8023004403f400f801e01fa00dc88b00351f4e450801a8fa3221c00d47bb90fe006a3dbc88300351e4644a801a80eb01d400d407380e6006a01dc03b003500e601c801a80ef01dc00d4037806e006a028c79100a1001e3c8800680d71f74035472d90061cb238ac8030e291ece40187b68e272084389475b90421d6a3a0c8210e811c9641087248f2b20c43d9476b90621daa3b4c82f0ed11d5e41487568e7320a439c478f906e206239dc8370e751e2641b87d28ee720dc3c4475590861d523b8c8430fa107be3ca81ee83931e540e441018f2a04023b7c7950f1d1cc63f587308eb31fac3eb43c590220f123a5c8110e95055640881548d03207c340475790361a023aac8170d011d3640e8680878b1eec1e241ef8ee607ba0e4c77103911d2e3b781c882ab1d640aa473b8eaa055239cc75702a904063a681008e631d2c080406b8e7601aa396c73900d5014639880508e571cac02847158e5a0142003c715000d1c4e38980068fe317943f84a9980262a624edc683167d0b6e34382da8c6f1b9c31b43538076276a063c02f018d085e0438216828302140a040b5803e))) (q (q (ReplayFast.packedGroup 6 0x12f42838abf14da1b2a26cc4d90e2a1f623ddc0110f7531463b9828e82cb05946288c55920e3084511891298a720f43f4853c84d313441344c5182ca2eac5118b02989f028c11a4c4d8e52311c4dd4c4b8b5e1a42624c26d11f130060b38234871f0b5416b82270546142c362873713761c4c3948c01071e17842b585c6988f142c60c8a4509a22ebc2a04c4581462c3a621c375117530de1a1844e88770cf4227416597de00a40b2843b17e51716113883910661df43ab8787051e0a340a985c5034e012c0b380e5015608d221dc2270546133455f88330f0e281c147828d0d921b2c0f58c37180e133455f8833140e1b2c285850d0d920a8c1138787051a07ac14788390efa1f1c24b8a6306d210ec45588810e5a26ec3a480e5016208d421f8151185d10ee3e383690d96142c28686c903d61df424b822704d6229c43e843a988302c411a443b8e5a26ec3a4843a986f142c2868c23092e30dc236846f11f130de2668abf10721df43e382270546298c136889f11ae26ec3a38369087703940588235087e05846174369886202ac21f4165805230dc5f982cb05aa0b4c16b84970546133455f8839106620f43e387230efa1e1c50387e90876301c064c88110ae22ac344822718321ccc4dd87370f0a1d1c3a08279015e2af411a8445086230bc064815102ca0a4c48680e5168604f4482854306d2036221dcc0704d6133455f883d0fd220cc50388390efa1f1c3a182d505ae089c1518a631832229c43e89bb17e223cc0b5823501561f7c21d8756986f2eac4858913099a2afc5e78838858b14f4363853b026e0f9418083050e6607543a782c501e2050260cc50b1831309e3998c37137500a60148c270d3624b261fc9270c3224a261ec91b04e223925f2cbe511fd30ee1968370987302b40538c378e4e0c943874c358b5629423efc5690ace1c3a289c7170fbe144a619c98f0c322632613cc271863082448a4c2f885e10c4387409981320322616ca2918570d8c4ee4c2982b606c2613c69b005130964ac82c91289308e4898c2184de238a5d5c26d1755307e60e818908ce14946024c1d83120d9460249e7865a10f433d89e698371ccc4dd872709960cbc2224325885e0c9421e4c19948a14ea60bc7e315d13056196857c9827266430c89969823254430c8952981f0cb42224c0d8c9a192c1058b96981705ac2bb4c09885e15ac3ab4c0788d21a4a602c013001e00e2601c5c9076e1732600c7470ed6069c149809501c92ffe2ff858c97fb00f41ba4bfb8b4616225dec3630b411ed60a0853e8e6b03d40f58734839309944a4402980520724497891f11fe248c49687b512562c1448f8923124212e42168507104a208c3c48a07094e129436586c7050e1e3c34c85c3124d1ed6491891f17f6247c49189210972141c3da8925177a212c3f48bdb97fa1a425dec9231242141c3488bbd17b52ff62d985af123a2ba449447b5897210b428388af110a1ed421f87c3141a1dc450387e3094e12943488bbd0d961b1c29d80e107d20b5414383b10e2e1d543dc856707312fee234846b0d1e16b448e47b5897210b428388af110a216c3da8bfb0d960a1c25387d50d261f1c245843d065a24725fdc22f045a12e42168847108a212442587c70f121fa421e84a7094a14ec193832f065a0a2c06f828107be1c2c3de8727082a05a42f3820f0e951ed625c842d0a0e22bc442885b0f6a1b2c36382d705aa1a4c24588e5123a029c196843d0f861dc43aa84a50ace15a41f489bc8f6b12e42168847108a212c3e387570f121fa421e85670ad2159425384a50a760cbc07183df0f692fe61ae85ab17ef18ac2cc41c983922fce5f9890a97eb18644e24bf384d623c20e4c1c917df245c39dc26b11f90726014873b04da0722265c4cf09961ca221dc67b087615e20e4c1c9041309ac47d41c983922fcc104440d807a0ca4206837497a70c3c1984bbf891628ea104cbef04122eae13588f884131b1c36582cb05aa0b5c1138b03085a12e4135869308d22eac34c87e50fc623d43ab87890b8612920e4c8450f12211c1138bd312ee21cc44f88d7130a10b425c85070eae129c25280df01c603845df8315108a1e244268aa50ada0e441c985bf0e1e1c2c39389bb053e059c10481c897a72f4c5f9c50717dd2fc62d2869097a72f4c5f7c26b11dd2f4e5e9884b0fd21a4c245826b0d2223b447988eb0b5e12e45f6cae911ed2fae2d288f297d316944a74bd3908e1f1c135869308d2122c47688eb085a12e43f74ba5882611e429d4b0384d623b239dc227122a241c48485070e76244c5e986c70c2e2e944868699121e1e4c48885a314a229dc5508b02974b141c236842d17492f4e4238bcf946e2c1239dc9090a0e241c25c842d179e1cea55ec46f15792f3e44088571156089c5e78847108a1d5c3b9878917a615b455284a7094a037c07180e107220e4c389872b0e6e0a7c16a828c979f1e4c5838910805300a4485892314462f3a014c02911fe288c5f3c92b17cb09dc4724af7886a1c4a014c02915ee09b45f28a23135d2f965118bbe8f4711e401e873706e60dd43d18b3186160cca57bc029122a1cee34c890e8303240c13388e280532bdc0148bc7121a242428381811226121451d8a47120a2444121c5d308262cc20c0c88110ae22ac5ce824317ce276c3458be50c4a) (ReplayFast.packedGroup 6 0x134c299853508a2028c52e86c9108e21243be8b2d046a064c3294a5d8546089c31089bb0d2a29743548839106620f43be8a070fd21ecc14f8c4c94bb17ac2f28a5d0e511dae24286c511ee21f43b58abf10762cb45f5864b08261f7447547cf841e17ac32647b3803e008411a476b90a614d426984d1114e1b14285809917821dac62c477f810e194a3b5c20f0bd61dfc596865088ff278c587809b0f6503ce39680990f9e1dac23f80f313cd315e04480850a7d1f361de80290df2082413587cd108a28ac62b88f697d717942428beb0d29316e0448b968f9b21f436586c70df20bcc34488f70f26187c2428c57107220cc41e877d0f0e1fa445382d505ae10dc15180990e661dac3e68c5b09a611fc079c04b044e03ec0798235052605840d34c5b8e661f3421b89e718b211fe29f853d082611fa62cc4b709a2114442980a3053e1ca262bc4850d2a0a8c35485e517d508261048029077a2454377818094a316b452847b5980a032c12544cb93761cb426587530f6931262098652987309944ab4c078ee21f82600c1391391082610483bd00521bbc5edc26517a309ac474429f844e0a7c60047b3890a2c3c22787b3017e0c5c25a805b0d420fdc1d44bcf8bea161a5e3c41317f92f162d186010b112e8e25f8ba29787268c2b2899a9773103c2eb864a9747037c2534b3186e62cc45fe4ad386a2291601e83708f6b2e5c3da49e782821cb43a94819831616823dfc31f17f91ece082809d017d1e1601e837316620dd23a7c033005a2ee4447474b84da308239cc5a714a110360a08b970a810ef61de826b04de244a1decc4911c50a1e5cb8bd0837b0a9435481bd051905963108bc281330b5c16a89ba80530594014892f01320a1a162ca4507d60dca04cc0991446247a143c16505032f9449541918d960b5416b86ab0d4e14ec60c82a5077a272204cc8af10b6248c47f84cd01322484283842d032224ac1438847108a212c51587890fd220643558a2f094e12940e383b7054e038414080510e2a1d5c3dc8753062a16fc1cc83df0a7614fc2378140850f248421689230a0e1334457888510b61b2c36382d705aa2fc4492827910321aac0e38785054e09f44728729094e11bc4dd87710fc2306213cc83910661dc425384a501c60a1c1f48ba30ead06462168507099a221442d846d04ee0644423884510961f1c51587890fd21aac51784a7094a0a9c07180e1050209e43ab41918a0e1b2c16582d505ae11b44578885174e1f8c515874e8133248c26688ff17ca24ac472846f04be246404c8847108a212c3a187c714561fa435586a715a62f1414b82a5054e0b1204ccbe5125623fc472892308de1334457888510b61ecc41c883b107a20fc3a187c70f561fa460c80990d921b2c5f885030a1a1efc49289e713761ccc20687bd009a02b409e843f088a150c33d8c2f065a058c20a85e50aed0266266846f18322cb43e38271123622bc442885b058e0b5c16a89bb0132315c5ed853d054a249409b80d702d217bc182843f040e30bc080c19f0e95026644282d7115e0b5439b874113761c8c3e3874304be11bc266885b0a061b1461c8c07054e02b409e843f020219ec33f8c2f0512026406c819703221ce23d9c8ff11ca248c2378be512562b4c5e286ca878f0f1c212474f85aa0b5c23684cd115e221442d86ab0d4e0a941538bcf0fca211c3a7440d9246143426688ff0f6611bc457888510b61efc4dd8bc70e5224945a1840d12391efe3108b0712510b1642d88af099a14ec1de87290f7e14f409b8a2f1236221418082dd05be31541ee8bdb124a205c162841498ab22c4007801300221eda3d9c9230a161434457888510b631644dd87290bc21eca5e2c9230a16143426686a70d560a9c15288af110a216c3c2872913763164364884710921d0c3e38b2d18aa2d0c348891d0b5e2f144944c55915e221442d8925102e0b1462a892898b318943d94c57899a11bc29e813d0a7622144578c191376216c5cb8729125209a462ac5b5123930e626689e7124a2d0c348891d0b5e24a4209820f0ca5279e0b489e7123a306e24589c2980f221445789bb099a216c3948785178e249434885af181a24a25e3c9bb0e521ccc2378c1b065e029c61c87df02c615ea569c2cb12360b5416b82c7099a22bc442885b0d561a9c14b82a5054e0c0409b88e508de1e1439489bb0a1614f43f08a070d8e188c3d9c6a1124d1e162f685e9124a312c494474f98321ccc626874f077a2f42162c9e7065a17b40b18ad3087905960b28bee84f30c5429e853b02820f7c3a787b30ada1c2a0b2c16500521a945e3890b1156220448484bd0fb22afc16382d705a60b541658839106620f448187c70ee2281c3f48c550a0e1b1c2168abd094a0b141f4846d0e661e1413c4bc782ca00a41358bc711e21f644774bc784d623c4135826504da05940148bc705aa0b5c16386a518ae2dc455f8839106620f43b88a070fd223bc28386c7180e22fc4488c591291301e28387c705ae089c2168757094a129c1f485c3062a037c60387b3887a14f429d83b90f65316660382c496e313345b84c5785aa0b5c1138977130a2e6c44f88d7085a141c55f8839106620f43ab8771140e1fa425284a70d8e0fa42e1831501be1c5c39687b90ea60e640a083b10a7d2ea64628c190a7a1ccc07d8ba88fb3)) (q (ReplayFast.packedGroup 6 0xe3e16a830f8c421b22150c60b0c19067e0cf808d012215142b141bd89d611420cfc08d012215820cbc0510f81058611382a1188103ce24389c2805300a40798161032e1be40c1419782c2067c079892f115e221442d892311fe00a449481970a0614342858c1b123a104c18781bd0e661c5c14f87a510721eac472831588f21e120dec621041606f2187c4130a16143428188af110a216c16a86c50e66239423c803d053e20e441d87ab165a2ff41b9864b063e0d442e885e508be24943468586853f0854104872709a217a4353420989a60a9c3554197833e03cc4948161125e22bc42d892311fe082420981970d96211c422884910961eac5158b2d0fd2085414f89290d962114515821510961fa44918209115e221442d86210c3e2394162c41308f22e94134854109a630020cbc0f3125e23fc491819f02c224a41048413115e216c0cb86c7108e2114424884b0f5628ac59687e9042a0a7e32585e90bca23942098479007a2ff45d283730616134c2668287807e1e6c395419781e624bc16a82d711fe248c0cf81611252082420988af110a187c38b87a511ca11e401e8287032e20e2143c21505aa221445782d70c3e1ccc42d8479050e1eac13c4287842a187c30b8413115e221442d803d17fa0dcc1a88a29124a205c19584d3178109e63f28b4f04d21c9a10ac2a50bd61aa2104c91d04121b2c4228a2b0fba247c2668b43102d0826457888510b60b1c16b82d305aa246410486c7108a21244258a2b165a1fa43e7821509a61334606891f0bca1f4c49242158d56205c15387d1172e11a429d42099162217430b85ad0b3616640c4818b06ae0d6c3da8038839314ec58986a6833f03cc014892d033e05820decb2f0d91067e47f86ef1879065e3d58b30830730f447f4181889e059e18c83c90691058614080f3803a2fba064c42d087902c61a1804c809f028c22a404d8906113a00ecbf3077a00a410482a3003a013448384cd157e20e4419883d0f8e1c8c3be8787140e1fa402787d90d9203cc0588908809f0b5c16982d50596240c37c8911009e141c471846f0191013e3638ae90c2e2944482404d803a08241de8029009a013c079c9110df20602027c7d91212013c36480b18c32012a027c85711560a8c1138847108a1df45158773157e0abc354828f051a06f425b84d10baa179439587150e5e1d6c3a4876d009e0394000809502da08d2027c067034e2c3c0a88c4e809b0074471801d077a00a416589030df22444169890105aa0b5c4408859115a22ac104804d0a06141c28586c512121ccc3ba848508be278c34a847f019e12dc27184e7157e017c05f883b036e114c596821506f6194c2098904809b2444151804d157e20f43f48ba50fba2412026c91105960b5416b888110ae22ac26884d3097a24240268845109228ac59686a90bd62f0462d872f0c3e1de410a8652809b24443c9804b8d42243a00ec20905460ef411380290a6600743ec804b0df209ac0e484cd157e20cc3c38a07051e1b2c51a86c9023e0132025c7d9054609ac025850d0a162c0c2668abf1066281c364804d90fa229c11388330f0e0a340f5828f10721df43d9806b0e5a26ec3b687490b8a10c461780e502c23102025c2a30d9621145158abf0d5213345b889750baa1a844b9401d85962f4437c801d04d6065c47688a710fa141c47b822705462afc41c877d0f6620cc3c3883b165a1f1c362850b05aa0b5c04c87370e8e012c05580b101ca0a4c02685eb041e067c3288c2f0e2614dc3ab830f087901361138abf10661e1c15182d70162142c04c87470a0e02ac072829305aa1cb43a988390efa1ecc41e87e910761ff4165838f050e054c21c875680971ecc11a819302c205ac617843f08d214dc23586530f990076151826b081a20cc41e8a070fd21b1c30b8bdb003a12f40258891113a2ba4528888e809720cc50386c7044e20e43be87b3107a1fa43b8878705960b5416b868900962e9c216846908d62e8c13c8757094a132c52e83150b86013c5d0809880971b1c3be82cb05aa0b5c4ba87930c3e03ca00ec87d081a20f43f48bdb1066281c363878710721df43b182cb05aa0b4c16b82a3044e0134025804f02ce0a7c0cb8ba911da02ac23582c501321c5c39b89e70e8e1f04392875f0a7e039400e84150526083c0cf818303310b1630f88f6832f1334476404d881a20f43f48bdb1066281c3638227054620e43be87b30f561f1c3b588ed17d601340588235032e05840b582c50f32026460c846914b91e663e38799185e1d5c5e98442858b11ac162843f185e02625f5c6c7044e0a8c3be87b305960b5416b8beb188e11a4265816b046a02ac21c87570fbe1d4404c814107ca14fa623cc4713ce14f2265ca5d09961f325f5c46b04d231323b5c4d30ed52f6e45f84cd18ad297630f87cd93321f444b2476b89a213345e0861f12e9103616582d505ae0a8c55f82af0d5213442668867117e22444ba85eb0bca2f0438a89710c3e1d4c363884b0fd210342348a1e8a6714cc5ed45358b522892299c3bd041200a43e686f904d61dac47b850b0a1a141c17982a3044e229c43e8533157e20e4419877d0f0e281c147828d0d92188430c806b0e5a1db43a4853501ca012c07a81a702c208d229ac001012a0a7c0d34533890a21f4453850b0a1a0a8c11384b709a2) (ReplayFast.packedGroup 6 0x22e4037806d00e21aec34c869b0de6234401a88d50a0e31ca045cacb0d26022c45e8ae311721be446a819f1192104c37788dd1672014c5ba88c1115211e44568c63063e2ff43d487ab147e20342be8c9383262b7a565cb751595324600b80be96eb067c4648c9111ba2ce426686a710721d0c3e38c85033e2324235832d16ea10f2648cae3117222b4038806f00da2a6c62a826b115131fe58b86c898eb13343534ac3833e2b0a59cc5e511aa16a459c4aad8bb6159456b8577052e057c11c482782ae05da392c50714d5067e0cf88bd15aa022c46c419f95c6067a35cc091011e17442ed8aad0cd9067e0cf88b90df6236463a86b8898f132426387288d73067c45c86e911c21bf446a86fb11b21a0c5418823140e023435c80910e4a2304240855b0a061b1c36586210c3e01b4037807118fe00d44128a2b05ae209c46e819f11721ba447086fd11aa21e4040884f0f6b1ccc10a87b518d1323e00a80ee833f1c944608481033d1ae639288c109b61ae2646c4d5065210f2108c4c3145d08361068210991714742ad4c8982e208fa590c5e51641321e18f85868e4b22a441388dd01220234037806d00e2014c56a88d90912156c28b8035098610b43928b10990b022c45e4a75908e21143e38a2b087a1a9c18f8a749907294c61c4725904e237439286f711aa022c45e847314f12b1e14e86a887db0f8c1f6864a904f2b1c3768826958f1c9456388d8990318844dd4c7f8122023428b855a98fb08f404d8b4898f704e429e4c798d1627442bc4c778bb615da63ac47d115131ce341853281af035c29e4aab8bca2aaa4dac5d5136931c626186a6949b04fc52642d9899a2aba0f7c413065a192c540857482ff0b64310820b02fe07ba637c5d30b8d31b6089802b100f005c0604111847a08e4088880698d708f411c85890b1604441eb880783ba017a187c717100d07960f2830e98d31a9c35585e9054e1c9a633c7591095319610182f100f6190a631c485089d31861ec811500bd2bde2198af6820712d4091810301dd317e04d84508b0b1aec22a8585047d31760d185cc95bb108c2468558880f17b456e426984d214ec29e840701fa272262ccb2b13fa04c40694c5789b62cba61ec4711879313e01180210af9313602887ff0be1312e45480110026003c3c84ac5870600aa108c211139100260048ac48a6f002429b47d980121f62150c009054117fe00485fe983b002460e4c058012301260fc009183d2e260048b8880eb002403a4073801201ca01bc009006d01de00480768073002401c4b4580122d1201dc00900752d360048b4c8c2300243084b4b80122d2a2fbc0090bed2d260048b48947b002451e42b980120ae24efc00913bd017e004805e887310e44154c49820e03ba401c0091005311e0e681b0988b0ad4622410f821e052a622c10b0475310e2098b1c938f185c2d0485582d2058c4e344178df6126a013c0d1049d00360f983048017107433440098016002400680270f6e215403f41198232046c36543e187c2105a620c321138d30f61968ab90cf6110261dc4c30d5530e621684c3087d308e1098c489837133455f4c0f8c321b22606c473181d300630c89d897d7188c3994be989aa1a9a5edc47716192f4e15a823e97a307dc1104b7785ae2dda5d5c42d087d1b3e30f86ce97530d7424a457194561a9c506878f0ae210f25d3c13d0a852e862cc859d0c6606325cbc5670ad21c2a42ac26b10a92cc62af868d0ab50cbe1978327138d2cbe24084508bff17fc2fe805e958b0aec15e805e9567159430c85750fe62a0651f880a825304a40204a5d84521d5a156c2ad0bde1aa251dc56904521e3a4e1c12b01a5217637c8c4a90b316042c183da907f0cfc02647d98022004c01b47d18c56166a3e7c839157d1d7620e8a808937123c3494499863e113a1dec34515b1054e0448083188503e628786c6809f0c7c02740ab885a129a025c029077a1dbc48887d10096308424489128097220442b88ab0546089c07c8c211226012c365838f0d9228d430c890f02a620e4419877d0f0e0a34147811f0e5a01ac4dd87490eda05b411a81610156039421687570fbe287c486404b854621145158abf0d52130c2ea804b121103e6440885711560a8c11385311842244c07c87cf108a0e3c3648a350c32243c0a9883910661df43c3828d051e047c396806b0e7e1db40b68235012a03d405a869304ce1bec481416d82a206ec0d341539102215c45584990d42242207cc90710ae22ac15182270d96211c422877d14561dcc55f86a9042a0a3414784b701f217a42f284d90e5e126c3ae875702a605b462282348fa30b2c48185c518451dbe0148bab091209943b747cf8546089c5158773157e1aa410a8499051e17a407c84d88f9b2fa434a476f84d61d6c47444998a22143c1518227157e085424c84c709920a3c394876f137621341c747c18bca192a3dac4c709922f023d9c8330ee212923ccc76f107d1d8e07180df01690ef601483bd0ec61dd448a46818f961a023c2c47318751dfe1bd831706911d8e1de80290ec630e43bac48914291dae2ae856307e608923b1c3bd0b8a00a23afc16b15651d6e37d86928e4b12240cf460d8b4a289a2e2c6fb0a8b12243494493892628ea29bc51f0a363012299cac50997296c3c94439965a192a206c0890efd)))) (q (q (q (ReplayFast.packedGroup 6 0x261200ec01d18c1044600e8110980b00746354009803a002229bc01d0a6d1f6600e87d88543007415045ff803a17fa5eec01d18392e2600e8c1e96eb00745c44011803a0042007c01d001d004e00e8012969b00745a64611803a18425a5c01d169517de00e85f69533007454c4a3d803a28f215cc01d05710d4e00e835293bf00744ef4025803a0092021c01d0085274e00e89d280bf007402f4b718b5618c41ad859e9673007427384e300bd2ca62b28c768f77007400987ba964b0ff42008aec964700745a68614962326b416689528ac315742b083d104492bce0ed824095df133457a4387803a16b40128386915b0074126859d115a166a572cb570c952b5604d80d2959f16742cc8acb84020632561c45108aa12341a44ac1803a13a4276805e957700741a18c370b0e162c40e83d903b6017a55ac3f706360e9a559c0cf049d233609588cc9537168c2cd4a8786b2117a541c26312311da63b4872694fb08741834a5f803a19ac334821d08422d2c15c86ba87df033403943c787de0f1a122c2d304560912525c1cb043d283e01e8a0e93cf19d455549d590721d0c2ba49c38912117a29cc18b0b35078e16981bb8f1e21143684151899a2bd441d87fd13b227544198771165a20e43a1883d0bb615945558ad10aee192c326832702a206ec20581e318b626ec3ca8c2f0e1e0e5c07180a917460a9c29c873091c30ff402b48dd958e23665368af0900b281c3b886cb0d8e12940f683e9100923560c5824890d7159443548d180b21402466c09f01dd232648d89191183096c47248bd803a003c3ec48b196e225bc261897c915b04bc4e948a98402015243cc0d108c1015600e805490ab2dc435346dd8ba62aca025c6bd009513ee2d286dc89ef13dc02d84fa8edf1af43b7402180422152025c2310095213e04289e68dbb1ce461646b98d061b1a2a0c56518dd0ef630183bc837b1594560419f890206f20acc1f9185102460ac8c46811f027c4e14081950e01ba038c01d0c7e0d4c02b859c80df007400780130022200a036c131049d015e00e8a4a80ab0044602401d95aa236400e8c8480a700540b88b48803b007457240358146111200ec05500ae0d9c01a834714fa007201ac19f1192014c4668055067a2304235808111c2007418f806f00da01c404786f90dde235446e8413115213342ea88d10d4200d42168bdd0bf5023e02988cd17e20072040c053119a0074048808f0dc61a5c34e88dd11a222a42e885d5164a235200ec08111ba22a400e8ab5010223744548a9b0039020600e86dd11b10076470801d1162150446a80810de62bca040c8e10a82235446c8683033e232423b88790102213c46e88a90d1620944118a2b140e22b446885e10bc61ae44eb86c70a1608245e046b99152185c35c48ad91c2150446a805314be23322fdc507097a14ea2a0c8d90d06067c464847700de01b403884131506208c51b8a07115a23742a088a8803b067c46488d908ee007446e86dd11c217ec55d88d5117a2a0a55dc8dd00a62334048808f0de62c8a45ec823140e237436e88bc8bf7067c46484770ba22b3c2fd88d511a2104c541861908710076454801d15762ad646a86e715692aee4548a9b8baa1a74468401d833e236447086830462007202acabb15962a6c02a805700a623342c38acf0bf618542c5806f00e22dfc0ab8b290b352a6e02a805700a623345658587159e17ec30a8a9b15c917ee02988cd0ba217ec5614ae3802a02fa567c053119a17443008ac29597014c4668ad50b4a2362561c8a911b915062ea85e90bd62344565819f1192211c56186830fca21e4040884f169e1504363872902323202561c6830a16187c36348bd91c21a0c456c6990d2e23840cf88c900de01b403888d10f26141c34d803491532b940cf88c9158623042668053119a21e40408ad511b222b45a188bd08d62b3c41c883b107a1eac59687e910ba23542098adf15d2150c325820f03ce0fb408d89bb15c600f44544ae3833e23242358081109e0dd41948729027a22a2567cac31182067c63a88c8958729f455dcad511b129f62428053162122d6343802890831eac3dfc7bf18c5014e02988a88e3305640bb4629802a055c5a4408d865a1334555405380a6023445a430f861e18a2029c05311c22aec46c88410e3122e618b85a08e370b841244499814609be14b823a811b097c456408b8aca174c53f405381162364454807100de01b4029826f18a9014e04588d90d062b0c53e806d00de01c402988dd033e232404684bd006a1a8402988dd11a2176c2b28aef1182023425b8a3f01162364561868314fe15d45678498811b28ac04588d91586014c46e86ab15ea0a5c468871b1046281c57188b901162364341819f1192023c046806f00da01c417e82c715961b2a577c08b11b21a0c0cf88c908da29ec0cf805311ba2324266808b11b211b404588d9033e23243418879010201bc036884f00e21c6c412882d14561fa457a820911a20644565c5070d4200d238dc08b15dd014e57188b91672022c46c819f11921c6c460846d15c622e415a80530d061aec34c86f311a2235411c85650ba6057c53f471b95c622e415a805316ea32545658699063e1c6c22a4c9595c62ce445c4b7595c622e415a8053089e0c7c5658b398d622bca565c053033e232404588d915c6) (ReplayFast.packedGroup 6 0x34ac692866f0df234c468582f103fe080c67f4d3b86f60cd44f7809b00e933fe18f85ab08a2168418b803b017620c467f47d999822c943ec8d398a4a32f269bc525195a22f423147d99a160b743ec4d3588c2117c45e80cf06be00ea3ecccad0fb1330634f8d0b05de0bac10181ff198234aa699c0cf00e934c622b85a09a5f343c2284cc199821682685c07b1a1534ae690807d00f227b425a8d2b13da12d46878451161e0e0c2db409f813e0932696c6790d0633744954d2b9a4201e4687845103ea080c03e869f1a560b742408469063e3494337868d05f208ec67fccff1a3200a2695cd2100f2343c22881f5040601f434f84811a4a19bc34687029a4b0e041e7842499ff267c4d3856519fd34866218d21025a20441c184b308bd348669082c1096a2c946924d298a4a004a693c99f12f6269c4b589b3135a26542b2808c9a4b04cc2928013001e0d2c1c18b449a471bcc3374d0f813a343a690c1ff0406310c2d0481f903e1aa268fc68312f22c144c94d1d92c611c44b9487590ea26ca408c34b069e005c40842c380b601741614c4386f60c5c1a54b25964a342c00881fb00ae310c2c1815c9a1704cc09684b50d4227b2621c6a1188531e6109894e9887080c621837b1709310e59289ed0d3e07fc101807900320054163831f0692016c1e78d0b01de057c25a869b0a062e1428b845d18f216a41268a651886345e40f8d171339310e68d857d133224ec4cb898b12c218646214d1b8fda28fc503880b0d961a1c499893d12722f8c49f4a65933e269c4b589b3132a245c47e89ad1652104c01e847914c931e634d8c790b6d095e4d8894504ae24ba63cc15f03ea080c163866f0e060b744188c791a321b2c5c888471336268c4d78743165134663418687128131e64cf89a70aca31e268bc9a50ba626aa68ac6fd0cdd33be677897a91bb175446e4d0b9a16344e099812d0969342e00880571a0307ec0ae4b259a021a7c685838306f601ec03e82f100f600542288d0f1649344668480bd02de017a592caed164a0fec25a4d0f820a03ba685c07b00fa1a7c1788d0b0b06343223fc47f0ac5343603e807b002a1a840c4815d164a06cc02c80ef096a0fdc1fd8aec9a1701ec00c80150692016c1e480ef1a07149425a4a67844e299a680cd0100fa01ec34f8d0305e1342663582389a0f006400a84b501de016c1a38d0587060dec22f4d038b0601f400c86a10b4e06241a3815d00ba06ca67eccfd12e1340603e807b0582005400c834d00b603bc34f82f1164a12d267fccff125d31e64d88683136231e44cf4cff9362245c4cf868302d631e267ac9a9134625dc67a899094f729ec3654cfd899a262a67dc9ab136626bc4d28c73133933e64b8897b12e625d4639897699ef26d44d14cf5899a26d2679c4cd17b533c62ca815c89b30f3c1a343bb87761362122c68704892a162d48a8494af16c452b4cef88da145c4ca4a7f8d06179453f41f18cde07c45254ced87aa31aa675c0af123133a606684668e131b6434b87088d071a0c5c84bbb81be2eea673c5a1031a339600a80d299c707fc0c64ca78a5a329a3f7c6770fdd302e33a8c0a9577169c55d4cd18db233441278cb31945338647d89ab1086264a341c6830e971d2c5f24bbd8316093c5de845d1709337e007818b156533761518ab719b71e641474cd989722af266bc2a316e52a1e2418a8699ab11741274cd386c600ea668c0d119012ef6666824f156632045de8036999f11d423888ea999b0ba40134ccb8b4218c431980109993034416f824e996b0d9416f82dd1969331e01e8b7890532cac24183f3105133160fa866e99872f242c18c7c998311741264cbf819e119a65ec2df00ae0b7445e824c996b004465647d988ce091c65a85a08d071a0c3ec8cbb91fa32e613b8916996f18f431d88bc996b18c431988bc83af19c433481d7043d1f663ec82e901a2092a659c52d01a2165c2334cb18c2219b2657c62f0dce1b625adc21316b532b61b18365001e00ea654c189002218fc5c04ca5821a01023ecc7d9194a32a41264cab88ce0d940374ca980ae14ac6514b7b8316015431f8b7a994b1f641278ca50316329e2958054994b1f641278ca383162f742334403873a100c1e7831c87c30dc41f083748fb332043ec85a106ca315445e4ca19942044c56080c09943325c0608c9d80be0d142274c9780b6042c112855a8fb332040678247031606243ec8bdd006e14ac2cc86970db2325c3f58c9d1656327e5a480c100b205da64ec6890b6e1b9c64acc95193932665158b66992f14ac22f85990d121ce42d18c990dd2325c64ec903193709d44714c998e1212545ca8bc9067a0e74088805e992f1ba464ac27704e623a2040c59b03160202642c1d30441320631f8641117904460b981110b19293e527853e98ef07cc1104beb8c4a2faa637c4c3095531ae15982b100bd158e242845e84bb158c474825d11cd158e13a8263126104a62b181290ab131860e781b298ab0b9c46a47b58ba22b8235cc1710b1909fe42388450ff21d5c13f85c8898f1a0c41288231456281c1c784c70f6a187c28786b88f6b0b5c3da44c79046281c1c78825145608543658a350a221ccc4dd84c718d1311e0128384835f06bc0084c2f857608fa2aec6650ab930b62d3808098530e444e44c1f847a2e7260ec9910972)) (q (ReplayFast.packedGroup 6 0x2afc4944ab381da01ca52dc5e5156d02fe35080be93a315d41bdc9b7156d02fe59e809f1a0202fa12bc0cf172105e628b8d50817f274412b85b706f60e0c68284630a52149425788bd08a2026c6ac8b85170e05e402c80be93a3095c2db837b0706307c257845101763164160859304910d360b7815d039e08fa160caed1005095e1a6805d058227440bc85930b6e0dec1c1831f1a0a118c29485250a0633745c380371566095c5c88a5a93a30b042db837b0706307c200864300f2118c4e8801501361faa4e8c5b707060dec231818501a510ae4d88cef13a10b06160842b0a2e307e68285b688570d3402e85b706f6168441383830856005423180cf1a4a317c6ac8c1e8857200c0c487d8858316dc1bd83831ab60b0400a8d5885830dec160842b10062e146ae8d0f1a05356e2db837b069a016c160842b0fd600546ad8d5d8a5234126adc80301de2e14681cd030021340659e8d010b6d3566231809b16892cf63508b3c9aaf343c11f41858496092401b8185117935561698934967b1a6c59e4d158c66086c68a4a5b9336268c4d789410bb61cf452d8860997f062c5c44b3d967a027c65f4d53932223e42378976997f32fc6a5cb9119bf244c4a0825f11f12e3e5c78ccb85a6250a5c7c2d3171d32fe65f85250a52116466f824f0c2600e265fc5250a52337c5a281890c2611746654875933e269c4d98875136e2bd259ecb3d07aa111c65f4b3d813e16ac6a58167069212d402d88cd063e1184234846706a22e444cd89a312ce244c4d788f90bb600f459e8860971f2e3c49d49d19362274443a4b8f927a2e3c4304d51896a156c0918cfe9a9f12045214d4d8596255a6a5cd0502ce0d2402d83d5096a23342338595049d352626d842a9a030e0c1bd8d009a8f348c3558af5168d07fe0ff845e9a8b243c6a1c96317fa23d26a0c9a712d626544d689b117b626ca69dc9a7135a26c458689b29a03149c22f4c65825e22f2562c93d0baa24fa04fc6a1013d111e2238ac48fb3349401444b3957e24aa04fc09f095e1f646808017062e0cf469d85a509652d264bd804b123d12ce34d869f0b062d242594b25957e271e4948aaf124d12ce233812f0966319459280570b4112ce3b782c708be119c2348247138e34fc34184b30d1534fe48988f904d624aa69cc113022a08fa680c7d9013e34e434f85a51a012c9603d8b249a03136c22685831a02349411e80289a03111c2c1845f08c20d942ca812f019e00dc68088bc9a77168c3ec4d398fb2027c699c5a7005534b6151829d123534a641089549a4728bc4a742bf857e0f541a7844708bd1f666918133013e1f6422383d50efe149402b8463117a080c3bf85a0998b080c6624d23813e1f6422383d5197f1dfc22f4c438e0a1a4a592c07d05e12c264cd89af155626a245cc21d1a451f6604f842b18861f640ffc1331a5207fc10185a08fb3027c1ea8c43069e0afe1c1845e813f1a8434d87d90b4a1f6415f8345067a1a7c04f88b90b062c946968cbf05e201d45848a64997f34e416e833d1172337403b8cad197d34b62d187d8961331ac58442bf8fb2169415f4b338d5613344b98b7312e9023e047846694cb34945ce8c5e85df0bbc4d94a09966626ca15fcb250fb21a7c53282bf11720bc40ff82030a06349416385a30b4e168422b845d148620c469689b3135e347c504887e9a5b349459986cb108e212451b8b2d0d0a268c4b38d2b93522644679c5d517c52cce4d3897b136225ac4d68cf313290afe69288b905e201f44f681ff0406160c16384b51a1e08f406d85a30b420afc6698469166534963418d19136129963ec85a5013e34e45324cdd8c8601ba15fc2bf14cf26cc025892c857f337415f868b104a1dcc5338c3f987e24ba532c7d9013e2c9416e869f14c9342e1e48319068d33764d189a91256089c2ea8cdc99eb033c01b8495062e117a66bc8cd0969299645c8583058e168c6568cbf08ce117c532824708d212d42d08cf501b6185c15f876f936626bc48a892d0d061dba15fc2bf09661a2c62fc9b1009624aa259c825104628ac50386c905df269c4d68cd7125d0afe3418d2d134617544d441fb98d608fa04fc69b013e22e434f82ef164a07d40fd87d90b06317c19e834500ea077c22884b308b202820efc0bb01720afc0ef805e98bf1f642d28d0b0d3e027c59288b905de07d4101807d05d61f6428b8d250e0619bc62f838306f60cdc699846298bf145c18f883118bd348634180289a171a7c45c82ef03fe1f642c18d0a9a3702dc0504d0b85d633d663e824c813f22e404f4cc1934e17544d648b980f627b4689409f8d3e0bac59282ef00fa07fc4f684b5013e22e262fc02915bb19dc3418cf5135d22e617781ff040622e403a4a6593da0c6403b47d98d3634846858b250d3e33043ec8add05e234ac28b8d0b15ba0bc462f8b0f1a760b1c18f84850a06345c69e8a651a3600a4698c6750d0e15d449d4a65933e245c532816b125d317e6858add05e207fc6328d311a162b7417885b7066a01d462f89fc9a7b114456a80bb19a6118a4e8c9d10d092b7669c8adc9a5f15f44b0899713162f8c4cc4a4194822ff267fcd2f09692b7616e8d0b1a6a2cac24285b68fb31f6428b8d2119821f6437e8d0b15ba059c25a8d0f18ad1f66660869f1a42342c59287d905e201f410181ff03ea) (ReplayFast.packedGroup 6 0xb344d8452792d213964ad84cd12bd132e53786c8888f28ac5b9434f801e1eea15fc4db089d02fe1d18012813f01744684027813e0f5405f80270b4a0d3c3bf8562804f1a7c34d80bf013e1a842588027062e0afc2d1833d062e12dc18f845f08ce11a422386770d0625dc4d48cf7135d111e23485a3096e34ec22384af862e330a223cc5f0ede077c58681ca8857222c612438392de104c4ad43818aaa0c0a1a7c5a50b5a0d3a1bdc9611006262a05fc4af013f009c18c8317017e1a6c04f84b506f616942d6855d10210dee18b856281db30c4496409f8a4e03b428180270d4202fc00c809f039e0e0428b85a50b5a0c7c1a7805d02ee349c0818d1711aa0dec11c82970705040e68b810313550e0e520881f10fe20e43a18d308703073c2818019063e0cf4242807911aa34f41bdcd1706f6111a0e7c5250a52004a0b3c4010c8504ae49c84cd1269040e4d2896912f22674272899281df059c4c640ed8b5202fe013809f017e03bc68285b702060c6434f8019096a005c18b8583067a119c67a80ed08561f62081c0170632040c1c08319096a0c5c095855d039d04ae18c86a1096a005c08183170aba1a6c2c1869f063e3124215845f08d2132c62f868b104a04ac51582ee8257132c62f868b07061c04534812a89971a0c69f43838ede317c0ef81cb0d1618642ea882b165a193410382fc81df009c05f838306321a6c34f80190d4212d400b83170b46157418f80ef00b205dc21580290cea1a0c4d789a3133624ac2ed89d0885731246ab4383804e005c18c80bf0206132c1c180bf004e0c642d18317085615760768a18899715742ad442b896a073e6878c57102102fe34d8503004e027c18f869f0d422a740e78cfb0a2e16dc19a8cf90a4a14a4009842b0cea1a0c05f8b088857140c67c88d50856132c62c8b1104c22c1448541cf8d421a7c281831f0b060cdc19e833b0a2e2b745048b3f0a4a14a400981cf135e268c4d488dd12a9073e46a8a090fb2073c4238845146e28ac5324b3f863e2cfc56ec68315ba259c4bb846b13212cfe6848028953b2a740134b11904a208c51f8a07171e1b2a54ec3170a4a14a400986330b42062c6a544e58aca18640f744cb9346266c4d485d31346266c4d484cb10c1073e36584e50f26073a166c941059a2552535c94f14d624ea272c95114d624f2259c7930c322da21b7c3fd080216821a6c9ab0c3226ca0e7cb11127d01be037897482f3253c2ed895082cf13344b940bf899a2642013c69b039e1a7c013809f063e0d340bc85ad0b52059c1a4805b07aa0dbc24284510d42345c2728447017e140c1bdc4b30d0e34c44a1837b123113961258249031231ca1b7c5ad02ce0d2402d83d50b520c7c242845101761a8468b80bf0a5214945a2850319ba061c12480d308c60d442728a9d108e29043d589691356245447d836f13252a7659f887f1a621a1c3fa8901126624fc49c87af06df104c01e836e9483211c42288490e8628ac5968d2f02be2d8411c480397c6265a272cd17133e26b448b899512d623f44d3841308f229044304179804e0d340e78d49091e16b40b38349079e05e2259c87f0396211c3a1886100962492223c917125e094c4a2434d839e009c2d6834a83f7209c1618238839f169401340bf99ae1182037c9ab099a263a013c0bf004e01bc2728d3280df009c1ea84b7017e160c18f85a30b4e00ac22684db00de26bc4d489671226264420981cf03f612cc41c87ab10622ff447c41cf9226255411e8265125501be34f80bf004e169c01584db089a111c1ea8583013e1a0c03781fb005101be5cf8b39047e07540e784af08c2117c2ca859106ca08141a68803019a01ba46cc8d9145d204e69686aa85831aac3538b470baa28bc4a940278d3602fc2d1802684bb2544091c90f04e223d2013c0270d421a7c05f81230582204c3ec825d068a160c68448138a2e120467f89ed07ee117a12ec25d1a510b062d385831a4a0b0450480291026140c43f8847108a212451b8a2b165a29944d189671a5626ba532cd1f0d162e3468e823904c20a5c5b9893e9027342c25a8d0f04790b066858517096a343c11e8a64844717543264123804e1a8434f80bf0b06027c09180cf006e34344f68cdd170e33bc22e845b19fe341a091c1231712093a0efc04b1251072e025892683671ebc409412b9056208c59687ad140e351409586190d92192c2ea8d4c825725944888bfd11ed048e0c5824e804f02fc2d1802681db04c467840278d4201ec4f6809f017e1a7c0d983450b06009c29484b5153a03b4095805f00e6119c6a785950dfe048c0e7815c804f02fc04f869f0d4206cc1a1807b13da0d1411280790c86160c38082230396009c6928529096a2a74076812b00be01cc23384610b2a112c1a68028836b26cc4ac8cc1158d009e0da8595004d06d603c8aed058206d407680cb03be0282678c12b096906ce03d89ed0b06169c1a3807900ba06cc29484b501da04ac0398cf108cd072e28c8d5b0969048e25a8a9d01da048c02f80730606072c0ae4d5b8246157a6a8c2a3138a24620e1c6530386192a0f4c8ed120e09c44a441a785260a3c0f481a687030e0c1c0855a9a0723144634c7998f22432680c22b128133be0378b85100502fe34d80be98e7026c01b4c59927624f44a08c73127d307e4e2893a967b))) (q (q (ReplayFast.packedGroup 6 0x2c54066848508ae0d1c02d814d058604d2674c0cd0b2e06346da8ce89b6f16a42c386330c620c5c009859d031a2a640688db58266092a6d9c9390a0e24da6d8c0d30262117a279c46308be04c42794daf896e318a279cad501a6114400b84f3069136b623988fc9b5705cc02f4a578c02295a634c4bf18d1307660e89769b5322c44c38993097225e26d3cd2b12be11cc4784da5972e15ac2f84229947608a42f8856d0f1d307e6098c1e87530fdc1d44a6180be0a845304da3856a08e21bfc5a70b0d07de6d0858700fa07dc1bf86689b43161c1fa867306ff0dfc5504d9f885a262250ac96b12f611a4238846b136228544ca4d9d83b6017a6c7cab71231362634f852508ae35226bfcd7f108d2bbe4bd8aef133d2fa66c78976917b2b1c3b78839121e243448287430379015645e805504992b462ea8ad11b122182464c5e917d1205640a893104a3094448d4815902a23226cdc189049136664bc8d9792ea0e0c57245cb8ff2172a302c6050cd936562d18598963f091c2d047bb963e23b423688f0895f08543dd84ae9b271a0c2b28d92975b2eb45088ad09b271e3c412868a9b1b36344a84d91827e23aa6c7c967065a266a4e0c96f1382262a5d4cba908c136364a381bd129d08365dc820c85330a643944d8b8b4a2f6a6c4c32700422ca2409c4cd10252b762b28adc87070e0c4ba4d1f9a3e25ba579c9150bca244200ec01d15e50efe2d38d3a87730efc1dc853a9b0f26942b2899c9b0b1ccc14f4d8387ee27b42c38c971a79360641c8d7f946e1a2a6bec57f004d35ee4a3893304b2241221cc5d308721a2a1b0c361002535e62ca831c97a32f4417e4d779346266c2ed89ae9aeb1b7c5834d7384ca238a6b8c0270d2935be4ee8b7f02ea01741a34d6d8dda1a3a18dc3f706362f6a64fcc9f0fd535ae2e885871a2d35a613888ec9acf2d5c5474ccf92ae333c48a4d65811a24ea6b1ca9f00212c5e58b86c69ac3104c5724d5f87fa10042cc41fd83ee07cc2cd41f983f207f42cd4d459a8a25d26aec365138535365948d4c9ab7259430c89629827304c4cf49d397b6015c4e9859a8c87080c3214d578c32174c2b287d98b8e1f643644039807200ec2ce49bf86b60e1a1b0c361137d353e0958c249a9b30544b14d4b8cf62aaa6a4c59d0b3208043214d458c3225ca619cc33132907be4a4894f12a215940f74bdb8b3a22a42cc43f787f60fdc2cc43ff8b360ffc2ce4815902a2f6a69fc10b060d34f669d8587079a017a69dc58b03b6161a59ec817167934de437889b119e27223dbc86d1132232c4e4479187b2185203fc07f0f2209ac3db4b47899a2c2409f8b469a6719cc33481f7043d34c606888bc9a5f1aac3548b610bb633f2695cd2b12b611bc4754d2b88d611e4476438987160e241e784269a5325344788267124533764a48cdd11d9347e4c5898f12be06f44c64d1d849a015c1254d0d84e2243a5dec5250a5200445de4d078ba61fca0f7c95303de253a66cc60314c1325e02d80590c2931be02c817313bd31b62c680270b110836209820d0ca531a609e853c976308ac5d84c53827e314a316c6fd043617d4316866a8ce319c4549ca930cd529b6536873c97b7099c47343d387a6109a13fc5d504fd12be10a8c6886330c642574bbd8a5234da50ec2e7177907fe1b181fe918b1a0c50e454f885a31ba0c8c8c5032109a646282688a9b153c2a64bbd8c822ef2538c113192d20a63418a7086b30d644144a5f8dfa297a045c68301152c863418b2094931a0c5ed48b98d062922304c60911712f762168cd896470f645914b0583162f7254ec68316091a2e341868a902b0bcc40a42f58de62a720eec44d18d900760ee801c842f085c17a4d05812a069a0f7c94d12a207bc4a34cff91ee09ac48841ef8ba607ba67dc67307ea109267cc113096933de0b88c0499eb0f542c348c18dc61a4240ac25111811d9e3b3881499e305c44ee4cef824a0102128c25104aa23a266ec25b1269309e046867b14f10b0e04e823b047a0b0c61341d983b2017a04ec09d020a030208fc11f051d336e33f89cd04752fbe5f7892e8d031a0421e425384a609ac4734ccf84e223ea0d9c1b306e5330e013844e993723ec4ab82671259307e60f899e89b7136c247844e98b331cc3f54aef865a25aa572cae50d4d2966196823b0472028c0af8a58955b28fc5158aac936f2bbc4db886098af005c0694c4984a624aa623c29d0fe62d5c3564c3185c60b941a742c984560a7456382c919b5309e0ec810700bd309649c893512322af44734b9f87fe0fec18e8076971f348c35386ab0bca0a744a94b8d834a309a5c4c2e30db12e1e22a87eb047a05bc59c4b6181de26925adc1470abd237669686a88a4f25a429388dc968f14f459fca2f12992c7e23d847512dd2c4658f8922961b042c086823a961323a451788fa95bb089c3aa454d8a9a311a54ec60914df0adc35d4a69802a0302532c8bf065a054a520c089010a150a15fc469057e20c2504c5ef054a1aa24e8cabf1245047e08f851291bb28bc4a3418586b20d5465e881b03091c662e88576839b073438c444782d62ca213fc84504fe111a468cccf11da11f44ad488b997a092a408c27711e9044602e811084e709cc64d4803938a24fa3ecc7fd10911eee26b84d50e4d1dbe14e8b5a8abb0a8c113828c859b) (ReplayFast.packedGroup 6 0x3c0698b45103216ac31e864311a91eee3dd8d5284af11a45a08463019e337c2348b4104ae118a5a3c1db02ed2d166af8bda96830d74468c8d111f225dc2398966967f200c4d64a6d8a0e29b259bc6a713652c3e283896e9613257c283896a960f313c4364aff8c762b2e31e800e952b334c2cc8b9f1a9101de5d4846680eb18644d4407380e601dc03a800e952718cc318800e8a6f14dc233435b86b62e0a19fc44f08a20cfc51ac0bd00bd09a60f682689417357c11948878c5e30d2441c6e50a3a1b62435c1570319218e23b868a83db1b1c0f686ca905f104c25e8ae48f8b12246b647a185d2003a1c4c3d7089d0d3e19688ea80ff2e641c4405589722e9401dc7c51631006e2f28b66802704fc23c8542802325842e98962801f004c008800f0076015400d403b807601fc1a7471d9832213c29e407f84c6312a01dc011001e004c01d871d1b16327c03f47358df22c1a38ec4851689107e20f882e8ce3123450545f18b5a2bf22bdc271122915c622983d5161d119624384648a9f0f3c1ea855e8a6b25ec26689b283af16d40648986823f19c408f81d68a4f09c44824369915207f43198a92846711740988bda827312e42168bbf1a5604e443688cb12c2267c479890d0826141c01e8ba50fca1f8c3f387c70f561e245968bfd06e61294194832107ce0ccc3d0879507322f8c2ec8729045302b421f4139897210b45df8d2b02720cb4114843d11fa28342838c1682732efc25c842d1a5623ac4b58865111e241428383690a7a14ec6348139027e251c12f893307ee0b1c65a8527108e21143e38a2b087e028c11945278d961b3433a86170c42191c5768c5b0fd605a4051871c87ef092412583c18312026a1b4c4b9085a1f943f187c7145610fc0518271128e08ce544823b12d20a5c61d422988de12e4216832d082610f43e48a0d0f5a1f8c5fe891701ff141c57440b392da0cb44c38da91a9629e204bca2915961672001ca2b141a10b461d86a7087a071c07f83c10e4e1c54028873f0f3a1ffc1b48003016608cc1148da50f1d000e00180970ae20cc21b4ca0d085a10f41e08789065a0c842f882290166025c04a878f0b7e153a114ca0d087a0f041b482290e150a6e6be84da823f109402e821e8087005c4f580390b5227dc58a8d75159a11a429a83f7023e0a6c22c848b008607a42bd850711de149c4a5457b92b2262457f88fc853716a44fb8039002e2c546ba8acd0a6a122c0f486a10536220c4d38959133e26cc47e896b15de1ab42b288390e861f1c2bd8c0d02be028c11e429b8b5227dc5668735199d0a6614d82988e6b1a842d489f7002e14d401c8b15091607a46a388390e861cd44a7894712a20cb44354735959a16a44fb803913d6005c58a8d750a6a0fdc08f850b0a1a122c0f4849708d228bc165829d107220cc41e87c7140e1e1c3f48a410a4e21f447988eb065a1fbc21e8445159219fc218828f0e6a0a32293c0390a6a16a400b8a2f1066281c41c87c713ee2c5424581e908d209c468d8905121a1fbc6068ac90146185c3f581890b35047e4a6899513262cfc41c8833053a1f1c50387870a4e125c3e382cb12de262c463889708d2122c54a8cb10fde19fc5648a35051a07ac08f452792de25f4245842d196111664d98507130d0fde56685350b522c54234801713d627dc1fb896f129225e429388ec87ef00e456685a9162a11a46ba801713d627dc1fb8459129a262c4ca8a95167e20e446c87c70fdd11662d489f7007227ac00b8b151aea2b341fb846908b2256447e8527827e14f459b87e288b316a44fb803913d6005c58a8d75159a0fdc23484590f8628343e38a070fc620e45a78d231a8e2fdc5a38b09111a218c0c886771682240a22cc5a913ee00e44f58017162a35d4566853507ee11a42458527088a11640518845145609bc3554527910e0cb44a388eb18a6149a443c94f11e6314c6914459887a111433b80a30d960b1c44382491036285c64f43f788d2264c4ab89b3133a122c47d8969027e14f43f287e10f8e281c3f78af0802f16a434a8485002d07ee5c589b2802f27ac68d8acd1b5216a434a801708b214a465f824c802f16a44f584b71a362b346d489f7058600e425a86a107ee36d41268189193e005c1d4805d03f536d601c85a90136358c0c4812f0491026e3f5809b193d2e8618b8ba09a731eac5fe4aff827e10b4517897b107220f43e387e9087a150c577840515fd2d061a8835d128e00f41968b409a3716a44fb8821904223a4498825f120532c64b789c11b4e10f24eec931053a250a441c88313651a3e61c84410b6b25a4196899c80731a3c6ca85a9007200640b88bfb0cae2f842da89dc8d1f32c42d4803902e2162c00c868f06f22f844ee4cb1807205c45fd85a913be34e432b84fb017a2c3a01cc039196233a61b18a2899632c1c01c86571b6d2a464ab84c3129122a60fe8a908dd724540a6c27112ad033603e821e807316a401c8a77029a03345ed800f11520d740fe86eb0c2202dc58a845b0476041c05046ad853a1ab237bc4890d1d1bae336866b0dee2a82066c5a914ee31bc4fb8079019a087c67486eb1a361ce45508cb0829b16a401c89f70b3616743178633195a033412686eb1a361844175814c9a37039c68d46eb8a3e1224230414d8b52161c1ae8a7718de27dc5508d330dd6)) (q (ReplayFast.packedGroup 6 0xa5c139891312aa09c447c42738d1620945158def04e61baa6f7c8ed11de30ec47d44ed89da1a2c4128a2b1bde09ce1608273152137c648484c3120d37be47d8c8384ee2452548ca91129513b64aa89af053a13b23b5c07b194513b64c28977135e320c61d410b89da2cbc085876a9bdb23f45f6c8eb11e2379c5f64da79a56369c4b74deb95c21fcc4a34de982e205726f3c8f10a0e23ba034c30700d20c0229ac5351329379655b8c75123d353e30b8dd097df37945f788b51b1e00a441c87c71a9d37964d98a670d0e250a6a7c6770d0e353a6edcbf31245375e51b86890f761a2a5b4c38f04162da2075c0eb00e5327e67b8a53816e08ea313c9a905db23dc13b8910818328344128a9c802b0bb40608015168d07d60fa82b118ee09220fac24905fe07cc642823880d307d4642406780ce01a431340cb93421a6c2b280cb1305077e1fc81de93a700641b1809687f30fe46ed424793a60ffc6af8246903732d416f8c9e87f326b4343893f1036377c16f8cb50d0626a41fc89751bae259447b847314a6169464fc59d168a091e1238ca294a71a0c4d485c507f225d46eb89650cee19d44cc8a59052e0ad44d5806f193e294c3f74ddf91ee334e6f28910993f0fe44ba8c3b103e2e7e350898290370fe447b89ad0d0e24fc34189a919a6377c2448ddb0496092440d8c7d11aa2444068818900e632140078b41193e28a40b98b9f0676017c6f08de584e2254a6f0c2b305f9377e1fc89ad0d0e24fc34189a91bb61a542d283f699a726b4343893f0d0626a466986951bbb16541244ddb99fe24a2669c9ad0d0e24fc22d86131036334a1fccddb135a1a0c4d483f90ac61654343893f122223dc1388249196a254a1fcc9ad1bb6377434189a912221214343893f1bbe01ec03e840106de0d9428d83f915da118c039824711ee0c7419c826b12522d04138895318d6342464282fc9bbf26b46ed8ddd0d0626a42428687127e377c6f0846301a226b4343893f1bbe378e46a800e9bc3334c22e86129bbf04cc02b800f0406168422e8d1c9bbb1a0c4d484850d0e24fc06784630b2a09326edc683144a26a26ecc13313a5375e34185f113512a9e25c832d154d043e18382ff024e043a6eac959132a245c5e5896a9ba725d44bd8383126a351458e4dd186c616626b2c6750d0e24cc49f8d6512852a0654085769b9f23ac13589049b9b23bc6e5c26b12113726138890a9b8f34ac55e843d069e23ca2b0c07b028a147c2b04dc5923623a46b988e49237246c13582671205246e48d827111fd370e5898c3a8f4726ac4ab88fb1326004c4b442bd857a08ea367c8450f52104c36787a29027255c4a48813129930a61c98c289b8313bc15c4b0f961e25b26d0c95d085a256a6cfc909085a241a6aac8ed085a23ba279c45f08c613cc0988ad508a533666aa897a819712e434040a1814201ca01bc0cb006d30b66cf897a952b08040f9866a83ef36840fb8588873b0344067824703160624582800f00e62a542cc8d950632044418e8c77073a31ac02f8b0d05f92a566168073001e2a4c64085930c762e7c2008c05152a0cec22f8c8502e631ac02f8495028e0bf2616c073001e30b419b8b9e8b6316c466c4a33849628cc0928b409b7f0b846df8521195d36fe28e86369b7b243c2ed890c9843308447f4a7d8d06012a15bcb4b056e29f21a7c34f11d936ee1ce8db9997a36de1258db591aa34c256dc4eb15b51c7e38f80129b630ad46d2c6f50d753646012807f80fe117a678c01919e1362e6c889469a7f0cec02f4af18b4a1f12526c953149a2bc2330c2b5147a198469f823a83ef07dc6c2c1d3043d352e10f866c816f02dc03944d986ee1362290c5211a951b8637085449adb0c0418381f50441354e4838ac998462c6c5644d4b8a46003a6a3ca1f0d2212243824d399a721f92691c47917f9346e138895899bf049c092824e8f671ecc3534b818c762e0265fcc2312b1328647e895904e2245a046c67b085a25f44c1898712ba02344bf468f8fca1f8c3e38a2b0d1e126461d4c9d930602cc4bf4c5b92ca2c644cc4c538a5a003a407c80f0a75313e49488e51246246c009891c989726544ac89ad0027104c0094c418fd22e9205cc0b900e5305e2868d84981b25ec4b7896d070617ea5ffcc8318e12d6e63b830496832c340a54b23885a11cc61c843d191a02b40538c4085ef12f43d98b66840b1bf45ad41af85ee32920c3c00f030e06bc31e82048b030d8c2bfc45f0a360eae231823308bd0746069846903a20ef42d18c6f00be2aec5cc883083a3034c2348b410b4e20c45cc82bf02e607445ff833d075602ec11e43ab80e606b460b42bf958232720e8c1d101a62d042d381730b1a0cf411e805d01a620c423480bb089a01cc60b815b03520afc1b28225001e147c23081250ab50afe22f85a10a3a059a0e8c46901a62d042d3857f0b02303422782bf01762c8c1ec81d1182e01cc669831d08be0fe41d54c1782ba06242ca8db108c52d060698469157620c45cc8ba90bfe303405d8b410a3a286c22f8cd306ca05c4650858b00ba1134112855b0ab204943748040981b114400e8b22975316242c38173068a017a5ccc0bd09da11425a0c0d3152a33dc0394a9580320cf454a464391fa186447a425785a6132a069c7bb11a22d04234846308be04c428d851d04ae) (ReplayFast.packedGroup 6 0x9a448b8bc7135909a65d88507174a227443883f904d1040600b8489091637b4234812b148224244c1898910d2224c4ae841315d2142c0808bfd0f521eac515880d02ca305a080c489091611a44ae86a5090a327418f80170b4a161c2e886a70256005c2428489091611a441c883b106620f43e387ab140e1fa45208c0d14c637b41dc8677085e10c46cf8c2d085a36845bb8c191306224c209838f04e6150c2d2873313760c7c194813d0b16161c393870f02be174410782a502010ee6234848b0912121400b812b10721f1c41e87e9181a37b445886a5087e10f4051831f0476139432643318a0e12942fd8ba507720c341ef833113c20e62458c02907ae19dc55e892f1242247420985fa8a03023421f412b8912242c47889f7090a12244c7812b0baa26342f28a970ba21a9424585a5180a161c6a381731a16206c124824b02b20344640412b891212144b780170d4a122c23486a710721f1c0958c330d4225f42168501196219363828bf08257122424280170d4e20ec596898f1216122c23487f3129a04ac28086a112f9140635388390f8e25bc2168bff087a32c405189cf063e08ec272c5a50b0e0acc2ff412b8912263c24280170d4e20ec596890b0c9a081c3f9894d10721d0c352848b1a3e1a8c24484850b4a376c67b881b180a0fec12581730f220344067858716820cec6f08500802f1a942428489091612dc29a88b1002e01bc48d80ef0baa186409584e511e2242c3b7894d13ee0fee1fd8b2380f62376068888a87f72d041fd8cbd1bc50fee03e852506ca119c63e8c8511ba2c7c1fd84b5013a2e4c46648dd87ee37842d28d8319ad04ae09588dd099a2b8e4788a4b84be242a48dc489090a246a4fbc26b1245005e24485a9002e13944fb8d2892371a8445848dd8d4a14d40958687116200a402189750d4203bc2ea8dd289cb13343528489090a14d4458848b09ca23740218975123633f42f286a101de2ab44058be29237133424284891162122c0218975070612dc35286a10b4a36240778d831a8a175425a8b59013a09ba46ec4cd0eff241c476826b123d18e605b80a08a8b18642a044f5856a01a411c40f985a21ccc5f580f8816b192c32a81bf03ce1c42000c0b5000234120d6cbfd06e60c7c1a8881d035a114a0fcc1f9149619b222ec90308ba09dc4aa445d88ba25344ab89530e0a104c34f894b097a13d430b863912a2175457244f592ae253434f894b097a254c2098479120600f4514835106e61ea4515869d0581117601c891a889b2d3415d8b4d02e608fc5a6817309ea0a84226858c87af260c47b8bdd125106ae0d585ce82930524175c5450df637120d6cc9115c635620a4c48902921a4a0c3cad518ae0d242294149891205244e184630a36147c2a4800f165e2b540c588d511ba16820a4c4890d2a12240a48453089e1bb437083630b2a06b403941498dda12243ad86e10efe0c5c02e84e9079e0f5c59784db00e62c8c28d851f08ba34740a482eb030d2c8e2448b990eb6278c6778b309573122450f4187830e1a8a2acc05f158215641e7844e91bb080c632485b8bca2b1a40bca2b147e2b1c6c6894884a7094c472825f123108860a28301060a0ac4110447f89862c8a140c6bd124a24a42f2881711ba216c140847f1b1e1a1c3ad802890b724942f288af110a216c35e8469177a24ac341868b005220942408487147e283448f891d11ca2ae42578b9718792ef624284891bca248a40bc9250d7a20e43e38a37102e11a4345892b090a122c244891f123a00a449184cd0fdd205e47f8be711ca205c3ad8dc4902f20f43f4883b165a20e43a18925125223fc2f286bd115e221442d802912461f5c33a891d0aee2b840b486210c3e1afc162447f924a179446e8817096e171449184bd1bca248423f84850a4a2ef465e88d4972f029c5cb4e018d7a077a6ffc5030ac536be51f8a2b0aea1a9c18f8dae8007130c0014dfd8a362a1a43cc51f10f1136e01384da9bef121443d4c538a56314a291c5231bed167e5768dd1019e167a6fdc0d108cd167e2cf818b0a6d37e62948525001d36f6352817880171bf4549800b1b7937de1728cae9beb1bf428d851f1b7b2a4c007821b0cd505e66fb8dbd1bea09c40bc8df71bea36f413b8d770e6a345a6fbcd17122a23ec1358277125a010c6bb4df591ea176c4794df38dfa31ac18082ff028e087402f45218a421b626f7c51b09020d9422f4d9187aa0d22456c8ad04910b4628882d10d95124e37684929aab122c5df835d0df63642613c46b184d27a624789e8994f1bb424d4837863e0dd20d6c4db15821a8c0b781ad02b907fe349869504921b541b181ff0ac616842a48836990332dc2e7417582ae05d22f3c5e702d2305263dc189006d0b3e31082cf0d91046628681190a792ec62868c7a800728340018c388f3316245d48173017a114427a8b390d45157655b87990ab92e8603984548ed70d74243857e8dd700dc073c0e70141089611283f10a36117a276c993082626aa1cec2710026242a09cc43702710ba600c8ba081771a1c5d84073817601ca073c0e700e5033e06780728127024c03942739b3e36845fe8d5480af015c62a8ca680af09cc02b824b01a23154007405785d2015a139c07b00a61a7c3b580cf00e61a741af845f0d2e32042348a291b2a0e7427680a30476))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c23c8137066220f43a181690fd2101c5d88c69139103762d28c130aca029468b85ad135a245c4b580dd171630cc57a87f110762cb464940dd931225ac60980dd0fea1f2c0a4897b185a2bbc2618dad087903764d681bd082e25ea052c5a50b5a0db437083b9069a02946088958814b16941b686e1182616b41dc85651a2e0f9c44e887111a623dc4b28911130626b41fc86250c460fec41c8833107a1d0c5038b2910c2101c16880f902c605a419187370e4e1c4c15584c902760374052873087f731c40a4897487cf16941b686e10b5a0ee430c82a487731b846098d1713422694487898112a2269c30f862110b6268437089a712c620e441d88330e862cb45038771151e103c1dc85750afa05a41f3867509920b4469b43e78ace19ec467886f1136279c1688d370e2e26ec3dc87df0732037425543b992c60cb40a4897286db169468b85ad077226844d2899712c6243c4c0895106da26321dccddf0b4a16b430d861d07720f6e4a68dc911e10ee61dc8915121224144868903097a006c41e87e90026238a1dccd17199e0ee425e894b04e223ba1dcc3b9129e252c4a388b7111a006c2098839107a1eac3f488e9174a0c541ebc50913e50ee613888f311de23ac1b6c01b0826359a1a7c48510a10a961a785a50b5a349c15286a2869f169460985ad12d6269c4d685c5029225ec0de89cb107606d2152c2a50d36183c0138c62854b12dc34f85ad0d36304c68b860f054a2bbc43a42a5896e1a7c4d685ad134e159448b869b1366136c2718af50fe220ec0af816b165a30fc6848dd483ff1a7c34d860f054a1a5434980270e0a113c5c384e31a2201cc2278695096235e40ff43319a2e26844d58aa916510a9624784db0d29036e2d289d281af185c67440d591fa251412f8916811f040434f80170b4a362423485f10d36360c4e980d5160235ac69d87910c2a1a9c25a83af107220ec419883d01b6023c3d58b2d140e1e1c3f481e506a20c345f78cf1156632b40f080d711fa25ac421891681af035c49e8be31265035e34382d305b62d5460c8c0f054a0a9c69b40d58b4a04044e9869f002e36242f8869b1b060c7c01584b5013a079406b883301aa281c186c939132a30cc4e240d78d560a5c11d8b2481ab1a7c00b84690be220e441d8833107a1f1c3d58b2d0ffa281c3f480d701a9079648888f70257097c49f41018d3e005c23485f10d3604ac143803f063e20e441d8833107a1f1c3d58b2d0ffa281c3f481e51982035c48888f712ea380413884450662254c0518100850f005c0038485007e20f43f48833140e20ec3fe8b2d10721eac3e38743091204ac352848b08d20a1c18685a51b1216945808d831a76325c3c88331096a2dfc46686131a26323a198c5a507f6351a186ca410d4a349c6de837b160e1d3c06a834f17620c346a28d98861b0cb44b1861902a10a1e35289ad122223dc4ba89651c022684138895307f6027c3c88b011b7a2664134c32d10c10796352831f01aa26b448888f712ea3804138844512a6028c1fd810199da08ea06aca4102020354447886512d6256c4758bb10c3210f4222867b0cee10c405685c918320e3c0d08b8c81ab2904209853b0a86046c1348881122e238c48386190a1610f422286510cee10bc06a81e513ea0db2134c41317c62ff447e4101921e2f7c6a140d78d4a17442ea8d17121e2f7c4b188f50b4a00f441b8586807f121424486a509161aac35382970ba21a841608b251a2e0fec11d85a503ba161a003c017090a001c4b6898301ae2abc01f89810fca040206bc48b000e25744c48983090a25b4095883b107a2cb43f4810119e6260201fc469000e260c245895d121204ac20988ef007a1eac1ba831f09121a942428c9d002e035a003c12b002e1214244848b08d2001c139831f007e23f46f3834f11ee23b457488f30fc628ac06bc6a70ba22c0201fc469090a122c24480170256001c01f89ad12ea141c09b87c718720f5c051823b052e30ec41e87e901ad04de3f28839108e1aac35381c704d100fe23484850916122400b812b000e09cc18f8413007e25ec5778c2d06520cb41438503061a1f9441c854318961aac3538137052e17442c685870d1a01a2186c917007a12144bd841308d21f1c3d58bdd18720dcc49780a306a2014c11d846704e2033c4ac831d0b4a0acc69e4287974a1f943f187c70f5628ac3c486ab0d4e2abc0e38286807f104c28385fb0fca1f8c3f087c70f5628ac3c48a070d561a9c557801b038e17a414386770866367c21686c7007e187c3cb879f06290a1e14b8023094e129407b830d066222fc143433188262f7461c80a3047622bc47f8051007a1ee41b983e70731001e35284f712ca2c244b58da112b623ac1dc80070fca1f8c3e38a2b17ba30e435584991239001e29e813f128e14ec2058411080a22ec432888f063e13943e38bdd1872247405180a7047608f414b8c6b02be30ec4198a070ee212941c683db0ba2001c30c87930cea2eca003c30d09ca1d0c19883990aee1ee42b4800689cb1f5441c8aaf00360cc21dcc273111e25945848865117625ac6d0895b087a1f0c50687c7140e1dc43f18839169e129429d86ab0d4e23241ef8647038e2f04366427384e623b41c189071a723032139c42d087a1f0c3e48a0d0f8e281c3d687e3107237b435586a7038e) (ReplayFast.packedGroup 6 0xcb450a87ed0fea1c343fb87cb13b2150421e81a1034a0ed41ca84c50e4e1c2c05388fc82c71a942e281b482770e1c4df8357197a04ae46a8249049631ec00740d78d3e1a6c4d9408d8b16055c5bf403f8256023457e8a27011a28940958a0101ae00fc6d388c1134e229443b88df12d630cc4d9853511fa25ec30e861b08262abc41c883b107a1f1c59687e915d2150c08d813d0e661cb43ed8515085a3234393808f122d04ae01f812b0d2e3282095cccf011a185c6e8816317e2287c2448705144a1a7c6d4859b09f6055c39c80d7058220f43f48197027617546b78057025504ee09d88e8825720ec596812b1af623c45e588e2832f25444b1898d002623d20b1c08d0d2a023430b859908b6058c0cb808d0d221b54125881482c7023434886170b32116c5288dd1091211a42cd8a250c52065c34b82c30142028c0b14197807e32820b1c69f0d2e1b546d48d170496058c2808cdc82c728343e387e310721a9c3d1412b827615ec2ea812a827711744a3412b8d5a20f43f4839d1af5048e0578a1281bb1c144fc40d7811a23dc01f89ad1182334a01fc08d144a023401f80cb1356280434d812b0d7a0fe447b8d450d221a543768469186612e42838a4c819700fc35e81df007e079406586bd011a1a5406b80dd09160d2c14340dd811a353a06bc08d0d4a1af46a3808d19ee1a4406b80dd04760be4067824a81bb31cc40d824a807f1864487808d0c3200fc4c68a2701b9032e0468a24807f1864065803f121d032e0468afc807f023435e86430d2a11a430c80cb134a356c5ef803d02461ea43d387ad1456281c3f385fb1302289401f408f841e17ac56f403f9ab614c430c80cb134a1af46a28b61184e00fc0478c1e824718645ef8d5b011a1a54234861716d60dca06ec6bd02c6190a065c6bd0c86032c60886191a19032e500808d81ba04ec065808d024605a4608412381ba048c30c891104e223da09dc08d0d360374095842d1a8a04ec12e8169890a27fa09dc0dd0c320374046869b02561af42d685a5085a35140a48c330a0e23dc6ad8479090a2444469889d086610d433b867b182627fc6088a4d156212dc25f84bb108e318c010874316c904ae4c186191301032e06e8d450276032c095819711e904ae06e8d450276032c04686bd025630fc33e85a5182616b46ad861911ee24442398168825703746a2813b0255065e06e86bd0b4a304c2d68963121e19f4046847304d630fc0b4ca59056a058e1388c108277037435e85a5182616b4046869b07f21afc30c898112c6190c02a87751319032e06e8d450d7a169460985ad011a1a6c0958c3f0196268444d886f119e2604487896311ea0cb4239813b147e28343c785e70882159c2b480a70e2610f405684c10e5504ee06e890f0b5a258c47a803d08e61af42d28c13065a02344d086170ec21ea41ba83710c920d442d0817b04e20664608815f1b45032e06e8d450d7a169460985ad011a1a6c30c856510e2234c47b8983122225943c789e508e600f419687a90bbe1774065868107c213140cb412b846233fc06e8619039503e625c8c5a81bb037434b808c81bb02343ba89a7135a169460985650ba616b44b58917011a1a6c4c48c3308262a9c4bd88fd08f22a344ff89591baa084c38f880d096e2102059ca3309ea0b7c5a040a5891223f43ad8d1a811b023434f82a50b4a023434f8c13014a0d3468b85ad0c3223dc4b289110166111c4308929065a25d424281ff025502ce05286190b4a023434f834d0c1e009c68b87f513961ebc41d80b30d4e12dc631806e816702340528619122216b44b288f7007a169434f8c130c1e136c28b89c31a8a0d443c240a58b4a023434f8c131a2e183c2d689a1134a269c052898d09b6351447a8963065a243c01e84730912145c4e1835106e21ea43ad8816814b02342d289a50b5a258c30780271a2e14c405284b718c603ba052c9a10d3e269c310890f119e226c353883d14561fa43218479174a2ec436286bf0d9d02362d28d170b5a029404689a511ea265c4d0898112c602cc4d380b50b8a263205ac4bd0d4e141c620883c816726043708851112a263435388390f8e2c642428972811b02942d28d170b5a02344c3899d1b0e25a41a686e113262a9c1a78978811b029417985a51a2e16b406e86e1011a215c455891112122414486890b0aca006c20984bd107620f43f88aab165a1fa419588e3016a11e45d3408d81ba1b842d28d170b5a023433d85650b8625fc4b08999119622644c582f70c3618745b384130a1220e438b87ab0f4a0c54479408d814a037437085a50b5a0234447896512ba22ec4af8961003620e43a187c710a211a447580b3090a256a059cc39014e02b4568408d814a037437085a51a2e16b404688f111de23cc553834f11d9023630b86e30dc2169407c861b0c3a04ec046897f144602ca046c08d027711a4428408d8dc2169409b898b027609ac4918851090a314c22b896f13822e14046870d01461faa09dc6e10dc61b64170825f127104de01e8413097a2abc41c883d0f561fa41b98bfd0e9e2e94520830b07ae0cca07cc99913061b844c78aa7069e25d206ec0a50b4a345c2d68c130aca037430c86250c4623dc4b28911130603e409b89cb10760fea09bc861065a1d6c247897481f3234c438889d1826345c61984bd16ce)) (q (ReplayFast.packedGroup 6 0x89c11a8dcb000107ee5158ab70d4236f20d3ca2b0546069c2b78a5b103e263c5018b9e834f28ac1518bf31406069c4bf86a1103d069e51081618ef628ac1518227046205840d381fb0416306c4c58ab70ba231b40af89cf0469082e0b08a2b0ade069c15186a5041507ee0d381610d7a28ac15186a503f615bc105c6a11a5d07ee51582a30d5625c400b8a1e834f069c37d8a2b03f6296c37b85a919fd07ee0d386fb17e223cc135890c834f05840f38a2b0d4a08c44098a2b054627ac4a98b730d4225420b0c1e714561a940b08a91157d058651581a71456373437d82a317e2082c52d81610b521bda0b0c6bd14560a8c4ba81fb10e222741fc84c302c21aba105ca2b187625c20d3c6a51b522afa0b0c5db0bda17bc0e087730ef60a8c1138bb51476159c2b98bbb034e05843b441fb94562afc2168b031be1079e17982311b890706453826b115506d62e886a6832b102c282853a823726b44d9811b0bca07044128a2b032a14d459b4195936626b408d85e504e607044158b2d1362082c4b581b5132a2b7c4128a2b16ce26243d68a3f03f6079c4d6841308ee26cc2f282f311be21dc53f8575080e06fc1918209053e1c443cf819506e60fac199420b936626b408d85e5132a07044128a2b16ce262451f89b1050e26cc2f2848303f615d418f844f096e2c820fdc5650d42269a0e0c9b1054a265208dc99f0382174408d8b2703f5035e241804d08a62074012807300be0d5406b41fb8236267c4d981c1198226c429a85a7132a25ec23685d10b0e0c7c41486a11859046e0e089ad04e626544d8896b10c620ac3d6841308ee26cc2f585e911be21dc08d84cd09a61cac3cd8b790586245a08dc995136225ac431882d0fd22094515841308ee26cc17988df10ee22e42a1811b0d5603f438a8753197205020e0c995038207ec4bd89b3136226e454e41fb8382267c0fd89b313622654105898916ce20e451b886312d60c2c234804d103a13f41778b26861726544d889b3041626246c08b6685df016c4d886830bfe0f640268d408417267c0e081fb13621a0c10586a106163504271804c841726cc4d889ad132a237c4528b2712d611dc2098a4911721a2c177882b105a2cb43f48917036a0fb42a1820b02360c3a185c1fb13621a0c3508d41077e18520e0c535133e07ec25b81c1009a25aa177c68b140a19520e0c99f0a6a07ec25b844f08d226cc4ca84d109a6133413982f3136226b446f887708261a2c412882b14562cb43d68adf036a079c35481c10e221cac3cd8b79058700f447e41fb936226b44ca831f058607ec29a8d7d068625ac23b84130d1620ac59687ad036a2db41b542c3936626c416188390d4d0b0e4ca8a3705860d0c431896a858728dc4ca8a9d12f50a1e4d8828713290b0635d8585017a0a82155c34106fd0a96345828788f623f213ac569045a1d52139c959136209d447e421383f61aac4d941ff8bca1a9c4198a0710721f1c36386cb03da187c08e89bb0f2a07fc1d98327073107fe5558443012a1f7a0e7c2b509ea08e45a080791909072665e83f6832f0b1c1fb413b8b6633dc50f813b012e0d5c1bc819706fd04ee2d98c0502e6289c50f81c906fe04ec1be83d30c7628a20e4c5b319ee0d0419b8c6b14a6017a073c3ef01cd02962f880a481af0f441c240d590721d0c60540a5814a2b3434c80d6814b029406a41978bfa17fc6358a52814b065c4d98ca1122e0294577885d0e7624bc0e481cb800e287a052c197014a14d44d9897b12d623f44ca8479039e072c49741cf815e11143e387ce839732840cb80a50a6a26cc4ca896b11fa11e40e489890e6a09ca0e4c6a10086035a0cbc91711fa03540cb8d1b0ac6140c242846301a202944ca896b08f21a4c43d86ef135a035c4d98413196e287c5768819133e033c0e785e503f607220cbc351090a245c47e80a5162a25ac01e899508f226b406b86a113121a644d98197143e267a0cbc4131676006a0c3c4850ac6118c0988186814b029448b416382de057206bc0d710762cb441c8743134e26b401f8917032e267c0b189b303272ca40c9822282c7269c0cb899f135a035c41c874302c6072c4b581bd029225ea0e5c49302c7269c4d68197133e1a6c4c485650ba626540b18aa712d6122c4ff8ca0832f245c06b883b165a269c4d6803f168625ac0cb81cb132a16945008cbe839700fc4d380d710762cb448b8b4312d62bc40cbc9ad136617540cb860d036b26b45708994832f26b43f9895881af072c06b897b032e123c3ad81b48397035c4bd8ca7032f035c4bd899502c623f40cb87d3039625ac4d68917082600f423c803f134e26cc2ea8ae1101a1eac1b9835106ea0c7c4bd85a51b06162c5808d3b179205c43c88ba08397035c0b182ee832f269c4d680d702c626cc4ca897b007e267c307801b15ea262425b8917032e25ac2488d71089d065e2ea8ae1101a202c3a1875f155a24ba0b1c1631941052e37782b505fe0c1c0938c450295058e54689fe81af269c06b81630396065a0f2c43d063e2c020e5ca011941065e4ca89ad05b226ca0b1c0d7086e16940b1869b0b5a349a0b1c9a701ae16944ca8989133e15944d685d3154e27ea06bc43702c6035c4d98989185a1f142d289ad007e065c4cf412388e6048a0cbc9a713f615942e9843711be21dc4528367037a) (ReplayFast.packedGroup 6 0xede016804515a10ece0228710873f01140168512873b00b40228bba870f00b40228bea86fb011401684c682a30114016815086f300b4022880486e300b40228bb286db00b457b4021805a01140104279808a09e214fc045053d0b16016804505890dae01687de813300b4022809886ab01140168bc0869b00b44274191805a06421a5c02d0e1d0d06022802d17b10cfe0168712866700b43854331805a01144dd430f805a011439b430b808a00b439942ef805a0114396406b805a011403542c3808a1c52156c0450e5d01460228050854b0114395427d808a1ca2139c0450e4d09b60168045154908f66de86a6842716ac3b541ff958228d456141c99582123419f41c197022b2a0d9c935161e1cf20d3c02d03da2d3c38e4199808a00b4261842d0bca1ecc3538833140e1dc43c981ff094d054e28d851f001d04ee48389091b3e2f5a07bc2e3001d036667d86bb043a2d32046c481057d02065498080805b00b4440403386ba1ce42d3863f0b3a32cc5ed402d805a036444f402f8a3a03ca016c87d011a2efc447802f113200b4019888101ee11a42448485112e2244196826b06e222143d48043147e22740de889b0d3a1a8409c889281ef1a4c046c08d0dde03da046c13b112e00bc44c808d090a122c43e888f114622442668c27113a1be4021888d04ce2212046c08d113a220437c888d00860994442408d9102023444686e3114a1f5c43e888f114600bc44c85e50c8a04ec44b80b508f2224c3a787ab101a2b84350803e82771bec07bc88d11020236138887c80631754417402f806200bc5a18a1f08d2122444b808d11261a7c45280f7110a00e444e813b111209143c187ad0e9d04ee07b888500721694512808d1126287c24486a102021a6c45140f790fa09ac440408d90fa0234444825f1101023650f8489112e11a45a1888f17e21694016803301ee0dc43a7831f113a2c040218657011a2a6a07bc8810b4a28944488a1f0912225c25c842d092e21f423487a9141a2f7421f8271110a028c446803911822a2400388a281b309dc43e40c3808a12f45b386ab094a129c0e383b701ee3132044c4a704fa1b2a043c5ab115102160d389288107309c499406580362582031c60105722b6a030c483157501263058db0808b01144554047885a1a3a022c26d008e01940248063008a018409d8d37010a1edc2b280c302be021c04480830b52234c01f85d31502193a041c047009201840318065008a02143db80c302be04ec69b86910d2a070423488c701061d843b28a3f0fd2340c59488db0d361b6c461850711bd020e061815f010e020c0cc817b0d2a11a4023804900c2018c0328045010a1edc061815f027634dc04180890b3a166c1ff83510c2e03641b988bb0fba229c135825f04e222bc45981c9116d036604380890f521eac51f880d1652194c46d8acd11a50216061815f0276021c0418089010a22ec10988d70b4a054c469803f01b206640bd86950b3a11a41a881b30819070618586fb116d054e10988d7007222bc1328bf10df222da042c0c306ba054c5a185a71706167430b8a930c5e18cc0ab88df10d6235c34180850112034450c853713de01dc46188c7117e140c25c8a4e82a7057c46985a7010e020c2ce859902f6185c0cc80d98ece1032061c0c3058622ba061c23d0426235c45380c308d203643ad8695055a16b445d40d984e222da061c21311ae04ec06180d90086234a06cc645007e1032061c8a70146084c46b804700ca0124031804500c204ec69b8083010a203440587231456036412f8271018608e445988b704960a5c15a82f911b62fc456b87b682771a6446d827303820c3c09d88d7010602240a982ef0d1620ac59687ad054a0d441b9835d11750a965fb8599054a234a177c8d70ed622ec23e88a682a7231c0a9847b114d054e463868b105a1fa452084bd05dd04ee04380891182010c513869511a611a419887e50fce1eac59686550ba21794465813b16020c7c0a9433188d2231c00b8a408383070445743158bea2f3c31586a10b9e0f2455a8bf684e71a64139430f916e0c2e13888a6858709ac4534273808e0124030806300ca011413987b7010e236c16188c70426235c2d485ad11a622ec2f28adf101628ac00d82ef8d42230a161c8db04da011c024806100c6019402282730f6e021c04485a90b5a234c2f28655101a202c3d58a2b058622ec234848f14c90b0e3ad8ac7116d0ab64638479114d0a9630b840c850f034465b42738b4a09b646b821384ee229a0d8c1b1073e173a105c47511f907ee02f8ac11471000611881fb000223e4000826b122507ee1368c2083cf227c43989bc82c309b44874001800205845158ab70d3a36f2000c0010149058650f81610d3e005c41a41c59abe37620b0c2a30002287c0b086e10d4a20d42428da882c328ac35284890425000600081c50df6126c0b041c5838a0584000848f03ce28ac4a98ab70bca1f320e2c00113d205820d3c23104a6240412a88e280032fcc0d380010b5e28940b0400194560a8c35584b7156e0f0c2e882af1406069c322816103ce07043bd82271b7a16e4000894f12fe21b437c8c4d038a08d40518455004e1a42000ca2b156e36f42dc82a30d560f0c1578a0302c2070415681fb10d21cbc38a876d0e7e00040b58908800310dc3b9877b0546))) (q (q (ReplayFast.packedGroup 6 0x1444198403b885a048a01cc5f101da25a409881d70206059401c899d008600ec2e28cce820703b40818131008626ac01c89790b6a26740eb89b3122a171435089570dba2692081c1310086075c01c89b30d42040a01dc9ab12f2264c6d4803b07d504c66678df7199e075c01c813101da05360a4848508ee03445a0814d08be079416e8b1f197a18ec0b341e5890a03440a6845f172a23546cd800f019e2d4419c8d0918d6017c0e982fc829b32d458282488263245447d825f128502fe22f846302620f0a01cc0bf10ba02fc01c8c9a817f26ac5a18969122a28844bc8ab9132611ac27688fb007a02fc59687ad19c20dd41a8831f14522c0430b87b4817f26ac5108ab9122a23ec0a685a503ae2d0c4b487e710920fac0f2894310361a8405f8d83096e0f9a0f2c1d713661a244e286a100e902fe3f381d7168625a44d58a2115720fac05f88490f92245447d814d0b4a25e44c9846b1366206c35089a51b06303c1f38677013e1e440f243eb932625e46d4845915d102fe16389ab14422ae448a88fb029a16940eb899312f22d0c4b489b319961a846c183e7096e027c3c88ae916021b0c1ea8a6718d602fa1f3c5a50d2a1a846c484b516c6092c22d88cd145201640838bd0878b11cc507844083af17c46ba81d68787339462b8c58871f1b7c3178a470db2115c54241d7878a075c4b4838f07861b844d584ed133a24543708993096e23ec23c83e70fea1ebc3df43e78ba6218418f8c62878b26ac4b4838f0dc2264c34e803f1a2e0f9c0eb86e10fce0d3c3d141d7935625a41c7899d0dc2264c47d84790d3e36a44bc81d70f92272c0de83c38d3a26921c7c5a51182333a1b9c60319e90d7e02f8c6b022608ea132cdeb15c224120e5c35f16b9064e595835d0a522d1209ec165027a1a5c4c3413d82ca1a740e58983027a25fc2f28909007e064c3b7894a8327072c01f8981130604f44bf85e502ca1b844be890904ca215441c883b0e862cb40c94265869e05920e5c043093105960b2897d0b8a0f0a0b4c62116d105964848165124205a4132894a82cb05940e54169865225b40b28df713050596194896d0fba25740528169130e0ca40b2896c853f202c4048a2b140e0a7c5bb830a82cb104c09e897f0bca2424434848511de00f423c808f145636bc3538215041219d425b84d104fa0e3c227831f06ea1e9c3d58a07101a2ddc570861f0661023e23c803d08261ea43f1880b06e62b84047816506a20fac6ff82c482d30ca44b6816907850ca64848329126e097c47743298a6210dc19488ef08de0f0c39a8987027a001c64e86950b5a25721e1c8ef121209c44a5439b800e310a194c4990a62124c059894a864b1a7401f41cb8086260a09ecbf10926252c37789870dc6029437c813d0d0e072a09ecbf10926252c37d897d0dc6029424d850d0a1628844b68b4312ba11ac37c898308261bbc6d4898710d224241c783c306160cc441c883b107a1e543e38b2d0fd2150c192808f04e604f44774325965a11ac20985e9064a0ca41e28be307350e3e0b28b1b071d126e510896d17e2124c4a586fb12fa2d0c4ae86ef1b521be44c189870dc6029457487e1140e1cf40e5c1cb126d12666e68920892723bc138890889230ccc0e142bd82260af2031ca5700c511fe2d1831482532e8c6038c68808304a40208c8b0e0108ce15c8da481b330d459589fd0b5618c411940638c021bcc1de85a30572018c06c40b3959a1bbc059447d80a21e7223bc461049a092c231813311c111762958a8688a301f431a8d4a888f01cc22844358826203c5704237846e1152217c1a50739109651e84118d762d3410e810e881b0d8c5e440cd9a6633ec06684248817016430281d313bd0fee3178a9a87df36ac68442e785ce1e821f6ca77152614e400743e7965a2b821ddca1d18a5076e0ed801902ed01d601f8075134502fe125824911aa034458281891bf2117c06780bf06c208ec687844b19f2201a1bfc6eb1609083635382090387178c2f0827281fb0dfc34b89b10a622a2c4c288730ee61e243fc81c30b92300c2e689670bb20e541c983ed07de08b4424884b165a1fa407e84bf093a0d5414a40fd88262e9429f80fd01c2037c10683ba81fb0a4c14a80fd06a90dfe34b89b10a622a2c33a856b0ada1e4c422878903860fb44b341c3930a1fe44ec899b141a14c44398697151626c40e1840b08220dfc2e882a10b9203c433a856b0ada0f9c259820f12250f9e1ce83e686ff26142988b2706fe25dc60e831f085a1eec21e41c38a622a2c34b89b1130a1fe44ec899b10e6070c1f7884910962cb43f4864b0ba22c9c60e87bb0a750fbe3fc87890d8e1b3433a867705ae0b542e68ba307910fb64c2899108260fbc4d786971362070c1f68bb90bae0e442e5880a838717640e1880b10121fe450385c90cea1b1a1f7c5d517362b921f6c8730d2e26c41ce836d07260f9c25f8ba30cee19fc21a8793149e0d2c42280fd013231421f3c27306aa0ccc366822f108a1dcc14a436d895a12a41b684bf05490f865ce8913189225020d3c7e5034d0f5e423873c87a70ccc13941e7861609ca022c04503cd0eee0228bae805b01141dd4003805a011400143c9808a00b46144299808a0a621e1c02d008a305a1dfc02d008a11fa197c02d008a0cba1dcc045095d083601680450419) (ReplayFast.packedGroup 6 0xd7436f807e81b7169401f823d16ae16946de8264812f001c1dd80db01ba025c37186d881bb10dc00380af1b89036e31f8641001e32cc66640af98aa314c05782e70c7e025a057c24b0492015c1e0409785ce02261b28b1f08cd020e010857680cb321c21e4047899a370c5744007808e001c39a8dc4808f010c003c083011204c405286a5086e13342f88da7015e036c09e8007012e1a4c03280470e0a14ec1fb82c705f21b2c366823b07f2191c0518bfe81b7020c21b85f11b4e04c405284cd0d4200fc061823d03ae36f441d883d07f210d459687e906f62194475896317620542057c083086e17c46d3808902620294266850706521a84061823d1072036c3e38677015d036e6de803f010604c405284cd086e065c26540c38202025a057ca63086e1a8401f850d0a16141c266843d087e0c7c051823b052e2ccc4198a070f0e02bc36482c70496092446a80d1142e0d8406740af8cf21b0c146828f01ea025407287490e8a0bbc0d1819d12c632341394089810604c405284cd086e022441c883d0f8e1fa42f880290cee02bc1408123189d02be04184370be2369c09884cd087e371c0578d73024623a2044c083026210dc2668089000e2cf404bc6a502460372044c6a11649020e09880a5099a17c404483290d42020c3438933012e0fe401f8ac51ac1025e04180a50d0e19dc21b8131099a010c48c8c1b10721f1c61240838106010c01440838be2020c098808906521a842d280a5099a1a9401f8097160235ac0da84cb10760b4c5968933127e2f8c49e4097886e17c4098808906521a8401f8d2b014a133418f8097164a20e441987c7140e11144e28ceb11cd025e09880a50186142c28184370be2020c04483290d4200fc2d286a51b0634ac67880db012e0d1c0158365075e12d4559800f03c203e459f89c510be24cc49e8ac5053e2f8a07cc50d0a160c2c2668847108a1f1c5158a630d4e1aac104820d038e34da061c4370be2020c098808906521a8401f85a51a56029435284cd10fe2c5c4238845052e0a8c3e38a2b138e1a9c6b5823b063e00d2044c0830be204c421b84cd085a02242d28d2b14e9022609885f1010602240528507085a10dc26685a501861b1c30b8a290b3630ac0ab80f90ba22c0418f8d2b087903e6052850703da1b1c365842d099a2d9c17b8839106620f41f487710fd2129c08e83310e7a185c0528507085a217c499846b15d2374421e893f06f2024c19080430b860d2c52e89188187020c2d28131014a141c21685f1099a10dc343893308d610f418f85870ba22d9c41e87e915d224fc0218c2481130294283842d0ade13343e18a0d0f8e1dc43f18839094a1a9c35580890d0e217c4998ae9127e030c02185bb1aa1020e09880a5010604f428381650be2133407c815b107220cc3e38a070e7a24cc58c893a82b71be42d486a7047a174431587d10cd22a541e3818d02b6173a07cc1e5014a141c21686a5099a359403281d70d8e07b42dc81eb04a203e449f87c305b60de2128c4cd0d561a9c0e3861f0036232449d892505b60abc3db41eb814a141c3528d65099a20e441e87c70fd203e45748865033225820f2c0a50a0e1a9426680431aca019436581eb03ca20f43f48ae905a624ca0f2c01b03c907ae28380f9127e1f1c1eb41e5814a141c36582d3127501962668847108a212c3e38a2b0fd203e4574806483af00fc585823c810717c409880a5099a075c0f281eb00861a8401f8803138a020a0f5c16503ae07ac2f88131099a1cd41288933184e24fa128c131099a095447b8c2711d507ae05288b51231079609884cd03c9075e09884cd03ae07964228a2b0d4208f20ebc93b03ae249412a88f283af010c3508c1e82cb17c46bd81651276253c12c890c82cb04c426680a50be205940eb883d0fd220cc3c388390f8e10ac0f28c2708d61fbc1968c1916a62ddc21e84450cfe10c4128829d051e0a3407a81eb01ca1d1c19842519262254c021825082cb079405284cd0a0e29ac12b8b190f8e20e40b2425792661c944a34165814a133400d8af504ae059449f42578a0e10b434382db0e4a0de44a387c31631079626688451456075a0b2c04302c9075e3558d2d00862e3a0b2c919055224c2098c5f103ae263c0b2813d0d3e02940f286770d4200fc4c685d504de287c098801704ae24e2137c1d702ca04f421b81e50d42242c4c686770cf61a7c052898f1b4e23c44af898b1382347c55585330fea005c28187af15a6117a0f2c165027a1a840eb898f03ca262c2f2895f086e2fcc4918da7131a347c2b289cb142620ec051826f0d51079621b8165027a075c34f898f1b4e169450f8017026229d4350830c82cb075c4c783db086e10b42618165132a230434e85a51a3e284465841d797e6010c4914165898610b421b81d702ca20e43e388f1196204c4525893883af130c21684371b4e273c21f87c7107227420b2c4c30d4e17944c585d10d560a5c35e842d092e19144af8437121623c402985a5143e2c04003831f012e08ec1a880a3078904c6485843711e2191409182711299048e2d288c1143e001c35081008207169409c403b927a246449d88e7126624d42b2803a81db1dd401c40998b8e17241c983950722068c0d281a101da1d543e1809904fa1314114409981320cc428881ba81db08bc142834b0da2)) (q (ReplayFast.packedGroup 6 0x73c0a540318002010c0ce896f01da1a244ba80b303221a7c07b869d007e25cc01881e0816703b41b3819d070625d40008011016a00e434d814b0166081c0d98849165a036c32940b5833a1af40768367070625d4476896f10ce369c06180f7181a02d43f287e30bca17ac2f487ab14560824152879b198e241a061c97501862124596819d12de03b43508cf312e5030e0ce86bd01da0d9c1c1897512de0004350803f12e627142ea805517c62b94061880b155a33f2000c19d029200040768011034e029406a869b0dde03dc0148e010cee2fc46ed877f0a0e0d9c25c8ae90fca1f1c58c8dc7124903560a480010072001c4ba891f034e02940088b49120e1a1c02a80d5024625c20d3c0110dc61a7c0a48bf10d3a0c940f08149000203b41b386a5034d052639a8010821f043c35d410395022b82000c011090a00044ff803880030044242885114420044242887b029202941408bf3014a28840768011090a21ec0a48029050200043d481df0826040c06a88f308f206b206aca5b0bca03520d6c48501da00f40d6410381da104c000880b0fc61a9442b88e3121a1f0457986210d7e1b0430f855d0caa06e416240ed8be207040f2801103ae17c44ad800700721a6c07b8acd12ca03b44af86ef020628020f2c1d70be2256c00381e18d2e00e20ebc5f1002212144288011038237dc5108905029a23ac12f80548383373c48e419d8b8a00460088dc482770e7409c40ff8d3e03da00bc0550456066c0e6828d052e08e2008c01700222b3406dc699007d004600b8acd03da070400885a515fa1a6c07b80ff1a561a5c052850701b619dc1fc86910d6a1ac411d8b0101460c7c09d87e5108e078455181d6827734ac3e3813b0882079206dc1ed01ee141c69581c10d8e212c3f480db09722fb40f08a4c81b7036c4ba413986da12ec25440ff8b4a1a642428be10d2e1ac43cc40118022005c5668dde81b725246a9895a815f12e407f401181b6005c34485f1033a1a6c07b8011027206440578820827307b435e813880231a6c07b8acd03da070436d81ef014a0b2c28386cd163600420cec699002d04e609c81e881b7005c34c801714461b6c05285f103da1a6c07b85070022203440487ab140e2a8c48189470d66104c631831f1a4623a2008c2650022104c3298c790ba6097200bc1f91042005c05783bb090a288c22f86d51bb9005e2f8804303f207044108039000e07b40ce87050d26288c00b89750d42036a0fcc039000e07e45128cdc83f3010c0e08691144a02bc38241ed838225344858271038223c20f5c0e1052107060e080ed000e07a20f2cd69129107064f481e5038203da0f2c149091e0a6c34a41c18292125c410848f01da1a9437088790b4a15fc58286a303822cd20d3cd171b52001c6cb40e78a0e32645ea40b98172039a0c3c485034e114c1a48317030d078629d853d0826362a0ebc949097225320e2c3d9071106d61ec83cb0b9d069e2428570833b0e6c01c4191814a26c20b2c39507220f4a0adc1711bd2318411c4037806e222a09ec24b05fa03445a041318cb2196c37e8607147a0ae427881470606157c10181330802003a097c6fd0bf208ca08ec6fd023a0ae427784210c0e157c17d866e823b1bf408c811d147a198c5b7411d88421bf452f82330cce0e0208cc6fd00461aec1028a3c821717b413e404980be2d2c0244101965627f4597851f15a903e665e82fd1682049444540f7827a2614484827711dd01c62d381c50e7201c409780f586ba119a072c5a706ba0344067833706360c7202dc05b0902042a047ca3700fe069a02ac0e5127e239c410808f126a001c4a180ed0dde1a6c49c8937177e1a5c49989451b6601545f8893a811f2084072808f0b5a3552047c9011266094c41080e5127e105c49c890111ce217c2428a2110a227fc49d89451286179405a808f027a2ab4350893c81cb2b342d48943000e289449a40dd8fca20e44238b4f0321025e243809681970c5431581f8812f0d742d58aeb0b02033c231408587221304252407f905a1fa44118a07023100ee210841d197a37ca011c6091695001e00385c5004600ec2f886a5086e001c37080a5010a122403f813d1486145c22f8d5d0d420d8c065809701ba20e4423881f138a0a5c4ee80cf047629c453440dd9b7a00ec2f884370e8635340af8c7c812f36f44a788bd133101fe04280dd10721f1c03f88f3129e09c4486407f898610b401185f1012e251c4a9807f14f1025e2f880970a4e23aa04bc4c3085a008c1968097087a11cc47b40dd8986008c0428b8e812f0cb4261842d0046001c37080a514f217944f3847318e22aac4298839107620cc3a187c7165a281c471844311420b3c16885e70fe6103c1f2830b066209cc054836a810b1a9401180070dc216946a3407f91d211cc4a3403b85d6001a011c9eb000d007e011801f088500363b880aa800f0394003809701ba0214371869d004a01fc21b803b0d22003431f86410b22314c00782e508ce31f40928c850609003642886e301ea03dc629852d05c616845a0800c81ef1b8c36c846705ca0f0a07ac36508ae1b6417280f6810b18bc1c782e505c61b5c5428cad19ca32aa01dcdbd026210dc04b80070d3e04f401f8085007620bc47582551239039600380dd0dc62fc206ec097104101fe2d68bbf0916) (ReplayFast.packedGroup 6 0x19fc02780b5035a06042e8822701861a5c15a8191036a0a7c08786bb0de6053403a8793108a1e2407e85c1051612b2087cda302e605c454482b50d66113415e835f021e201c1ea8c730b0e09342d18c76801b00343e1404f8ba215bc0f4832f009e10dc0dd80c3022207ae1a5819c83cf0b14151800e837702fc0d1c26b036505ae216829e827f09ac05f4113899e08a2088c6f3056a08ec6d186bb053e044c17c805d14d205da027c56f065e07a409f81810222013c06a86f30ba21042027c0d5053e06d40c885df0bba06b40d382970d6e0ad406182270346188c2de816b0f1a1d6402781b282d70a4c14680df06a9013e0b58623044e177c2ee856503ce12fc139835503d6013c3c541a3844e03540c885df0bba15940d382170cee068c16a82d7036605ac027820d0f161f540dd4217844e03540c885df0bba15940d381b302d6013c3c587d5042e211c36680e105aa083210bc2930b8212b2027c7430efa15e40278234841b089c06f828905860f2439f85cd0ff61df411a826b0ec506ee14985c1034a04e20d1c6d1037621142198773051e10bc146413f8ade07a409f829e82cb09c40d9413f81aa06b408881910a0e06740c085df0bba069c165813f108a2ac436686770cf2188c31285bd0b76095c14682950532083209fc1110322067416581ad034e06042ee85df027e1e243b985070c4618942de85bb03ce12fc13e833101c212b433f8294827f1fe43c481110322067416581ad0a0e06042ef85dd0ba615940d386cd109a1c840b285cd05ce068c0d284bf02720ab41418779017e04fc138821682cb15bc3c48773022206440ce82cb035a141c0c0832f0bbe069c2e0831917460d3c24e8295045e08b40b2434f835a0644283819d05961b3442587e901b202fc0dc8af8869706cc19bc271017d0c6633f84a305290b9e2e684a5034a10cc09d41e78c4618942dd84a901c2037c0f342578f1a1d645d184ad04fa0836070833083d716f40f583868383030c0ce8267017d04462b7869703d100fe01f869d0d2e022412b86d302f202241dd85d10e72044444183fb0b4609bc657818b18de2a846a5411181120444124818b001e034452a8c9503060832088c089077601ec03e8365195216842cc8467019e015c18c84031bde044402f8b95038109be31f8d9507fa0fc4657826e81130b9c31f83bb01110cbe0c0814d0ba602d2137c5a318de1142106c26f11f5060e0c085d5029900fe0c188e501862a0c106803f12520cb6373832c841b1ba4106832d85c2095a106cb9d018500fe0618923007e2494196820d0d150cb607f88250d2e28ac00d892c807f00fc019891c807f030c491864501fe218c4128697145624b401f869d138d0ca60c488ac864b1a0c53d413788f204da065c5a301950a460c48290863b125c27e431b892e1a8a18ac4970a5d0bf624b84fe85f3125c27c42f7892e0eb2177c497074d03de55980f681d703ac07b42eb874603da168c4e301ed0b3e27380f681d303a407b42cd874203da162c52901ed0b0628c80f68573145c07b42b789c203da157c4df01ed0aa626e80f68547149407b429f8d3603da00cc01906c62b3a013c4d1004d03f634d80fc8537197c33040cb8bea032a148c36306fd088603c8220850301f41b4419383262eda112c225085109be641812284cb176c4db425d98a632aa12bc3bb19a1077e0ef887e83f712340fd4085885a021212ac6f5056d094e318835a84a3123420f422b89722c62106cb11018506be18b84d8824f049c0d74209896a03da102c66d0cd2086c0a4400180020f8207ec00101f9010600080408237000408d42038002340203bc00100ed0116000804483f300045e141f18002189a069c00101a507be00088d083a300040e841ed80022fa20f4c0011aed07960008c3083c3000416641df800234620ebc0011a49073e0008c5e8383000438441b9800220c20dac001151506ce0008912835b00044c841a7800221ca0cec00112a9061e0008706830300044d14163800225020a6c0011351052e00086fe829300043814123800226ba076c00112cd036e000849481ab00044bb40c3800224aa05fc00111f102d6000899a814b00042db4043800226444bb804308d62fe44b3404380021a741798703132226bc05280428167034453940a58322141c02ac6a101ed010e0008977099a0bcc021862b17f2259c14e86ab107220f43e387e90fde14ec4cd84050bea07c423f4043800225dc266869d11b2064201fc92d097a248a013c5ed19320bdc3f183b10a75005e03984471b22114a008c0010f75001e23a843d087e02b4197400180220004003848510a202944ff8a25004e052407683671442053402a8187017e0b4c39e80bd0b220d8c2ca884500e61dcc00b815d02de017c0e2803f0d4606d40c085ce807f001c000848501da0d9c0088a2110a205240a68187017a02fc1b18073144a1654052805505a6009c39e88450ee6005c0ae816f00be071459c8cc2804f052400380110002140c0218485144a158c4f1885113fe029428385a501ee0d8c2ca814d0d42316402a803f0c1e0b4c4e28027108a318c3b98b39002e058a021c011000e1a24021834f0321010e00386bd0002004420b8043029205345718054808728840034039856a00c622682c0800f067400880010062001c01c8acd0dde)))) (q (q (q (ReplayFast.packedGroup 6 0x45437880310d7604e4699821f0cba01e4662818b006a335440c4035994a157a018c0050ba200c420e80350de213ac1578b4b09de13c4318866f03aa074c0d9807d02a62df417b80bf100e09ac12080c2806b0014018841d022a17440f4807d0c62168c336840b043d00c600280310a8e15242e881530a3e00d45a58219152619ba01ac139033607a2018c1a3027200142e8803103d20354157842d16961bc425b809701da07b401a80bf03de003c549843d04321f2433787ad080a2ff40d9403581a2025c07680d5096e119c0f780bf06a210f43e487ad148a06ca018c1a3027200142e8803103b22d2a018c139033604e40688117034600142e8811503b2047409184b7033a06040d3820501e2050c08481c3026a0b1c0448191053a28bc1c38c7f107620cc33a86790ffa281c3c386cd051e00c401a42058b46076408e837305f907660cd80d110f2119c2a98551090e168c1b186730056074c2c741a38272001427581e9090221e40cdc5a307d904560d180050dfa04e408a819b03b2157c20e8cbd0601076608a85d1000a1bf40cd86bb03d205140c6419b822a068c002819b03b205142aa8a9302310766002819b1696087409c81150dfa0c0c0ec8cbc83fb1bf433983f50aaa07f20cdc115000a1bf409c85d103d207642d1800b197a066a08ec2a9056e017a08ac11d000a37040f485d10229047609c811d024f2c8c1f6411d8b46068c00285d103d204bc0a28127152604720ecc005083a1bf42e88631004619a42d181e8822b04542d18bfb06e607620d1c005027217440d181f703d107f665e830283ef1bf40a982dd043607dc1198421032a09220fbc54b0d6e0c0a0d1c5a3000a17446fa419b828a0c020cac21b040219ba0c6c5a3001505d6074820882771a5c0eb4139817e013e0b1825f036500d6287830a8063128462e4005809e02d400281910ba204e401885a317f60fec31785871b2a04ec1f880348277102c0ba4139809e02d400281910ba208c401f80310b462fec1fd862f0b0e05c4671818d1b2a09bc0fe866d006b0ddc5504031800a06440c186970245001602780b5035a06042e8800501aa06cc0dd80c3002204e401886b902e20c7c5fd85890306053403a85a7024603b401a8da3031206746f48c23033603f440540358d7a075c0b18ac917ea06744238bd30f8e00d204fc5a305d2161a018c04f0302001406a81bb018604e42e880b5035a00c402e817317f616342c48183029a01d42d3812301da0d1c0da8ae906121f8c09d829e8063013c0c0800501aa04e405a8011035a069c0188183029a01d409185d90bae06d414f842d00c61f8c4228ae9032a1b3407683550b4e03c45304063853e069c3c4826d01f900c6027809f0302001406a85d1016a004435e81a30b46161c53b89ed063602e401881c706ba06bc0158063058a03dc10441c7959e23745ed40318b4629dc2c381491a6607dc01841a3816a17442d18587063e191409c86bd035a069c35281b514ee0a7c216843d0f861f1c3b884a5174602142df820d0d02071c0eb83ed01a2222c0ce82cb068104e60d684cd09720a7c09140b980322a6416283ec807b1b341c98354806306bc1d54005809e02d42e88031000a048c0c18bfb0b461af401e817102ae00a40eb83ff1992358a01ec6bd0b4600f42c380b907da04e40c3c31b01ed02e603085a314ee2a8401e81d7159e00a403180b9175104e62d183ed019e01e4050844b0636079c230406395260814656403d867a161a002c0310302013c05a81ad0ba2061c0318061029a01d407685d90bae104c14f8507007a0c7c00281b302761ea409c413b8bae176407e85c10275001602780b50ba20604018818700c601d40a685d90bae00f418f829f035a00140d981ad00c203b42098139817e02b45fe4005872a001428381a70f521e9c3c480fd140e04e414486cc807b06b414f8507036600f409fc13f018500f605a81b3089e11a422a8063029a06b403080ed082610dc0d386b9017e01cc01e8309081a0e3409d87a90fc62de4634847c8277069c3c4813b01f9061e02780b5017e11340d180c2806300c405f413b834a04ea018c2170246013c05a86bd0ba208bc061844d0062061c1de85a30012161c5d4833d193d00c60188009068a28c422a4217809e02d435e85d10d4a060c0a48217017d08be133819c842f08bc0308216845f067413380c2845b09c40ce409f817e027c0b2c165033908a603080ec842f2fec1de85a3042d089e2e88bfa81af120c1a1804d0d72207422680d700ba0c7210bc1730199083602887ff0be5037620a853a813f027c10140b78a0e0372056c469002230dc0dc409f813e089c061409f815a08340918183009e02d42e8809f172a168c5d4409f813e0d7c2d18372815b08340918183017e19fc02780b5035a06040d38227018602dc14b82b118d60acc2d8822f045a03b40dc821701aa133435588390f8e10fc21e80ad0642124210bc345046e2dd205bc20d0246060c02780b5030208ec11c8171042e17440d3822f045a02dc1f7822918e6222c20c86310b4619a2114c3bd100d085e02780b5047205c411d820d0246060c0c081a70ba21b9c18d822f045a085c05bc0f1016e070c1848332842f08e40b8823b07de085c4038c7304960b7c2d18246842f05c40398ba9059a199442c420d8cf2) (ReplayFast.packedGroup 6 0xac0988db0805703a415a80ad00760b740a98118804703a4056803b197a18c401140298e9601b2010c6990052008434b806501d200ac01c86f3000205340b181ad000a0604090819080571a5c14f802b030202d40d680210322141c024814d011614cc18f800c809300a408880208057008401481110001008634c8697053e012406a842d035a12e40c081b300ca058c0d381910a0e00840a6805b00f202ec422884d01c603842b5856d0f121294136839302fe0112010c065004203a4015802880f312e428380ab18ce1e4a010c6990d2e01240fc8181016a064402480d5035a06cc0328163034e0a7c25c842d0a0e080c06f87570e9a189431187d5010a2e8c13684a5094e0e5407180e1008a00840be815480931a5c0248065005203a4000802b8de60ad430086bb178a027c56c817100f200aa024c06500021a6414f8645009224344858917121e240448385070aca10b405d40498092098449c893d031624ec49a8507097210b454e89db175a01fc31183870f7a0372090cbf510922cb45f18228821f18040b986bb06be0f5456c40ad81d2368c15a86f304920bfc10e882680cb019401480e902220ad437980ad0c02043c35d411181d20ad43798b95084902b60328029011f03a46d1811105360762014c697005101960748001029a06b40478121056a368c34b81910d3200140c0829f0a0e1e4c4238849165a2f8c07684b3040e03e403d8b41060e1ac435980d7015a019406a41218d2e0482047c697000202d4074819102420ad46d1815f0d3201d400281f915ce1b24163813d011e0922090c001039d022e05a814d048603b2000c697000232ea018c1bf0765000614f80e90116048454480a30002004434c816113b600c46a2416191e209dc485408b9722022c074874b1512368c5ca817107de050e0398dbb0819022e176808b016723cc13b890c811f07cc642408b972203a4000808b03120ca40598249049a02940c282c7197a2c7c1b786171656050c4eb408b972203a40908da315120ad4000817703a603e41b2808b08d200440dc8d59066a0032045cb910002048407482b51b4605dc0e9813d058e1a640af808b0d1626344118a07011d051e281845e8243000469040f184f6303a034c8f708f6263a02dc1df0a0e0c3201ac97508e22592000c035000211a402d813f03dd016e07486f509d619c402d404b81d21bd45448da309ea36c45a3814714d100d600080d303aa000407880d2800300d45e68015000101261308944806b0004341801500962f9200ac0e90dea0ad46d1817300d2051c02440018d3200044cf89ad134e174c2b281c112f62f344cf80e90dea0ad414f8a89085a028c52c870d12d60c7c1ae80f30a9a13d2000c015000229f44924001802a265c4cc81c112e200040748a8901461a0c34588251046283450380350f2636c428180f303b900560e081f10a620054090816b0d16208c50388250ff207840b0892683c31a0c30c8c0f13b20a146c941218d16208c50388250ff21a0c4b98d4503c210e42a28c0f0f260f8c24f812105aa0e7a00ac68b104a28340748a891b46028c0af808b12e600d400a8db0800300044a28261122d000600081e31afe307a0f1c1c1053e078c3418685104a208c5038201085a1a0c1028565127a098c47a4205941a28fc07482b50f1e336c11c84b702be1c646d8420192e6336460741e3927e098448841e1904625cc56e891e83bb03a46d180a503b30ca45a3405b80b60afc1508a6e838307540e0419f8902067c27580e91b62368c05e81c51b39075607481c39bde32f424088791bc5070627580e90dea120422780f10ce20d1402d82a1046503c6000848109d603a46d881c5089e04040784039807203a20d1c62b1535062e49a846d1271037641687e9104a283425c846d045603720b3cb2d1a0e06ca0abc1d703c21b220a1cdd7108d04fe24385a706ba15fa09ac135027e18f40a9413f826a0a1c232413586ba20640a980f28267140c079412d897e2e9a095c617022f27f4595835d01a22bb418a80cf004a0d62078c0f1069104261e7822481e30c5c27940e9992a07aa06fc1630d7a075c10181e281831d543f68269042603b2047c8c5053d01e62d3835d159d01962d3835d0b3a055c39c82010f8e21ac072846702ce079c300842d09720192026c823140e141c25e808e806310b423684b9018210fa006c483009a0d745958025070a0f441f984268013131406f800d087900160028009065e00c41b280790836121c01285a7071501e60028009065e060c09185d100f206cc2e880bf04d6030c6d8822c80f306cc5a580790b1a05cc09f4079969602fc0ee826b018605cc6174035896e2eac1574031827200c401a8363025500d60028139006236d4233824f0316054a018c139197a07aa004c115001207a42d1803118de0702018c5d1000a04e408a800903d2168c01a809700f601e43178ad913da00c40788aeb06360b0410480e91a7e03da078c07b13da165c18d82c1041203a4466812d049d01e62d1809700f2087c335866d0aae21e204bca930a72003c20e8d850cd900d6004822703d1002601885d1000a1bc435d811500120aec0e040098ba200c400286f10d7600d4210800900db06ec06140358ba200c400286f1027200d433786731526164c66f855f026601b201ac5d1000a)) (q (ReplayFast.packedGroup 6 0x2e4438d82e1005603fc0b0832d00ae2e5401c83ef037201743458c77104a28ac50182970279015e01480031722015c00f403980c2007e014800317220b84015803900b61ba434e8dbf03ea019418282ff021a0a5c15880df08d2007c0f7405b807202cc5c8802b000603fc0b081b9097a0cb459082ec8073000c5c88039009b36fc07740398166000c5c8802b01fe058425e832d05da2c84008845d1b71007e28e8558800732540148b910006074402d804d00a600ac01c8db9027e0d9428d84670d1631f4067801f02e60bac08e8209013a2334083823a80b700e45c88cbb0006013402580111b7202b41b282c71036169c19280db028d000e026803900b600ac5c880b301a601a401c868b104a28ac5068823018631c450489f10bca000a034c0291b72146c00a80e880b700e4026868300da016c015404d80522e5403483ef00ba02340348cbb007200a40b08b91172a0fbc1a2802b05e602640dc868b009a015400c8db9031201f40ad40998156027a034cb910072070c65d802b02c202640dc816101662e440158cbb0d06026403480a50bca04ac07340eb80fa18ec0d840df8d1628b4354405b80221a2c06f88251046015451587f9140e016a071c639005100e601c8b9081b301bc0f34039992a00e401dc029007636e403d863106ca146c0cd8aed01c500e665d802b00720bcc06981610176036c345804d01b20b1c65a8147064903666db8249049603340c480ce807303640dc81270b4605840158099197500ae015827700710266014868b104a02cc179804d155a0154408890e809b1a0c51b804d013209dc42b40cd85462d7a058cd31111502960148011013e2e546358d0900be074c07c82a3150d001e0528006806b00a408185a301820ef402f80bd059e115419e80350312322454f8c611bd1025e1ae82c51bf502066718882800300a42d18cf115b2342c2d180c1023a2fec56c809705820204104805f06760002050c049019900d607580a10752282c104401f805220945158a0d0186130c2168c3b003e0a5c058823b014630e41be803481bf209450680c313e2037a077c0290dd203ba00cc02901fe012c02c83ef05a2050c22a400b8b460ae400c800b0216082407586108217168c2c380c10dfa063416081450102153c02f410983a200a2081c5a3018203f623f8159034503d63178089110503c62918dbf0c5e1474441863704ba003c672836519c61682077c2e10e3608845bd40e9814a0ca4071c09b01c30934125846705be2c12005c6fd00320ea421083cd0abe051400540078652206c1258db7019e18ec6e84003800e000a02dc23d103e33f402d80ef01e2300206fca370d0601b404c837d131d0376014848d06ba2cac4fe8dfd04a2054c28f8b9903f6315c177863d0355035e4fe813501a22bfc08b40c390ce25ec1be8974818331bc0144081823a0b040ba40378b560ca45fb825301020d5c01b40bb8b560ca41ae8a77038d02de014805780ae1c6a020c0290902286c068844f1732042402040b1805208ec051820b187102b6014805907de0174124824b01a22d045ad4059805201641598b0d1ad902ae01480b107b2035a003c4750d0610b42618c3904ea029c003403b8dfa00a42408b9910f200ec65e82dd0a361d7469a855909d205bc684403b805200ec2408b99049237cc02e81c50ab206540a9409f85a220fa04cc4bd016d02461188028811f17a42078ae481171ba428e84811bde117c2b0800f06a62e22043c1090ab502160928ce480ff29dc44386e700fd01c631786e5084601c4043852080ff0a040f28c53195d01e62d1847f0bea18b40488bfa800300040c3406f80020c6a021c00100850106000804080db000408d4065800205e2031c00103d1016e000806e809700040a540498002052201ec001024500e600088fa8057000448a40238bde042a010c51d1655000e341868b0006209200ac2b901e5000600086750cee1a0c0d38021029a00a434b81910056005414f81ad0a0e1a64002818100ea008c0768be3101620243c487f901fa018c5038ba30b8e068425d803c805700a4074800100421a5c0eb8da302be1a0c0c8814d0cea02d4015819f035a1a6414f81b5000a01d40248103058e03b412481930b26045a015c02b000200a434b81d7032e00e434c80498042000434180b5005203a434b8da302be064433a800500ea2b9c366403980021a0c0da402b80020084014868301d20ad405a867501aa19dc0698a5901da0d7437a804b090e13d42a5845e804700040eb80210e720d742d38d4915d6100407280f4804303a43798029056a368c087800101d204ec01480ad05be2a4c0158111011d000601c80210046005401c8001018600040dd403980720124011860101d2008437a86971b822d2c12a821d028a155417f8cc505e1012601080e90046180411984210dea1aec2d18d150ce6054c17d812e8073008c01080e90c0200e46e08b4b043a168c0fe403980460084074860103ee04bc0a2819a80470084014819f00520a7c01c80d5085a008c34b80e90d32064403a81f90302001405a81a71b46057c2bb8ae70fda02fc3fb80d30131008e0108029053e1a6401c818103f2001405a804900460354101842d0181012607482b509d62b6c17a8a3d0c0e02f40ff81db047d00e6010802900022e44011c0e90046) (ReplayFast.packedGroup 6 0xe5c19887d90ada0cfc062818f0489005601e80090006001c000801903ae064403a816305a6132c00f80d5099a00540d6401f8002001c01e8003003a02740028009032201d400c816305a62fd44228a2b16e60a9c10a8849165a075c265801f086e01840768be3005a2c7200fc007007a027400480050006007400081f9016a00640eb8163032201d45fa82d3108a09fc2658d5714560c4c1da881f14120a9c02887b9072e0f7c58e4019800e01bc0038005001200f40018001032201d40d98025004600646dc82a306ca038422f8053009a0394067801f01b60bac08e8209119a041408380aa803300040038003000a00f400481b3032201d400c80258ede067200cc001000e00e4056805d068a02346dc801900fa06240594023800e00f4000801d000a000c0c88075016a008c0128003000203546dc82a306ca117c013806901b5009e003800300020274002801d007a36e415180bf06ca117c23480b5032201d400a81ad02a20b642668b131761008e01e801d000a000c0008007016a064403a8023004b067442d81671075008e00380030002001400e803d016a064403a81c31b7206b41518b2b01da104c3e0806d10150076003800303010026003803d0002000c0c140078d3a000c09c80030366007401181c3000e36e4029807d0c76146c1b280e10b3e00242c1804c8047000400181910096008c0f58001000600f400280ed035a016402a84bd0a0e009406a8011085a02bc02387e5052e1f1c4e680aa804b001c05685ff068a00a46dc805d01d5008e000803d0006012c0d68191000e018402a80d50a0e008c0ce821110661ce450386171545008e000800700b202b42ff82aa800f1a74001809d007a00140c880b50bca06cc2dc800701aa008c07681ed00aa10b42618c71001e279c41c88330cfa159c2b4819902d21d0c3e387870a1e14442f38c1508860c2c0358045012a02a4139876d011e05b4362829480470014001803d0322001c06a80b50bca01546388833140e008c0b1802b0e7a04cc0d640238006001404e803d01aa02d42f28c7110721f1c3a184c3085a06cc09a81ad002202fc2838bff0192009c0948199014e0c9c33a8082800f000c0d98007003b0cdc0ce40078006000400e81b3000e008a00ec00300aa064405a80d702c600ac0d680f313fa147c0128101014a2b5400e80dc8057001401e8a6d0035003e001803d000a02d406a81ed09862aaa005c54301f614241a64009819e072c058400583e2000601580090b460014000862f07f601c404d8081000203d400240018002002c4104001805600242d1800f0136001400580910336034428f806f1532000407b80e30c21003e1098005800600f400780090c5e365401580d501fe0fec005819d008600140d684cd0d4e20e43e3888701da11ac0648c39063e028c56c861105222082007c03d0006002c0ce802b0086001406a81ad099a1a9c4198a070012168c0c88049006a0a0401b861702ae036400740378012168c0058049006a0a0453b811e801f00242d1802b001629dc02480350502003c0688076806b00f400180090b4600ac005819d0086001406a81ad099a1a9c4198a07107a1fa453b819106ba30d45ed861702ae025c05f850715f5002e01a80f1001601bc01a80790011002e01580090b4600d4109809b0076030408e8055001500d600180090b4601fc001803d005603540d684cd0012168c01a8037007e31d441c87c701920c7c5e7806e807f000c00485a3018203f408a40378056004201ac003007a00242d181910056035426681b3017201540938181000a058c0eb82d318ea132c41c88330c2e188c3128781140e1ce454d82db013605ec1878093048a1d0412f80c68013000c0d980090047058c12f80be8013000c0f5803d0006002401580d5006a130c3538839004602ec076402380061f1c01a80b500560354115803b03590026001803d013a00ac031803703da03b40d9803f032202d42f685ef0bb60bcc06a8035098610b4322803b1b7206b41ee822b0a0e11ac3e187c9141a1f1c0048279140e1dc43d687e300460d543d888010d9a129429e875100ce0e640a08311148900d600180bf02ca000c05f804f0076000c01e80b5005603540d6803503da099402a8180806b16ac194802b1b72025c5b882a30132328a015c05b0b460304046800300ae067402d83bd0b46030402f802b006a18bc1fd8d95052201ca01ac0571042015c02d85a301820ef403080a10bea01bc01a805a80af016c2d1802b077a015c055407382c6019612d80be80b7000c05f804f0006016c19681ea80b7000c05f81b3045a016c001813880b700e46dc807b0c620d9457680651a1e01cc065806f0bee072c1d283390b9e073402d40cb8546033417584490411030e01e809d09aa135c13e409f807a2754563409d8006069a01ec003007900ae0158611013902462d1862b01962f3c0d78598811b120404f808c80531ae4014403f812200fa00bc017005102f622380288167056c01440ad87de00a2055c23b005102960e4802880e701cc014409f973200a204ecba90051026e67880288133026c014401d803a00a2036caad005101963f5802880b73424014405798d600a2029c0530051013663e802880732e54014402b817a00a200fc1730051000e64a800317220134014801f0006))) (q (q (ReplayFast.packedGroup 4 0x5c0fc800d01da20bc00781ad0116004c0ce400d800e00f400c8009003a005404e8003016a003406a84c3047a005c0fc8833085a0dc400f801d007a027400280190a12054200bc019007a001c00e80050006005400b80d5016a130c11e88390e8606f4076801b003f00bc0d6401b800e006401e8005003a000c00b80d5016a130c11e88390e861f1c21680bf01a630e408980a7076e06ca00bc003003606740068013800a001c00e8019013a002401e8003002a03b40fc80b5002606b4240851d08be216c04f836310720c7c1958323002e1d0c227814f16522b040af81b7073a0b240b18879195206240d4815c8027007400c803d000a000c3bb84bd107a1fa400980be801b001c00a8003000a00f400c81f9016a0034010831f035a12f4555401b800e00540008003003a00f400280090032027400d883d0fd220ec59688390e860bcc30e861b03f202d45948861063e003405f80ed0116101c0d681b9082604dc56f812d0061003600a80010042003200dc003000a00f400c8015016a006c0d68021002a0004045401981fe0056003806f0002001c001803d000a002400e809d0032075c0b1819100ea080c5fa82d3108e211442484cb0f0228ac596821516e60a9c00f80d50186302426a83b9054a1ec40d9801501da2c740b482230812) (ReplayFast.packedGroup 3 0x1b640f282e505c60d94673825c8017000c00e8005007a006406a8aaf107a1fa441c87c7001a03b40d6801108262ba409b800b1871001e00a8003000e02dc0f54013802a0004001801d0032001401e861d0c36003407681b30026058c12c819d011606b409b80be8027007400c8005007a000c00a800d0366187430d80ed011202fc09b81ad1bde36da007c03d0032000c00a8001001a001c25b84c3097a03540d684810116147450d80410876113c05e8085010d00360018019002a0074002803d000e018406a84c3085a169c019873906ba0424320859d136a0c7c435858a800f002401e80050006006400380150002)) (q (ReplayFast.packedGroup 2 0x2cb43fe80070446000406a8009007a006404e8003000a003407680bf077e083c0d94009803a00242b681a50b91000600c80150002000c004803d000a00340768007105e06b4007808b0366311c0ce4007803a001400186170c361874009800702c6002c032819c8017000c00a800f05e606cc005851d0dd2) (ReplayFast.packedGroup 0 0xa007401e8003001e2abc41c883b0f8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476951 : (runProg 6 (evenMask 217) (s2476951,get4 s2476951 0) p2476951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h84 h107 h113 h115 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476951 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),(R u71 Z2004 71),Z2790⟩,⟨⟨Z315,(R Z3945 u84 84),Z315,Z315⟩,(R u29 Z1434 29),(R u107 Z2250 107),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z656,(R Z4033 u84 84),Z656,Z656⟩,(R Z1636 u92 92),Z2381,Z3312⟩,⟨⟨(R Z923 u51 51),Z4135,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1837,Z2580,Z3575⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1212 u84 84),Z2051,Z2815⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3974,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u29 Z1487 29),Z2291,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u7 Z706 7),Z4054,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1695,Z2416,Z3339⟩,⟨⟨(R u29 Z1013 29),Z4158,(R u29 Z1013 29),(R u29 Z1013 29)⟩,Z1883,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3644⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3880,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R Z1321 u92 92) u122 122),(R Z2141 u58 58),(R u115 Z2850 115)⟩,⟨⟨(R Z469 u76 76),Z3994,(R Z469 u76 76),(R Z469 u76 76)⟩,(R Z1530 u93 93),Z2334,Z3229⟩,⟨⟨Z760,Z4074,Z760,Z760⟩,Z1731,(R Z2460 u64 64),Z3425⟩,⟨(R u6 Z1071 6),(R u6 Z1924 6),Z2710,Z3696⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3910,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u28 Z1384 28),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2898⟩,⟨⟨(R u29 Z596 29),Z4014,(R u29 Z596 29),(R u29 Z596 29)⟩,Z1567,Z2359,Z3296⟩,⟨⟨Z847,Z4106,Z847,Z847⟩,(R u115 Z1784 115),Z2486,Z3509⟩,⟨Z1110,(R u7 Z1965 7),Z2761,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1164,Z2017,Z2794⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3949,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u29 Z1442 29),(R u107 Z2255 107),Z3052⟩,⟨⟨(R u70 Z668 70),(R Z4039 u84 84),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1640,Z2386,Z3316⟩,⟨⟨(R u115 Z939 115),Z4139,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1849,(R (R Z2589 u113 113) u122 122),Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3861,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 Z1225 57),Z2061,(R Z2832 u51 51)⟩,⟨⟨Z428,(R Z3980 u76 76),Z428,Z428⟩,Z1494,(R Z2300 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1704,(R u107 Z2421 107),Z3373⟩,⟨⟨Z1031,Z4162,Z1031,Z1031⟩,(R Z1901 u69 69),(R u115 Z2678 115),Z3653⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3884,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2156,Z2869⟩,⟨⟨(R Z500 u43 43),Z4000,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u29 Z1535 29),Z2339,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z786 u76 76),Z4091,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1742,Z2464,Z3446⟩,⟨Z1079,(R u70 Z1938 70),(R Z2722 u61 61),Z3712⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3921,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u28 Z1388 28),Z2223,Z2906⟩,⟨⟨Z610,(R Z4019 u76 76),Z610,Z610⟩,Z1579,Z2366,Z3300⟩,⟨⟨Z858,Z4111,Z858,Z858⟩,Z1812,(R u57 Z2497 57),Z3517⟩,⟨(R u7 Z1124 7),(R u7 Z1974 7),Z2767,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1178,Z2025,Z2801⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3957,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u29 Z1452 29) u61 61),Z2263,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),(R Z4044 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1653 1),Z2398,Z3320⟩,⟨⟨(R u28 Z959 28),Z4144,(R u28 Z959 28),(R u28 Z959 28)⟩,Z1860,(R u115 Z2626 115),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1269,(R u57 Z2074 57),(R u115 Z2838 115)⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,Z1518,(R u125 Z2310 125),(R u125 Z3186 125)⟩,⟨⟨(R u71 Z730 71),Z4064,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1716,Z2435,Z3380⟩,⟨⟨(R (R Z1051 u69 69) u93 93),Z4166,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,(R u6 Z1909 6),Z2685,Z3661⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u28 Z1376 28),(R (R Z2166 u105 105) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u107 Z519 107),Z4006,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1544,Z2343,(R Z3237 u61 61)⟩,⟨⟨(R u1 Z798 1),Z4097,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1746,Z2472,Z3470⟩,⟨(R u70 Z1093 70),(R u70 Z1946 70),Z2753,Z3733⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3931,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u28 Z1392 28),Z2237,Z2910⟩,⟨⟨Z633,(R Z4024 u76 76),Z633,Z633⟩,(R Z1586 u93 93),Z2371,Z3304⟩,⟨⟨Z880,Z4116,Z880,Z880⟩,(R Z1823 u52 52),Z2547,Z3534⟩,⟨(R u71 Z1139 71),(R u71 Z1991 71),Z2776,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1193,Z2040,Z2808⟩,⟨⟨(R u1 Z379 1),Z3965,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u29 Z1483 29),Z2280,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 Z694 7),Z4048,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1673 65),Z2412,Z3331⟩,⟨⟨(R Z974 u52 52),Z4149,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1875 u5 5),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2121,(R u115 Z2843 115)⟩,⟨⟨Z454,Z3990,Z454,Z454⟩,Z1523,Z2330,Z3204⟩,⟨⟨Z746,Z4069,Z746,Z746⟩,Z1724,Z2444,Z3386⟩,⟨(R u6 Z1060 6),(R u6 Z1918 6),Z2700,Z3670⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3906 u84 84),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u28 Z1380 28),(R u107 Z2203 107),Z2888⟩,⟨⟨Z549,Z4010,Z549,Z549⟩,Z1552,Z2351,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z824 65),Z4101,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u107 Z1777 107),Z2482,Z3483⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),Z2757,Z3746⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 Z1400 28),Z2241,(R u57 Z2922 57)⟩,⟨⟨(R u6 Z642 6),(R Z4029 u76 76),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1617,Z2377,Z3308⟩,⟨⟨(R Z897 u84 84),Z4121,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1827,(R (R Z2565 u52 52) u58 58),Z3550⟩,⟨(R u71 Z1148 71),(R u71 Z1999 71),Z2783,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),Z2005,Z2791⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3946 u84 84),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u29 Z1436 29),(R u107 Z2251 107),(R u57 Z3000 57)⟩,⟨⟨(R u70 Z661 70),(R Z4035 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1637,Z2382,Z3313⟩,⟨⟨(R Z924 u51 51),Z4136,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1839,Z2583,Z3577⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1214 u84 84),Z2054,Z2820⟩,⟨⟨Z421,Z3975,Z421,Z421⟩,(R u29 Z1488 29),Z2294,(R u125 (R Z3155 u93 93) 125)⟩,⟨⟨(R u71 Z714 71),Z4055,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1696,Z2418,Z3341⟩,⟨⟨(R u29 Z1019 29),Z4159,(R u29 Z1019 29),(R u29 Z1019 29)⟩,Z1889,(R u115 Z2674 115),Z3645⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3881,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1322,(R Z2142 u58 58),Z2856⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,(R Z1531 u93 93),Z2335,Z3230⟩,⟨⟨Z769,Z4075,Z769,Z769⟩,Z1733,(R Z2461 u64 64),Z3434⟩,⟨(R u6 Z1073 6),(R u6 Z1925 6),Z2712,Z3707⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3913,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u28 Z1385 28),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2901⟩,⟨⟨(R u29 Z599 29),(R (R Z4015 u76 76) u84 84),(R u29 Z599 29),(R u29 Z599 29)⟩,Z1569,Z2360,Z3297⟩,⟨⟨Z849,Z4108,Z849,Z849⟩,(R u115 (R u107 Z1786 107) 115),Z2487,Z3510⟩,⟨(R u7 Z1113 7),(R u7 Z1967 7),Z2762,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1170,Z2019,Z2796⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3950,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u29 Z1445 29),(R u107 Z2257 107),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),(R Z4040 u84 84),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u1 Z1644 1),Z2390,Z3317⟩,⟨⟨(R u115 Z942 115),Z4140,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1850,(R (R Z2591 u113 113) u122 122),Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3862,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 (R u29 Z1229 29) 57),Z2063,(R u115 Z2833 115)⟩,⟨⟨Z431,(R Z3981 u84 84),Z431,Z431⟩,Z1497,(R Z2301 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4060,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1705,(R u107 Z2425 107),Z3375⟩,⟨⟨Z1034,Z4163,Z1034,Z1034⟩,(R Z1902 u69 69),(R u115 Z2679 115),Z3654⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3885,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2158,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z512,Z4001,Z512,Z512⟩,(R u29 Z1538 29),Z2340,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z787 u76 76),Z4093,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1743,Z2465,Z3456⟩,⟨(R u70 Z1086 70),(R u70 Z1940 70),(R Z2724 u61 61),Z3713⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3922,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1389 28),Z2234,Z2907⟩,⟨⟨Z613,(R Z4020 u76 76),Z613,Z613⟩,(R Z1582 u93 93),Z2367,Z3301⟩,⟨⟨Z860,Z4112,Z860,Z860⟩,(R Z1820 u52 52),(R u57 Z2505 57),Z3519⟩,⟨(R u7 Z1126 7),(R u7 Z1977 7),Z2768,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1181,Z2028,Z2802⟩,⟨⟨Z368,Z3961,Z368,Z368⟩,(R (R u29 Z1453 29) u61 61),Z2266,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),(R Z4045 u84 84),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1658 1),(R Z2404 u43 43),Z3321⟩,⟨⟨(R u28 Z962 28),Z4145,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1866,(R u115 Z2627 115),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1275,(R u57 Z2081 57),(R u115 Z2839 115)⟩,⟨⟨Z442,Z3985,Z442,Z442⟩,Z1519,(R u125 Z2318 125),(R u125 Z3187 125)⟩,⟨⟨(R u71 Z732 71),Z4065,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1718,Z2436,Z3382⟩,⟨⟨(R (R Z1054 u69 69) u93 93),Z4167,(R (R Z1054 u69 69) u93 93),(R (R Z1054 u69 69) u93 93)⟩,(R u6 Z1912 6),Z2687,Z3663⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3903 u76 76),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u28 Z1377 28),(R (R Z2167 u105 105) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z521 u76 76),Z4007,(R Z521 u76 76),(R Z521 u76 76)⟩,(R u29 Z1547 29),Z2345,(R u125 Z3239 125)⟩,⟨⟨(R u1 Z811 1),Z4098,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1772 u43 43) u51 51),Z2473,Z3472⟩,⟨(R u70 Z1095 70),(R u70 Z1947 70),Z2754,Z3735⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3933,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1393 28),Z2238,Z2911⟩,⟨⟨(R u6 Z635 6),(R Z4025 u76 76),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1587,Z2372,Z3305⟩,⟨⟨Z889,Z4118,Z889,Z889⟩,(R Z1824 u52 52),Z2548,Z3543⟩,⟨(R u71 Z1142 71),(R u71 Z1993 71),Z2779,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3837,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1198,Z2042,Z2809⟩,⟨⟨(R u65 Z396 65),Z3969,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u29 Z1484 29),Z2283,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z695 7),Z4050,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u65 Z1679 65),(R u107 Z2413 107),Z3333⟩,⟨⟨Z1004,Z4150,Z1004,Z1004⟩,(R Z1878 u5 5),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2126,(R u115 Z2844 115)⟩,⟨⟨Z457,Z3991,Z457,Z457⟩,Z1525,Z2331,(R Z3210 u122 122)⟩,⟨⟨Z751,Z4070,Z751,Z751⟩,Z1725,(R Z2456 u64 64),Z3388⟩,⟨(R u6 Z1063 6),(R u6 Z1920 6),Z2703,Z3675⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3907,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u28 Z1381 28),(R u107 Z2205 107),Z2889⟩,⟨⟨Z580,Z4011,Z580,Z580⟩,Z1553,Z2356,Z3291⟩,⟨⟨(R u65 Z830 65),Z4102,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u115 Z1778 115),Z2483,Z3491⟩,⟨(R u70 Z1102 70),Z1952,Z2758,Z3754⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3942,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u29 Z1430 29),Z2242,(R u57 Z2926 57)⟩,⟨⟨(R u6 Z644 6),(R Z4030 u76 76),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1627,Z2378,Z3309⟩,⟨⟨Z898,Z4122,Z898,Z898⟩,Z1828,(R Z2566 u58 58),Z3564⟩,⟨(R u71 Z1150 71),(R u71 Z2000 71),Z2784,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,Z2011,Z2792⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u29 Z1439 29),(R u107 Z2252 107),(R u57 Z3003 57)⟩,⟨⟨(R u70 Z664 70),(R Z4036 u84 84),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1638 u92 92),Z2384,Z3314⟩,⟨⟨Z935,Z4137,Z935,Z935⟩,Z1847,Z2586,Z3581⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1215 u84 84),Z2059,Z2821⟩,⟨⟨Z422,Z3977,Z422,Z422⟩,(R u29 Z1490 29),(R Z2297 u61 61),Z3158⟩,⟨⟨(R u71 Z717 71),Z4056,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1698,(R u107 Z2419 107),Z3353⟩,⟨⟨(R u29 Z1022 29),Z4160,(R u29 Z1022 29),(R u29 Z1022 29)⟩,Z1890,(R u115 Z2675 115),Z3651⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3882,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1348,(R Z2143 u58 58),Z2859⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,(R Z1532 u93 93),Z2336,Z3231⟩,⟨⟨Z775,Z4076,Z775,Z775⟩,Z1736,Z2462,Z3441⟩,⟨(R u6 Z1076 6),Z1926,Z2713,Z3708⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3915,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1386 28),(R (R u107 Z2221 107) u123 123),Z2902⟩,⟨⟨(R Z602 u5 5),(R Z4016 u76 76),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1570,Z2361,Z3298⟩,⟨⟨Z854,Z4109,Z854,Z854⟩,(R u115 (R u107 Z1789 107) 115),(R u57 Z2493 57),Z3514⟩,⟨(R u7 Z1118 7),(R u7 Z1968 7),Z2764,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1172,Z2022,Z2797⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3953,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u29 Z1450 29) u61 61),Z2260,Z3095⟩,⟨⟨(R u70 Z673 70),(R Z4041 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u1 Z1647 1),Z2392,Z3318⟩,⟨⟨(R Z945 u84 84),Z4142,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1852,(R (R Z2592 u113 113) u122 122),Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 (R u29 Z1234 29) 57),(R u57 Z2070 57),Z2836⟩,⟨⟨Z434,(R Z3982 u84 84),Z434,Z434⟩,Z1499,(R Z2302 u61 61),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4061,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1707,(R u107 Z2427 107),Z3376⟩,⟨⟨Z1037,Z4164,Z1037,Z1037⟩,(R Z1903 u69 69),(R u115 Z2681 115),Z3656⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3886,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2161,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u107 Z513 107),Z4002,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1541,Z2341,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z791 u76 76),Z4094,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1744,Z2468,Z3458⟩,⟨(R u70 Z1089 70),(R u70 Z1941 70),(R Z2726 u61 61),Z3725⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3925,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u28 Z1390 28),Z2235,Z2908⟩,⟨⟨Z619,(R Z4021 u76 76),Z619,Z619⟩,(R Z1583 u93 93),Z2368,Z3302⟩,⟨⟨Z868,Z4114,Z868,Z868⟩,Z1821,(R u57 Z2506 57),Z3524⟩,⟨(R u7 Z1130 7),(R u7 Z1978 7),Z2770,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1184,Z2034,Z2803⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u29 Z1454 29) u61 61),(R Z2275 u76 76),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),(R Z4046 u84 84),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1659 1),(R Z2408 u43 43),Z3327⟩,⟨⟨Z963,Z4146,Z963,Z963⟩,Z1869,(R u115 Z2630 115),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1294 u58 58),(R u57 Z2083 57),Z2840⟩,⟨⟨Z443,Z3986,Z443,Z443⟩,Z1520,(R Z2324 u105 105),(R u125 Z3188 125)⟩,⟨⟨Z735,Z4066,Z735,Z735⟩,Z1721,Z2437,Z3384⟩,⟨(R (R Z1056 u69 69) u93 93),(R u6 Z1914 6),Z2690,Z3665⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3904 u76 76),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u28 Z1378 28),(R (R Z2168 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z538,Z4008,Z538,Z538⟩,(R u29 Z1549 29),Z2346,(R u125 Z3241 125)⟩,⟨⟨Z814,Z4099,Z814,Z814⟩,(R u107 Z1774 107),Z2476,Z3479⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z2755,Z3737⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3934,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u28 Z1394 28),Z2239,(R u57 Z2920 57)⟩,⟨⟨(R u6 Z638 6),(R Z4027 u76 76),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1611 u64 64),Z2374,Z3306⟩,⟨⟨(R Z892 u84 84),Z4119,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1825 u52 52),(R (R Z2562 u52 52) u58 58),Z3545⟩,⟨(R u71 Z1144 71),(R u71 Z1994 71),Z2780,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3839,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1204,Z2045,Z2810⟩,⟨⟨(R u65 Z399 65),Z3971,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u29 Z1485 29),Z2285,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u7 Z700 7),Z4051,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1687 u105 105) u113 113),(R u107 Z2414 107),Z3335⟩,⟨⟨(R u29 Z1006 29),Z4151,(R u29 Z1006 29),(R u29 Z1006 29)⟩,Z1879,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3641⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2138 u58 58),(R u115 Z2845 115)⟩,⟨⟨Z466,Z3992,Z466,Z466⟩,Z1526,Z2332,Z3211⟩,⟨⟨Z752,Z4072,Z752,Z752⟩,Z1727,(R Z2458 u64 64),Z3390⟩,⟨(R u6 Z1067 6),(R u6 Z1921 6),Z2704,Z3689⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3908,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u28 Z1382 28),(R u107 Z2214 107),Z2892⟩,⟨⟨Z587,Z4012,Z587,Z587⟩,Z1565,Z2357,Z3294⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4104,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u115 (R u107 Z1780 107) 115),Z2484,Z3495⟩,⟨(R u70 Z1103 70),Z1958,Z2759,Z3756⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3943 u76 76),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u29 Z1431 29),Z2243,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z647 6),(R Z4031 u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1634 u92 92),Z2379,Z3310⟩,⟨⟨Z900,Z4132,Z900,Z900⟩,Z1830,(R (R Z2567 u52 52) u58 58),Z3566⟩,⟨(R u71 Z1152 71),(R u71 Z2002 71),Z2785,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1163,Z2016,Z2793⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u29 Z1440 29),(R u107 Z2254 107),(R u57 Z3012 57)⟩,⟨⟨(R u70 Z667 70),(R Z4037 u84 84),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1639 u92 92),Z2385,Z3315⟩,⟨⟨(R u115 Z937 115),Z4138,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1848,(R (R Z2588 u113 113) u122 122),Z3589⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 (R u29 Z1223 29) 57),Z2060,(R Z2829 u51 51)⟩,⟨⟨Z425,(R Z3979 u76 76),Z425,Z425⟩,(R u29 Z1491 29),(R Z2299 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1701,(R u107 Z2420 107),Z3372⟩,⟨⟨(R Z1027 u5 5),Z4161,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1900 u69 69),(R u115 Z2676 115),Z3652⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3883,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1365,Z2154,Z2862⟩,⟨⟨(R Z496 u43 43),Z3999,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1534,Z2337,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z781,Z4090,Z781,Z781⟩,Z1741,Z2463,Z3443⟩,⟨(R u6 Z1077 6),(R u70 Z1935 70),(R Z2721 u61 61),Z3710⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3917,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u28 Z1387 28),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2904⟩,⟨⟨Z607,(R Z4017 u76 76),Z607,Z607⟩,Z1578,Z2362,Z3299⟩,⟨⟨Z856,Z4110,Z856,Z856⟩,Z1799,(R u57 Z2496 57),Z3515⟩,⟨(R u7 Z1120 7),(R u7 Z1971 7),Z2766,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1176,Z2023,Z2800⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3955,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u29 Z1451 29) u61 61),Z2261,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),(R Z4043 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1650 1),Z2396,Z3319⟩,⟨⟨(R u28 Z956 28),Z4143,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1858,(R Z2593 u122 122),Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 (R u29 Z1235 29) 57),(R u57 Z2072 57),(R u115 Z2837 115)⟩,⟨⟨Z437,Z3983,Z437,Z437⟩,Z1500,(R u125 Z2305 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z729 71),Z4062,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1710,Z2432,Z3378⟩,⟨⟨Z1043,Z4165,Z1043,Z1043⟩,Z1905,Z2684,Z3658⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3900,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),(R Z2882 u52 52)⟩,⟨⟨(R u107 Z516 107),Z4005,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1543,Z2342,(R Z3236 u64 64)⟩,⟨⟨Z792,Z4095,Z792,Z792⟩,Z1745,Z2470,Z3469⟩,⟨(R u70 Z1091 70),(R u70 Z1944 70),(R Z2749 u113 113),Z3729⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3929,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u28 Z1391 28),Z2236,Z2909⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R Z4023 u76 76),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R Z1584 u93 93),Z2369,Z3303⟩,⟨⟨Z876,Z4115,Z876,Z876⟩,(R Z1822 u52 52),Z2541,Z3531⟩,⟨Z1132,(R u71 Z1988 71),Z2771,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1186,Z2035,Z2806⟩,⟨⟨(R u1 Z376 1),Z3963,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1481,Z2276,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z686,(R Z4047 u84 84),Z686,Z686⟩,(R u65 Z1670 65),(R u107 Z2409 107),Z3328⟩,⟨⟨(R u28 Z965 28),Z4148,(R u28 Z965 28),(R u28 Z965 28)⟩,(R Z1874 u5 5),(R u115 Z2639 115),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1312,Z2117,Z2841⟩,⟨⟨Z453,Z3989,Z453,Z453⟩,Z1522,Z2329,(R u125 Z3194 125)⟩,⟨⟨Z739,Z4068,Z739,Z739⟩,Z1722,Z2440,Z3385⟩,⟨Z1057,(R u6 Z1915 6),(R Z2699 u84 84),Z3666⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3905 u84 84),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u28 Z1379 28),(R u107 Z2201 107),Z2887⟩,⟨⟨(R u28 Z539 28),Z4009,(R u28 Z539 28),(R u28 Z539 28)⟩,(R u29 Z1550 29),Z2348,(R u125 Z3253 125)⟩,⟨⟨(R u65 Z821 65),Z4100,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u115 Z1775 115),Z2478,Z3481⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),Z2756,Z3739⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3937,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u28 Z1395 28),Z2240,(R u57 Z2921 57)⟩,⟨⟨(R u6 Z641 6),(R Z4028 u76 76),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1616,Z2376,Z3307⟩,⟨⟨(R Z894 u84 84),Z4120,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1826,(R (R Z2563 u52 52) u58 58),Z3546⟩,⟨(R u71 Z1146 71),(R u71 Z1997 71),Z2782,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3840,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1210 u84 84),Z2048,Z2814⟩,⟨⟨(R u65 Z405 65),Z3973,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u29 Z1486 29),Z2287,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u7 Z701 7),Z4052,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1693,(R u107 Z2415 107),Z3337⟩,⟨⟨(R u29 Z1009 29),Z4152,(R u29 Z1009 29),(R u29 Z1009 29)⟩,Z1881,(R (R u115 Z2645 115) u123 123),Z3642⟩⟩,⟨⟨⟨Z163,Z3879,Z163,Z163⟩,(R (R Z1320 u89 89) u122 122),(R Z2140 u58 58),(R u115 Z2849 115)⟩,⟨⟨(R Z468 u76 76),Z3993,(R Z468 u76 76),(R Z468 u76 76)⟩,(R Z1529 u93 93),Z2333,Z3228⟩,⟨⟨Z758,Z4073,Z758,Z758⟩,Z1730,(R Z2459 u64 64),Z3417⟩,⟨(R u6 Z1069 6),(R u6 Z1923 6),Z2706,Z3690⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3909,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u28 Z1383 28),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2896⟩,⟨⟨(R u29 Z590 29),Z4013,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1566,Z2358,Z3295⟩,⟨⟨Z845,Z4105,Z845,Z845⟩,(R u107 Z1783 107),Z2485,Z3501⟩,⟨Z1105,(R u7 Z1962 7),Z2760,Z3757⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3944 u76 76),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u29 Z1433 29),(R Z2247 u43 43),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z650 6),(R Z4032 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1635 u92 92),Z2380,Z3311⟩,⟨⟨Z903,Z4133,Z903,Z903⟩,Z1836,Z2579,Z3568⟩,⟨(R u71 Z1153 71),(R u71 Z2003 71),Z2786,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476951 ok2476951)
