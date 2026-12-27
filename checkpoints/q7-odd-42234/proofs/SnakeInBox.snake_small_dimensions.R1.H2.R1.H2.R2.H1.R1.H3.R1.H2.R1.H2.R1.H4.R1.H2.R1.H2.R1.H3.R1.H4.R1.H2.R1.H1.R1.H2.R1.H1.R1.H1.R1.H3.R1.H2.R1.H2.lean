import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2313934 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17046839422) (lf 155653) (lf 155653)) (lf 499771) (lf 68725718605853) (lf 141304358969569)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 11953868503918561476612) (lf 9445746396616225063072) (lf 3424553)) (node (lf 14832378013) (lf 5436465227) (lf 68727060930667) (lf 3277145)) (node (lf 4228259887) (lf 103366625961301253300994070) (lf 13577312604388730732592) (lf 3539327))) (node (node (node (lf 630801) (lf 12482723880) (lf 630801) (lf 630801)) (lf 16912982172) (lf 139103053717661) (lf 3293443)) (node (node (lf 118208171548823) (lf 128657491050586) (lf 118208171548823) (lf 118208171548823)) (lf 118211393167559) (lf 13208364209916567371846) (lf 3522869)) (node (lf 10805829783) (lf 14966972615) (lf 1135039063399416012) (lf 3424615)) (node (lf 62125695688745) (lf 66526426882121) (lf 206716307046488) (lf 16643981317))) (node (node (node (lf 1695889) (lf 119858981978166) (lf 1695889) (lf 1695889)) (lf 69823216672815) (lf 12913288357382577569822) (lf 3162383)) (node (node (lf 101715631349911) (lf 131957099724906) (lf 101715631349911) (lf 101715631349911)) (lf 110514274869385) (lf 66527500754985) (lf 3473729)) (node (lf 123705863938201) (lf 8855446076609772716176) (lf 69826438291535) (lf 3441009)) (node (lf 169328817618964) (lf 119311441666201) (lf 2089179) (lf 16643981319))) (node (node (node (lf 3422724115) (lf 136351925076026) (lf 3422724115) (lf 3422724115)) (lf 175926021685280) (lf 9371954918371161129118) (lf 3522841)) (node (lf 1286173) (lf 7315497035) (lf 1925227) (lf 3359055)) (node (lf 10920940892388331929608) (lf 12544200349672429731908) (lf 131407411994799) (lf 3539321)) (node (lf 12349530262) (lf 52233044189259) (lf 69826438225983) (lf 14362484822)))) (node (node (node (node (lf 172037) (lf 109961363914776) (lf 172037) (lf 172037)) (lf 4094124077) (lf 123709890978005) (lf 141304224686305)) (node (node (lf 30238247673875) (lf 138552693194836) (lf 30238247673875) (lf 30238247673875)) (lf 14295867589) (lf 1594332549051342914) (lf 3162411)) (node (lf 1302559) (lf 5302214727) (lf 68726792478765) (lf 3178845)) (node (lf 7449468971) (lf 12617996332616565440534) (lf 8892402629997261095088) (lf 10200743941))) (node (node (node (lf 1286289) (lf 14630469672) (lf 1286289) (lf 1286289)) (lf 4228341791) (lf 9298167940976811278492) (lf 3482023)) (node (node (lf 117658348617879) (lf 139652607492186) (lf 117658348617879) (lf 117658348617879)) (lf 117661570236615) (lf 13208364209366475784230) (lf 3473719)) (node (lf 12819095707) (lf 62127843434569) (lf 62129856929871) (lf 3359083)) (node (lf 7583703085) (lf 48933972287513) (lf 141303956054201) (lf 10200743943))) (node (node (node (lf 113261375897744) (lf 131953610063926) (lf 113261375897744) (lf 113261375897744)) (lf 105015911309471) (lf 140202833862875) (lf 3293455)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8560262138234951729288) (lf 62129453998121) (lf 3457347)) (node (lf 56628003282983) (lf 5704933395) (lf 110621361574202983892762670) (lf 3391859)) (node (lf 169328817618964) (lf 123709622493337) (lf 1794235) (lf 10201735192))) (node (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (lf 5033730115) (lf 123710025212113) (lf 3375389)) (node (lf 6241361947) (lf 6241755205) (lf 59930565173291) (lf 3375445)) (node (lf 58827831894059) (lf 12544200349672429617172) (lf 8855513644349823500462) (lf 3391869)) (node (lf 136351858475160) (lf 52232909840411) (lf 1720444884026638398) (lf 1835153)))) (node (node (node (node (lf 319495) (lf 15033630744) (lf 319495) (lf 319495)) (lf 499757) (lf 139103053766869) (lf 1157564759124345056)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 56629748359235) (lf 15839592644) (lf 3522861)) (node (lf 6375612447) (lf 7449731143) (lf 13429788191944845393964) (lf 3244383)) (node (lf 12819243183) (lf 122060287959190) (lf 811091) (lf 13422362629))) (node (node (node (lf 253969) (lf 16107044904) (lf 253969) (lf 253969)) (lf 8523341879) (lf 52232909938767) (lf 3178761)) (node (node (lf 18143619768341) (lf 16644833400) (lf 18143619768341) (lf 18143619768341)) (lf 44535120453701) (lf 15571148998) (lf 3391803)) (node (lf 14966841503) (lf 132505178595529) (lf 62129856897071) (lf 3195245)) (node (lf 16107577488) (lf 123709622509781) (lf 140754200232120) (lf 13422362631))) (node (node (node (lf 401425) (lf 109963645616186) (lf 401425) (lf 401425)) (lf 860289795624386718) (lf 123710025162911) (lf 3195157)) (node (node (lf 50031738740763) (lf 139654620758136) (lf 50031738740763) (lf 50031738740763)) (lf 58829174300739) (lf 15638257865) (lf 3375433)) (node (lf 10847144907794660253702) (lf 6107586627) (lf 132507192090799) (lf 3539315)) (node (lf 34638307581975) (lf 136904298930377) (lf 208915598770268) (lf 12215001142))) (node (node (node (lf 46730922074131) (lf 128656283091016) (lf 46730922074131) (lf 46730922074131)) (lf 6644359235) (lf 141302345490593) (lf 3211553)) (node (lf 4093878293) (lf 13758980293) (lf 13355938164705535475786) (lf 3490133)) (node (lf 4094009387) (lf 120960776315076) (lf 1974385) (lf 3506557)) (node (lf 34638576115739) (lf 12765570287405265141786) (lf 17114718431) (lf 15704662122)))) (node (node (node (node (lf 10201727113) (lf 136349643374616) (lf 10201727113) (lf 10201727113)) (lf 8389107741) (lf 123709890928797) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 138552827412566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 56630687883331) (lf 61029942616103) (lf 3391797)) (node (lf 4228112407) (lf 14966989007) (lf 16980517101) (lf 3514795)) (node (lf 1450033) (lf 1777753) (lf 2039929) (lf 1835013))) (node (node (node (lf 647215) (lf 102266795671606) (lf 647215) (lf 647215)) (lf 34638576148511) (lf 69825364451359) (lf 3244301)) (node (node (lf 10330573011789929414664) (lf 131956831289446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99135754527527676485877768) (lf 66528037642343) (lf 3350935)) (node (lf 2214830105) (lf 132506252353737) (lf 61030076833871) (lf 3309935)) (node (lf 3959873587) (lf 123709622509769) (lf 2072811) (lf 1835015))) (node (node (node (lf 1450129) (lf 15033909306) (lf 1450129) (lf 1450129)) (lf 4228358177) (lf 140202699579599) (lf 3375385)) (node (lf 102815008792731) (lf 12175328519692063703115) (lf 16712081641) (lf 3539273)) (node (lf 1333091880732508168) (lf 51132995624981) (lf 140203907735759) (lf 3424633)) (node (lf 1396149973036613654) (lf 8265118743802991411352) (lf 1711436585126035516) (lf 13422960712))) (node (node (node (lf 46731190542357) (lf 139651399532616) (lf 46731190542357) (lf 46731190542357)) (lf 46734143692867) (lf 8302034753247350751392) (lf 3227943)) (node (lf 10537361557) (lf 14832738501) (lf 13355938164155175485482) (lf 3473751)) (node (lf 11068532865974057410602) (lf 120960574849172) (lf 13577312605488510992464) (lf 3408255)) (node (lf 11584825526706189451290) (lf 51133398294605) (lf 1153061708313116862) (lf 16644186232))))) (node (node (node (node (node (lf 548883) (lf 10200875032) (lf 548883) (lf 548883)) (lf 4094124077) (lf 68725718556749) (lf 141304358904033)) (node (node (lf 10470228117) (lf 128657088397396) (lf 10470228117) (lf 10470228117)) (lf 117111747322053) (lf 7181492323) (lf 3457321)) (node (lf 12684861589) (lf 5436465223) (lf 62129722712141) (lf 3359067)) (node (lf 7449485359) (lf 12617996333166656897046) (lf 141303419363537) (lf 57349))) (node (node (node (lf 368669) (lf 13422362664) (lf 368669) (lf 368669)) (lf 1564735) (lf 9298167940976811344076) (lf 3350935)) (node (node (lf 118209782161559) (lf 131956025983066) (lf 118209782161559) (lf 118209782161559)) (lf 127007486189767) (lf 13208364209916567371814) (lf 3359031)) (node (lf 12819112095) (lf 16040714439) (lf 1957999) (lf 3457383)) (node (lf 7583703087) (lf 48934106505241) (lf 206716307046488) (lf 16912449541))) (node (node (node (lf 1433759) (lf 15033876534) (lf 1433759) (lf 1433759)) (lf 69823216672799) (lf 12913288357382309134366) (lf 3211535)) (node (node (lf 101715094446217) (lf 136355146301546) (lf 101715094446217) (lf 101715094446217)) (lf 119311039013063) (lf 57731273269289) (lf 3522881)) (node (lf 725166411895472272) (lf 5839167571) (lf 69826438291503) (lf 3457393)) (node (lf 20670021682) (lf 136903762043033) (lf 2089147) (lf 16912449543))) (node (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (lf 175926021586976) (lf 9371954918370892693662) (lf 3162395)) (node (lf 2214830107) (lf 5436448837) (lf 61030211084363) (lf 3178833)) (node (lf 1333122667527872520) (lf 12544200349672429731860) (lf 140203773485231) (lf 3187075)) (node (lf 12752183446) (lf 52233044189211) (lf 210015244632158) (lf 14630469649)))) (node (node (node (node (lf 565253) (lf 116558433779736) (lf 565253) (lf 565253)) (lf 4094124061) (lf 123709890977997) (lf 141303956250849)) (node (node (lf 47830433718291) (lf 139652204838996) (lf 47830433718291) (lf 47830433718291)) (lf 116561924391109) (lf 15906709701) (lf 3195179)) (node (lf 2214846491) (lf 6375989323) (lf 68727060930637) (lf 3195229)) (node (lf 4228243495) (lf 122610110881943) (lf 9445818464107209818288) (lf 327685))) (node (node (node (lf 1679505) (lf 1835048) (lf 1679505) (lf 1679505)) (lf 8523341883) (lf 9298154428528259072156) (lf 3514795)) (node (node (lf 117659959230615) (lf 15436873830) (lf 117659959230615) (lf 117659959230615)) (lf 126457663258823) (lf 130857454854342) (lf 3506487)) (node (lf 14966579355) (lf 62127843418185) (lf 62129856929839) (lf 3391851)) (node (lf 7583703081) (lf 66526426865689) (lf 136904835801273) (lf 327687))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 140200551866543) (lf 123710025195679) (lf 3326223)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8560262142083443769480) (lf 66527500509225) (lf 3178821)) (node (lf 56628540153895) (lf 6107619411) (lf 132507192090855) (lf 3424627)) (node (lf 20670021652) (lf 136903762026697) (lf 1144052859522465978) (lf 327697))) (node (node (node (lf 82814444134824463330082835) (lf 119860189937736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 5570601027) (lf 141302345490653) (lf 3490077)) (node (lf 2214830101) (lf 7315497029) (lf 61030076801099) (lf 3391829)) (node (lf 1342104577880981547) (lf 121510599237829) (lf 9372026984762365821102) (lf 3416479)) (node (lf 16644513944) (lf 12765570287955625001034) (lf 1720444884026638398) (lf 15435874321)))) (node (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 499741) (lf 121510733455517) (lf 3162371)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 47834058006599) (lf 1892455) (lf 3178801)) (node (lf 2080595991) (lf 7449862223) (lf 16175177963) (lf 3277151)) (node (lf 16040468655) (lf 118761685827734) (lf 811059) (lf 14227767301))) (node (node (node (lf 385041) (lf 16643981352) (lf 385041) (lf 385041)) (lf 8523341871) (lf 69825364451415) (lf 3227913)) (node (node (lf 48930482233367) (lf 16913268860) (lf 48930482233367) (lf 48930482233367)) (lf 44535120437257) (lf 130857454854342) (lf 3440955)) (node (lf 8191210140627843104918) (lf 132506252353743) (lf 69826572574799) (lf 3309933)) (node (lf 450611) (lf 119311441764553) (lf 136904768684216) (lf 14227767303))) (node (node (node (lf 663569) (lf 116560715481146) (lf 663569) (lf 663569)) (lf 1144019321196232862) (lf 140202833862863) (lf 3211543)) (node (node (lf 50031738707987) (lf 139654889193596) (lf 50031738707987) (lf 50031738707987)) (lf 58829979639883) (lf 136905372803303) (lf 3408201)) (node (lf 10847144912193109417990) (lf 6107586579) (lf 140203907735783) (lf 3252619)) (node (lf 1396149973036711974) (lf 123709622395033) (lf 208915598770236) (lf 12482723857))) (node (node (node (lf 1946329107) (lf 131954818023496) (lf 1946329107) (lf 1946329107)) (lf 6644392003) (lf 141302345474265) (lf 3244321)) (node (lf 6241361941) (lf 14027432133) (lf 13355938164705535475754) (lf 3359063)) (node (lf 7315234859) (lf 990910679573102740) (lf 62129856946281) (lf 3539325)) (node (lf 11584834534455804051498) (lf 14967087323) (lf 17114718399) (lf 16107044881)))) (node (node (node (node (lf 13422952585) (lf 138548666662936) (lf 13422952585) (lf 13422952585)) (lf 8389107757) (lf 139103322218701) (lf 3227907)) (node (node (lf 84023517546408279848181766) (lf 139652339056726) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 56630687948871) (lf 61029808365639) (lf 3424565)) (node (lf 6375596055) (lf 16040730831) (lf 16175177933) (lf 3228003)) (node (lf 26941189365801) (lf 48934106603593) (lf 206716307046488) (lf 15435874309))) (node (node (node (lf 9961593105864873607174) (lf 109963377180726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 69823216705591) (lf 69825364418639) (lf 3260685)) (node (node (lf 10330573015638421454856) (lf 136354877866086) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 99135754527527676485861384) (lf 62129454243913) (lf 3375425)) (node (lf 10625473221738958618640) (lf 8265082710607389065360) (lf 61030076833839) (lf 3342703)) (node (lf 3691405331) (lf 136904298930391) (lf 2072795) (lf 15435874311))) (node (node (node (lf 1712273) (lf 126456320278586) (lf 1712273) (lf 1712273)) (lf 4228259873) (lf 9371954918371161194702) (lf 3408153)) (node (lf 120407194837147) (lf 119860593524939) (lf 16175145161) (lf 3195211)) (node (lf 1333122667527872550) (lf 51133264076869) (lf 140203907735727) (lf 3449251)) (node (lf 104465954168982) (lf 9150562459341049888920) (lf 17249050845) (lf 14227767313))) (node (node (node (lf 5704458261) (lf 117661971955796) (lf 5704458261) (lf 5704458261)) (lf 46734412128323) (lf 9445746397716005191840) (lf 3309863)) (node (lf 14832345243) (lf 15906480325) (lf 16040960235) (lf 3490135)) (node (lf 1433647) (lf 990910679573102740) (lf 13577312605488510992432) (lf 3441023)) (node (lf 11584834533905444192282) (lf 68725718605909) (lf 141304359002361) (lf 16912449553))))) (node (node (node (node (node (lf 1161964988953313284) (lf 100065759117336) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 4094124061) (lf 68725718556701) (lf 141304224751857)) (node (node (lf 14228357269) (lf 131955623329876) (lf 14228357269) (lf 14228357269)) (lf 13758963909) (lf 6913024067) (lf 3506473)) (node (lf 14832345237) (lf 6376005711) (lf 62129722712109) (lf 3391835)) (node (lf 3154468903) (lf 12617969311018801217558) (lf 9445818464107210014928) (lf 139269))) (node (node (node (lf 630829) (lf 14227767336) (lf 630829) (lf 630829)) (lf 4228341815) (lf 8265136760400524181660) (lf 3416479)) (node (node (lf 118209782210711) (lf 136354072559706) (lf 118209782210711) (lf 118209782210711)) (lf 127008023060679) (lf 13208337187768711561254) (lf 3408183)) (node (lf 14966595743) (lf 16040845519) (lf 62129856929895) (lf 3506535)) (node (lf 3288703017) (lf 66526426882073) (lf 141303956185305) (lf 17046683653))) (node (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 96114251522628260181950494) (lf 123710025195735) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 138554169589866) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 119311039013061) (lf 66528037642313) (lf 3547567)) (node (lf 1008894837821505680) (lf 6107603027) (lf 110620845065368920025317422) (lf 3482023)) (node (lf 169328817618964) (lf 123709622493385) (lf 1925339) (lf 17046683655))) (node (node (node (lf 1812127763) (lf 139650460008506) (lf 1812127763) (lf 1812127763)) (lf 175925887369248) (lf 9371950412022486253726) (lf 3195163)) (node (lf 1946378261) (lf 6241787981) (lf 61030211084331) (lf 3211601)) (node (lf 58827026571307) (lf 12544182333624451366932) (lf 140203773452495) (lf 3219847)) (node (lf 136901614297241) (lf 52232909905995) (lf 210015244632126) (lf 14630920282)))) (node (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 8389107771) (lf 139103322218715) (lf 1157564759124410608)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 1630279) (lf 1941737) (lf 3309867)) (node (lf 2214846487) (lf 7449731147) (lf 68727060930605) (lf 3277149)) (node (lf 7449468967) (lf 122609976533143) (lf 9445818464106941382832) (lf 12214255621))) (node (node (node (lf 1679517) (lf 15435874344) (lf 1679517) (lf 1679517)) (lf 4228309039) (lf 9298167940976408625308) (lf 3547567)) (node (node (lf 117659959279767) (lf 15705309290) (lf 117659959279767) (lf 117659959279767)) (lf 126458200178887) (lf 15973810407) (lf 3522871)) (node (lf 12819095703) (lf 12396576851988690042896) (lf 69826572574823) (lf 3441003)) (node (lf 91882494582086001678942224) (lf 66526426767385) (lf 140754200363224) (lf 12214255623))) (node (node (node (lf 139273) (lf 138550679928886) (lf 139273) (lf 139273)) (lf 140200551833775) (lf 123710025162959) (lf 3490067)) (node (node (lf 1269787) (lf 139654083887216) (lf 1269787) (lf 1269787)) (lf 8560262142083443753096) (lf 16175145191) (lf 3195205)) (node (lf 56628540203047) (lf 5839151171) (lf 140203907735787) (lf 3473779)) (node (lf 1499191) (lf 119311307448473) (lf 2072701) (lf 1187880))) (node (node (node (lf 1220629) (lf 15034024008) (lf 1220629) (lf 1220629)) (lf 6644342851) (lf 123710025179345) (lf 3408159)) (node (lf 4093911069) (lf 7315628109) (lf 61030076801067) (lf 3424597)) (node (lf 1342130966160048171) (lf 119311307415701) (lf 9372026984762097385646) (lf 3441021)) (node (lf 1531963) (lf 12765570287955625000986) (lf 1720444884026638398) (lf 15436226662)))) (node (node (node (node (lf 40134926082057) (lf 128653061865496) (lf 40134926082057) (lf 40134926082057)) (lf 1024061) (lf 123709890928845) (lf 3187075)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 56630151028807) (lf 61029942616163) (lf 3309873)) (node (lf 4228112411) (lf 100949364644900102929465414) (lf 16980484331) (lf 3318163)) (node (lf 16040583343) (lf 999917878962077846) (lf 679987) (lf 14362001413))) (node (node (node (lf 647185) (lf 16912449576) (lf 647185) (lf 647185)) (lf 8523341855) (lf 52232909938719) (lf 3178765)) (node (node (lf 18143619751945) (lf 17047486590) (lf 18143619751945) (lf 18143619751945)) (lf 99135754491495030974873608) (lf 15973802182) (lf 3522875)) (node (lf 1318945) (lf 132505178579145) (lf 69826572574767) (lf 3342701)) (node (lf 483379) (lf 136903762043093) (lf 1153058409375531192) (lf 14362001415))) (node (node (node (lf 1187977) (lf 117660227125306) (lf 1187977) (lf 1187977)) (lf 1144019320927797406) (lf 140202833862815) (lf 3227927)) (node (lf 10404224882845128286226) (lf 58829979607107) (lf 132506789404873) (lf 3457353)) (node (lf 26940786663433) (lf 1744981) (lf 132507192058063) (lf 3375481)) (node (lf 1396149973036711958) (lf 136904298930329) (lf 208915598639164) (lf 12483436602))) (node (node (node (lf 5704425491) (lf 136352864600136) (lf 5704425491) (lf 5704425491)) (lf 97322144410151951708749891) (lf 141302345474257) (lf 3277089)) (node (lf 6241624093) (lf 14832771277) (lf 13355938164705535279146) (lf 3408215)) (node (lf 7315267629) (lf 120960776315028) (lf 62129856946225) (lf 3359103)) (node (lf 11584834534455804051482) (lf 999920078253801626) (lf 17114587327) (lf 16107315312)))) (node (node (node (node (lf 237585) (lf 139648178307096) (lf 237585) (lf 237585)) (lf 8389107741) (lf 139103322218653) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 15034171482) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 98531217785703672605851654) (lf 61029808365607) (lf 3473717)) (node (lf 6375858207) (lf 13893198023) (lf 139104396091597) (lf 3359079)) (node (lf 62125695688749) (lf 66526426882133) (lf 25233924200) (lf 15704342533))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 69823216705583) (lf 69825364418591) (lf 3293453)) (node (node (lf 10330573015638421438472) (lf 138553901154406) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 114912455614661) (lf 62129454243881) (lf 3408193)) (node (lf 123705863954589) (lf 8855378520966094717072) (lf 69826438324303) (lf 3375473)) (node (lf 3959840787) (lf 123709622509721) (lf 2072763) (lf 15704342535))) (node (node (node (lf 1543675923) (lf 128655343566906) (lf 1543675923) (lf 1543675923)) (lf 4094042145) (lf 8265145767599913156766) (lf 3473689)) (node (lf 102265185861787) (lf 128656686547147) (lf 16712016073) (lf 3342667)) (node (lf 10920940892388331929608) (lf 51133264076821) (lf 140203773485287) (lf 3473785)) (node (lf 12752191671) (lf 1794139) (lf 1153060608667254972) (lf 14228267092))) (node (node (node (lf 5704491029) (lf 119860995244116) (lf 5704491029) (lf 5704491029)) (lf 46734412161093) (lf 9445746397716005126304) (lf 3375401)) (node (lf 10805813397) (lf 15906611405) (lf 130857723322570) (lf 3539287)) (node (lf 3288719403) (lf 1761367) (lf 13577312605488510795824) (lf 3473791)) (node (lf 104466222637210) (lf 51133398294557) (lf 141304359002337) (lf 16912621692))))) (node (node (node (node (node (lf 73733) (lf 102264782405656) (lf 73733) (lf 73733)) (lf 8389107771) (lf 12839352759550854397980) (lf 141304224751841)) (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (lf 14295834821) (lf 7181459523) (lf 3522857)) (node (lf 14832607389) (lf 7449747535) (lf 68726792478797) (lf 3440987)) (node (lf 4228243499) (lf 12617996333166656798742) (lf 9445818464107210014896) (lf 1187845))) (node (node (node (lf 9887797121271134814212) (lf 14362001448) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228341807) (lf 9298167940976811344028) (lf 3449251)) (node (node (lf 100066162573463) (lf 138553095848026) (lf 100066162573463) (lf 100066162573463)) (lf 127008023109831) (lf 13208364209916567142438) (lf 3424567)) (node (lf 10671579287) (lf 1712209) (lf 69826572574827) (lf 3539303)) (node (lf 62125695672361) (lf 66526426865737) (lf 141303956185273) (lf 1187847))) (node (node (node (lf 1695919) (lf 128655075131446) (lf 1695919) (lf 1695919)) (lf 105015911309487) (lf 123710025195727) (lf 3260687)) (node (node (lf 7969822186296669536392) (lf 139653681234026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7969930299079227113608) (lf 66528037642281) (lf 3391811)) (node (lf 30239724216359) (lf 5704933443) (lf 110621361578709332567638062) (lf 3359091)) (node (lf 20669939732) (lf 136904298930389) (lf 1925307) (lf 10200743953))) (node (node (node (lf 3422740499) (lf 116561655005256) (lf 3422740499) (lf 3422740499)) (lf 4765294659) (lf 123710025212121) (lf 3277083)) (node (lf 4093878299) (lf 7315529805) (lf 59930565173323) (lf 3342673)) (node (lf 58827831877675) (lf 12544200348022960848916) (lf 140203773452463) (lf 3375485)) (node (lf 12416630936) (lf 52232909905947) (lf 210015244501054) (lf 1835025)))) (node (node (node (node (lf 188423) (lf 119856968712216) (lf 188423) (lf 188423)) (lf 68723570860077) (lf 123709890977949) (lf 1157564759124410592)) (node (node (lf 47832447000599) (lf 15034138710) (lf 47832447000599) (lf 47832447000599)) (lf 47833655337027) (lf 1908933) (lf 3457325)) (node (lf 4228128799) (lf 6375989319) (lf 13429734148749316948012) (lf 3342685)) (node (lf 7449600047) (lf 122060287959238) (lf 9445818463007429755056) (lf 12482723845))) (node (node (node (lf 13691486352) (lf 15704342568) (lf 13691486352) (lf 13691486352)) (lf 4228309023) (lf 1826911) (lf 3383707)) (node (node (lf 1253401) (lf 16107962480) (lf 1253401) (lf 1253401)) (lf 1646665) (lf 130857454854342) (lf 3359035)) (node (lf 14966579351) (lf 12396716465226540220432) (lf 62129856897103) (lf 3457387)) (node (lf 11879694480) (lf 12691760790363645214744) (lf 140754200363192) (lf 12482723847))) (node (node (node (lf 270353) (lf 139650191573046) (lf 270353) (lf 270353)) (lf 140200551833759) (lf 140202833862871) (lf 3522835)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 58829979623499) (lf 16712016103) (lf 3227975)) (node (lf 10846928735012546469894) (lf 5839151123) (lf 132507192090831) (lf 3506547)) (node (lf 30239992635415) (lf 136903762026649) (lf 68726792364093) (lf 12214255633))) (node (node (node (lf 1677893651) (lf 126457259802696) (lf 1677893651) (lf 1677893651)) (lf 5033746499) (lf 141302345490641) (lf 3178785)) (node (lf 6241394717) (lf 100344827939109294114947140) (lf 58830516477995) (lf 3473749)) (node (lf 3288703019) (lf 121510330671253) (lf 9372022478413690945710) (lf 3473789)) (node (lf 34638710399003) (lf 12765561280206010400794) (lf 17249067231) (lf 15704342545)))) (node (node (node (node (lf 79791760533807327459983364) (lf 131951596797976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8389107757) (lf 139103322218709) (lf 3195139)) (node (node (lf 84022336846697872777953286) (lf 136353804124246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 56630687899719) (lf 57731273482279) (lf 3375413)) (node (lf 6375596059) (lf 14027448519) (lf 15906726093) (lf 3342687)) (node (lf 130854635831471) (lf 122060220711062) (lf 203416228479026) (lf 14630469637))) (node (node (node (lf 385055) (lf 17046683688) (lf 385055) (lf 385055)) (lf 34638576148527) (lf 69825364451407) (lf 3195149)) (node (node (lf 48930482233365) (lf 128658296356966) (lf 48930482233365) (lf 48930482233365)) (lf 99135754527523827993837576) (lf 1908841) (lf 3309887)) (node (lf 2214846489) (lf 132506252353741) (lf 69826438324327) (lf 3285391)) (node (lf 417811) (lf 119311441764505) (lf 2089213) (lf 14630469639))) (node (node (node (lf 1319057) (lf 119859250413626) (lf 1319057) (lf 1319057)) (lf 4228358193) (lf 140202699612375) (lf 3277079)) (node (lf 10404368998033204142098) (lf 12175328513094859710530) (lf 136904835915977) (lf 3490121)) (node (lf 57727649128487) (lf 48933972369429) (lf 132507192058031) (lf 3408249)) (node (lf 1396146124410372118) (lf 136903761928345) (lf 1711436585126035516) (lf 13422362641))) (node (node (node (lf 1946361877) (lf 138551887888456) (lf 1946361877) (lf 1946361877)) (lf 1613893) (lf 9445746397716005191888) (lf 3326241)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 13355929156955920744490) (lf 3424599)) (node (lf 7315365933) (lf 118761551593620) (lf 62129856913457) (lf 3383707)) (node (lf 11584834534455803985946) (lf 1810525) (lf 140203773386943) (lf 16643981329)))) (node (node (node (node (lf 368657) (lf 12214255656) (lf 368657) (lf 368657)) (lf 12685099164) (lf 139103053717709) (lf 3260675)) (node (node (lf 100615985504407) (lf 126458467762266) (lf 100615985504407) (lf 100615985504407)) (lf 98531217821735768159698950) (lf 56631493189671) (lf 3506485)) (node (lf 86441664369572614550798358) (lf 16040714443) (lf 16980484301) (lf 3408231)) (node (lf 3288719401) (lf 48934106603545) (lf 25233924184) (lf 16107044869))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 69823216705567) (lf 12913148743045081579550) (lf 3326221)) (node (node (lf 88520954929301) (lf 139653412798566) (lf 88520954929301) (lf 88520954929301)) (lf 119310502125765) (lf 66527500755017) (lf 3440961)) (node (lf 123705863954585) (lf 8855446076609906966672) (lf 69826438324271) (lf 3408241)) (node (lf 4094058517) (lf 136903762043081) (lf 2089195) (lf 16107044871))) (node (node (node (lf 1812111379) (lf 131953878499386) (lf 1812111379) (lf 1812111379)) (lf 175926021685296) (lf 9371954918371161194654) (lf 3490073)) (node (lf 119857371906203) (lf 5167996997) (lf 136905372803273) (lf 3457357)) (node (lf 1333122667058085896) (lf 51132995510293) (lf 131407411994831) (lf 3506553)) (node (lf 104465954168982) (lf 52233044189267) (lf 2089087) (lf 14362001425))) (node (node (node (lf 83418980732527781374738436) (lf 15034122324) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11953832472922519257092) (lf 9445746397715736690848) (lf 3408169)) (node (lf 12684894365) (lf 1695823) (lf 1941613) (lf 3227993)) (node (lf 3288719399) (lf 12617996333166656897094) (lf 13577312605488242360368) (lf 3506559)) (node (lf 1548349) (lf 68725718605901) (lf 141304358969585) (lf 17046683665))))))
set_option maxRecDepth 524288 in
private def p2313934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4a12cc009000e24741c9842f12ea18a432e869d017a1e644c487a512a609640e549758b5a12dc1c9828d0016001c36a82b713fe1e424a9c28d0b5a12dc005800713fe1e444ba82b68167275c4a980b2932b15042f1497593761b42498c1b3038d02ce3ca89cb13ae1e540008087000e02cc3c989310f221e64305879f13f61bac312867f0f1606ac264816292631e644fd86e90c5e1dd44cb40b38f2a0004043891d072610bc14680b30f221e64305879f0016001c2f387750c5e1b4415b84c90f1502ce4f38798800302cc50480008f0b146c01746818f0a1d82000c0010f42021c3ca89d90f4a1e641d6879107561e4c059895312620a943cd868109821e2a340c59d0eaa18bc3ba85e50a5a1e7c19c868092a7021c111823103c61e323c2c15f0d0f18b4343478392361792340c59d0eaa1d6431786270eea1afc2f282630a4614dc0cc879d09b60276289858880031e540598087132a1e34000895d0f1602741cc85ad000e12dc269879f0356098c4ee81628c3b1d6c340409d8f320e644ff879107521e4c4ba891c800326543c680b3010e00043c189b90232027432a861d0c8a275c3c28783046608ac01d878f05fe254a4dcc009142e27543d249958f2a26544dc8225046227c24dcc08713721e944ef899093730e6404389c5073226e44f6879107521e4a4cac7950166021c4ca823113af278c3d249b5839623842ea4995942e1e944eb85ff0f361e7c3c58007132a052c4da49dd93ba1a0250bc7990c0e182c3d189b10f3d285614384909427147401748e191c21a6a4afc95f0f1d284647086ec941f26cc3c94a0d8796282e26e85b2941300241cc83a507461e843cc879113fe181c30587a30f3e08540e586990f1618940d586bd04c9281e15284aa9207240c3ba4a0589b216b2501c4d30b59280618385e293ff13742d649fd8ed61a624fdc9330f2e27be222839093af0e644eb89ee93f3105420c802e93ef23b433e49f58ebe197e38c865e93e72374296896e93e31e942e1878e93df1e4c1d487990f22113c4f549b98b5a12dc26f84d713721e7c3cd852d0bc926d60af81ab0d0626d413149ed923a16b421784b70bce26e600387750c5e19f44dc4997932e179c3cd842f13d70a941ca49e98a6e12a2141c41505060dc2351c6a30eee1aea4f3c46b13b5277e4eb87930752277a4f2c6270eb1198e3b1866293c718043cc49e18eb227763ad86be938b16b44e2862f0eea27743cf85e70bca10bc296891d0f361e4c49383a90f21277626989dc938b19f44e249df8f22249c4eec79b02961e2a4edc28706e127564ea87a3042a09844cd86bc93b30eac3c989d793121e624eac5fd0f31274e2f383130bc9274611889cf8366074a4e6c21504c1272e1dd8798939300ec06b8643138f1d9433249c58f16270e25b80070296058c3cd81ab09a61e7a4e0c96d0bcd26fe1bf83110bc526f629985e2937718bc3ba85e69373057c3c549b1801208540e586970d3226c434d49b78d06097c4dac6290d8126ce0058009135926c631786250c4e1dd435e876d0bca097c2ba85d2935f021c0f149ad86860d924d5c2070ba926a634e815f084318a4341441f883e108401749a7838e26964c18698934717544d0c757133f1dac3b4499d8b3e1d5c4cdc6250d32072a4ccc3b50b6524ce00580091265265e30585e50a5a1e7a4c3c3bb130d265625b84bd09861e7c3c885ff13270efc2d64991801206cc0e381d3131f23b434b498d8c4a1c7a4c5c42f072126261d88987889e0e424a0c94102bd261629184ac930718943ab859e8d4318b435049818a32163a4bfc62b0de125f6378897b8e321a7a4bcc76b0dd525de1c88975872625ce22682aa92e30a1c20b837092df17944b6c75512d71ddc3ba49698942259e491875492cb1d643ad874092c70a5425049618daa1d143ae495f8b7a1e8a4aec22303c5256e3ba862f0eaa167a0a9c7850f0600ec0a9864512b31d4c33c4957831a17920e0c1b5040207024aac1f30d5f18bc357495383c61e1c12482470091254626a894f8aa612ca4a6c1b5128d25064a0868292970a1c1664949856e250c34249478012071a4a2c4cf0b59250e31586d6928318a43ae85a0927f0a94497493d879616b249dc29b06fe0c4c25049398dee1d6c3bd4937854a12c2367c7530d9d24d61a5843105360dfa499c34506c924c61d98392925f1344258491392261a62494c00b000e24a2496c4d31257182c2d64929856e0c0c15d4927854a135c2584925836a08340e149238eee1c72490c60107aa16c248fc50b0a1a009a48ec3b50721246e0d987750ef618bc31386970d761a9c0e282610162075248cc323032a012248bc5251155245638e87770cf9244e3b58756922301ec408490f8d521c8e3a28722829b0534472c8e50009243603681c69217023c0ea49098296074a483c9030de5186630c80750c2e0012482c6250dd60d8a481c62f0dd1240625c88ff8b3a23f63ab88fb8c4a1a640e148f98c8623de01386190c6d23d629284a28c27184c00248f3800a009c30987630c6923c60e988ef8eaa23b63bb86a28a3f147c01748eb84761792474c2150ba5239e152838e91cb00ec30b87650c85238e321803a91c3189c3b648df81460e4a46ec4b90b39236e46a859e91b3220425c888491af223c1d0886c91ab22c443f839d111d) (ReplayFast.packedGroup 6 0x2a9e3bb873c953b18bc3b38a22884b1a642ea43f387e62ab43fa8425153a1ff455387f9100210bc1fb805b00b2167425b8aaf1567163c2c684ff0a462ac62e886990bc52abe5538425153a11ac30743f3955a1fd42128a9d0ffa200421783f700b60164020803d0eaa1d5c31786250eea1da42f185d10a4613fc2c5846b07e52ab62128a9d0ffa200421783f7154a2aae3ba862f0ece2aa62ea85d10a021fc42e382070fa92a962f38aa504561f52553c0a9076a10944008a9d0ffa10bc1fb8041007a08542ea87670c5e1dd42f3822b0faa2a943fa8a050c160fce1f98460954b2984551c5c70fe12a8602b805501462a7e0f280c8953b02a4020803d0822105c23048fb91f61af254dc5251533120c25044678366070a22bc0a314011096014802b089e115c2db8428815300ac01480a908ce113c22b842488cf119c3f44a978a46178a54ac2a50fd92a4e02d8055054a135c1df82ca95230efc2d94a7780f6071a4bac14b0945119e40080a90fba10bc1fb846708d611143f28a770ff216c42d6894512ea1fb24c6c14b0b2e128c4c6874892eb0d1426e84d90fb21f343fa852d15221f440f287c900f60ea44ba8362952306cc0a5823113862a3e0e98a8d8ef62a2e3ad86a695131dec543c75b0e4129de53b8800950b13043e64a8186c6260e4c186ea945b0eac5164a77815211143f287dd068a119c53b842f07ee2a0431787750bce2a0e11585bd0fa92a063aa8a7d0eaa1ba402d805700aa16742cf84b7074e1f6416582cd071a09dc062806d06cd29fe1d5859e94fb167c1d587c894ef02a40158029085a111421540a981521fa2534c6fb0e321aaa483c6f50ed61d2230ac37f120e0d82054c4670fba1f8430a87f9015210bc1fb8a690f9229dc53dc7e114f30e742cf4a77873a29d63ab86250dd628e2534c39d0686016c02b8055018a01b43e68a5f0dd21bac31786250de61d5c1bf85a1051a12dc2658a688c2b02a43f087dd085e0fdc02b805500521fa42358a750c2926e61a184dd099e1f643f6839b052e26e452f4a7586860e7c03d8a5f0dd218bc37985ad06fe29ce53984cf0fd929ce14b84dd0fb129c60d581608c2b1f24056c085018902a604387dd0fc20d0c21783f700b6015405487f9073a0e0c379862f0dd21d541b082770b4212dc1668614815300f4054805700aa00a405681e514df021406540ad807a02b2536c9970ea929ae047838294d30b2c3ec4a67807a02a2532c1ab0af5298e1a1836094c3149c2f14a5f86860d8a52ec7810d870984316c62d0d85296e29b84a094b306e40ea4a578a6e128a52ac22503a9294e2dd846494a31e9c3c3804b00e201e447946178eca185a47cc8f90075293e1468384949b06cc0ea4a4b8a6e26c2524c077038926b603d89ac948f08041304a45836a08040e146358c6a009a521c2150baa260c3b44a418eae28fe3128769144528f626687ec94771f2451cc343146f01ec1b1435f86be072a51ac3b90c2b28ac3ec46138c2a184a519c29706fd28b62cd807b145a1d7a518c5d1145f01ec3b88a2d92fe0d8a515c4cb0f9928a62e88a278ed21894512c7570b35288e10a85d4944301ec0e24a1f8076151432487150e7128760b383ed07d6033c06982d5059e23ca50dc2f705e6124250cc5570959107620e802e93c70a9c4f14a1785f20a2a507ca0f10da0eec4344a0f877e0f444474a098aae1632394c05700b61f843f483bb08fd0f962eb87670c5e1ca43a384f107ca165a198c55906621632500c3b7072527ee040841906f527c626a84ac93db163c0c9858493cf1dec4f2859a8dab1d1436a49e38aaa12aa4efc0090366269a4eec4ff0921031e06480c701fa02124ecc4710191275e14684b493ab105c4e5c28706f527164bc8756936308c42f2495f8c5e1bcc1bf494d8ba21a664b587668c571e844a680010f1226c43ca862b0b620f543cc462b801207943c6878b0366071c34c869f0c4a18ac33f86f112be16b41cc83cf141d26c60008789078616c40008789078600240f2878d0f1606cc0e386990c4a19fc2d6895f800e12dc4af494d8f42021c4a687990c0e182c30087a30f3e1e944d882230462077c3c649918c4a1a64492494d80021e2400481e50b4e1e343c581b3038e1a5c34c862f0c4a1dd433f86bd129a1e9411889910bca052c29184ad0f35253600385ff0f3e06ac0ac81d10bf6253412f49c38462179a4ddc93906fd1bde3ad86f69373241c1bf49978eee1bca4bac9030bc5257e4e1815e92bb06ac0b14685890612e4059c2970941000605987a1000200242cf87570c4a1a64342494d842a1e8a494c30514011b5e15282ca8c971c5c311c03b0c46192a0a9c20d03e902ce059808f011a0004043895d02a600243cc83c70f2626cc378862b0d3e1a160e582150402257a341c2fd005d054e0a98799026a002c00480070b5a27fc25b87910f161a0c0b1867f0d0a189431586990dd61b5c0e582bb042a0c9c3d1848107ee105c1b487928d0706ac26c879e8c5325343c74153800e002405e865d0c521b54341800b0b5a27fc25b87910f1624a415b815f02c6067c14b815292bb1e343cc86070c1618043d1879f0f4a25744d849538446077a059c795139602ca12cc59506c902ce04380010f2a02cc12c879313fe1e443cc85ad096e27ec00580070dd6189436982b7051a)) (q (ReplayFast.packedGroup 6 0x162c29189b095c307c45708af094e7016c02c8a7295e3292c3fe8add0fea02a402d805900ae00a401583f7085a11fc1cc859f0eae1dac3b485d114e713fc5394a4b8fa22ba440087fd15ba1fd4054805b00b200a401583f714962bcc3ee842d08e60e3c15282310fb20e9c2cf87570eb21dac3ad87690ef617442f284ff15e12bce57081f095e3148c560c4cd0b11292e3e88ae9100208c43f687d115d220043fe8add0fea016c02c8ac10eda1d9c3ad87770eb21dd42ce85e5149612dc291809d0fe12bbe3b68aed95160752356c6c50d592bae39184a08bb712fc3ec83b30bb52ba62e081f095bb07c456e8ae188121fa256ec1f115c22b741cc802900560fdc3fe842d07721f642628a410b352b7657187fd15ba07c41fb859d0eae1dac3b482c715cf17143f84ae58b822002571c1f115c310343f44add898a2a543ec4adb86fe128439186f895a3016c02a8041154b0ab416546a792da178a322cacb0bcd117654485e283e307c4054805b00ae00a401583f708ba1ff4214842b08fe2b440f8845d005200ac214842b0fca1ff455280a907ee19143fc86a70fda176c520859c8bb712dc25f85da8d4f1fe43fe838f054a1f641c8808714461db43ad86a70eb2167c1d687c901461f441188a4c8c8b016c02b847f0c160e3c14686448cf3088c0ee46458fea2b743ea8a230fea2b6c3b387770eea1fd42ef87a700962b843f6852d0bca178c08e8233086e00ec32287530cf22a8c296876d0eb61c8424189e9094212f40a74ae1807e010426785c715bf15ac2564adb8ece1ddc3ba823115b52b7611589ab0ece1ddc3ba8adb8bca148c29687ed15b3133c2564ad7875a168a552c0a900b607c402b802900561174214847f08561ff41fb8aa515a3200430086030b861fe43fa87d5159a2b3e4d58aa995aa1db2552c7e50fc202a402d81f100ae00a4015845d085211fc2198acf0ff2182c3fa8aa90ece1ddc3ba8aa4955302a402d81f100ae00a4015845d085211fc56787f90c161fd43fe83f715512b3e0f8845d005600a421587e50fc210cc56787d90742256c014802b08ba07c421587e50fc210cc56787d90bce178c11587d515ae1d6c3ac8ad095af11743fe87e50fc20d2c21983f70e0e1db41f585d109c62a8a567c94b159e12dc26e85e315961fe256ac75b0eb21672569c9b90fd92b461d0859e959f252c26884db0fda14b43fa4acd896e13142edc94b0fb111762ed845c959725b42ce4a9580b6015425b84b9152a0b2a22ec1f1015211724a5c05b00aa252a22ec05b00ae1172564c77d0afe1d0e3a28742957707c4054805b00ae117430387e8956b166c559c9c506c12a5e2688a1492f7182423f47298a32016c02c860509b2163a22ec47f0fd107c63f280a9005200ac3f4847303e21f8439483b10ff210ac23983f707621f741dc87d9077a11743e446f18de225ec0e2445d868a11743fa84c5145929ce266858e945308ac2f249b98a5a0a5c332c9bb0bc507c60f887f90fd20f1c1e887d907aa1f243ee87e506960e641fb8665100210cc03d8a5f13721ba43bb86f30eea0dfc14682970fda2a5c25546658fd200ac01481f10ff20f1c51441f18fca00a401581f1086620043328a298b6e10aa513c3d30fb125a6322803a923f001430d87530f9a19140a4803a88bb117451646658fca07c421988010fd211cc1cc83f7078a105c3fe87d900b6016433286270b1a162c25b84ff1451199631b87d88c870a5c1c246378fea0b7e16f85bf0fe1189e29185530a9a1fb425f829709d725a42cd42df898a289c16341f18fd21f941a5847307321e9c025878707ee189c400859f0eae1d643aa876b0eb61ddc37587690e0a1d243bd86f307d60fb42f185e706fe0e0c0c78311023209bc032803b0c861d9433286370db607c43ee84170ffa2acc2e885d50fea039c48f41f194be0d8407282df01aa0b5c0f884eb0b2d260626684908c4f0e642cf85b70c4d18be0d587cc8c4f1f941a583990eaa1ddc379838306fe1d5c3b587050ed21e9c025878707ee1ff42e885d507d60fb417080e702ee09bc03288f28c4b131c3e64463899e16ba22ec05b00b212dc4c043f38996168a1c0c4bf0fd90b1e28085d081630b1c3ec40a988c602a42e187d4815311743fe821515921f4455d87f901522ad43fa83f30fc210bc1fb89ab036a1d9c3b4876d0c5e189431386f30d7a1a6c3f483c7081211ac2d685b10fca07941a581c50f921f340d58a7304ca02dc058838095930fdc22e87fd158f08540d98ac5955e1752561c6270d36070a55dc3f30fc202a456187690c4a1d5c2cf859d074212dc55d87d8958711743fe8ac187ee288a2ecc2150bb12ad655a846b0fd12afe1d08abd897e166a55dc05b00aa0a1c16683990b3d2ad61fb80a907e61f84231845d0ffa016c02c8abd0ff22ad42c68ab994822aea55ac5230aa615343f68ab5096e2aec3aa862f0e3a128414b8ab8956b1ff402d805900aa163c27f85d10ed218943ab859f07320e8455a4abd89b216b41e387e8957712dc2ce4ab989b61f622a6c5530a9a1fb424187f088bb0fcc0548041007a104420b845c88c70fcc0548041007a118c2048464956f14b42f14ab380b6016455984b70b3a1d543ab862f0c4a1dd43b485e30ba2148c27f858a9567016c02c8ab2956b252c3ec4aaf8ee61a840e14aad8eea) (ReplayFast.packedGroup 6 0x2d3624185370d8e1de42f14b4b8ef62d2634d8774968f0c8c1544b45899e12aa5a0cb4111692d0e2cf8b3f967e1d5a5a0c75116772cec59fc9fd14892cf625888ba96771de43a34b39834215fa59bc3cf166b07942d84b3381a623ca52bc4d70b591f963f28048922f08043bbc1ab0df51dae0da86c68ecb1d4c06a476383ca16ba3adc65512d11d4e4e388e28ea322d444e8433111d1d3e0dc81d28e9b217411281f48e9700540b147498906295a39bc7370e8f08ac2f347458a4a13c239bc9c31071117e11d85e688b7117c022845a8e6322c443683ad10211c6638c88b08e37245c456401b80aa006a38cc88f074a204238ac377020a0dc2385c20d0ba51c161e5870389ae16ca37fc22504bd1bee0dc82250296074c35cc6a304bd005e026800d002d009e35c80268cef1ae433b403b8e2a00ea002c715000918ee39b863a8c431cdc310461f8e6e187a244c7530911186e3a9861a8dc31d4c37f46558ea61952319c7530c651b7e3b287308db71d9438546c98eca1b6a345c7650d1519463b286508d131d8c344466b8eb619aa363c76b0e9119363b5864c8d8b1dac38246b18ed61ac2334c7770cd10c563bb83148d6b1ddc38141798d8a05e2035c6c500d51a4636286b48cc31b1433046478e32191a31fc7190c7d1a3e38c86fa85df1d1417742758e8a09d2324c7450c91165e3a885968cdb1d3c2cb466b8e96165a334c7470b2d193e3a6859689131c6c24443158dc20c52177c6df05dd09d636482748c9b1b1c13a41798d2205e2324c68f02f1047e336811e81ef19a407b46478cd603da035c64f00d518fe326806a8077192401d463b8c8e00ea013c63f004d18e631c80268c4318ec01340058c42001230fc61f0009186e30d8004829b00440a648db91b622c2342c5250d0927a624189e8960b13445824099801e02620d6c051035904ee027813a80ff002403f4097801e025a04dc00f013505460088150829f00440a7429f80260a7a14ec013053909fe005827e865b014c1964017800e005a197c053065d2cc626e8a9095e3016c578409d899a02721a0c05b06810cee02d833a867f016c19f433d80b60cf20d7c059035d06c602c81b08287015c0a1414580ae051257bc2f105b92bd657b8af4949f07542ca84b3949e12ca597c2a709692cb655685e49657161c18d858e8e5f1d143974b27964e167a34dc75b0d352ca6219887c8e571dac3954b278ed21d5a592c34b10f52a6607985d48c83190401d4281852e2a62133c2b90576099c1404b23843a1752590c18f031a074a58fc0f3038918f601387150c792c762198b1b86960dfa58cc5010ba52c5e0d9808f03ae29a41c34b09961215e230bc61700092c4e03681c48d9b1d9436645e18a4617845894b1581f20212589c387051a12ba588caad0af51da63b587690ba52c3e29b85e2954f1404441496792ce166a38ecaa70e392c361a5887c961715ec584c5d3133e1cfa142c28509211c863ad872109452c1e0dc823b03e92c1615184b0960710f42f34b01811e0e8c1c24aa18b262a842f24aff905622bc45a8859035608ac12f441d91fa167a20dc41b08390c0e181837e95fb00b410f4afb83ca028c0f04af98bfe16b257bc5c10b92219257ac8a90b86215a578c2f706752bae0dc822503a51d263a4859695cf09340244ae5836a06cc41c4ae3876a0dd254ec2ab072d19063b18640920f165c483837e94a300ec04b86470e6e195a3bac1b503851bce48781d286d72b8c1b546eb8366242a239c4ff0ba110b60d5858086d72bcc1b540b180b60154146829701610dae3fe85db06d61fb40f880a900b6015c014802b07ee1f74216847308fe0e641ea83d10f921f6414b86f30fea12ec37587750942120c5734a3780f61dc44bf8a5e8eeb149457346eb86861c7c3b586eb146d1bce3f68343052e016c02c84d90b1e163427f85130a461fc424186f30ed61c7c25084c30f991bce37587690e560d841b185d709e609f413c817114a111ce2ed836b06fa016c02a804108e6180430586f30fb2137455246f386d61fb440087f50a5a176c1a183f7052e0e6c25d8a9d0de61c743ba8385094e179404381d10446078c3e8409d80b601642a5809c86d70dac2e281f08ddb1bb43ad8adf8eda288a56ec75b0dd90dae267836b0b5a2b7430587e895bb07c456e8ae3005600fc014804106aa10b43008ade86d7133c1b584730fd10dae571802b15ca1484014802b06d610b41e88a4a86d70dac2484ae58ffa0e642ed81f107ee29cc3f4840907aa1f743e48a31868628c22edc1f10b76176a550caeb0ef9292e14584908bb7292c2ed87f90fc200a401583b5077610b2525c3f703e21ff452587d101521f841c880870b921f54572823b15412b860d58262954306cc5778a2294971ff43f085db0ff207c41fb87e908120eec3ee8aa10f9226d610a807b136928d63b687598eb61a6c0e545db8fc202a4014802b15c61d645708a4b0b3628d421685db0fda1f3426587d915d30ecc4734a358152016c02b8ae9146a11fa574c1f108121f7405484730722028c53e4ae183e202a41cc839101461f241d58add8fd210243ee4a4b8ffa0fdc520475995d220043fe8add0fea02a402d8057005200ac1fb87d114962b843f687590b3a167c2ed839908fe10b23acc05b00b21d5c3ac876b0eb61da43bd85d109fe))) (q (q (ReplayFast.packedGroup 6 0x1ae45988b10e8e21fc0da806b00f60eac4d3406b90fe1f9c3cc87b9036a2c7c44e8751086e10e4219806b17c20f042cf8b630eae0fe41f186b111ee2d3c4718b950bc901ae1a287e70f321ee40da83a710da2e0c2ce87570eaa1d8436388ed045617942918ba91156150c24e848511c625a40e986170caa034c03a809b00d52ea62688a0696c71f9c3cc87b9036a167c5c98b62963f2ea443f4abb836a07140fa81f300ea045c55d420b84162c7a5f4c2ed11ed2f9e345816c97cb08040fa4a49836a082c5244be38eba1c8c2534be18b3e244c5c44bdf841e174c0b981f2967314d459c4b4f847e08f4471431192520c4415c41f783722d3a0bcc1f303ee06f406b4113916a044c0da8179041a227411589250d2e1a84357896b0ee607d42f383e313552f7634c85e6822722d408983dd02f208ac4e4c7e70f321ee40da820d17b21db43b3869b0d5e25ac0e281f50bca179c4e980e500be2f2408b89c897b7271c06b4bd9836a08344d585d305da255438680e901e607d45ebc1c517ab1a6c359470d880e188438649df93be1e324aac1b512a92f4e1c3837f00d2025a5e8c69b03912f3e29b88ba979b01b45714bcb89d205b2000c009000e000405c4bc78c7a1ccc28749178d3e197c05c4663836a066c0e2862100be199c06b43c1934a066a089c8b502f208ac41583c10cc606d41068bc70bce1dec3bc869b0dee267c35881c5135607d403d835906ba044c4088383122e223a5e3c1b5041a045c21e81f5111e1acc34d81c500f6245c408466387ba2f1c3f38799036a08345e486630bc92f260da820d031207cc5a486b2978f1f9c3cc87b907ba2efa5e2c07503912efe0da820d11b6274c331c77b0ef21a6c4cf86b11712066c4d581f508062efc331863491b706d4106863b0c82199c46d89ab0ba6100c202863512ab066c0b989550d2d236e0da876d0ece1a6c3578bbf03e90f060da820d07821d5c3aa899f0d6225ac2e981f30bca13942e288ac878322c441587e906aa16742cf88db096e130426584c7075622ac43688af10220f044f18a070142155c0244bc389da05b25e0c3c316f12efe0da8b89038a01d406b4bbd869201d41b14bbb8e46193a1ecc4dd07b126fe21d89be97730c441bf49bb887626ec4ca4bb7841a2ed63ab89fd0ee92ece4d58bb18eda2ebe34d8924868f19041a388e2817b01e405e4bad89aa281a1a3c635068e185a0bcc179175716ec4594ba990561f9c3cc87b907ba08045d28774974f14dc4564ba5840208ac0da86970d3e27f4357896b12fe1af40fa81f30bca179c130825f022e062418980e3034a190447186230cde18d44e387170276035c21f807b073e0d3c52f82e906c92e8e45785271159262e352877903aa179c043898a97430f5c4ff4b9f8686226a5cec225109d2e6e3788a5e97330f0c59a43c187820a941c94b97809a01440b1426d84da1b1a5cac18903f52e4e1a4807515010d1e1a3827b06c11d6e0ea8b210eb602625c8c3bf05992e3e1a384870cd52e361a1838297170d0c3354b89836a082c5c2c07d03892e0600a81609683133425642bb802a0aea55dc1891391283e27381f484e7040c10f417995762d04459882b04e622c40bc86a10ec216742658b8310d905e643f889d116a06d45078179038e227421c843710fe0d143f387990f7206d403a8b81074e21b45c2877b170616745b1c75716c62d7a5c3c48511c92d8e21c843716ea2d8a5c1cb8310552e1641589e50b3a2e0e25b84c1126e22aa5c0c7e70f321ee40da859f0eae1d544bc86c712d60d841368b5f16c7185c5b188e282f306d40e3887f113a20ac50788b502f21d1a0edc0a303b505e643f807500fa22741a287e70f321ee40da877b0ef219ac36283ed07d603440bc8b5f8b7222b2507c82b03361f9c3cc87b9116a06d41fc83fd11ee2d7c3aa8a0f12d610dc21c85b911c622b45b1c23d0a7e17925afc3f70b3a167c263835d115e071428c8b5e941f1f9c3dc88b50eaa25ac2f385e30b7208fc11e88ad0a7a238a139cabb10fe22741a2882b116622d40da8b4106fa245c408807b04e6070434b869f12d619a44bf865f06ca09dc2dc88ad090622ac26785ad0922283c28c8015115e02e429380870bca23ac11181e31085245e1e185ad0b62133c26c81e5115622bc48b884289cf1a443c0427387320ea42d684dd10d90826455852d115d066e0da8b6282f309cc3bc86c50f02287416782d309ce185c309863511c608240cd817896ff0d4c30d4b77876a16b25b6c7eb0f7623e255dcb4115762db421788b50f7222cc3cc87e71056227445885b9086e10e44568b7f15d22ddc4554b7f91622dac4364b7d967e16725bdc3b716f3028c1c84b77898216743ab8b710eb92dd62438b7386a21b1a5b8c723036a120c363835306a22dbc251853b11c92dbe0a488e496db2cec45a4b6b967e2da6265859c96cf1a9c2ce433b94360cea5b2c83316aa23225b1c20903852aee5a088b3076a16b426784d9096e2aec217838f051a22d445788ab0b7214b4456848309421c8c3be8a2896c3052c3a44abb916a06d43a3877b0d362d8455d841e96c30ed42d68ae306e201b424581c516bf07fc2ee495f92be1d525aec87f073621b25adc9390bc52d66316878096af0a5c56d4b558356097a5a9c4cf09ba21ba5a8c77b0d3629125a7c23b03a9) (ReplayFast.packedGroup 6 0x7261a283ec8133026432b88310456283c0e486910bcd07263c587cb041a06d43bd87790d36267c35889ab0ba630240f981c903e92d961d5807b0b3e244e48981c496bf0e745c64a0f8f561e2c3e58b5f141e1de4348c5e50a4e20bc5d887ab0f161f2c3488b648ccb0a4c3324b658b8a20a259dca6d0b3d23f6561877a8caf026432b891711f9283e10681b5133e1ac44d585d318121a440fa850b12ab03a4386491797d62ebc35f48fd980208ac3f9879f11fa2ec410689ab0ba6100c20289550c7a1ccc48b850e93ab06244714917836a2d24272c6b30ef6139247ecbb1110a1fcc3cf820d13562f642198bd7112918ae00480070c56251c48b878891b702ec33086fc8cc71214335465781322bfc59d865713aa198c47e822b0fee1f043d0820d036a10cc34888970eda0ef41d8869b103228844434663976223f411587f70f821e8410681b513562f64202840311b61a5c5108663103210f41de889693ab08ac32b88fd0fee1f043d089d517621a4621c8437041a06d44d58c0907c60ffc20081f511ee1a4447187811851275632b88fd0fee1f043d0820d036a22944ea876d0ece1a6c46d81c5110e01b45ca49d58cae23f43fb87c10f422f6446d86bb16c9198e10681b5177e198c5078c2891b708340da86af12d607d461489d3022e236a30ccb8f0c3123f610681b511fa303a272c1f309ca179232bc7f30f3e1efc10681b50456249434b86a10d5e25ac3b981f303ea17944d58189022e0f8c5df8bd8817f1a443b9409995fe27545f8883510622cec04c83bb104e10cc2dd8828813310bc30387ab0f9606d42dd822b040220a421b84390866209c05f882501321a5c4fe86af12d61af40f98c290bca097c471852703522f9a04cc827040208ac3d587cb036a07145c4807b00ea200c5cc881f18622a2c3ad81d50bca02643c086570c5a18ec0d1825e986308ac35f877b04c230a45c14bf1967630c45f888ca98632fc461840bf8c0e105c608891d186602fc23d4c338c0e105c608847b01fa020a618c20104561fcc3df81b50b76228c21b8439148a1a5c4fe86af12d61af40f981f50bca097c1f38189034a19a447184ed17cd2e5620483748c97192c21f49d593aa20d4418822b16a217942938b9496d71b8c19649d593aa2daa617c05300a215fa616c05700b6176c23e4c29847a14d42f24c2181fa120260fc345184102a6614805700b602a42404c11882e0dd24eacaff13aa232c60f8c1093ab275459d4c2b868a06d403a80d30c7d30a602b805b08fd309e009800f0709309624186c698470cb401386e698430fc41f580d3019e0fe44794b6b96d63084576c22b15d930866078c1f8ec218b45f54b6b91922dac4394bd387422f4a60ec22b17c22d642f349d593aa08ac60e85e50ef61e044f2862d181e2d9260ec5271836303c2dc88c298371d8460cc62d17c12fbe05181e295db2d94574c20117dd281e1dc897093ab10bc0da88c90f7e1fcc115820113aa205c503859d0eae1d543b089fd0d6225ac31681c503ea07cc4e985e504c203ac08b81891705281e1e988c9045610bc0da84b709822cfc45c859f15d2225450382a50a460e542f2808701461dec576884895d310cc1ce88a3182622124eac8c9040206d4574859d0eae27f40e28a2100da22141e289d495d3232426088b9167e167c53f83a5110a2ba444a4c1780f60d9260ac3c5182710244ed48e78772239a5b2c20116c9304646788cb181f131c2ce4c0d89a212b2605c4a10b220dfa604c20f180f14342e94c0589aa24da601c4db14292ffe26a898497ef14242e94bc982961d3a06ec12701b92e96243861a95ff01ac45a428f851e2fda4e4c3b306e1243602e8098882324341bb41138822276a035c1b5022601ac3dc87990fce20ac57f88b3041a08ac4e4887f1806179c4e985e517922ffc5d2876d0ece1dcc34d86af0c5a2e240fa8261022e2e0e5c1813a974b1e643f387b913560fec5d28924980708340da877b0ef21e0434d899f0d6218b45c489ab03ea09841fd84030216198a4e4c22b041a0d5460089c907ba1d445eb8bb2980308ac5afcb5f0bcd2ffe10681b514421a5c35086af0ee607d44d5811707f6236a0e4c3fb08061014310863d0cce1a340e4807506b2035c335803717952f5e0da83f707c62b8c0fa806d17ad2bfe0f6860504022fbc57f4bfd91c207125fdc3d714152fe6143837697ef0d341bf4bf5834e14342bd4bf3896e16ca54fc6f707110a7e00a829e8e070f5c381429d81460f0c54f427184e20a725f8c22b040206ac12f8bef96921afa14fc2bb057209e414f4bed89ae12b2524ca49033623da5f5c22b17c308045aa42f78796137414382cd09220b2417b833f862e0cfa065c01b0195183e1e589da80d7044c03585cd0c1d2eae289849096bf2ebc3bd4b438d1205b2035cb51036a01ac459882b11621d1c2178b4310222eac3a88b7b076e210c1158b5f15d20e44436808709960754477c8ef0b392dc619585030af12d0e2dd8b430ea12d7e10588aa968710bc2dd889d087210dc45887e70f321ee45a188ab098216743ab875d16e22d7a5a1c0af11622ba43988b429753148c5a04b958b7220ba5c1c63b0ce90c46265801506212d8e04380b8969f07ac0ee4b1f8d621af24d3c4cb0e950f0607c8082841713040a5859d11de1d3a04dc1b50415)) (q (ReplayFast.packedGroup 6 0xa3c55284891475024607a87a70f0e024402e861b096612dc07a85a30eaa0244244805d012d122607a808700aa015c03680c50f9212cc25b85a30eae25e455283f715e628e43ee4091896612dc2d187550eae25e460984b301ea247c3f684cd0fea1e9c3c3896b14c2024430d8489069e019c3344091923e1fb425984cd0fea17844b580f5012e1e9c025809112d2194e29a82330bd5025e3d387870c2e194c4c187d9123e1fb425984cd0fea17844b58a2b0f9a12dc07a87a70096168c3ae8761084218b404b808d002a25a429a81a10bd6062c0b04097812e04640868ae09457247c3f684b3099a1fd425b80f513061f643d3804b0f0e025404985a30eaa25ac4cb8cd5051e178451588e499ab12cc25b85a30eae25e407a808700aa015c04787c9018a01b4609caa514770fdc5798a5f0fb928ae12085350bd517864b589bc8967260c48f87ed0b3e1d544b584b3154a178c291837d00820aa425744b381ea021c2cf875707ee07c44bc805700aa1fa420487dd14be01b40628a3a81eb260c3ec8a2b096617843ee834301ea00fc01e80410eae1a9c4bc899f08662a943f287e907ee10341b087fd181709dc4ee85d0896717843ee80f513061f6448f84b3145728ac2cd44b38a460d0c3f68755132e12ca2f0caf30bc12ce627f85888bc303d448f87ed154a2ce42cf87550d4e25ac2f085e69673260c3ec868f0ebe2b46515859c81eb123c07a87dd15e60dc207ac91f0fda13343fa87cd096e260c3ec87a7009600fc01e878700820d0c2cd87570eba1d544bc899f0e86265c1c18cab070a32ec21e8aa50fca1fa41fb840d156a1ff413e82b10baa17440bb80f511ee2ce44714aa580b6015c21784790fd1260e48f87ed00b60154268894b05960b343ee828d04ee2cec1a1805b00ae0dfc21787e908f20fdc4c18360923f0df402d8055154a335466b875d0eaa1c8c4b589971826247c3ec8ad10fba0d0c1bf828d0596136c55b87f4923f265c4b587a700961e1c14b8a33070e302c2c8834f069a15042f384a50232247a568c49306fa2b4426d82870fea02c42968c0a9827177c1be805b00ae00f40208c1299af177c1be805b00ae00f40208cd718270e741d087dd0fd21f64609846503e211e266bc37d154a166a66ac37d154a016c02b803f007a010421784330fca1fa423c84090fba0e742cd8cd50ea92a96249805b00aa010425b84bf154a1f6266ac92312d61fa401e803f008210cc3f28057085e016c23c84090fba0d0c1ce840d0ffa0fdc21d843d0f4e012c3c3859b156a1d5c13b8979133e02c41b185d10baa03c4175817711ee238c2a184a703161792669c83910ca2d8442e4b1f963e07ca668c6230e75302e49189971815333e1cf8a38999b0e8c5ab4ccb876a0dc25bfc35116fd1d961f883eb022a03a43b24cc9868a0e9c65f4cc78bca274c088818311c506ee0dd861a855b0b3415682c883a72f240e981d50296023c4094bc991222f2442a4cc5835223e2661c4330bc5330617882da997f1b1c51248ff836623fa61ac305186932f621e82350bd532ee1c2830f0705055626f815494af0f4452b49c5938a0d9265cc12701bd32de2198a60996b181c0aac3d10b5902ee05d815504c532ce2048378995300546544cb1814a078a657c43b132932ae1a58caa995b06642c44cab88660e0a654c291056d329e11a88f8994b10cc2f34ca387a20b22650c3430709044608781110bcd327e05183bd13dd32760a1847e993706ac10a8b0a8693267c35e417f831605fc12f41bb83760d2436348f380ba23ca64cc27911e5293e54586f7149d325e1fd85d4992b0d141fd8362992708440e14c91861e128251fca3f0d79323e1d3859e991b25640a848fd842a06cc47e4bdd87f610cc5ee8a229917085412f4c89836608bc04a81d4970b084c5c249e18b3e27841304c8788760a4c1bf4a47844a291a642c5270bc9320e2f389d30c95320610a8b648de301ec1cf86f1147131fe0f385b0962f052c14b8b1698fb2ff42e942438a7a190208dc24303aa046c2f34c078436301a63dc59f18f329b41c24c778806174263acabb0e19263e4c781c498e71ab40eb4c3d868a30f2638c297160130f603d8c3c98df19a43aa498d8a4a120c4c643698a6610ec2f540ed84c603b412f42b385660da2636c2e305ca298a635c0f504c203bc0758a5e81eb03d40788a5e98d3068c590857a98cf090459085e498cb08c40e94c638a5a2c2a37fc1ab0dfd318614b8a9a98bf19a43b34c5d87620dd262dc517005d31660a5848503ae024c30d425b8296023c14b84c3002a2c0437c86fd0842198435681610176096c0ec42ad862e0ab262bc2990536239262ac6ad0b2d305e1a1839f182d314e10a81c298a3144c2c24c4f86860e7c03d8c4d8de20d923bbc2070eed312e2bc89650b3906160c2816a989306ac263857e95df08c40d98aef11d1311e10c813904c931160ea8c33045e1902611c5d30ba2086410b82e51845310e2c981c2988311dc2408125028530fe33c85e4986f004c47b8c36987b08341fd8c3b838a25f41b14c39824e029a61bc30f186b04744714c3383aa062c0eb4c3180de06dc0e248f5890623d2614c41708ed2fc621b899497cf040c0414bd98a9612b25ebc393177f0c841554b8d875a0e8c44b4a0f85122602348c4370bc5106e20681f10835) (ReplayFast.packedGroup 6 0xdc07a86010ff2180c3fa840d0ffa0f4c16f87d881771f841de80ba83b303d401b86010ff2180c3fa83430c4a2ad207ac0370c021fe41cc839d017502c6058859a8177016c02b87e10bb6113c23c40b18eaa265c3ab897900ae01541ce80b114be0e140368087018900de015840d0ffa02a41cc83d507a61fe43ec81d90c6e00dc51e8037017603d20ecc40d0ffa016c02b83f70bc211f207ac05900b612342c540bb805602a41e987d901ea0a5c01b84b707aa1fe41cc85230a9a13aa01bc0f5005602a41ea87f907a61f641cc805b00b2189c2c6402b8f9202ec518802b100200dc1af87c9073e10343fe805b00ae0dac23e85e1146e288a05dc75712f200dc1af87c9073e016c02b80bb08fa0fdc51c40bb92f200ac40087c906be0e7c20687fd0bc228e2015c03701520d7c1be835500b6016402b802b0fea02ec23e842f03b2178c291858d09b2136c1ed41d986be016c02b8037017611f4217802b0fea10343fe80a906861f241cf877b0ef21bdc4f2899f03b20f443ec8a330fda29cc47441d98f920e7c2cf87f881770d7c1b583f70f920e7c53a8a7d0ff100ae3e4835f073e0d0c20687fd00561fe42cf8755132e2bcc4df896b0eae267c4bc80370f4e016c02b804b0f0e28e460383f7080a100c47b847d11c610bc329402b881a1ff41af80370152016c02b836b07a211f43e4839f06861f6421789b90fda0d5403d80bb099e00aa0ddc07b042a06cc4c78a988177085451a88e8806f10343fe80370ff21804305803d007e010424483fb0fca200404c85c90fa900de20687fd0912100c1fd840506be0d0c3e4839f0f4e012c3c3859f0eae1d543af876112d623b44cb865f0c5a18bc3e8808f14d60e1465d86cd042e009c31a86390e2e31142c981bb053202ec01b822d0882255c0ec40bb80961e9c3c3863d0cf623dc61b88e303b204dc05d81508d9b167c3aa8997011e32ec535840d0ffa2c9c2cf87610c5a1d544b5804b0f0e1b340ba802711ee1c5c5498441026e08bc4f04a938f4e012c1188cc704c11b363d3804b04be08b4118822f0c461c5c220462f86be10343fe87c9073e167c3b0862d0eaa265c2cc83430d9a32ec4df80871002180c3fa862f042a097c11181eb03bd1b3620687fd09120fec54986cc95a7085c2868b26952700f401f8041130717043f246cd86be10343e4839f0b3e1d544cb896b0b320d0c1be8355100218340488af307b61b345528a930bca2ffc3f646cd86aa16641af837d100202441ed82af0f920e7c1a1840d0ffa167c3aa899715e6183456987610c5a122420184050f4e016c02c804b0f0e1b3447b8217164e260c0ba850904be1fc411984db013a25a42c487ed0a462a142c9875d0e461d5c4bc83430f4e1e1c250829904fe186c030836495e7023421e838295a710343fe8c810f912aae1898bb8937f265c4b589be954b1e9c0258233046a238a244c35f06861f241cf84890fea182c51587f895271e9c0258caf11c6185611985430bc912263e484890c2a20043008a3194fe1fe230ac48906be1f241cf8a310fb2185425b859b09ba1fe230ac35f06861f241cf805b00aa167c3fc836b07a22a9416682cb04ee0a3430a4a3189120d7c1a187c9073e10343fe8355055e294c3fc8a93005628c2525c4c912bb00544ae402b805613fc5254a9386d616942678aa515a512261af87c9073e29d21afc7c9081a1ff402d8057007e00f402087e10bb60d7c3fc83bb091211e4300860b085e111440087f50fca0fec57983a90fb22a4c3f6852d1556178a605c77b0ef22b744cf8c0b06c1277613b89dc95e70fec03d8ae194462b365088c9486bf1f2420687fd0756167c3ab89fd133e25e410a825906be288a515c07b1501260e27f840d164e1ff2394c21704bd17f618283130af1103602d8057081a1ca430386090bfa1fe43fa8983100210bc23c8399159a1f841de87c914561d544b585b90b7a1fc43ea8ad78a4e28a2566c7290c0e1fe42fe86091306200401f803d008210cc2dd87e4953308c44854a53898a166a394c7290ff216dc4008a5300b6015c206847d085e02a41cc85190a2a1fd43f8895b14c10bbe13e82ee952b06ac13247298b6e02a41e387dd07761f841a183d50f920f44529805b00ae103423e842f10021f643f0803f00821ca428a87f50ad61fc42938a95150612b43f64a8389762a0a54ac4b7099e1fb4541c4831999294e02d8057081a11f4054803d00822a0c3fc83bb0b6e294a541c5b7081a17740ff805b00ae11f40548399007a01042dd8465077a0ec43e487dd0b3e1d5c4fe8a0694cf19bc09d498390022a0c4c14a3b80b6015c51d8478940f01ec0e5440d881a07c24c1c8010fea260c3e485e70ef627945034a3b888a02443f04a07940e1f84048839907a6168c26287d8940f0ef450387d9152a1672503c4c50b39260e51d87e11306179c3bd89e514fe1f745668a0715ae1f6251dc091074a2704515ca7f0b461f7426283c50fb1260e1dc87d9098a270456b496794ce078a12ccb6500f609624a5c17504bd1a161d089670d091cfe4fe899f043a2a640e545e1807e00f402083fb0fd211243f244b38e7e267c1634489877602a207ac7e1089e30b204bc5230aba15ec28087f08123247c3f68091073a0e843ee87d909a2252a048c9830fb212cc25b85a30eae1d7c4bc868f0122)))) (q (q (q (ReplayFast.packedGroup 6 0x241a121c53f048529be1ce834318f2166a52fc3fb07dd23ce040802e893b08c424e848511e5296e10a86bf0eda1dec645826111d2288c0ba8cc701de2fa247dc8fb04bd29660f28018947b0ed41c74a3b8796137c57c48f3842a06cc2f2877b0ef21a6c545899f03aa288c4748c93038a03cc17688f288bb14dc22e8748940b182c5024a39899e124251bc4ad168e12c251ac76712d628a2518c09910a903a611280e8944f23744484a1f896a12b426882a888ab11540244a13859e23e2507c4c1104d252e2f289d3143d147e0bb894a805300a428f49f98052316a20fc029083d1e16014878493e300a4509491980522462017c029005d27861a18c6f14f123c6260814b11e216724ebc4d50aaa0a8c25749a9914e3294469442388d6108a4c7c3b706ed166e1ce859a8c870e84321498d8052107c2904983874e294a4b3c2311199255e421814b11550bd623d847f05ea0cf2074c0e90b39194632886708d9b00a40f084b10d9a12b2492c02913f11a0e014828713b6124438a8682923f052c26184a4900303f40a147fd87f617423fcc0fd08f11fd6150838e8fe3081c64b47ed842e06a412f40e98ec218b43aa88ed0eae1ac44cf8207037226ac3858c090e9e07d40f982ed01d2140431a817f16851fa609f847e803300a400c47e58ef223aa3f0c33d08ed1f7651486990e151f661dd838e8fab1b1c3bc85ec8fa31c2c3e6c6990e8d1f2662f85d08f4f01ec1af478790fe0fec44e46ff81420e4236bcbbb15351b3609689188d0b00a41278ae68cf709dc1644657814a0e42213c4bd1319096e1d1825a8133177c04c4423884600b4213429f87520a7a12cc3ab04b1194e2ef86568c6f004c62b406b8bbe01aa317c01116dd189e2928a828c4b12fc34245f7836a30f22f7c79b16d917a628d8a0e8bc3120c52d45db897631822b6c5370bc915360298c348a930ec4608417382e62f2a024c049005300a43f444eb83ca2fea239c23b0e9d110634d836a881b00544d48a7687031a6c629436b8366314a1afc20d18f90b7e10386fe81eb03d43bc41f198e61c9a0ecc4cf0b65060630e815e8233089452c409d84c209940c081ac812306cc0eb405b99a2152202cc55313e1015e21285e4807b05d40bb82648053024401487dd007a1f64020c3c513b500f602087f900ae1f241d6859f0eae27f420687fd007a24943ea4057807a1f5404e809100521f7402d8057079211e421780590ef61d1c2f7880080b3010408c87f8808300f43ea809d0c02200411580570122016c01487dd078e11e4217860b0fea179c3c0862d17c21f3201ec03d0b86200201ec0570122016c01487dd007a1fe41e38479085e01642f1840d0ffa027430587f50ef2267c4748501154500f602c809100521f7402d8057007a1f841d88479085e178c08c877a807f08540d981c4807b016401f803d00820e842cf875512d6178c21985c90fc9016604e85230b86171c40087f10a4e14dc3fa87ed0c161fe40ec805b00b213fc56041d9881a1ff4474876d0233279456840f5933e23a205dc50111d102b61a58433146502a627f88e8813b016c02b809108fa0274224880100521f7405483b1078e1fe41e4842f0732167c3aa896b0bce088c4e189670fa1027601487dd01520ec402d8057012211f4020803d08ca0f243e483990fc200fc3f2834b085e0f1c3fc859f0eaa265c53587d106fe0a341e287d914661fb41c18087096a17dc0f1409180521f7420481f0806f179c015c119070500a620687fd005600a41cc83bd07a61f843ec8343015a1d5c4cf804b12f2015401b404b843210142ea4037815a1d84316802b00520ef43f08399068600dc400840d0ffa1d544df896b017602bc3d3804b0f0e024404e862111ee190433a8aa5027617940c18262815b00ac01483d30fb20e641b587f901ea0e042cd409d842e1e9c02587570eaa267c4b589bf0ba61904284850d04661fc43fa85e5013a150c3f64091805600a41de87e107320dac3fc80bb081a1ff4057804b0f0e19bc31a813b042e29e4593876102ea18b41324055880609f41b04029806e20041b587f900560d5402d805700aa00a404887e10bb611e421781d913861f4405180ac83b30dac16f87f8817700dc4008235081a1ff4015805b00b200fc01e804106be0dac3fc80bb0bce1dec3bc86f713ca267c07a87ed03b21f842ed83bd015228ec2ce860d0fca12dc1fd84730b110dae02b802b07aa10343fe8355006e20041b5805b08f210bc22081e50fa223f44e1444180ae01540148a6e86bf00dc40082350056016c02b803f0082148c1af87f906d60f5405484790c1610bc2b685e90ef61de4545899f08821f8464487d1091b133c244c1e50b65110602b836b00b600ac1ea8479081a1ff401f803d008211143f283db87f6288a1afc523006e200411a85e505bf1dec4f280f50fda2a142ce41d9806e20040158343073a247c5198a2681eb29ec015805b00aa0ef4647859d0fb212dc36b40bb806e2004015803f007a010421e84390fc2176c3f283bd147502c60d18cc4812f14340d4857a806f10343fe8037007a00fc02083fb130500de01b802b01760d0c07a86010ff2180c3fa840d0ffa076413b82df012e1fb425c80b0812f1f341a1805700aa131c0d5859b15021d743aa806d0e86265c0628097010e275c1c242df8056) (ReplayFast.packedGroup 6 0x22f26d3c85b0a6e21726d1c865167e237260cca29045630643c04d999452214a6a1c72f0ef934ae1068bb50b392a161038a8499a712142504cb38bfa0c3c3a08a870bc11b9e67a80991a7e350442d88dd1b321d5a04dc6230dce026a64fcc9f103228840e2888700da32ca63ac20d036a07ca272c2151225026e15b82b905c60cba031c59d19a60f743ab875513ca267c4fe86b112d6018c4d5870b05da368c10681b50456066c2b685e50bce274c4a3809b0fde1ef463a40638eaa25ac3ae87230eae267c4f2878f0fa6214442d882110ba350c29b84e50bc22d9c140828d061e0a44217811d10aa0e3c3178399036e0e5c61280870146018c2d1880699a716743ab875d0eaa27944cf872312d6334c6958da39b4622da695cda31a55369643188c504562b2c2b64da384561392379cae51176230c419884b10c22d840a5823b0de536862f385e31ace14b46b24d9f9a4217926bbcd7711a136762ac85f89b37052c5b081b3121e31926ccc99f0175365e3ab859c929b25342f24d9587ee17426c9c8c51536232a6c8c77d0bc52d5e1cd8b5697ef086c5fb4d759aea21fa6c7c7ef0f7a1e7452d88c49b1b22f441a88cf199a213268bc40b1a2d362e1158b9c9b13209c4488893107e052c6704d87904a052c41e4d8599c2129c14b88709b07120c2524d81917e20dc463884f10ca23d44878aea99b320c445c8849029633626bfc851104621bc575883a9afb21bc1d388809af70e6c1cf880892c325842f14d798bce35c45308d669aef08c44254d75874e21b26b9c343146535c64e188469adf34842f14d6d8462211a588ca610a4e2c426b5c1b3084d2e965d289689ad3232c29388d29acf259c4244d658462211254ac8c1152a20ba6b1c881073a22426b0c77b150e342a6afc8d3117e233441b8d5d918e33b42928a849ab721bc1d088909ab31ddc4694d2995ca218c45e88cb106a2134694814b0a5a2a3c4754d578a5a129a58bc873112a205c1d18b169aab208442d886510be21742968c2c8eef219445f88cd106e1ddc4274d53844a21125aecb5d111d1f363e689aa946b28d44d54d5185560e526a7c52d14512bae0a58aea9a9b2d645144d2d802a04ea695c85d105e34b44234b8d9a562e341d288689a9708ac4284d4981de09924b0c5e71a4614dc69e42bb92c20aea6a3c5010af53516400847a9a8721743a4885a9a83026442f4d3f813221725cecb9d10c934f6115885a973f2e7c4454d2d837234b269dc89114d6204a684cd09112e221c1cf88189a13342443d83a5101507e654a882c82db07e40fa818702d934e64138a9511292f2642a883f044a2f2269bc83b1466211269ac861106622ec4648777109534ce0dc884a9227244c2ce49ad913222244d6881a9a6308c441c4d2f841a07e2696c23b11e134ae40683a1101134a6431823b1099349e11588629a4b14dc5144d2384562172105c863109a08941054d219a4214b429388b69a4322e429b88c09a3f04b40244d1d908e14044244d1b8a4a326a518ca31113502fe10380bf13553466510881c9a2f103c0174d1591120d0c44c4d1390a602644454d0f9106343c4454d118a4612d2687c56d1101343642a808f100d342e4628877113222f42ed88ca9a130eac1ce880c9a0f20cc61688c8817f02fc0f9420b90c6213445e88cf041620d2552c1951549341647e88489a072a242b64ce590c2230c4678ce5119113962b6885b036a0834272870a97d306d45f44d0190ca234c676870a99a7216c669882099ff218467ecaed11a1194e329886299f70e841ce886685e30bc41454cf990c2230c46481b50a022fa267bc85b0a5a217a67ac86311a6194e3298834979320fc5e4882699e722bc45588ad108623d44154cd7912a335c1c44cf191a2230c43a8897117615b414b8a890bc133be000878899db231c28088cc97cb06d45f24c819116219440e88d1036a3202675c04704a133a64628537117923d60a588f499cf21c41d38882962f22e441888731092205c58b889499cb1404385420984121792671caff10b1054e0da815299c3120c2514cdf910a0d0c44a4cdd9106120c440495792ae20aa66dc8550686214a5e7cbcf1185336646688b908ba230266bc8b9052e21ca4f3c9e70bcd3356447887f19a30e7c4084ccd836623c2662c2c518f30bcc145494f917a0fec44f423989a6253a11bc2370472238a639c1490a7714ec25146d785e60be4240455189061b5a2a7c54f0aa20122637ca6306c20d144464c61878a2ffa62dc50109e11ade0508048848b1adc1224b33819e2cca62bcbe1103d314e2a98b40988b13342554c3d835623ea61ac10f170530b62808c9a97ff1344341434986922f822f8c5f50be22ffa609c1e3014607aa604c82b098e22ba5ffc1e3071a12d25f4c20d0e1602fc0fa4bcb81460ef41c84bb9842a2b123fac3b30fe92dbe1bb871501052db6492837513ea020a53ac0a514e92d8e1d583a710112d1e123824900912d0e240844d06792b9e082808295a32d8c0f14ac18aae2d02552c1910b1502f609c80bc8abf15842af80488aaf15542ab8048954706bc2c64a938f0a1622542c1ab16152a0e0248565165d2a0600c82ca94fb00bc144837093eb00b407e833d08f1168e00a85a313ea02e253dc015128129de18b82a894eb15942b3804894e70a841ca49078686)) (q (ReplayFast.packedGroup 6 0x144c3e888c4920f27b402446dd893a31921acc049118e144c4f642d99c02381c224842f05b22204448885b1bf222fa16cce011c0e1124223844b085e0d6442a8cdb0092219442983dd0b7605ec3e9878f0f5e218c7088851052e0e6c6b9890713761bd437b81b712f21dec02a85e7161e08d431188e30dba185c16c82790c99384643182151c22217c29684dd0bc61dec3358ae5169238144034e1190c627b427f88e90ece25ac289896086b316ec7008e07089210bc0da83dd12aa384444d88990f9a08043a3877b0d360d643354e11868606d4708820d0cda19a4363868f0d2e1de46b98e171bee288440e84eb08ce213a4f6c60b09be0ce44f64e178e8e21e24aac1b50fb61e4c445888904021f3411587d10e8e0bb43bc899f0d62255270acc9317892bc62c68af10b0d0d661ac81c49c2714944414e11913237e44694e0f89be0f5c57c4e0d8ef228a2700c06b1176380424185c51185382e18983050af92f1631a8bc50c2538261148be49c0301ac4308887112e08041a18dff836a37ee33486970ee937c603e83629b1f08546fd45a3875a168a53dc4cb14f523d625e88f49b17159c25a4a5f868a297a6aac5711aa92aee1898aba9847014c6114311875a0c426bcc5df1af11276008849c998f014466340bf836a02fa4ddc29b1375168e26585a294f70eb453d49f5820a27d2065cbfb019532a62618ca89b030e9c1f94c73890631ca55ec3ad15790d7e0da835e9ae70e6c6b94d55892637c2697c1b51a5d34ee2278bca931b0bf44c64c3f83da362a5c6c59917190dbe1b78a169783013c028826495b714bc4714aa18466150c2f544e7845628a42738be494ab22fc6c084bd106d1e9e69d884480d716ec03547899b6a1a5c510406b8f12357c03583bb0b5a182c2e08a551782171467a87a71bea026442d8821097a35523d3c865036a1e9a52ac78900d60eec1c880871abe16b430585c10b8a2b946ac8cf51bea34fc52a850115de20e252acd2114521f743bd8a551a391e9e4458865103a33b43d3406b954222cc61f85c10f12357c2d683c300d52a865508d5f0f122b6c2d64c3f8b821842550c5ff19c501ae45a806b1542214a5a5cb4b098612ec4184b4b90e612f44114adb878621fc2e088b3154321646ff881085f30be42484a119356284466747898f122a844318201117a17044698b4b1a9d2a863c48863040206d44448899068622f47038d5f15422d2440d8a210b8a1a5c46284830cd12a867038789113222f470085c5118a120c6e447899c0e357c3c485c115b62d245508d8f100e1e3c3e9885b10a61ebc432885f042a38143b6877b14b6288c6038caf0466100c61f4e0580f61d626c7c2070b82357c7038adb16922a843c48b49013227760da888b13ba20725a4c3d509112b6e3c485c115ca1ddc3c787d310b61ebc66d8865107208c456d477781321dda56dca5b151619ac24e89ce8f13381c6af85710c1617047008e050ec616b41cc85c515421e2442d879b0f761fac44088bf1c06204a550c87b10aa1e543ef87b51136380c40647898f121f4c3d78cdb10ca214442e88071042369c14b84c3002a120c4dd85e115b62eec392843d1542250c119809a8f13081c5a48343040e1e240da8a210d2e1a6c3348483118e348c6c74789903a06d4115878896931e4c3ed87b3111608ac5a48a5a9c0b357c7024e038456380a702c60b0b5e16b41ea81e68f1320743c487a90f8e20547028a5a9c030f4470049dd80f6313c4ee835e9c0f17046714e05890619aa6ffcdad040e1e643dc87e71bfe22d2701c207036a37ea6e9c1b91ba5380630583391a2e11da6ffc22b1bf525565ef895503e937f63358a5a94ab2a2c52a4dfb80f62f465e88a5a9bf30d0c6fbc7470ed61de26afc5bb1abd37b604c885a9bd71d042bf4d5f8b82357a553caa71bd91ae635c89ce9abf37ac67a8deb096e17146aa82070132357a5ddcbbb016537d66a088cc9be7232c29688d29b97372c40d4df19a4214944634def88120f1c1b84b6396c60b1a6f6ca85104937ae26c80629bd30f5459a4de787360e8c4054de5913614dc4494de390e214dc43c4de1910614dc4454dc990c621dc41a8dc91099377e1ce88849bbb0a5c2a84ddb836a15425c5cb8b112d376645c884915d620c26ebc8b7108e2bac4174ceb808a33aa6eac29b1535374e112890a8ad3011402185689ba319c409d4dcf81b60fd26e6c4831b691d1624187449b97222466788989b930a5c487caeb121e247a031c5c100c5371e52288629b8b1d5c6e1c99110b137060dc86c69b7f156c0244dbd91120e7444c4dab8fd636ac3eb4dbb833236c2128c045008e156412885f89b7322f46b9888894bb29742b64db7875621fa6a7c8cb1a9e218a6dac1b50cd136ce3748cce9b63080412f4daf836a21526d6c1b510b136ae029804d0fbe0a5c15c4da98eda296c678c233187d329e00b8162993f004c00884a48e5306943944c3f8096329a576c6090bb91bce19c83b908ed018e03185bb11a623441ee8af5096e34aa031c5c900c621843798aec96c714dc3b3896b187d1bce2e4806310c216ec2e2848f096e136c37988bb118614dc4678aff041a06d411585e519e21dec34d8c9e8dcf2d8c40583ad10cd018e03185bb0b921714373406389b6018a6d2c851074e214a031c5bb0b92171425b80631b4a) (ReplayFast.packedGroup 6 0x10d40468e7b023d18fe0da834b01a6022c0378c310c7e1a7a5adccab08662d6a4dcc34b086626e274cc1b31d3129a613c861b1d1d07c60a581b3011e07c453480909d9708c40d9867a8d7308c410a86b892e30f144b8434d869a121c3634ec9851a0e52763c1e70b6527ae1dc89ea9d47028450c4e67871a12c271ac01905992f4623b847f134704040a1453985a614e427841bf93461672078c99f12f20d1464b85d106c205dc07882eb0c6a009c39a81bf1c6a2f443634e3592f22ef43094d31891e37ba5cac3c7172930fe0b481f2840b08147334b9f911e0d0c43f4a77973e170458642a9855229dc0238e34961b2c34751887a973b2e7461f8d309d8b08c44204e358aaa2a8a586cea31619282671a8a089d87182c1dd85ac9d83113c23b429582960a5429784a69d7f270c1188e390ef53af6427803f11a53aee5148d310bc92f5e1da8bd69d7301140978eb7855628f25ebcbd712393ad642788bf02960242759c48f050e21e41e3892506ea16b4036860b119a085441b81cb099206ac3a5c69d08421d2a758c3c71c7d3abe14383cb06f63ab603681ca9d571a6c503888a9d530a4414a88e4956f22bc4558ab711693a9e3c388b29d4b21b41d4881094e711345394bd1890e143a33dc21517a10db6146867a857f0afc14582a906da317218ec31d05b917ae3ab87790bd6167c4684ea3868a0d0c4464ea1836e01bc0e34e9f89a21242595c31b064a11fa162c33b0922011c0c982c50b090cee2488b2b0b1e0b16162833a9d3b0d1445446b78d6e0e4274dc48f0b6528fe10a81ab147e097a561c21504622b0c52d46f1842a0fec3784e9984622a6474bca8b14b53a561af886092df08c44b7859c9d2739f443a410d821e04340ea4b83948a2192553caa7110924060da82071201042e0a5882081c7042c0718b829d2329944194e8f8a0e142431c4a2794f2289a746c895181e209a745c4e903e53a261d085a08af317f4181857898ef142c63b4e8791060e744494e85967e29e20a3c1ab028e2e0c1314dd591ba303c4164c238eae1d74625899f0e4637546114e83898220aa2aec55d15b12a9e55388889d031a3c1c24e7f80f62eaa73ec4c9106539ee3588be49cf306bc2c44db79b6e2042700ce011155338646288cb09723382738c075038d30ce31c86350c3639c40498c329cef06e44f04e75835214142bd4e73985e26cc2bd857918da02c258fc201036a089c0b48b1f17c13286009800f19421ed20d3c505034e15ea738c6410c26024c65d4e6f90ba08944234e6d8026003c53787b49cd7131426388229cd32164112884291ff085447f4e67840623da653c1ab194d39960078a509cc7131c4124e61898220c272fc8bb1cbb232472dc4bd106539664fe8c429caf36d43aa4e55915621fc4368d73111d394e09481e29ca31e146014e4f8a022c9a726c4c511fd392e522885a9c93040c0174e479196299441a4e4597ca218a5fec1b3042a2ff2708c2151c21390e26e868297fb2ff42ec4e4180da0fdc1ba4b018e3a2a220a2c14501fa04041ba493d89b22be248fc4dd127907c60f882970b222c020f8c2970296023c0f8891e9c7f181c2d64e3d90be208442e8c2d10c538ee428885f0992208271cca8b1499286650c8048884b10942f14e378dea0dfa255c23110990c861908325095538d60c984ac9c67226c42786eb103938a671488849c630a9c3ec4e2f805a0882716c8fd0bc924662588919095938ae0ca856a9a8713c46a185e48d7306ac35c4e298a4e220a5d1cba311690c7e1188a8e863b0c7c18e84aa864712b419184b09bc70c5c23f41739bc621ba035cc7502e611142e4806a9c4f120c2794a89897a29924d8c8bd11a6232c41a884d118a26c454488f49c4b22fc466884f106e08540d5814b0d71388e45e88d3109a20d46f981b31c43052c5474e1f897a326a70ec14b0a5a2a3a70dc5e70d331a642e94e19848e077270bc11104c126c669089b09c2306cc5d5425b913222f443b881b106a096c4264c758b8231d26f0cde1110123e63ce87bd0fde23e2703c2fd0a41380642c884315d620aa6fec58f0b0a064c0d74d719ae235942f34df98366363a6b8cb0f1ae137de3c284909bb3376442f4d0384620752669c85910fe20441008a2098eb17246714b4b969622e441684c910dd2f7e68185e0951f2a3c2f24bab97fa1752505ca0b117d0a1628d828494d700b42904a0b91a62334463884f106e33b46aa84bd11ea1c7453241738b3217240b949ff909a13ac43b49ed90f213ac42749dd8532334a4aacc9b10551f4626c8baa8eef085470246dd83661b743bb47cd836619aa3bbc1b3046237f2224c3d114150b665358a691ba505ce0b98e0105b211244308887112e0d0c45d842f0eee12142dd88d1045608040da87c10fee1e8446787d10f9a1d1c17684050ef61de434d899f0d622f7c5e247779bee234216cc8b102e7380470382d902e6216c24185c510b9111e1e889fe82e716ec0b943598a2a231a0b9c5930892111c225842f07ba25541ac879b0fd6012445f88bd02f634f43e687d10bce100c2028779133e1ac45ef8c750c7a1a340b9435987ba10bc224895509060d643bb85c51a46224c43885e7120f24e46b947778b8a231a1acc42f0892111c22583590132226c469820109ba2774275877686b3120c1ac890709fe))) (q (q (ReplayFast.packedGroup 6 0xddc4428d0500d6228c59588ca818f0ddc74b80a303ca031a490c97901e20d8a483c433120e32920edc8cd1a0a0ddc03588a3110a232c1fd83451d2e22e43f987bf0f3e288c3b68a8b0dee1b7442481e51242088c0ef81db010e22542198cd692431e7c3f988cb0f7e23341bb88851a0a01ac451834511720fec511876d15161b74424876712d62f742f38895082310bc5bc43779242212468288b906ee228c2e08d67119a1fcc3df879f0822232c4e7814b106110461bb85bb11450dde4908849036634141e78e9706ee22bc76b88cd082222542198a8d1061104642482310bbe06cc3f987bf0f3e2f5c4c58087133e3afc79b842f11960e3c45782ab062e181c6144377891e0ddc46589211a0a3a6c35289fd08213a6e2de8dd88823248442481b3079e10421bbc3cf1d3601b41bb4e9b9242212468281b31d3608540e2869711da3c2e2e18dd89d371efc49088490f3e1fcc76588cc9a8317044514921879e3a5c6828921112a2de45df88de924324844668e9710e6341445c829706fa3a6c1e781e50b6612dc59b88af1bde228c2198f0b0ef62a1c2f088c10b8e3502785c8cd1a0a3c2c788492183ca24844574e9b879e079474d4f3b81462f5a54fca9f0ef53cce06687789d2f3a5c1eb84dd1dae22ba74bc8311a0a22e4275884902963ccc3f987bf0f3e23346b389cf9d2e273a799cf3311952a3646688b91092359c6d08a8d12113cd60d98c651e6a1a9279cc607088d3cd661285b911813cce1eb84dd1c7e22ba682cf35119a3ccc44a84cf1a0a221479c88a3115e0f5471f8b491196359c5ee4f399e6a3ce44664d05899e3cd44668f33112a0f3c0ec81e51ace3cec4578e3f119634142e48ca511453cee6fa8f359e6a3ccc5d0c4cf174228da2dac3d709ae16d2799c3c3128a3cd457d83c31e650e061c08a5a9e7317246a04f339092259c0d988cd131627f479988489e6f288c76583f717993cce4668d410b7a3ccc2334f358c0222ba799c215119504c60988918974f22ac5d388b49e632c3c2f0842f051a28f2257c557095d3cbe4b58eba955f23a410a8aae9d7f233475f88489c5738ac25a4f2d83ca0f0c05180c78036031a5f3cbe703f9366e16288311182366c2db88cc9e570b144578c551091042e2b8831f0132042a18fc52d063d3ca60d981cd092608c47118a8f042a361c0a5805707f620a2793c79b0fd61eec5614b2b87f62b1a561c1b315852b863c38ae093472b7464a4905914621cc40b885f075217da18dc10116560c6c4d141238202048c17a465b87f628fa05ec0bd07fa241432d4f258a1a085c6314f23842a01ec5108363036a0ea442841438eee1db2080c2f50202050a790c813117221bc4ae882c9e3f0aac18b804517a135ae421882b115a35ac4574b2f965e1a1278ec1e703b12d0e5a1847a9e3717943bd861d12b9284e1698a128e9f08943a74f1990520d144124f178476242a2b7c045008615ba78ac1b510413a761158856998b06d443247e19d3a222a302c8910866227a162c4d90c0a16b43f084d90a32181416247e189b214642488605078e33146fe42d988660b62080c2f5005a04043f0428589b60a12066c99f0d8a17541f681ff019a07f2789c19300913c46466885f11462254787c4330e8d3ace418882115ae20ba6a5c87310e2352c6424aed882e2bb263cc4cf146d11562fd8ba086770eec76b42bd857a31e2162c33b058a06ba229c45308a93a062648a64936f13240d58207045626dc4ae4e7b9d0219b2495c3c712550d6643281b509c216b473d84ff06b2144c469820d0e161db434d8b1306ea24943084e7b9cf616e44694e7b90ca39ec40e8f0f176539ee2488eb3116933062c28333198213f262ac6071bd11fb635f876d0fda012c73d4255808a09523a7c1b918aa1d3a503c215140d041e040810706e90c86153832114793c3e1fb8a7d86ea020453e4253808a011c1294f0d8a5a330a785c60b0b8e35ba64ccd3116912b3656687fc80e30d141d48c9506c2015403c8071193108f62a1823d0bc92dce2428b729ccf233c4688a3510c1065e0248561032d0e4e1c98e67071d2e365c6889710320e8c43a4f09924a29f2783c0491e0b11441c88121824211e26dbcdb711611b9e3738819110e0ea443a4f0391a2225c5ad88a49e0312b4191856a9dff149c46449a98eae1d544cf896b0ba226a444c4efd87aa24b277dc88b07f622a277cc88707f6229277bc433114d3bd61d8838e85cb0b942164ef387f218d26bdc37f1bce35ec4334ef1919e10944684c9d9d8226242278419014a3272777cc250ef1152e2a58b409ddb278c75183909dd712dc3414ee98c06113c2fc4ee789b61a0a772c3391dc930866108c409347268c23b4ee5889e3b94760847f0086268a772c3390b860ee42278251072211fc09080489dc7021c4c44ee1994a24e46554edf801e004404887ac9dbb178c0c785e69db71a2c30b80d302d92eee1a58bba96af0d142198b569db3213c661883e9daf18042d64ed5874a167a769c57504c93b461dd8e3e9c27384c4424ecf94aa233217dc2fb06e1095602382549d9b100c28385d09cf731dc47b4abd802a026a3b2c593036e186c31789690a86128a384c52515110b5e38482ed140e101a137c34b08661d941bf826f05ad271655e807b13892d662f28b591915047e06881370452) (ReplayFast.packedGroup 6 0x204784457987661a0a0d0c8610b8e230c46485c9114a170c4688bfd112e32dc3bc899f173616f44678501034215e443a8d9513b515e62e388c30b9222942e188d1112e32dc3be87430b7a233c28085271cfa3a420d0c8610b8e230c2e488a50b86234444b8cb70ef62a1c37b84330696149c1cc837f1e060a340d084b718fa21d42ed8b3c834321842e488a50696170c46884330b8e230c65b877b0dee0e643be87430b7a233c2808527162215e40d0887518fb0f1445841a18b8e230c2e488a50b86234465b877d0e86149c3bc899f16e222c41e48819011a20cc2de88cf0b8e230c28085c311a2149c2e488a50f421f043fb8bf50342238c47b84010ba12ff65cd8c7d11922ff47494c7d90c223242de88cf0b8e230c28085c311a2149c64d883298b30cf418b844d071d30d65bd808297fb0ecc7754b9b90c2172445285c71186170c46885bd119e232477c82c70ece25ac65b88971736298421788b11cfa21d44738e5b11752e6e43085c7118617242e188d10b7a233c77c82c70ede1d0c28085271d212db6374876706c6175c4444b5f899e22aa5a1c4c91e352aee5c48aba817b01e405e4b358b263162595cb4b1e411e9e1be87a6938b0eac4e24b0b9b5a334a584c4bd1a35196e1d3865a956b06e478b4539890614e2553c88110a6384c5534a858a022a124aec8cb106a257443b4ab39016203c64b881a946320a41fd8824939701ec5fe494f826a11e234cc8dd1cc2167232dc34507f209f455a44198832317407e8b4285c70d141fc82e31569145604084191395025621a809516bd0d7e454884f1656222a064c8cb11a622f44538877103622641d189b8816327e4058835f0832010428985150b7e0c1c27f8b4b0b8e032445e8df31a9e2ab472340c98a2627e42e285bf129e02c41af85c7060e13fc32d86990191196e518865b08661ff604c885681930f1c20c8c5d01922bec51e8b6d01fa0c5c23e46998a26171c18384ff085e196e10a86990bc61d1c67b435f8b7e171c67140c9876a1c5424585b2816314542df85130162171c67a40b1860e253c2e2851309fe0324275835f0ffa02c440b865b11451ff644f88130cb7050c3fe40b189d617144fc80e10a2a144c27f80990cb602c425e8b9b0286200a058c52d09d623a410a8c9b0eda1d9c5858b090f961e2c3d5882910062b744b583fb00f60d9c5f885e505c608d4058465b868a0dee2e3885686bf0c1c28984ff110a2204412852d1c3d0326183851309fe2d2c06488851102196c41240c98a262d2c00d8307129e14542e285bf13f213fc1bd835f15661ff43b686f701920264566865b0b8e2082566c055102d0326437881303ca0f540a0829d01922244043839b19552ace45188290cb6227a1afc4ff0a261714183807b15662b341af4ab396960ea4439886f0cb6208a1afc5c706bd0dee75385d10eda2b741bd80af00f634dc64a889c86f73a9c2e8881106f6184459a437b8eda1bdc1e187511ca90c1e28a85c50b7e27e4070851309fe0dec44588a911a60fec46985d10ee618b43b78743119a22fc41b84bd0ffe1f145598215193606ac51f83070a6226d461a826486f7366c24589f909fe14544698d41116a10641bd821500da31f42e38cc49b37171c1ac8d41878e22d2694c5c51152145427f84dd15de0f2c5c3c5c706b12bbe275881d11a6222c1fd85d1042a2a36755876c93f720a470e889e92cf01ec1d48c94929f14542e285bf0a2613fc4a78b4b0a5e1f842e38b9c8fc3388c71287e10f3e1efc3f988b9106221240a589ce8fc33894302881f108a196e2968c9a8c0b23a457782150ece021c70d896b085e179448e86048a5f259c2978e2313f6388c3f08841103e196c41e47e18fc214b479347e1929a3ca4557452f8a5e12ae25588d28a5f14bc3e4cd650a5a08c470f881e8a5f1f143d287ff117e22a441b884f0fc2222c1fd84bd036638441178c9b045a1f2403a852f170d27ee45488370cb6222a4b3c79f0f7e1fcc46588cd00aa205c42489671bf222124a7c5130a2a16fc4fc84ff0b8a27ec2e3894f1be927ee1438a0d123e0f2c0f389fb0c21253e6ac8d29042a2e7468985d3151a253c3b3852d1e5d34de752887e9a0b224425e882686bf0d7c42b4cd781020f3c06247a78f4e34dc1c18a33011e2022614c82103e2215223ec4790b5211f25cdc835104a1ff44144ab3897a10b24dbc8a3105222a44078857136e21aa557c94f11012a362e8894d0eda1dcc545862d1bb214b442d884505be20b2302c52d0c0929ce444895f86860e744af8a7894a306cc557492186860e744df4377880608543b0862d0eae27f44f28da90c8200f433782d70275076e1ce8343156629e20e7c3b914e5031e6a088cc80ab01541ea88ae80ab015479580c7119a01541bb88851a0a01ac4518345117220c40a58f34818f015468288b90bf616b459a84b7109216e46cd405580aa22bc76b81da80ab34141bb806b1146221446583fb068a3a5c43988b9015e1fcc3df879f096e031c44a839b00aa24842c9839b052e0d1437a871f1ae624d41c280b3094a10d403381cf031a294202ac377110a3a5c43980c7112a0e6c68288b903b601ac45188cb07f61fcc3df879f115e180410a8b9b00fa01543528a8d166a2122546c1cd1e15015610a839b068a25e44fe8b7300aa3852063c0c71092)) (q (ReplayFast.packedGroup 6 0x3b4442c4cfd99fa218c42c8d1b87aa38fa688c60710b133f60d981f1177133e667c8a0510b133e667c83d110b133e642c83bb10aa042c269890299ef154c56c49bd821626f442c8cd3878e24b24dec10b099e07c442c8eb110c6288c10a876d0d3626f463ec9251d5d26f6410885f0216133c42c8eb1137a201c43181f1144633dc3b749bd82160f3c24688591072042c1e789bd19f2218a4dec10b0f1e1f4c3d78ac310ca18044a241f1821607c44298859078e31f4410892d07ee33f466988551996133c6308289064231644de8f051232078a67ec10b03e2214c42c83c719f3181c4a24cd383e2214c42c8863042a042c1e3892d10be133c76b886519a633e442b8c150b8a38ec42e85271c7933e63f68cc299a7042c0f8885310b2334c40383c7125a217c1fb877b0efa1a6c7578cf792122142669c85918fa042c2678b4898fb21640f8885307ee1e3c3e987af107231f4303860110c621945ce8ecb00da2e5462e885710aa31fe47e8ca498fb042c0f8885310b20f1c4a24c298aae12b2527c4c908591fb62918ad886d320e4085878f0fa61ebc22182ef1d760da44718523149e1fb2484c421149507c608584cf10b2042c3c787d30f5e07c4484885507760cec768886510c60fec42b844513de38c404389bd10722e7471c8a5a937b042c0528a19095a38ec291855f1c7924260f8890386fa28dc08541f182160f4471f886307f6215c2e0886508aa2154201878f0fa61ebc0f88b49100e295c305885f0eee1db43bd8a5b180e33c43c1c43b137911561528445071d07c61fd88570b8221943c787d30f5e2e745728380821707c4429806b10ae042c26e845507f6218c65a885888ab115442c46ed897a24242c9897488ab042c1e884dd1dae219442d86ed0a5a115440381f100d6215c429878f0fa601ec3c188551da2218c10a8a231042109402b8bab0eda1dcc25e81ab193608cc2c98a870c5a311c792850b186e12823c1cccf12063c3222ac10b09d620843c1886508aa218c5728bb88f07042c27588390dda2e6c42d46ed90be216408584278c160552158cc731685042e08581f100d6215c429842707f60ac4431442790b2109c42f810b03e2214c0358857068a216c1588863042a288c3b687670ee62b7434d896b0c5a3c8c4038de91042006c30081ab10ca09947868135053a2152213c10b03e201ac42b8853058a136443183fb10b23b0c5a48855100e1bb4667410b90b220e43c1882107aa07c4429806b10ae0d1442d8a0510be2b940858427133721942df885c8f07266c1dd8a0510be201c42d8c7f0c0e18043c1821510c5266e41c880710a230a442d41f199a602c40f8894989ba28520f8c1f110b20f1c502885f10b6208425e88511336215414b8c7d04ee123c5a48807002a0e8c4a48a4a98fb266c42a88511042216463e860710c6085442d83c7140a217c30088650a5a12f46f788571e1a1dec34d8a87188602ca4cdc1f11e762144410885918fa181c4318215078e281442f8807124a292c62e867f00da266a669c85b10b20f1c502885f18fa1804432852d0c0e208425e8e3c98fb21640f883c70b5a2cdc2478b6e83e3216c41081f110be20e463e8865173714b45cd4ca98c02216263ec1f10b7e216c410885f097a217429285b71c7907c641c882110b6136463e85ff14762be45bb8851079e21540f8880698fb0b14431885b104220e40a5886510721e3c3e987af173a273a3c1c83910ca2e74296878296870e8c14b834b0da61bd41c28935011a026a4d1c07b13451bbe1e785b2856301ac42d85b710ca215c42c882110a60b1442f878f0fa61ebc3038de90b72201c42e82b11e722142158c483097a06ac2968345168608cc11a86ef04f20ac43be864f17e22e960db88e485631d0c391857f05622a6a377c3a900f60d141b286e90dde25ac49186690daa2fc4654876486330cf402283191a892e6e0d982311c412c0e18981830c81297e2ab8bac9423114405089ea8e2729e43ab899f0806076c17585d089ef012c766863519e2090c2f24443846a2c0a177c5350466179213dc42f071a34442f140f192f203c464a4275836e39c20d0cae50de1067646484b7142206742bc8e92833b23245cd88d10b6e233c2df88c30a02170445281a11df217443b7876704ea230c44383450d6a0fac16982cf05aa0fb406980d10fee1f043d08a1d1192233c280861b166625a4107819d0c9109d64648b9b11a216dc46785bf118614042e08ef90ba21d9c35a86af0ede1db456e88871422068472f8c7d085e1cbc46885c1114a0d1446485b7119e16fc4618501096e1e843e087f70886297c06980cf09ee059c0b4827506260c1445884f117fa121c43a82ef166509d61a388e30732185c47b838f090e09ec146827489ef13d427b852b0a522e92221c37d11a216dc46785bf1186170445287c10fee0fa469782d302d218ec389844298fb2e6c46885b7119e16fc0d081ed022e047467c4a1191922e6c46885b7119e16fc4618c7d0b823be444388a5112e0684419820d142206d428085d10ee618b43b386b50eda1a6c1a587a10f821fdc0d58a3f163e324c5c282650452284c52f83eb0862038a63ece5d18fa22ea61fc1b90c36185c4b48237187d31f64648833099221d463088b09737177c5cd4bfd854a0ee41c94b9b99fa068259ecc111623) (ReplayFast.packedGroup 6 0xadc4d582e91491001600280f7090616dc46240f7800a180402e89450cd90016300805d1dae12dc4a28a050b8200142e1833a800b164c103833d090612143de87ef0f3a2284460882f1126205431f811f0c2e0014309868d0692326c285850d166618d40b6813900ee100435780f6869314c456d433d840e22443dd879b0fd6227c45b88b9102620b431f84870a02047c64d8617163e14a4471424f832a347a126c5c10b6e22641a588a6824717e4675812283a70d2405d405d8b560172038ca1b067901761dd8d0d0b6e01740e9824d049e012430085bf0b86088c1dd83c707a20f541cc80710666156426c8aa280e3042c2ef8a770b822d2c5538071117a21dc46288cb052e376a038c46d12f2267c4d98207017a1aac45188170f7e1fcc03888c08d571fc458c88a088db2d2c35e86d31b56081c12d846d16aa20b2158c5010e11096e5a588b91146205c3df887311820ac441841d5917a096c45c41d38b86017411185df07760f1c53b83d107aa0e640ea86a50da61bd438f86ab0bbe29dc0e98823100631c441641d3821606e40e946ab8f4e170441e883b108220143e7878d108a0a5c21a8431070a022c40f84c3002a0adc13c862f094a120c2df884683ab0eec2e1810b0bbe0f1c53b85c1133e075441e8841108a1aac42387f10b722132355cae5184907562e1810b00ba088c1e383d107aa0e640ea886f1102204c416808f0372005448586ab0cbe01ec05c41d58b86042c02e82230bbe0eec1e38a7707a20f542df81b90d8e120c48288150dfa023c35681d484b7173445b8aaf058d01762e1805c817b21c458c887280bb34bc2df85df07760f1c53b83d107aa0e642e0810b00ba096c2d580bc88db29a42e681b5041a11b443888671012120c28083fb00f619a45b6446d9a9e0a5c2a8846c94d321ac0da8d4f18dd02f65348d4f1a8a0a5c6bd80bd036a31ba6bdcddb110502f66ed80bc9a9f15c45a54d45913e22042fb881298df227c6ee88a08b570f441dd860108c616ac51b4a6990d6219c2fb8808920b21c440a8c71108d19b62db88bc84b7017469783c707a20f542db88771036222408585c104b606d403d820112121a740e2405d878e0f441ea85c100ba19b4368c5b7119519b64828884841f06d4612407187f625e44cf8071041e14242eb405d821616fc1ea83c707321704162805d118a11b64508883017b17dc40a405d817a042c1ea83c70732170402e889f1026220416285f7117902f63008553168a17e4269846d14110176162810b1a5e177c1dd83c714ee0f441ea83990b82120c05e81cd14d206d46da82010d2e1b440e28d4100ba130c336887680bb124c6d5805d18de21da6a0c80f00f621f2637c05d0cdb219c378880880bb120c327872318e619b4347893b184e1b1c14b8a33056239ec21a805d1cc929a60858d2f07aa177c1dd83c714ee17041628835104a200c5188db51b65096e41a8f15105220943788802817b120c2ef8a77073202f4572866d0d1e207c4018c71104502f6162810b0bbe29dc2e0849304b6120c103874f107620143e7878d0f5a210441e84c3002a0ac41fd80bd12f2267c6128c6f0bae06f4534474f82961d3a697c3bb1a1b3434688c5b7113134362e1810b07aa0eec40683c710f6170444683990bed2ab65328aad19850ac600a871f056103c61fd80f08feb11343fa465788a2195a0c6c4a5031a128267ec2351c2d33e61da81e516dd32fe2848b0f0ada30dc2f04b2388022c8a654c34b074232fa361c2190bca015c3c080ef0d85324676a896d198516d630581e50b692d6e2918b5a9817138c1f54bb9854e3a8a01bc43d006d2d1622985f895f70ec4153838e8a8326542a08c908d9b1b340ee4a57877a237a517c3a110a9258e2a08962939708c452d49bd92da3292481c439046a179a381c59d0abb130441043698c0e295a0d0c1e50e05042e0d08d1106d2042a0f8c07b15c10686431810b034220e42758807137a214c0f889b48217068441c8cf910be07c408588510aba2bec40388591042133c768886312121dbc511455d90aa042c267890286d3042c52b885886770da4432810b067632a45d0836910ca0cec42a85c110ae164c4de8853100e1bc42db886286770da4432810b099e0cec42c43698b2607c408584cf10b2157442b836910aa3b445dc88628abb17142ae43698216133c1b48851137a214c0d0883910b22d2440383a90b2233e442f81f10f1e1ebc4e5843310ba16e44318c0b0bc6148c5a2828d104235ec48486f8939710cc24385270b2232dc5ad877b0ef202340458add0d8a187c1b183ed0cce01e406a455d90ba0da442889bd10a6068441c810b099e21645a488070752164467c885f03e216ec4318a2f058d0da642c81a1107213ac403810b099e164c4de885303e20f4471f8863042a39fa0d0c10b099e042c0d089371a5e33f44318369021621940e68b9d100e26f442981f110a20ea42ae8c0b0fda3aea2aec9bd10a61e3c3e987af0b2a363a1b4cd2f10c633f4085855d137a214c4038cf910be07c442e850113950686697886319fa201c0e689bd10a621541b485c10342215a1b4c9bd10a633f44038855073e34340e68cdb19f234bc431885f03e221945ce8c0b06d134be67e8807137a214c69788551a1a0e7c2db88650b7233e442f885d0b76149c5ad88569a5f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331432b881d0402288444584170245186622a86ab1d62222a22ac48b0eda2a1c46388cd08aa226c30c85db117e133c1578a368c3321e434884551136234c24587730c5a1db4545869b118e233410a8eab103a20dc0d589ed09d6099475e81b3191203ac30c8dd08d2322d4245876d0d361a4443c88d3042a31f2348c8cd118e122c46985010ede1d0c17488370d22233222ac8b5118e2334469850109161dbc3a182e908aa1b5c43c88370d23132434846d791a6233441b825b18c222fa22ac8b5118e2334469850109161db422a88a90dae21e4577835e8daf1154454888b15ba0abc03889671039115644583bb0d3601ac2e484550216331410680711a311b4e3e6884e8d232994466448b8d22222c45a86d30c0e247c20b83c70b5a1b5c62a8c1106e2122c14485dd02060c6462046d78d22222c45a83c70da6181c2de89451d9d1b4e46388cd0176234a368c611123d1aa617b84dd050e2664061898e8d2322d4466869111a61aac2de84cf09ba042c52a887918aa1aa2355c5bd021632d443c88cd1a361aa6662881d106e08040d584c90e963462348c8c7119a14042e685d107f622a42e48d008c331e943e28619111519b62918c0c8c7f079437742e98a460ba429884ac8c0b02ec456460183ce26622d9c44312722bca2d5c7ed1a4115a646d8caa8aa3228c29388a08a63133c174cd2105d214c4002871a8a63355445f42e99a420ba446644b3917a232c29288c488fb37cc45e44719092211c54d884488db2bfc085421b8436310a211c4c1184a289219ec19f046614fc5ac433b9206190412186908637284c1f783eb01aa10dc3a942f5874602b2127c24f05d30014457424f8216026446641d3876a2dba0cbc533086e2d9a08fc215023e093c58c411f8ae2124c10a8883114220bc3f787bd03a6325c51f81ab097a1db43b787670ee606fc30e874312d618b44618a95026a043c1748d55023e2a242bf82ef084a10cc5f8850b064e10bc4498641115a0eec371847f08f20cb4157819685d315c444181d3105e085425e81bf11860014456424f8eda279446e876f0e5e1d9c280848304b61d143c587cb0f5620a478c883305a60b541278837000a20aa127c96b05de19a44818ba483a7074c51841b18b9a07545118a310362074e1fd88a304b622820d8c88504b6220a0cbc60700e20eec0cb81e705ea16ca0cbc3f70c0e01c44928e07142e12442d384cf16562d8c40a8a4b105d048e03883bb1996317440084810dae316208fc8371aba22fa07bca0b1a4203045188aaf035603dc1fd8cdd107a361c441823108ba14041f08d4281ef21044508d470e3a2d82060c0c1103e21144238d1d09661c22060c2311a42367c4a6877b0a022a2c54388b70dda20ba038c071124a0eec5888ae280e303dc1dd85b300aa2d2408f8393054e01c409185ad1da2006c00281b115b2074c7828919032e172c0608471071a03140428b15020607f2060c3bb0722030423e41d38846285c1c886ff0922093c0cb8e0682470eec22289ef0182345c23e411f9da2001408f85c91696048c174852e82470a542e38a0b03a61f243f040f78776006c02a80f70c0e169c09180a305eb133c00282f5023e0c6c2e38a0a863700142678d31052a047c18d881f0202211218dc295023e08c4174860485eb0014267806b0a5e047c174c5c703a50a562558e2283a726c45058d1d0a0220bc5cd88b6824727641c840f7899e0eec07b8976823f017408540f7877616c406080f7085e0bd423f83170fb103de0028055096e133c6f4808701ee16f4057811f0366048c46988bf0f8a1ffc43c88371d6a085471281ab0d4a1aa4545822f045a27f439186bf1d7a0a54132864101d6299a091cda10ef62a2c681411f899e207c422884d0203096c2e3884681ef00140858b9d00ba16e452a8d210bda1dec3c08a8b0c5a07dc62b405d81323562002c60100ba281476b85b109ba00140808987018203da080c05d0c02251476b84dd000a281402a8de90202047c2e18123021620b46a981d30cd9048e57284b70b82120c2db8dc90906149412d8823177620a208fc1010c0200146f4805d128a16fc50280551dae137425b85c1114220bc45b85c3108e052c0d98871052e1e743f787bd021639bc1008aeb121e1a94354848513fa1ac43918c930e9a07cc6c282951db603444ea41018b7e224c30080051bd220fc02e8827128a2244502805504b623d444c87270b7a1ab45e440f7889e0e3c6f182f4800b16fc02e8ed709ba18044a28a05000a113c2e180f7024615a418d40f7889e017476b84dd0c02281432b87d902020c5c5e840058c0201744a28005116e017476b8601128a281426e80f70cfe2caa07bc60100ba251450288b9133e02ec336400580ba3b5c26e8a05000a20c44138823105e176c38f899f017616dc41a400580ba28140028893112a096c6884005800a017476b84dd140a03dc08f887304b616dc43b411f823e09362e1810a823f001407b805d1dae137425b8601128a28142e0811f049a03dc14b85c10c02017450289451dae12dc26e811f1bb6017450286d0823f0a5c0da811f1146096e2808b08823f0d2c2a88c250fe6096a07bc05d1dae137425b8a050b821ef43f7879d11422304438881506960a5c00a83a30b86042c0da811f0b6e2314327866917761b543b386970692) (ReplayFast.packedGroup 6 0x13c3fb80310066007c01a801d004201342f784c10e35013e028804f0ff60b143f9804d006200cc00f8035003a00842f784bd0a5a30bc39e896b145216f43e94053879e2dec14e8125028901460e887fe809f013c3f980310066007c01a801d004201342f784bd00a2014c5cb867f0c3a26443a087d30afe171c174404f842a2f0435e899f0d7e1a6c30e85cd006200cc00f8035003a008402685ef172e130c3eb8a2307ee109c757806b1d4d0136027804d0fae05643fb81db0fe60ba42648b9700a2014c30e8dea83b705643fb82c50ff61f9c77e8cd30f8e1f6c10a8e050d7e2f020acc04d0fae132c38d404d925e0a943ef804d0fe605643ed81db0fee131c377859a83b7047c0e8c0050fcd0566026804f152e26340ac860f0fed056654b84ff009a1fcc0288053098e2e5c30e87410b01013602687f7084e1f9a026c04d17fe0f143f3404d809e0a8c14282dd09a21f6c02687fb0a32124413b802f054a1f7c151828d143201643ff895f03b610bc21983f71b9e1f8a026c2a50fbe0d0c1ce828d00a20134191875d0eaa10844b5899702b20e140438b4100b2148c3ff85e5044607440f187ce8647007c01a802100660074018804f11f20c8c3f9874b1b021f5a3a5c7e714fe29e43e387df0e3b284452f432380a2014c263850106451c6e377859c86470c8c607404f8b721fec028804f042a099435e89910b8e1f4a377c75d08422e5a374c7b719861ed236bc43b086e2232141c283005d1b4e1d58a2a85770eb415d83f28d570ef437f46918f821e844724673965e3ba230ccb1306e909b64928c5c84d709ac136450d880206fa20acaa90ba10db626388cc86bf130441b432392ca16020d8c507197d069e08585c1013222d208fc0c90d220c8c20a852f077e006426e82af019216ac493806b023e1e8c3e187fb106a229c46588891036231445e81ab068a01ec25e81a706be2a1c0d88d9318e60ff41fc828d0c6a0b2c19d832715910d7e4658835097a06ac3fd87c30e821dec1af8e4683632b74543836706da364a08fc11f102e22140a181b0823f1864339850d023e2202339c11f113d186608f88b68a1b0fec163876d0d36047c5038812882b14bc00c832309ba032428685ab082a172430c88a71196222444c881b118a32dc1cf877b15ba1bdc6e589ad163a3a9c13b828d194518663558673110a18644514673842a1b4c441887d0a0219cc65b46d3842a1b4c3b6876712d63814661880e8da7085405d8c9711411aae43d888d088e2032348c5c7063519ce3bd8779133e174c5598e051111169645083fb11051586594887a8a5f0c8c060850d8b8e105618d80c8864716f4191435f8afe2fc4177833b05ce2daa0d3c1a704221d643a0435989ba264a191c10b09ba32d457f40c9819222d2183c33706bd032602e88cd0192048e26c892a8193032402e8a0511990326445805d019221e441b83bb07aa226c40e8123117e01ac45488cd058a234c1fd8297098600543ff87c5199e1ba44bc86f112462d0c2c9818c824703241dd805d119a134c51b405d819215c409185b900ba0c1c1dd83c707aa169451b850c860f15c409185b911a6032443c883709920c8c27f83070fda326a191c5710246171c1ac85710246032420a84cf1472285c178828b09fa286c51b83230ac23c1a20ac571024616e408583591116234c03588a907f62eca1acc571024616e4469805d042a20dc0d584150b8e33146ac835911f6169c33c4415899e2e1a02ec571024616e420a83c70b5a34c44a280c9091e017226bc673027510562b881230b72234c4458415103a14bc1dd894509ad14be06484150ae2048c2dc8c790a1b207444588d309af01ac454844787f626d220ac571024616e406483d500e237a44a2884f106e15c444588d300d622a41fd88bf14ee226c3ff87a50f8a14bc7088a230a16143403e876d0c722a2c59a86d286bf105462040c9888e0324303860b11a6048c183894900d6222c45483fb06be13ac40e8215151a288a064c42702460f4426b8e3f11a603242758d29103a3a7c4a482771116281c34f897f124e305c44d40c987a2135c71f88d3042a20dc21388cd0356213c06481b3173a23ea064c4270b8e048a02ec5c706e216c408583f700ba2ecc59b8cf90191186610a83fb0bb710cc212431b8132042a0eac04700861192060c1d50182176c0ea80c102460ba4275831b1a3a1864420431b8246015417484eb06361a4230cc5c90fba042a2edc8a70b9233d20eac4eb07ae07544448bff052907560ea812305d213ac2ed86190d23211c6b68e2c8c33305402a84dd05d213ac30c881f1082096c05d88450ece24dc4b58ed88c33048c174831a8bb7015417484eb107a220c18dc501046203d42f241d58da221fa060c12300aa176c0ea83fb058e1d9c4b58cb7063613ac06080548637048c17484eb09ba24dc76c87df0f2a1ed456141d58246176c1aa834505d20f7427584dd055e27fc3d187c30ff606cc25585e50ef61de434d8a8b171e267c3628c2519262e1452681d5124e3c0444c817b1912024c04c86131de60c6a2edc2e909d623141fd8d6d042a015a245cd6b115511566828d8882471154091887909ba32d445a41238246133c30c88b48247231c245876d119a20dc1578455150e1a6c45f85db11ea226c42788b50c0e16f41dd80710216)) (q (ReplayFast.packedGroup 6 0x343da87b905461ea415b8a7b0f610ade05883b105b90a8e05883b10cae01743dd81db014601240f18919048e133404c87ae801b1ee43d582a30162003c00687a905e21ec460a87b716b60ada178c0630f82004453d400d85e200343d842f181620f2416ec05d17fe1eea006c0630f82004400684cb0d020fca15bc05d181a1eea151c0630f821eac02e87bb07421ec433680630f820e943d483a10f620e64058805d0f762a5c60a851509fe1e143db87bf098e2ab2058c0b10f550a76228855681631ecc03187c100ba1eec05884cb098e1ec43df82a3053a1d5453c87b90e3a1ed214ec0630f8202c426587b1096e1ecc02e87bb132e24dc14e42a380c61f0405884b709961ec426387bf0f6601743dd87a9003229fc3dc87550672265c14e82a507720b2a14ec0630f821ed41ce8ca081631ecc03187c11cda01743dd87b300c61f040588d81127e1ec2058c011001a1a02048c44f054a27ac6c580a51505018e3dc805d0f7602443d8829d000a1f14058896b00c630545f685230dd10a7603187b5000a1f1402e87bb01221ec4058899711da004400780130f660d0c6508389073e10cc3d487b70b921ebc4e887ad0b6a0262058c0910f6202c43dc8161800a0576213811e81631ee404887b100ba1eec34b876706d21f0c10a8a2307ee3aba048c011001a058415187ab0356024433e815c8123018c3da809107461ea405887b9053a1f1400888ed056e10cc3db89d119321eb215bc96b02c20a743e28a610e8e1ef415ac5c7021502463dc816100ba1eec15a87a90f561324008800d001e133c5a487ad14e227dc04842b5853a1f1405880630f6a00340078013056a10cc3db87b91bde2e5413b806d05460adc36c866101710a8e1518160856b004c03187b5001e0e1c37c842102c2004400687ab099229c2151c4c90f550586058805d0f761efc66987b8816302c43d4806300ba1eec5d081610f7e182c3dc416180ba1eec05887a9099e00443dc80051a362d243e287c30f5a1ae43d540b180c61ed43d9839b06860034007807b017219644cb8c2680c701743dd84cf0162058449b87b10f56018c2d487b90c16181c32b87bf0f86132425685230abe326c28087bc80c701743dd80631289058602e87bb099e05843e18ed10f7105860b087b70f5a3b7c352899f13fa288c1ed803f07ee2f343d941618b761f0c76f86a51322057e2e4810a816301743dd81d900c70eec3dc405d80ba1ed40af806301620d643d884c30f5502c602e87b502be018c249801100260a8c24187bd0162058425385230b7e1f1429687bf09b20d645bb849105e213f2151cc9f02c31c9c35687250cbe05843d98edf02be018c02e87b506b21ec4006800f17321ea403d83a901710586343815f00c601743da8011001a2ddc26c87bf14e21eaa0afc7c102c21f140af875d0e461eac26082b483df11646ce416182c21eb43d584c10022003c00981ef094a164c47781d683df1c9c356800f002202420edc44d179505860ed81610f55076e3dc81db00ba1ed41cc82a303de1044031801108ba2d9c3de85230a5a1efc19c84db18a10a8e02e87b509261ec41d387b90f662dec4b9845683b7076c3d541618982018c008800d002616843ae84210daa1c8c0b082a313d2129c0cc87bf0f7a148c28985870b16136c16e41db8982004400681db12810b763d883270571076e3d483ab0f660eb43d88399050e2dba031c0630f82076c3e282dd09721efc30187b885bb076c3e280630f8216743ae8723056b327c24185bf0f790a8e00880130972355a0edc0630f82004400987b905461efc30481db0f7a27a4391875d02bd0a8e03187c10022004c25c852d17c623720edc7c303b61d5c4c885c70f5d076e03187c102bf07bc2ce406385461eac03187bf00ba1ed426c8ec30f71018e008800d002614b425e84a7122a29c202ec06300ba0a8a031c15f03b501760ed815f0f72004c03187b70696003c21983890dee1dec1be86e90026004403187b70696003c21983890df21c8c4f487bd00ba124c291852d0f7e182c0588cc10fa1076e03187b7069601742498011001a003c00981db0f820b741c486f90daa1c8c25284a70906148c3de80b1092209dc14e87c50a5a1efc3dc860b0b0a0c9c19c82b50f610b7621982a381920a7600287b883b70df473687b303b60e843d8839900ba1a0a0edc0630f6e0d2c0ed406380c61ee20afc1ef0f81018e03187c1001e004c0af87b1182a1ecc53781ef89821eaa0afc011001e004c25f8e890eba1d543918997094a164432140638b821f1402e849300220034009806b0f720f1c6f7840904ee018c3df852d02be1ea40f784a70e4a250c4ed87b107460ada0f7c4bb13b61ec20afc05d002218fc3d681b3063d018e495806a80bb1ee403187c109ba1ec426c87bf096e00440078013000a017429684a70e4a1a3c0af87b31a621edc1a584330711057e1be839b1941018e03183a10f62136c0af40638926166403187b7069612dc0edc5a114da309a0afc4b70f560044006815f08421d7434c41d1873224fc3da839d074a1ecc3dc87a9152e14543c287ab181e1efa0acc3ed03de179a0a2c4d51411014641e839d107d013e67d8869074e21ea026c8a3058a229201acef71131007600e87ca80670f2459e4031810e27aa010c13f0901007e260859c803b) (ReplayFast.packedGroup 6 0x1c5421442c989220b341648a1b0a410b2624882cd0592145c19f404d809a1f44064414389d6006c0298f2c809b01340a188a30c1622720ddc8fd175217920a1c1430a4614b456c889e828701340a185df0ae218440dd86610c0e079433c8143114e20a40d58b588cc306ec0a188a7099e2d244208ec51c5906ee4148143114e01343cb880f113a182c45181ab0376227c25e852d0cc20bbc2f285e30d3a108430e86c10e82311c544857f17ea142c178854c8d3b203c414804d0bbe006444e81bb08ea21ac3058a4b114511d6305811f09ba0f2c14382ad059a11d46654661809a050c414889d0c16228c0dd889f0a5a12f40d588a70efa1d0c6a388a10b8e1ff2303c89f0a5a20a425e88411d8a052c4fd870d0bc906ee02685df0286227430588a3037621f44538829101e047c43589090d3a281a0ddc04d113a182c4518143114e177c3038a97136e06ec2e385011141181e27f81bb913a0f1c414804d0c16228c0d58143114e23a43b787730e8618b45f5810b099e228c34185c710d6228417484c91a8d050e0268607113901363e880c90286013444f87d70f9e050c3e880c9114e06ec45184d9101e1e5c330867b111a2ddc6a041bb8fa20324026889f028608c429685e50ef62a2c54386ed105101363e7880f02861f4406489450fb6223444e83c710fa01340dd88a6809b050c3e7880f0fa203243ed888d0462166402685b90b7a228408587c719091f6e4a283bb11391f3e3ed87cf113d1f6e41487d10192050c118879702961f5c34388a68faf20a42cc8b9b00991f362dc88a08287050c45382c50fa216e417480c90b32013441487cd1832042a3e6c1430daf16f4453414390821f440a187cd10d6032441488a30ffa1b5c05d87d28daf21043b6861d113a37a4525880e82871f44064879709b216b43b18399101e227421381231d8621ac43e8b0d111a16cc31b810b02861f44064888d161a21f426c85ad073220a43cb88e900961f4c19e87530cca1b5c1cf47d38b8e2282332c33d0ea6090c332839e8fa3001444e47cf928a0f0c5d047cd923e047a0a7c41112b2053a28ec51d0bb905a60b481670db11f2e1e58e428f9310bc1fa87508f8f1dec5458ab48f8b257440d47c38092091c1e08be68e7b1d0439e8a8712d63cc2156c28705591cce75c8bd686e7052c5758c650216170c064431f863e1ccc28840c3850e283426e82ad01860dca3e0c4611d6d1aa61628f3905ee1aa400c47bf8a5a2ab23dec41f06e51eee4fa80828f6b1ed443647b990d2130c44840c3818600623dbc86d1056132445747b5898622aa3d9c28d18891ec61d88c9c8f5f020c1bc41f7810e07da3d6c28713911eae26088228f5322641d888b28613120c2968cb30bc61dec3bc8a870e56128418487448eb70ba43ad47658f4a1e6c29b879c8eb73bfc461475980d219a23a9c5090a0e0b723a5c2310e951d3644f8a3310d516062c086668303052c00a81808e97186c54586388e4f117c16e47258e3e1c8c4cf877d0096240c390c39f05b91c6e09a82628e1b1dec2c987208d23359463f889e803b007434846ef803a2f1a006c00d003a272a078c00d003a03c20d8c01d03611ba6006801d19050cee006801d06750d26006801d06910dde00e800d06ed1b76006801d187d1b6600e800d14251ae600e800d16051a1e006801d139d0e0600e800d07011a06006801d158513de006801d09ed081600e82048cff003400e8ea88cfb0074006876480b70074006805a84df0074006826e8cf7003400e8eca8ce7003400e867a8cdb003400e8abc8cc300740068e9881c7003400e80e28cb3003400e8c32828f007400681468c9700347394643803a3a3a320c01d1cc918f6006801d178918ee006801d1b1d18e6006801d0db918de006801d1c0518d6006801d1b5118be00e800d0c95188e006801d19e1026e00e800d0135127600e849c8c430074006894a846f007400682368c3f003400e8b328c3700740068a5a8487003400e824281d300740744617801a2dfa309c00d198d1536006854c8c1f003400e8c1e8bdf007431b45b5803a30da2d4c01d001a2aea2cdc01d0e190d1e006801d068d1606006861e8abf003430b44a7801a186a22fc00d0c251166006801d11c51046006801d12d10e7e00e800d0c810e1e006801d0c450da6006801d0c7500ee006801d00750c8e00e8620863f007431e4027803a009a189c01d0c710bc600e88f685bb007431a42d9803a18ba15bc00d003a28720a6c01d02990a8e26180b283f70074006879511322b0c41f41d1803a003443b8791158620ea0b8c55b1dd1046e2c58aa5035d02c626a8bfc81230d2c16c40699a662182032c01d001a1ac40dc88eb08be08ec0fb8c6702360c4c3ad803b00d2019434686c7160e07ec0b88bc280c7377c44a405d91460fec4424013904e131c44a40119d1a29e42ce8825098e2212007c44d08a20122006c7ab00c61f0402e87bb001a1ab43b0859f0b3a132c0e887b0801b3b7c04887a900221ed400687c50f7217043db834b00ba1eec05880630f82003c00983c918f60e845ff87b0812300343e285c10f6e00443da834b00c61f041d28b3b184d00463dc800d0f8a01743dd80b100c61f0422785c3131202445bd87af14ea1ec43d485bf0b6e0eb43de87c30ce6081c72787be801b018c3e080110f56))) (q (q (ReplayFast.packedGroup 6 0x334457c80c917ba088c118884303ca0772161c14307ae22d42ff8a0312a20b0c28b43d786e601341aa8b9f02ca223c2b881f107dd0dce0b285c10b9211d4064414386aa0dcc69b891107ae050c03543d786aa2b84026437387ae22bc1aa83e70bfe123c26c81430ec622ac224882b10861bf40d986ad06e5123e67b8f2d0b86042c244ce0113221a921f3c0af06aa032424483e71e5a210a1f3c7990d0106ee0d9838082870f5c45783e7015e33dc06484890286210c11881ba89130f5c1aa8b5d111e05945cf83ef0b9211d6600810a87df08543cc8355009a1e1c5708bdd01e2109403a8235046208cc37a8aab0c8232aa1f3c3d7115e0d5469b8cf710220d541f385c903e201321f3c0c910221e6431b810a87af0f5c1f7804d0b821724064810b13221af45f5882a87af15c41aa806b009a0d141eb83e707b622d43b686f70892050c2df848a8893059472a43ef87ae22d41f383fb105628fc63c81430b8639a21f3c3e707af0f741aa83d706aa17342ef85710c221e64340884303ca050c23188ab10da2d744dc888e87cf22d42e0889d06aa0f5e69b81f110210f4643888b7030220ba18ccc2105e60c6217cc2c905f200d21bbc09901910be600280c902160b1404c42c98b7a00d214ac4f109e60b5416781670e4d074e4818edd08b102e609d83690ce900d60e988b3059200d405c812319e902e616488d3006a349c14a80b9117a226443b888900d6241c0264035917a22cc05c8899052a0b2446985c9009a00d41cc8a0511963c342e38d60806b02e416485c911a600d445e82c911a60be43bd8b0f0b8e231217cc8b30172226414a88770dee2a1c6dc81230b8e342a0e9c29518f202e605c84d905f102e645981d311960a5443b8071103602e441a89090cba206c14a88770776133c41a801503b222241d481e700f6195c48c8ad08173074c444829500e2206c03d883510ee0ea400a83d1010e02e41bb865c87a30eec164847d11a60e442178d9106ef0a5443b88cb117a12ec03884210f89074e4598377052a01c424781d286ef0a5403883b511960b244698b7706ee195c41a83d108d6113457187c30216349c0da820117c21afc34d861887a326641da8071147a0f4467c82ab05120c5c492802f0ff209b21e8cafb0f7609b21bbc29500e2180217ccec311650a5614a82f907962ffa17cc2c905f2047a14ac29509ba0b24459844907a2296423a85ac852b0b2414a82f9884e22ca061c3cb0185046652386a302310aa61eb8488847317fc154823885930014459424f8a360be20b2c62b009a093c3cc888f086210d420083ff02ca1db435f882b02be1d442ff88af035608543028c0704be0b741cf82270569093e0b28ade842f0cac52741658c561d442df816483431a2c22c416582be18ac3a885ff115e22b40af862b0ea217fc174869b105614040b283f70f0e085464d8eaf0f6d05964568501105606ac0af862b0ea217fc17482c70ede1d0c2be8d471056132428082c70ede1d0c38488ab0356382c3b9862d0ece1ad434d8add0c5601340af87510bfe1e6444787b7069610d40b280af0342210c10a8a3f03663844132822d192603ac07186d907dd0596315804d111e10d44158501058e1dbc3a1870916be06ac70587730c5a057c3a885ff0b9a00644088c4702ca0a1c1e582c882cb223c3cc887f19aa31b419686e30dca0e7c178821702ca1922126c5010e5a1db43a283e10ba1069e03a807d0e4d057e0d388ad0b7e1d440af81a7115a16fc57f41a7834e0ddc217882b049e210c63a8751049a170c085825107ce198425688aa8cc3042c103804d0df62bac0cc86a515e2267c51d8c9710fd0f9e42181b9040e01343a8882b0aa622ac2418aeb0d4a1ac40fa83e70e9d0936112824c849f093c315c5c115fe057a127c3770ea2170c10a810b009a093c2d68399166e16640da862b111e10d42188775158a1a5c34d83e308021abc3b681f50e16089c1cf8752849f0ddc63a87510f0e170c511876d0d361d8c58541a79056093c45581a704b622ba127c66102161a740d38ba10e161db434d84e105d2093c58587cb10561edc64d469d915e14040d3c8ad0b8e069c2df875086ef0ddc330c5c30b921d42303c5c7115910fe28088ab115e20ac5808cf286ef0ddc3a884cf1abd0dde44785c1009a0d2c267837709b236b445786690ece16fc30243779156120c2df88ac822700a42cc897100662e32014c3990b32235c46a871906ee181c60488af050e10fc3de859d0eaa25ac089889d010200a454b88ab1e1a16dc45a443f8b32235446b8607115e30241cc88b31a56167442c87570eaa267c4b589db07ee0b1c5ff88ad0b86171421f46078b32235430388d707320a1c38a87848c0f166446a8c0311ad10fe3a88ab686ef166446a88d707323b9c2cc8895104e235446b839913b6303c3ab841f133e0fdc44c8991058e21542e38892833f067c454804d114a167c11a8797053f279430d419f809a22942cf8757133e012c45487610c5a1d544b5875d0daa22343cb8377087e18bc38b8711033e185411986770d9e227c39485e504c6009c291813b08062eb42e8886b05ce132c14f4377809a22942cf88a90eaa25ac3cb8edd0b3e1d5c4cf804b14860ddc4744521842e00f4593451789aa154c0a28aa289d714cc22c44298b7e0ba219fc3b51996) (ReplayFast.packedGroup 6 0xb92003c00702c507460c78c0f0eae267c0e8839f180e0b720e8c5330a523bec2df85a4835316fc77d4181827609920a6c05d05f1045626d8287078a0ce471a40f7859e0fe41f540d592f2164466e836106c609ac13e81a68187288c3b386b50bce08d476e821503a610444e3861707da04545d581b701a902663918a870efa09346b7406b890610bc21c8437049a0e3c543866b051a12a41a883530299017602e8123042a001406483c700d603dc04c810b0b9201342e385ab124a030c0c0879d105e06ac25e80e718c6142c0d487790efa1e044cf86c50e8618b4511857f152a322c200823504660c8c18988f90cce19d421b830102761dec34d861707e230c406a41a992062fc466182ef0bc623e4449842f01c230d457141818176096c3b68767150e25ac66188271e62276c5a540c380ba03dc00280c90246026408585c90b8e24940268215078e015440b879f1062230419e8101026e2a1c0614137826e08d452e4101842a1db43bd8a230ba6050c20087528187015440b869b0dee0404061889505ea21ca080c48310621e7c57189db00da21cc5a581c50bc2258c148867c81ef01ac02e8123000a03241e388b9105a06ac48b810b01ee0fdc2e38a230b5622dc3b785010e86326c2be84b716962fcc193828714b20b3207bc0050192017409188b9105a245c08585c7105a22e410a85ab116e140405d8c9b0eda2d2c34d8eae80d7017409180050192026408585c900d622e43cd882d1aca211433d8a3f0d2201b41fb8c5d112101ae002805d02460f1c49280c90132042c03588490202207a035c215036608c4035879f187a1e2a035c67b00da0dd202ec0050192025c3c9806b110203dc02e8177907a361c0b0c2310d0d01760bb84d902c201720bbc097104a21f400280c91692202c0b08885140a3b0c213839910f62c342b088670b6626ec05682970986005437c868f0efe1b54550809a82c3025c41280050ae2096c689815d8b8e220a0a1c90317e20e7a07bc005012e03dc0ae886681ef025c07b80050192288c3b686f7110201ac43e8143140a22142968501146a0ad44414143800a050c06440f7800a0324511876f0e861db437b809700d621f4440816110ce03dc4428a0502870e641dd80ad10f503de04b816110ce001406484bb0a5a299441240e783523c92065c44d1c61025e15480cb02860eec5028071012e3c7415480cb02860eec5028071012e0b0c02683fb000a032418d85c701ce10e421b80f70eda1dec64b85d11b3e05dc10e8d1d04820e7c0c0879f0ea623020c0cc77058e23e207bc1430552032c1dd8005019217341aa82c3009a025c50280710636171c073842f0fb20a345a58a8708e203dc5a5881710e620c40c088b881cf2d2c1fd8d6f19b21dec3bc899f0ba20b1c68e83d11029032e04b82c3009a0fec1a282a9028600140648c79019628141cc83d503a210cc3d386f50dee267c362877b192e039c2e841d18196050c50283d50552025c63c883f10d2209c448880d0366052c3dc840c8197025c0f881d1012e0b0c1548c790195074604b82a90b9a050c00280c903f60e6c0e841f18b9a050c00281fb0191032e02682a90286001406484330196015458b40cb855201342e68143000a032406589b903a1032e0a1800501921a444224097828600141f784cf012e1364161804d07f60aa41aa80c906ee07c456682e107aa079410a83db0eda1d9c3b98add12d618b448180cb075221a47868b5287530fec1cd88270cf228fa065c34506c62ef4036807d01960f9c09a8d3885c3203440488131bce26e20f8c1cd015e0b8204bc3ef09b20b0c02682a9028601c426c83fb068a0aa41ed876d15ba025c40b887300f60ea41b1409787b61dcc316876f0e861db434d8add042a136425b83fb0552050c00280c9087e171c298809703e228fc0d58c9b046608d46a3857f04ca142c4388815065204e447c41f183e2200a21fc3fb068a0aa40a180050192042c7918beb10050fbe161804d07de050c761800516920aa406480990216171c2d581f110062024566881504d3132461641f187f60d1403d821507b62eac02b84250eda1dbc2c981b7046608d421b8add0e5e11640f88c9506ce157c1d4826910e6316c43843ef82862d240e682c305c10f9e219896b0d6a26fc0e983ed138e0352170c04d0552050c00280c907f60d141ed876d0ece2b7437b896b12060b8403d8ccf06c60ea443442e187f60d141aa880d1012379c5ee8c8719562ef411986408587050c154835500d6172408584cf000a032463c8ec301310aa61aa81610285002e0da86370016313c3ca41f1801600241b341598aca29d434281e2822b017c07280d481cf05dc1f680e707d60b842f385e31dba056408a84e3061a042c2e388f881af035c4e3845882870d540a182c3023e0b0c457882b03e222ac2df825b115907c60f883e7108507c62e0804d028613741aa82a9127e07c21f3c5c106aa1e1c5634373915622bc41584bd115a0ba421f42c398ea050c16184df06e62a440f28811088e01321b9c14309be0b0c1df8af90192210c11887990d0e249c4ab42c386e622d41aa82c300d6013444781431c1e20442e18dad0de10f5e2c080d486e7050c26f879906e60aa4340884286e70b0c1aa806b009a07c64088cd503e10b0e447814309be0dcc02682c30732)) (q (ReplayFast.packedGroup 6 0x288c474861b05da08d4054859b080e00f40d2870f134e19dc09d40a9842a013445284cb0b3a1d5c4fe80f30395010643e89250081026e217829d0152039404d81d5113e0134452888d00b221f43d9895e83ab026c0728117115202a40ea829d085e07a43aa896b161e22840d784db0a26092a04dc04d114a045c45480a9111a10bc3cb886b0742167c3ae87550e4625ac4cb89c308863b74147809b113e1d3425f8297132a16441a784a505b2053a04dc86b059a026c41442cd822e22a4217804d114a0394054888d10d60e842cf875512d6270c3a388570bc63b742218997053a0b3429e87d2859b104432a87b317a5026e02688a50996045c454842f01ca02a444683a10b3e1d544b585e31dba110c3ae86d50ae20a7400a83110f66026a13dc2f5114d064600f8828822f170c17240e581ca228445180d710ae16f445380bb1342045a072c0e50b7e22a2072c8a3009a229421788290322303a054c42f089e22a405488a301ca06463aa896b0e8e29843e9885681530bd4453844f11520a742178191096e02a44208ec513861de43c0899f0c5a08542e9825f09fe0664125c58708de1622054c2e5032212dc02688a5089e22a4054829d085e078c1c6838b014612d440785c7113e228425f8b0f10d61dec34189e514fe21f20c8c04d114a113c45480a9085e16745b383030eaa3b1474e896b0b8e228429b889f04f6078a054c42f044602a40c888a9059a0c0a0c8c30104960b92054c5f505ca0134452842f061a071c11188a9085e0c0418685bd0bce1de44cf88a7096e064414e833901521622186c8a904460c0e026864511490c06111842f08a6003c45489c103d10a76291804d114a1e5c14e88a9089e114c446855b0ace158c451889f114212e417a88a70a021894611859c853b0a7441442f58b7a0b9606b885685c320a402688a5096e132c43583390a3237f214ec04d114a148c21785e316ce1dec26384c113ca228c44f829d03d10b3608c88a2858f06cc63342b58672136c2c240e5809a229407288a2855303bc2cd422f898a3a220f4c04d114a2234414859f14f216741d0887d098221ac02c889e83131304414414583da2bd2094c22f08b1035e59f80d68233013445284c71051035e06b8117809a2294072cc0f1051035e0f68129009a229408c88a903da3a745a88a2904021d1c4e9805f04be060c13081110b3e16740a286e90982132c53c889f10d6016443e405f840206d435f86bd0d361ac40e281f317ca062408b805f01ca035a0a2c04d114a046445481ed1d3a2d444e987471452080408881450d7a097c35c81830cde1a4c37481ad074a008c09d4145840206d44fe86b1038a07cc5f280b70312038a08cc8a303da01344528119113a180c2278453111a04a42cf859d074221ac19c81451052130444f41199146046459f8135009a22942cf859d07322274301847f0672071e43584cb1051046610081b503da013445281e90b3a12dc15485b7114e264435e82650332071c446811910fa2d944078d3b11390aa64208ae9148d04664468119113907a63ab89910b6e229a08cc6030762113c4c4838f010e046442080a30cae3274614833306720aaa0e3c04d114a04a42cf889d07320e841d2860310d6203c19c83310b1a156c22987e90091065642b81b504021d5c4fe81c50ec218b43aa896b0d6222a474e843d04be09845f280eb0c26017c5ed4129967e215a089c00d0d362a2c01f83570c7103663aa89970eba1d0c55585fd0606312a055c1b3083901662688683079a0f2c6308579142a044c3c28195015607a402c89d719c617240948a1908b603640fe80ff0265065615a84d10d060f340ca411389a21a0c1e683cb038e16dc08981eb0569044e26885790d060f2c0e38287083e0de42de8112838f134434183cd050e28540e3898d14d61eba0e3c4d1142a13ec2564195879607aa089cae500da33fc0e38113134904a658284d1123204a460681950446148c25882a5141a285427f8c610d0613ec2f983990ad614642f48785063a0aa43e485eb133e23a445942a987ee104c4d488b314a20aa215ac4d10d9904be01683b1083104860978120848b00ec12242a98182167c4254281976e1682135c4bf05010536555852b08b1030642180c1029a0174426414d8b9a09aa060c843099e030417c8097107a0f1c76340c1856a03042d382a9079e07640a688428183030415442b590860aa41e785ad099e0532154c83d012e09ae17c884281830ad41e7826b10863b5c16382a9018214544fc42c784d6210c0a682c380e228da15acd1b10850aa650a811e8187288c47080c284d70b144268097107a0f3c2d6860b1085030e10a8ac51766072c2ca83ed07d61094072830d0185096e3d0820d0bae1db43b3866b0d5e0d441a981f501a21b72126c887068a30920f8c1f107fe0fec3c982f083e31e5c43e840305e104363b0862d0eaa23b4117810d04c1001e02688a5000e20a20e8c575069206a612f810f04c9001e60781ab0ec218b464581ab181e1d843168241098e1d743a181f10842001c0e88bf51892299417885cf0ce20994087813b03521b942a6830503162e0419641a98356303c3b0862d0eba1d0c263824103a2351c2d28b670351090610c8d4883a3131c607875d0e8607c40d58421000e1d8431681d1021e085413241f18a16) (ReplayFast.packedGroup 6 0x32e02a89910215030e002809710fe01540858b370911029e002888f052e124c2e0800706960154085803513221a9435e86f50712021c0028055021620ac7008be103ca254a04dc005111e22ac4368811052e0e8c04d88af014e05942db8034814f0e8c14b85c1000e0d2c02a810b06fe189c37a88ad132216e401a409b8b82001c1a5800500aa042c16285ff006a057c4c88e368117022c002808d115d02662db80c2811b00140458b4b0b7e16dc2148035014e2552045c2c5006a022c02a810b076a24f40028afe8117025c43f800585f2025c045805502160014064822b036a1e4c1c0408b824600140648055063501c61da893c80bb06840b5405580ba166402a816f019624f41e785ff09b2022c2d7405d8b3201540b780050b7a00d407a85c700ba0dca02ac05501ea171c03882f900ba03041188035058a08243bd8a87115e0ba422a807105f2023407a88aa811b017406085c700e200d42dd800701ea0be411882c504121de41a581b3184a22b2038c05d018208c447e80970bbe03d402e80550b8e367c6878d7102460592035c7b9104d015602a85c9000e03d42e3805d018201c4035800505f20eec0648097140a220c4408cdd104a22146f08b4b013225d2038cb3100e2022e02e81e680e301ac1e18005140a14bc038406b80d6015407a82c50b8e1724003805d09160d1443f406b806a023402ac08b0b92001c2de803501ea01742e180c9076a171c060802f1e120a2404d837116de12441fb84d905d201540d9806b014f1404456406b956222b43cc806b1155022e2e480f500ba170c3e5808b076a2f5c39980a7020e020413687c104aa07f2045c08b0b9232e406f812b123903d6065805d0182171c2e180c9021e16f401a85c901ea0ba402c80f881eb170c16280cb00b2006c267810f00ba04641da83211e3a0e4c5dc8eed02621184092812b19ae03d208cc0cb099e016451b410f80ba032c66983c700b2133c0ec82c303cd03e645688af10561edc2808231165a2992065c0cb012e0b22065c0cb05f221fa065c21500ba03040d985cd0f2617242cc868102de00147538ac481370bf417d405d8b92170c02e82c8811703e407d8ae280bb171c2e6805d0136022c06586d10192001c5a588af115a22ac415850105621efc39e888e8197173402e809b000e022c26c863f01962e9c45688ab09060324408886d0f3220ac10a833d0f6a04dc080869b150e30c408c40cb89b20a1c50683cb14b20ab45c88335067d026e02e808b00b2133c2e380cb146e133c04d8cb11851032e2e680c9000e18441748b77115e22b444787b710561404556409b89a60924123809b0091017602e808b00b2133c0658a3681eb08840fe40cb81160f1c267863f0cae032c3e1826c8117171c2de80350116025c002887e811716f401a8097104a032404580c30776043c08f80f4821f24b402e40f5812e219c44188851c5209a2061c035011b025c43f408b8b92001c2de8035161a032404b85610322030c43d88830116221428080f5196d022e2e480070b7a00d42008097104a1e4c30581551bd2219c4058de7002a022c2b48ee11956043c37a899f0cca23a2045c5c9000e00d42008097104a1e4c045808d0cca23a43b687670dee25ac4df828f0abe074a061c09701921e4c0614191806a025c06485610f26001c75380c394461d9c4b586b50185062600481ca82f3042c430416f819223420a2c22b0c2609744e382f102de05e2089c3b317f1035e0db84a6815701042cf409b854e12ba026cbb70b3d001e44e80d710ae170c00340418eae27f41b54031968e078a003c09b015601344528031008216743ab899f06aa001c51140e5874e084c03e899c8137013407288410136044c60981dc823319fc25041138446229c02688a5006222a4055859d0eaa25ac64287cc81cb22a407280d706f50396055804d114a00c42b8855112dd02ae08c8030813709ec10a8041009a22944468a790eae267c2ea803100820d54003403181ca228c02688a5013622840a2837d022616743ae87550e4625ac018886b180a227c24186150ada2c3c2a082350c5d00c641480311082013445280ab022616743aa896b0eba1b540a2837d013622842ef88a300820e9c0cf89d3125214f41118b67061e0ae400a8bef101d044e0a288a3009a2294089889f180a071a0a2c09b114202ac02688a500821e5c44681e90eae1d544cf896b1242110c5fb84f6822701340c488a48137013445188a50a96227c04d876d13ca064204dc04d114a228c2a5889f105213042ce85c70ec218b43aa896b01560104025835510ae3a74103809a8157229c2db88a902261d544b580ab0b7a3a7208bc33907722f42089c8a30c12013445282e10b3902ae2db88a90bca148c055888d02261ba40888117113e15b43e641179146182402688a5008230144358519191e1d843168263033213342c341138b6e22a429f87cc8157013445285b71152010453c85e70b7a065204dc2610ba6097c2ea851f03e2184a018c0d710ae1b5c06b8857009a2294020809b0f2e02ac1ce83a7111a21ac0a28231001a044c545889f00622932055c215009a02ac45240e5822e22a2020c0d710ae01042e188a88083010441440a9897e099a020c04d114a010443584cb0f2e035c2ce88570eae1d743b089e50b7a267c210862d114e)))) (q (q (q (ReplayFast.packedGroup 6 0x11c27f86030ab2046c5a240318232249408c803108d211ac21783f7018601e416f844f001e11441a2841b09fe2a940b7810b01ea2b0404d81f1161e3ccc0f3407980f2314c08c81f501960fdc0b7841b0216030c06680f480f30464018846908d60fdc0fa810b0136120c06180cb09fe01e40b782e903e215bc2c284b716ae136c06f40798216030c1a1842f0232043c27f85b70b86114c07a81790ab6142428382b50392037c37a839b146500c60e08119006205bc342831b0ab601240f181dd013e0492018c341006201e407a80cb01860fdc08c810b03ea03361a18433042a288c2ed830d0ecd01e620d81188063046420d81c10682030c1fb8119021603d40fa803100922b040bd8171013605bc0f881e7168e078c05180c1021e01e4146838f0732268c0804079946a120c1a285070a1203344f480791e66178a03cc509086e10e401d839f0d1a1d4c0c28219009601e409c876f0ee2191c39783e909f103361a2871f0e4a10dc066403183820fdc05280e100621a14658403182de07c401881e681c3070405281090682046407a83f70216043c12780e1027a03ec3a9813304462d1c182817902de081c1218056849f13340fa824f05b50d06492811882e31a140b8431b8c0617e216cc2ab071d07060e0831b05b20d040b742d98b860702166c3391bf909ce1cc86ff03a907d616682d9005d070603481790382030c083810b021e089410081f5060603e407a85050a0616dc0b78c850ef61a6c5c78b890c7907d60838179044a0704061810b03ea03d41398053068a041c629809b090636d434b836a84e703d4083810f037605ba0fac2c50382030c1a281790402041c11280690216119c34b86af1d1636d20e0c10b09fe046408381c104e603d410a81b3068205bc02985c302f208941b58179021e1a5c35781f503e6033c27486430c2e07a21a0c1070366043c118838084e716dc57685bd02de0b140bc834104e630420e0c30301ea046408585b702de03e40c88c850ef61a6c0838a8b0692304403685bd038205e21a4c3b10792032c37580c086830e641d883c901960244060433f8d2e070a19ac457177e2dea198c4c3023d0c862668a3680bb061c02e431b8b7a03d218cc6230ad90c460da85c302f10c3e282850305b90c3635a8c0a83931b140e482d507d50726362861f03910c1e7358831099621ca182c6850aca2cba181c10b0a0203e213dc89914e603d20bfc48302fe14ea08ac11504f63942180c0930abd0bf630b8c2485f70d1462f8c9685c716843ab8979060a31b4171862e85cf15ec173857e85f3050416c847885730ee415c42f79a761ec217ac44d15f50ba61ee846485cb0f742e542db87ba10aa06dc3dd05b5001e06d800685c3112c00342df888a001a16cc40f000d0b3620580068593102400342c58b76001a161c5c9000d0aee2e280068573180c772400b8402002a158c36f063100b60168306855b31641a042a799c203d20b0c49d02c10a0e1e2828281ef0d1407b41a78012069a14ec4cb05750a3e1d683f284f70f3428a426993be043a009c01301950146028810684cf1144355425d9b7a03d212dcda502f10956673810a849b356c04d423998120462110c8d90185082e1fa8006841312e42514005800a2d3a0f8c005179d07be002825a83d7001412641e9800a1d62034c00500d10076002801c833b00140ce41e7800a399a0f2c0051de107660028b8c83ab001437341c7800a36da0d0c0051d29067e0028b8a832b00146c64191800a35da0b4c00519c90596002820a82bf00146844159800a32020aac0051a6904c60028cfe825700143984125800a07aa091c0050c19047e002883282330014458410f800a1e82085c0051185041e002884a81f3001446440f5800a233a06fc00510e9032e00288968193001446a40c3800a221a060c0051031026e00288ba813302940f04097853227740c68546811b001468388c281170e1c39d40719dd207bc6df405590c6290c0bc40538b82001a01ac4f302d213c2002c00500aa042c57f800500a602bc01a80710032022c04c82f718f1022e002805300e200d4447805502161704003834b015e0064455809b05ee16fc58588ad1b9a1a5a01ac05502161664002882b00e222bc04588ab014e05bc25e808d006a16fc061408d8116001403888af1056166402a810b1156029c0b7808d0bf60d62045c053015e00144158071115e0154085808b01922fac35f86bd0c3a1a6c4c88b0b006a1aa4525886c8117022c02980af03ce056456c4071800a015408582c5006a025c43f80c100e22bfa060c005058a00d404b887f02ca03043bd80cb1476014c057809b09a608e2065c05502161d1c06440c1858a00d402a8baf0215022e06080cb01be26642678b310115037e06580df0e0a31e206fc0cb00a602bc506809a8197001402980af10fe025c01a85fb0b5e16c41ec800510fe025c01a82c5115e17ec2d883bf011a21fc04b80350bf6118a061c8af00aa042c45682e91509014e02985b70183001402a846c814f2fac2968d4c80a700144088035012e21fc1e780cb00a61af445580a7091a0302053c82b012e21fc1e7805502160b7c45784d315f22bfa029c005102200d404b887f0926015408580c301961a9470081e501be21b400d805302ca2bfc2ff80a71599037e0028bfb1021) (ReplayFast.packedGroup 6 0x56e183859c81fb105c01985bd03b2167c3ab89fd058a2e0c0ec859f0eaa25ac2dc81a2812333140e4402d8b6e00b2019c3c914f900b6019802c80e70ce4620848101fa0dd2016c97100e616e42de802d03b2056c04882c4805b182420b8549076200b428c8e490bb9056e0ec8b9d15ca167c3ab875513fa25ac47689471c66179c4e982c5194a079421c883f11260b1c5268b7508220224253407380e606440b781ed0a92081c2dc80c1020e246c0ad42078402001a0f6c10701820764065808f1dc20b12039c5b90b7a2e7457282c500e6152403683071596056c0e4c1ed10c9056e1d88d9f1af20bd421787ba80e707642cf875512d623b40ad889b039201cc71941ed8402244a048c10702de03040bc80910195079e466822b10bd07964068ca51039072640e884f10ca374c44d419f915a216469288aa82b7067c0ad41c190b22e8c51441af85e60ab20d1c1a31126225456b8854834710cc65287471a4632dc42f419f886635e20adc893107e22541188c8482a32e9c75d4073919a05bc43c822f0eaa265c3ae84210742131446381ed0696054401580730a520b4c218829306520c52015c11d0055054646681a30316056c41b4073869605bc1178755132e23b43ae87430eae27f41d08625098a1e942088459073e09144ac81b316ea157c04981d707060e140a88c93033e084c0398912833f0c3c10b85b4825308b4094418589c2000c0878294806b030c1a284e10006043c327866b0faa1cbc383823f09e600d41fe82b6806308ac2f680310ef2059c3958e2682e326443f2416b8c2e198c2534157877a04ca0a4c53509d504ce00786b68243142c17840fb9e12020413640cd897a12e408f40719182240442e40678b86218a02bc0f5117a232c25c8b66808f10cc60e811e807316f409840078b7a05e2001c003060603d42db85bd000d00765f78004800f04c4001c1c1023213fc00e80070006019c05980c30072180c06683b9008e1a1403880a51539011e30180470666156402b40cd8c06195c760807106661a12059cbcb022a0ec462e8657071e2004155833308f100e608581c1003a001c04d84ff0232020c07a800300ce2f2c060816f03e21ddc28385090906043c396876d0ef603340258a290bc600e4185875309f21a240b54067810603d404d810b085e113c16f816f161e1de44cf806107b6030a030c2df089a1144227811518ba0cd43e182e48007001c08584ff0232070400e808301ea026c059860302de07c408f80fb00c2000c06140618196045406f829709860482001c11f02de032c07a85070a12026c241810f030a000c15180de800703d40b7811f01f6032c28385090136120c08782af00060a6414d80cd033e01842b68779133e012c06b864280c305bc07a810f046608d41cf80610ea5000e087809b01ea142428380cb02de061424189e90292019c066819f026608d4001817080cf05bc07a83430876055c5a6806702e204ca0c2c723150e1df465780cc82e305bc11a8233068603d4241810f00c21d4c1cf845f042a32bc21d89bb05a21de4212835b0c9901860b7817901ea101410c85db0585000e1a185070a12000c033806102ae03341cf8add0d961d4c13f840506cd055e657843b153d04ce2b68bdf0ef61e04543862d13d2055c64540fb8196026c241810f040e08ac514877b0ef21e04543899f0c5a0a8c06f81150186067c02581bd0ea6117c4ee829913d2055c12f40b38232070427f801d000e020c07a810b016605e407d816f0196014c1a582070136120c6ff40fb83e204ca059c0cb0216026c24185c302de07c407d80df058610cc661877b0dee2a1c6b980b302e2030a07dc33901f505c608a833101bd04860bc848309421c8c3be8cc30585020e085809b090616dc30485dd0b7a05bc0bc81f1058a08ac090808301860d140b880cb086606d43ea41718c120b14085809b090617742de85b702de07c4090808301860d140bc81ff179603040da8788810716dc0b786090b7a05e4115809b022a05c41d8808317963c7a0b8c0df019610cc2f6877b0dee02b401981d8824316dc0b785bd02f208ac162809b085e17b43bd87790dee048408a80df024e032c056839914fa0762093c44d01b9048616285bd02f206d40f540dd8c1217742a4810301060a0c15540838a92040c52b808280bb07740518124800f13fc08c81c100ba133461481211682154c4c0801d008a2bdc0038249024e07f2003c2e505c2082c00380dd1ca504e602280a508a20e5c15f847a824f049c0f1413393223832090c4ff0232070402e801d099a260409089e3158202942288657072e38bc15f412193022b0402284cd146e0ce41428e49005e03fc25886cd057e0b0409281210189046e26681150bd239241368a3680bb046402e80c3038201e42668115146d01e61d88657158101761aa84ff0232017419c83370516260202ec4ff023218242668dfc80af06bc2c5401d8232106c00e4031868a08ac2f687790d8a03dc0e4401d823200c419984ff003a011c2aa84cd1cf1007608c8925021600c403c809b02de07c424180f50a0e142417f83f7021e030c066801d03ea046200ec3450cd603d40b78a35042a288c0db81e500ae1dbc21c82330e5e017400e82d509f103ee26d8dfc81c301140e780a3022d03363b6877b063101e608c80310666)) (q (ReplayFast.packedGroup 6 0x324c1f180d4803b217442d801d0ad902264ad806880bb001c01c80210b7a00b402e4021805a133461480890732195c0104089899a182428c8981058a00b42de8089068a09dc614859f0eae1d544bc896b06c20fdc2ee8079043e2d0407f85231452330c09c88548113214c11581b50402291447d8697033225ac2c385231b3101a64b0843311262154692889080cb0d141fe8df080bb214c6f08b511b3100e62dc8039020e06440b78007021616f4034802d0186182428c841b058a0d142ee81ff0b7a05e408787750d2e1abc35a8db5008e2c1c0f9848701a6059c27786dd086e183a01cc5b9005a16f404a82c50072222c42788c710ca22fc1a2805c8073025416285bd173a00b401c883d108e21141a284830ada1dec572866a8073001c28c8039012a0b142de8b9d06fa18240168ae500ca16740448345191e02c45478ebb0ef61a6c33584971c9502c629182b502e502263c9888310a622046f08d0f0402139c48d877b14ba033c06880d302d6135a032cb9d0eae1d54058896b11da164c4818ebb13a6340c6338da70eca01942088dd70112121c25340b1973a1d5c3aa896b1a1e3aec1a28dc11b4d02562de8b9d0072001c304802d058a04cc445884f118e21941a281b90a3213344c089e304ee02c45228201024e0252099c609005a1464266898113c602c409380918b3e02443aa4127873207541c98133057a2822048c96b17523aea03ccafd0a3900e62dc803880bb120c3a78836807301e42de802d0072222c44d884f118e22fc241805c807301e400385bd173a146430480390672136c15a858f0a4615bc0cc81931d7601243bd8781064a2794316859f07321c6c4bd403980f216f45ce802d009e167c3ab875513fa1ac44b58d0f0bce3aec6d38091007101e600385bd005a13340108078812b313434b869f0d5e19a44bf81f3090e0d840b383f9034d01e603c80950b3d008628c86090732057c0278339056a155c20d802080f3167c3aa896b130a3aea02ece7710c900e610085a8800f00b403c803900ba05bc07c85b9127e026c003822b036a042c64281270ef101762dc8079007206bc49f85bd077237d402e8da3117d01766908d3f039212e434c89f316ce1d74111842f0e462a6c146805d0729072669e882d1b3e25b460741af8b7a00e403c8b9d127e2b946fa81af109e22fc4788836835f27cc6f641a391022d94409417d9ace21244188ccd117100e601c85b901fb03f42de802d1116226c03c88c710ca29e43ae84210eae27f446687a5055e33141a682011442071403a845f106e18c42638ca6814f12e4053413796a21d5c2f38a2913fa1ac42d440fd8b7216f4016817d01fa068c44988550a4e04dc51441a38b7a00b403c817d01fa29e43ae87550e8625ac490844305de0e7c3718d3f055e149c75984c703563124173832c81fb230444a885f03ce0e7453c80fd0eaa12dc4b58a29130a367a0bece29026e36620bdc88b113629e404ac75713fa2e0a049c09505a610c465d83f101260f5a04ac22d02f604a2040ca790eae27f40d98b850eaa265c04a88ed0eba1d0c39586c512f20e7452680811926024c28182cf01ee0fe463684f508620d1c0be857c829b14ac555814d02f710442af86cf012609c41c241378ef62794008411b827600f2088cb8512fa31aa076c2eb05da298a053c39d0b3e1d7439189dd0eaa25ac65e875713fa248417780a681d726f453c40798b7201e2045c08b0a8901e601685bd00f2042c46388711182217412a88831a46131452989e70eaa1d844b5862d05de274c41781ab16aa098c0768203022223e41b4827d05c619d414e813a80f300b42de8df500f2046c43c816f1116260c3ae8743098a2dc473a87610c5a10843ab8979074e21943d288370356312419481370452089c22c820505e2058c13280eb01de0aca08dc07910f205bc2de8df5005a222c4c187610c5a1d7421084c510ca14a42958837035604dc11483690cea058c00a811a826f05bc60d898282370394100818080f316f46fa852700f2046a093c1eb058901e618380791596352a03cc02d0a4e049c4c1875d0eaa1d0c4b58b7114521e3c7598c49065201e2093cacb1b31046e00180df02f228a43be87431d02047a07ec02d112a079c44288cd01f216844f387570eaa10f421d896b11da17946cf85230a7e116407e84b5143e0a3412989af14dd03f642f879f109206e4681834d06010076111801c81bb09e406b40a7882209d425340818b3e1d544cb88ed0eae27f40d9809516ea324c32c407994c2321408e852705de039473a8720805b16dc2de802d19c501ce06b81c2808f03447044033815e0492016c5b7005a105c0238609006615241d8865700e601e440085191582049c23d40738a92105c60280730fea037404089f080f30ec446f81db00f20aaa019c4170066011c2de85b9005a105c03981d90a322bb408d82c50106024444d8865118e22fc2cf834b0906395a048c59f0eaa25ac4b0843310aa22446f28a2880e7182420b83c500e5011e02383b101f6011c2a4806d082e0ec41b8802d0cae07344008971035e11e42dc842f001e11340bd85bd01fa024404d819d02de03e406081790006042c053845d04020c2409b814e81230c1c0488d2116cd03f609281e103ba0e34715404792e203f40b785bd02f2032c07c80470589) (ReplayFast.packedGroup 6 0x25ac025862910b6208442e8615098206c2030c0610982207c4128bcb14fe200a10fc70310b5087667e86e882cb05940b782c301ea043c10cc179036a08ac1c04165819204540b288bf027221e425f859d0eae2644161886482cb0b0c0b24213898212fc411402380461d5a0b2c0c9022a0d542b8816500d61d5c4fe80fd042613843ab89fd0c52264442d802310a9059606482c9022a317416f806d01662e740b2821515ca0ec404581c50d2e27f4476875701f635fc5b483ad1005085e43c889b10ca12fc1d0828080d716742cf806b049a0e843d542138eae1d744c8872310b6214442a8da704d62172064c119040a133409e8213042e21fc1fd8a43019224dc6ba4217842604f410a88b50f32081402c886d1056152c2658b69115a06fc3ab8755067a10044cf896b06761d4c474421395fe0b0c42c420f8ea60b741ff85d8832b074c0ca4207829a26444294205823222d457f8859115604f43cc882b003e1d544f2896b0c2a0b0c0808606840735b430d41ff876e1c546fb41fd80c220ea0fdc603089e0bdc77a8317055507ce2c1847882e307f41e08c5c80c326443528171093211ca003c00700c1015e003805683db001c17241eb800e09ea02ac00700a9079e00387a883cb001c0fd41e1800e35a20eec00708f9076e00384b283a7001c25541c9800e3af20e0c0071a2906f60038d928373001c15341af800e39120d6c0070ca5067e003825c832b001c0ca4193800e33a20b4c00702d105960038164831f001c693418b800e33d20c1c0070f45048e003812282e7001c4624167800e213207ac00701e90546003881a829b001c4444145800e232a0a0c007117904f600388b28273001c4694133800e21da097c0071131049e00388348243001c4314023933e288c47482ed13221b144fe87550ec227944b589970c5a186c65784430c2a11641cf86c90db61b7c337850f004600f4203813b1d420e9413740b78ce602dc4e640978d8e24ec04b80d680cf001c0da8066815b0e84056411f8b3a1d544b5814305ba086428640ff800e1d546da806681fb001c6e340f78a160ffc20a40e188661d5c3aa899f12d62c8c60385d30f0604840e9408b8b3e09a414f4025800e1e8c4318d27036a08045a88a290e8e274c02f8db119fa09840c186b90d2606b4011802519262f540a24037932e25ac1a58433198626fc01b8edd011501fe01181a51926072c13281b70276194403f402b932e25ac1d0834b01c200ac65240e192d603841218cc281c3265c4b583a1069632946618037190e063c045407d843a101403e8baa81b30874202807d187503562f087490ada062c2f740d1843a06fc0798912819f033c006883e819f1c4c058c9210c69025626a8bd88127167c134809181e21d5a044c2df0721020e16f88e6810322141d3887280f30d145924069886621a202ec12f1e11016e384811e807312fc433400f8b3e1d54476875d0e861d5c4bc80d9001e192a01ac0ed19260c7a016c3450b3e1d5c0d98b750d8e25e449980650eaa265c362802d098a05340408225012500b60d9859f0eae2dd44bc893300ca0d143aa899711da1d743a1803508be00b418780d8806b06cc1a280751726244c1fc82110cb100b6253845f08220c3c634402196e6129a007cb2100b5001e2db800f000e2bfc0038858801f171c0038119000e00b4010800f0732071c6ba80c9116a22b4051893f10562e9c455801f09821d745b38723085e3b242f0400f800e22d42cf80070b7a2164007875512d6067c5d48a288043001c01680351aea032401088b4806b003c00385bd116a02444ad8150804324fc4218ba711563a0c4b7400f8b72003c0038118801f003c0108007006322ac00f882a801f001c016800f01fa008443f8983127e21b2010c5bd000e22d43aa896b0381003e45780078b7200b400780c302de00e40038609083600841cc8035013607c416285bd02f200c4217843308ee032c19c8bcb03a900d6010800f000e106c0168609006a301428c84cd1302278c09340358732030c30480cb02be0e6c06f833909aa120409f81410aae27c42c24021801e001c20d8039004214640414031868a042c241822b0006043c01887d50bda0ff40de87790e560612010c00f0b7a05e4003810b083600e430482c500f2008428c89811582177409c813d043d00860078201036a00b4061834502de08ac00380cb086614644c082771682148c01a85ed090e1dec3bc8add0d621b141b281f301ee059c0d3400f8b72003a00ecd3d10b618842f281831b61003e01c80070c1200b4007888b0a3201741ce83a70756008444d8879003a207202ec02d001e222c16283450b7a231c662805d117e108c41b405d801e001c2de88650c1214642668a4513fa1d5c2d0883709960b3443c4021873a0e9c44d8c0510f1007619c84db056a028c2c7856f039e3c4a007c0070c1214641628039004216f4016805d068a02241ce83a7016201a400e84b7012a08ac51487790f0218b406780d106720ad42c7856f0326012400780e081a3083c12a40cf90de36c419c81990b1d00762ce875512d628a400e406980d236bc4488eef11250226044859f096e1d543b0896b0c5a02541158a290a4636ec2c340958aba216a044c089068a16843ab875512f227f4358896b1266258400e822b145202c40da876b17ca))) (q (q (ReplayFast.packedGroup 6 0x60c00580c9022a05341a28060803b0094010810900160324026899107321d5c3bc859d003a017c0228069049901160228451014a354202fcb9d00be1e6c0b2405f93221d5c069859c803b26443bc804d042a15c41578115012a0074787805e803b26443bc86bd036a08544408d3d003a0fec17d8a2909da02fa02fc9910ef201340da823d17e20da438083af07f6325c5d5876d0ee2002402f40258042002c064857102421e3c01280d9012202b42ce83b113ca195c5ce861a8043008403ec0f5021e08640b74075818603d406081d50bed0086005802107ee01d405b8141024204cc0da84bf01b605341a2807d074e33243ab848512f227f41b0836304fa066c0d340db8192249401040b780ea008400580b70191036642d84bf10a102de1fb8bb3016d034e25f81fc816f15c4492809080eb00841fb807502722ecc43240758192045400580b703060504090814d036a0d140c7820100c30184130825f036206d42ce89130eae1d5403a8b7312d6157c30940b7819200841fb800b1766009202fc9910ef208f402f8410812b02bc1d5809480bf1b8432a81b5121a0ebc615816a8043002c02f8021016e22fc10b8138816f02dc023c141025e011c09940b7815a01344c8824d0eae1de42ce80698e8e12fc03440ad90b621544288047815a29b455f402180be008445f813910ca21e44c884bf1b2d008602f800b016e060c0a08121031e04cc0da84bf0b3a1d5c3aa86b112d606bc0238bf1047a034c0108410816f017c0058571016e02440268d7d13221d5c109859c816f085400580c918ba01b40038ae5173a07145d586970d4225ac357873707c60f7c0a9859710b61e3c0b08838800f0ec41b882890166113400380db016d024642d878f10a6214412d809100f902de289854f09f902261d880fa80bf017c0648115001605ec044815f043a04bc0c780eb029902261e980af022a136c19c80b70112048205bc1a902ea085435e80e30456322c289854f1959017e06483b9022a002c02f80b701ab056409c40b7822a01540da8089042a26440d187570b3a167c04a83fb05f6125451a409593221af40da8793101608ac05b40558242214c40383fb0756015202fc0c9022a002c02f88bf0272219444583fb06be2b3a02fc0c90772002c012805f011306d408a84db067205040c7814d04020d140308db104c2066409a8479085e2d340b985130a9e092a030c6bf0d762794335896b0b3a1254514405f8192002c012821513221de402f842f0e8d017e1dc833908f204d45bc89910d7a2e741304025822a048442d8853042a0fec2ae81be80170b0c030802502de017c06080c901aa02240058320811303d40bc89910d4a043c04483b10c6e030a044c657011207dc083405f804a032403080d50016037c08480f502f226443bc86bd036a05bc26680af036e082c06580c307360d0c06c822b19161d1c04a8a28801705e40fa80590186020c0b780f500be002c06040d59582018204ac9cd0d72299a02fc33901ea26443bc86bd02de0f4c1158747139a10bc4a74025858601840648025027221944c8875700be226c76a8a79103a082c445405f804a04e443289910eae018426680c9010606dc43c881d051e20da012c0610192009404a812f0242063c1008b510e8e28a422181b513a6017c6d882610d7219bc06a8151074a2ed42cf40d5825e02bc105813b029a067c0884095804a0324030821501e602540ec859f164e1d5c3aa89e5133e27f44c8896b132e288c314885510a2201c30d844304661cfc0e182d70b2a321c1cf4095842a01640af859f0eae264404a80d481e703cc105804f0b3e1d5c4c882bb01a9082e2f482c9079223cc1ba40f3815e133419c80590576038e06a89910d7a1d5c3bc859f1d0e08ac6d88261145214fc4e9819901c6148c59c8be881ab1e3c429885501aa2172012c0c900c213342b88083036e03cc0a88121004a04cc10081b509962d94489814d00da0b2462e40f38192018426681b705be020c0798b9d01160e640ea80890bd20b2461c820b05760c72079c4cd036e0b7c0418ac10cae0e641d8859f01e61d5c4fe8991140e201a0dbc3bd036d089e02c8320836f0e4c5dc808881e7081c3ab859f04e62b02030c2c300c10356389839d14f22c9c3ab875513ca14244cf89210c46186a04ec2150eae1d743aa8761133e27f4391896b0c5a23a45118bf7195e185422182ed0076166c34a80f301de071404e81b709820352106cd6502cb06ec42241378b3a29e4507406180c222fc09c816f017321944c88757003e20da03ec4bf074e1682030c16500c2026c061817901ea26443bc86bd041a06d4087807d0c6e08ac5148cfd04c2274c2a180b880c305940308137009e167c3ab89fd01fa08762cf8757035326440ba413780c20594064833909b606a40a6812f0242063c53c8201026d06a610a817513221af43ab87790b3e0e640af822b0e8e28a412f842f0a46066417c8a9282eb085466d885b0f1e21544298713073a29e402a89bb164e1d5c3aa876113ca101431a817513fa25ac3168521140e06a430a80b88363130409340618192059403082df029a04840da820116ca06545e5815080c3085406482df06fa059415d81b10b3a087c4c880610d7a1de445b882d1a7a0cf410e41b18eae1d743aa899f13fa081c4c887690e46) (ReplayFast.packedGroup 6 0x167c2e18dc48033006409e40318b8603f200cc0190002014c2b88031038e167c3ab875f0cbe33bc078887e8063006400085c31b861d5c2cf859d07323bac0954019800216fc0298031008e059c0b98141024e06cc24184c10296007c07f875d0eaa0d1439188ed029a00646c14047806200042df8053008e22b442181b3042a22ac24182fb10fd011e01880010b7e014c02388ad1156084c2ce8757133e27f44748b23108606cc4a382fd0c85011e26d8046806300042df80530b8600c40b981410242049c1008483036a130400f80ff12260d14036814d02260cd2018c0010b86370c3ab8030808f0a1c0ff4043897e32a2015c0f50bae1d9c3b7872f02f2041c087809b090614e40f481ef06a60d442af82368033075c14680871401002e21181268003002c00c802b000204e4019816e8003000401580190016010c07a80c3019606445ee4043800200ac00c800b008604bc0a681d301d5010e2b8803b01260e740f2403b907a1104006402f805e03d2000c0010076049426686cc807700ec00084cd1852027c12481e2807b05ec0b7403b801600042a581ec805f05e406085f7018500ae00c82270001007609286cc803728bc42840198002133400580c90056007400d802f03aa00ec0928019008609a40838191007a03d2021c0c90002002c015801d003600ec09284cd003200bc0ea85710b3e1d5c3aa875f13ca25ac32f8cef008e26140214047827203c444540438bca074c078800c807b05bc06080c3036618ea01dc0c90002002c015801d0036133401781d501aa00ec2cf8755024a25ac5a0852301323aea01dc07502f100be19c83b9054a2a0200dc4510e3a0ef409f80a1003603145a08085020a07cc23d402b899a278c2f483b1003a010c2288157072204b42a5892504da00bc0f6810302e100861fb8ac4803b13344f18a188003002c00e800101ea05bc10a85c7000f026c08780f50216000c0f8848311d21dbc3b3872f12d6389c29c84f112062c3c2b6818705aa0f8420880d707c900060058571000e008401d802b009e167c521875707f6017c000888a8077011c09c402b8ae200ac45f87a5113621e410a834b097e0a5c1d08abf037e2c9c3ab875d0eaa1d841ff840113fa1c8c4cb862d126a28cc21a803d0822116401d839f05e21ce43a9821b012d00f610a817f031a086c377402b8ae2085401e879b112221bc126859f14862c9c3aa8401006e00ac3a9403d86aa15c400081d9015e01240354001842a167c5218b270eae1d743aa875f0ec2279402483ff080227f436a896b0cbe18b40008bf10c2a050c08086cb0dc60b74011832f007a21a40e580b50151012610a87570eaa1d844cf89fd12d618b45918a2311d20624481861502860ffc337811b05b90086003800b0192045401081390067226c024888a8043045403c803303060504097819f029a10cc07589bb03d6008411982350532126c20880d713c100ce08a803311222204024c39d008900ce2b8811500660f6c4d08136806721ec3c9882500c2007c64885370045001e00580c9000e114401988bf027208540248879097e16740df875707ee0fec4fe888b076202cc044404980d204e2019c07f00fa002c0198141110235f4022c3fb148500ce03f807d000e042400e800b019200cc0c18133029a12fc1a283a70cb6323c3ab875512f227f44b5806517e218540a1841105ba08440248151077a01140ca4049938a03745104033842616743ab899f07b601240308033003101fe06480070762195c03f879b041a050203fc0c9000e0ec432b807d042606542ce8757133e27f410a8a2307ee3ab41ba407d800e002c064811500fa099c03f407d8192001c00e807d04ce0654092801880fb032408a8007003a002c10a8267024a006404a83fb068a06fc36980a28033029412481de800f002c0648019117e04e410a807d10f212fc2ce81bf0eae0fdc1fd89fd11160ec4003808986ea01b40e4407d8272085400580c900d3045444583fb06be06fa00cc01900160324034879b028221bc416821516d2132c0df89e507ee0fec30d8881000e3592034c019003a002c064821300d216740c18133024e06543ab875d0eaa1d844bc842112d618b430a8903028619bc03e814d074e196c03282dd0422069413289a7027501f604485c703261794111800480d3084c2b880690b3a1d5c3ae87550ebe27f436a896b0cbe2fc403e81d519de03c4412806110ce085430a89030cda30c422c82910abd01f6109859d0eaa25ac3ab89fd133e27942e38215144618540c483f70202186c0038d6c80d302bc044806107f6085452181bf074e1eaa024c867001a12fc56a401981920ee408a84db06720074005807d00fe049400c82cb0542012470c81950192045404a83fb068a01a4369859d0147130440140958f2605da03fc1411102204c1fd83ab148501f6064801d00fe1e6c0a0868100fa211203fc0c9003a01fc03e819480ff032400580af022a0074030834500d21674260878b0e96207c03ec0a3039e012412381e280d30fec52040618f26209410a84c1003e06fc3ab87550ec20ffc4fe896b0c5a1854481807f023d00363c9800d1079017e3cd80f1110100960158bf7041d00863538a78803b01f400e88bf017204e200ec025003a05040108133097e2df2010c01d004a08040da818f0282)) (q (ReplayFast.packedGroup 6 0xb0c0298215000216743ab89e513fa26443b4818910be2194280861b0576348a003c93f0007000c2e1800b000e00040aa80f4804706fc272875707ee01b462e8dc28017001c04d800101f20334011800300a6001c00580cb0696026c000810b0622170c0b4848318bd008e00185c3000e03d40bc84e11762001c07a800101f2026c005800300a6032c0da89910e3e1af410a810f180e23a45118b230a16008c16e89dd0d12187c0b68baf0d65002e000800701ea000c029800b01860f6c3b78743013603e42df830300b6042a005c0070136000407c80f50006014c00585c3089e05e45bd80c10b7e0c0c08581690342120c292876f00de01dc397818480170464003c0030002002c0a28141097223740298007029a0d142df8026808b170c09040278eba1c8c0a080030002076c0de81b9093e03fa00cc88500c60112003c00300a600042e18027000e05040a28121025e237410081b506961d5c72c86c6800f009c00185c3000e0064001821500a612e446e80f7037e1d5c3ae87610802267c4fe89910ed21c8c3168c0703122154011831313ba01ca013c0030002002c0a08145097223743ae8723027a113c1d8838f051a16fc0de400b8006170c003800b0033216c4c887571ba9002e00380030b86000446e8757133e02ec2df8070800f002c001c00302de000407c809b0a5a03d410a80190ef228a40bc85c7000e0b0a00cc0f50002267c4c888e902f2171c1814003800200640018139117e233442784b911fd000e01380190006012c3cd820c8097085429684b911ba039c4f9804b16ce06fc3ab875d046208cc201840513fa1c8c3c685b518861282025c2150972237407389f3037e1d5c3ae87550ec208c44cf872312d618b43c6804b0a1623a2013c019000205f200cc019117e0004466813911ba1d5c4cf88e919da26442e3886480473b4c0e880ef05e1006600080230032060c0a0814503ba053402b8027014e04ba013c001028a27cc111837d004e2fbc0a840278002051446e875512d61d7439187430eae27f44bc89f30466047425c83ab00f6013402780270422072a027c3ab023a0b8c1738c4b04ae0bac12c404d970a01942c985410c5d009e08e8183004e0bc42da873508b22a6c28885fc8033008c0e680010032013c026859d144e0882026c04f0eae1d544f2899f180e01343cd8881112231dc058404d8eae267c60387610c5a1d544b5875d0e4627f44f284b9042a288c474818905da012c0268634809f000445c879f110a337c44a8063137629e43898a430eae1d543b089e5080a27f44b5862d0c6a110c30a80498a420e7c5038a668033008c0248dd50eae1d743aa876113ca267c3a1896b0c5a301c027879b110220b430d821519fa31dc00c81ab098e188c0a489290afd013e3ab899f180e1d84316875512d61d7439189fd039a12e44f98215144623a40c482ed0096188c026cc430a81012600088b90d3200040118885040a1d5c4cf89fd07b6007c5038816804708140008023028205140ee88dd13e612e402b875d031e10bc3918049025e10cc16140498762171c1c7828d0379008e1aa81cd009208540118dd50eae1d743aa8761133e27f4391896b0c5a301c51188e903120bb4025889103f20384154404b842a33f4177852d0972047c025859b03560902011c00111721e7c44a88310d32008c260853716ce10cc04e404b823e166c0688593041215040a74049840a000409183b10092012c02e40038002074c001404b8f5a2b9c089404980022dec21783350092077402b40498f5a0fdc55c857880871d5c00840398002217c4c8802f8eae056a015c5bf112500a60d989910476262a010c19701ee1c8200fc2df1795006e00489310f1900666038c7700960bc2005c0010b8622e442f8831098234aa001c14113e60512000c00118a6002c07a8215000216fc085831100a6026c241800301960d2c334833e800700042df800b021603d410a80030622014c08c8603089e170c00c802b04a20fec02680c280330004029800b003204642e1844f0c0600a401c802e8033000400580f5042a16fc001810b0622014c00c85c31a7605e4083802b132208941fd86a5149a3b8c06140198232002e0008c530042000400c85bf00a6006c097817300ce05041a58483008604cc08a819f0015006e00d8021000216fc02985c3042a011c3ab821f036a167c7438d630906007c17d8824808f267c64b8206803700042e18019004200042df8053042a006c08a80468037045400d40478b3e2c9c3ab875d0eaa267c4fe89910e46265c591862910b621744288855104203643a98297126a2c6c6398435073d006e00d89910eae01aa010c00118a6000401085c30242080403385bf02e6014c0a08483008e05341a28dfa808f000400c86030b86113c08a83b103f60e3c12882aa8043000462980010032180c2e1844f00a600840248251009a011c15c81d4809b0004227811507620b62024c0010c06170c2278053005200e4023c04d00a900e61cc81d50cae045a014c001022a07ea010c0010032180c2e18215089e16fc0298d3b15ca00a42b88021012226443ab859d0b3e09546be848305f600e2010c0210de500a6000844f0c06170c69d8251077a045416c40198002314c00085bf003200a42cf804700a604bc0b981410696120c07f40478052) (q (ReplayFast.packedGroup 6 0x232001c001000e05140058007000a05340008009025e29e43b0862d0eaa23b44b5875713fa05140068167036632245c280030f0608c454c89d1028e0042001c007000a05340008009025e29e43ab89fd001a059c0d98b850eaa23b46448979033e07040a281830006124c09c8053005a00d400740119912000c249878305de27446468410801b001c002814d001204bc00681391d0a0112006c007000a05340008009025e29e43aa896b0eba10843a1875712f2067c0a2818308861e0c177836908b219d409381ab02c60034072801500220bc4076832b0859004653c875512d6110c3b0862d04220602006c003000e0014004812f029a000453c875512d6051417784430f0610443198133002e1344057801c8013001c002814d000205140c18003001616740048757027227f4029893f068a16fc2e1813302e603fc09080e50cb6121c2c98201033618f2005c4c7024d00260038005029a00040a281830b3a1d5c3ae875512f210844b582ef024e06ac004819712060d141cf84590c62058c0058065001a0844178865b07f228b400b400d800216743ab89790012001c002814d0eaa25ac481814505de065c1cf86310006049c0d5875d0842058c00580650cde1d843168265127e34b4099400b874e0eac00b4009800e0b0c00440058016001c00285c30271002e0038001028a000c02c8133098a16743ab89fd01f900160018007000a059c000814500b204cc262859d0eaa25ac2ef8231190a05cc2e3818a800b000400381450006016409984c50b3a1d544b5875d0e861d5c4fe8005025e002c0188138801700040a28009058632dc2e38172800b000c00581390be20c145bd800480170df400081450bbe048c00485c702e6049c0f08a61035615fc217813d03ce0c9c5bd865717a1002600081ac800f00040058009000e00340088013098e00640218053133e0f6c41240199116226c427804114f1004e0008009000e003400882150b3a06fc3ab899f0176008c0068007001205ec01982c280230064063400d800e002400580270042003435e87570ef2167c02882310bca15dc645400d8042001c00480270016267c4fe8a2311d2301c2858573001a00441fd803a801b001c0048027133e002c4fe801b180e167c3aa89e5019e0032008c01b00a208c401f86c306ba166a003c001000e0c1c003801f0026002400582150b3a06fc3ab899f11d202ec008802380a60fec0ae8046802300040258010803f004c00580070046007c009c0090016000c0008885002623340298093127e0202004c0030002016418380250006014c014800900b2002c10a80010b3a06fc07b87570eaa1d84200899f13fa265c31688e9180e02ec00d832305e200ac2df8675069620bc05e8d1d03562d541d081b3021a0994094813b011e32ea012c029004a000c02c800b042a21e4726884e80530024001805900160004424889510e60e8405540258006016400580130042008e262883b0f221a02010c013003f002c2ce80210eae27944cf89fd0176006c15d82028013007c2e180230012000c02c800b042a22d443c884f076213140d981bf1c82244a011c01f001200042e188cc803f000c02c8001060e002c572821500461672008c8cd0f4a21e44278865098a03a2004c00300b2000400482c3060e0042009c5df001600043cf8d6703762122008c5df001600042ce802113ca1e7c6b3861a8013177c0058b9d01160e640088009098a20ec01488508013002c57285df173a08542ce891313ca002430d401180022124014885e8017002c00f80250022004c2e180328027009400f800b042a0004023804280230004005801f004a006410a8021098e0044009878b01c1009600f8003042a000402c8025005e170c43c889b0742012c593402f806e00940018059000200bc4cf89910176266a01bc039004b000c02c800b000200f400f800b0006124c000879f112a21cc1d0859f14861d5c3aa8401133e009401b401f801608540018001003e0124026859d037e1d5c1fd80470b86222a024c0490016000c0008021009b24fc1834049803e002c10a8003000222141fd81bf148612dc49b8080803f000c0008059003e01240178001133e264447480bb1336170c025c5c719d9012600f80398006016400088cd0b8600e200fc00300b2002c000801f007b0c1c010c2150b3a06fc3ab87550ec210044cf89fd12d618b4603818919fa0bbc010401f80060164000830700021e7c2ef81230006016410a859d037e27941fb861b115e088c1d88c5d17de0ac41b8400b8002014c01e800b06da20da005c0010016007c00889e50eaa00f401384c70092209c3c5839d0e2624845698634809300f400f800b1cc6009e10a80010f3e221444a806314f21c4c52187570eaa1d844f2840513fa25ac490862d0c3633f4013403d8016007c02982c30b3a1d5c4cf8049180e08540df88e905da27f40c4899113ca1d5401e820701622152024c001042a06fc2ce8757133e23a417689fd03121d84316875512d627944668885112a018c490861b19fa1014013c6350466012200fc0030002007c18380830471007e2ce8757133e264400f80bb05860aec42e401f842a00042ce875713fa06244f2800b00a6233444288af0c36001c00f8223106221cc092881703be01ec04385a28017000c0008059060e) (ReplayFast.packedGroup 1 0x1800502de170c00180f502f200040038bb102d1001e00180050b7e05ba002c0010006067400185df000a00042e38130800b000c07a80010eb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313934 : (runProg 6 (evenMask 217) (s2313934,get4 s2313934 0) p2313934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h32 h48 h58 h59 h64 h81 h82 h114 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313934 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 (R u26 Z1482 26) 32),Z2339,Z3296⟩,⟨⟨Z460,Z4117,Z460,Z460⟩,(R Z1718 u50 50),Z2487,Z3510⟩,⟨(R u70 Z674 70),(R u7 Z1962 7),Z2755,Z3729⟩,⟨(R u7 Z1118 7),Z2192,(R Z2885 u64 64),Z3886⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4034 u84 84),(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1533 u86 86) u90 90) u96 96),Z2374,Z3325⟩,⟨⟨Z507,Z4135,Z507,Z507⟩,Z1777,(R Z2615 u59 59),Z3570⟩,⟨(R u71 Z717 71),(R u71 Z2002 71),(R Z2803 u86 86),Z3787⟩,⟨Z1170,Z2231,(R (R (R Z3076 u28 28) u58 58) u59 59),Z3933⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4068,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1552,(R Z2406 u48 48),Z3382⟩,⟨⟨Z559,Z4158,Z559,Z559⟩,Z1829,Z2656,Z3617⟩,⟨Z778,Z2063,Z2823,Z3828⟩,⟨(R (R u26 (R Z1290 u18 18) 26) u28 28),Z2258,(R u125 (R u121 Z3143 121) 125),Z3973⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4087,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2432,Z3439⟩,⟨Z633,(R u6 Z1915 6),Z2700,Z3680⟩,⟨(R Z976 u28 28),(R Z2138 u58 58),Z2845,Z3864⟩,⟨(R (R (R Z1372 u83 83) u89 89) u123 123),Z2278,Z3231,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4020,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u26 Z1486 26),Z2356,Z3304⟩,⟨⟨Z477,Z4121,Z477,Z477⟩,(R u114 Z1736 114),(R (R Z2511 u17 17) u50 50),Z3517⟩,⟨Z686,(R u7 Z1971 7),Z2762,Z3742⟩,⟨(R u7 Z1126 7),(R Z2196 u59 59),Z2908,Z3903⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4039 u84 84),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1537 32),Z2379,Z3335⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4139,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R (R Z1794 u67 67) u97 97),(R Z2620 u59 59),Z3577⟩,⟨(R u71 Z726 71),Z2017,Z2809,Z3801⟩,⟨(R u32 Z1178 32),Z2238,Z3097,Z3943⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4073,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1572,Z2411,Z3388⟩,⟨⟨Z578,Z4162,Z578,Z578⟩,Z1849,Z2666,Z3627⟩,⟨Z905,(R u57 Z2074 57),Z2832,Z3835⟩,⟨(R (R u26 (R Z1294 u18 18) 26) u58 58),Z2262,(R u125 (R u121 Z3150 121) 125),Z3980⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4103,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u1 Z1647 1),Z2463,Z3451⟩,⟨(R u6 Z642 6),(R u6 Z1923 6),Z2707,Z3707⟩,⟨Z1019,(R Z2143 u58 58),Z2855,Z3874⟩,⟨(R (R Z1425 u84 84) u90 90),Z2291,(R (R Z3235 u61 61) u64 64),(R Z4000 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4024 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2361,(R Z3314 u96 96)⟩,⟨⟨Z487,Z4126,Z487,Z487⟩,Z1749,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3534⟩,⟨(R u7 Z695 7),(R u7 Z1977 7),(R Z2778 u50 50),Z3753⟩,⟨(R u71 Z1144 71),(R (R Z2219 u105 105) u123 123),(R u57 Z2926 57),Z3915⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4044 u84 84),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1541 32),Z2393,Z3351⟩,⟨⟨Z528,(R Z4144 u48 48),Z528,Z528⟩,Z1800,(R (R (R Z2644 u83 83) u113 113) u123 123),Z3591⟩,⟨(R u71 Z732 71),Z2043,Z2813,Z3811⟩,⟨(R (R (R Z1215 u84 84) u86 86) u96 96),Z2250,(R (R Z3101 u122 122) u123 123),Z3955⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4078,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1581 u96 96),Z2415,Z3413⟩,⟨⟨Z596,Z4166,Z596,Z596⟩,Z1864,(R u114 Z2676 114),Z3652⟩,⟨(R Z921 u17 17),(R u57 Z2081 57),Z2836,Z3841⟩,⟨Z1339,Z2266,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3986⟩⟩,⟨⟨⟨Z425,Z4108,Z425,Z425⟩,(R u1 Z1656 1),Z2471,Z3470⟩,⟨(R u6 Z650 6),(R u70 Z1938 70),(R Z2721 u61 61),Z3713⟩,⟨(R u6 Z1065 6),(R (R Z2164 u105 105) u122 122),Z2859,Z3878⟩,⟨Z1440,(R Z2302 u61 61),(R u125 Z3251 125),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4029,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R u32 Z1497 32),Z2368,Z3320⟩,⟨⟨Z496,Z4130,Z496,Z496⟩,Z1760,Z2601,Z3564⟩,⟨(R u7 Z703 7),(R u71 Z1993 71),(R u114 Z2790 114),Z3763⟩,⟨Z1163,Z2223,Z3052,(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4063,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1546,Z2398,Z3375⟩,⟨⟨(R Z551 u28 28),Z4154,(R Z551 u28 28),(R Z551 u28 28)⟩,Z1824,Z2652,Z3613⟩,⟨(R u32 Z751 32),Z2054,Z2818,Z3824⟩,⟨(R u57 Z1229 57),Z2254,(R u125 (R u121 Z3136 121) 125),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4082 u48 48),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1590 32),Z2425,Z3432⟩,⟨Z609,(R Z1876 u5 5),(R u114 Z2684 114),Z3660⟩,⟨(R (R Z972 u18 18) u28 28),Z2124,Z2840,Z3860⟩,⟨(R (R Z1347 u28 28) u59 59),Z2271,(R (R Z3184 u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨Z434,Z4112,Z434,Z434⟩,Z1695,Z2483,Z3501⟩,⟨(R u70 Z664 70),(R u70 Z1949 70),(R Z2726 u61 61),Z3721⟩,⟨(R Z1079 u18 18),(R (R Z2168 u105 105) u122 122),(R Z2880 u64 64),Z3882⟩,⟨(R Z1453 u61 61),Z2334,(R Z3262 u123 123),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4015 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1483 32),Z2346,Z3298⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z4118,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1730,(R u57 Z2499 57),Z3512⟩,⟨(R u70 Z676 70),(R u7 Z1965 7),Z2756,Z3733⟩,⟨(R u7 Z1120 7),(R Z2193 u59 59),Z2893,Z3895⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4036 u84 84),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1534,Z2376,Z3328⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,Z1778,(R Z2616 u59 59),Z3572⟩,⟨(R u71 Z720 71),(R u71 Z2003 71),Z2806,Z3789⟩,⟨(R u32 Z1172 32),Z2232,(R (R (R Z3078 u28 28) u58 58) u64 64),Z3935⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4069 u48 48),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1553,(R Z2407 u48 48),Z3384⟩,⟨⟨Z567,Z4159,Z567,Z567⟩,Z1830,Z2657,Z3619⟩,⟨(R Z786 u96 96),(R u57 Z2067 57),Z2824,Z3829⟩,⟨(R (R (R u26 (R Z1291 u18 18) 26) u28 28) u58 58),Z2259,(R u125 (R u121 Z3144 121) 125),Z3975⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4088,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2433,Z3441⟩,⟨(R u6 Z635 6),(R u6 Z1918 6),Z2703,Z3689⟩,⟨(R (R Z977 u18 18) u28 28),(R Z2140 u58 58),Z2847,Z3866⟩,⟨(R (R (R Z1374 u83 83) u89 89) u123 123),Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4021,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u26 Z1487 26),Z2357,Z3307⟩,⟨⟨Z478,Z4122,Z478,Z478⟩,(R (R Z1741 u66 66) u97 97),(R u114 Z2579 114),Z3519⟩,⟨(R u7 Z688 7),(R u7 Z1973 7),Z2767,Z3743⟩,⟨(R u7 Z1127 7),Z2203,Z2909,(R Z3905 u84 84)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4040 u48 48) u84 84),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1538 32),Z2380,Z3337⟩,⟨⟨(R (R Z524 u67 67) u73 73),(R Z4141 u48 48),(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R (R Z1795 u67 67) u97 97),(R (R Z2641 u113 113) u123 123),Z3578⟩,⟨(R u71 Z727 71),Z2023,Z2810,Z3803⟩,⟨(R u32 Z1181 32),Z2239,Z3098,(R Z3945 u84 84)⟩⟩,⟨⟨⟨Z315,Z4074,Z315,Z315⟩,Z1575,Z2412,Z3390⟩,⟨⟨Z579,Z4163,Z579,Z579⟩,Z1850,Z2667,Z3632⟩,⟨Z907,(R u57 Z2076 57),Z2833,Z3837⟩,⟨(R (R (R u26 (R Z1295 u18 18) 26) u28 28) u58 58),Z2263,(R u125 Z3155 125),(R Z3981 u84 84)⟩⟩,⟨⟨⟨Z391,Z4104,Z391,Z391⟩,(R u1 Z1649 1),Z2464,Z3456⟩,⟨(R u6 Z644 6),(R u6 Z1924 6),Z2712,Z3708⟩,⟨(R (R Z1025 u5 5) u17 17),Z2154,Z2856,Z3875⟩,⟨(R (R (R Z1427 u84 84) u90 90) u96 96),(R Z2297 u61 61),(R (R Z3236 u59 59) u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 (R u26 Z1493 26) 32),Z2362,Z3317⟩,⟨⟨Z490,Z4127,Z490,Z490⟩,Z1751,Z2594,Z3545⟩,⟨(R u7 Z697 7),(R u7 Z1978 7),(R u114 Z2780 114),Z3754⟩,⟨(R u71 Z1146 71),(R (R Z2220 u105 105) u123 123),(R u57 Z2927 57),Z3917⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4045 u84 84),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1543 32),Z2394,Z3353⟩,⟨⟨Z534,(R Z4145 u48 48),Z534,Z534⟩,Z1812,(R (R Z2645 u83 83) u123 123),Z3593⟩,⟨Z735,Z2045,Z2814,Z3816⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2251,(R (R Z3102 u122 122) u123 123),Z3957⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4079,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1584 u96 96),Z2416,Z3424⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1866,Z2678,Z3653⟩,⟨(R Z924 u17 17),(R u57 Z2083 57),Z2837,Z3854⟩,⟨(R (R Z1344 u28 28) u59 59),Z2267,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3987⟩⟩,⟨⟨⟨(R u26 Z427 26),Z4109,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u1 Z1659 1),Z2473,Z3471⟩,⟨(R u6 Z651 6),(R u70 Z1944 70),(R Z2722 u61 61),Z3716⟩,⟨(R u6 Z1067 6),(R Z2165 u105 105),Z2860,Z3879⟩,⟨(R Z1450 u61 61),(R u125 Z2305 125),(R u125 Z3252 125),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4030,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u26 Z1499 26),Z2369,Z3321⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,Z1763,Z2606,Z3566⟩,⟨(R u7 Z704 7),(R u71 Z1994 71),(R u114 Z2791 114),Z3769⟩,⟨Z1164,Z2225,(R (R (R Z3073 u58 58) u59 59) u64 64),Z3927⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4065,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1547,Z2399,Z3376⟩,⟨⟨(R Z552 u28 28),Z4155,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1825,Z2653,Z3614⟩,⟨(R Z761 u48 48),Z2059,Z2819,Z3825⟩,⟨(R u57 Z1232 57),Z2255,(R u125 (R u121 Z3137 121) 125),Z3967⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4084,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1595 32),Z2429,Z3433⟩,⟨Z610,(R (R Z1900 u69 69) u97 97),(R u114 Z2685 114),Z3663⟩,⟨(R (R Z973 u18 18) u28 28),Z2128,Z2841,Z3861⟩,⟨(R (R Z1369 u83 83) u89 89),Z2273,(R u125 Z3187 125),Z3993⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4113,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1698,Z2484,Z3505⟩,⟨(R u70 Z668 70),(R u70 Z1950 70),(R u125 Z2728 125),Z3722⟩,⟨Z1110,(R Z2169 u122 122),(R Z2881 u64 64),Z3883⟩,⟨(R Z1454 u61 61),Z2335,Z3291,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4017,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u32 Z1484 32),Z2348,Z3301⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z4119,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,(R u114 Z1731 114),(R u57 Z2502 57),Z3514⟩,⟨(R u70 Z677 70),(R u7 Z1967 7),Z2757,Z3735⟩,⟨(R u7 Z1122 7),(R Z2194 u59 59),Z2906,Z3899⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4037 u84 84),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1535 32),Z2377,Z3331⟩,⟨⟨Z519,Z4137,Z519,Z519⟩,Z1780,(R Z2618 u59 59),Z3574⟩,⟨(R u71 Z721 71),(R u71 Z2004 71),Z2807,Z3791⟩,⟨(R u32 Z1174 32),Z2233,Z3095,Z3937⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4071,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1560,Z2409,Z3385⟩,⟨⟨Z575,Z4160,Z575,Z575⟩,Z1836,Z2664,Z3620⟩,⟨(R Z789 u96 96),(R u57 Z2070 57),Z2829,Z3830⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),Z2260,(R u125 (R u121 Z3148 121) 125),Z3977⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4089,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2434,Z3443⟩,⟨(R u6 Z638 6),(R u6 Z1920 6),Z2704,Z3690⟩,⟨Z1008,(R Z2141 u58 58),Z2849,Z3868⟩,⟨Z1411,Z2287,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4022,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u26 Z1488 26),Z2358,(R Z3312 u96 96)⟩,⟨⟨Z481,Z4123,Z481,Z481⟩,Z1746,(R u114 (R u82 Z2580 82) 114),Z3524⟩,⟨(R u7 Z691 7),(R u7 Z1974 7),Z2768,Z3746⟩,⟨(R u7 Z1129 7),Z2214,Z2910,Z3909⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4042 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1539 32),Z2381,Z3339⟩,⟨⟨(R (R Z526 u67 67) u73 73),(R Z4142 u48 48),(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R (R Z1798 u67 67) u97 97),(R (R (R Z2642 u83 83) u113 113) u123 123),Z3579⟩,⟨(R u71 Z729 71),(R Z2033 u48 48),Z2811,Z3805⟩,⟨Z1186,Z2243,(R (R Z3099 u122 122) u123 123),Z3949⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4075,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1578,Z2413,Z3408⟩,⟨⟨Z580,Z4164,Z580,Z580⟩,Z1851,(R u114 Z2674 114),Z3633⟩,⟨Z916,(R u57 Z2078 57),Z2834,Z3839⟩,⟨Z1322,Z2264,Z3158,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z421,(R Z4105 u48 48),Z421,Z421⟩,(R u1 Z1650 1),Z2466,Z3462⟩,⟨(R u6 Z647 6),(R u6 Z1925 6),Z2713,Z3710⟩,⟨(R (R Z1027 u5 5) u17 17),Z2158,Z2857,Z3876⟩,⟨Z1428,(R Z2299 u61 61),(R (R Z3237 u59 59) u61 61),Z4004⟩⟩⟩,⟨⟨⟨⟨Z161,Z4027,Z161,Z161⟩,(R u32 (R u26 Z1494 26) 32),Z2366,Z3318⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,Z1752,Z2595,Z3550⟩,⟨(R u7 Z700 7),Z1979,(R u114 Z2784 114),Z3756⟩,⟨(R u71 Z1156 71),(R Z2221 u123 123),(R u57 Z2928 57),Z3919⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4046 u84 84),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1544 32),Z2395,Z3372⟩,⟨⟨Z538,(R Z4146 u48 48),Z538,Z538⟩,Z1822,(R (R (R Z2646 u83 83) u113 113) u123 123),Z3596⟩,⟨Z739,Z2049,Z2815,Z3817⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2252,(R Z3103 u123 123),Z3959⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4080,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1585 u96 96),Z2418,Z3425⟩,⟨(R Z601 u5 5),Z1869,Z2679,Z3656⟩,⟨Z957,Z2117,Z2838,Z3858⟩,⟨(R (R Z1345 u28 28) u59 59),Z2268,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3988⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4110,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1661,Z2475,Z3472⟩,⟨(R u6 Z653 6),(R u70 Z1946 70),(R Z2724 u61 61),Z3718⟩,⟨(R u6 Z1073 6),(R (R Z2166 u105 105) u122 122),Z2863,Z3880⟩,⟨(R Z1451 u61 61),(R Z2324 u105 105),(R u125 Z3253 125),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 Z255 6),Z4031,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u26 Z1500 26),Z2371,Z3322⟩,⟨⟨Z500,(R Z4132 u48 48),Z500,Z500⟩,Z1769,Z2607,Z3568⟩,⟨(R u7 Z706 7),(R u71 Z1997 71),Z2793,Z3784⟩,⟨Z1167,Z2226,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3929⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4066,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1549,Z2401,Z3378⟩,⟨⟨(R Z553 u28 28),Z4156,(R Z553 u28 28),(R Z553 u28 28)⟩,Z1826,Z2654,Z3615⟩,⟨Z769,Z2060,Z2820,Z3826⟩,⟨(R u57 Z1235 57),Z2256,(R u125 (R u121 Z3138 121) 125),Z3969⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4085,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1601 32),Z2430,Z3436⟩,⟨(R (R Z627 u69 69) u73 73),(R (R Z1901 u69 69) u97 97),(R u114 Z2687 114),Z3670⟩,⟨(R Z974 u18 18),Z2130,Z2843,Z3862⟩,⟨(R (R (R Z1370 u83 83) u89 89) u123 123),Z2276,(R Z3210 u122 122),Z3994⟩⟩,⟨⟨⟨(R u26 Z440 26),Z4114,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1704,Z2485,Z3508⟩,⟨(R u70 Z670 70),(R u70 Z1951 70),(R (R Z2749 u85 85) u113 113),Z3724⟩,⟨(R u7 Z1113 7),Z2170,(R Z2883 u64 64),Z3884⟩,⟨(R (R Z1475 u85 85) u89 89),Z2336,Z3293,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4018,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u32 Z1485 32),(R Z2351 u48 48),Z3302⟩,⟨⟨Z474,Z4120,Z474,Z474⟩,(R u114 Z1733 114),(R u57 Z2505 57),Z3515⟩,⟨(R u70 Z679 70),(R u7 Z1968 7),Z2761,Z3737⟩,⟨(R u7 Z1124 7),(R Z2195 u59 59),Z2907,Z3900⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4038 u84 84),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1536 32),Z2378,Z3333⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4138,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1789,(R Z2619 u59 59),Z3575⟩,⟨(R u71 Z723 71),Z2011,Z2808,Z3792⟩,⟨Z1176,Z2237,Z3096,Z3940⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4072,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1571,Z2410,Z3386⟩,⟨⟨Z577,Z4161,Z577,Z577⟩,Z1847,Z2665,Z3623⟩,⟨Z903,(R u57 Z2072 57),Z2830,Z3833⟩,⟨(R (R (R u26 (R Z1293 u18 18) 26) u28 28) u58 58),Z2261,(R u125 (R u121 Z3149 121) 125),Z3979⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4102,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u1 Z1644 1),Z2462,Z3446⟩,⟨(R u6 Z641 6),(R u6 Z1921 6),Z2706,Z3696⟩,⟨Z1013,(R Z2142 u58 58),Z2850,Z3873⟩,⟨(R (R (R Z1422 u84 84) u90 90) u96 96),Z2289,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z3999 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1490,Z2359,(R Z3313 u96 96)⟩,⟨⟨Z484,(R Z4124 u48 48),Z484,Z484⟩,Z1748,(R u114 (R u82 Z2583 82) 114),Z3531⟩,⟨(R u7 Z694 7),(R u7 Z1976 7),(R Z2776 u50 50),Z3749⟩,⟨(R u7 Z1130 7),(R (R Z2217 u105 105) u123 123),Z2911,Z3911⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R Z4043 u84 84),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u86 86)⟩,(R u32 Z1540 32),Z2382,Z3341⟩,⟨⟨Z527,(R Z4143 u48 48),Z527,Z527⟩,Z1799,(R (R Z2643 u83 83) u113 113),Z3589⟩,⟨(R u71 Z730 71),(R Z2035 u48 48),Z2812,Z3806⟩,⟨(R (R (R Z1210 u84 84) u86 86) u96 96),(R Z2245 u48 48),(R (R Z3100 u122 122) u123 123),Z3951⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4076,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1579,Z2414,Z3410⟩,⟨⟨Z590,Z4165,Z590,Z590⟩,Z1860,(R u114 Z2675 114),Z3645⟩,⟨(R Z919 u17 17),(R u57 Z2080 57),Z2835,Z3840⟩,⟨Z1336,Z2265,Z3178,Z3985⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4107,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u1 Z1653 1),Z2469,Z3469⟩,⟨(R u6 Z648 6),Z1926,Z2719,Z3712⟩,⟨(R u6 Z1060 6),Z2161,Z2858,Z3877⟩,⟨Z1431,(R Z2301 u61 61),(R u125 Z3240 125),Z4005⟩⟩⟩,⟨⟨⟨⟨Z163,Z4028,Z163,Z163⟩,(R u32 Z1496 32),Z2367,Z3319⟩,⟨⟨Z495,Z4129,Z495,Z495⟩,Z1754,Z2598,Z3563⟩,⟨(R u7 Z701 7),(R u71 Z1991 71),(R u114 Z2785 114),Z3757⟩,⟨(R (R Z1158 u83 83) u85 85),(R (R Z2222 u105 105) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3921⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4047 u84 84),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1545,Z2396,Z3373⟩,⟨⟨Z540,Z4153,Z540,Z540⟩,Z1823,Z2647,Z3611⟩,⟨(R u32 Z745 32),Z2051,Z2817,Z3823⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2253,(R u125 (R u121 Z3132 121) 125),Z3961⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4081,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1589 32),Z2420,Z3427⟩,⟨(R Z602 u5 5),(R Z1875 u5 5),Z2681,Z3658⟩,⟨Z958,Z2121,Z2839,Z3859⟩,⟨(R (R Z1346 u28 28) u59 59),Z2269,(R (R Z3183 u58 58) u61 61),Z3991⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4111,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1693,Z2482,Z3475⟩,⟨Z656,(R u70 Z1947 70),(R Z2725 u61 61),Z3719⟩,⟨(R u6 Z1077 6),(R (R Z2167 u105 105) u122 122),Z2866,Z3881⟩,⟨(R Z1452 u61 61),Z2329,Z3257,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u6 Z256 6),(R Z4033 u84 84),(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R (R Z1528 u86 86) u90 90) u96 96),Z2372,Z3323⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,Z1772,Z2610,Z3569⟩,⟨Z709,(R u71 Z2000 71),(R u114 Z2796 114),Z3786⟩,⟨(R u32 Z1168 32),Z2227,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3931⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4067,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1550,(R Z2404 u48 48),Z3380⟩,⟨⟨Z554,Z4157,Z554,Z554⟩,Z1827,Z2655,Z3616⟩,⟨Z772,Z2061,Z2821,Z3827⟩,⟨(R u26 Z1275 26),Z2257,(R u125 (R u121 Z3142 121) 125),Z3971⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4086,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2431,Z3437⟩,⟨(R (R Z628 u69 69) u73 73),(R u6 Z1912 6),Z2690,Z3675⟩,⟨(R (R Z975 u18 18) u28 28),Z2135,Z2844,Z3863⟩,⟨(R (R Z1371 u89 89) u123 123),Z2277,Z3211,Z3995⟩⟩,⟨⟨⟨Z443,(R Z4115 u48 48),Z443,Z443⟩,(R Z1716 u50 50),Z2486,Z3509⟩,⟨(R u70 Z673 70),Z1958,Z2753,Z3727⟩,⟨(R u7 Z1116 7),(R Z2191 u59 59),(R Z2884 u64 64),Z3885⟩,⟨Z1481,Z2337,Z3295,Z4013⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313934 ok2313934)
