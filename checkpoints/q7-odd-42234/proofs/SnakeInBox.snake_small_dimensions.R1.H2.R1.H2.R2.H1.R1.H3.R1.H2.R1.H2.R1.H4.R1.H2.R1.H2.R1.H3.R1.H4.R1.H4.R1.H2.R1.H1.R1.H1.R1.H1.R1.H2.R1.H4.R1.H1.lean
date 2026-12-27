import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 508967238280806448) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 123155503644696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372719) (lf 5973286937)) (node (node (lf 401425) (lf 140754603065534) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 5167947843) (lf 69825364451415)) (node (node (lf 3246879176145877762056) (lf 3227941) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 132504104607913) (lf 1663051) (lf 59930162274341)) (node (node (lf 4228112411) (lf 13422362629) (lf 4228112411) (lf 4228112411)) (lf 2287666513556575436826) (lf 101553901283135817486237712) (lf 9150666052579048063144))) (node (node (node (lf 172037) (lf 8892402629997261095088) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 136350717116456) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 67626341212251)) (node (node (lf 10403094675) (lf 141303419248833) (lf 10403094675) (lf 10403094675)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 3277119) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930791) (lf 5167996997) (lf 495453140528414758)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 680003) (lf 16175177957))) (node (node (node (lf 1122313) (lf 1876149) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 102266795671606) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171377) (lf 122060489179290)) (node (node (lf 30238247673875) (lf 3227913) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 53332690051105)) (node (node (lf 120409073901723) (lf 3178845) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 15906480325) (lf 66528037642343)) (node (node (lf 123708011454617) (lf 15301927012) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 52232641470535) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 2089087) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 125356808634426) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (lf 62126769446959) (lf 119311039013063) (lf 123709890961569)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 16040730831) (lf 136904835916005)) (node (node (lf 11476983971) (lf 13422362641) (lf 11476983971) (lf 11476983971)) (lf 69823350956087) (lf 122060220711062) (lf 17114718439)))) (node (node (node (node (lf 1204357) (lf 132507192074449) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 16912678936) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 66526963769369)) (node (node (lf 1450129) (lf 140203706269886) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 69825364418639)) (node (node (lf 88520954929289) (lf 3309863) (lf 88520954929289) (lf 88520954929289)) (lf 3959873587) (lf 120410416455883) (lf 486445941139210276)) (node (node (lf 6375858207) (lf 15033475168) (lf 6375858207) (lf 6375858207)) (lf 4501275802401721630746) (lf 132505178595529) (lf 16040960171))) (node (node (node (lf 1220741) (lf 1007715) (lf 1220741) (lf 1220741)) (node (lf 100617059360931) (lf 12483723322) (lf 100617059360931) (lf 100617059360931)) (lf 292768064666533920) (lf 3468402267056396386330)) (node (node (lf 1677893651) (lf 9482770504547611443392) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 16913219674) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 50031738724379) (lf 3195205) (lf 50031738724379) (lf 50031738724379)) (lf 30239992635415) (lf 7315529805) (lf 131407143297191)) (node (node (lf 35736342732825) (lf 1474695) (lf 35736342732825) (lf 35736342732825)) (lf 1423171021246398492) (lf 5839151123) (lf 16980484325))) (node (node (node (lf 79791760605864921497911300) (lf 8523833403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3837174991453258285064) (lf 119858981978166) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 47832447000599) (lf 3244301) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 436900847076180000)) (node (node (lf 981886983952629915) (lf 3277151) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558569) (lf 5436465227) (lf 66527500754985)) (node (node (lf 8265006124671624741008) (lf 16644104312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7084401006900703232156) (lf 423386749323591750) (lf 13503521126143398363182))) (node (node (node (lf 647199) (lf 69826438225983) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 16912957498) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 1135030266232406172)) (node (node (lf 118209782145171) (lf 3227927) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446953) (lf 119310502125705) (lf 9445746397716005191840)) (node (node (lf 10805813397) (lf 1089543) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 14966972615) (lf 132506789404841)) (node (node (lf 55528357404707) (lf 15435874321) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148511) (lf 8120901719) (lf 17114718383)))) (node (node (node (node (lf 1335431) (lf 132507057856689) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 102265856147496) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 119311441666201)) (node (node (lf 1812111379) (lf 141304359002305) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 123159664394326) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 105785658228184424395685918)) (node (node (lf 119307817394325) (lf 3211569) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 14698520779) (lf 1892455)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 132506252353741) (lf 15973843114))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 6715398561535624495238) (lf 14631207002) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421881) (lf 122610379350219)) (node (node (lf 86321931657363) (lf 3195139) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 140202699579551)) (node (node (lf 10404368998033204142098) (lf 3227975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 252231819058266134) (lf 14027432139) (lf 127558852591782)) (node (node (lf 87045020344130017658339344) (lf 12483354682) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 5570600981) (lf 16980484269))) (node (node (node (lf 7379454313395251101828) (lf 17249050845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 131953610063926) (lf 128104447402149) (lf 128104447402149)) (lf 141300197630113) (lf 6510321693)) (node (node (lf 47832447049751) (lf 3162383) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 16913465464) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 123710025212113)) (node (node (lf 6241361947) (lf 3195245) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 5302214727) (lf 62129454227497)) (node (node (lf 3422855203) (lf 10200743953) (lf 3422855203) (lf 3422855203)) (lf 9298023808193998979228) (lf 122610110881943) (lf 17114734831))) (node (node (node (lf 1433735) (lf 572024230268092478) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 123158187999296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 3615931174303144902723) (lf 69825498701915)) (node (node (lf 7896026205551489900678) (lf 3195163) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 97318524526761) (lf 128106595131529) (lf 6913040483)) (node (node (lf 14832345237) (lf 1474565) (lf 14832345237) (lf 14832345237)) (lf 9150449853405433594008) (lf 1712209) (lf 136905372803301)) (node (node (lf 95119098552483) (lf 2064529) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 53332287348761) (lf 1974385)))) (node (node (node (node (lf 1597603) (lf 141303419314385) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 123156577386536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 1117015867454570648)) (node (node (lf 5570224147) (lf 141304358772929) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3227955) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685058197) (lf 14698504387) (lf 61029808365607)) (node (node (lf 12819095703) (lf 2064389) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 8855446076609906966672) (lf 1941613))) (node (node (node (lf 1122439) (lf 2040037) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 16107602032) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 122060556427466)) (node (node (lf 702645114753925252) (lf 3293443) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 14027432133) (lf 62129454243941)) (node (node (lf 123708011454623) (lf 14362001415) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 48384015106068) (lf 1957999))) (node (node (node (lf 630829) (lf 16980484317) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 105565599039546) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (lf 16040583343) (lf 3837319128084159954952) (lf 123710025113761)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 7449862223) (lf 66528037642313)) (node (node (lf 3422904355) (lf 12214255633) (lf 3422904355) (lf 3422904355)) (lf 35738356244511) (lf 999917878962077846) (lf 132507192058063))) (node (node (node (lf 1695919) (lf 141304358887615) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 136352327729216) (lf 11745468587) (lf 11745468587)) (lf 111063963566275) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3244321) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607919) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 2214846487) (lf 12482723845) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 62127843418185) (lf 136905372803273)) (node (node (lf 99517413531813) (lf 102264782405656) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405495) (lf 6510288969) (lf 62129856716849))))) (node (node (node (node (node (lf 548883) (lf 508967238012370992) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 125354526933016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372703) (lf 8120901657)) (node (node (lf 663569) (lf 140754602934462) (lf 663569) (lf 663569)) (node (lf 11745452195) (lf 125357748158536) (lf 11745452195) (lf 11745452195)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 88520954929301) (lf 3309861) (lf 88520954929301) (lf 88520954929301)) (lf 7084346957107568115856) (lf 1486230763086635074) (lf 486445941139456068)) (node (node (lf 6375596059) (lf 13422862408) (lf 6375596059) (lf 6375596059)) (lf 4501284810151336230954) (lf 101553901350691461298487312) (lf 9150634525732254580904))) (node (node (node (lf 303109) (lf 9445818464107209818288) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 16912810024) (lf 100617059377319) (lf 100617059377319)) (lf 35738356228145) (lf 52233044189211)) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 126458467762266) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 140202833862815)) (node (node (lf 1269787) (lf 3309887) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 7315497035) (lf 468430992672604198)) (node (node (lf 35736342749209) (lf 10201653272) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026781) (lf 679955) (lf 16980517101))) (node (node (node (lf 40134926082057) (lf 138555109966004) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 105565330604086) (lf 31338833158153) (lf 31338833158153)) (lf 106115557171361) (lf 1810525)) (node (node (lf 47830433718291) (lf 3293449) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 120409073868947) (lf 3195229) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 15906611405) (lf 62129454243913)) (node (node (lf 7084274890716363292816) (lf 15436144742) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 52232641470487) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 69827243663455) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 126456320278586) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 1135030266232520908)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (lf 35737416605737) (lf 128107132035271) (lf 123709890896033)) (node (node (lf 10537361557) (lf 3277179) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 13893198023) (lf 128108608659657)) (node (node (lf 93469629776035) (lf 15033171985) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956079) (lf 1777753) (lf 16040911055)))) (node (node (node (node (lf 1335429) (lf 132507192074417) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 66526426767385)) (node (node (lf 1712273) (lf 141304359002361) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 16913072200) (lf 1417261) (lf 1417261)) (lf 6778593349) (lf 69825364418591)) (node (node (lf 119307817394327) (lf 3195179) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 13893214411) (lf 15906709733)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 4501284809600976371738) (lf 132506252353743) (lf 15906463915))) (node (node (node (lf 1351813) (lf 1007699) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 12886376512) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666468384) (lf 4501428942933745877018)) (node (node (lf 1946329107) (lf 9482761497348356702400) (lf 1946329107) (lf 1946329107)) (node (lf 12685025453) (lf 139652607492186) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 50031738740763) (lf 3342661) (lf 50031738740763) (lf 50031738740763)) (lf 34638307581975) (lf 6241755205) (lf 130857454854342)) (node (node (lf 53328528777241) (lf 12214255623) (lf 53328528777241) (lf 53328528777241)) (lf 1423172670715166748) (lf 6107586627) (lf 15906676941))) (node (node (node (lf 110512261243017) (lf 8255135803) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174995301750325256) (lf 123157516910646) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728417) (lf 6241869901)) (node (node (lf 30238650327059) (lf 3260685) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 7896134315035445444742) (lf 436900847076114464)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 5436465223) (lf 57731273269289)) (node (node (lf 1335331) (lf 2064391) (lf 1335331) (lf 1335331)) (lf 9298023808194401697964) (lf 423386749323591702) (lf 13503584177088541343790))) (node (node (node (lf 647215) (lf 69827176546398) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 139650460008506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 1826911)) (node (node (lf 118209782210711) (lf 3277079) (lf 118209782210711) (lf 118209782210711)) (lf 91880723694654925561987088) (lf 128106595147913) (lf 9445746397716005126304)) (node (node (lf 12684894365) (lf 1089553) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 16040714439) (lf 136904835915977)) (node (node (lf 55528357437477) (lf 16107044881) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 5973401625) (lf 140203773452495)))) (node (node (node (node (lf 1597575) (lf 141303419347153) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 105564391079976) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 123709622395033)) (node (node (lf 3422724115) (lf 141304358969569) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 125358687682646) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 119307280490633) (lf 3260721) (lf 119307280490633) (lf 119307280490633)) (lf 11289668611578869858322) (lf 120410416439491) (lf 61029942616103)) (node (node (lf 10671579287) (lf 16107217008) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 132506252353737) (lf 130857723052202))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 15033860192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421873) (lf 122610379350171)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 9371954918371161194702)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913847318) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 87046200935750735069642768) (lf 12885426183) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472891) (lf 6241689621) (lf 139104396091597))) (node (node (node (lf 368645) (lf 17249050813) (lf 368645) (lf 368645)) (node (lf 101716705222823) (lf 136351656640566) (lf 101716705222823) (lf 101716705222823)) (lf 7121298999747529801888) (lf 12839366271999406604316)) (node (node (lf 84022336846697872777953286) (lf 3211535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 3837319128084159971396) (lf 123710025212065)) (node (node (lf 2214830101) (lf 3342701) (lf 2214830101) (lf 2214830101)) (lf 35737953443865) (lf 7449731147) (lf 66527500738633)) (node (node (lf 2886000675) (lf 10201735192) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 119311441649815) (lf 16175194319))) (node (node (node (lf 1695879) (lf 69826371108926) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 7896026205551422750854) (lf 3244315) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783085) (lf 128107668971721) (lf 6778806339)) (node (node (lf 14832607389) (lf 1474693) (lf 14832607389) (lf 14832607389)) (lf 9150418326558640242840) (lf 53331750412361) (lf 132506789388489)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672799) (lf 66526426882121) (lf 62129856946257)))) (node (node (node (node (lf 873787397950718084) (lf 141303419314353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 125355600674856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751483038) (lf 1117012018962432152)) (node (node (lf 3422773267) (lf 141304224686305) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 16913186902) (lf 4094009381) (lf 4094009381)) (lf 1026930679425286276) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12148056213) (lf 981897982156300482) (lf 56631493189671)) (node (node (lf 14966579351) (lf 2064517) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 8855446076609906933904) (lf 62129722662989))) (node (node (node (lf 1237127) (lf 2039989) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 16644472952) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 122060556427418)) (node (node (lf 810733704834072708) (lf 3326211) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 9371954918370892693662)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 14832771277) (lf 66527500755045)) (node (node (lf 106113677893785) (lf 14362402902) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 50583038361620) (lf 69826572574823))) (node (node (node (lf 9887797121271134814212) (lf 16980484285) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 109963645616186) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933327044768) (lf 139103053766861)) (node (node (lf 100615582834835) (lf 3326223) (lf 100615582834835) (lf 100615582834835)) (lf 8781505959783715651750) (lf 119310502125765) (lf 141302345490593)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 106115288719541) (lf 14027448523) (lf 66528037642281)) (node (node (lf 6644129827) (lf 12215001142) (lf 6644129827) (lf 6644129827)) (lf 69823350956091) (lf 122060287959190) (lf 132507192058031))) (node (node (node (lf 927837191354318982) (lf 141304358756543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 16913006656) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 69825498701903)) (node (node (lf 18143619751945) (lf 3277089) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766697) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 4228128799) (lf 12483338298) (lf 4228128799) (lf 4228128799)) (lf 34638710399027) (lf 62128917192781) (lf 132506789159081)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 8120967257) (lf 62129722499121))))) (node (node (node (node (node (lf 548899) (lf 508966138500743216) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 66526963769417)) (node (node (lf 1187977) (lf 1153061708313116862) (lf 1187977) (lf 1187977)) (node (lf 12550791339) (lf 126457259802696) (lf 12550791339) (lf 12550791339)) (lf 6778560579) (lf 69825364451407)) (node (node (lf 84122774184073) (lf 3211559) (lf 84122774184073) (lf 84122774184073)) (lf 8855234388183685070992) (lf 1486237360290627659) (lf 486445941139456036)) (node (node (lf 4228112407) (lf 14362001413) (lf 4228112407) (lf 4228112407)) (lf 4501284810151336230938) (lf 114912858317001) (lf 9150666052578913616040))) (node (node (node (lf 565253) (lf 9445818464106941382832) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (lf 35738356162593) (lf 52232909905947)) (node (node (lf 84672462880915) (lf 9482770506747171700928) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992683) (lf 131956025983066) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 122610245099727)) (node (node (lf 32437539397651) (lf 3350935) (lf 32437539397651) (lf 32437539397651)) (lf 34638307680295) (lf 5436448837) (lf 495453140528185382)) (node (node (lf 53328528793625) (lf 11275395112) (lf 53328528793625) (lf 53328528793625)) (lf 1423172670715281452) (lf 6107619411) (lf 16175177933))) (node (node (node (lf 79790579942186610048679940) (lf 2039929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 109963377180726) (lf 57727649128457) (lf 57727649128457)) (lf 141300197728441) (lf 6510321755)) (node (node (lf 30238650343447) (lf 3178765) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 8707854109071898132676) (lf 62129454243881)) (node (node (lf 8264866511433774596240) (lf 16107233392) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 47834326425623) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 69827243663423) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 131953878499386) (lf 128104984289417) (lf 128104984289417)) (lf 5570601027) (lf 1135030266232520860)) (node (node (lf 100615985488019) (lf 3326229) (lf 100615985488019) (lf 100615985488019)) (lf 62125695672361) (lf 114912455614601) (lf 9445746397716005191888)) (node (node (lf 12684861595) (lf 3309947) (lf 12684861595) (lf 12684861595)) (lf 101717107875993) (lf 14966972619) (lf 128108608659625)) (node (node (lf 1351717) (lf 15033573472) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 6510288983) (lf 16040911023)))) (node (node (node (node (lf 1597573) (lf 141303419347177) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 12080971816) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 123709622509769)) (node (node (lf 1204243) (lf 141304359002353) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 139651399532616) (lf 3288703019) (lf 3288703019)) (lf 6778626117) (lf 105784551419033653416149022)) (node (node (lf 101715094462601) (lf 3309867) (lf 101715094462601) (lf 101715094462601)) (lf 3691405331) (lf 120410282221763) (lf 15638241477)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 123709085556937) (lf 16040681643))) (node (node (node (lf 1613957) (lf 1007667) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 13423247432) (lf 127005875298467) (lf 127005875298467)) (lf 292768064398032928) (lf 4501419935184131276826)) (node (node (lf 1946361877) (lf 3162371) (lf 1946361877) (lf 1946361877)) (node (lf 15906250925) (lf 125359358771296) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 50031738707987) (lf 3162439) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913945638) (lf 7315497029) (lf 130857454854310)) (node (node (lf 53330676293661) (lf 12214919222) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 6107586579) (lf 15906676909))) (node (node (node (lf 6198790635083801870468) (lf 1702429936633724986) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3837174995301750308872) (lf 125356540198966) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197695665) (lf 6241869853)) (node (node (lf 47830836371475) (lf 3293453) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040468655) (lf 16913399920) (lf 16040468655) (lf 16040468655)) (lf 8486430125394151096454) (lf 436900846807679008)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (lf 66524816023607) (lf 6376005711) (lf 66528037642341)) (node (node (lf 2617548835) (lf 2064519) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697948) (lf 396364601467912214) (lf 13503584176538181550126))) (node (node (node (lf 9961593105864873607174) (lf 69827176546366) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 109964048269376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 53332690034775)) (node (node (lf 6715326495144419672198) (lf 3326231) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 91882494582086001678942224) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 16040845519) (lf 136904835915945)) (node (node (lf 10773096719422698307588) (lf 16643981329) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216705583) (lf 53332287348809) (lf 140203773452463)))) (node (node (node (node (lf 1335443) (lf 141303419347121) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 109962437656616) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 136903761928345)) (node (node (lf 1812127763) (lf 141304358904033) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 125907840344261) (lf 123710025195727)) (node (node (lf 119309428007061) (lf 3309873) (lf 119309428007061) (lf 119309428007061)) (lf 12685090997) (lf 13893198019) (lf 57731273252903)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 104466222637226) (lf 8265082710607389065360) (lf 15839346858))) (node (node (node (lf 319495) (lf 67076786634802) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 15302295652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691421857) (lf 121510733373595)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 16913268832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 8265145767599913156766)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (lf 279253416822489110) (lf 14832738507) (lf 130857387475110)) (node (node (lf 106113677910169) (lf 12886007872) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 50583441129540) (lf 139104396091565))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 97318121824393) (lf 16912924726) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 84023517438318590189256710) (lf 3244303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 17047715966) (lf 12819226791) (lf 12819226791)) (lf 3837319124235667931144) (lf 141302345490649)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 66524816023593) (lf 6375989319) (lf 66527500738601)) (node (node (lf 3422871587) (lf 1474577) (lf 3422871587) (lf 3422871587)) (lf 35738356244535) (lf 122609976533143) (lf 16175194287))) (node (node (node (lf 1433759) (lf 572024230268092478) (lf 1433759) (lf 1433759)) (node (lf 1342097980676988962) (lf 126456722931776) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (lf 106114751783081) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 8117414157133615939732) (lf 12214255621) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405433495704) (lf 62128917192783) (lf 132506789388457)) (node (node (lf 99517413499043) (lf 12080840728) (lf 99517413499043) (lf 99517413499043)) (lf 96111964126363120197550110) (lf 48934106505241) (lf 62129856946225)))) (node (node (node (node (lf 1089541) (lf 9445818464107210014928) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 126455112319016) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588483047582) (lf 1117015867454455960)) (node (node (lf 3025491222364862709779) (lf 141304224686273) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 1026932878448541828) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 3277117) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 1679437) (lf 61029808136231)) (node (node (lf 14966841503) (lf 17046683653) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 712787) (lf 62129722662957))) (node (node (node (lf 1368199) (lf 2072805) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 2064564) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744817) (lf 999920078253801626)) (node (node (lf 810733705035423876) (lf 3350935) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 118211393167559) (lf 1843297)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 15906513101) (lf 57731273498697)) (node (node (lf 123705863938201) (lf 15033171975) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 50583441014804) (lf 62129856897103))) (node (node (node (lf 1417361) (lf 16980353213) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 117660227125306) (lf 128104984289445) (lf 128104984289445)) (lf 9445602263833815416992) (lf 139103053766813)) (node (node (lf 118207768879251) (lf 3178773) (lf 118207768879251) (lf 118207768879251)) (lf 1450033) (lf 128106595147973) (lf 123709890961617)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 14027448519) (lf 62129453998121)) (node (node (lf 11208532131) (lf 12482723857) (lf 11208532131) (lf 11208532131)) (lf 35738356211759) (lf 118761685827734) (lf 140203907735759))) (node (node (node (lf 139273) (lf 140203773386943) (lf 139273) (lf 139273)) (node (lf 11611234467) (lf 139650862661696) (lf 11611234467) (lf 11611234467)) (lf 4899512387) (lf 69825498701855)) (node (node (lf 3246879176145877778452) (lf 3178789) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132503030833321) (lf 8560262142083443769480) (lf 57731139264581)) (node (node (lf 6375612447) (lf 12885426181) (lf 6375612447) (lf 6375612447)) (lf 33539064487963) (lf 62128917192777) (lf 136904835670185)) (node (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 6510288921) (lf 508967238281003088))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 141303419363561) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239321546787) (lf 136349643374616) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 53332287234073)) (node (node (lf 1319057) (lf 1153061708313116862) (lf 1319057) (lf 1319057)) (node (lf 12550758563) (lf 131954818023496) (lf 12550758563) (lf 12550758563)) (lf 5167980613) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3227943) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320592) (lf 113813212455107) (lf 468429893160960036)) (node (node (lf 6375596055) (lf 14362386518) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336165402) (lf 123709085573321) (lf 16040960203))) (node (node (node (lf 1122437) (lf 9445818463007429755056) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 12215287862) (lf 127005875314855) (lf 127005875314855)) (lf 292768064666533936) (lf 4501428942933745877066)) (node (node (lf 1220629) (lf 9482770506747171569856) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 136354072559706) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 50029725442067) (lf 3178821) (lf 50029725442067) (lf 50029725442067)) (lf 34638307680279) (lf 6241787981) (lf 131407277777095)) (node (node (lf 53330676293663) (lf 1474567) (lf 53330676293663) (lf 53330676293663)) (lf 1423172670715281436) (lf 5839151171) (lf 16175177901))) (node (node (node (lf 79791760533807327459983364) (lf 8523833435) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750325284) (lf 117659958689846) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557105825) (lf 53332555817037)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 16913317990) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 436900847076180048)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 1695823) (lf 66527500755017)) (node (node (lf 8265006124671624773776) (lf 16643981319) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 52232641372183) (lf 69826438291503))) (node (node (node (lf 385055) (lf 69827243532351) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 136351925076026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 1135028616763637916)) (node (node (lf 118208171532435) (lf 3162391) (lf 118208171532435) (lf 118208171532435)) (lf 62126769446957) (lf 128107668906183) (lf 8302034753247350751392)) (node (node (lf 14832345243) (lf 1105925) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 16040714443) (lf 132506789404873)) (node (node (lf 55528088969251) (lf 15301640209) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148527) (lf 5973401673) (lf 17114718415)))) (node (node (node (node (lf 1204359) (lf 132507057856721) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 100066832859176) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 123709622509721)) (node (node (lf 1543675923) (lf 141304359002337) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 119861129461846) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 105785658228184424664121374)) (node (node (lf 88520954912905) (lf 3178801) (lf 88520954912905) (lf 88520954912905)) (lf 3959840803) (lf 13758980291) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 132505178579145) (lf 15973843146))) (node (node (node (lf 1105927) (lf 811091) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 14362771542) (lf 127005875364007) (lf 127005875364007)) (lf 292766964886405152) (lf 4501428942383386017818)) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253966913945622) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 53330676293657) (lf 12482723847) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 6241804357) (lf 16980484301))) (node (node (node (lf 7379382255801213173892) (lf 17249050861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 126456051843126) (lf 97318121824421) (lf 97318121824421)) (lf 141300197695649) (lf 6510321741)) (node (node (lf 47832446984211) (lf 3326221) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 8486466157489704943750) (lf 436899747296051232)) (node (node (lf 4093878299) (lf 3178861) (lf 4093878299) (lf 4093878299)) (lf 66524279136297) (lf 7449747535) (lf 62129454227529)) (node (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 423386749323493398) (lf 16175194343))) (node (node (node (lf 1302663) (lf 69827176415294) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 117660629778496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644392003) (lf 53332690034767)) (node (node (lf 7895918115861830975622) (lf 3162395) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 91882494649641645356941328) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 12684861589) (lf 11275378728) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594024) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 10773348923200854310916) (lf 2064401) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 69823216705567) (lf 66526963769431) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597587) (lf 132507057660081) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 117659019165736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 1117015867454570696)) (node (node (lf 3422740499) (lf 141304358904001) (lf 3422740499) (lf 3422740499)) (node (lf 4094042157) (lf 131955757547606) (lf 4094042157) (lf 4094042157)) (lf 918844288368394372) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3195187) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 14698537163) (lf 61029808365639)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 104466222637210) (lf 8855378520966094717072) (lf 15973564586))) (node (node (node (lf 581639) (lf 2072825) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 15436513382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 3260675) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 9371954918371161194654)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 15906480331) (lf 1908841)) (node (node (lf 123705863954585) (lf 13422878792) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 50583441129492) (lf 9298240007367613317292))) (node (node (node (lf 630813) (lf 141304224522429) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 139650191573046) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 84023517546408279781031942) (lf 3260687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 3837319128084159971336) (lf 141302345490641)) (node (node (lf 6241394717) (lf 3309935) (lf 6241394717) (lf 6241394717)) (lf 66524816023577) (lf 7449731143) (lf 57731139051561)) (node (node (lf 6644097059) (lf 1474705) (lf 6644097059) (lf 6644097059)) (lf 35738356244527) (lf 122060287959238) (lf 140203907735783))) (node (node (node (lf 1695903) (lf 141304358887647) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 131954281152576) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 3178785) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849705) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 1302559) (lf 12214902838) (lf 1302559) (lf 1302559)) (lf 9150449853405299277976) (lf 53331750395977) (lf 128108474212521)) (node (node (lf 125906229436579) (lf 100065759117336) (lf 125906229436579) (lf 125906229436579)) (lf 96114251522628260181950494) (lf 66526426882073) (lf 62129856913457)))) (node (node (node (node (lf 73733) (lf 9445818464107210014896) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 131952670539816) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 1794139)) (node (node (lf 10134659219) (lf 141304224555201) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 123159932829786) (lf 7315365933) (lf 7315365933)) (lf 1026932878649892996) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3309885) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 5436448843) (lf 495453140528414790)) (node (node (lf 8191210140627843104918) (lf 17046741118) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 745555) (lf 1639371844329504812))) (node (node (node (lf 1630343) (lf 2072757) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 17047126142) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744801) (lf 120960977551514)) (node (node (lf 1237015) (lf 3178761) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 16913301604) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 3342673) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 14832738501) (lf 57731273498665)) (node (node (lf 123708011454621) (lf 15033491552) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 1761367) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 1153060608667254972) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 139103322218701)) (node (node (lf 100615985504407) (lf 3195157) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622121) (lf 110514274869385) (lf 141302345474265)) (node (node (lf 3394471143134332141588) (lf 3195259) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101717107974297) (lf 14966989007) (lf 66527500509225)) (node (node (lf 11476967587) (lf 12885426193) (lf 11476967587) (lf 11476967587)) (lf 35738356211743) (lf 999917878962077846) (lf 140203907735727))) (node (node (node (lf 270353) (lf 140754603065566) (lf 270353) (lf 270353)) (node (lf 12550774955) (lf 117661166649416) (lf 12550774955) (lf 12550774955)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 3246879176145877778440) (lf 3195173) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 132504104607917) (lf 8560262142083443753096) (lf 59930162520133)) (node (node (lf 2080595991) (lf 12885991488) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 101553310987325458780586000) (lf 9150666052579048063176)) (node (node (lf 8412490009117514285188) (lf 117657945423896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 8120901705) (lf 508967238281003056))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c330806499d319143388c6299cf19d436684458a96172221bc445086e0cf2672c5e518a5338e39d872299c3100c06f833e98571bc46154cdf861233761ea832c976700f45d94cdb8fbe10444404cd98bf2167c62a4cd7882e1ac44414cd5939201ea669c1990bc123464ae88d099a319b42e44ccf869a0cba666c88910fe0ffc4554ccb80da034c46b895511d533263ce82e71009331e2078344998b08143914cc385d22012660c7390e0532fe174842c997b128465dc0bf0bc132e61e98458996f122c2694c69802e131c07685e093e331a44f84cb58f721e42659c36d08a532c6197882d10d932be25085d6995b22343eb887e9957211c4354bc98e722f2263bc5ed18ed32a6110872c994f12ac652c57d09a5328e23d85b499430f6c4364c9f86561c9264ec32f16760cb246ac8d500d9326e3e88884993312ac2e64c978fc221fa64ac88d16e5324e23485029923224460b4c8f850e0e72646c6410f1a0e72645c7d1115532262d28c5a990f20ac2e54c8590521c8a641c40f11012c763788b1c99031fbc3c74c7f8afa18143634c5189423142631c60918c531f63cc870296ab2d540364c7b8bfa318a63cc5f918ef15f43634c758f46209a639c7b90f1d31c6071811e98df054c3644c6d89421722635c59d185d31a641f89d698cf0ba41254c65894213da631c1af0d9131863f0888098bf17a462ec59d0b95316e06485ca98b302fc2e54c5785d21ffa62ac48b0b69314e2ce85b498a31ee438f4c4f8b3a16da626c22d0e692da62458b6898970c241974c498afa2012623c35b08b93116244870298870324620c3d5065d30fe1888834963b083c39148b192c222c2459c8b3090a2c72469c8d300d930f625085cc98770a6c14a842e987315f43fe4c37840a1c8261ac76f0e5530ce1138344918b231402d4c318ea630aa457c3d3072922b645788ac985f12ac2e44c2d880a116a615c48b0e0530a603687c911b2252c4ab43cd88ea14cc24e43cb879a017c1e54c2786c23096113826e96df0f1c5b74c2386c20cf2610c1bf0cc21ba25fcc4c917f1307e29f849c983b190431c85e1014619740a24c1b8bb613842f04c19831a066422c4b1b8cba2c6a443c4070fbe221a60bc405110530561b681c1023d304e30986ec982312fc3954c0f8f9e1caa606c7670e59302e180845498132614603cbf5169930164238be2980708741364c01897a17725ffc21f06812ff634d8bfb897a177a5fcc7d90e552fde102873497eb17a45c44bf38cda1b225f8c4a10e692fbe102832c97db0fac5cc4beb857a10b25f4c20506812f9e33b8be297cb1eec4354be387c221ba5f0c2e90499248603683f511ae25544904bdf89561c7a5eec2730f212eb62a68bac96eb0d9c5ba4bdb92e220fc4cc48db929a22f603688bd11b52f6621687f90d992f5e2be86cc97ab050c3204bd38f8a21aa5e8c67b10e52f3e26085dc8f671ecc4134ba78f662e9a5e6c40516f12f2e378883497931eec5e3c6f10e3d2f162558bc38de21c8a5e0c6f10f761ce43904bbf87f20cfa5dec2270e592eee207839697731f1c4364bb78d5e1fac43f4bb589821caa5b6c22716d92ece16a807a9763128438f4baf8cf61b345d6c54f10d52eae30685da97531a4c2ed4ba78f6a01925d2c69d11052e8e26085de97430c241964b9f833a1074168839a91df25744774b9d833a10725cdc86f0ab221b2478c96111e12e6633b886e972f0cfc2228396972b0f4c4374b938b92155c4354b918f8221aa5c7c30108b50ee61dc8396971300940108b88971b1a845c5c7e710fd2e262ce85b8970f1a945c2c5170c812e0e1d98396970319ac4354b7f844e0d025bec3ff15f92dee338886e96f30d6c19f4b778d5217825bac30108b92dce3e8887e96e314643204b6f878a01925b6c35d06812dae4c58b63131d2da62be84d896cf1eec4364b638de22d8a5b2c82f0b712d8e01280230e0d2d8635385e096bf12a438f490792b6241a5aec7cf0e592d6e33785750c8a1b1a5a6cb4d13292d6625785c90ab21c7a5abc4c10e612d5646a893192b624c25a9c5a50cfe12bc2e44b51804a00842cf85b8969f2264306869d0dd92d3641d89709697122c3834b498de21c125a1c56b16852d1e1438796968b1f3c3cb4b4385b201ea5a0c20f0e412cfe3ee8b3d911a21fa59dc0d1019e2bd259cc0a70b6d2cde20986b111112cd61cb8b33833a18ea598c1430c752cbe1fe8396965b12143814b2b81920cba594c20f06592c9e2a1878e964b178c2eb8ad696472ba455a4b21911a2c7e3e88880963b22c40034b1b8cb6019258cc41107392c5e1de8b02962b1e443cb82b30a6e0192589c6110bb92c4616a81e2961f222c44148d391a62c3602d88c79166231a456c8ad000d2c2e28c87949613001c02d88ad12ba2312583c74d0e092c16468895d12752c0e3d887af00c92c0628b8aff8d5618e257ec3ad072d2bee1f5886c95f313042eb4513896e144c23c4af790a2220a57ac213042a2bce003806d116225844694af191a601b2577c4750f1d2bb61b2811e95d7038c2ee4ae9907e28ca573ca370e8228e2572cae51522181453f4ae58bde17cc5404ae3944e2b861a68a2a95bf2b7455e8ac50e722b2a56ecadd15721d0455d4add8e761d345614adb952617bc5564ad795ae2b662fd85e915212b5e54c85e51565) (ReplayFast.packedGroup 6 0x28ac1aa8a0c9aef28341a78a269aeb21244da4a9f9aea35dc54f8681152135de3388677151d35d655b8a9d0cda2aaa6b7c6af0d62004a694c55f0ad213f267ac2871a0133c62bd857511a533ae6758a0f06b227da675c351069e27ca5c1c4750c7d2c761ac8043049928960c881c4939f0b4c16b81e2845708ac39a49cd850e353c3c849c99a9e1e3a4e2c0790aca1e5c4bf828893871d9c39549c18ad2159423c40f1833603c24ddc569099d26d64dd89b4937f0f6c1f58a42937721bc4d88cf4936f065c0a249b594b22f8c52049b187d621ba4d6cac1144a2b2458e8a56935315b43f786b780ea1aea359c6b700ee1aca4d2c807101a1e3a4d1c9a3134a18143058a00934b2a0430489fc93472acc5038607151102163a8875b15790146042805080bb0054167828900ba003a4d0c0e9067d267e18182ad13370a843c84997946628bc2f78a3a932701840a24991807e00f439a498d8de2083c2e2c8350e46171419849898f1e25fc3db498787aa0d2421349838a3211e24bfc78f054e1e5a4bdc1af06a610ba4bbc30907aa0d24594496f83d62d224b6c5e718d525ae39d8b628037264c00d4969930e26a24b3c97f134925964bb89a292c7266c4d049619312259a4afc99712c925764cf896292b7260c4b0495592e6257a4a8c96d12b9252e4c8895a928726344aa492592de25422cbc97b129502261fc8b82807325ac4a14027804e00e2017c969005d007600e8924805700ac2cb407b858e0222028c02700a10136013804c809f009c027404780fa011a022c07d0089012603e8048808f00c4023404580620112024c0310091004e009807a8023004403d400f801e01ea00dc9c5003526a64dd801a934b26d400d49a3935a006a4d0c9cd0035259e4df801a92cb272400d4963939e006a4b0c9b70035257e4d4801a92bb268c00d495b9386006a4aac9c1003525464d2801a929726c400d49439342006a038c071003501be037801a807f00fc00d403d807a006a01cc039003500be017801a924b259c00d407380e6006a01dc03b0035016e492805a800f249400348ed924a23b2472c92511c901b64a5806c9173252c45c48c39296230a465c955119522ee4aa88ba916f255445b491392aa244a467c95b119d22d64ad88b49203256c48048e992b623a2470c95b11c123064ad88c091b3258446c431392c20c4a49ac96112a124664b08942922f258449a490b92c2242a47fc96111fd237e4b088de91cf2574473484d92c6213246cc95f1099235e4b2884c8627245c18948cf92320c4a036c8d900d9232e46b806c80b7233c02d48c99192016a45dc8cb00b5001e45d8006917322e400348b7916e001a45ac8b5000d338e2f98cf098571cf46154b3b80662cea57ac03515e931a60098c6899c31bc46714bed90922fb25cbc40f172d308601f8cea983f0d8c6704887912e221a2cdc89f1841035601980d485db020417642ef81020bba0d8c07f036106ce03f81b28b33212457d42eb81020baa0f7c02303dd07b601181ec81af00cc06b40d38066034a10cc0350431085e01a8216843700d410d44b1806e12c225ac037096912ce01b84b2891f0094247457f810615fa023c01f008d011600f80448b07020c2c1458181061602024c01f009102be01080ae8b2f0a8c6944089811235ba016c02d183d022e045859a899f00fc26744cb807e132a266c03f0999126e016849a80a300e4028459581161652182c08b0b3102e60458596805300a405c40bb805202ea181c0890609070e0448302810f021c0e141c9810e0722026c0390099013e01c804e838b021c0e24b43807e2d0a076c03b01d903be01d80ee81e300ec0784231807a08c2079c03b01e5125e0168496817b00a405e430781120c1a0e3c087038d08d601e8234846f00f411b4233807a08ca24ec02d093912660168498893f00b424f42038056080a0ffc02b03fd080601582009a1f021c68743cd805a0f3261ecc3d0e6535ce2fb8c5a9ae320c418581ed0e0935be15083069adb05cc3348d6b80c60f426b4c04b023d359e2c284f69acb132439a4d638dd61b940e0861a9ac306ec22e4d5f97de1cb26aec5170c71356e28b87e30f1d356602584fc9aaf012c0904d5582c2115a6a9c197072d35462c886ea9a9f1e943d380649a9b09fc1ca48d191a201b26a5c697110534162558d049a931a844424d478e3a0cb26a2c2c505860cb26a1c3f31a8319f443748cd80b6252c4664d3f8d0234f62d285c89a7720bc3814d39903e14f44124d378d26175a69ac4c1186922c645880069a6702fc698c4a10bbd244614282da918f0bac02d88c7122134be378871f106a11ac2584d2d850a0e52695c83318b524a64b089289a53077c1014d278096045a692c1e10729348e25f87e30e5534863358d1f8fc2222268ec7b91111346e10283309a33084c37c8720960b1604582806c995719c46554d17850e0e5268ac53d09ed344e33585d69a231a9c4444d0f831605840e24d059a0a1c7a686c7ff03ca0b741334d0b8986175a684c7a10f46210a683c51508f1341641785cc9a0722842c98824990f321c4354d01873a0e540b28b1499ff1e643c8492d92ba24b267ec227067933ee3a88c5699f30c241f5838499ef2bec4368cf587b6290a679c22d068933c625585ce99df0fcc676c68b10dd33ae2068b428cc3)) (q (ReplayFast.packedGroup 6 0x2640694e1d811e16a42e545738ae61b3270dc5a9012a172a70cc1d70435385e47a81309c2b06c46734cb584e632d26fdc20517812e4e3448b929bef155c2e44de38d122f4a240c67b1bc5090e468848115e104ae0958a3f147a090c41b8a3a8b5f28e43dd8a368a9302b40804243909228f44ea89a712e228cc50685fb0b5e15243aa886d10de2e642ac866b0cfa28bc1218a2b1af20eac0f381eb0b620b7c161842d17421b0c51386fd116706bc4fa46fd9c22038c51685e10916128426945b18bf623445788dc91c1216dc2da848d090a231405588b0875727544d389711bde2bc403689571bee0eac4fa81af08520e8c1d08de7015216c445943ab9c2228b2121c849141a16bc3aa8b99145e21bc33585fb0756079c0f586fd06b235dc12189f501c617842ed84a10c2228b424584d48dfb21243aa8b99145e21bc33e886d0ab21ee44ea89a712e21bf44fa86cb0f8e1f0c15e82c3146e28e41258043145a24163b38bb48dfb21245cc8a2f10da275c4b986fd056e1f1c1618a371742289c1b180e3183e37ec1a046fd90922e64517886f0cfa19ac43685590bf627544d3897115e237247088a2d091638242da43ab8842212450685af0eaa2e64517886f0cd617ec4eb89730c3e0a4c1a383591aee27d40718905183e17842ed8341080218446fc8a2d146e1bc45a5429390921d545cc8a2f10de19f4335886d0ab21ee42fd89d5134e25c46f78af100da0eac4ab8df7145a38444fa829306120cb410782051c1a28da149c7551bde19f42ac85fb109237cc14985b70ca21bf2708c6110bb602fc0718c4b144d0eae2d888d115e201b448d88b312120c44047809101560cbc1d583848b5f17ec51e884913aa269c4b883d307de0fac1f683db144e28ac41e8a35120a27d470883590b5e384e0f381eb0d9538464eb89730cf62eb443586c70f721f043218a390f461e3c2888b6f10bd1b2e2fd88d115e237243658e090b6d1b2e05680a90903231424088b08b5f28f41ed8a2b107a28d43aa83eb144e0fb41f783d30bf621244ea89a712e2187c365890513ea3844697886b0f7216bc2db85b90ca2122c51686fd17a61f042ab8a37147217243b38bb5145d1bf6578806d1bce22cc484895706221bf22d7c849105e167438382930b5e378a697c3ed07d60fbc2fd884913aa269c4b8866b0cf619dc4348af1117a28bc49982930b6e16e445986c109160c4407e8a2d1a5e02fc51b838989821782149c8d511d22bc4478882f1066168c38280d701fa06ac6f3813105260e22708c7550bf621244ea89a712e202a42d888b315e219ec5d78bad17a621ac07b80fb146e1ee42ab85cb0492135c5178e0f840a28b4706c4c10e6922ce70588350e0e0c3c4594e0b8dea1bcc458490586c6382c19f46cb8eaa0f6c51583eb144e0fb41f783d30bf6212451e89d5134e25c41cf837b1c1a27d46f9886b120a383c2db88350c861944378885f0f4628e43e0806d0d9624244ab86fc9c1f20bc3828707053e16bc36486c702aa2eb46f34905815a02a42d888350dea1bcc45888ad120a246c1d5ce0f075537ce3aa85fb0cf619dc4688af100da235448d890911d2383c1d58dc902aa05646f985b69c1f0a5c14f82470e0a2d2437a821a9c1b0d8c22a82dd048e08141a18e0b817e038c6fe8a2e9c1316842d188b09c0f234457888d5116a23146e484809c0b07841444deb90920cb4437886d1a86081c33d8dea9c07011c1244ca38c86328a700c59d153929f653e83d514ad37fe0718bce9bfb19dc62e4dfb9bf208b42f086a51b592f3e3088bce9bf308b42648dac9bef1d5c2458b4b1be21c243788dc90f3a1f226fac48b0b711bf62dc88350dea1bc437e821b0f920b941234df38b46035c07e4df189161d5c2da882f169537be15e82c3048d37b623388349bd722dc45a88f511aa04c415f838a9bd3217c31d8de5873e37926f3c8d115e223146e4848d0b7912062d084810b69379609183849b270cbc6a28d9301a9378e5d686c69bc3122c3844ddf8f7629d26eec27d0f21376e0d384289bb3064422c4dad8026003c01e46cb95e201b458689570f921e6c2bd8709100a14ac16e8dad0d95375e021824a9bab010c26c4aab8f3615ec3fe412b955628fc5198971134e275451e8a31106e28ec0958549907a28d2095c5fb0c8a167c338862b10de04ac1f6837f0a91374e2458a2c9ba31ee45c04dcf8df22bca6e6c4c10ece303a6e5c2dd10053726328864f161916c641785b10e0d371e3dd85989b8b12845e44dc38b42168c4564daf8c9e36ba6e0c757169536fe2be86070d8d36f62d688b49b770f6c4374db98f3e016c4a94db781c6176a6dac5ab106936ce106820915e536c63238daf8aee1b1a6d6c1a108b136ae17484269b530d8c6d3c0e3067d3696126824b039a086a6d1c92d124d3686174897a9b3f0fac1974d9d98b629426cdc3ef07da234a28fc51f0a0536660968b089b2f00dc1f6886b0aae2d54259492b810601fc3664007891e001c4954d819b0204ba6cac6f10dea3632555c84910962aaa6c9c8e911a936460d88d8f917623ea6c6c0370aa212cc00389329b17193c6c4c48d0b69361e5188d858cda28ba6bfc6f31afd360e37985029b0323c457845498c8a20d42db862b0c4e1bcc37a86c7012215245794d7f8dea2bca6bec9170a0535ee2cf85ca9af3) (q (ReplayFast.packedGroup 6 0x3c1616787909e07183c2ed4f01920e086277fc2d908392c661428b189dfb1a8477dc89510fd3be634484a70b913bde4378b9b0d193bd6142839c9de70fcc197818710dd3bc6048812e9ddf0fcc062832e9ddb19c4423886f0c560f4c09183969dd722ec48e4c0b913a302a4b9c963107e2552006c6370f2d002e06885ca801325cc006800b001220fc4b14c8d82823232774c44904cd3b9e1d983949dcb0eb41ca4ee3859a0c0a770c84907de35025e8c7c117a13b7e2f48c4e9dbb10b40aa84269db7223c43f4ed98a4a149c6294ed79daa10a40ab8153189d3b560ae8159189d3b4e30885da9da31f0433d886a9d9f0b846a287fe97231a245c84e7383821ba437586131ce53b36111840106853b2e1f88d4510d93b2614287909d8f0f841964ca190923282762c8350dfe16d2761c19d032e0e62760c6a1167d3afe0d081169d7b370c75dc8fd03d93ae637986f511593ade17482469d6b1bcc37a8b08990b083c642498785d2261a759c59d1d6317ac62d4eaf8d023012756c7a30f1d3aae246848516113aa62b2863e9d4f065420c4ea58fd222023d6c7ad0f560192751c20f0dee0cc406788b49d4312b42578af29d3f11cc2674e9d82ce0e6a74dc397054a0e7274cc2e90eb6200a74bc191010d2796207839492c32794008800f12c13a5631d864102e614d40324e93832603b2748c5551d1f062457845a7865e0b0419844a38b4e128c2e64e8d8eee012c27d4e8b8022004c01d460b8d0a2f4a2fac60b0bea2a624f0c08300fa13644f04e898b221bba743c59f0c553a1617f88229d07070422b4e638d26398a740c7a310bd39fe25985cc9cfb1d3450d4e7b817e317a73cc2ab060532d61c18cb510d939de2f48e489ceb0b842134e738ab602e2733c4dd08e6126246dce6715e11a3646d868c9ce311dc2b184ca9cdf1a7c34d8dac9cdb029c2dc4e6b810602044014e6990920fb437e4487890e134a733ce0b1069399628d89889cc7166c32b8e2d0c7606e40a280a31751397e01b80330b99392e45f80469c5b195c34986e89c5315fc712c05b127d38663178627025a04a43258b089c27232c57889490d1a167c5868e11890e37ce32585b49bd7183c6db40998be602626d4c60d15f1365e5158d2f87b6393a58ec5ed09561f2638f882f0b911bf63e1886c87570af4161824a848b25643e440d7947a20dc06b41db86a604ae0d7842c81af28f451f884913aa269c4b88a33141a04ac51d85fb01ae1d7c0ed8a2b1af20f6c6dd8b9b10da2e6433e8a2f048a27d437e83ab144d08f611e84d48dfb17ec6cb43ab8cd6038c2f084a1107a28d424583ab0dfa13543618241085909161ed81af1c4a10b41d183a105be2bc46e48b0d0aee1b3a0edca3b1466283442489d5134e25c4210889d1472076c33586710cfa19ec33b8a31145e09144fa8b1d10da36a43dd8d77146e038c69784c90bc136a63dc89f5145e17ec42489d5134e25c472385171a5e289c6cbc309065e364c2d1808f012a38b42db4d2f86c6369c2018e28963b0f4c1f58da9144d0916519857d14761d7c26885fb01ea010c30e8caf09ad076e2be875f0bf621246d78c7910de21ac3288e4b0f82366c1728b1d053a201206bca3b146628f42fd8a0d147e04ac51680d7068e35e46bb834f06b222744fa8a391a5e27d442489d5134e21bc43583d307de0fb43dd87c111aa369c4748a2f18ba026406980031b2d035e5168a3b146628f42fd8a0d147e04ac06b89f503b60fac1ed8a271456227451c875b048a34be3358677145e0a4e3088db6848b0f6c51589f507d6289c1b183ed07de0f4c42489d5134e25c4506886b0f761f0441e8e2b11aa28d46d388e9120e28bc70c859d013237242da84611b2d076e424886f173219ac7088a2e81af28ec51985fb147e21244ea89a712e228340958293115228ac3f883db19d206bc712886f173621b45cc842d07460e8433e82df0d962bc445e88d50002001418788f11266256447481311bd612c41c580d703b6074c07f87c9048a1c8a149ca3d10922834210889d14721d6c72f883d146a0a4c2cc8aab10da34bc172879d0ffd34be33d89d5134e38ac1f686710cfa25c43658b0d03ce02b46f98d2e852719c433d867d13aa269c4b888690f86384c1494e618df208243904e5f941a1d6c2fd884913aa269c4b889b110de21ac1f783ed0f761f0457888d5120e20f451a8e190d9637240f386f50d8e1fcc3824e1985ca1e740f582471c321c12725c84910de21ac36683ef07da1f040ab8e4a9c4b0f6c7124e5d8b3e189a72dc8c1119139662bd852d0ff9395e2518e4c9cab023c06a4e538576092a71cce39036539462ce8c6c9c9f21244374e4d8b4e1722678c08319e1392e4958e3b0d9939262ce85c888db11b4259447d88fa12d2723c78f10aa18e2722c091071538f671e86389c8715ec3634e418c9239026c7c6c90d8e05e40d8857b1b1d31de2f6857d18ee055c3664e41825218aa71fc04309a938f60cb863e9c7706c471cc8cb11f538de11787349c6b08a419e4e338e562ae2718c20f174138be3b18bb49c5b0e2c1c28291057e37245784e2b87de0fb45784d9f8612367a714c40113ad389e29885949c4b06bc21449d793ae003c009801112a9388e0bf80950261388600889249c3f00444af428f839e0a3c13a45cf91ce034a04cc5cf0b92) (ReplayFast.packedGroup 6 0x413e357904d897a175a825c4ad193941264f880110026003c4b15047899e411627d84fd0a721272821c199168541060258270a07f012c137503d85ae36b27f2c0eb0bb536b64f88dac9f6b27c43588d6f0022003c4ed803d00760d1270cc84b1c31263639f898c9d530c24754466586963f92331c66300c2199270cc59f1c31363e4958d8e9f3720c47cd4f7780463dda7afc74916813a8601b8ea09b6700d46d944938a0e124a71dc07f1c7535d61bc8d7499ef212467b4e418bd63d7a6d7c84b1c8136562fc8dae92df1cfc4b74d8d88d23632237c46f1b2927162b689c49d1f1f6c7da408381063a3a305c8470c153a4601b8e90936321244d84cf9909233e2766c3611d9938161678e049ff3158c7fc4f8783be3e1a749c0a31d2540ee2b28796929727c4008800f0026252a4b3c9f10022003c00989669823304481c40ef814603ba81cc9f1001e004c0088990976727c45d94dad802236b281bcad51bfa2a6a81ac309066140ce1ad8405067940c61f58ba0892f11d424b502f881e0cf2816c0e306be0d02815c67b17a50a5e14d8297048d09066f0824109b140a62f78f40a04f077c0ff4eeb9dd60ea25d8cbb109ed40960f290238b7a029c18e5021850e1e4280fc21f0679312e1ea8c4aa03b37242da501b8c6e0e5a80cc7d1112e405e1ff8880a02b20ac2db4d3b9a7616d2809c019093940462028fea9fef1bd47fb500f9f821f32806c405184530363eb8c0ca01702fc5bf500987a621b2803c1e50f321c12802c299053e10ba801c52f0a521b3a176c29705d915ce33d8572a0031bc43904dfd8bca37f27ffc1dd03fd3ff63ce88c49ff709c413781dd040530163388c049ff311dc2664ff7839a1c127fac5a50d0230ba7f9c86f1fe306142e54fef869a0cca74ac2e11d293fb65f885cc929b1f3c412468f917a25343474feb86c233f26fbc5591bed3fa6420878097c31d74021835317c137466e888229fcf15342ac87fc9fcb0f845954fe38a3218e27f0c83f13ad3f7e3a98b4a9fbb0a746dc4fdb8532109a12cc34504b20cfa7ecc143073538960a98e250b013f5e49e85809fab050c31f4d259a4a08c27e9c5e91e753be677c87c1105621aa7e8c121023e027c0794e9f89fa3a7c27f47ab80da242410b44938f56124c3c7856b08f13f3e1fc8fcf02c62bf27e7c84100be0fe41ad831d067a0e541cb81e102c207fc12784529f9b0c0440f4fa18eca3e827e5c3c71605380e4168331019e0324196818510521c842558d451d4223440f388bf1c053f264158fc78bfe3152790c3411e420cfa7e2c2870f293f0e1da83b700c93f0645e89589f7f19dc43585c90aae12ca588c78705622c446804fbd88223eee3f4888885770aec37e4dbd8a8605cc03245ab8b5636f27dcc161028d3ede3ec869b0add360618788348303211c33885fb195616d4246848b1d0e21bc24086c703020b1458241518c5e189c0c081511b013ed63b48fb3844a1cb27d8c4bb0e613ebe20488829f5b22447d5c7ed1f53101c44049db93b60044007801312c93e9e44e8301104d3e9636084289f4729ec5348cdd14a93e863b487b696cb17fc5b24f9f8b2622843774f9d804a008c3844f9b9e360c2c45a4ea987d6166419687b917ed274e754863a92a3274c0088013001e25427ccc57b0c9e3dfa7cbc1ad0ca21b227cac84b10693a5617388d29c9b1184726400980123a52737c0091cdd3a2e0048e8a8f5b00243d64df9801237e26d6c0091b59273600489cc99eb002467a4071801201c24e4c009139101be004806e8077002401d4073801201ca01ec009007900fe004803e932300244c8466180121982680c0091a01353e0048d4e974f00245d34b6f80122dba58dc009163501960048064962b002458a4b0380122c0a58bc009162d3e4e423868110d53e46299851a9f1f0aac1834f8d85ba09aa7c5c16502893e2615287949f0f0a8c1444f8582da0712747c54d1d1d3e0e0e982189f031a2c1f288729eff19dc3634f7b8a0a11c27bcc6f11eee3dd47bc8f7a9efb17342aa85ca9eeb2d244b78f749ef736cc578824705322c327bcc20d1bde1c827bbc1eb1eeb079c5844f7386c20fe467e4f7186c20d0a7b7c7a310393b263f28ec89edb08147ae4f6b911a220278cc0431baa3c6426a40ef832603ba7b4c76917793d9e2558f658b4a33427b1c4cd0bc13d8605f83449ebf031c3418c5c9df71a5c77d4f5d85c607ac12345238a4614127adc48b1c7d129602184a49eb3167c41a4f57835202b40af4f5581d60d127a9c2890f213d4622b84531036228a7a6c5a51e9911fe23f86f30e0d3d3e2b884f89e9b1a042e54f4b975a160a252c4a509a93d2605f80fc9e8f0f944694f45908e1a044374f43911a220a7a0c5a50cda172a79fc5170fa61e3a79ec59d10693cee2ce85cc9e7318e479bc56d0f1d3cd63f386ab11113cce0bd817d10dd3cc63f087349e5f0cec2f04f2d85960c1a782c23305ae3c12795c40f1e53222440388829e4f0d8c0718bbe9e4b038c3078ba89e47103c4444f2185aa08ca78fc897080a220278ec2c10572109a78dc30d0b4620d278cc54b0b053c5e367854d0b012d962458b6518613c5605f820506653c4e2dd8603015d3c4624285b49e1f15f44014f0d852a109a399c2250e653c2e0d684289e131da43964e5b9cb60112783c5550e3d)))) (q (q (ReplayFast.packedGroup 6 0x1a844cb8a330aca15a42a3807910fa19ac1e989d512e2269c3cb878f12fe1e64736908b0e6a1cdc385820503c2381451a840f07fe289c1188a2b15c208e43b4876f066628e451680d1189231dc6d882e71de139b64f88d8510e2159443e878f0f3225fc3cb86af145e1aac51885a5210628ec3508997146601e433589d5134e28dc7368a27081e10145148f871c0a28ac4258a3d107a1e8c581904b146a2b7c03d814b10620c4432290510b6a1c146318a2d091a12147bb89f5141a0d940258266a12b31641a04e6d9b0a21c42b2887d0f1e1abc51786ab146216948418a3b0d42265c2a3866b07a639b457083ff14520c244258a3d209728dc41e8ec5979628d2736ca370b4a420c4ea8971134e172c2e48a3d019e0344256883d0f462bd464e8a3514722b7c800830b0f7e3a82438ca3d1b0a06744eb82d110fa1e5c3c885370f3242c4513841114520c248418a3b0da62b845d983d313aa25c44d3883d146a42544388e6d0e6a28dc37888350e06212c2428a310d4e1a5c517899716b23272736c66b094211dc28d86a70d2e28bc4cb85c89b0b39b43698e6d2162289c51e9083147628ac5708d8510fe3b144468a389b0b420c51d8d85146e28f441e8a350e7639b48588a270de20f4c4ea8971134e1ee416c871f13ae12840cc8413216a17845148a2f061216745ac904a9cdb28f43f3887f109e1e3c2b189f100f201dc85990b9063e106451e8b3f0fce21fc4478a331cda2144429884f107a28d43c78791160241841e6850b0a2a0e4c13f8287146201944aa86450b3e16d42db848b014e28b40ba80a50392042408584f6a173420c51d8d85146e28f459f8a390fce21fc4478a3300f239b4428884f216628ac2a3883d146a1bc439d89d512e2269c513840f14521e3c5808501146219142cf884b0c4e16d441a862d0ce61234242830f062204a445688b1118a2bc43ce82e70f7e1ffa85ac5e30bd2175c51750b3947a22445c54d85947a361451588910812101c43f87eb13ad36163f08d84a163105c20a89d69b0b28f46568a391b0a3b12851c84b1eb13b168418a3b147a21fc4478a330bf62144427883d146a1d341e989d512e2269c3c787910a0209cc16889d702ee065420984170c7628a45138a310612212c1a686450b3e20d476283830c4e1bd476783a11fce16c26c2ca3d107a28d403c87eb10fe213c4478a331cda1e3c3c88d5b0ac628c439587350c8a167c0f085b5091628b43b78231081e28a43c78d5b0a02158c51887350c8a167c425833b0c4e17846c2509f841e084c0f644898af212242694ef1918a232446889011ae23b3a740c1c10dd939b651990831476178c30489970c0a176c4fa85d7145a038425e89d69bd318b431381831de121d63ee887e90e3420c51d87370e76422c51b46e18ef6209a369c409080e275a218c4310dc23a044f886610da6205e17f845c8dc310c440b885f0dc2195c4238a30902f27c45d38859037e1bac40b845c8dc327c4218885f0cae198451882ff08ba42cc22a86e10dc60f4c85b87b91686175c517868110e910c64f8883d146a420c51d8e6d146e1cec1d9885d10b62dbc5148591086206e421a84470886208c3dc88711bd2427c5134de9909220f451a86f106120fac41a8de9214921c63dc88490cd615b481e833d144e0fac438443193e20ecc514884916de164442d885d107a28d48418a3b1cda28dc39d86eb0dde19ac2f190b110461ee42b690b50862400443a90b9040a428a85ac45b21660b644eb50b193e22dbc2c8885d0dde1bac1d98a2910b620f451a9083146e1bc417c8301088242ec517859d216a426c4eb856d0aca42c42a284ef0f0542d68548a269cdb1f3c73650b393e206e422e845b10ba2dbc0ce8d50a1470d148514e6d8f46420c51d90b30ece28b42ff883d146a122c85a90b70ed20144411885f05f2111c22086eb0dde42e485d8a2f0c3616747368116a1771a6c34f89d6a17319ac05f85d118ba28ba85bc9f110b23a1433050b593e2203c2c88b6f10be429e3218657214d42ce3d190b193e2207c40e82ff0b2219845b7885ea15f039c03750ad833202921f6c3ed177142ae28b8a30a1530c2441a4e278ab6389a853c5b5214b167c51850a387d6289a19ac3eb06120cd2850c0d900dd427e82b833ca13b035c514509b8336067419f50998542070a36cc9f10db206fc6a78822a12f088c61150958b3a167c51786a7146130ae3cc8c2aa12731e45165091844209b2847c0e7027e0292846c22f0e59422e0ce872d0e5642262b48bb2a10f18e4518508593e2050c09d81410a2e144428c89d700ca25541418b110f220b644e782af072907660ec8274a10720ec41b8a3c962327c428c85110276050c0328b1100e1420634a89d6a0ff179c617507d90de21ac31382c50aa630a283dc4ab0e7a2f1a83cca290612289a83bc5e50cda1b1a83ac6410c72059c0a2507380be19a2838c0a3028941be4f88883208621fa836ca85194b1d3c24585f9194941ae39e8739150d41a64f8800f1d1533063788cc089bf137c2728544a0cf15ac3c75065a0c2190431c816720c714ec33450618ab614c4182505f8bca1ce4255848b194941761e686410c72059c29f8668a0b7088c19e41c7838e07240b4804b023941664f882851a01415e1029000a0ab105475250538d5e2e2a828c5e518d5) (q (ReplayFast.packedGroup 6 0x353e4f88d4e974f27c45d34b6f93e22dba58dc9f1163501364f8804c809f27c40274b4393e22d0a032c9f100c92c564f88b14960727c45814b1793e22c5a86ccabf106e2af286bc5a10b462bd286ac9f1072a0e5c13f813b00c9434e3b387d921a312fc39750cf8de21cec3814c7186ca31c264cc5f3193143361b28da69c3f27c40098e1e99ab27c435586ad19a9432e37486ed0a7602e27e1c9f11f85432615982b10639431e4f88b030f2143162eb85e10c2203b2710c9f100263882821c9f106821cc4821872ca187159c860c64116c218e485fc1670d7d354e0ce8d529f3720b47cd50bd8bda30ba85ac3e110e542ce415867718b542ae56a90a7908e2aa2843c829160d42163ca878f05a60a222cbc9f10022003c0098596a0e30f5464ec34d1939419e16882889f6f21241fc883f14d13d2e107874b0e4535fe2b184770a3531ce32c863a983b27c428880650cb204d431d4125961a22c4055812501392d5e3b78b5697e303a41a248718fda22220c0ccab0c8a167c3dd81808d7f064c838400da10628ec4ea8971134e0f4c3858a3f001a151c51e883d146a1afc2b285670ac621c451785e10bae178c28b8a31108e167c436886f0ce21a1c519860d0c1e28b44fa848b0b6a19345f88735146e1bc43e38c311fbe0a747094bf1817e0f4c102833b144e0d441994871801a1afc3858a3f07a63d1485546bf801a1afc83386bf183a28bc6398bf1146228f43858a3f07a621cc43886770cae28ca60ecbf114621afc51e800d00ee1a9460e864107261e525f8c6bf0e1628fc1e9884718e621b2599c4c90b163eda35fca3d107a28d40068547210628ec3858a3f07a627544b889a70f32216435f88710f722ccc51888471e8a21bc517866b0ce21a1c2eb856f14661834307858b145a27d451c8b65186202a43e18d7e966727c451e88590e1628fc1e986390c7e19ac4378849145204ec58148718e1628fc1e9886d10e6211c33590868d7f28f442c8799107a28d4006870b147e0f4c8418a3b0ad218e45188f45145e132425e8a37145a04ae3788c30801b28f44f886bf0f3204ac8428a2f210628ec0068a2d0bfe1c2c51f83d3107a28d424588711f9216d42de886d10de167c05387b90cd628c459989d7033206546c2908f0bc2190458d84771bba2552599c70b147e420c51d83d3107a28d40068a2d10e23f2443687b90d7e1e6459948718d7e1e6409586430c8a3d2c51846bf8256420c51d800d145a17fc3858a3f07a628f441e8a350ea6122c6188d3b10521bc4321864510da21bc51b8a310f721afc6c28cb717662fc2095ca3d13e2429c0958a31146600345169083147620f432b8a351b0a1d4c6f08c3113ae2ecc0f286f105b20b440f18a3710e21e443cb8735160611dc09c8954a14f04ac5188a330f3228f432b8f4b9b0a275c67fc2d916670b443c8412b94660034516870b147e0f4c4238f4510da21bc517866b0256275c0cc818f0bc212845998a3d210628ec2ff883d146a122c65b90a70ae21fcc375889b14712cce8418a3b0e1628fc1e9884710de19ac7a28a2f0256275c0cc85e1094228cc859860f13ea1a1c4368b9b0b3e003451685ff13aa269c599893d15e21f0c51e883d146a122c65b85b50a4e3d2a65bc5ff0ea632da599d083147600345168971134e28f441e8a3516ca30c40548e0a82571c2c51f908314760f4c423886f0d0e21b43dc8b9b0b3e3d140068a2d0bfe27544b889a7056e0b4457888d5118224c451e883d146a1d4c24585b50b7219347098cff1bc230c40f586f30de2382c25a80a9008a1352006cb33025628bc85a908514661c2c51f83d31e8a28c484190bd10e206544eb82d12172210c3c8884f001a27c43748161160521c6438863aa17b1c2c51f83d31e8a28c432b8a3c90e31c2c51f83d30cd621c443782d1109228f4514839b10b61e42599c12b145e2ccc85ad08514661c2c51f83d31e8a28c416c89d710e228f40ca86570c752cce51e812b145e4214519870b147e0f4c7a28a310cae2ccc3c882d113ae21c45704b3393e2213c42d870b147e0f4c0958a2f1e8a28c48428a330cae1e8c5818a39216a21245148b33211542d63858a3f07a604ac5178f4514624214519865710da21bc3dd866b146e18ec0ca816117661bac2708734a11704ec1cd50858e1628fc1e98f45146219dc5cc887310921ee451e8a2921162ccc3c8879710b642141cd4b3385a20e4c59989d6a11727c442c8b1b1de309fc3c8412ba11618345198ef10c2204ac4fa4ef193e2420c51d870b147e0f4c4b889a7056e0b6416a82d11c1a28dc3c88799217228d4421873b16921e8c5818a3902961eec43987ff0ffa19f414a8cf08257422c306908314761c2c51f83d313ae06740cc85e11836128426084e7146e04ac3dc886d105228f438f883d0e7628d2095d08314763bc451990b90e1628fc1e99083146a210c5e48a390f462074410889d05ba04ac515508ba16a275c0ce908aa16b0b6416a82d11c1a28dc3c890b5217320f451e50b58e1628fc1e99083146a210c3d18a390f762f2443984a11a2542ce4eb90bb211706642ed437d86fa18aa600c0e31801420634d904ca07f1dec81f504b8a6214f43c74ef186ae0d445158403144d39b61a88a269b0b0674570c1950c7521c60ce90808e17420c51d8d8510e21abc51786ab1462) (ReplayFast.packedGroup 6 0x488e6ee806ea4432a6c5638c2f1515487e1ea8a54a43b0cfc19e803b045241a28d9c1972365486e4ff85f313f948661178344a42f003c7458dad0689485655985fd140d484e53483eb14a9484653083db14e5483e29f8638a41b29a41ed8a7aa3cf0be441151e5801e05128f1ca6915a2288c52a8a7b069e0f548f14993a3ca479c4c9520b85a20b2c15a51e788ea1e5467f8aef072619040ce91e6a41310443558012a40f09fc3ca44998eea1dec24c52059d26177a901c6a70bad264e4c992018e1a00b28ffccff04fe1e443ca85170fdd47f60cc9068a3cb1c348f251e98b3a47a28fdc6310f1e15b43f7487d8c6221f43c751f9869e2ca28ddc0170a3246ea8fbc65900c947d62ce8a9aa3c301dc8f051f385b221fa8f8cad723df035c8d685b4a3db078c03851eb8c0617a44ff4e8191323a028f4c5e90b69479e2b68012a3cb264c8f28631237e06740168019138a004a8f2c993079a00b400b91baa3c729a452a8ac71c62288a89fc2d9227d478603c841ea37746ec32051df85fe473a8ddc167032a05124c9c70d13260f343ca83930c7d264e3868992a36f35740074993a36e0f348dd91bf1326271431c4993879a264c31f51dd801e15947ea44978a66125a8edca630f7629928ecc6bf0c79475e8d68a5d1ae627e28eac0790831474e45388230efd47462558bc6871f0e3c42f401b801e006a4c9c013001e264c24e51cf913a208a8e6c1e504cd46ce05091b2a39713b429c849e89371374239849aa39307d415a51b7a36e361467f8010a38f0ba453951c58822104c008438f871e18fa8e1c84914d14706437886d234a1eec8d351bf85b21e3a8dec8a1104546ee0ce81950c7946e620b8415002146de28b878f227a18e28dac0d714d146ce0b181449e6f159479b51b195ca2a2454c85ed156546be2ce8a96a21f101488751ad8b3a29728d5c1c3114e208a8d4cad5153619dc55a51a3a3462a4a8d3caaf0cee2a528d2cacf152e19dc5584adb95b62af28d1c677155946868d085e50bd628028d0ca910bfa27fa8cfc70d093946761de8064a3372bd4196519980ca465e28889c8a32b1e443d28d4f23273f0c84551918332064c1ce518f8326028c079518d91423a028c5c73b200107ee0fd836706392576008895c9d132284744518985ea461e200845a9c070c043b4826e96ab083c8008557105a380c198832d1a8a12c40c28b54a30b1f4c3ea9068a307208c40e82c705421dd40e15181892213e48bfc53108f142460f990909827164c609517d8b4a19b42f785c89b1b04b46c6517b8ede45e2073c0e70bc145e63f08bb4a2ef1d641748c48a2eb07e418e51738bae176c26480e120d1396e0d681af1cb50fde49183f69b3304a46cc4dab86aa36aa8b8c2d5046145be1e684f8a2d31ac48b4516d816602928b4c6af1b59454606d8376a247105c351888897e32fc4357912310f621dc7da9139845e0d148a785d50455448e5f886af0d621f84440841520712fc65f8912322d12fc600a913917e2105420b912497e344e4444872917e1448e891888922a233cc8a985e0a247105420b88792246449481c807322ba45ae19d8734a2d32edc8588882a2cf05044a54f6b8fbe3daa8b2c415082e004a8b1c223068545863508edaa2bf0bd41334aa38c8a2a8a8aec013098635ba8adc41701ca0d12868c7eb21a145661138b56a2af105c06f83429e131f5c78451558a321e3a8a9c4c7007d45460759110a29f3d541a28bf12222452c01d514d8c0617fc4fe4f55882e3d52610c4c91842102c2069038a26b132420184012269452e2638734a2930d845bf514787f20e5a8a1c22706c21da48a1514596de217a8a1d0431fd545060759130a27f0b2c411495d801e004c4ae513d8ada067416c8010a2773c34171824c8a9306a42a4513981d21782899d133068144de2018bb306b610048348340a26b004489251338e6a44c63f287e320d144be3ec87db20d144b648088c8a2571ac407587290bc144a628c9084a24f0d7467e5125898e1324007803ea24708b400887eb1ac94486009800f002225a26a4c22f1b5a1fac6a4511f845e37e42f0511d874633c2283c5070ade14e423c511b88be140a183c26f04da0aa418351198fce222288bc35d20b54456396822f1821444e1548302a2231fac3f69068a21f22ac43f4d6f9ade178260ec699183944363ea82f71041442e1648302890f3b64243510986c62efa883c40911014416309902d01c6369c60f8bfd1765440e40d880d056944061e083bf00c943fe31d86390276144403250fd92fe381287dc3bb1a9943e64478ba493f743e44fd834d13ed43e61ab835114853a5e3778e970dc941de3229076a1ef2a5c3dd8a94a1eb0ba40ed50f38f821a1443550f185060042877c7350e5a1d8c26550ed8fda2202875c8190dd143a61d883af00c9439e1de83bb00c9439614381e2a1c70fe419e50e190da2e6c6144fdb853e3f6a786c29b1e19437e1a4830b040e3b1a86ec39320cd436e3e987d5001d287650e8a1b0e922ae250ec73b0eaa28727e5cabf0eaa288a4f8c9f11f9536f64f88dbc801327c40044e6f93e239ba745c9f11d151eb64f887ac9bf327c46fc49cd93e2273267ac9f119e927264f889c8802327c4008400f93e2003a009c9f1002535be4f88d6e984327c4610466193e21982680c9f11a01))) (q (ReplayFast.packedGroup 6 0x4c00791210be6256a8cfc7b91bb941ce13f8f639aea43fa733ccff1a5935d632a91f698d3183c8c64b0f9e7e26a44c981410c823fe42eb85e101c218724d4ccff135126de79f89b707a633fc43689930f7206643c78af79ff217824dbc9a9132605046468c731d3646624d4c7d520b1264e00990691ec5224e1fd92788ec3018c839470d8bf6467a24cce8500c9046615783d0817713b405d84990a7e1d8205dc4ed0176264c68f8118892f004c0a08640823313b424c88930a7e1c3424f876f0cae125c4db84730cba02ec23a86410d7e005c0a28b770231125e24c8893163635d424c8893163613b43b18496912702ec24c853f0c861c3473391f1136e005c23a864102ce1afc0a28b7708f649ca41cc5d70c1e31a2276c0bb1326224c57b8b0f11262bdc05d84990a7e1c3424e84ed079a190432e8017135220e257bc4990176224c4c98af70e1a0f3424c853f093a02ec44986410cba005c4d4814500ee49f438684990a7e02ec44989a90cae399c24f84ef0bae2b5c321847b0ef620fc8f749a98e1a0f3424c8893240e2c6a449c70d0176264c4d491cb112641724d4c70d093214fc73380bb0c86264c23d905d239626a493951cb893214fc386849d0176417432c83cd0c82005c24f84ef239647c40a2807703161bb44d2927ca3e3126429f870d0176417432c80651aeb0f3490349bf937e29f21b7c05106dd26a65d286df2405125e24b92069073051403b927c8ef3487c53447718fa22bba3b5c03f0076177a3b0c7610ed6127a276c7710ef102ee05d84990c6235d427686a70d4a20e43b5927c907313b435286a7017635d424c86310a7e127c3b0927c8d6f43a41cc44ed8d6e1ab435584990c6214fc41c84ed093920e641c80ba8d6f35d405d84990a7e26a48f886b7093e1dac8fd51f193521264318802d248e4a124d4cd7501761264318876123e226a43c751f181761d846ba84990c6249fa6bac49901761dc429f87798ef2127a278c2d3248902ee9008019002e1264318866b0a7e264c23d8aef16163cdc9239285251e004c356819b03224a44842805f054a0a8433480bb24fa1c3424f876f0233190c23d883f23e102ee842805f134a1f3c41e883f08b2127c05d84ef09e21dec08c8233068a35d2948c64304fe2c6c939d27315a148069008498a51f1a943548012a50b1a5434c8012a4f70e541638454a4f30be422c525186c2494461150eba1d61b9a24cc49908ea356a911c22305b5467e2ff8a80a037157c2b688229ab738f479c84eda48e004a24cc499136e49e493d4499893226dc4c9883709da4a5c31c482f8e4620bc85e44ed932626dc68b901b252912664db8993251e126493d853321ce4a4a24ccd5b0932264c4db928f25223ce42768fd524fa1e3c43b885f12c513b64c989b720364a3a24cc9b7233e13b424c853324f513b68cf8993136e4a3c948870d1ab64a143c184ed24454a467e28637191d488e93d853321ce488c9488954a44749ec31b839d04fe0a143c68065076205bc4aa922323b9467e4db89931a2e26dc4c9929910be467c29989a4a5334a5494bc53321a94a4e93d8637191e0e7413f828500ca05bc4b1929323b94a567ea8962a4f749ec31f529383360292948c6ad02862c648ee51e78fbe225c8f3528d8c7218ec299813b00c9356e4db89931ab63b249468287002205041ce528d8e1a26dc942928d12a94a3e31c8533233d4a361e68fd4a51715a42b68734a51309ec0f14d639142358a943ca7507c2293a6a6cd4d00c94a1690089b724f220fc7ea92839f8a258a940c7d1233149fe34a927d8f1e491c3f7527b87221e5293cc70d07991ade03c86b6a3b308bc19e4c81a48e3ce46404d4ba3b2176a449c8931a9526de38689b6a4ef1eec6504ca7958e2a6c5668ab5194e2a2a93ac0df20d149ce8f48a9aa4e31a4c31c4ddf909234bc6ef886aa4df3284515521b830a2bc22fad21b0bea17dc53f526d94b60f6c536526b9b5a41a41a15269814600ea53eca7d14d5499e53183db14e9498e0cd9262a4cb0f8452c5263832618f291fd23f10d5460e8c187909e73145c79c526184f20bcc15a525fa1e247b292ec03b007a3dc292dca5f0cee29726efcddf14ed25764b385971a5e257291cc07724721aa431d5259a4ae1a6491c863aa4af145c34a8638a3db1e4481e91ed0fdd4956027837104cd47ae40182990ff917ae8f58a990bd6281a929c82917bd49060078139248135560b28d54a4a3095c229436f86de045a927c05f027201c4144492b9256278a926c45508b20db4687524b8e0e1c0c3ce912da25a07b2924c5b902b616d28e3d1c71435264681c822b1321475e0678ea09aeb35d454c8a531d66281a6bad1d71aea2a7452b8a0b0b3a35ca8ebd1d71481027e04f803a936f00b41e689b70c71491e3c782d30f2949161678734a48729842cc8a4ca48348dc032523fa47e1eec52889b114c948fe53189b1149d48f613c923d00e126de016849d079a018403189b6a47b08740f1523b83e2078a91cc0750fde48a291bc7e9246b09e43c85233827e01ba918c9cf045548be45286eb0316021a916ca5907c22902915d0f10f2126de31f89b7002a4212911ce3d0a2201d4914863b03361a640529223235548a609a813f244601928a8c345067a454401d5227841e462a8d9c639236618fa912c3cd0f1d) (q (ReplayFast.packedGroup 6 0x24ec2c043f5853201f4378823f252e1e0c39b886b0f721f143e38b63006a21bc1fa8a7b160a3d4443783d30de213b454d86a50d5241242e891b521d234b22e8c6a90d4a412417c83d322024614909835b18fa369c5bc8455009a174440c84f6960b08fc43587b9160a3d460309196960b1cdc11f807d053229ec3788b63006a21ac3e387c510de0fd454d8a3d07a644048c2921306b63d446d38b79031a343c7c2863a853301f4378823f252e1e0c39b84ed23564b6c378803516c60d5421084d10fe20a644158b23147a17ec7cb8d8b1bb60f9443292bf0e3e1e94288858f0a8a190c363854b160946ae49585fb13c5376e697887325aa1f146ed42998842229c435921d0f72018c3d285110b1e46ac41182c70f2501f6378823f252e1e0c2c9829f00fa0d1c1aa834f06b2499c34986990d2a4b5c14c927913bd0a6614c92799142164c435886f0f720f4c24c8659037e3e7c22d861305f2254214cc9b314de259c2f4859d17260adc62e883510de061446a809711d2034a03ed2970f06164c14f823f0e6e01f434986990d2a27bc14c92d724f112666a78498a30b44048c28afca5af470c53d9049114243a4963c7d505f20fec36c8458a4f34b6c378803516c621ac5e9886f0f720f4c1fa8a6f2242228417c86d908b2440451742998842487441691c3209228f41428fc3257e0e54594840b14a901f694b8783047e01f414c92678de2164c14f8a7b24f228f28c2c39502764ba203ec593053e01f44ea42998842164c14f8299230a4b5214cc7371a5e108496d86f1006a2d8c2c9829f243a20b451e92bf10e62ca43e28a5505322a6c9398c5f0bd23b5c7758b0d085205e4578521d884221bc8c2d2bf147908fe94b8783230a08fa8b3c7a325ba09fc1dd8f3f1cce459c1cd4f4987a63d2493351858cd6021c335883f001a035c5148f49a1f64b724e8c1af0c12400c3678525219d218e41f89d48b8343ec58d423f847e2b1a14fc7a501764b9a11fc23f14450a662c9860d175203ac8c289d10f4e2034963423f847e4b8c33592970f060a641a78359235229541498a0885331cdc96d86f1006a2d8c268829f13de46a453d8ab50b7e19ec33e85fb10c62bc446888d500aa01644b781eb053222fc4988707049a091c2e08485008e08141078e091ef2295451e80a906b616dc1a086c11e9131f61ad84bd097244dc90e49d18bae176c25e84b901d248ac3b54863a5b61bc401a8b630cee19ec33e92d318fa235214fc73725b61bc401a8b6309a227bc55a867b25ae0a7c43192d51cc24b4a11fd2970f06164c97186f10cd61cdc2768a3d25ce274496d927914f64afc1aa823ea4f31cdc450910124f21ee440587d30faa2d048248a550372311a96dc20d0f8e400295fc3d3241a34ce7e190d4847f1bc401a8b630cd64b5495f860d047e34cc52a52bf95361a2495f423f8cd618342eb823f0942218c38f52bf953649cc34585e91dae234a939c48d24e63c962978702847f2e6c01a86bd0cd6187c2df860d1e4a175c3468a0909423ccc3018723047e10b24e8c59300fa0d541ac89df25b6274203ec08100fa1cdc125820f13b24b944ef88a106b6440493c880b0fa64afa972c08100fe4b9421652798b26228493c87a71d0949e603281bf24f1353688083f91f9e3532974c27f00c94b9e3d285110caa1512972c08100fe0f4c1ed842f13ba0e7c1ca8d17072e09fc0a18d751fc600e201ac037006a1c8a971c66b252e1e0c55f808725be2984970c83f01ad4b7e3d192dd04fe0eec5858fd91286345c79f89a90736065400852dd963643fa043c7a30cae226c2c9885f243e1b940b586130c7618e40c5851116de021a96dc61323194b662888544847f08fc9534c7d92621702276c73708f631f42764ddb961a3bac6ed8af092470a8c81343f598be17a479e859d030a025c2e4832700da3a84491830f07e94b5e1aa867d0cf619dc14f886d0f8e235449885c10b624b567ed896e853f0d5433e867b10d20f8c73092d311aa25bc0f58299053e2304126897b008d34ce10787231a660cca969c67d0b611706002820909621c8a235c5550b8211ac25852d19142304e0e08c12a59f0ecc42f52cd83164b2e0b08086a593164c30686e4a58f35d437252c587f20e52961c0bf16f14b0625c803ea57f44dc22a52bda26e0cfa95dc59100c94ace2ff8a5a93e70d541ab89f2a4df49bc5144ceb868e4acc6754a0f94a2283c6d58a42a57329942cc8a508bb318342ec521d9342487295bc64102ce1eb295ac0db00754ace05b831ca5631bdc38f525fa4be4abe2f084e70bb5497e07480eb0076497c28b8f3720e94ab60b386409a0b0bac4014c9f8be612ac64f8d04a55704e431d52a7830e4a9a954c8d50df23a8a729c20d1ca54a9e0be80fea54b1e2c1cd52a3959a2b1c52a8a7b0f7642d2917c3af054e0e52452c8a50dca184c91752a1a3ba2cc294fc7df05f20b6a94ec4110826275a94dc6ab10e94a6654584ab15354a5e41e91f0a52b10342058010a52733fc0ce8e1ea523146423c878f0ad649f2947c4b908f149fe0e086e68a1b18ec31c813b0a1a019274dc14316623a6c1cb86411aea05cc29a8668a48b3a6c92252799aea487a922c009072d487e37584f30dd1144e2898072a40347d491051f782e60e6a70fc00f1c3d47c64208a3ca3df167464c51cb8022) (ReplayFast.packedGroup 6 0x16f64f1868c8aef238c4a980fb8de2122c61885b50b7a1e7c2d180570aee400c26c80fb015d4bae45e893308d54b9e5228b6f06c2302a972c83f14594b8e383852d0f3d465e3d1880b25ba0eec17e827f232d26de3d186571136495c42f8fe30c7613340b285e1136e1afa70bc5e30e1a195c70b52db94f21e9c435886f13621ee41e98a531bba0d844d0895f0a322722938c3d30685098e435886f1a5e26c43dc83d314f2098c5294d979b2e28a224cc77b14b621ac43789b10f720f4c9368263148904ae0958ad084c70d84180877b053e228422d8455037e06e40e080650932013c157858b04ce088c6d6412ba52e210c131929700fa1dec3f892712386272c4f78ac7157e2a2c0958a690de22f4c7ef829d10de0f4c9068e2b25b624d455a8d950f3d4b6e14f92d786020d9c450910108a90a7e2c8829ea4e34a5c03e877b0fe226644f78ac7157e2a2c09586f10bfe122c7ef829d24e220ac7e492490a5e36e2938c07d1a9a098c435886f0f720f4c8e68d3284c7098c56851dda0020b044364d4d8f4e35328aac27f1fb249844af4e17a4e23fe42eb4263a52e2afc8aa87a50f4e098c8e1929700fa1dec11c8737093e385a8aad155233f4a5c55f5155a33e02ec13191c300fa1dec11c87371c2f2a2c56386f11fbe17fc095829d091629a44f789cb13321fc430f9155156a19ec33e8e171b1649246dc4e179066168c75e81cd039e400443487c707160e0c465814f1c2d45565458ac70de23f7c14e89ef13321fc430f86bd22aa4774032852f029636e296acf3f23ef47dc00852bf81ba18742eb5129803244a28fbc7d52455474e4508b74a33f4a5c55f805f04c619ac03e877b233e1d848d4863b0c721afc57b519f84c619ac03e91f7147a29a47f191d314f64afc650919f12c549860f8827d0569474e0fc82fd00be018c1b388a12202474c93c9261063a46dc01452bf8c76495c09f800f21b648d28fbc64323ed4a0e02284d8a4f30db40e0845ca43b14644bf51f78c3e1cdc03e82390ef6098c8e1828b0d7a47764cc89cb13de2b1c5458a690de217fc2458fdf23d216d44198ebd039a073c80088690ab21f1c1c581830d19474e45081b916e9472609f8f3f23c9098e94b807d0ef6098c3cc9185957e04ae563812b1515098e94b8263157d2c3e2888fc4914f14440b8806484c719ac03e877b230a098c58791a684c71cdc03e866b230a472413190ff0cd6202c4538287050a474c33485110c82050c4aa51d382e204ec320851712aa42b674d90ad001d229e453921d0cd1229e09d91f684c71cdc03e866b230a4724405826321fd202e28c8f3f1352125a131c73700fa461433591c9114e202c12e826317aa4736030919897ab01947e181710639229e378873700fa1dec33591852392229c1b383ad23a60a1c14291dd0a222f544ad8027007a47347ef51dd9a660ff479f9048a3a7464c7ec85112505229e39b807d230a19ac8e4923b050a4614453873700fa1dec33591c923a6144429d864110461f4c8ee51d380ca474c933c13b0c81474e94b85170f1a16548e9523ba32648762888794a3bb05048245193a32601928e4c7611a9a3f8c5988a3704fe25546ee923b0f72415a8c2c66b252e01f48c28842a36b08148c5519d935200428cbc2b51fb207940f88fdf12b546166a68f62a2ab16449734d4d876a0bf413f81f9056901f603e8d4d22a320fc51d5145815a03f27c2ccf522aa257a712c1431d362e1c1ce86a9050a003a6ddc7c5095e1c7a6a6c07d15a1279e1ad833c92cb09f48e445138a324a3a1fad0e921a90c961928834810301fc040842c80fb01f414ccac7047f20fc51b407d847e4a5c3c184d10fe21cdc03e87a3017635341fa898b13ce0a645568513105220ac4248a6112ca321687387a310be201c86a8f3f134a399c96f8d85245614648ee894292cb17ec32185b50d8e14947128c848a2721bc1e9851316de20fc86a80d714c1144e1e985b124210a663d180bb1a9a195c44d8593010e217c34c869516de0a643ea90db250a00444a143f587ea20fc50643f587ea1e8c05d8d4d09a21cdc2898b2310561bc43d187f10bf62d8c6c591ab12ca36ec3218c850d8e38963e28ddb8a961c7a642c643163616dc36486c7051638924b2d2db0de200d42fd882b1b162d8c42483551f2e376c1e989648a273534268851323561bc443587c7006a3212289c6f110d61f1c5b180352356144a6a6c7a30a22163c32d8544990b21bc1e98bd30de21e8c3f88c850bf635343218dbb907e28ac44e91449a9b1b243638f3311a224ec2c0848d0a521c0a642ca7116de20fc86a80d714bd144e43783d317a61e8c2688dbb07ca2ba42898965160b14442c7854492cb20fc51485b1a1aa43ec8ce45138bf6234445f83550c862c6c3648c630516109402385b103ce09321fac7a30e6e195c44d8593107e021c42f829f0d321a545b782990f721f5486d903d10e6400494280111c420f4c107915112c90a664118791058e0aac0e1407da52e2afc511823f00fa46ac14c807d0de24a5c3c1873707ea470c5918a7b0bf613b4582834f14aa28f41fc83ad1a2e0e5c1ca814302820a142899048960b272c4cc882d1056134451e83ad160a018c3d285110b1e15147e2864303fe16dc2da80a7090a0c741ad8a5516aa3212582d1851a9a0f4c5948a548ba3))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc428692970efe1e0439b84ed17922f046ca8a3c928f016c4a386529b2b08142aa84a10cd62b343dd89ef13321bc456889b71536167434585c7095a36545048f471e9136563098d949e930d9c10289ef139608e452a87ab21c6470a3d5c86d106a0b040ea87aa9e8f2bd41a88dd99e36219c6584d9586ce0704025812109ee02dc2b8858d1006019416e807c996b00ac1334c85840a4392286d29700ba1e043bf8ad10a1a210c5638cb50cd62afc5668a7b0f762f044398205190932d655f87370de22b3453d8ab50f7613b45e48bc113d2081465a9037235202fc951887306ba49c265ac205159a1eec55585fb13de272c4cc84d10b7e3214439886d17a219f44158513196a190c59890ff12c607e49444cb58b6e16d424284b1125e24cc49688bd05c208443ff88b10f3a02ac4624c8587a60f8452a835d067930fe1578e668a1b017494b87810a1a19ac34986950d322b1c51e8ad1157e2a6c9518c5f06ba02fc61f8acd23862f04824820508160d0a61fc86b0f762b32286ca3d158e143402e89e9959a29ec93b8a68936f18342eb48a589c6175a286d297157e017494b8ad10efe1e0428689b7153627a4598863b02760504452858d0b0e01947f1923d209127a632186551aea3b7c7e180a7063a0d747e18d3304fe0e6c0a086351dfe26224dbc60d0bae12845e48acc8a1b07e40f98d750a1a2cc44b1498f87660fec4afd24d072d017602e8a3f107e017456a495d8b4602ba4a9c54f1bb524d644e885f08ba06ec5d340878cae021a3dacdc3187e22b236cc4a11785186e3d28b0e8b7b07fc0ef923a84f720fc51f412b84f607d48814087810e04aa2bbc19d1bb11266845813b05a20e5a1c7c2f90faa1b6214fc2770729098e3da83c510bd04ae14f87a300ca217c0b2863a810f1ed442f83bb00be18ec35f82a51fc6021c79f8791099a20243ea85e10dd61b948f281b70c3503ee009896080fb0d9c0fc826680bb04ac03e877b0aee03ec5628a8900ba0e3c5338935071e299c42487a31a5e26c4437826314f2294c1e9889d06020d8484d885f2036116c35d8da7078e28921c7c7a3017616f424c851125b23f5440c8809071e3e1224cc7a321ce435479f929280bb01f43bd80fb15122b142bb812b0932299c49a8fe314ce21243d18d2f136221ac4378a7914a61ee41e9889d06020d8480f845b067a3cfc3c8863b12be062c02e4935963619744b68a99109234bc96d4499996a4b7207dc577025601f43bd929701f6126455c8a83126a298442485ff1a5e26c44378c6b14e629341e98a9306c21a94354909724d524d63d180bb0b7a3214030806325b220248cc45bd963618c490344998ef616f424c8a85126a298c42487a321d524d64c789e90fe21cdc7a48aaf22aa20a46ca8fdc89331bc43bd87f122ce1264415884912f227749598a5b09163f7c92485b5136e30c224cc77b22ce1cdc24c886b0f723d443d1883f1e6e1c3443587c70f7224ac5e9886f0de200d43f88f470b2a05dc57888df126a28cc4a9926d0602473a24cc77b22ce16f43d1889b053e1a4c34a869910be2dbc437895d136a12641e982231ec1126624c8ce314ba34bc53751678b7a3d24386892b1e924554591882b0e6e2d8c37887f11b164b947eecfc918622d2c3288fdca2ab21ac43787b907a616c487d91cc9e931e8c44d829f13c3439c42f45bd8f46190c58d8631240e455443587b912fd03ee2bb812b0f4601f43bd929701f64b7c53088491a5e21ac53987b9113a0c042de885f239e3d2431c40fb8f461dec39b80fb13c2459c531884921d734bc4358a750f722274180885f239e1e3c7a4c53116dd278639b877b0fe21bc44f0870d16c624ac8cb882b10922c8c7a48a5b091630c47ef8d9521d53d263bd8f48a32f03ec43587b91e923f8c3d1863b0c72144428b883f24523d1e2ca870d10de0f4c43587c70f722f4c49586f1006a2d8c3f88f471a5e26c471588df126a28cc4a992e714d93d1e3868a5b0b2e30c47ef82f7053a473c7a34f498de2465a07dc7a30c862c6c32b870d01f62a145578fc90d8e21ac43785710f72477c7a440fb8c861bc45b18035232e03ec8aac8491f92296a07dc6570e1a24ac58d828b0c861fc4435886f17a61ee43e385bd24da3d1c6978e2b14e2237c49a80fa9e8f24ac52f8a591b2a3e5c7a345778aee454409545bd8cae2c6c32d87a30b7932d617e87a310160eec8aa4577a52e04ac03e85770be926861b0901f134249722fac83f146916f68ef8f3f0b2915de335877b0e6e16f42fa87370ef61e8c2de866b0aee469c32b889b053e278442f882910620e7c5b791671e9232d453150eba4923f722bbc66b0de2278439b877b0aed407653f8677150115de2bb92e523a2385e41f8a2e93c31e8c3bd865711360a7c42f8f3f232e18ec0b28065054a2c5440487d50dd6062c8f245f58bc617d48d8865711360a7c87586e5037a06dc404858b00ca472c13c90c68b7b08fc3358e170fe21bc45b191970b7a20ac4248a5b13ba122c7ef8fc9186249244dbc52f1fb916f633586f11c2e00d45b185bf0c3e26dc972857710da1c7c8008189058215542de848b1fbe30c44f081cd053a2bc4704901c8aef20fc97286f1006a2d8c3f885590f8e28cc33e848b1fbe30c44f0829d119622f45788dc90aed254e5b186f11fbe30c414e8dc901f5) (ReplayFast.packedGroup 6 0x227c01a885b14721eec5e48bc11cd61b2a42dcf3916de43541fe885a8dab1b541e4c51107924b6236ac6d51152229442f46d58daa229687388a48dab4a4479c84cf0daa229651c87bb24dd1b5694892591e72217c86a8e6723fe004495092dd004e1b5436b84f6801313bc0048e250a1a4a5c02e877f0f0222944b48511190125a605d89b70a2648e45b78f3910b628e4576866b0f7625a2576cf390c764abc6878e9320d233fc928485b96de217c86a8e6708722ecc8ff80112542009c42d49b7913e3414306885f21ce398a452d29700ba1dfc05d85130a1a13bc0048e25114a22a442f8a3919021eec288923921ce26dc3358968936f18ec95780a31f15229605d85131a0a1a4c30692590c764b2c45244ef8de23894286929700ba1dfc268878104721cdc32d8b1b0cae00d44db8b6f14721eec5e08bc91cd613bc365c6cb12d113be13f8b0b09dd26de3788657006a3edc51c87bb17822f2473586cb1b2d25a643587ab909228a2365c555146628a433e88491cd2166497587aa89df0bec93082f112a91266519860913e90bc613f8fd8855f0b3c0f08236801305bc7128a37136e4a5c02e87810efe143400482af06da012c712873705e2178c27984ef0c222f0410286cb0f3212645b7865b25b112663dd8737178208145b1896909311b2e3dd8d0d1691126696c92911e72217c39b8bc1040a2f2437880350f7639ac5b1836d084208e4519849900ca052c0dd885b15da00ac878826702ee04d416e863b10061ffc33585750f3a21cc16086ca95db078c3c8825d0fde0b64229485b8406099c17a843d0fde16c47a944998f760db421080f505160bec930826700561e4442d87ef095e126433b8dfd056e372490d887292d30db421080f50c862c6c14587b105f64984133802b1616216c24c8a3290b725a47ec8a5d109216648e08a4707a6036c1a144998cee37f476f86c902a6363a178c9b7252e01743c0877f00960bc43cc849885e30bc44db929700ba1e043bf850d00120abc02580bb190241846e284f685e326dc94b805d0f021dfc2868009055e0db40258e250cb62c6c3d882fb17820bc41029061060a099c2b0802b0f250f262c2927c855f0db40258657113e07043098c15243e38b434a86991fa246248344009801205ba12fc285073505be7128a3a8013143412f885b00ba2bb44db825f1e924a5c3bf8781009638942868f391902418428890e7146e2ec46fd82af079205ac0b2816f0012355c693819b0c221aea157c2af0556099a5d8c7bb00960d941788cf70c22296452f8a4114ba19dc85a4aed84be143442d929700ba1dfc30989b704be3d243c0804b1c4a143405d8d0521ce28dc3dd8bb1079206f40b78aed02412ec63dd82ab055e2f04102826715db0d947c249b79c4a017451c425f9e923894286805d04be22a442f87991606052c51c8a37252e01743c082390e6e1bc43dd87050046433c73587ff0ffa2f0414a8525056b3fdc896425f9e923894286929700ba1dfc3c08a3904be0ad43cc8a37252e01743bf86130f02012c24cc7bb0e6e1ff42b882f18e6e1bc43dd84ed17610ad615a81bd00c2184c02587370176217c948925724b20bc424c834706ca28dc37887bb0e3e33dc2508a59148213dc1f090b50dae32c44db85c714b9126608f812120d202c404f828323d90bc6030849921aa41a4576841c856b2c0c05d929124ae3204288806524b20bc415a827913ad097e94b805d0f0214347128f490efe184c025873703ca00ac128825f1fba017c1018c1d0f322d2451b4c1d837a04840b1805f0f221e5463985670fde3074349913d1c6a3f427eecb031e72431c3dc87ef1cce33fc19e8f8599ee28a27a4ce250a1a4a5c02e877f0f021cdc58d865705163e147ee83bb055628e4845836512e216bc7a4508b8096099c51c85af1bf629d46508a629fbb3e1402e850d0cae2c6c3d8828b0cba4a5c3bf87810096389439b8fb7147216bc1789261056a3f74133836512e23d267358cf7135e298c52f8a59148240041f08d19216a08547a44fdd80ba14347db8b1b0f6202ec9488657252e1dfc3c08737040a00f4167823723f6497c06d825907a640048d3887285e31ec403d82f1218e1e542b387ee9f6f2c6c3d8865b23fe16c27c2c05d0a1a195c58d87b10516197471292970f021cdc015825104be0abc86387950f72159c31a87ef07360adc67f833d12e24ae467b8e6b135e298c52f8a5914820f8468c90b51e932f449694e25907e14326cac61306d602dc0de8d569a0b163496c450d8a1a2b52452c8a50dcd143694b850d157d1b2e0368cf1122a3412286d29700ba1e042868ad11b2a1b2c5668ac7156a46a454d87bb178217bc6438f4910e5319655a860914111b2e94b805d0f021dfc568850d1b2a28f43658acd158e1bc43dd84ed10d621cc8e183d30a260eb47128d1712c51b2e6328acd158e0d9c2df84d104721cdc3dd8999139627bc55a8a090cf619f45558bc9178208147c286cb14a93e1619e83d31f6e21b2365c6f11a32085436588d500aa24c49258485096131960258ac70de218443358acd09da2f248328c649b2b4a5c6ca8abe9ea3147486a4d95958e143402e929715a21dfc3c08d95159a1eec5e48bc110e612847a38a9b18be3d261e98205017e0cac7b88a549e8f1a4c4db421d843a457a6cac05d159a)) (q (ReplayFast.packedGroup 6 0x1dcc3ba87370fa21e847de880b0f223cfc143816912ce472c890800f1296276c01c802f12b6249400e84ab041e0d3c2ce8fd3185e061c7a5872510621be47518d450ab223524b3c4131d3601ba0b4cb37132502ee04387730012254435586ad0d2e259c44687d10f4202ec0b487912456460c74291e70511259e0048951010e1dcc34b86a715ca19ac9004951801225447944955830e1a3a4a8c08700122104385487d9352353c09d8b18901f145c40892ad160104ae1da812a810f021c004880f10fa32547b58cd490fb021c004880f10fa3354452c7a319fd21f664a80089023353c79f480f810e2b422e2c34f041e0c242e246cb8bd22a6a318c0110026250a2cbc723065220d2286c41511010f2e20b904884c31a9c0cc81950c824abc57b4201837e1baa0b7c41119ea01c2043c0870f4609820a2d24f028905a65b986ab0b2902ee03080632501021e10081690ef600243e880bb02de021c94d887f11021ab496a83cb10be1e44152906687972c6c32d82fd0b2a208a043c0090d2e021a0b7c0090fa202ec36a81690ef605bc3868a9b15162dcc33583ca82df00243e880bb02dd0f2e6358ac686eb14646ad40bb801202ec4468842840305a43bd800904c22c8444687d10822104c10092d50e1a1b2a100c7d102df1a5c43f4169817600243c1816f04021f4444b850d25aa0dd4894929b1102101c0b443758fa2225c28692d51d0a16244408407002605a2100d019001105be05d80090fa205bc100826116362c843c88d8525aa419a130c0bb1085080605d816f00124a0409d800904021ab435587d10f220a144eb420180123ca45c2929c82df00243e8805f02de223494d887f11021ab4100863110be0a9458a4201a37e275a0b7c00904c21f446ee8201079605bc94d887f11021ab49058013056b003c4b1416f801205bc3b0826107961f446ee8201220609e415a86ab0d5a275a15acfe31e52258c57091b684c300243e88ef082d3003c4aa40bb80121f4415a80bb101a20446a787a70f4a1b5456b82610a1a0f042cb877b06ce2dd422a8169080e0c740f9887f253619ac007801306e9165e40787d10a1a165c7ff81ff204e1e5c28b801110b7101c94f45978782143478f8881253633ac1e98407001e38842cb894b1c62276a407c3ff1a65098641f80bb0f3209843bd91848d97104c36a887f253619ac904800f06eb44844a58c6b12b50986004883f056a1f4405d880d0f4a1e9c6a7880f0f0609841ba86cb23c6220494d91b88d971b54365804d0c32216c24e84f71602133a365c6cb10b714643cb906711010dd63e88375204e1e5c318887e8dab1a9c43f46cb816e258c09c80a50c7602fc06e84ef8cd60f2662f8a9a86eb20fc3e8864302e205cc18e91e306be4154440887f253628248b284170cd60f22130c7a51a9e20fc09d8d331632104c94d904881770ad400487d104c20dd444b850d25aa02ec3bd8301104613bc0308b010b2913be80c84ee8a1b102435688848177002415a8375017609843c18b0522021b54365804d2032017c89487d10a1a1e42365c05f06d202dc0dd86ca86eb098415a8009107e1f441ba885b00c2017c894879110fa1dec38688a512c602d492789630c76029433586a7017e317454d487d80121f443c8837510b6017c894806104c202ec15a887d114a01343c1805f0a1b419c286487d90b6017c00487d10f220dd4894806104c220fc43e88a5a5aa1ab4914863a90fb02dc02f8289249e01c405280db23c514360048f29110234444dd88190a19216e1ba8261001213be940883f0fa2377427746d580121f4405d82610f062c140328ddd06ea20fc277cf3f0f1e48dc28c89632392003c356863a86eb0984004883f0fa20dd4030805f027634cc8c98b1908261e3c14392a10a32258a1bac0090fa24a0413f919484c30ad4004883f0fa209843b0889706ea1e443c78631110a13bc83346cb912e2dd418e845703fe13be20492d486eb0ffc442863315f9098615a87610c8600241ba878304c2187427791291e7e13349018a9b23d2185e545848b157d13be3b084ef00c2059c0b990d523262c645dd8413050e3cfc43e8993002625444a5800f13b6448406491ef12b50f264b38c6312c109863b0836b079244a4277817102e605b418e81f304c2048408b86170b7b037401d43c986d61d84277806102ce05c40b9816d21aa2f5458c841304c2048408b8f3f10fa185c2e992bf1d150dd615a876100121f443bd83c90b7a1b2c0b881731e7e1e443c790270c620c741ba8f292372419a2dec77b0ec200242de86cb00c2059c0b98bd517760dd2365c76125020022286c61909ed0f263bd82b50ec200243e883c90f224a04813817102e60c741af91e289df1d8494043c9856a1d8400487d113523cfc3c8878f25020a1c31885190c6a05c48568962857321ec86e8640856b00240b7c7d11df501763df900105721ffa004c0091c4a28fa01ac1790365002600492970bea1432004c16f1c4a28dc94b805d0f021dfc2868e2500121e6411c8b0302961bc439b8a390b5e27544b8803514661c143ff8aab17820a5415a403592e2275426887370d7a1bc438290cf0ffe1ff45e4848d052a152c71440099c4a28dc05d929700ba1dfc27783c90e6e4a5c02e877f0f0208e42868e25017613bc00486d50de213445b7885f2522) (q (ReplayFast.packedGroup 6 0xe52861c27f0f5a1e52860c59d148d3a6e7de81411d36323c0374fbd80ea01dc7de50bf80c2017c3db50b7807e00ec2f050b385ee209e111826e8e7b2b1c55f86f10e790b36413881d059a070a856c0eb20d11cf639e8b4aa1370bdc137508b8bf217f44fe507d89fa13ec29c8304a0e30cbc6cf9264a0b7102c82d505186922832820c40b060d2ffe0718bfe9fab150424f485790ae439c2888fd4a04f02fc6fe461b850e409c8ca87d3002205041cd861b1f85409e3ea828523293c3e43e80648e871d0c7874fff9c9a12ca7eecdad20d2331c4ed4fc19f821f2a15cc2b90f2d3f3e25692b0884b10943664fbf834e1b32212c873084a200a4b3c41312cd05be0b781431631259e0a08c8f00ea1ab44b38fbd8a32125a0b7c7e9050a05bc28c87969f731aac79a85170fce2bfc320876118e60e4c3c94fb78ec231ca7dac4110fd241627ccc86f10d60f4c3dc8cf49f23145c93388109f17117416584569f0b03448eb4f7990922b527bac27104da0b2411b4f67a10628ec41f8ad09ea7388c67c4f4f91ba02ba7a5c36522c53a962038ea492b7003c009801112b53d263d08cfe914b22947b54f2b8c2606dc37448018ab215344004d598c26164c6ac47b38b1e1eca5aac73f16a93be639f8ef8993f1d1c64f4e5b90c24702218c89f086101fe03f8e5a9db7105476d4f29876e3f3a36ac7e10daa31845db887f0d622ecc39a903905a21e5c67f85371afd3c9619780d1019e466a78ec73f1ef13bee423907c824b38240924ef99f3a3dd24c7c5ef1f7d17163a485c48bcf0bd44c744878bce121a218c83f08613bc63448ef89ae33e746b8405d8e72017275ec0231d7920e626388389dd30fec93d4e5b803e396a76dc7ed22712c463c58b109d47228485b474b8d5e3ed236dc5e51f3112963a584a484231be4108438f8db60e3a407c6ab101d308e2018c2296f7211c5bd4e8b86be4412244c74f09113a1635390c09cc717c4859416f8fd205ba576c6a315d901f617d807c9c6b46ec7f145ed8bda3d9a600c611180137e61178df8937f0de44df4263913a098a718c6971db538b60c58fb89c5311d47c84dbd856636f2712cb0d118a2bc410888ac9c430db48204dfb8d8610b26eec295053a30ec36188049b8b069c36442118f7e08443904d9d8f7e3c743904d8f8f7a2bc2282c4710b9219d42824d5b8f423cfa699c4a11e9d34368d091af152e28148d28d9c95f71eec57d4d05a42221b2621c3090696310a050c4a10ae213d2014c0a102c600a2675c5430a76209a66aca35141a33ec5154ccf90fe1f9c1e54ca7959a1eec56a4c8195761eec5604c738a861eda635cab515361794545848b194d18c60078630805f420c0174c1d83ba00f25d8cbb10bb52f5600b80ec9763175c7fc8852970b1954284863896c7164488048538c7242fc32041f19122220a017c1f1107e00bc51d470b90fa26220f8c02f15a1051603b91d4827f1054444402f805e007409f883d0f0104fe00481450fd21f9c017883f0e1618ec7f186390a221e1c3c689d71b0a04fc4298882827f04d409f806503e201ba385c02f107e0024428870b11052c9e448887e828b00bc004887f111221444278e470c763f8c5808d850f221444920922b02892c162958f2495ef28d43788a3692d32984531896914b92bb644c8fae95cb21043858888958b15ac861402fa3e200ba4ddc7610a323f8c95b912892a3145c4bf4261a21e2222017c01d0012218439b861f0efe00bc4a886bd1332272c4f78ac7157e1bc443f87b904c21b2c54d859d16b2400438f87e7095a0f2c52a82151676317c3f4904902ee1a3a4b4c59d17952546017801d0efe002439b8acd1332272c4f78ac7157e29a455a86f110fe1ee455590010e3e1f9c1e58a550612346410a82611536167425784ad1676317c33c89bb15e1098613088828797220c16c83ca89db145c4c4426185b209849578b43218641a2017cac7157e1bc400484ed113229ec534801d005e1e043bf873712a22a6c36592730b3a2d6456386f1113229ec53489ef13962664566823912d21ee443c871f0e4212b41028ae1158a2952570c30920e12b1619e835d147925a637889ef1396266444483d312d22954184834d193a3b5c0028485249525a689184152091254656387370c1a480c2ed84a1017e1c7c3dc888907a60984824841514aa0c2466743cf962a0a941e7480b831e066408f44ed803a22ac017877f0f02002439b880b0f721fa443c8acd1332272c4f78ac7157e29a455a90490de2400455581770e3e13b41028c2314aa25a41848d19042a254454d859d095e12b45788b3b137704944dbc79d0e0a264e14a87fe92d312844c1864312d22a6c25784ad1dbe029c102817713de26646118a5515ea02340548a3d00de28241b381f3124a012c77449698a264304073851100de2586334817102e6249451e49518c76064c957492586ce07cc18e480b803a22ac017880b001121f62888b2683e307c40f1825724c1202e4448775880e1024824416985f6114a05dc18d067d00be00e80090fce145c0178989010f150c31c402f8a2e00243f3878e803b021c00e8ac5001225443b986a70d2e46c454c866b18d62a2200ec087001202ec41e801d0cd61aac35686a70d2e1dcc3d0887d233a004c8908961001e252c828895a803b021c05d80091e56) (ReplayFast.packedGroup 6 0x90e33a867900f216fc3f682d521de167420a83d31f5a0adc30f8243011a0e045288a41135625d44ec8a4d15e2362c4de883f15c526f676b8a0e870319d433c859d069a2e2472f8ed70102232c57888d111ea04c44de8309051a310c50c88c4851b0e84213828d0701286646588e30c9e02bc2db4a0f81023a5458683a1084d26f65328a610e9a362c7058b0d1bba1e74382424380f216fc3f682d521de167420a83d30e220adc03a80710e6a2d0c0e5919509421cdc2688fb31fa600cc5ed8243148227645268a0f15e2362c76a899187422c32121c0330b3a0d3406780c91dae02040368af111aa2424460804713222e8410c913b1b92090a4c8c08114c228446c5913b16191a9e00b86a70e6920962df801d15ae167443882d50fda31b439a46ab8b3a16fc00e8871082a0b4416a83d30fda21fc656919315ae2acc5258a5f15620c241a6832f01a23cc425085c90d5620063c886ada18e215495546ab803a464c43882d51e62278c4de82d10fda1c4415b807500f221845a187370d4e132c7d98a190f220ba43cc8801201e1ffa353c47720e9007635686ab003a209482440078bca16743a08c7f0b6a393490d8c4f18be392462d8e1d0d92034425781531c761a9c1088006904b007435586ad1fc11a9e06784af095a034457a87410bca16743788d8b1c4a18de3df9000845300cc665401da1061a9c11488a5153619ac11488a51ece007462f80bf179a28f200ec6a70452229454d816f0d4e18dc7b38229114a108456b87e9056e19ac2ce8991163a225c17c801d104a15c47248c5f1cbe473258ec421056e237e56689ef158e26644e58a6914aa1d041848b1d125213444148e4918be47342bd8c6f1c9212b42ce874116b2317c71288de932308a44528ab49253167441a86f91c923e1462f4637845222945688229114a1a9c54d86a715ae1fa433586371ca238da31bc229114a1a9c56b87e90d5a1aac3358e4909423cc416787970a3218dc4c88c5f017e167452a8c5b141245b451e48a591223a92114c8a514f61a9c4528a9b0cd61a9c0b78ad724b23d9c452916319aa2b1c3f88929006e12842568c5f04521cec8cf4229817e08a48d58b890b3a10549388ab51f2e02fc51e91171082288c1a28abf06aa08146c58f5d1b723be28b1cad71156415466acac7125200dc54d84af095a29ec5c491ab14d22b8452a48a5914a33527a5c4af095a2b845134cd58d4e496456b883f24d628ac92e883f0cd61a9c7b3926d145e128401b841523562e2462f80bf045228cc51b84af24e23d2c66a8a389e970d1c8b18d7899ab3e5c18f82b719aa2bc46658c63035e193c6e48e95074210ba66ac0bf034e0f6406386cd085a27d43fd87f9107a3d2c66a52718b3a023470e80710b7211ec4c1526d9c9228ba935c83f02de28a292ed25d24cf20fc515525da4ba1a9c70b80370c3e218433586a7056e05bc7b391ab135e2e2411f84af095a2b84932c83f144d498601b8aaf149612bc2568ae0a4bb19ac92e49afa35a25e44d78a6314ba29042e485cb095e033c0688ea115e21be418588d91e79497e30c804d208949663538ad724b2497c25088a50d4e19ac494525f8fd21ab435586a7181e270c4d252598d4e2b5c33592591156318416a8f31094224a292cc6a715ae19ac92c82d51e62128492ece4924b949663538ad718c2496470b525d8d4e385a92cc7e90cd639242508f31059e47564278790a3a30d345d051cd8b3a2b1c55a8a55095e1b1c3668c5b01a2194471d4c6f8ca231bc6274f25a3a22a143a98ab89253392454d48df98b603440678af111be24a405785b92436123a2d4c5a910660d348ea8f249c4b12b406880cf1c4a3a843ce81e90e09129e2be84a71892473436647338ede1cca8efd1df150a1d64561525780ea01e45a18d1ea4a31624410524f844e4342925c04b04d549063b3801c845310541148344a4470d9402590b285ef0bdc911523d8eaa287a91ccabf178e2b1a91bc0770a2e41d28ddd1bb11110dc61b88268a4532b8c51d4e6d9cda27d2687cd0f08a535a61b68d68853f104414f521f8542114a0d2c1a519e1486e29585250d8d3ece3b78fb2a41312ec23c520394721d3451a52018f02013427c51ff880e1fa444251fb92ce387a5e2ca8b15362f1455f51ef94b6298483d8a5ca3db344443f84091155479e7f1863b099a064c5b04b1d93962ad45458a9b159a2c742558ce318ee15f43de84d70d9a05e407c8e3aa3cb0d7c19f51df8e821d1c54351d795722a0c549874717bd47561ef8af485fb0bf40fc8270a3a31cec3a38a82a39b069c74a49a58fc2269428c84cb1e622ecc1678c61101a1e424d2d197134a0b4463051cb8eb22a0a8e4c74f15794706566874d157d315e5668a2318ae29ea8dfc7ed10e246ee43f8407115546de5198a39189228b2659c1b519650c1e1138306a35f03bc1a24027801e004c01351a18fca3eca8ced04319f9466e28c90749d6329748d68a411d6227e28cbc7e50f2d465600c801109961fb41155193882221c28c4ca7b07c229528c2c5690ada1caa8c1c2cf05a61cb28b3c27f0f4e1e426b5c0611ad5457e28b87e3168d45562b3856318992d0e8828bb316861cb289cc013002242da887ca931582468c72451058e6240f439551038fc63042875c5670ac61caa871c55d0dd943760e182a10556)))) (q (q (ReplayFast.packedGroup 6 0x169c6118c1f24bd049600e80710066006c01c80fb1c6a46e420b82b481f7222464588828067006c01c88610c3e03ec019877500362a6c07d801b003a187c4308039006602042108ad70072006c56f8ac70b3a2ad453486751712200400e861f13de2b3452a8abf0016362c15c88df117a2bc449c85051fa612b468e83091a3204943ce899316910ae63df89688103225c64d403395ae2a6c56382b914f629a4019834d14a900ce2ce8b8914aa00cc33a800b06120f5466e80811dae0cbc10a821315e2033c47886791c0d0ae65258aad0e760ae207dc01b007201c400e8d1f0fc240e443f83d3081238d445580fb0e5a29ec1028a690da7474452a4381a0f22b8c7d140fb8fc21d9c3b4880d09961e44798802783c208c200dc01b0fce007428b8e4710fd006e70b883d0702006c41f90b08037007464a8071070218c456f8039003600bc44180fb004e133c36985f50f72325483d9001040a0d1406f861910a641841e684f525c91b4e038921681f700740388631047d009e4288fe2803700740388631005e32544448e35003646e420b84cf001e252c83a883d01f6003c01389430d4e417c4ad46319a3e1f8420b9038870320f400e838103e220fc3694381803a325431887e115be2b5c01c88010f72218430f838124c9169e7f18ca313050e065c4859d0572002c2d383090702277c53b8a7514e619d468c8fcf2002085459d86f11b162bc44db812487032e2415c85a70b3a002c1a683d501020e0411f45a78b3a002c4ee8a6314b2298433a8fcf2002169c57a830d19390ae615c8aae8c6318c400e8b2700e200e420c885590fe203e4288d848d5720fc5144631803a22221c0c34d0cea2e242d38ba10d56085438e83811c91169e1ea83dd15e22354036891711ad0ae652f8a71114a24ac184834d042a0cb2098c309065e033c45b85a711ea04c4146403980e2007401c8631057247ea318c5b11c3e104c646897c85731f9c28b8aff0c821d8409d8f0e807300e400e82b90fce203c66642b98572104c01c807120910bc643e8668857300e400e8e9b00e23cd4824403980e2007415c85b10072448420982f08b631f9c42a887e85e33cd44448c8d22410ae618f840f1e6a43ec2d88fdd163614440a0863c807320f44d587e70f72007464a807105720de456b88610c3e2b7c40082f1082600e44a542f1803a01c415c837910c2187c441885705e200e67e78b890b3a03ec4ed800f002600443188675001600e43789001042a2bd457888d91e35215e4a582f19f7a0504647806f25ba215c17849ab803a25f443f885500e23f8242ac51715fe4b7442a827f0f250ae668f87e1082621fc81c851722be254415c48259c42077411b45a79192231445a8825019e169a4d2c7d7112e21fa33ac4af0ce926567358b890ffe1ff476c8e9492fb104c4444969842a400200dc4172372459400d403781be4792019c03700663cec4dc482591a222b40678f7c8ceb19d47244801806e00cc7e989b8810b0214565923d157502160428e7d144113862708acb15761d4c54344e1904a47245444071a10601c2121c4071f7501c60388ad100e200741218a990fd225a4688413f802e2002038c97d0fd2090c0388a9b1a223d2400e816f00e21fa44be82431536344443f8995158e29a43f48d1110fe26540178e3505960b541e98887027e01e452a8abf14f6478c18486f10e760d3419780bf16c2176c26684e909c209ac803910c932b495c4068cfe92fb00743f491bb00e300740b787e910fe01c403a80790d5b213c915407180e21fa4444887f05a21ab467f407180ea466c038496990fe0b448ea4955945a329451a48a594be292c1ea8a70904b1d348e5480189724312121cf67003a090c41287df0f4233fc44446799c460a32121c801003a05bc2df824315ae0adc43088250fe21f7c443813f19aa2b1c4f7899913962ad45348abf14aa29ec33a86790e763f0435548718de242a2412c243003a1fa48dd43298b9a0ca4391400b8cf2002a400c2430b7e00748df887105aa01d403c9257181a2692121c01d1002090c45292668a0b19e4378859d0b8e033c391850515e9090e41e82430b7e05bc7b3859d15ae0adc00e88610c3e2b7c5c48e5f0fd204fc495882513d62b0c5328a51069a0c2466e838105ca1722412c61f10c20adc2df8ad7048605bc7b3801d0fd204fc41f8824870319d41ea8ae100060e0246bcb890b3a16fc5308a4111ae1bc46c589691e360c2c7cd8ea10a0b1214282492b8b3a397c5c48aaf13c6297c55692610de217247e98b5912a920965c48a37146624ac4ea86750cf2108457190790b3a397c5c485bf00da2bc44be8a35104a289a4bec8d712d124ae2ce8e5f0b7e24ac2e48f4b135d20961ea89aa90031f7c59e46ab9f9e2b82353d06122dd16a63f4813e85cb12b425785a91676172a121c5bf15ae0adc03a8079003a2184388887123261fb46568fad05aa0b442ce86a721de090c5398a7113be26cc4be8a7914ee1d346c58f310942132c2e486790cea01b457889570f9a495c3c890c70ede1e640a58a130ffe0b9458642438b7e1fb400e887105aa01d48c986a705a221fc6568ad70d5620941218a671596200433a8679056e271c4f68af100f216fc3f682d521de2af420a8a5307a601d403891951f6628841a489c7132a26ae2ce8d8b1379) (q (ReplayFast.packedGroup 6 0x12ec33cc24f0e6118c625f84e78b0a13e2219c25d10821dbc1b6804b2122184430984910a7e00ec051883f079a178c05f863f0ce90f0e12e876f020e0db41e1831d1c4210cc2248c60878709743b7836d0096424427382f5049e0f0a273c76f04de089427384090336347a273d11118210f0e868906901b23ec4037425d8c620db430a8613020e1844085804b078619e4448831d0036139c229825d0d1f2b4454d8ab5155213ce32281318cda04c2273c01b0cf22244331831d03f2249443d8879080e1024202843d20d2463c289817509e6139c032850b0add19e618e81f9124a006c22e845705ea0ffc204840520d2463c41f866302ea01942c289c50fce142c837856e878718c400d86110c26178c05f83c30ceb2a6c55a8f41155118c63088613017e20fc2d8d0371569169e3228aa88a2713a41378453067608da274c07900ea0bd41378bb308a5136e1b6804b1aae13f427d81bb0a72113e880917500c90a3611b807900ea0a32222cad11fa62a6a1c9c03b01e60e060f9821f04d90bc61e6823c851b133c00b80f2847b1504842420d81b206d4693420b99fa089c821416f85be0f5c0ed41318bd233948be86c708f634ca038c5610ada1bb201cc5db01c200e200dd08300e204c400d87e71c622b42098c0710262006c34b887f11061fa470f820d15a104c6038801b111e2b42038c01b0d2e082c5c5807080e71e9c4cd881e80e3006c34b820b00e601c45b98acc80e3082c00d869700e201cc53d8775110501c6039816f0842006c34b8c970d7a218430f8ccf14aa04c41788ba500e202fc7538ba916c219043068ff882df05bc039c01b0d2e20fc039888313ae083600d86571b09082e105801b111e28f4420801b111e1a5c5c287e7112a13b2105c01b111e2254566820b041a006c34b85a9047a0a340758038841b082c00d8697111e16a411e8ac715361b2c82483930036448c3dc8417111e16743a089cb13de1a5c390871f07020814250820d22b6169c5118963147a0d7480f43938de2467a1c0c01b22461ee420b81770b3a1af4430861f16b21c8434782051ec2317a11ecd1f082a18c2105c01b111e22541058acd0036223c52a801b1132223c53d801b1132223c0b7861f047a0a3405f82f1869a312c534428d80361a5c5d48b610c1a1b7c7f184cc847b1af4430813194aa2b1c54d86cb14f627bc4cc89cb14d21d042ce83d5069a0c2476b8fa3065e085410980d1019e3a84724868f1bee3f9c7e781310a5a14bc8f4420b803622544478acd0036223c0b7820b00361a5c6d48d1f07a6223c44c8a5514f629a4545834d06123e8c6208205017e3cc45d4860f0dbe282431d80c102463a9c1468cff0f3208f44148c31233d08f625085ff14d2272c4cc89ef14f60e1451e83a310822afc61884891d69082e00d8899111e05bc34b8d1f1c6a0f4c35e87e114aa2a6c3658a7b13de272c534834d0b3a0c246218fa318823b5c10280d11e621cb425084cb0b921dbc51180811bee153474c416f82de259c82441259fce11143fe408185d2082c71c842c80e7006c34b8e3105b2220a038d1f3174900ce3ef850c805f11dc265401ba106006c568801b22a100768958f5480370074017801b00e22b140198b87160248dc09c82f080e300cc017801d00e21f9c6ad8ccc80e300cc017801b0fce145c5c38f351f722d1c09d8143072601cc6a78b0a806720f4017801b003a2cfc28b85b11d0a20fc25084bd1466255451c402f803601c400e80390066259c092802f0102105c075888301f62f345b085db108608f427484db067e0d141b0844f0466067c0ee81350f5a1c3a11ec96701c214145b091e713761332040c081006647c2073c6030bf62802040c01b0066007482e80710072259c092823d081202041c084e90a2634443dc8adf20ca48e425080e71d0a2ddc90090b70a22064c4b0863a89d318745d8438192ce03842828b6123ce13343b08c7322510ad63dc87d115be48e211ec03300360074038803912ce29a400d801d00e200e401980fb0332176c4b38e35024a2d84266850513f6065431d8a090c821444334817107a613a40178ab5047a29ec8f182b506df07cc51e42b58da606bc1028f8d085908f671a908f216d049600e8071003600e401989671a3e1f8431883d3081206640c7819523da24145b085db0c8218ec30e84a10a22190c3348171024a423c8a982b510822a2c7e5823d14d10ad61108f08847b1c340288117068e0ad45218a1314e608f45d042b58da62afc511823d891608f46f8412587020dbc1028f08806720f400e801b00e200e4019812503322d842508c9515be19d43dc82b48ceb006c00e807100722154019c83d003634443dc801d024a3254038803915be00cc0758b61094220fc1a282050e4a28da0f8cac320da2ae2019c01d003607c40388033007219d45bb80bf01c220fc4fd90791452289c6208a2a8ceb049400e8c9515be006c68887b909420ad641f82b48a0b038476942b5946e2bdc38f4125803a01c400d80391a3e203c36a4039801e44e2019d2dd0f6209fc1dd8fd9161600cc68b90b68067104c8e28013216d006e7b3801d0072006c3f38f350a2e25443cb9067002a48da00dc01b23e2006c01c8071003a00cc3188125080a020444487b915362b1c017859d15ae2b7c8248abf247231ac80084a1040a) (ReplayFast.packedGroup 6 0x36c1278107021608742278b7908aa021c45182d70b1e1e94410410b80fa1844309802d179a021c03c82d705aa01bc44441078022029c06d824f005a0db469381b500fa184430983ad086a112c5bc808700f20b5c037888515362ad452a8a6917da2b5206dc02d06da349c18e84471c41004603e86110c26178c00884a10726006c54d91a91c910046420807d05e20444059821d0216004403c86110c2618542f1802d06da012c06d810704de021c71081dd179a0c5c04f88a3188d0bc610e810b002201e403e86110c2618542f1802d06da012c420844f01b6041c031858504de021c71084f922120774178421d805a0db405b81bb1a4d042e420802d00960db40da811700ea01f430886130c2a178c06d81071c42021c18b84031965041e06d82dd06020e4c56f801b1536167456385b908f613e45668571194e200a043c36d00962094137401180fa184430986150bc60db402580110166003c420844f05ea021c06dc0090725021e007806f04de40f416780870b1e20842a084f8810f0e4c35380870f25004603e86150022036c0049049005a012c1b6811705ea13a418b8e2081b701f430886130bc60e4a04fc36d00960bf404f80648023012c1b6801100fa184430985e30222210422783930c26184403786150096002404f86a712c6124431c853b09f1027e1b6804b0602163c81f84f9092200f203ec02d06da012c08e8c1501b635a405380b3036a20fc03e809f0022041c08584330786420c004821c8867042c04f802d1ad206d4025836d0ede210436f801320890f0e1e1821d9d3e13ec83e853905fa0192085c02d00960db408e80b300fa35a40da809f0022041c41f80a701b6305401f84bb08ee042c10e83c38efa0f0a10ec02d1ad2012c1b6811d0166036c03e809f036a0044083803f097611dc0098ecd05ea3a7c7ba826f03f240f416780650a7a1e4a085d083001218e48318e9e820f177c25c876a813f01f40168bfb020e01f402580db013e420c004810b05f601942c28509241e13fa085c107005a012c1b6811d2106002405980db04de38840ee803d03f212dc8c08064820f036c025876f097e13f42c2806501b307e417d8e20813f420c41f802d00960db408e80a7182a0f0a03ec83f005a012c1b6811d014e305403e8d290ad2157c3b7877d001213dc23d843315a101f60168d69036a012c1b6811d0166305403780112582012c0168d69036a305403e401183e60874008407d8bba01be35a801b0d7500b641f809f005a038406e806f01b21df4004810701b6051c071836d0096042c22282f505aa099c03e81f300ca00ec24884978a1e4a3a222d069083e12f41d6839b04fe0a1c032803b0922359a085c407209e41a206dc36d016e06ec6ab409f805a038406e810706da012c04f80db097213dc8bf810706da042c6ab81bb089d042e1b680b70206042a06dc03b03e6087483484bd09ee157c826409f805a038407180dd00de03643be80090ef6041c1b6804b013e040c0dd80db20d2113c248803b03e6087206dc07901b600642488237087701f403240db807624941d6904f209a2b54855866b247d027e01680d90eee126c23d877d00de0384004810706da012c6ab80a7016e042c248809f03e608748348ad101b610ce55a85fb0b720a362cf8aa881b71a6c06d402d80de03643be800906da00b406f8433014e02dc081883f0876125c222847b15a22a6c2f4828c892f161c2c690690802042a222c04b020e036441f877d017e13dc2508444887710cc053806f01b21df400483c2886701bc06c877d0012041c05f836d0866355a016c06f01b21df40048107017e0db4025802d1fa210ce0e0883f15ae19d2004c01b001100b606c877d231e01bc08380bf06da012c03b8075033206d40cd8d57014e02dc0858063005a128426e84e3099e11dc219854308761984222443b8032421424b83b90cc510ce0cc810b03361b9c931854515ae2c0c1c9402d8332042c053877d005a027c24884f70b1a14ec2989263107e0f0e56b8392805b0664085819b0efa1ddc3bd8019107e036c56b802d09ee418429d926307272ad407985a70b6d00b600c847b079a00b49318ad7051b16e4079c59f0b3a2a3a06dc58d09ee00b437340d980de041c02580d900ee038442080db0032411a06dc0d9020e0db40da8d57009601bc06f831b1ee903660378107017e0db402580d91aae136c0e080f320d212f469484b70ad60e4c00a80db107e08dc1378451087622142d840f3820e136c037836d00960bd4710826f03e6088c14680dd0972175485b40d980de041c1b6804b016602dc081825d013e036427d84b7097241a407982f5104d097600c81f31082300c0088393097a411206cc09f0922440403282fb0a2501be083836d00961dbc36f806f20d212fc26d84fd016615845de8bb501e501be3b7836d0096424408380d9033206d40378d57097602dc27e84fb0a72042e880816900c9041e1b6804b04ba1dbc848810700ee1a5c3699100820f012c1b6825d0ede1b7c1e1810702161844309861520d212fc21991010e1e19e418e470fa2021dbc36f9069097e210461380f3002e20fc24e845d09f21624451443384ba1dbc02584330c611b7e11282f504dd1b4e06c806f0976460234bc10704ba1dbc1b6804b2122042c18e84e920d203640cc806f08a6))) (q (ReplayFast.packedGroup 6 0xa9c35380ed0fca38da073c0e724290a9e13284cb0ede17ac2f182890bba03a42eb819b08120a9c00a853d09e244c43c8453d8d4e08c494544cb8bc60a242d385ea88131d9c1e042a78bd6178c14485dd0bae066c13282a7009a0f043b184090a823452204c0170336127441f84f70abe44c473243c1a30a4412153c0150bd6178c14485dd0bae066c898872b0e6a1dbc1128e6f13450a363f088d71e610a262f584c104cb453450386011511096e8a984c90d4e0eb41fe813d072d07ee29b8d7f1379044e7ce898a807b20fc0fd87ad001e0d9c4f180a7016600f40898973107608840f981e3054e1e2c14387890e5a1edc63991b30a7a096c26490f104ca178c146831684cb03840da85db023e067413289de84b7132c2b48a190bc649fc8d8411393c60c6c089425783363f42089c03d098a11dc26389e3107e07ec3d6836704ae1ee43f087e50e4e1ca4353826d04d206d408982fb0f6e31cc29e8e3d04b619ac3738a9e84b742ac1e0425786ce00f426289bf08ee131c00c89e3014e20fc0fd87ad001e096c39689890f2e25fc2a189ed13be0bd413286a7051206d471e839701e6095a12dc03d098a089435381b5137e11dc263801913c6029c41f81fb0f5a003c1b389890f2e25fc2a189ed1c0a38f4229839701e6095412bd18f023e178c18b403d93c602cc007883f03f61eb47ea82570fc61cd41108d070079095e4f180b3014e003c41f81fb0f5a3f541b38a130e561cd43b682250442095c12d803d13ba1a9c4058983036a10242f1845d1146183c50cc0f3062d284e4f1800f107e07ec3d68fd50f0e1e24059831b08f225cc11081e294031f8c4fdc7e50d4d278e41f81fb0f5a1e644f142518e56094439a49e386ce0c740f2800f1076278a4f6d06705a227ae1fe86a693c72b445458abf238237821e0c86b15a907ee030805f078202dc0fd87b693bf114c087826693bb089412b8cb30d4d276e2f085db098218724ecc19d19a5271e3b4830104d126fe89b9126937b1e1c39549bb84f62b524dcc7cf0f4a2084298878e936f1e942c8881c936743a41fe8458935f089c3b48b5c93571f6c3ec86a6933739bc2f04993841e33824c8c89f16de115a4bec7d9112e325c80c8565251643f45a24969897e270a4b3c76904610dc6925837092c70a841814961958629449138a1e847b0064031823c92b717dc644494b94ba0c24523494386be369a495c9b10b86367a35ac61300961ad201fc4b9007d237e4588e0908c216e246cc415082e493c35348d79c0a1e5a0e3c04b1b6e038c6388191038d229643582c510dd21f61b68b8e90f317bc3644857971a1a9a42ac59f0d0241fa429c4170d4d209e0a288810ada220a412c0790839203e439886f108e1eec5524801a0d61c823bec57d20ed1dde694907c8eeb06bc30386ce8ed719c4697470fa43616d22e2cb7901ad0fa61a7820f17420f9c1f4830916a64aa42e246df841e0d3c3a4872110620cc419681850dee1c947308c9f0192033c75088ad1c96394a369c5a50d02054464985c88d770e2c67c829104e91ad62c9877b09f91a9e35389d681bb2d4c3a085a5185e12ac64c868301b91a9e41f90488d2f0c043bd8d028d1f19ac4d846798b2613da33ac8470d022f92318c5030c51185602f827f218d17c61f08cb110da21cc05f88290cd634c438f44478d7a111c54d425d8c1a2e8a06ec0cf16761c9439187bf1b9d01ee015807b04cd00fe308804b06d6038406e825d007d16ce7d18a69061229522d8c5d5033644122d3c5d7230a44140cd85dc8a2702b42db44e98afa1d446ea44e7979e2414070912e88eb36f40b9853f08ea3e2403244dd8cee19b452b801b1491136e5278a570f7632aa267c3a3132112de56a86711551126e8699068888f282453d844714a9112e2b2802c888f2b548d48e6317c5111669586648867380400d80f287870e6c1ca81951dfd0e4e53e89bf24590c5e30b85b8859b164416642f18446403216bca6514c22f24531424f99ee48b4436423b94be296c6df8a64843b03242f88f40841b260c628921c82231e6c7fe410b88c212c206dcb490ffe3fdc14a823b2259036655086451559027e55486451569021e8458a810c02280203ecdb706820cfc34f869b176500b60cd806e802322f4499859d18ba172466580030965003e1b6804b005a0874008876f0dbe42440438065001e0c047018e2100fa36b40da81170166027c25d8c1c80fb163c31887d90a822082007c04b00221dbc1b686df00fa02cc1068d23001d01f641f821d010e0194008836d00961dbc84880d900fa12ec4b140d98922258a03ec83f00220db4025876f2122258c03e804b00221dbc30988410d4e4822043c0110ede0362008c83f00fa1854308821d0c26178c016836d00960044053844f1a4e018c0d081b5010e042c06d868f21b6466206dc011014e0db4016807d0bc6185430986110096210469381a10216036c0f28adf158e2afc55a868f0de2006c38391a90b661b22043c02d06da00440538d27034201f430a86110c26178c043810b80122ad4083ca9b155219145f94087805a0db400880a71a4e06d410e844f0096036c0f9808704de0bd44b18491020e004a043c02d06da00440538d27036a0874227804b007a12440438bb3020f12dc273408780fa1854309802d06da00440538d27036a) (q (ReplayFast.packedGroup 6 0x28c451488730cd64b7430a827f07760f0a77cc69d0bae438c8654d8f8f7e363a77ac2d923f93b4e440887f08222922286c87f0a1a2922760c83f14a90efe0dc845708b60efc1814ebfa106210a5c7cb8f11053ade16e88229a830f946a04eb580960e042c986131ab213fc23980b3256a0472753c69f1fc93a7e39182c30e3d1eb635787ac8dc3228418085930dc13a6e44a8cdb1d0b292443f4e7d87a64b0c7a6499b989a2e8c074899a9cdf1da4113872e9cd7010c6d2499b8e5e08bc4cd4e658d521a9435349c783e6271a2cac3651cc90f062ee85d701c20f0229dc53b0b2939960718b7e9cc7184c7cf4e5f8d163fca729c40108061a9a728d1371285392e450910108ae11540df8e4785fe019271eca4911091f5e44b87d7202d38e671c8193002938e69348193002d30b644c8c2c9c6b13242eb4e3181d2176a5e9cbd30f8a3c1a716d043067938963b780089c434b542de407d8c1e01f270fc7cf16ba01cc7024e118ed20c047e688211142389a700c68707ca21ba43ec1c1114221f203ec36300f9377e250917c9bb706144374dcf8daa31842028568950f15945434d3787be068c216475d8eba330a3a7c35305d206bc4bd90051dd517e633e8fbe894f1d3c2be85f90cee3bc472484250d9a129c3e181a711a20442590c4c11a6d1c6e418871b066103960e0836308b500ce01987d10f462c8467f80e50831371641588291b132c146c446ab90921aaa2f8c7bb0be136fe005882b1a8504966fb81249b6b15f461c88051fce0af44684dad8e9e1e740f58de09b0f40b46f582231cdd31d618085930ef631d26c2c69f01c209726b3c0a701491aae35591c29aaf1f1c6ab4d65a24e089c3b4904299db0f946764d5b8f86355e1f1886c9a6719f479986c8838f0d9430881c6860f012c1b2876f23420c1a42bc88f10ae4154698ca49110534ae3558a689a47242410c4cd391322c021a4cab50afa2b32040c34901012c260108b08925317a449440db80b2036a06ec5f301b9284e3788a1290031bc44004bf1863e2fc2608c5ff19a50a363f0828c87db21241f64bd78c0a2f5a4b9c7e118211ce63e789c885731ce415c41478fc21e3a09bc13712e504f609e897281d303a44b940b1816225ca059c0b312e5050e0a18972811b02344b94017802e051a00ac015028d34761a98eb69a2b12f430885de9a2306843734cf78b0e12f427a4cdd994e1ee468e88810d3a22aa66bc69d0bad33563228dc499a7167c7084ccf8b3e192c29285b4999b01e403a806f0b512b8644c8ae087d3212c1f44ae1a0aa2b82665c6831967034462f4cad95522ad43368a9a994721ac6ef91da82c305ac0b085b0993f462456a4ba5974a289a64dcab514f606bc5044857a0aa105c42b47458e8a330a64ac7bb1681300e22e8c0308ad324e5f28ac6991b2b54653886c988346846204c8ba10628ea09cc13912e532267bc8a6898e3176c2f0860d099931be4e98c6b84be1a9a62dcc8f227a2d1a628c8410f531ea451e4c4f8b3a17a45c94c478382184c3734c41a2061a9a5fec60d17f92efe41985c18bf616da051c3f91dce02241d98ee908aa115c6aa8963054201945df901f014625cc71687af0b820dd2617c33d05922b82552c5bf0d7a19b455291a4851b25fc1464c2387e2351443941b18bde392467288790d8e39340d8854b11ee307649684b2982f20fc51c4c15814e3afa601c2cb222505560aa815d10f101f6071807c954b006c5524b098c56189c0a6846316112fee05f8f4c97e70ffc22b4289898e0a225dad13508061cc41e0833b223d2ec60d686cc888f111c55a4ba594560f8451f44dd949613745234ba3898e1caa5c7c4130d4d2e3634e887e97171f0c8f548758d5e21d25abc7e70fd21a9a4e2c22116ad209e1688e37005e465a2b4cc610fc2325c0ce806f104e27142b48c4c96e73b044298b729713197c5b74b8585f2473a019cec116e600cc4294b779e8a28ba052c0a512e52dce7b58a491e850396440819d10fd00ee072803a96c30ba43f88a2d0eba46da5a1c1c111421172598c03315c12c9e17c840708b51c9e2a18dbd0e4d2c762298b1b05420e5258dd10b0679205e33083c5102d2c2e17c918695c3305c5768ae09603070430986ee95ff0f5c1ec83a12239069636481a50d8d2b8e44f885e95c31a843534ac5a0a6415466b86a6957b28bc6c38677151f006c51f4a87833a01ba540c1c3104129f61e990f494f309cc3dc90c6816b02d44b94a498d42292253ac56d00dd299e22b845d05960c0a524c6a30d4d28862b4819b0d4d287e11387692339202640488070dde06443724a198fa61f543534a138e721ef46ed87fc940f1bc437a8218904b01dc41244839162120c58649e38f22159c3ca49df8fc635924eec7910f2e14dc28d49bf90fe220466d819d0d4d26f61b08bbe8ea3102c77a424785d21d4412349a380ee01e420d48d783aa1ce4378864b0c9a036c755912d0e0d036e39c879d01b520ee1e98cfc90170e6c1ca819508391ede20984110d4d1eb635886a68eeb28e44fa8a33145628b43b6c57d0ee91ca6516896d145d1c9e1cb922f02ce0192300cfe3166225ca2d8c2870735169e52589b114bd0806450820089971bdc6da4409898e0a9e2eb869b051317742d885d6831b063437340ed81ce17ac14485e30bba175c0cd86930d36) (ReplayFast.packedGroup 6 0x313c43788a5064e236a413c9a308360b644134851827202923becd2b10962aa2271c5e90bfe29fa06cc413072a09fc1cb813300ca3e246a988830efa214406c44df90521c8206cc4131a2e04f40998b030f1e220c447888b0fa21ee40c98d1f003601d403b883d107e2b7454c854508f2022c60d84a109be138c51b871f0de22a845498aad01b204c254cc01b08f611cc2488d6f164a03cc2da8a9915462aba54cc72915132af4519477d88260e5c1ca8f891a2e04f40998b030f1e354c441888f11161f4413f80650326006c03a807715962a9c559885119a211cc2488d6f15121df454c4cd18b3e2acc2a284790116306c2508a9915ae33427c4c28704fe04f4099850f00c920de41b915091a71dec7e644dd8b32137443540318f5a45ca00fc863003e00c44694f858c8a33627bec58b0d4d3be644c8ef8997732ec1974d4790de21cc4168d469ef302fc12e4e83913600cc125c8951d36336c3ee824a9c3f04dc0324b2f86da3a0a22cc6e308b127be1ae8227224e1dbc821486390c627ba40fc7cf0f461e443c7881f103a01cc163855b0a62070c3538b6f00ca217c0b38b2f1c3d398615d82ea841339841048bc30aae12c278bcf170d911b8e0dc86e3143246f27b5c36916853d5635f8b789ea30a141fd83949e9714641ba92071ae93cee250898301493cd617d80649e2b1bcc41a4f0f8d3a22648ff8f0e9c2722643f08e129e1f22648298aed0d4d3c1e5938a489da71bc45494e91912a2bb450c8e139d4a3a126f6c7691f9911962328dec9b470be445081c11686116c6de913e8a43018c02f866688df119c3138e490a4211bc2a8848f1b4612ca6f4cde90b75381e18e884103fd342676486a699cb05045974cd58aea19bc36340098c2213dc27f84c1001132fe28883f4997b19cc66a4c6f8dea36025f0c0e3068a08bc5f086a69853476493a833e97c3183c75345e5997e285a050cce50bca11ec36380a11c910f561ea879097530b242294353835e0d4c07f43c395e60f0a4d9c1b9136506560ca801496c32c542d84b358f221e542b3851a8fdf273c3f74b1b872a0f0c40582d50e592bce1ca840d08161a9a063c0c701862bca53ec07900ea01bc8c948d991b2449a4fdc0b3014927566538ac692ef29a452a859915a91dd60718da71e420a1c94a8d15227a40ea3a7ce5323b21a9a3a4c0b501491cbe637814116691b7e3b78c2481cb10141b181c101ca115c1558b1a852b1ff44028295057a231a33fc67f0d062352304c76f177915ce6478cf522be05044fd4499908e43ca1ead183213220820f7c6090cda3d0407b887883b71e7458340c5944e28ac8288a0d210628ec0628a37041e1d2451e81ef14620f5451f8ba51e0e076c2d78f4523f228cc3d18a2f106241e44d48723066642ec65e43d583de28c451e8a0d210628ec0628a3713ea289c515905109320f52251c87f110210443d644998f72283451b8a2b12ee28a424c888f1da5126651d8a2b141a28cc3228c630cd62cf44448a7d14710f563a48a27041e27d451589d512e2269c36f8a2f16821c9468c88310dee1c6c19680c107a60f7445890f91d2228cc171c64518c507be0628a37210628ec5138a2b20a2283400d8a3f14562e943a48a27041e27d48fc882d10622f8c39183330cd6128405f80c90bc228ba062c0c5147904060068d1e818b03148418a3b13ea28ac5138101145e310c51481ef147e2e947a241ef83de28cc4478ed30fd61fb4125ca49171d07be51780c9157a317a080c0c50c3e420c51d89f5144e28ac8288a0d13aa25c44d3810114720ba43ad81ef049628cc24c81af21ea0f7c1ee83d512f60b8c251857302b2192485285b68ae73bac67890031985128e260875b052e081479842e393ea28ac51981af147227544b88b610eea400c324874e8497223c36a41ef9456420c51d8101147228343ad80c513ea289c82889d5134e28fc5d28f07108e437c0ed87b90f861f04519886f1c0219ac0368903049628b40218be12276319c0f782050df61e14396424b8982097478a8734820303148418a3b13ea289c5159051141a040451f8f0703b6180c3dc8a2b147e211c5d287f10b7e1c444ea89a7173621bc7008905145a010c3af913b04960b0c870424b808628ac4ea8971134e092c16f85491c25076e6028a2a8203223436a40c5a106289c5159051141a28c40628a2713ea032451d85f7003628fc78387b914562e944ea8971134e199486f8333105a20c4419830d040a0b0c5c98cef0b9a2bc446884a111621cbc23084a30e6e28b49208763147228d417487031dba0442062d083147628345138a2b20a228c400d8a3f1e0e1ee45d289f513aa25c44d38a2f001a437c61481011466126487a81db14720b8c48280c5145904063498ba9017e3a4c197924520f1031602181af03b603fc08084290ae60b7c06080c502b2381a614ca0d210628ec5158a31003628fc0068a2f144e414478387b9174a1c444fa89d5134e178c7878a2d00861d7c89d8f35147234240d781db01fe15cc16f80c5185134265188a2f0f72006c51f8a2713aa269c51986931a121e4483990791b2e351477785590d193cd65158a31003628fc4ea8971134e0ba487a87c10f8636ac76e8d370d1a23441cf88c51ea2365a787c9050c1a28e487a8a329e0f21845d2886d10c22e944238849147a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b62c4856109d9139618286a725aa0be4409845c8503006c07985bf1d822ffc00780f509421304420810719ca0a02083cc89020d07f6004883f108a006c07986110b7e3b045ff800f06d203d403181fd11460ab453383ad1912175c25084c109c90fa605985bd023507f603180f30c220da442292410b1e07f41d68ce51e0e0a0473284f50a7e4a320fec0f309ce006c644858f108a490400d80f30c2216fc7608bff001e0da407a81fd02360fa427a84a109cb210408343e981e6038424885411c4107f62c788452482006c30885bf01ea210408384a109fa04142ee410790c6269c50e89ad020e0c242cc89b107d6025477985590002364a083ca6314c2264c508409590c6269c184859913620fac6cf8ecb1de615646c9806d012a243435d4009907e211400d80f30c223b04007810707d213ec25084c10012040c4208a1d135a176c3478d2a801306d407984bd0d4e0be425c84c10942211492083e90376006c3088ec1001e0da4004910100ca0c7486481f503fa34ac2de8a1d023a139441087b90b3226b2004c0f30982128442283e903761844760800f0b1e186c33585db02120024299853f1a95186e00d88411a5628744d889ac89f749041f4861109f6163c27e85818212177227dc1bb0c220da4880866900ca160418e81f50bba042435f85bd170613ea2c0c6110a57040c2ee43e9836a0a047958e65091d0a061d684b9097a1a9c1fd825f072a0a040a14107836a03cc00d883f06d2211445182ad091e12f41f481070d4d123e30885d687d303cc41f801b098227544bb42ad81e63994335801b107e21144518ec106d2041c00d89bb136229a2083c3ad1dd103ce41f8ec1020e006c007836901ea108426882ad01e60fa4233c89700360da41d68b7d07fe119c6aa8455036a0bfc00b801508df02cc70340f3908a2b5c00d809f084203cc2378a69075a0ffc1ca82c708a606843648b22858f0b1c4b1446f803632b21f4ca6901e732b443189a7013e211456b80f31552288c54d89991c462ad2156c863134e006c079800f06d213440e086131132304c23382ad0efa44042c68a691d02334c184866b0c8620d45548a231536266436583e90c5647a4096846e855b006c5338c03055a115c290920b14921ba2233c3ad17e506c62f48a96820f041c4958ec117fe003c1b480f5137620fc4228ad709a206c41cf9101075a14448e1848f08ce0c24534448fa386190c534830907d626c41c2866b024618f20d8c9a710c61344210861b108a2b5c0d88a9b0b3a2fd42958829105a2c8c8e191a9144640dc32786511b7e308c0678761015e16e472688f911a238ec493893b118a1b3424781eb03b6160247ccce50a8e339c35381a11e0d1d864d3886311ba238446888f91c2914ae268884515ae108430d81b11536313c6778bf50b3a21043b085b90a5625441848a6919ca39fc15b88a50d4e19ac6ae4e7f90c6269c186830b11aa2bc47cd88df090a443a4a8c863134e313c6778bf50b3a3b2c79e846511a222f457889271266123c70586f1019e39fa3b0c863134e210454d884515ae313c677859d014e056c18e89230ec23b2c79e88d1117a235446e8933120e02bc0018e1d019e468c2e68331140e26342594761934e218c0ad830d061202bc53488dd19ca0e5446883d307f61d8445241b1884221040d8846710660c242db8d2b014e339418e8923072a0f4c1fd886f0ec321b4353866b0f72254487f461b908a2b5c3218761108206c42338833061216dc69580a7063a381c491861b1f6e48ea0d8c863134e20ac59185b50b6e46a45118a9b13322afc72686c91cee36fc5aa81530361119e55a8a9b10c6269c7658ef3090223444938f3d1efe16745fa8c530cee119c76c888b091d2a7e49984b2820f24ac7608107107e2b52083c0f5084220fc4d3884515ae03cc54f90ab013e21bc45283f315522a6c55a8e8717261704083814d1c75388e6d7800b07d206c2495c83f12563b044208ad5153642ac0798aa9134e2fd4677868111162afa495c61303823d44731883f0d7a3b045ff8e23191224ac56a8cef12963bca711c1c11ea2184c711800f17fe3b0435e8e63220220fc7c586a70b0e1b9c321836910823e347d6c0a71f473b7c54d4f8d863a046c491918f07353e2e880817719ca24ae6448a6910c6269c30f836906122b546cf8ecb07d624ac8184e239ea220fc7608bff06d207043098e6322023c1c35e8c8915aa218c4d3836922023c1c15b861f14d20c246cf903107d63bcc495c0bf17363bdc08d88cb00da24ac05b88f5121a20d403281d7051609d40a7c3830716053c7114dcb87a621a46e584529ea33b0433586950d321a9c41f8ad5136229a4795c3ad1ea13c1e1fd8395058e114a2e0c59f0c8a1702731c58d0caa1b9a5ffcbff069e3b02717cb9508ad304e44c81c11e0e304a156c45d055a299a6bec52114cd2a660e083690dd22a64580869b0b1a1a9c8808f8a99a3164c8c68da318731a6c34f86a697ff003c41f8a22966307047314b25910e1a9a56ec75918712ace60f8aaf935644524e5c4c11c5e1d8c3f58731225644124d3c9cb134d0f063b784c10c220f02072c89916620392553c88110fe33fc3d64aa38d3637aa550c36517fd2a6634f8f2a939720fc4e543cf962a0a1c1e749a388c635f246dc5e9148d222e4318c5f019e) (ReplayFast.packedGroup 6 0x218c7bb44f190c6269c78e4083934e020a276c9a710c63862275c8631d4113964d38e08893b269c6e1449790c6372224ac9a71c15123e43189a71bcd11be4d388631c55112643189a71b35101e4d38e3a87d3269c678431b934e218c6c94319934e22e2182c9a7116d0c0e4d388b085e7269c45a42db934e22b2156c9a710c62bc2151c9a710c6235214fc863134e2342140c9a710c622f213bc9a710c6232a036c9a710c601b2121c863117508d643188cc80b7218c02d41ff90c623220fec863161907de43188c483eb218c6d941df90c62cea0eec86315e904ae50c89c882371f44286410f8ef613d2084c7970aca2772081c849247d03ce3b78c40801303cc30880090206130466b810781e6040c41f8ec117fe041c1d684c115aa3aa4534410781e600243088103164220fc8558d85020e19ac34d86a715aa040c0798369001e00240e084c110d61ee439a822b22e22ea2083c4c1091d040e0798009107e070430881030d26398c88082811e8d040e1b480f30012041c41f81c10c22003c4228103075a046c44c90ab02121484420878115aa31cc733830308a60f4c1fe886d0d4e1ee49128cf68213002441f80f306d2041c08183ad0236226485581c10c22043c2c686e702122b52087c009107e03cc1b4810702060eb408d889921560704007884115aa04246238571021e04ac4ea886c825728746e5886912c22aea087c3ad06d221bc7cc83d30ab2487c1ca41098cd61a7c34d886f0d4e0a144574107838218446688f9e820703cc004883f0c2216fc7608bff001e03d408491010206043c420811b1132041a08dc83f0382184400783691afa2a62087c6110da21b5c54c41039d8203cc004883f0efa07040814109801220fc3be80f303823b042c68103969e2b345348ac715f62b52004c103075a03cc41f80090c223b045ff836910820c640fe8d2b0612043c26085dd0bae02fc08486a70d723eac27887ed080e112468d82da821f2b1c5548abf0b3e212c5e541099a56413c826866b13622b52083c4e50bad040e004883f01e618442df8ec117fe003c1b480f50206042418e811b0942130425c84bd016621040ee810f020a176c09581df1aa61ac408341df8d4e1ae444b8b268257018c4228a6711461ac409541dd825606d4070811e82571a9c4e790f10f2e14dc915411b86d2042418e810300c603cc41f8611001e211411a85d70bba0384082811b07d22104822812b09ee150429981dd055a44f43c741dd94ce1e04451887704561eb2095c5850b1e1a9c9188780823712448bf84f68213040c03180f3001e0da408481ff092a125c237410983ca07dc0ef81dd03ea0c6c004883f01e618445ff800f06d207f409587ad080e216c08d85d50212444439a4109908a184450e878102121ddc229804105ba0934511411b880e184408d87e91d4a114416d41fd836a038408d41f583be07dc0818061001220fc07986110b7e3b045ff800f01ea175c282904d15f2128400a839b0d4e090c0834149912e21d4592412b8d7215942b687968207002407986110256052408181f503fa06d435c85811a5107f608180f30c2217740fa810301e6002409581490c22003c1b480e10d7234a42af810509ea0c7413b8369063a002402f82a9054638e4229839b23c107d6081848f01e5040e07980090256052441f86111d822ffc0078369108a128426084b9097a07f414f81bb00ca176c08185bd03ea0c7214fc8450b7e0da407a8841020e176c07086a707f6115c22982f9114507f61b486b90baa06d40ce811b08ae114c05b8e4711450526308836903fa1abc3d686b1080e13ac0dd806505e6115444b8305021212e42ea829f029213b408784ff10821272276c31d03ea0292084c6110bba04243bb44eb8f5a101c3578611001e0da422b8453112e0bcc1828065016e046c18e85d509ea09de420901303fd07f6308800f06d2175c282813f0bb612f43538841110e101c24e830509fe042422982f31dc62222095c0f30c22003c42281fd037606d4032812b04ee175c27584bd164909de0dd8065001e0da442286af0f5a0bcc2038455112e21dc182827706d2184411a85dd056207d408485bd15de13da095c1b5001220fc0798611001e0da442290ab025626ec45184eb0cd61ae443784bd07a608d4154845489d7123c13bc4c11fd104ae41f81b5001203cc2df8ec117fe003c1b480f50ece1dcc17f812b08aa09dc35c86a7091e0fec272c4a1020d09de30884bd091e08d4158901a82570bfc5ff80f3107e00240da86111d82003c1b480f5101a10fc403812b091e1ae42b2823505461e4a11ac52b063904ae40387730ece16fc25084bd020e1a9c0958277046a0b6a0fec83f01e618441b4884503fa12e425e84eb07d2047c09080e1016e1a9c03282f303ea114c22e920b080e203445141fd801220fc0798611001e175c1b488450cd607f43d6840708ae114c156887705e6442c39a8fe883fb42ac0fe82ad07a621bc56a42ad88ae206c22941fd908a26ec4518e2e801320fc0798611108a07f488082810012490415685d680130da400481fd220203cc308883f050213ec27283e909da1a9c00785d7055a0be422982d9243a156603280b71c0d13b630886a50bad13960798611107e00240fe9101050213ec1b480191082127427a84ed09c913ee07086a90bbd)) (q (ReplayFast.packedGroup 6 0x18ba171d08315a2282453d801b1462046c55a8cad05c505b6025877b0036164c3098a490dda1b9427f816d0a7e199a70cc6030b6a16dc05686d698f319c43228c78954b2a9422d4e15803628c2464c1ad11911fae2af8110803b1fac00e4e0b9dba10b45cd8e0115e115a636a85689c130a1476481fb232d120e24182ac95f719145384aa9804e45c41cc45618ada158437348ef96ae3bfa1e8c17307a1181e47781f686a7181c1a9480b8c162bea2b3ce670f2a1e44405856715e528c65548a3099e70e7c873842f0a3a06b40fb4c219bde1d8219cc1fd1fad04560718db70bc2131c6108da7068a33cc08a8339027a37e25c1c33311ba239c05781591e15239e0498b828667239c14f8e5505860cca6ebc8331bad379e2fd85b7177e375e2d1831a9b972e6c184809500020c6a6e4c6f3096934564a1885301c61abc68a475b8eb609326e1c1ff0dae23846694dbf897a1a9a38dc71b0b99036668b8397072a03646b08b570f1d36e61ff8d1e9b6b0fa443186cc97df3e0c0a749df844e277c7298fea8e4b2fbc4ef46f78e421c9437b84b0929309dc4a44db3a3d60baa61bc2c1103504fe09f85bc901f1eec4078c8710d60f4c05f8829186e0d0a3efc08f0605052644b81490f5a1f7c7d44149912e3ebc0a44d9b93ca3c8c14287ac9b3339ec19f4d978e0a30c47868aee9b270a8c18882f29b231854330484d830a213237cc7bb24a61be25efc0eb0bc11be63dd8b9109562f7c39286f912a1091614082448237225408d4b35a5d22cd26c7c2d9033a36162b686a69aa322846a889469afb367c77780c103b935de6b0878e910b228444292c71c793586142827f1f121a9c28585151c3d264644f8b6f132211540df8f349abb227c42f86eb037e2c0a4f5c3fb13d53556180836708a934a61fc8d28955320fc5544d4b86123b2a694cb791e5238e457e4c0198023942691cc391bd5346e160872496870c045a14d19819e13aa683c3df055933de52488aa99e33fdc185832c99cf3fdc10c45f18e8217c2672ce8b0011336e0e6895099b3125c3674b3f9e862cfc4294cd781a20cbc426c18918bd18c6318884c99a716e492480ae831b066c0c644819a66120440d4cd1850a1a9a1fbc06d07ed32768768a4898e71bc45e18e9f12a1311e0138790988308541ee832c8877109c0bd842e831f162c2c888a125ae44045ba818f037e2ecc21d4c23841e3fba609c3591bad2c760e0835f075a0fe422b88a11639300e1a683e11f4a2f8a5ffc7e90f5921e6336887897eb01b448a4bf386da35825d6c35b0b22162c7298e4a840f40c4103809497531cec7ed8f0d16912e3e700860b053d00be875802e9707023c19742cd80c60b325aac7912132208a5a7c1b701be047a5a5c6a70b161a6c63449ed8b620e5c1cd827f13d9238e0948305815e0c144714b3b918207fa593ccdb10ea1eb45c747eb9db61eb200ec01d164e222200ec7eb0fda00743534b2790a61324592d16b0bc10246048814d025d2c861738d70961b1eb44414b09827a0e5a57fc48d0c96314a57dce01114a0ab257cc21f21c92bd655a809f19b112de25b8acc95e32bc40d945d1975a0a7c2e84af184ee23ea577c57f00b624fa571c08f045112de55a809f096e31e2396c01b0fc21cb439584bf09762774013c2cf004d2b4e2078cf486a7010c1a94aa59cf2115a46fc8df15612a6618c8d22950f32dc3f98c3094cf29dc1a68a508987130c6834a3b8b5e3e4a2c7c77b0b1e13fa507c365256a0d024d9ce55055323a4151418b8316064c08f426d84da0aa413749ad9a5200b40378191023d269e3bd8eb482cb05943a84995a37a162c2c889b30d4d17f63e082ac89d317f424584e89327011446082a28dfb0fc437e497791022a1c3c749639f6a29224b0c07900ea01ba4a8c2a3120e085a194c8330651251e5b78ae2925724c41514929833a4222493c0e91e41235e46b85028fbb01e43ee8a8092430dac8ba48f9881e46bc5dd48df954a2a5a46bc91705590ce619c80a491ab35143b04853882a214a468c2e9141923363ac8bd711923122465cd97147d1dde346842d0eee10ba464c1a70d19033606682da918f3f0c12f48c595a62b048c58ac8917b050c31f48bb9aee28ea45ccd1909d62f1a45bc5970b9922d617982a2916328bc2d28a30915f3b4c54a48ad89162d2c381829d0d7d222e14f81f68e2b1c5484f8706910f269c445486390c6364233fc9a710c619fa063c9a710c6031a14ac863052921de4d388631ded216e4d388631b1d21164d388631b69129e43189a7094d206e4d388631241201e4d388631611036e43180da8f6b269c46f44cf90c6133a3bbc9a715fd1dce4d3886311ad044643181108907218c4d38482834b269c0d240dd90c6269c06e476190c6269c80746d390c6269c3694011934e218c00846d7934e218c755400790c6269c00346d190c624a235fc86322590b9643182e48d77269c507408190c6269c04046b9934e2652114c86304511ac643188c68d1f218c6dc468d934e218c74a4669934e1ed231ec863128d186e4d38863193917564d38ebc8b57218c4d3868c8b13218c4d390e08b0b269c4318b548b03269c4318d988abf269c75c455990c6435a295c9a710c63bea290c8631dd5060643189a7030105464d3886302a114364d385aa89f7269c7cd44f5934e) (q (ReplayFast.packedGroup 6 0x420c4408cf7111108368418c6119ee347a0b9d08300262b448e08acd157e1df485590a7105a20a41e9841108260ffc3538a7b0a8e0d345838109039a1c0c767832f017e083454d80d102e601b43b0890919f60862106d0830efa42ac25188ab17fa185a0b9d083105a2b4441487031332121430d412b8f4e1e946a78013146202f43be90ab02560c7c2078f231e3e3a6c4408b23101a05cc0b182f70e960b8c1b2833f017e06520b1ca3d1f862eec4f28d9b02c60a14703823306be23e20b9c01321561df4791831f211a461451e8fdd1f86354a095d0830f4e1e940098ad10efa42ac52a812b04961f5c5918a7b069a05cc5118f091f423a3c60784a1210608140098a3115a242ac416832d22fa0f4c54d91691a3d05ce841801321562afc3cc8ad1105208e43aa87030c2e1d9c396412ba106004c52a87f1157e2b44853882d158e04ac0b9834f041e33848c58557058a1f2c4ab8331030a01b20b9d08300262b446a787f10efa42ac8538a2302e629ec1ee83df041a33848c585570f960a044ac420d80261df485583d304962c8c5188205065608340cad08315a22a6c56c8f408257420c0098ad1158e1cec52a8d4f02961e6405e89990efa42ac416882923f2288c095817314f60d34084821504261c14381832f1e1a02fc0ca841108261a9c2a382b11536034406784828563052c4cc915d011a1b5a0cac0130efa42ac1258195041b2c9c444881512221eb20cad08315a22a6c6568ad91c9a420c5688999105620a454d8ad916b2077a0b9c89707fe0ec4180888512bd042641681088257420c0098a5515a21df4855882d040a406453d8109869a0cb205ec0130efa2d1c8108537017a38842d840bd80261df48558ad314aa33d45a38019050e2774084902118a2420c2ad801321561df41ff819502ce05845688a7b069a0f4c3cc882d10522afc85f80bd025620340fd8ac70e761c1419681e5190904ae841854700262b444cc90ab105a21d464b8cad15b22a6c56390cf1c9a186a05ec8950dd5004e00d8c89017a05040098143050e04ac3cb8d0120422c4428b89eb252a1072095c0bd003632240098143028204ec158817318a204aa0b9c0bd0562006c644814114322b3408c8013028604ec4148abf02561e643c38639227a15b42b987ef03ca2c1a095cb0f1e7201943538c3f139d04668418ad08027006c56a90830036322405e8493157e146400c8141027620a456882b10c020dd43cc8d4f159a4704381847b08f22704250801317920a148cb8ac6817b04ac841801b191202f408c825f072e0e6c2d8827f0e5e35d40b986a7170e2b5c1064173833a066432088a70149046600d8119017a32244158a3d076a3f0c1db8511079e22f432183c90c8208342db819b1acd046605e801b19120ebc8748511168e22f41e483f4817b006c64483990a22145c3c68787073a0e6c67f89eb1dea363c7e186a7081a18ec32181731ada0f4408c8535014a02f47818e2a8a6b006c644928921060814914882d15aa29ec7638a5487331904841801b19120e64415856d18b622f43218d751b1e0e741428e6515a22b640168b3901490e6613f839b05661e52095c01b191214645b8863f02560f241cc921c8793420c5688d750bf62ad21ccc56d04fe481c15983991d860b6400942b18036322409d86350562050c24983c913921c2a1e4c01b19120ac40a1863502820f2400982d9248e150c6de90d48793420c00d8c890562050c2498ad1028228648e08abf0c6a04ec414856b0a690ac631a801b1912050409d8ad5050e2d1c3ca8a190a8636f46288acd00ca435455f82b1251208145d9915f17822b1a106c12b0036322410681430c6a2d1a106d08300363224095864315a2083403081730cb205c412f90d50b622ad442883c90d4e209453d8b87256a46a4277cc631411083600d8c89041a0a1c5b0420d8256190c415820d0a2e2e1c3208a9b0cd638ac62c80a4841b006c64486a7050a2c5412f412b8036322428c853f0276050409590830036322429f84930c6613bc28c8643105620a456891c1102235d42da847b0c2e08349048ac69023006c54d882b23521724250905d130514fe2778a9b0a32006c644882b16e219ac29f819d072e11d463684788a7f2dc400c801b191214fc90e8d75102201ba29fca751aea4a147a5827f05660b641cc44ef8a32006400d8c8909de0fd45b886a91cca0a143a892470f2e36f4477839889df146400d8c8902760504249812b09dd124e0a0813b0a323144861924700ca124c35344efa1062b3400d851919122b544148ad1157e47042778535930611ec29f870300ca1e6490344ef8942131c5e48ac687eb006c6448e1f0792274c31f89eb197d0f2684180bf0036322456883c913d6145c5c384ef0c810f26841801b191202fc568839d07ea0a1429a86410cd639941e44e1f9c46387c05386432029387e052801b1912388c40889eb16e2387c1ce82851cc9387e7118a9b0036322441580a516e220444f5839708ea387a408cb710036204434a8f3718a23eda715d0831f5a2b42711c01b191218fc288872f1c433f0c51e4e1f8cd63cec2e4481195aa42ac64480791c3e145c3208695156a2a6c81390832156274c408817100f2145c32086431912387c54d8ad1014a270423d91e89c3f39947c842f7850a102c17b4667908e) (ReplayFast.packedGroup 6 0x4ac0f1c007158e29544388abe8237052444b80330fa226944be910700dd00ce3e88895023600cc440411b9d223a0a019c24b00661f4444a8e910236051456381938036325c0ce8a4917660b44798919708ee2772019c8951d22064c3db803314d21f4444a8e9103261edc0198b8d153604ac08d88951d22064c3db8033003628c42d28a550612001c5e58abe833f16945e541958b4a2a6a0c9c7d11df9063683c8ec4825704ac44a87d1031a3d24742418d8256225458f413d832a2ad2095c12b0fa22b92095c7d10f421e3c280866b107a049e003801b1462027c72e410d966e408414286a70f5a14542b185bd0bc102f68418ad1003628c433587ad15b235ec54d409d957e0a54563402b8fae43744104013803628c4003809f1d0d001e8cf80132156001c3f08ac70efa2d5c209802b0f1246441ce829514aa02740f1813c813b004c3be90ab000e2d5c209802b0f120e548c887d10df642fc15980650f0e04343f48d6f025500ae009877d2156001c5ab84130056345c584802b002642ac003810d0efa2d5c209839504fe1e3417b402b80260434015877d013a08dc00990ab000e064c3be8b5723221e347109083033e004c855800716ae066c18a810d0efa104c0c680fa813b043401580130efa08dc8418193062a004c85580070fa21f8437d877f09a204345188ac715a22b343a0877d16ae104c0bb87b9133220a48c5871f056a03ec51e86bd1f86147404e85d91535027610a8213105a20ac05e8d19095e0a0414f893f0afe1ff408881270156027215ac0132156001c3f08ac717fe2a6c25683988327420c00990ab000e1f443f086fb0f021df45ab8413056a295412c819305890ad684182b515a1043684180132156001c3f08ac715a21f4456687410df61ee425092388057004c855877d000e2d5c209802b021a345c584410da10600ac0cf80130efa42ac00387e1158e2d5c2098ad1021a0a5452a82b5869a29ec11bc3ad1479043601580130efa42ac0038b57062a043409e839103c7420c00990ab000e1f8456387b915a220a47af918b144608141b781e2821b067c009877d2156001c5ab8413191e02340868bff0bc1043684180132156001c3f08ac715a21f44566874116ae05dc3dc89990219067e84180130efa42ac00387e1158e2b443e88acd0e822d5c20981770f7226648c88193050e0e5c162808d215e0c54086ca9b017b0ae445c402ba1061bec00990ab000e1df45ab8413017a1e5490382f707220b1418a819f033600ac07d8b7d108500ae841801315a220a485580070fc22b1c3dc87d10efa2d5c05e8f5f14461fa400c831f046e1bec5768f8f031a3f0c015837104d209ac0869254831b420c00990ab000e1f845638ad10f72462c10988291ebe11e4841851d002642ac00387e1158e2b443e88acd0e822d5c4cc882b105211ec23a85390922063454585e3249222b20cfc45f002642ac3be800716ae104c3f48d6f0732067c0b582b48733420c0098a9b2156001c3f08ac715a22d5c3dc8999105619ac3518ad90b92462c25781df0b950c5600990ab000e1f84563877d16ae104c52a82952106004c8558a3114aa0e7c00387e1158e2b443e88acd0e822d5c0bb87e70f72266442590a7105620a40cd80df01d60f2c5048a9b0bee462c102843716b229ec6ce829f00da0fdc48484291b56085c0d481111fed0b1684180132156001c3f08ac715a21f4456687410efa1ee41a382c514aa415c81742c5a1060b1456842f7802642ac003877d16ae104c3f48397032604cc6b782b58256019214ad0830f722b448da83448257004c85580070fc22b1c0959299092211e2095d08300261bec85580070fc20ad205ec0132156001c3be8b5708261e341ca850f002638843be4007852a04ac00990ab0efa001c3c882850f5a29243c7856500de143c8f890831aa63f0c421400782561e3c841801321561df40958295073228c458c87ad15362b445248ad9164619ac8f88abf017a266441585651c52146c037802d2096104c6a983af22fa128418a8ac705ee48842f684ad14aa35cc50483cf1446012c27c877b013e2b341588421000d0f3e1a78584862b420c5688a3122fa128458c872b1e620f3c52a8b97067e0c546b543cf94620c7c118876f07932bd454543af910242aa1ccc013025602f43be83759aee1e4217bd083067e0d1411989bd04b2094c41088aa858b0d341ba8a7a852b004c14a888921550a56841801302561e3c3be8791050a42ac20986a70a16145459a8f2314aa2b441ff8a7b069a158c1e980bd1ac220b414a8a9b065e2cac05f817314110a564168cba82e702c4052412b98a2004c3be90ab025605cc207829520b20ac214ac0130efa34a451e4173802604ac3cc877d215629540b9829505ee1a9c1628a3d16fa065c444437596fa28f2162c2f700260b1217bc0130efa3ed485542958f3204ac0098a5502e642ac03c82950f5a222214ad0830f3204ac56891c1157e20a438190830f3204ac5688acd157e20a458380790f3204ac0098a5502e642ac17b8295113238f214ad0830842004c5188a9b00f201dc52a8ad123822b3405e89990efa42ac5918cad15b208748be921b141212841ba8ac71b721cac29e82390ede2a2c1a48c7705290dd68418ad12532002451e42f7802601e4162c799025629540b990ab0563)))) (q (q (ReplayFast.packedGroup 6 0x89c36f826d1e5a33f21b2cdeb1872088c1b2416d8ef6488c44a816c86e317842ae8c1b09990d96071836506810dbe3a0872086a7001c6498acc867316f458941738b7a05ca193c33d06b60d8406b4315a10648a217bd08311750216841808485c7420c46242d1a1063892167d08313b50b168418cdc856b420c27040eda10603b2132d08304c9039e84180e681f7420c07d4261a1060982159d0831ac50a868418ada852b420c2f54255a106265a129d08306ed092e84188a8846f420c1b941cba106294a0e4d0831595065684188a28323420c455417fa1062b5a0b1d0830c3904c6841877e825f420c3c2412ba1061e0a05ad08315bd027e23d90ce80673b3420085c4805704ac0198195023600ac05a817f0232006c04f842114622ad454d8ac702c604bc3bd804b026105fe08c908315ae006c5188a1d16d62ad455f8a9b195a2b1c0098a23197a3d945a98aff1f2e386c1aa84ad09e105ae3db888882c74a6415a412f803628c42d28cad05c628246b98a54817b140c31640b58fa2058c0978195006602f405a8771098502f659b87b70d4e222458c866b0246004a05ac7d10066046c2108163025e05ac05e8d4d0036065433186af11122cdc81087910f1e0dd41c6850b021a01940e480b502e905ae0ca8a3c825f00cc0958195023600ac05e82950fe204bc00d82c5146104be210801b1462027c003899914d22ad455f8ac70de2167c2fd8c550b6a20d45458485091a0c4418781c705b6326c49d8f16824f1bc47ac40bd8fa202f40939059032a00cc55a9083024e1f440ca811b00562224335812f02d628f44a184ef15a105ae01981950036027a097d0830842478a093c0bd02c633fa05ed083005604ac3e887ad111202f409386a7033204bc9578782825f1f4405e81630236108400d812f1afe018c2988a80825f1f440b1878e824f420c01581630236108409587d1097a158c2ae87830f26208415087dc817b1f443d68889017a049c3db8163023610843e8878f22ce05aa093c7d10f5a222408d8421024e1f44444802b032a00cc08d812b00361fc442985470bc2027c097416b8ab61f72097c3d3017e038c08c812f0bc6175a097c16b141234ac50e842116d60e841d18ab5157e2b1c5118c9b13a20d4c19c86ce817b420c3e887ad11120f4c43f802b02c60654019811b084204ac00d8a3110321e0c05e81cb20421e443c7827d025e214c285809f00ca052c95780e301ce34ac08c816b13322afc50483a10b3e16d42db80a90dad05ae21089f3193610a2097c7ad1112049e4ec8418817b420c3c187ad11120f4c95789d9017e1a9c2b7851501d204645638a2318462952015c1630fa2006c09390211d9200ac59b87ad224a092c79189671e6100ae0ca81190fa2049c0b18147005639c47988ec9204200bc3b482311e46081439b83790a020654019811b000e04ac00d8a3115b2266455a8abf153632b45458a230b4a0d54313862f1eba02f46d8864902fe386c303812e8057420c0b181271d921f448108147023610840ca8033003625a46068767138625cc25d87b71c5235fc5848889137235ac298802b1442064412a82530b1e18640598d26805f00bc395412782c6051c28087d10f220654019801b02d6381416781e100c635fc6078769046207ec656812683f71eb4797888882d70654019812b181a006c51883c9157d058e08d84210066006c3d3816302d615a440681fb16ba38145a2416b82c6065408d84210256006c518823705660b8c841801b146204ac01981950f32058c11b8d4f15a20acc56c814b000e29a455a8abf153632b456390cf0b4a1cec3788b49106a07941888f411c9a488490d8a3d017e13d41af80b71446349c0b5831c856729a454d85a503c508de0b187a70f4a065409587d1046e006c51882b3058b29a42cf81e285673afc0718ac50036250c816887b1c0a1e5c6bf85e0846f420c6a7814b032a00cc08d84210256006c51887f1156a08dc4cc8ad1157e2b1c64d8a0918ca0d5c5d4809f15ea318c36789d10cde0ce211bc163032a29a484187d107a622243d682b70cd604ac019819502361e646a7814b0842006c51883d913322b4455f8ac719362824632873b0de20d5c6318b490c8e1b3461d81f712a60a7a0b2d083016a210a0b1c163164e20343e88d4f02ca2cdc14a814b0f4a1e640ca811b0256006c55f8a55046e092c5634237869a2664003801b14621bc439d8705219e28f47e1823711120f4c6788f0d05660c3436b42b3906a132c59485ad05b63aea0b1c29500662b646a7814b0f32065408d812b000e006c51882b302c6266455a8abf153632b452a8ac7219e16941a686f10e7622dc5a48835095a074418682db1e82486c1938ba903ed058e1598295006606543e8801b14623c8c33582c5032a046c21080330f320a543e88f2315a633341688c83102620343d387a51a9e04ac55f8ac7219e4a6423d816309f2012c17142d1881e28841a2833f04660d9417142c595b234f454d42b38fa2006c0198a7d05661cac2508295032a28c415acab522fa2a6a159c7d10ed22034641887f137e22040ce8565168e14f214ad083032a2b42125ce0917f21a9a11bc7ad10f634b20b2cf231b3605943d6411b823606563d1888d00661f4459e8aa712ed046e53d901914f629a40a4801b1462065408d87d11e3e) (q (ReplayFast.packedGroup 6 0x20cc41682ad10b6367440183a90d8a1b0c1be40d98f3207a40168a2b09a628f4216842f07a60dec1cf80d91451036e0f4861b146600ac51c90b9146a322c0168a2b146e1cec57b89711c2a0b9c17082e905ca1e6c3fa87fb1192462c5e381d506560a8c4a88901061a077423080da8657186c5198c8b1c2a19cc2fd86cc85cb0ba417082e71466322c583870303a207b447e829f034e19cc2fd921b0d92084e324841c83d3186c51990b9146a38547c2861d0c6202fc10987b903d1084e70a884b1452186c51990b9146a322c0168a2b146e1cec4b8918b178e0814316866d0bde0b946638a2683d338544258a291056186c519802b147242e451a8c8b09a628dc39d89710f7a1efc0f4866b0ce619b43108f23054618b45138bc30656084c2e085fb0b6a12141f4c8e705e507a670a861b146600ac51c90b9146a322c0168a2b146e25c4319917d095a17bc3df85c120ee32f47cb8e1d0fe60fa442d830303d2421a319c02b147228dc3df87bd0c3628cc645802d145638542e085fb0c8a32f463d89b28c63385430e884b1056186c519802b147242e451a8c8b005a28ac51b873b15ee2184814862d178e3a7c3dc87bd0b82191431985fb0b6a12142468cbd0cd6216c13b88f1122e024431846339c2a134c30e884b1452222479183d3065e289a316ce150c3e20ac30d8a33005628e485c8a35146e00b45158c8b12e21cec2e085fb0c8a16d42428cbd09620844499892d01560a04088805c8c3f186c519802b1472322c70a85fb16b5187685c8af70c3a20d2108c4b1125e24cc18182110501186e85c8a3d15ee385442b861b145241e47ca861d8b3e385230dca3d111e00344b1888289a728f40168c8b062a215c00d44a98c8a3f1a03fc57d0c0a3a643fe880305c201fc254861b0ce60a8c46084d3119206bc72c928289a71b3c80186490d1901fe2be880305c247ac74c860509ae134c72c807f17ae1b3c339866f0c92007a30dc57d0d9a36c446444f389e628ba016c02b0059186651985fb191500b651c802d1479181e736887d05ed18063078ef88bd700ac51c402d907a00b42f58a2907fe2244300402d912200b400690790c033b9c1d983971102220c16981971b0900b641888911916101464888810f7215b45628ae118c200b451b83450bdb08141b745eb9c2a212c00688911c2a318457b8f588bb31d9c71645c9845a38b22a6c54d1db2333c2d545c58ffe14a440145ad87921a9a16ad02d05aa250a2c7c1bd0a221b9a2c2c68b1bb6338a000c7231d3e254400082288ae714642b5c4f9014101ee309804b09ee3a342c6858700f6439c57942ef9cc20bba029c05500a5001639f80048ad3001c646455d86b630ba194c8310651137642484dc862f167c18b4375a0420dd200ac61f0029005e30f80168a37187c28d45578c3e1aca2a1c63f146114fe31d8a308a7b48cc5184143828628c209cc139146114e632e8a308a6b18d45184135826a28c209dc13b146105060a08a308a67196c51845318d5228c228ec6991461146634a8a308a2f1a4c51845118cb228c2285c6571461142632a8a3089f3145c51844f18d4a28c2277c5091461138628c8a3089bf14445184209908e1b4a06dc6f10e29014e02980da800b001410444b78c3e12da1dfc075077d0a86150910e899b211c40544c38c3e2bd2257c847171d040e1bc810289373e8c08c44938ece2aca241d1d721b111de3af8c1288eb1cec5a440c797b6031a22fc8471c01113e1af89a686970d2c69b4437913e205a012c0250dad107601186be8803100484b44198ede23621fbc35b25790e061ae838087eb2a846c343d1913e31d21e7c7d912d108f6299823c87970d9c22743c98c1a42021d7c2871ac1072653381c88397236c0e54399805626ea1bbd20319150d0e8e0811885a31b2c08c42a99f960462136c96b1699037e0258613169e089c025826c814318e4518401b9af20c541a38a2b06ae27d41cc8ad9145e2a2415480df06ee28b4025801b147e09b451b80a114722b9c2d78be5190e203c42480bf05a228a4820834284db1dbc5bf826d2166126a00dc399003622c418a8a2f05522a2456c834721290dde1cc8a2f05520dda1cccd79062a28ac1ab89f5001a43321bbca330c0a0c541a385bf15120ddc51b85bf1af20c541a383992016172a1cccd79062a0d1c41588b1003628fc41d886e86ef16fc67180bf068642f41e9882b11622e6454742a9946616fc5448d79062a08141138a37055228b43a384ab105d0aa66bc8315044e28dc1028a2b06ae27d42df8a89014228e457382a9147e16bc26f8be4855316fc00d8a311af228ac1ab89f5009628cc56c83471e8202fc3228edf182a21e206fc31506ae27d406f834722ae0d0c18a840d119509563208a3081331d1c25587c901321f143e382a881430c546bc877b2446012c51b8347147a0ddc0508b4f0b26356444d89d70ad63dba050c347062a35e451e8a3706ee0e6451f804b0ef628cc0e38255157a28bc4d6883d146a060472480a1146212843218fe320890e663bd922300962dcc0e389ad167d0dde6bc804b0ef6184c3088a33145e0ddc51f801b09e628c21bbc611145e184c5198a890bc60c546bc877b24460d1c1bb883d146a06045188c5d017e1e8c79f86a70723103419f437790c218443098a8911950dce7b18a3084db) (ReplayFast.packedGroup 6 0xbdc18a83470c0e070444f8383078a0bec22e4607945e033451f8a331512002c4354383944e28f40668a3f03d20c5444f8661128e217c03083b320f228a41f5859914f20e0a2f7cc4f19de0ab2141c2f7062a0d1c14185eb947a173e0068c0a8507289c0668a3f062a173c5198a3d16de0ecc51483eb109221bc33586710a660a0c67c45cf862a003430341e985ee0c542d181e90aa628f22e5c7030e121bd414d841c8aa70c045d3889d0aa5168e7368c8a8b371a6c71a457b9ce6028212bc1c1113e2c0c4f88bf310b2166c17a8c3904ad07a60f48c8a8ac706ec288c539016107a651e851105ee1ea451a8315068e2c0c3d789f10376158451981e90ac614e40588a288ac70bdc0668a3f144e16645f685af078228ba0f4c0cd147e060451b876f03d102c609d85b102ea02c427085428a231ea451a8799145a14444148c308a230d1c18a82f70472289c4b887a901ea033451f8a350ac628cc51c8a2d147a1e644f8817b0c0a15f41bb8d4310de211445f80450a21158e51e82f7062a0d1c3d78561801a26420d3c1a70d4d156e07086111ad1154e1e38bf285df13bc05042dd867a15ca0d0c6e70172156c2b0879282f70f4c2be86050ea6108415d8c7f17ae06840ab817b08a60b7440288030f3a1e6c3e18db4857719f433d886710d2200c8f582bb17ea0bba28fc4df0141144624584d884af047c12b86e88a0b1eec3a0871f106a2f942d0859d0b46155433e821089eb13e43c744f3913e1984377400b9cda0bdc35e801b084203d451c85ef080e28b42ce87bb1bee1f0c2258177001603cc52744d38276150a225ce4918ba167400882a3019e23844988fff19a5101e36d86770bde1d642be8c7717ae301c7788c5d02f2218c5c584068867169442385ef1f26229472f898f1bee24aa20ac50b01410cfe8ec833e879317841a2822f18710cfe856833e8557050c29f41c38b26208c40e82ab0ef6070a1dcc6a7135638da1d4cd810cd10df63ab8e3e86f7131c23c433d8a1214440324337837226aa198c2271ee10cae0a0851d0a7d0b962c585190dd50a96880859118d10a0e091853e84c3379429f42478a72005a09fcdb70bb6141409f40178a66019200ac017002a02ca11acd4117360ab2109c11501c648640af41fb84a60cf20d3c141072d064e44e92ce82bf14c427886a682b319442894155835a069c44540db873e0e1a04ec4ad1c9101d6047802b019a027441f8415222e01d403c87990fd22b142d4922b0d3a06447829032813b033441f87ad011e00ac70a8007157e04645668ac7013a1bc43ce879b0fce3c8c1308a690b3e2a8c50483c90c062a2c30b88351fbe49246378311083a129427a409d8f5a214c353888901d60272047c799019a1f843c8808f045e16a420a90551c6e0a0c8a7866b12c2223c25080d9953639dc08c408f8f32051c3f0802b011e036c641840f06ea0ee406c40db8fc2051c0158dcf107e03660c88261179a1eb4225408f8f321f843c88147005638544308e13011e448c5248007041a1a9c79185630a2a45548338f870e6a023414582a5066e07ec219831d014e02cc4208d2b01da2afc24d85b918de1934012402d81b200b4519888f001a036a080d1a10419036e64e8882819b00b451980d9011e28f2057c5a511fa240414f867f0b963934066408f8fc2223c8b0819318c100b606c8711005a28ac64589711c2a1af400d80db020228b40578a3502b21cdc3b3876f147228341748a3d046a084c5178ad90b4a3d048be84a10fc23cc41028f5d048e079c04780030de6393441a870310961e645148375188e0c7c2078397073e33cc21d897b0b9d023e8be85a5011e2ec46618e99022237dc60e408fa2fa3d042ba857b096624bc18181fd011e386c0d6864902aa057a109c0d9020228b40ac802d19161af400d876f01b613045f88a27018a084c5e7423581b204045168159005a322c35e801b0ede036c3358abd09822fc451380c50c22177c109c0bf01c20cc48888bf682b303640808a2d191638543f091790e56377c51740d38a961694259892f1266245c47680d31c36147c31440af81b20404516802d19161af451587111c2a18642cf85c10c8a16d40ac86c70426272c517917d1c3a39342a580ae8427385406c802d1456040451687630c8a056463d89f50e5a07a664583c1009613ca0acc101145a036435e8763191600b400d80db0cd62af426089cb0e62289c1028331017e0e22080c0d902b219ac08041598056322c51c8e150c8a31fa06dca3d01b620cc0168c8b145603643888e150fc220f451a8159145a17042fd86450b6a121404980af0daa45e4260876f1e622fc401391d4815f191464585fb0b821af45178a891cee07bc7cb84b3015e23944994159907a28d47c28e1481b717ac06d90b91469036e2ba8e150cde20cc418882d005a322c515874d01b62c1c4028cc30ffa074417385530c4e2c1410940db9c2a19bc419882d01b21e640a385010c8a189a06cc61f03d220cc416861b146600ac51c90b9146a322c0168a2b09a628dc39d8af712e2385406d80d9160e017438188050a4a08d4216842f18760dec290864902b22efa11ac525034e1b1436182ad1346189a06cc0db03d2186c519802b147242e451a8c8b005a28ac2698a370e762bdc4b88e150f361e7406c81ad03fa08d448f81a7035a))) (q (ReplayFast.packedGroup 6 0x1f043dc86bd05d60a7c32d898114fe29147a2834d0c2a3b5c31c866b10de20a46e286408cb7196c32ec83f03d1196e14f86590c92499232cc48b12320a7c4c286570b3e3044924868d03fa04442138dad0b95195e245887710563f246e28655a492194a324cc070b3a3b5c6fa811111ce191e24a8c308c8304440fe8f0d160d005e58180168c7f185431c851d0a321a9c142840b1a0118ee19688351abe281c11c812e837b145c31c40b1837a02c231cc50b082a137c27090e700ca0aac09d85b08c6b05dc22f85170a16187429f856b09be04ec3538b03246a0192319ccd71a8a09122e3c83106162c1445644879dae171c24386ba8c632e6c6ad8877055a167c60892490d7518b624a88348c53122c5cd8d5b0eb2167467692490b7201b4156829f022224346f08c31051e18864188e45092905e6341817918bd11262cf86850892187e32685128c3b145c20a461b8afe3a6230cc4fb054517f61eb8e7480ff1bc4302807f0f7e15f42fe84fd02aa1b3c366864903fa135a303c9490d2117f63cd8c448bdb06b4324887882a3000c23481508bd722cc5154345868a089c129450f8a1e1e3a2e7c4df00c6150a2e0ca2f0d02232a2d1ca2b06ae27d22b2ca3f147628ba2b0cba516ed156e0e8841c86ff0dfc33340c38186082229dcacf07b62992279c4270852068c279451193f2087452e42cb9f2621ac3388a9084f328644e490c70a2a09e435342af96f63d14548426b82620abc135421f83e6087a133c9fd06ae29b210fc21f203e0d0413381990596106a27ec6f10f7a2d7a27ac1891fe113ce0d4868c89af19cc156433987ba341a115c4c10c1a1f6c3b3859317461ccc11584fd067201321d8c243128905862c589cd168e0a1c0b083b10aca3a743754061803227345a380610a35046608c85c1156911f6284833d22020bfc3d386e308b9118613382690ef6013a228c4df0f29069e1d681a6866b0774151833511d2035221fc4e10f1d0fc61f88bb8886b227421a91e1083e217c29d913e874f06d42ad43a593c60c8a1c1c2af19690c8644f832117122c042c68b6e864709fc90389eb0a6a1ada177c3b3034f0bbc76487e313d6069a18ac8991a6107a60f48c8a8073183c01c40838dfa21ac041886c85ef088487242ef9d9240843c784f909c2137c4f586a721d22c22175c7c30bf909be37e8d430bfa21aa0f4c00b147901ae3f184f4808319ac050401784de1e3a005c32305ee289c0668a3f062a168c0f48017073e0c8451982ef0bf601041e08a2f1512002c62e4041944e0c5417b85a303d2005c1cf8321146617ec1918a39019a28fc177871101ea08e42108a2d0eb215f4203806b0f720bac424846100810dde250895485d70bdc51380cd147e0c8c51c8315084208e42d180f5002e0bbc38881e9073e0c8451985fb0eb215f4203806b0f821f0c5148ec905d609dc48e83a500aa0e9a175c2f7144e03341918315084208e42d180f5147e005c177871103d20e7c1908a33147217ec3ac857d080e01ac3dc878f02ee350c353838321d501ae2cc91eb10060e9448d891f123a24b44618913008a0bac26c84d700d611f2191c2f7062a005c1cf83470b9d0c8644f927910be0bec33042ef802e289c0668a3f03d20c5451b82ef147216bc85c8a35147a0e7c2108bc117920ae46e3832100a60e9443688731236211c2aa829f078a19f451942ef85ee005c1cf83470bd60c52141c78f22ce09be26f806482d338443c74039987200e2031c14114320dd200bca3d050628e417b80cd147e168c03184f31466005c3dc85af06460f04020c72b094220f44aa4017802e289c51e831505ee033451f859914520ecc2798a330b460d1c1918cab02d21444020806482d30ecc299800d072e114c0a082f50d4e057c1774041862a289c17b80cd147e166451483b3068e00340b44017947a0a0c00b883d06ed005e18a834705ee168c0f48a27050628f42798a330bf6033451f8a390b3228a41d9801708a2018c191843f107a28d41378ffb145a01045b4443f862a0d1c17b85a303d228cc1d98017087e43ea137c04b078209bc51b8af70bd9005e0668a3f10be003422b8455195606ec17d801689e7289c51e80cd147e07a42d18315068e070444f84f30b32181c514884707660f12279c315147a227c2d181c105ee0d1c3dc85610cbe412c191860f0ddd018e5138a3d05ee033451f82830b460c541a383230b7e0e0c2308a330382227c30786070f721584031904b09e5181e436859907a628a41d9845688c3289c51c82f7019a28fc37e87370b4603d411c8315084217ec7688d43054601b44608931122a01142308a370b5e21b430c83210ded118639b82f70eca1dbc51a8b6914590e0e51c80cd147e07a418a8829105621244238a2907660f1451986070b5e289c3038a370bf61cdc17b80cd147e168c07a8239062a10841c18bd110e619f41b7871f042a0a8c03688e11262245430c84b10006118466946198afa36cc3a146078bf61cdc17b89710b4603d411c87650ede28d4516848b1b1630c42be84d924921e7459d80448707289c4b882f7019a28fc2d180f504720c541a3832106de28dc3b2876f146a05ec5164323944e28f40668a3f050607a418a8a2f070621244238a2907660f145198a891bfa002e005832310e50f1644f850b10bd0e0e51e82830b46) (q (ReplayFast.packedGroup 6 0x3e040558647105237142c683470b4628dc0f48d790e3e36ec5e084a1082a0814924847b00f51636055850b0e9a301c2ce85e90042134435e8a371b7610540a58ed724922c0c1e9847b21f601942c6854589be1512323cf810b3a17a43a68c4f10da356c1f0806d053e242449d842b00ae49242bf87fd1d321bfc41a81d5178228da0eac1d5042d030e60b8379004213443dd87c10f8620fc0618a931572167405588470d0239dc22f8f4502a30a040a88a9e818716bc3e187c10f760de426880ab08be0bac48b8a2f08be17a47a2868107c22bfc62f80c30021190661c8da88c6b201466182e703d9174e53b8ca114c9102624288b4873b23fc2f48ed70d7601642468ed90c821c220e4c24f19420c1c4fc40df94ee0d1c0e4835701be2812169c4c10c1a36a44e2876f0d3e30e420485dd0e6649a407482d31dfe0e721ddc93b0ccd0b66285861d037a145c29f856b09c20eec13f81410d4e050c1ca82d92455008601088368157142c05544fd8af214bc4024483869a337a133c6f120f612ac5434021804209ea055c0ab04cd0d1676e852084cf185413380170a3a197a010c02124cd04de2ff859d1cae31746fa8c6f0fbd008e2ce8886804320f401083db182e04dc695802307c20f4c1a282650bfe29144a18a2c868b0f4c1f283e3107e28b487d883f056a18d451a42538fca1f8c19f86a717c2094c0758c32826f00841ed8d2b182e00841e983e507c2008c3dc87bb0f820bac4348865068a04dc972434599ea293455c80b1098e132441f80e9067e2f841a241378bfe245c47883e307ca0a7c1ed83d3091643ec0de859f16a2198c6fa9249012204443178d831861008e15a83e107c60f6c1f284e3026e008c5308a5d12f2120c52d4023a5ca138c01185f481571f943f183c30155008e35e848b0ba6008c435866b04ce2dac24185ab09fa2a52241c48b0b3a120a31fc7510d4d18d635e848b0ba6008c5c086388ba7211c2cf8b510cc621ac92486850b970a7c243c68d02221ffa241cef124920a7c215c1110d710f0e28e86a6826f138c3dc87bb0f82219443482eb053e23c448b842b026e298452e897914b646b41e1413787a618fc09b8a8314fe198c00880c318b904de2cf8cf5182204dc3c785011ce218bc05880911be904de5818b17072e048c09b911b0c5d10ae2718a4d148e29144ba90c10787122c6fa92491c3a04443234021907a00842158ca110da21cc5308829108e19ac28582670786120a215cc1700420ad42158ca110da21cc4238d2b0cd6142c1e1c61d0a7e15ac26f84e1075e04ec0a190e716060f0c810442b8d7a138c436884700464b9220ac6b90d1a1e741d8caef1005008e6e2882b1052122c7e48c311fbe4924329879d00460ec2133c50b0156185431c40ab8fca1f8c040c6a7028214fa010cc17010217d42df87bb0f720ad435e802102ee117c31a85170a16187429f856b09be02e435386ab1e66099c6f592cd0dce1054055883f0b4502ae2168bdb015510565428e370ba620fc006921881571f043dd80aa84cf1ee431a86ab136a061c32e826714b6367c52242678d563ccc2df87c10f761af45ed842d0157099c497892d0155099e3fc87f5196e372461840ab917e117c055842d1dba3ccc088882b0c9102ae24585ff0ff21fd417484d918622d9402280a9092900863e187c104ee23ec14f82eb0b7e1eec3dc82b50d7a105421580ab06aa0d5c10d802104ce0d9450a421b8d7a16ac24340ab863e0a8c48388c1053e16fc35e80ab1302296c42488770b3e31bc10d851304ca180c1b2804718ce2852289c59f0cc6133c35d84290c9a054c2db442b84ee23ec14f86bd0a260d541ab863f108e21bc3358021150a045413340218b3e17fc2458c111bea4924010811103661a342e5842a8a270a0449f829f0b7e1af40558981150a18fc423859f10de19ac08a826513fa198c279866702ba144a333c1110cad198e2cf848d1be5195e2bf868d1009105632e87c10f860a7c17585bf056a1af497280ab923217fc24586570b3e2d44608924903fa04447868de08103305c3dd87b9056a02040558a931e8a18fc5308d2f0cd602c4738841481632ae47198735044e04ba055cc17056a02043dc80ab0162385c26ac68b090f34bc69540b188be18fa055c08109c61f0c3e087bb0f721af417582a312322304498848701620d541ab80450cc6122c26c84d50fe615e40898c3116ca34ec37984950156194c7a284b48cc72a1450a8a2d0cb3449c5b68199104d18862458fc709b249242bc86528163138c058890b053e138c603859d1e8a3b5c088864914b6212463786bb00b2123413a85b90c421c0a324c91911fe3f1c6188de10ca61bd478685790c83330c0f644878c7e3d1470b40b18cb229fa040c4e30f821af4058844505d602044c58a6115062a4c52683091a5e0d342439070888b19041a684448c83291c520884919d9111632d8a5d12962124779408189c61f0c3e082eb0546241c2228a5b14fe2914424830918860d3466f8f3d1dae02045034445888a0d345238a4112ea18a64248628888b122c48c829f0cb247a46038f450c923b5c3298a411b8a18a2058c4e30f7219045498a4d1e8a18542858639002e19ac1de84450162280a320c7b90c82117c0bb86150c72005c32fc519077a04ec635465b8d1632ca320c4e30f86) (ReplayFast.packedGroup 6 0x207c13987671a5628ac355800b107e1e8c093889b0fe20f6c6978ca1173619ac06d845f048a0af416185c1141a28b46f5847713e9036e285853f10be048c06d41b790be439c1de85911d2e1bbc37281b7187228640e184e282a7121401282f30b02193433f8e86825704ac1664127907e20f451f883f1456002c126815304c2211c41f81e90fe20dfc1c9907905da29340938a4e85db211c176824f20e20cb438e87190e26167c2cb437f907e289c1308847107e07a41f080f98f46226c43687b922ce198407c4153801620fc3d187cf02a21e441c98273147e1aac69590790e2207a43f8838b049e26d45cd818302a50bb622f82e39d961622130c89b0a16145c30e853f25923fe416c85e10c1e3a4a126c83f049a28fc005883f20f20e4c355886f0cd617043d1889b0a16217c1308d2a849b20fc51f800b05ae211c12642d78f46226c28585cf13c1093641f8ba5049909765228855148d0936005883f10de21b433587b922ce158431c4179a0f207a41278b9b02f229bc3198a4282f341e40f4844502a709147658a2682a31f3c3d1889b1d92459c330885f21ce16444db876916a903e642f839f21ce109c2c88eb6801720f400540c38f7e17a45a9874105d2054c0bc829f11ee24ec06180590742195c217829d0366093468e80f90e3a3f4a061c1f7006a030c3a240359db22bba010c59f108e1a045f28e77189e33b44378d5b02a1002e41b8021006a002c41f814d8b460d946bc400b804220fc00541138c06112206fc379037a211c24c886d10d6062461b4021a4ce008401a820b182e183426886bd01be0534560825d05362b2408982e3178e128416b82d98a2e175a16bc20500a62f1c3788a6b133a212c2cf8c6f106a28fc188902d14163864326877305d23a642a583b082270534010803504ba0a6c56480df14d62b0460b820b0c1a13443dc82d71096167c3df86f114d626742df86bd18de20d451f8311022605dc16c8a0b12860b5420d42d987b2180c0d18663175210b421487f505d20e8c20e8b4885af142c28b861d0a7e3a9c2b58db70bb6138496680e90d5a1ba214dc29b05da0b6212ec0df029a29ac5608021006a082c3068a570612312c66f80bf040a0b5c12e8ac90de22f1c25085df2146145a12ec25d1c1a0bb63f28c3885af008401a80df029a29ac52b8cdf040a312c05f8ac10c1a1ee47068ac90de20b5c425851717550b5e05f8a6b061220d42cf82a78a2e176a0a6c0df004200d460b814d0d5618341538ca110d619ac16c8caf05ad0b6614d914104b90a9e3dc829b04a720fc2d7414d8d560e4c4da824f16ce19ac0a68a61149a2ae47bc8c4a829b1aac5b3820b1736356c2df86bd1b52298c5b58a4f06123bcc43b82eb1b96180c28941138f7a167c42d860703920c0c32684850c5605342dd40df84f600d40de80210416305c30684d10d7a044c12985f5063e2dac4238d5b0932117c14f893b0546241c26886bd073a20fc2cf8a370de2037c5e0425384a629342f88ab884a7211c5b58d5b0932117c14f893b0546241c1ce886d07c24a1c3788bc10b3e037e0e480df1069044e01a81bd108e008441f811305361ee480482528537130471b8640822720fc51a8021006a0b4c41f84c1182e082c0de88471ab6126422f829f12760ab4478837909a21af408987b9174a21b2089c735004e1e4486387970f32052c28081130cae167c246864b1bd1082e3068737016a130415341bd837a1ec416c41d7885a0bb42144157882a1e6c35c4153874610bc0a981571dbd072614f852d00b20eea01ac03504f505e64268179085901ee41885210536076a024c76f041500d641b807b004200d493386ab1a0a1aac02480b50ba6072452e8a9507b62d9a0e4c4d1180e1aac35e8ca109aa21ac4368d5b172217a42ce8a6307c20ab4036829f0de223fc484893b06de20d42e280df83aa015c30d40498092328452e40498d56134435e8ca109aa21ac43685e914ca25e434483e30e9a0a7c45f893b0856015c2bf8e991006284402484230a92072201ac07b0042037c5498c81157216742f48abb0f861f04530921114e61ee435584d10d7a135469782eb053e0a0447b893303ae02143fb8609149a0d341848f3d08da173476b8665006a10b20ebc06d12122ae42f48a731316075c2678dab14361824526834d1dae1aea0ebcab90b3a17a453980c30a9a201466191c70c1229341848483106a075c10c40df81be499a10dc46906fd037e03d80df21ee301c35584d519461a04344821b073b1eec11f421b8b3a29945618c6f0f8e1bc41568835122e0c442758303090a11c429190ce81bf1ee403d802101be2a5c10d8355069a285c3048a46843729741ed87c30f8226143dc86ab0d7a0e74175821b0a26180c6e58e0b148e0ba43048a16873b29741ed84451e6618242f240df8e221ee4355802109aa0e74042874d01be1824532853b14a2352c2c4439d80420e7441f85a303d20c1c6bc45c5853e24ec0888657091a15342e28708873b305c2ce85e909aa1f0c3e0829f05d6301c355883f14520f6c637839d1dae04422e2c7030dea18d22c6c66b0ad50ec62e283b08a5b0ab414f81fd0222123466042e187c60b846ce8edd0b8a148203dc83724ce20fc03d8a34818714b42978c5280f720fc0618c17145e1d3401084d10d7a17a42ce8c071f26))))) (q (q (q (ReplayFast.packedGroup 6 0x7e32281788037002c00f801b107e1fc451980f915f605e207cc7f10ed603e20bcc6710b3e211c699852b041216d431388a50c16118c46b40f98c8a19c42cf88471a6603e206ac8eb01a903e60fd852a803720f441b926704f6007c0bc801b047e0f6c695401b803e05e411f87f1001603e4126883f003634ac42480d71a5e3b841f681ad173608e414f890f03ae28d43608ba9049f0a7c46e85fb04da1cec378848f03ee36244e8895c849b007c0bc800b107e28dc11f8d2b135e4b8211fc7a300c608fc29985ce847f1d4487383970736103413f86a700ca13e429c84d2846b036c29f853900c905e600581790bf62c8a0bcc17904f506b60d683a30851070e20e868f08e906be378849d0baa253c971847482f3007c3f8800b107e05e40d783931456006c59187ab20f225c41278d41173608fc11a824d106a289c2ac832c835f20fc515883f174a002c1298b23105a20ac0bc883f003628dc513801f0f46018c3f881c316520cbc62080bf035e21cc3dc843f2042029405385b70c860aac2e790e7173e0e5a0d7c67b0cfa09dc03688eb122a075c0d786c11caa16da129c01f107e2e943d1886d10de1ee4335843f20420aac29c828282f3002c41f801b003e1fc4388825307261eac12789b502f2096433585bf14e2290c52c867d0211096683c801b049e28cc6a085891a8a289a129c01f0f461f3c3c784df087e018c76490210506439c1cb8b9d0a720aaa002c00503ce3f7a126c6f10e32120c5264235948229844bc834d0de20fc4437867b0cfa08d45d482a3092e092c41a85591d8d092e4198f1109f508fe5278a63069a0c244d8867d05c508661cd85390a664ba2104c64f0e1d07ee3228671108e133422f81d991e205562cf81548387167433b8b990cb621cc73b882d1bee35146a38244836f049c16a815e82ab16dc0488e8682a3350441a85d1012e1b340d7822881ef22942fd859d1cbe37f472488351b160ab440d8311061e04dc11487b50ba203dc366414d8ab20c92093d02d01c6081436c85e08213367c6e580bf01ea0b3a06dc5330a3d032e1f283e30a59007e41f801f191502c695284d2803f20f4933883f146a002c4dd801f107e006c51980b5019628e42fd8b6b155602c42df80db0cfa19ec55585fb19422dac51b8af723162f2402982e10a5a0ab414081c3126615f4085846b2491032e4dd8253003f20f400f40c58c2a005c02cc539077a04ec29f825f02bd007e93385f5018a016407c85fb182e002c4dd874d107e2aac0658971003e036e43984251f2e0f941f185750b95007e33e867b0cd61d34555801b0bf6036c1f182ad24de04544fa85eb059e02fc07e80ff015202b400f84951bba076a06dc67d0cf619ac937811513ea17ac167842d017e451434640cb819642d451340cb80362e943358a27196202fc16785e1179e0dda062c05901f2305c2fa80b18bf626ec3a6883f01621d345558c090bf62af44398f9707ca0f8c2e540b18cf615d4212405981f2305c005824b13761ee4062814d107e006c0588a350f861f042fd80590f3a1e6c3f985f905d625c40e140598f861f043dc85fb1f3a04247cb80cb07ca0a7c06d8059119a28b48ac8e0d1eda2832084c5fb0cfa21a4175810905ce37ec40241099f3a125c69d848b091a28b40fe915911a23b72058c7b9029a20fc38881091526468c1508d2f09422984058861509a2008400b8539077a04ec26992a510bd042660487c30f8217ec55e81090f3a0542084c5fb18122af47cb87c30f82032c1f28865053e0a0406d8933145e01642ce8e49094e049c4c740cb8f861f042fd886f1b8a421c7868108818b305c06585f5137603e40629264821305545ec40c58f861f041f0834d107e03143ce879b0fea10b44b88154818b0d341f0874d0f721c4467881b7018a2f8c7078108818b1ee43358a2d098230d42eb86110189032e60b85f5181226ec3e187c101f217ec065879d0f361fcc2fc82eb0387055466c40cb937603e4932874d1f3a1f0c3e085fb07c20d34678883f157a2f8c7cb8829105a421c381832f1e1a009406d80cb053d06de1a687c30f8215f43029177189217e417382eb00da23fc4848d7104323b1a0a8c79b0fe60554366414d8e6e2ef4042412788da2cb207cc00b15d1036e7cb81f70c9e390a005c837107e28fc41f8a2b0016049c07c85ff02a206dc06d86ab0c0620fc3d1889b146e355c35586bd14521704516926f07b605342c987b91d6e382a0dbc00b0f4606dc330885d04fe159a0dbc7a31352178c44d81b682a3002c41f8127113626bc40f8767145903e641f8a2b0016049c0a880f90d5620f441f80db08be28dc6ab860b095e0ab469583db0b8205344858b510b3e28d457b8663175220d426781d903ee04a41c340db8d561e8c44d8d2b07b634bc650866b0f722f7406d40f9907e28ac16b859f108e0de441e883f08be08fc3058d57055a245c07c814d146a2bdc5178663106a04ae7a68f45012e082207cc2d7108e20fc41e823f1aae117c30582a312621e8c4d4889b01f20f4c87d866110be439c2c881c3143a0b345aa812b0f72286440484d11f261bdc309820503f5070e4238d5708be182c15189070b3e08e41e9831f146a2bdc41a81d523161ee44349021038626dc287872901d209620a8c00b024e20fc3d1889b0e221f3c0a889af0f22) (ReplayFast.packedGroup 6 0x4cc5134071805e25c4055809500e22c8c058866b0cf6044c5148849018e28e2089c9c5071203cc74990af0207138412a40b1815602543d580b080e341e42688847146619c405880711a1902c691f886b0f7234d2055c02f00160de41d980c500df02ac0588e670102057c6a98a7500de185400b40818ad60202062c0e7108e28cc32286711a6605e40aa886b11e20baa04ac83f005e039c02782b5047207a44b88095018a41e40898d0d0362040c32181451092137473481cb1da234cc3f9829f1efe1b3c54989ff035604420a2d25b1d61040e017804f012a031408981451a56212426e810310d2396a0d8ca2703621eec6e391ee828b00bc089804f012a03140f48d2b028a289a0d8d07903d2289c09991a324b63f9c4248e6920623bcc1518ff71e0104ce4d88eb0822700bc0278095018a41e4073897103d2044c32181b11a5621240e58d33026506c601780950226190c02780c502c606c433581bc83972ab45588a4b04a6297a0dec5d70bb63fe474982548363040c11d89f8822700bc04a804f018a07a40898d2b14663b84099ca27021321242df89b10b320fac33581088227058c089866b020628a2089c0a10a7e3fe490240c580160ecc05580b110be0bbc0628439087a27ac1c189e2818b04c400583b31a2e43ec77382031eea1134135406f80160ecc02f813b09a608d427c806e816302ac005884f1606179c09984d309f21a9a02cc00b0766028c02c8b031cce057c2eb8ff9014102ae00585390a662c0c032827f0749028e00580a30a7214cc42c806500d60c8a051c00b05de213c0998a01018902565198a3918f228b2038c2cb055e1eec43485a700e2293452385a51e2a10ca046c4950e0501c64d88510805f01c401785e9153a002c3018a0b0bfe2a346728a3e80e320f4038802f001620fc04a807d0c0627d2038c08d005e178c00580a3107e02c405c86030b3e27d40e0807120f22bdc41a40718016227c06f869b00e2364437440a3811a02d401780ab039606c42f488af152a325450b408d805e178c046883f03d202542df80b90b36037c6958603144e081c5064095907e00bc2f48a2e811b00bc2f1883f03d202ac2df859b0172028c06f8d2b0c0617fc2cf808d18de02544fb83c11489037e005889f13d643ec773866103b902ae00585e309c60a54025832106da095a046ca0307822a0a017c83d107e28fc41f8a35011a00bc0de80ab182e2dac005807d063e02e441f85bf0d7a108451b8af70b5e27d45f28bc117a621b406f805303120b04695852d0b56015c08941dd826633420dec0b9015620fc5b580b114721264063ca37144e2bdc2d7836f16ce2f940c4814c8163002c44f850b0c3a145c058853f09be13847398e9318e102e642381bd0d55023641f8a35005e02ac005883f011a01f44ef829b025e2ed405c84a113ea28347ad8a2c8173266c8a083c8811b028c42380ab182e12642cf800b107e07a44b885bf113e289c00686fd018e3bcc41a82ad0dea125405c8a29076643ec7738d170cc20a140468133187220e2063c00b107e003444f9079076643ec7738661050a217c61c87991b52084205ccd9f01820252055c20b0569028e005850b0c3a145c05884df1b5202e45b78d5c805f20fc51f883f146a00bc055800b113e028c6958c1703ba1aac41f86bd018d077641f8258818f28bc7348b911cbe0ab405a8c6f16d62bdc2b2826d1e7902c628585728147002c1d983f90112028c7738d1706c60d841428233235d02ae005883f147202ac5498ab90f7619d4921850b016102ae005883f147202d40f48b6b0d7a02ac41588332182167c129850b235a02c61d983c5160604ec05840ab907e28bc41f8a39016a07a45b58a3715ee16bc5138bc116b23f3c32d81df03ba376462e402f907e00bc51f4041972a3faa017c02f047e20fc51a800b063e1c442108a3912e21264423859f145e1a047a28e5f1f2634fc45282eb10360a8c09b893108da12cc10d8f3c805f20fc51a823f107e28e43a680ab1a5639a412c800b015634ac3558c6f0a16093450089710e22227c35e8a2f001a2e4c72f8feb055a0a8c498826d106a1bcc01784d109663f4c73b80c70cd627d406d857a805f28bc516812f026e00bc020426d923220c41888d890606121432a91e884b31674517423f907e08fc51f424d849a002a11fcc17107e28d44b88259144e167c517865b047d09660f489710d7a02ac83c86ab1a56289c129ce691de60fac4d885991b3e21dc17580cf0b8618b2099c00b07660ff442f839702662c0a126c51d01b614fc4a38135160508fe4238a2f0d02221a108c8311ba61c0a0a2c9b11d5219ac73880a0821b04343c8400b801620fc0664019828a45c400c851a83f719bc26b40d38d422924429911680df354c03740c38b3e212c6378cd50b6a12142db8b510cc63f1c65e80c30de219a441a831106060ab442d8e9f090e17b410840c3952a19b48be902920ee07bc06940bd8de21d340128cc10e0e1e7401a841d01863a62012c485004a0b6c17383a108760eea048c59f0b6a12142db8b510cc620d4184824b11e624dc04880bc825b1d342cf8ccb024a1ae43468805025a1d8413381c8825b0d341ee8d451062365a07cc3090bfa261c1c2812d1531006e49d857f0c69002e41f8c8b107e002c00d85fb1465006e41f801b147d)) (q (ReplayFast.packedGroup 6 0xe5c12f89eb0397057c27c8254821f17cc7fa409f8b261b840878799013d040600388330622397c2758281055a34fc49c8f7b060503ce005876f01e6104c08041bd8d02256a0d8c06b1a1106ae00385a50d023e4c5c98e5f114a09120c9c00b13321a3a0c6c7cf0b261d9c1ea40238016001c55a8ad51a8626648d48023153505fe0058a691ee629520a4c8a103822c2c69141458f4e0cf209dc0070f8e477206fc0070b09036e321853f00c704ec6a7806281af145c306859325921b9c29f88a1259902ee306859325921bbc1c78c3881732284180836102f2118450c82231efa46f2055c69702f22862039c707219e0a742ad407181421384155402f89c20dea016c5171b51005e45087cf0ece164c68189b700e60be4032833d037e080417283c2801b0c043b48c26800f001c005c83f00e200b40178017108e002c3d1889f086200340558b890cc20bfc22c40ab8016227c42f89470882110c2c88dd11aa100b60168a3e811327ac35381b908ad00be41f802e80df039c083870c805f322c017806f0112385484e87a300160ecc031821903250226017802b147e28cc055859f005e002c04483b30f46064c3218eec815728cc2fd802f029228fc0178a330fe2007a044cad900de002c21080d701562972037c83d00de022441f802b147d02ae34088470c8a3d1469988a502aa120447885ee80df022441f80ab146e02ec0058089107e02ac3d18837017201bc1e88f2516d6005c12e80db01be064c2c587d31d45036e2cf884703d241e46958835206222bc10a86810da1005e00587a30a160f14131824d078e286400b406f811220fc41b87f101722b640e580b9107e09640378d2b109202ec41f818c8177022400583610602227406d8a19080602ec22d40db82fe1e8c0058301113a208c4698e271d5902e641f883d035602e40a28089029206f406d81b1156e2b047c28a8c836302240a280b90356036c0de88370fe2076206dc1bd00160db42a981490602227403781b102be036c5b7893517e611746058247036a10d413c8a1901c60dc48e741d98e1a072e00f8a32835702240d581bd80160c043bd889d0f662dbc3d188d31f4e286460c8577183506ae0448149147e02e40b18145011206ac0d8815f0bb6175c0de80eb1ff2286475641b18f46002c3ea92471c4e2e120d5c145106e02e45198a35030228da05cc0890172002c0e0855306da183c21b8e89128d05260a4800a8173022400583d1028a0c04748817f04c202e451f417f80161e8c180889d06c210040bc8a190d4e162c8e741798372100c22d40b980161e8c57b80b91432473c3c785910b16146c7fc894717aa1b742ee40b9817201dc06f90791eb105160558088819b0d842ca804f184902ae005889d0f9e1e8c6f64089907e01c6645883f005f033441f802f147d016609288d50ffd00be41e802e8093394c19f402f907e28e441f802e8083394c614402f946a010402c802f001601c404480d7009205fc38680e301560e9c7668dbe8093012442480f5063e10847348ee11da2051455e8be5152a101c008414582f219ac0a2417981c636dc2f08611094206aa0a2ce4f07a64332024c23910921d341b180f50b2a012456c8e691dc23b4414f88bf008a05145b4901c828b089c4248e4f10d60f4c3dc83310e6a02fc2508c5d194a29fa044c02f00b201040388089145102ae3088aea81130c7c005842106f20fe40448f2701563b9c56c8847195619c42ab8285075e1ee43e187c10f7621bc40d81771e6606143538bd70d9a40a453f8571152a12fc2b74041808228d2055c00b07f2022487d8ee7050a0ebc0554041805e0164005804101ae28cc51483b307f2022487d8ee7050a0ebc05180ab828204ec3538b0300ca1e3c2b680da808300bc51981450f5600bc02c800b14661d347688145036213440208b6b04720c7c0bc867d145239a415189070b5e28dc57b80ab231506c65198041035612843d5816302f2344c55e41ab979207c20bcc0410b5e21aa0a2c00b0766028c03740419ee61eac4ef8abd0081016641f805882270c2442486f107da20d478d85a10669016602c8a38812b37c47e381e709c9016641f8a27005e016484e802f00b207a483c8b23022608e43558ed10dfa3bcc15682a311e2241c04a8a28822719c44d880b080b320fc02c8a38818f17ec00f40c58afa0aea02cc83f146a20fc513802f00b20314574814502f206ac06388290225031e4b88ed1018d06ae58182ef001505e600583b30ac505161bc80b0818b00bc0378847001601641b6823907660de407a8421093203144ba8a4b09b619c45bd88a502f6206c5228185078240a452340c5805e01bc1bc80c5016317ec058406f80160ecc037413382be0202058c6710161031641f8071805e28ca02cc05900e200bc41f909c8163211c3228d4303b209ba051c59f0c8a3bb202cc83f1472289c02c802f151201640178071146619c40998059005e28cc338867b17b6028c0634059907e28e4513805913ea3acc5174059805e01c451980b100160ecc02c80c5026720a40518113941a16bc7af8a36818b08dc5ed8f9910d621bc76887b907a6031470680c6818b34941648d0f15510166519816300b2190c84940b1805e0de441f80c48157075428240959092371c8188d9f06120fac5f74071907e00bc05580711512) (q (ReplayFast.packedGroup 6 0x37203fc149009a385403f8bdb1a56080c591820701ce052c108836d0b3e191465e815919aa1b3c66787768297080c5918e150b3e191400585b519aa07bc0549297041638542cf829917b6077c0f183c9077a12148198303040a24bc2588ce080ff4a5c0a5821105320524101874116462f6c0268e1503be030c1008349199201fa061c1df04220a643a08b231a5638542cf85fb0c8a078c18f811f0185052e5918d2b009a38542cf85fb0c8a16d494b820b1c2a167c19781e3179a047c05f8f4103e10526015804c828b0f24100411f9a2a082a080cbfd176501361058841009903fe4dd80c7818e2c8a06bc5090a3d02e610581c106d2183c08f40a181660472026c04d17b60a6469589bb03be07c4378832d05a2027e12683bd0e761bc46dd8311071236241f684090201015e1e98e530b1a0862026c04d0b7e0a6469589bb03be0a3c10a86f10d7a0c24126859f07d60c244d8839d04be09cc2d5404d83be0a6439d86f1137634ac5ed814b07da0e3c026821105760b5c02b90cf090a0cbc04f859f07de0ef46c9824c813f1104127814501ad015e0ef82990e760e9c69786f1071e0fb45ed8fdb013e167c1f784af077a093415688dd129e0c44181879f090a015c3318b051e25027e0ef82990e763f6c3cc8bdb0d7a16fc22085ab049e028410381a30306061c10082650c8603fc1778fc7008620cc0d781cf03d1013610581df053226ec0268383231608d410283d313cd0136105835b0532077c378873b071e0fb45ed8149040e180c05c860d086a06b463e859f07de198c04f82ad009a19e423d8707219e492414e81fc8173081c30187f10532077c378873b071e2f6c35e8201065e0bbc61881e50f3202e40ee8dd5094a079c29481e10b05093e3068ea705b20a9c50c84bd097248ac07441e185b624ea0d6c20b0c1a3a9c63e82d882972f6c14c8d2b1376077c59183ed1dc20e2c156814b04220aec0d68ba9092e093a0a5c2991376077c59183ed07163b841518931055a06042fd86f117b616fc20587b9070609a40ee81e1000a1e646a784e512de052c6c581fc84d3082c1ad829903be1cec0db86f10b7e1004180815f064e0ecc2eb879902c61c148678c310ef607940858cc504d10c9e11c81df05321bc418f84a108761c8c6398201039a0bba0f0c20b06b610fc493878f0f2213e40f08e53064d0ece10581b702be175c2f0816301d61dec50c92510d4d0a3e5ed82991a5626ec0ef8b23042a0b2439d86f106120fc45bd823504be3b848188d9f00da09dc1ea8d7d121a23d41d9814f051e1c1a205d18b046a08141e98326842717fc3018046822b0454109840b02bd03ee0c880fa8563416415843738a2e0dca1f7c3ef08450cd61e9821881bb0cd406e44418a2e37aa21ec27f06790cae19585730d4d107634583ef1c9d0d861b0905b080a10743d69118810707f43588083100503161608237234e062446f901d018a2a4437c84ab1a35026656c82cd03e20a6410080df013110ee25c84bd1ca6268221cc1f106863d1221bcf4503e10e460758390886b06e445085930d3e1834376443383e20aec7a242258cd63442104c2252135028628b857301423fe427085e101d647dc0744151871607c4166832d054208fc724896d046e082438b81508863018c12a84f913d910ae35384c5226510a619580630ae618fa212c0790fa62652211c6871c9d03ee82984a30f6e2ffc07d441d937a100485642539a9e3842003c00704a50246003809081f3001c07c4155800e05520a8c00702a103de00380f6829b001c0a64153800e054a041c0070105105600385ee87e3001c1f843a9800e0ea2209c0070c7504de00381368233001c318400b801604620b6c00b02d9036600580d886a7002c1a9440780161de20b2c00b02c9078e00581e2833f001c0cf40138016004a158c00b05610836005820c827b002c09e43e5800e382a1eac0071b950f460038c028793002c26143c7800e1bf21e2c00b096d0f0600590be877b001c63743b3800e11921d8c00b25310e9e0038b66829f001c0a743a58016126a1cec0071d950e4e0038876871f001c5e9438b800e40aa1c4c0071cbd0e1e0038d40870b001c6ab4383801627521bfc00719d90dee0038d5a86ef001c6274371800e201a162c00b05890dbe00585688693002c1a4436d8016326a1b1c00b088d0d0e0058c9e866b001c2654331800e229218bc00b062d0cbe0058616865b002c8fa432580162f12191c00b247103ee00580fa8643002c7db42ef80161cf2176c00b18ad0b8e005834285c3002c65342db800e19a2168c00b05a10b5e00589e8859b002c8d442cb80164882164c00b24250b060038e5a8577002c90642af800e1622154c00b05510aae0038ed08543002c81b4295800e3cf2141c00b0b6509ee0038b9284f3001c78d4273800e3bca137c0071e6509ae0038b9084c7001c7434261800e378a12fc00717350976003898c84b3002c4c44257800e350a126c0071069091e0038b98848b001c5f1423f800e2f9a11dc007175d08de003886a846b001c4364233800e18aa111c0070c4d086e003862e8433001c43741958016065210ac00b14a908460058a7a8417002c51e419180160642103c00b1411080e0058acc8403002c54541f180162a6a0f4c0070715077e0058abe83bb002c51141d980c6) (ReplayFast.packedGroup 6 0x13410884330ed632846978b230f7219ac0198deb03ba081c1748e6a809b26ec695800d0406001c1008e69007612641f782ad03be2f6c012804303e21a0409b40438116277c097403b804a0034101800704021d644dd81df1a562f6c19785ff002e084415d8ca11a5e18a43dc81f10066077409782e90e5610b4250817d194a0462019c20b06ba089c5b685952296013c10f80e8802f082c2ff835b00761e641e08de116ca34ec0f280a70c860c7488084df00ae3d542a14007a52e26ec6958025000e005c10a82c90b3240c47a287b9040a38340f84017800e003410181df137634ac0128017042210cc3b5829b1645005e10580ef03ba39a424c83ef055a005c0f882d11cfa3d1200bc59f17b60a6c6ff8b230016039c10386710c8a36bc05481a5092a07ac0ed4007801a080c0ef89bb1a562f6c0128017042a166481887b9040a38340f88bed000d005e006820303be26ec6958e6905c62f6c0128711063e03bc0ee801704220aec69782e91b56097c2168edd02fa01b415182ad053e242446084cf022236942468cc30426149c69d40178416080c0ef89bb1cd20b8c268871100760f0400b81f1065a09ac20e83bd05020ab44998033017e2de41fb83d30fc613e410c897f05ba0b32019c32d05a207c45ed82a11fa609b42368294802f082c1ad80ef098200b40198dff002e44cc0ca833b038a08bc5524017898214c45ef400d841621043f889bb1a56009438881df001a084415d801704021d4c6508d2f0f720cbc2ff804318220fbc2cf8fc72492052c1578623042a0b0c15e82bf1ed2109c0f481dd052e20c40c98c308087009469589bb0fe21c440cd80251a56003410889bb0576077c00b82010ea60cbc2ff804d1a5e32843f880eb065a37d4053820b137608440f8837f1a56328410082bb004a1c4403582af03ba0b7c6f783ab084e0794021839f040e0d7c18e40eb84161af43dc82010b7e1104103804f01d607743b4835d1cde449c5b682090702066489240eb80864a9c1d58392809b26ec6978b23059a0e1c084821504160e1c6978ca10fe21c444d782af03ba0b7c6f7816f084e10b40f28207073e1b041af9022802f26ec00682bb004a005c7a28dcd03e1005e4dd800d0fe234ac0128711002e047c0cd4017801a08444dd8d2b004a328469787b9120a0b32006c1df0fe226ec69580250e22005c100804d0792066c0ef82010ea60cbc2ff859f24920c5c7c28c110fe21c44006807d035607c2006c32f0402077c3f88bdb040e013c054800d03ba3c6449d893d0abe02340fe829d1b8101363f889bb0e2201340cd820b11420d6c23e8138809b077c10085ff0ea60cbc4dd8b231dc2031c02681090429031e59181df13762f6c0f882cd048e04dc1bb846e809b080401980e301d6081c0278163001a077471f84a1077213c42eb40178fe226ec6958025002e031c02682c900fe10da00bc01703be26ec5918ee1009a08540848022806700cc0af818c8337052c10a4175841622640cd4139827205d20cdc35b080a40cc1df8d48831b082c1ad834116f217842018df88307082c45083691ed6070417c82ff05ca115c35381990a3a045c15980b7257505d6105835b175a0acc28e85190e9d04e6105851711420d6c5d686eb037226ac09a833f1c9613bc5994135a26a2c92045c20b06b617245da8b79067e03a43f18ba280d7196410540078612001a01cc06b0116145c01c860f038214fc28f87e502720682045c20b1c2a06540458545220205a45f981bb016e0bd40ba81350d4d05a6105910100ca0f2c17d8965016504e621f813900ca48d413e853d0d4d04e621f8135245604e20b2c7cf02d1052e18483eb073a09cc157403b84160d6c01d806b0081040e3e787691d1e32a46078ba302be4494857853d014a09540b2825280331f8470a84c1003a1b5469a8e0d051a0644013869d0f22347c29b801881df27bc105403b84160d6c0358e5307ee279c8ec833f01de08b4353803b0336040a0a4c4f10525047e3b38b5d045a2abc60784bb0076037428e853d031a14fc05281711a9d0376105822706ba176205ec20b0d2e0cdc8e9407f9b5208ac61c404d84161d9c1ad85c9181e0f3c55784bb00760fda012c20b02920a64101802503e2013410082670305013610580dd040e00940f885f7009a38540a48203053234ac5ed807f0d7a134408f80bd042104a625684eb03ea18da08fc2070bee38542d2829915c2085406483090e360932012c1491a560134012820b040621040a54025841603741038149040634ac03f86bd009a38542688f0f0422180c08f88411c2a167c14c874117b6077c0f186f10cc60ef403a824d219e284c1888024823f04a432683a31ead03760a4820305321d04695804d1c2a047c0f885a501ba080464c80bf252e082c70a81f10b4a0a640f1832506be2fa206ec20b023e07c40a4804d00fe0a6469580dd0422080c5ed86bd1c2a134416880bd817a060e42081de817b2d4c2d286f115fe0ef414a8311017a01541d192490bfa054a08fc149009a34ac101811f252e052e70a859f0532077c19781e300ea330208fc20b009a0a646958e15023e0854184859f1082093437881de81bb080c5ed8e150296060c0c38201042a03740f84187838218020c1c20b03820da444c84050aba30b20a5c20b0012003c07240dd8612)))) (q (q (ReplayFast.packedGroup 6 0xcbc10183491dc2097c734899309b100be1059101093e00f4017803902d205c40b3892502e500961058009000e041c02b4009841600244dd912722920f4c10c82350f720b3489a916a8013001c004805704162104004808b0002477c18f89bb04721084012838301890096105804f02620e044dd8b2300b21004006815f02c60094718408b8416210404540c186de0a62045c00113762c8c045809f83e219dc1a9408b800226ec59180b51a563b84268831f047216fc200800d0a8e0a641f682811266077c101838306461bc45e0810b19b61c1a02cc67106a5002600089bb001200ce14c82c906dd00261058009063e003c07a80991375002600089bb000e0d1c6d383d3070608d2000c0070002002401a40018002002403f8006800300cc0048001000e0d1c02c8057041622841808769001e21f45a191010b2234e467589ab033a0aca02cc033001226ec1648058810f1d2410540338012001c019807f83ba0d3c10a4033841600043b483010066021c450807f009e063c4a64087800e00cc0009297068e01243b4809f009e08240b18bf90d4e021c14490ae810f058c04382cf0bba057c2639125062e065c6b34057842a0d4410340338002002400383470066015c1cc4079828a077a02bc20b001e4a5c59182c916f6040a024c20b0442271a004c00700120d1c0008a1f00b5002610588410002001c8a180270002022c1058493065e001c1a3804903e2015c02087d900f2450c02884e3175a00246298643056628849458c4d06764ad4725823d138102ae5fd8008813b086409b846e8093082c02487d909921a6c626818d026a03a42838e4a81174a5c000808b2286001c69580270926031c100408b93760004003834701160274013409f9b9a000204ec20b1b4e307c81680e307a60864335911e81171da48ac83010199009e0ee8359040d000601380010115023e378809e8117001c01ac211069a0852000c027000e016c1058035063e009c0038239053226ec1088357040e113c1fa9297040207c41d881df1e4a098406f8fd30de2000201ac027000e00d402dc21106aa077201ac02713760aec01a8059859a086201ac20b000e009c1088357040e0a640e382d5205a250c100820508361d1c4ec84a117864a5c0ef4027800e0d1c013820706b20d440ee8215006a016410588410532080418088a102f22eb40ef88a1143230ac4114035800e009c103835903ba0d4410a8301068e00d402cc20b0532001c013820706b2077442081df0de21cec1a88215137634ac5ed84210fe22c8c09d838b1dc20a04499818104d20162013c20b137634ac14c8007068e009c10a82c9069e077442081df00b600cc19681e280b703d44dd8bdb16460e2c10c86770cfa044a013c299000e0d1c695805b040226ec013807d00ae043c0f8402784160c7c00383471a56016c07a89bb164602644a18e5107a62dec11a87b9004d019e105820116460c7c14c874701ea26ec420809903be250c1e98b7b036d016e10580f505322f6c3f88107252e077c378805b19ca4b44598805703e20b44196866b0c8602741268edf04c60c4418788e280b7082c14c81df0de2003c50e8107063e26ec5ed8421164606040db838b00b307c416680f7048d013610582f905fe013419e818316c60aca02bc20b175a22840e08b0b009a1bac284833d22020bfc7b5404d8a320f0a01ac8a1015500ce105860f038221f45a18033033a107c88085911b463a22019c20b054a2d0a013c4f109f209542b58167139100962788d0a801b082c85683f68013070408b80a7062d001e94b8025000e00cc0048019040234ac0068e15004e084414184070b3e003410a81df0406084410283091c2a2f6c388824d077a1bcc07c8f3107460e84250848903fe0fa46fa402783be385470983c8803317fc100400983be00cc10182e31a560094003800d042a0c2470a886117b61c4400c81f10b4a0934013803503ba00241088407189636ac17480d1019e0e8c3f580588013082c10a8e150012384c103821d164500d63f0876f186a357c25083d31a420362013c2d1003300cc6958025000e00348bd8019041638540128009040e167c2608d2b042a0c240ef8e1517b609341de86f31c261f84706828d164608140138501206a2e843c880c107ce0f0429b849500ca07ec14584ec806700ac003400d83be38544308bdb0e22023c01a82010ea600740f885a50be600ac101812500660034108803b03ba0bb46d582e90eba45dc1d183a1085a15e4121805b11f625643e68067058611dc0d9403b841638542d28227224e2db420b80bf22223fb2006d011001900ce10581df006a08043a9808f003a07c42f98e150b4a00ac101812510c21c441e984f5224e0034108803305d900d6105808f03be38544308bdb0e22134420c81dd055200740f885a5077a00ac101800d04220bb41748cc30a9e00ec213842d1dba0e8416880350b4a19b48be86c504663634111403b8a9e0f64019c3d70ec100361058e15179a05d405f90291645001e1058841001a080c00389bb1a562f6c01281df1cd200cc10a82c9061226c42cc90311b3e09cc12f87b904ee01b415188f51212243401d84130c4a14340e981e880770c240a781d304ea0a4402a8f52806726ec695800d0406001c10087591cd20094388831f007612641f7806d1212) (q (ReplayFast.packedGroup 6 0x171c18d40158416167c1fa801503e21a04165403d8416000401d89bb00360dac003804b089e1dec30985931b2a1ad417e84ff00ca11cc21c83cd0a823f1401f80a08077082c4dd80070422006c1b580f5164600ec5bd83d306860f8467e8943013100ee59189bb0036001c01d834316f5006e00081df003626ec003821117b603d40008379164600f41008387008600d41a18215048e08d412f8b8316ca379c2978fdb0ca214841e84043841600f41008753137603d418f8015008302640db8298807b2c8c4dd80070422000407a803b006a0d0c10a824504ae091c11a825f0cd62e0c06d8de680772c8c00385fb137608443f88015038e0a6401cc2cd04320f8c0a8401b84163534031833d0033150c19584df118d0056105836b1ac9003e1058063001d004610581f315f1003e14385b11f861e94228400784162104105800106d2001c007801517b607740ef8203137600642cf801103822c74083821500a2080419785ff182237d492480a71b5a0f1c09081fd0c1e10540f8401180320004003800f002a26ec1018379164606540588011042900661058001000e003c00a81df03ba02141b483ad0036070458e8019020e08041978039204a37c201cc201040636b435e8bdb0002190c01c863d02b649245b2832d0f320cac30785170a3e0a140d040398f3615e412084fc8037082c0008007001e00544dd820303be07745ed8369075a2c8c0ca85fb00223ba40838215055608040118257078e04cc1568643012900561058369075a38545be83ff1dca248c163831d08a602dc0da80148033082c000800f163a041c00c401184160da41d683f908aa0b1c962400f841600041d6800f03be08040088e1507fe00e401740118416000400782010bfe0cbc003820303be2f6c15a823906d20eb42108379137600ec008859f18220c5c92480a7063a07941778de108fe1c440bf879d02220f1c0fe8083125a10543e087f3096a32da008c20b001e08040ef801102620a641c1801b20f607c201dc20b13760004007820104062f6c11c8369075a03d459183c502f60044060403991322cba00dc20b06d20eb4307851706e607e417d892104e204142ed401184160eb401e81a6800f082c0008369075a001c23389bb03be006c0288011007207044508f6b1126115c1fe8b4b03e202ac026403984020f24012c20b00020eb400480630046451c10a401b8416000423389bb08420de4083831f1e4e124c58e81f1059a0a641308c5f046e08640c287c7103500461058001075a1c3427181c1114202e444980e11695001e105800106d20eb40078b43000e00440ef82150402008c1e480088023082c18083ad16fa0ffc44b924c8013082c1d681d8800f082c000800f075a0da45a184211ee6046c03340018002002400880068003082c4208009000e016c0038009006a082c000803907ea006c271802503be080c10081f104ce00ec14c401b841600e40008e1507ea167c06986bd01ea0024003834709a21064025816d0c2602d45a78bdb1a5608440ef820305a207c414c86f10cc60ef45ac8041219e2d2402e8485015e0ea400d40418de209341888e150cc61e742d48dc30d4e49242c3847b02a613dc2508e9e8073000470a8079041600240008419004a030c1014009800e0024013820b0012000470a800700fe2f3407280bf01c604f2004c0070072002402b4039841621041058025001e00240008e151a56077c10a8201061200bc0c381f1033e384c14c402f8b3e12a4591402580560002004c0010012005e1058bcd017e3854570813c8013000420282f10f5a44640064001800e002402d800700120004008c21106ae081a000c007001200d4004800100221654183800900d500461058841041634ac00883f5002e07c2008c001016a34ac00489bb04220f6c10c866b004a0b02004c20b1082002400380270012001c03f89bb005e001c1a380410a8e004403e871101ea00045ed8d2b03be080c16881f11cd2107401c8681013a112a01cc2dd00671f8c27c897e805f004400480071a56005c0f8807d00fd005e60389bb0bd216740ef808f053100460048007004e000469589bb0012001c1a380f5002e2b6403f831f005e1c4402085471646080c16680c703e23b847348010805f26ec04f8b22802f0024003807f0002005c004812f1376021400383471b4e0f4c10c82350cd61ee401291350e55009610580011376001c1a38da707a608d414c81271901005e1058c01020d0026003801700ae082c00b80090d7a08e400080f5001e4a5c15a802509c634ac4dd82150592077c1018201065a07c410c83770d021a2c2cc83c705d60a8c48c88c1008a1882012c20b0002003c012801700124a5c5ed8d2b1376085416481df065e080c10083090bfe08641e3825f005e167c1f78c111f8e492414f862303ee07a41488cf8805f145c105800f01ae00ba00bc20b004a0004420912707a603bc15a89bb03be0cbc1008043086e005a012c025000200cc4dd40258416210400480011a5602d401282070c062dac01c81f10b3a0a644dd808f03bd00e618f82390802003403b85470b5a0a644dd81df04020e0c1a982ef06de0fb4400818919b5009610580b5001e01f414c838307620c8a004c20b1082002400380570416000401282b5001226ec11c80f500de34ac59182c90402) (ReplayFast.packedGroup 6 0xbc5a08bc303e21ef4256861904b900de764820c805f1bc41628b408043001c108800f04060ba45ed800106f20d146d54019800e003c00d81df042a080c1088bdb0002008400c802f03e200e42d28eaf053226ec1688aff01e608041978f85249204b2017c019004208e4003800f003600d40ef8215040608445ed80010b3e00bc01b8299015606443f0860f0d3a166c0b540378de2284c5a48cc1049a09e4242830b06320c0c48183391e1a07b2017c021000e167c00c8239001e006c01a81df042a080c10880f513760d0c22f837b180a091424c83a7046a0f940368b230cd60a643dc82e7120624246d48d71082500660108019000e003c00d80010f3200bc01b803905323b2407987e1028e0b4410683170f2239c4053838d04a2016201cc02103e21694007801b03be08541018bdb0de20ae4126830b061a0b4466584eb065100de00d8021005e00043cc81df006e1bc414c87e1021a051a01bc799001e006c010802f006e00042cf820303be1e743cd821517b603d413c824d0616370c32692490b6e0cbc1b886110cd6012a01bc0010bc617ec2ff8b23015e0802017c215000e00d40078203042203d44dd834306f6301411a87f507c9008611c8007001e006c01a81df042a080c10880f5000238544dd834306f60e9c11a825f05321ee4010802f03e20dfc11f82a304ee0b44480890711f63b5c67381b31d8e2c84216402f8002003c003801b006a080c70a89bb06860e9c14c82350f7200840ef8d35040201041b98b6500a2023a010c799014210fc8108375214201fc052401ba52e006c003800f0002008401b89bb005e07c4340821907a63662017c001000e003c01b89bb0036080c6d383d3074e027414c402183be008418f800f0406001c10880f51c2a26ec01781f1065a0b4413d837b06fe0a8c13b88c1120e251401c805b03ba0bb41748cc305c23b646d2804722ee3f1c5b2815b0ca500e600d80010472004401c8227013e416c2158a0e8073008418f800f07060a648008475039a085a017ce150036003c1018001088204540358da707222c8c1c18bb315ba05241004021a52e003c101800704222f6c000837903be00e401b859f137600bc02d81dd09320ba41bd845f053e04443268edd1f8e0f4c010807d03e100be0008007001e00dc4dd802f03e21a040588352805f001c0ef8365038e00bc1004039801e077c101800704222f6c07a8e15137602cc02d81dd05d20dec01c81f1065a0b441bb837f05460a7c46081112492122c38080470eb500e670a801b0002110408a8775007102ce70a89bb001e077c18f8203000e08445ed8239016607c419682d106ee0dfc1bd82a3053e241c0889249065e1bfc183824d07060a640ea90008167385400d800f000204546d3829907a60dba058c33500dd00de207803716ae0ac2047c0a7011d02be34e804b8032012c09f90210fce2d5c3db818b191d02ae5db84a30f6e1fb458640a18f3206c204fc40d006d027600d800100d6369c07183911bf20f4c20785e1137619ac10c400f8056003a04cc1a7041502566aa820a811f2484105408b9dca082a042cafd0415020e5be820a80ff02cc105407d9286082a03cc25b041501de076820a806f00dc105406fa24e082a035d02d0415019e7e1820a80cb2dd4105405f86b6082a02cc31d041501461da820a809b0edc1054045875a082a021c1f3041500fe1b3820a80770d74105401b86be082a00cc36b0415005619e8018801f4a5c00380f5002a08440ef82a900b626ec00d805104020cbc2ff804100860d0c10a825f046a003c22f859f062e3d1492488e706663d3a007c201007e086433582350f720004307803b0bae176c263800f0b7900ee000803b00be0dca021c2010bfe077c003821101ea0c7c021845f062e029c022860f03e20ddc7a286811e9a0f8c70e82288087110401fc32d007e3f1a020c2010bfe26ec003821101ea2c8c1e4838700720d0c10a824704be08d45c18dd71be900e64dd800704222c8c1c382010bfe03d4000831f0072045419681f1059a0a846fa827b06622b8a01cc20b063e26ec07a80408037001c0ef801500b607744dd82a9042203d401c801b0686085412f82190086117c21c868109ce0a641c286f1184609dc13c80d48087001c02d81dd043219ac11a87b90422006c10a90df0b26184c5ed80f50b1e00ec27382d103e23b5c01f83a518a6239c24283048077082c10a81dd000e084400082991846003c6a78063087e02fc4fd401b89a2001c10880f500020de418f801b00860a64168832d03e20e14378827b07120a7c151824d117e011c026803b1e9a025c114404d83e20b445ed83a518a6024c24281f5119e07441244039800e077c00a805b137608445ed80f500020de4591838700720d0c10a824704be08d40118b831bce139c32883d10c9e0a645d485208073082c59185fb000e077c00a89bb055208443f8800100360a6407f81b700710116105835f023a02fc07181f10be63d32021c20b06be40b46d380e30722040201ec063007a006201fc03f0001006600c820a807f082c321801980c6006200dc01b041500f621e839a80770004321842880371d9c557840d006d005600380f50472006c5ed821103be26ec01d859f007a080419787530bfe3f1c92485b908be005401a8343042a3d1411a825f11ce))) (q (ReplayFast.packedGroup 6 0x8441018bdb03ee148414f84f3056e0f4c10640138fc20004003820717b60de400e869d166e08548c98d1f0d4e0f4c392807b09e5004600382071c2a00540008bdb06f201a472081f1003a08541ef834b09e60b9c290400f8106384c6dc81230cd6004a006c003000a080c00382070c060a6400682111c2a167c0ef86f1049a00545ed800b00221af400781f116a6099c0ab87bf039100562cf86030c3d00460ef8003000a080c14c8e150b3e1bc4126800d0422002c00786bd17b6004450987bd00ea0c8c8c582150aaa154410782790ee6088a008c003000a080c00382070c0600542df800d0422385443081df17b600041bc829f055a004401c805509a2072200ac1df00ba0ae403a8214802309dc303852d11ea19340aa400f8de2385400382070c06198c2cf800117b60de40bb80691c822d5c0f8869d11123c8c1e98215175213cc13c830b0a42057470c400b800e081c0018e1500022c8c00d800b0c8a07bc0f8400d83be1bc400380010106048c1ff82070c06077c01083151c2a2c8c00986450cd619bc3368673223202440f8800d042900160158003800e081c00782111376180c0ef8bdb0006080c1bd80050d7a004422f859f0932198c14f82ad0072134430f83ba80230004003820703be180c007821106ae000c00880050d7a26ec101837b17b600540ee82e9004607c4196837706fe0a7c4a080290222330c76c86531f8e0eea014c1a91daa10ba011c02d06e604bc028827f00662bcc58d4015800226ec0208037046a08643dc866b00e20cf4028827f12fe14d41cd4011840608444dd8bdb05320e0c3788bc1071e0dbc102805307a60d0c06581a9015a3d8407e40059376001c103800f0422000c101837b00020d5c30181df17b62c8c1b68ce9070e0aac14f82811266001400883d3008207746d084e9073e08041cb83951a2e05040a183af14024824248825880230dec1558387055a08d421682e70ff23362002c20313762f6c14c835307062f2455584870ca205643b6846a8007001c103800f04220d5c4dd860303be2f6c00087f100461af400a859f0cc6000c0d5829903e21f3c6e68201065e492400281dd06fa3c64250893d0e6a3db40fe40058046000400a859f001e001c103860300060a6410887f1137606ac0f88dcd065e49240ef82011f8e117c1ab8bdb047201044d782af042a171c1ce4003800e081c007821103be180c0118001002a198c2cf89bb08be1fc41ab8bdb06f21bc409d838f095e01b414082a3055a09344a78909126624e401781f100220774002800306260bcc1f0848517521e7c86740038b3e000c04980970136140c2db831701fa086c321860d0b260892008c001002a1fc411c8011005100be0008379025500a600382070422180c331835717b608541a1830b04962ea432681c2802308e4000831f0076416c00881d5072230e46708a190d4e12842c585e10ade14540744015802a014401e40238fe200040038207001e08441ab89bb0c062c8c1b6801f070e018c011829900520f4c1cb8067009a137c39c4029846a2fac15740239376001c103800f04222c8c301836d04760e1c00f835703be2f6c00086f10276054414f8281055a16fc48789330046077400284e502b2362c0fb900512dd008e108823900620d0c0eb400f809600044dd8007040e00840178203004600d40148215001e0f1c0de8499053e0ab40f88c391b5200e62cf8007040e180c0ef8bdb065e0c5c92480a902220232014c001008a3dcc0144035804202641958727067a00cc4f54023805e0004010804b008a26ec0ef8379032a2c8c0518099064204cc01a802302fd00be0258001004201144dd8007040e1f3c02188a1007a00bc0238039042a08c40de81f100f21cd2025c4210532012c0ef82990de226ec5ed800106f2080c1a9838306de1c7c0c48555178204ec0a6881a8097000402289bb000e081c02188a1007a011c10a81bd009607c2017c8a10042011401f802e809700044508047042a011401e859f03be1bc4126830b000e081c301866304f22f6c30583f1001e0ab404883030c86193424280bb00e6129410040478002011401483f90129010e3f889bb000e081c30181df1646007c012404187a601bc1a1403982c20182014c0070002451c962805f0052248c02c403780860bda01ac001000e008404c8081078219ac6a98a75144a08644cf8cb8806300ec1c8875103961a9a017c065060202240df8d4f084900861fd82850115006e01580fa801f1a1c1f98218800f003c0038019a52e0b8a003d297003608540038035001e080c10880f503be00640ee82e9005e0bb466187b90a9e00c40f8803710c2385401c804105a22bfc665802103d63082020c86107ba0f7c3b040398036001c00780350032077401782030422330c17687b90a9e00c40f881df042a2f6c1078b49008209745e181e707be0c340944037842a08444dd834306f60dfc11f8edd15e210b2018c0070422003c10182e903be00d407a80010b7e00dc01c84a30322183c34e888907a61044020803105310106007820312de330429280208073085410889bb06860dec60283e4806f08541088e1513760d0c1bd8245085a09bc36185aa805f00640ee8007001e006c01a81df042a080c1088bdb00021e643cd879d00420f4c1a183dd07be00dc14c86f1041e) (q (ReplayFast.packedGroup 3 0x37341b14009a52e0024000800b0fae26ec02287f1000e000c15481df0ea601dc10080bd003e2c8a004d2970002002c3eb804500060aa40ef8009017a0092004c007007e0004005804f1c0601247b980450012018c0b28431010a0e6c6a78fd50f1603c44948479010d002e94b800303be1cec14c4003a52e000a002c7b9040a30f2001c003000e081c000800506ae009c02b821106c2005a002c00d000a000c00087e1001e002c2a387b720b20832005c003000a080c00382070c0638540ef8663001a000400782110022002c35e8711002a21845ed83790d1a004c0f8801b0f3a1ffc0968761042a0adc207820c8037) (ReplayFast.packedGroup 2 0x7b38003003200ac94b89bb0012002c00180010552077c0208753040200340028f4505a607c2002c00d0012002c00182a903be1d4c10080dd042a01044dd8211000e081c39b802d00ee07c419680c9046a00147f7400d8012002c00182a903be1d4c10080dd000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h42 h58 h59 h62 h64 h117 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2883 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z4024,Z895,Z895⟩,Z1565,(R u42 Z2238 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z4105,Z1041,Z1041⟩,(R u42 Z1698 42),Z2394⟩,⟨⟨(R Z553 u140 140),Z3491,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1207,Z1852,Z2560⟩,⟨⟨(R u7 Z700 7),Z3915,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1449 u157 157),Z2034,Z2695⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4045,Z928,Z928⟩,Z1587,Z2279⟩,⟨⟨(R u65 Z399 65),Z3310,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1086 70),Z4133,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2416⟩,⟨⟨Z579,Z3610,Z579,Z579⟩,Z1327,(R u6 Z1912 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1483,(R u57 (R u42 Z2072 42) 57),(R u117 Z2780 117)⟩⟩,⟨⟨⟨Z141,(R u122 (R u121 Z2981 121) 122),Z141,Z141⟩,⟨Z963,Z4063,Z963,Z963⟩,Z1624,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z477,Z3353,Z477,Z477⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,Z2439⟩,⟨⟨Z622,Z3742,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1950 70),Z2652⟩,⟨⟨Z784,Z3966,Z784,Z784⟩,Z1519,Z2181,Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3211,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z4083,Z993,Z993⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,Z1172,Z1830,Z2474⟩,⟨⟨(R u70 Z661 70),Z3868,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,(R u71 Z1994 71),Z2675⟩,⟨⟨(R u65 Z830 65),Z3991,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1541,(R (R Z2222 u105 105) u123 123),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2891,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,(R Z4030 u62 62),Z902,Z902⟩,Z1570,Z2242⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,Z2399⟩,⟨⟨Z558,Z3505,Z558,Z558⟩,(R u57 Z1229 57),Z1880,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3924,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u157 157),Z2043,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2923 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z935,(R Z4049 u26 26),Z935,Z935⟩,(R (R Z1610 u64 64) u160 160),(R Z2298 u173 173)⟩,⟨⟨(R u42 Z425 42),Z3315,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1095 70),(R Z4138 u62 62),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2421⟩,⟨⟨Z590,Z3633,Z590,Z590⟩,Z1336,(R u6 Z1921 6),Z2639⟩,⟨⟨Z751,(R Z3948 u26 26),Z751,Z751⟩,(R (R Z1506 u26 26) u62 62),(R u57 Z2080 57),(R u117 Z2784 117)⟩⟩,⟨⟨⟨Z164,(R u57 Z3118 57),Z164,Z164⟩,⟨(R Z975 u148 148),Z4068,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1628,Z2333⟩,⟨⟨Z484,Z3375,Z484,Z484⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3754,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1380,(R u7 Z1962 7),Z2656⟩,⟨⟨Z790,Z3974,Z790,Z790⟩,Z1528,(R (R Z2191 u59 59) u171 171),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3231,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,(R Z4088 u62 62),Z999,Z999⟩,(R u1 Z1653 1),(R Z2381 u106 106)⟩,⟨⟨Z516,Z3425,Z516,Z516⟩,Z1181,Z1834,Z2484⟩,⟨⟨(R u70 Z670 70),Z3897,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R u71 Z2002 71),Z2680⟩,⟨⟨Z852,Z4003,Z852,Z852⟩,Z1546,(R u42 Z2226 42),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2898,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4034,Z911,Z911⟩,Z1575,Z2258⟩,⟨⟨(R u1 Z373 1),Z3294,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z4124,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2407⟩,⟨⟨Z566,Z3546,Z566,Z566⟩,(R u57 Z1235 57),(R u117 Z1886 117),Z2594⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,Z2051,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R Z4054 u26 26),Z945,Z945⟩,Z1614,Z2304⟩,⟨⟨Z448,Z3319,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4143,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2427⟩,⟨⟨(R Z602 u5 5),Z3645,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z760,Z3952,Z760,Z760⟩,Z1510,(R u42 Z2126 42),(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z190,(R u122 Z3196 122),Z190,Z190⟩,⟨Z981,Z4073,Z981,Z981⟩,Z1633,(R u42 Z2342 42)⟩,⟨⟨Z493,Z3382,Z493,Z493⟩,⟨(R u71 Z1150 71),(R Z4165 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2463⟩,⟨⟨(R u6 Z642 6),Z3811,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,(R u7 Z1971 7),Z2660⟩,⟨⟨(R u1 Z800 1),Z3979,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1533,Z2203,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3235 u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z4094,Z1003,Z1003⟩,(R Z1661 u161 161),Z2385⟩,⟨⟨Z525,Z3443,Z525,Z525⟩,Z1190,Z1841,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z677 70),(R Z3907 u26 26),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1424,Z2011,Z2684⟩,⟨⟨Z872,(R Z4012 u62 62),Z872,Z872⟩,Z1552,Z2230,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2902,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z4040,Z921,Z921⟩,Z1581,(R Z2272 u106 106)⟩,⟨⟨(R u1 Z383 1),Z3300,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z4129,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,Z2412⟩,⟨⟨Z575,Z3557,Z575,Z575⟩,(R u122 Z1314 122),(R u117 Z1895 117),Z2607⟩,⟨⟨(R u71 Z729 71),(R Z3935 u62 62),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2061,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u122 (R u121 Z2974 121) 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z951,(R Z4059 u26 26),Z951,Z951⟩,Z1620,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z469 u106 106),Z3325,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,Z2432⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,Z1356,(R u70 Z1944 70),Z2648⟩,⟨⟨Z775,Z3959,Z775,Z775⟩,Z1514,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 Z3201 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z4077,Z986,Z986⟩,Z1637,Z2359⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,(R u71 Z1156 71),(R Z1825 u164 164),Z2470⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R u7 Z1978 7),Z2664⟩,⟨⟨(R u1 Z809 1),Z3985,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1537,(R Z2218 u105 105),Z2838⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3246,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),Z4099,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R (R Z1687 u105 105) u113 113),Z2389⟩,⟨⟨Z532,Z3471,Z532,Z532⟩,Z1198,Z1848,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z691 7),Z3911,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2023,Z2690⟩,⟨⟨Z882,Z4018,Z882,Z882⟩,Z1561,(R u42 Z2234 42),Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2884 u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z4025,Z896,Z896⟩,Z1566,(R u42 Z2239 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1043 117),Z4106,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1699,Z2395⟩,⟨⟨Z554,Z3495,Z554,Z554⟩,Z1210,(R (R Z1875 u5 5) u53 53),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3916,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u157 157),Z2035,Z2697⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2909,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,(R Z4046 u62 62),Z929,Z929⟩,Z1592,Z2280⟩,⟨⟨(R u65 Z405 65),Z3311,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4134,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2418⟩,⟨⟨Z580,Z3611,Z580,Z580⟩,Z1328,(R u6 Z1915 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z745,Z3944,Z745,Z745⟩,Z1484,(R u57 (R u42 Z2074 42) 57),(R u117 Z2781 117)⟩⟩,⟨⟨⟨Z161,(R u122 (R Z2998 u106 106) 122),Z161,Z161⟩,⟨Z965,Z4064,Z965,Z965⟩,Z1625,Z2329⟩,⟨⟨Z478,Z3357,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4154,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,Z2444⟩,⟨⟨Z625,Z3743,Z625,Z625⟩,(R Z1373 u123 123),(R u70 Z1951 70),Z2653⟩,⟨⟨Z786,Z3968,Z786,Z786⟩,Z1520,Z2183,Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3225,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4084,Z995,Z995⟩,(R u1 Z1647 1),(R Z2376 u106 106)⟩,⟨⟨Z510,Z3417,Z510,Z510⟩,Z1174,Z1831,Z2476⟩,⟨⟨(R u70 Z664 70),Z3870,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,(R u71 Z1997 71),Z2676⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3999,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1543,Z2223,(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2892,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z4031,Z903,Z903⟩,Z1571,Z2243⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3291,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z4111 u62 62),Z1057,Z1057⟩,(R u42 Z1707 42),Z2401⟩,⟨⟨Z560,Z3519,Z560,Z560⟩,(R u57 Z1231 57),(R u117 Z1881 117),(R u122 Z2578 122)⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u157 157),Z2045,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2924 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,(R Z4050 u26 26),Z937,Z937⟩,(R (R Z1611 u64 64) u160 160),(R Z2299 u173 173)⟩,⟨⟨(R u42 Z428 42),Z3316,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1097 70),Z4139,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2422⟩,⟨⟨Z596,Z3641,Z596,Z596⟩,Z1339,(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z752,Z3949,Z752,Z752⟩,(R (R Z1507 u26 26) u62 62),(R u57 Z2081 57),(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z187,(R u57 Z3124 57),Z187,Z187⟩,⟨(R Z976 u148 148),Z4069,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1629,(R u42 Z2334 42)⟩,⟨⟨Z486,Z3376,Z486,Z486⟩,⟨(R u71 Z1144 71),Z4162,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1794,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,Z1381,(R u7 Z1965 7),Z2657⟩,⟨⟨Z792,(R Z3975 u62 62),Z792,Z792⟩,Z1529,(R (R Z2193 u59 59) u171 171),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4089,Z1000,Z1000⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z519,Z3427,Z519,Z519⟩,Z1184,Z1835,Z2485⟩,⟨⟨(R u70 Z673 70),Z3901,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R u71 Z2003 71),Z2681⟩,⟨⟨Z858,Z4007,Z858,Z858⟩,Z1547,(R u42 Z2227 42),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2899,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z4035,Z913,Z913⟩,Z1576,Z2267⟩,⟨⟨(R u1 Z376 1),Z3296,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4125,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,Z2409⟩,⟨⟨Z568,Z3548,Z568,Z568⟩,(R Z1237 u26 26),Z1889,Z2601⟩,⟨⟨(R u71 Z723 71),Z3932,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,Z2054,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,(R Z4055 u26 26),Z947,Z947⟩,Z1615,Z2306⟩,⟨⟨Z450,Z3320,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2429⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨Z761,Z3953,Z761,Z761⟩,Z1511,(R u42 Z2135 42),Z2793⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 Z3197 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z982,Z4074,Z982,Z982⟩,Z1634,(R Z2353 u62 62)⟩,⟨⟨Z495,Z3384,Z495,Z495⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1820 u164 164),Z2465⟩,⟨⟨(R u6 Z644 6),Z3817,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1392,(R u7 Z1974 7),Z2661⟩,⟨⟨(R u1 Z804 1),Z3980,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2205,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4095,Z1004,Z1004⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨Z526,Z3445,Z526,Z526⟩,Z1191,Z1842,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z679 70),(R Z3908 u26 26),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1425,Z2016,Z2685⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,Z1553,Z2231,Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z4041,Z924,Z924⟩,Z1584,(R Z2273 u106 106)⟩,⟨⟨(R u1 Z385 1),Z3304,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),(R Z4130 u62 62),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u106 106),Z2413⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,(R u122 Z1315 122),(R Z1900 u69 69),Z2610⟩,⟨⟨(R u71 Z730 71),(R Z3936 u62 62),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1479 u89 89) u125 125),Z2062,Z2765⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u122 (R u121 Z2976 121) 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,(R Z4060 u26 26),Z952,Z952⟩,Z1621,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z472 u106 106),Z3327,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1118 7),Z4149,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,Z2433⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,Z1365,(R u70 Z1946 70),Z2649⟩,⟨⟨Z777,Z3960,Z777,Z777⟩,Z1516,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2811⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 Z3202 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z4078,Z987,Z987⟩,Z1638,Z2363⟩,⟨⟨Z503,Z3390,Z503,Z503⟩,Z1158,Z1827,Z2471⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1402,(R u71 Z1988 71),Z2665⟩,⟨⟨(R u1 Z811 1),Z3986,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1538,(R (R Z2219 u105 105) u123 123),Z2839⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3247,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,(R Z4100 u62 62),Z1035,Z1035⟩,Z1693,Z2390⟩,⟨⟨Z538,Z3472,Z538,Z538⟩,Z1200,Z1849,Z2541⟩,⟨⟨(R u7 Z694 7),Z3912,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1429,Z2025,Z2692⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,Z1562,(R u42 Z2235 42),Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2885 u64 64) u184 184),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4028,Z898,Z898⟩,Z1567,Z2240⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1045 117),Z4107,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u42 Z1701 42),Z2396⟩,⟨⟨Z555,Z3500,Z555,Z555⟩,Z1212,(R (R Z1876 u5 5) u53 53),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3919,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u157 157),Z2038,Z2699⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2910,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4047,Z931,Z931⟩,Z1595,Z2289⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3312,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1091 70),Z4136,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2419⟩,⟨⟨Z586,Z3613,Z586,Z586⟩,Z1333,(R u6 Z1918 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z746,Z3946,Z746,Z746⟩,(R (R Z1503 u26 26) u62 62),(R u57 Z2076 57),(R u117 Z2782 117)⟩⟩,⟨⟨⟨Z162,Z3052,Z162,Z162⟩,⟨Z970,Z4065,Z970,Z970⟩,Z1626,(R u42 Z2330 42)⟩,⟨⟨Z480,Z3372,Z480,Z480⟩,⟨(R u7 Z1130 7),Z4155,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,Z2450⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),Z1952,Z2654⟩,⟨⟨Z787,Z3972,Z787,Z787⟩,Z1522,Z2185,Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3226,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,Z4086,Z996,Z996⟩,(R u1 Z1649 1),(R Z2378 u106 106)⟩,⟨⟨Z512,Z3420,Z512,Z512⟩,Z1176,Z1832,Z2482⟩,⟨⟨(R u70 Z667 70),Z3871,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1409,(R u71 Z1999 71),Z2677⟩,⟨⟨Z845,Z4000,Z845,Z845⟩,Z1544,(R u42 Z2224 42),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z4032 u26 26),Z905,Z905⟩,Z1572,Z2254⟩,⟨⟨Z368,Z3292,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4112,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1710 42),Z2404⟩,⟨⟨Z561,Z3524,Z561,Z561⟩,(R u57 Z1232 57),Z1883,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2048,(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,(R Z4051 u26 26),Z939,Z939⟩,(R (R Z1612 u64 64) u160 160),(R Z2301 u173 173)⟩,⟨⟨(R u42 Z434 42),Z3317,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1099 70),Z4140,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2424⟩,⟨⟨Z599,Z3642,Z599,Z599⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z755,Z3950,Z755,Z755⟩,Z1508,(R u57 Z2083 57),(R u117 Z2786 117)⟩⟩,⟨⟨⟨Z188,(R (R Z3129 u53 53) u62 62),Z188,Z188⟩,⟨(R Z977 u148 148),Z4070,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1631,(R u42 Z2336 42)⟩,⟨⟨Z487,Z3378,Z487,Z487⟩,⟨(R u71 Z1146 71),(R Z4163 u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1795,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1382,(R u7 Z1967 7),Z2658⟩,⟨⟨(R u1 Z795 1),(R Z3976 u62 62),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1530,(R (R Z2194 u59 59) u171 171),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4090,Z1001,Z1001⟩,(R u1 Z1656 1),Z2383⟩,⟨⟨Z521,Z3430,Z521,Z521⟩,Z1186,Z1837,Z2486⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R u71 Z2004 71),Z2682⟩,⟨⟨(R Z866 u26 26),Z4009,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1549,Z2228,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2900,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4036,Z916,Z916⟩,Z1578,Z2269⟩,⟨⟨(R u1 Z379 1),Z3298,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1731,Z2410⟩,⟨⟨Z569,Z3550,Z569,Z569⟩,(R u122 Z1308 122),(R u117 Z1890 117),Z2604⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1476 u89 89) u125 125),Z2059,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,(R Z4056 u26 26),Z948,Z948⟩,Z1616,Z2311⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨Z1105,(R Z4145 u62 62),Z1105,Z1105⟩,Z1772,Z2430⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,Z1512,(R (R (R u42 Z2138 42) u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z983,(R Z4075 u62 62),Z983,Z983⟩,Z1635,Z2357⟩,⟨⟨Z496,Z3385,Z496,Z496⟩,⟨(R u71 Z1153 71),(R Z4167 u62 62),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1823 u164 164),Z2467⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1393,(R u7 Z1976 7),Z2662⟩,⟨⟨(R u1 Z806 1),(R Z3983 u26 26),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1535,Z2214,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3237 u59 59) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4096,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,Z1194,Z1846,(R u57 Z2497 57)⟩,⟨⟨Z682,Z3909,Z682,Z682⟩,Z1426,Z2019,Z2686⟩,⟨⟨Z876,(R Z4016 u26 26),Z876,Z876⟩,Z1555,Z2232,Z2863⟩⟩⟩,⟨⟨⟨⟨Z35,Z2906,Z35,Z35⟩,⟨Z925,Z4042,Z925,Z925⟩,Z1585,(R Z2275 u106 106)⟩,⟨⟨(R Z391 u137 137),Z3305,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u106 106),Z2414⟩,⟨⟨Z577,Z3602,Z577,Z577⟩,(R Z1316 u89 89),Z1905,Z2613⟩,⟨⟨(R u71 Z732 71),Z3937,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1480 u89 89) u125 125),(R u57 (R u42 Z2067 42) 57),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 (R u121 Z2977 121) 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R (R Z4061 u26 26) u62 62),Z954,Z954⟩,Z1622,(R Z2326 u125 125)⟩,⟨⟨(R Z473 u106 106),Z3328,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1777,Z2435⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1947 70),Z2650⟩,⟨⟨Z778,Z3963,Z778,Z778⟩,Z1517,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2812⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 Z3203 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4080,Z990,Z990⟩,Z1639,Z2365⟩,⟨⟨Z504,Z3412,Z504,Z504⟩,Z1163,Z1828,Z2472⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,(R u71 Z1991 71),Z2666⟩,⟨⟨(R u65 Z821 65),Z3987,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1539,(R (R Z2220 u105 105) u123 123),Z2840⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3257,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1037 117),Z4101,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u42 Z1695 42),Z2392⟩,⟨⟨(R Z550 u140 140),Z3488,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1202,Z1850,Z2544⟩,⟨⟨(R u7 Z695 7),Z3913,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1434,Z2028,Z2693⟩,⟨⟨Z889,Z4020,Z889,Z889⟩,Z1563,(R u42 Z2236 42),(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2890,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z900,Z4029,Z900,Z900⟩,Z1569,Z2241⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1048 117),Z4109,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u42 Z1704 42),Z2398⟩,⟨⟨Z557,Z3501,Z557,Z557⟩,Z1213,Z1879,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3920,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u157 157),Z2042,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2911,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z933,(R Z4048 u26 26),Z933,Z933⟩,(R (R Z1609 u64 64) u160 160),(R Z2297 u173 173)⟩,⟨⟨Z421,Z3313,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4137,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2420⟩,⟨⟨Z587,Z3632,Z587,Z587⟩,Z1334,(R u6 Z1920 6),Z2626⟩,⟨⟨Z749,(R Z3947 u26 26),Z749,Z749⟩,(R (R Z1504 u26 26) u62 62),(R u57 Z2078 57),(R u117 Z2783 117)⟩⟩,⟨⟨⟨Z163,(R u57 Z3117 57),Z163,Z163⟩,⟨(R Z973 u148 148),Z4067,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1627,Z2331⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨(R u71 Z1139 71),(R Z4156 u62 62),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,Z1958,Z2655⟩,⟨⟨Z789,Z3973,Z789,Z789⟩,Z1523,Z2188,Z2824⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3227,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4087,Z998,Z998⟩,(R u1 Z1650 1),(R Z2380 u106 106)⟩,⟨⟨Z513,Z3422,Z513,Z513⟩,Z1178,Z1833,Z2483⟩,⟨⟨(R u70 Z668 70),Z3896,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,(R u71 Z2000 71),Z2679⟩,⟨⟨Z849,Z4001,Z849,Z849⟩,Z1545,(R u42 Z2225 42),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4033,Z907,Z907⟩,Z1573,Z2256⟩,⟨⟨(R u1 Z370 1),Z3293,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4123,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2406⟩,⟨⟨Z564,Z3545,Z564,Z564⟩,(R u57 Z1234 57),(R u117 Z1884 117),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2049,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z88,(R u57 Z2926 57),Z88,Z88⟩,⟨Z942,(R Z4053 u26 26),Z942,Z942⟩,(R (R Z1613 u64 64) u160 160),(R Z2302 u173 173)⟩,⟨⟨(R Z442 u26 26),Z3318,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u70 Z1100 70),Z4141,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2425⟩,⟨⟨(R Z601 u5 5),Z3644,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1925 6),(R Z2643 u113 113)⟩,⟨⟨Z758,Z3951,Z758,Z758⟩,Z1509,(R u42 Z2122 42),(R u117 Z2787 117)⟩⟩,⟨⟨⟨Z189,(R u122 Z3195 122),Z189,Z189⟩,⟨Z978,Z4071,Z978,Z978⟩,Z1632,(R u42 Z2340 42)⟩,⟨⟨Z490,Z3380,Z490,Z490⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1798,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3810,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1384,(R u7 Z1968 7),Z2659⟩,⟨⟨(R u1 Z798 1),Z3978,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,(R (R Z2195 u59 59) u171 171),(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z4092,Z1002,Z1002⟩,(R u1 Z1659 1),Z2384⟩,⟨⟨Z522,Z3441,Z522,Z522⟩,Z1189,Z1839,Z2487⟩,⟨⟨(R u70 Z676 70),Z3906,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1423,Z2005,Z2683⟩,⟨⟨(R Z870 u26 26),(R Z4011 u62 62),(R Z870 u26 26),(R Z870 u26 26)⟩,Z1550,Z2229,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,Z4038,Z919,Z919⟩,Z1579,(R Z2270 u106 106)⟩,⟨⟨(R u1 Z382 1),Z3299,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1071 6),Z4128,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1741 u106 106),Z2411⟩,⟨⟨Z574,Z3555,Z574,Z574⟩,Z1312,(R u117 Z1892 117),Z2606⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1477 u89 89) u125 125),Z2060,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u121 Z2973 121) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R Z4057 u26 26),Z950,Z950⟩,Z1617,Z2317⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨Z1110,Z4146,Z1110,Z1110⟩,Z1773,Z2431⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,Z1353,(R u70 Z1941 70),Z2647⟩,⟨⟨Z772,Z3956,Z772,Z772⟩,Z1513,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2805⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3200,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,Z4076,Z984,Z984⟩,Z1636,Z2358⟩,⟨⟨Z500,Z3386,Z500,Z500⟩,(R u71 Z1155 71),(R Z1824 u164 164),Z2469⟩,⟨⟨(R u6 Z648 6),Z3824,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1394,(R u7 Z1977 7),Z2663⟩,⟨⟨(R u1 Z808 1),(R Z3984 u26 26),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1536,(R (R Z2217 u105 105) u123 123),Z2837⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3245,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4098,Z1032,Z1032⟩,(R u65 Z1679 65),Z2388⟩,⟨⟨Z528,Z3469,Z528,Z528⟩,Z1196,Z1847,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3910,Z686,Z686⟩,Z1427,Z2022,Z2689⟩,⟨⟨Z880,Z4017,Z880,Z880⟩,Z1560,Z2233,Z2866⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2907,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4044,Z926,Z926⟩,Z1586,Z2276⟩,⟨⟨(R u65 Z396 65),Z3306,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4132,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u106 106),Z2415⟩,⟨⟨Z578,Z3603,Z578,Z578⟩,Z1322,(R u6 Z1909 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z735,Z3938,Z735,Z735⟩,Z1481,(R u57 (R u42 Z2070 42) 57),(R (R Z2777 u53 53) u62 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 (R u121 Z2979 121) 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,(R Z4062 u26 26),Z957,Z957⟩,Z1623,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z474,Z3351,Z474,Z474⟩,⟨(R u7 Z1126 7),(R Z4151 u62 62),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,Z2437⟩,⟨⟨Z619,Z3696,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1949 70),Z2651⟩,⟨⟨Z781,Z3964,Z781,Z781⟩,Z1518,Z2170,Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3208 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4082,Z992,Z992⟩,Z1640,Z2369⟩,⟨⟨Z506,Z3413,Z506,Z506⟩,Z1168,Z1829,Z2473⟩,⟨⟨(R Z656 u142 142),Z3867,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1404,(R u71 Z1993 71),Z2667⟩,⟨⟨(R u65 Z824 65),Z3989,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1540,(R Z2221 u123 123),Z2841⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1039 117),Z4103,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1696,Z2393⟩,⟨⟨(R Z552 u140 140),Z3489,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1204,Z1851,Z2547⟩,⟨⟨(R u7 Z697 7),Z3914,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,Z2033,Z2694⟩,⟨⟨Z894,Z4022,Z894,Z894⟩,Z1564,(R u42 Z2237 42),(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
