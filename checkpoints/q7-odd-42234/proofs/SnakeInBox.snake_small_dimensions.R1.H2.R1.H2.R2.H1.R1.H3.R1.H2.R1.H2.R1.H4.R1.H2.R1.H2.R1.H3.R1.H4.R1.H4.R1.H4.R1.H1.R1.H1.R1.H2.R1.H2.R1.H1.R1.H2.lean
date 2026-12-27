import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 974899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 13422960712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691405487) (lf 121510733439131)) (node (node (lf 270353) (lf 16980598971) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (lf 56630687899719) (lf 1810593)) (node (node (lf 48930482233365) (lf 3350935) (lf 48930482233365) (lf 48930482233365)) (node (lf 846776247694688404) (lf 136354877866086) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 12819112095) (lf 13422862408) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 51133264076821) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 8523817079) (lf 1122437) (lf 1122437)) (node (lf 15637881009) (lf 16644186232) (lf 15637881009) (lf 15637881009)) (lf 9371810785588751548590) (lf 51133398294557)) (node (node (lf 14161207443) (lf 16980484285) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (lf 8486430125394151096454) (lf 57731139018789)) (node (node (lf 7969822186296669536392) (lf 3277079) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 135802505322647) (lf 1695823) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 16644087928) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 4353854987594686316566) (lf 69826438324303))) (node (node (node (lf 7379382255801213173892) (lf 17114783927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 131951596797976) (lf 129205167055019) (lf 129205167055019)) (lf 12953559217) (lf 69825364451415)) (node (node (lf 810731505810817156) (lf 17114718399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840803) (lf 14362001492) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 1892455)) (node (node (lf 120409073901723) (lf 3211591) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 8781650092566125297862) (lf 1126029664986939562)) (node (node (lf 801734203301724323) (lf 13422362631) (lf 801734203301724323) (lf 801734203301724323)) (lf 103916399665325) (lf 9076798001593970114710) (lf 131407411994799))) (node (node (node (lf 253969) (lf 136904835801273) (lf 253969) (lf 253969)) (node (lf 11879686309) (lf 138550545711156) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 140202699612375)) (node (node (lf 100615985504407) (lf 16980582641) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140480991253) (lf 139652339056726) (lf 29140480991253) (lf 29140480991253)) (lf 58829979607107) (lf 1108016365787996326)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 136902151184565) (lf 1728595) (lf 68726792429645)) (node (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298010295745849426076) (lf 136903762043081) (lf 508967238280806448)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 14362484822) (lf 15637733541) (lf 15637733541)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 1319057) (lf 16846250203) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 88520954929301) (lf 3195149) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638441930775) (lf 136355146301546) (lf 34638441930775) (lf 34638441930775)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 12819095703) (lf 14362386518) (lf 12819095703) (lf 12819095703)) (lf 105015911276715) (lf 414379549934632980) (lf 9298240007368015970476))) (node (node (node (lf 73735) (lf 8523800679) (lf 73735) (lf 73735)) (node (lf 1044931881714614408) (lf 17046839422) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 9371806279240076607646) (lf 68725718556701)) (node (node (lf 1220629) (lf 69826438225983) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 138551351017536) (lf 12953460909) (lf 12953460909)) (lf 1646665) (lf 468429893160960036)) (node (node (lf 50031738724379) (lf 3178789) (lf 50031738724379) (lf 50031738724379)) (lf 9076653869361651925142) (lf 6375989319) (lf 9150666052579048063176)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860061) (lf 119311441649815) (lf 110620845065368920025317422))) (node (node (node (lf 630789) (lf 9372063017957162926262) (lf 630789) (lf 630789)) (node (lf 1053944579064430763) (lf 100067638165556) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 140203773386943) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170899) (lf 15704342612) (lf 12148170899) (lf 12148170899)) (lf 128106595147913) (lf 4353927054535982596134)) (node (node (lf 981886983818403986) (lf 3178841) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719541) (lf 12396576851988690042896) (lf 68727060930667)) (node (node (lf 10773132750418740527108) (lf 14362001415) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 139100906021021) (lf 48934106603545) (lf 140203773452463))) (node (node (node (lf 1302673) (lf 8389615723) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 109963377180726) (lf 15906218149) (lf 15906218149)) (lf 112713432342723) (lf 140202699579599)) (node (node (lf 118208171532435) (lf 16980517057) (lf 118208171532435) (lf 118208171532435)) (node (lf 270246767524986900) (lf 131956025983066) (lf 270246767524986900) (lf 270246767524986900)) (lf 120410282221763) (lf 1108016365720617126)) (node (node (lf 14832607389) (lf 1187845) (lf 14832607389) (lf 14832607389)) (lf 12953526425) (lf 5704933395) (lf 139104396091627)) (node (node (lf 10846928735012479320070) (lf 17046683655) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823350956091) (lf 14564270233) (lf 16175194321)))) (node (node (node (node (lf 1597587) (lf 2056439) (lf 1597587) (lf 1597587)) (node (lf 12416508041) (lf 15302008932) (lf 12416508041) (lf 12416508041)) (lf 105015911309487) (lf 8191345281055680184474)) (node (node (lf 1812127763) (lf 2072701) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393167559) (lf 7181492323)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (node (lf 4353710855362368028694) (lf 138554572243056) (lf 4353710855362368028694) (lf 4353710855362368028694)) (lf 14832738507) (lf 16712016103)) (node (node (lf 1318945) (lf 15301910628) (lf 1318945) (lf 1318945)) (lf 7010609527555859234970) (lf 1761367) (lf 62129856929895))) (node (node (node (lf 1122439) (lf 7986798647) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 105563317338136) (lf 1400875) (lf 1400875)) (lf 292768064666533920) (lf 16980353243)) (node (node (lf 46731190542357) (lf 572024230268092478) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 119860189937736) (lf 1466419) (lf 1466419)) (lf 48933703852101) (lf 130307766132901)) (node (node (lf 87421711769747) (lf 3227943) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 14966989007) (lf 131407546245323)) (node (node (lf 3422871587) (lf 10201653272) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 66528373047352) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 12080283700) (lf 3288703013) (lf 3288703013)) (lf 14161600707) (lf 17114587355)) (node (node (lf 47832446984211) (lf 2089213) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824099) (lf 17046683732) (lf 12550824099) (lf 12550824099)) (lf 128106595131529) (lf 135805726957799)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (lf 12953526455) (lf 14027448521) (lf 59930565189677)) (node (node (lf 15369281699) (lf 15301640199) (lf 15369281699) (lf 15369281699)) (lf 139101174472877) (lf 66526426865737) (lf 9372026984762365821102))) (node (node (node (lf 1433735) (lf 8523833435) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (lf 918844288368394372) (lf 1827033)) (node (node (lf 7895918115861830975622) (lf 2040001) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973740197) (lf 126459138850916) (lf 101716973740197) (lf 101716973740197)) (lf 129206509461699) (lf 57731273498697)) (node (node (lf 6375612447) (lf 12080685108) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433594008) (lf 14698602707) (lf 130307900350669)) (node (node (lf 15503515811) (lf 12080021521) (lf 15503515811) (lf 15503515811)) (lf 69823350956063) (lf 1794139) (lf 132507057660081)))) (node (node (node (node (lf 73733) (lf 2056371) (lf 73733) (lf 73733)) (node (lf 15637815461) (lf 15704662122) (lf 15637815461) (lf 15637815461)) (lf 140200551866527) (lf 9224371956382669815962)) (node (node (lf 12013707411) (lf 563017030879117372) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 12885590080) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127007486173379) (lf 1876069)) (node (node (lf 119309428007061) (lf 3260687) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505339063) (lf 139654889193596) (lf 135802505339063) (lf 135802505339063)) (lf 14832738501) (lf 16175145189)) (node (node (lf 10805829789) (lf 15704563818) (lf 10805829789) (lf 10805829789)) (lf 9224218816401005428890) (lf 65426915254295) (lf 69826572574799))) (node (node (node (lf 1122313) (lf 16712130775) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 119856968712216) (lf 129204227498147) (lf 129204227498147)) (lf 12953575613) (lf 16980353229)) (node (node (lf 99516071190675) (lf 17114816703) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 131954818023496) (lf 3557187603) (lf 3557187603)) (lf 3837319128084159954952) (lf 129757943210148)) (node (node (lf 120407060603027) (lf 3309873) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 16040714443) (lf 131407411765419)) (node (node (lf 12013838499) (lf 12214919222) (lf 12013838499) (lf 12013838499)) (lf 106115557187765) (lf 8191327264458147414166) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 16712130745) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 46734143692867) (lf 14967038111)) (node (node (lf 84023517546408279781031942) (lf 17114800321) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638579237) (lf 128657222615126) (lf 31339638579237) (lf 31339638579237)) (lf 8560226109437932765320) (lf 135805726941383)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (lf 16711622839) (lf 132505178579145) (lf 62129722662989)) (node (node (lf 12148121765) (lf 15704342535) (lf 12148121765) (lf 12148121765)) (lf 7084401006900703232156) (lf 12691760790363645214744) (lf 62129856913457))) (node (node (node (lf 1695919) (lf 8255135803) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 1026932878649892996) (lf 1810649)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 138553766936676) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 66528037642341)) (node (node (lf 6375596055) (lf 12483338298) (lf 6375596055) (lf 6375596055)) (lf 4501275802401721630746) (lf 14698569875) (lf 139104396091621)) (node (node (lf 100617059360931) (lf 12483436602) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 4501419935184131276826) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 1204357) (lf 1007715) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 688145) (lf 11879637157) (lf 11879637157)) (lf 106115691405471) (lf 121510733373595)) (node (node (lf 401425) (lf 17114816747) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 12482936890) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 1777825)) (node (node (lf 2066179465188917542920) (lf 3178761) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 846777897163456660) (lf 138553901154406) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 10671579287) (lf 688133) (lf 10671579287) (lf 10671579287)) (lf 103916399648939) (lf 48933972254741) (lf 9298240007368016167116))) (node (node (node (lf 1220741) (lf 8121147495) (lf 1220741) (lf 1220741)) (node (lf 15637815433) (lf 16912449553) (lf 15637815433) (lf 15637815433)) (lf 9371810785588751548574) (lf 68725718605901)) (node (node (lf 12013756563) (lf 16980353213) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 128655746220096) (lf 132503030849709) (lf 132503030849709)) (lf 8486466154191170060422) (lf 59930162274341)) (node (node (lf 7969822190145161576584) (lf 3277083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135801968320663) (lf 5436465223) (lf 16712081641)) (node (node (lf 10805813401) (lf 16912449541) (lf 10805813401) (lf 10805813401)) (lf 68723839311931) (lf 119311441748167) (lf 69826438324271))) (node (node (node (lf 237585) (lf 16577781975) (lf 237585) (lf 237585)) (node (lf 129205167022243) (lf 136349643374616) (lf 129205167022243) (lf 129205167022243)) (lf 12953559201) (lf 69825364451407)) (node (node (lf 810733704834072708) (lf 17114587327) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282405043) (lf 14630469716) (lf 12282405043) (lf 12282405043)) (lf 128107132035271) (lf 61029942616103)) (node (node (lf 120409073868947) (lf 3227975) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 1712209) (lf 1126030764498567338)) (node (node (lf 1351717) (lf 13422878792) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 1777753) (lf 140203773485263))) (node (node (node (lf 385041) (lf 1121531562716496056) (lf 385041) (lf 385041)) (node (lf 12685025453) (lf 139650057355316) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 2072825) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 12416622745) (lf 5839167571) (lf 68726792429613)) (node (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 9298023808193998979228) (lf 119311441666201) (lf 508967238012370992)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 14630469649) (lf 12416589991) (lf 12416589991)) (lf 140200686117047) (lf 138003676356763)) (node (node (lf 1450129) (lf 16846250171) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 84122774184073) (lf 3244301) (lf 84122774184073) (lf 84122774184073)) (node (lf 4353710855362368127014) (lf 138554169589866) (lf 4353710855362368127014) (lf 4353710855362368127014)) (lf 7315628109) (lf 132506789404873)) (node (node (lf 14966579351) (lf 14630469637) (lf 14966579351) (lf 14966579351)) (lf 105015911276699) (lf 396363501956268052) (lf 9298226494919463764140))) (node (node (node (lf 188423) (lf 8523800663) (lf 188423) (lf 188423)) (node (lf 1044936279761125512) (lf 98966247473176) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 1581121) (lf 12839352759550854397980)) (node (node (lf 29138736029715) (lf 572024230805094494) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686381) (lf 139650862661696) (lf 16174686381) (lf 16174686381)) (lf 44535120453701) (lf 486444291670442020)) (node (node (lf 50031738740763) (lf 3195173) (lf 50031738740763) (lf 50031738740763)) (lf 9076626847213796245654) (lf 7449862223) (lf 1925227)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 122609976631495) (lf 132507192090855))) (node (node (node (lf 630829) (lf 2039929) (lf 630829) (lf 630829)) (node (lf 1053944578930204834) (lf 102266661453876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 12913148743045081579550)) (node (node (lf 30238650343447) (lf 9408965512754617893054) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550856883) (lf 16107044948) (lf 12550856883) (lf 12550856883)) (lf 128107132035269) (lf 4353900032388126785574)) (node (node (lf 1286173) (lf 3277145) (lf 1286173) (lf 1286173)) (lf 12416639157) (lf 12396716465226540220432) (lf 62129722712141)) (node (node (lf 10773348923200854310916) (lf 14362402902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557138605) (lf 66526426882121) (lf 9372026984762366017742))) (node (node (node (lf 1433745) (lf 8389615707) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 12214501430) (lf 15906349229) (lf 15906349229)) (lf 125907571876035) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 2072769) (lf 118209782145171) (lf 118209782145171)) (node (lf 252230719546621972) (lf 136354072559706) (lf 252230719546621972) (lf 252230719546621972)) (lf 129206375243971) (lf 1908841)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711688377) (lf 6107619411) (lf 132507057873101)) (node (node (lf 10847144907794593103878) (lf 17046757502) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 35738356211743) (lf 16711884953) (lf 16175177961)))) (node (node (node (node (lf 1597603) (lf 2023635) (lf 1597603) (lf 1597603)) (node (lf 15637880999) (lf 15435874321) (lf 15637880999) (lf 15637880999)) (lf 105015911309471) (lf 9224371956933029675162)) (node (node (lf 3422773267) (lf 68727664902236) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 4353710854812276670486) (lf 139654083887216) (lf 4353710854812276670486) (lf 4353710854812276670486)) (lf 15906480331) (lf 15638257865)) (node (node (lf 35736342749209) (lf 15435874309) (lf 35736342749209) (lf 35736342749209)) (lf 9224227824150620029098) (lf 52232775721043) (lf 69826572574827))) (node (node (node (lf 1237127) (lf 7986667575) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 109961363914776) (lf 102816082665643) (lf 102816082665643)) (lf 292768064398032928) (lf 14832853149)) (node (node (lf 46732801155093) (lf 572022031244836926) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691421747) (lf 125357748158536) (lf 3691421747) (lf 3691421747)) (lf 3837319128084159971396) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3309863) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558581) (lf 16040730831) (lf 131407546245291)) (node (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 135804653068439) (lf 140203907735783))) (node (node (node (lf 1679505) (lf 545000433077911608) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 117659824472116) (lf 7315267629) (lf 7315267629)) (lf 14161633475) (lf 14967070879)) (node (node (lf 47832447049751) (lf 17114833089) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 119861129461846) (lf 12550824083) (lf 12550824083)) (lf 128107132035209) (lf 131407277777095)) (node (node (lf 6241394717) (lf 3318163) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 132505178595529) (lf 68726792478797)) (node (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 48933972287513) (lf 9372026984762097385646))) (node (node (node (lf 1695879) (lf 8523833403) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 1827025)) (node (node (lf 7896026202252887867526) (lf 1974465) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 128658162139236) (lf 99517816152213) (lf 99517816152213)) (lf 129207314800843) (lf 66528037642343)) (node (node (lf 2080595991) (lf 12214255621) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 14430134467) (lf 130307900350637)) (node (node (lf 12282355879) (lf 12080783412) (lf 12282355879) (lf 12282355879)) (lf 69823216705591) (lf 4501428942933745877066) (lf 16175145169)))) (node (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 12416491657) (lf 16107044881) (lf 12416491657) (lf 12416491657)) (lf 140200551833775) (lf 1810525)) (node (node (lf 14161191059) (lf 68726725247036) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 117660629778496) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127008023044291) (lf 57731139264549)) (node (node (lf 6789122479188201341064) (lf 3293455) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 15906480325) (lf 136904835899593)) (node (node (lf 106113677910169) (lf 16107044869) (lf 106113677910169) (lf 106113677910169)) (lf 9224227823600260169882) (lf 4353854988144777773126) (lf 69826572574767))) (node (node (node (lf 9739988966106397196292) (lf 16712130743) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129205167038635) (lf 125354526933016) (lf 129205167038635) (lf 129205167038635)) (lf 12953575609) (lf 16980353181)) (node (node (lf 99516339626131) (lf 17114783983) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (lf 114912455614661) (lf 127558718357668)) (node (node (lf 120409073885339) (lf 3211577) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 14966972615) (lf 1126030764565946570)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 9076798002144061571222) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 16712016089) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 128654940913716) (lf 11611234469) (lf 11611234469)) (lf 55530236715075) (lf 17114587343)) (node (node (lf 87421443301523) (lf 2089201) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638579221) (lf 131955757547606) (lf 31339638579221) (lf 31339638579221)) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 10537361557) (lf 3309935) (lf 10537361557) (lf 10537361557)) (lf 136901614297241) (lf 16174948557) (lf 62129722662957)) (node (node (lf 15369347237) (lf 15704580202) (lf 15369347237) (lf 15369347237)) (lf 9298023808194401697964) (lf 14564384969) (lf 62129722695761))) (node (node (node (lf 927837191354318982) (lf 17114833147) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 138550679928886) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 14832836769)) (node (node (lf 18143619768341) (lf 3195139) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163571364) (lf 139653278580836) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 6375858207) (lf 12885426181) (lf 6375858207) (lf 6375858207)) (lf 4501284809600976371738) (lf 981902380672499858) (lf 132507057823949)) (node (node (lf 127005338427555) (lf 12885426193) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672799) (lf 122610379350219) (lf 1007735))))) (node (node (node (node (node (lf 1335429) (lf 1007699) (lf 1335429) (lf 1335429)) (node (lf 12416508069) (lf 1187924) (lf 12416508069) (lf 12416508069)) (lf 140200686117051) (lf 122610245066955)) (node (node (lf 663569) (lf 17114816731) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 117660227125306) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 1712289)) (node (node (lf 3246879172297385738248) (lf 3211529) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 12819095707) (lf 1089620) (lf 12819095707) (lf 12819095707)) (lf 103916399648923) (lf 51132995510293) (lf 9298240007368016167084))) (node (node (node (lf 1351813) (lf 8121147479) (lf 1351813) (lf 1351813)) (node (lf 828759099600830600) (lf 16912621692) (lf 828759099600830600) (lf 828759099600830600)) (lf 9371810785588751483038) (lf 68725718605853)) (node (node (lf 14161240211) (lf 1139548160517701820) (lf 14161240211) (lf 14161240211)) (node (lf 12953460911) (lf 131954281152576) (lf 12953460911) (lf 12953460911)) (lf 8486466157489772093574) (lf 486445941139456068)) (node (node (lf 7969822190145161560200) (lf 3178785) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7010591510958326464662) (lf 6376005711) (lf 16175145161)) (node (node (lf 12953329821) (lf 16912523388) (lf 12953329821) (lf 12953329821)) (lf 68723570860085) (lf 119311441748119) (lf 69826438291535))) (node (node (node (lf 368657) (lf 16577781943) (lf 368657) (lf 368657)) (node (lf 837765199746654370) (lf 138548666662936) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953526433) (lf 69825364451359)) (node (node (lf 810733705035423876) (lf 140204310388927) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12550840499) (lf 15301640276) (lf 12550840499) (lf 12550840499)) (lf 114912455614601) (lf 61029808365607)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 62127843434569) (lf 1941613)) (node (node (lf 55528894275619) (lf 688135) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 48934106603593) (lf 140203773485231))) (node (node (node (lf 647185) (lf 2056315) (lf 647185) (lf 647185)) (node (lf 15906250925) (lf 102266795671606) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 140202699612367)) (node (node (lf 118209782161559) (lf 16980582593) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 126458467762266) (lf 31339638464533) (lf 31339638464533)) (lf 120410416455883) (lf 1108013067185733798)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 16711622837) (lf 6107603027) (lf 110016382146554406048989228)) (node (node (lf 56628540137507) (lf 16912449543) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 136903762043033) (lf 16175194349)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 11879637129) (lf 14630920282) (lf 11879637129) (lf 11879637129)) (lf 140200686117039) (lf 120410684874907)) (node (node (lf 1712273) (lf 16846119099) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 128655343566906) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3260685) (lf 101715094462613) (lf 101715094462613)) (node (lf 4353710855362368126998) (lf 139653681234026) (lf 4353710855362368126998) (lf 4353710855362368126998)) (lf 14027432139) (lf 16175145191)) (node (node (lf 14966841503) (lf 14630821978) (lf 14966841503) (lf 14966841503)) (lf 105015911211163) (lf 414377900465750036) (lf 9298240007367613317292))) (node (node (node (lf 319495) (lf 8523800631) (lf 319495) (lf 319495)) (node (lf 1044936280432230536) (lf 100065759117336) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 35738356162593) (lf 12839492372788972978204)) (node (node (lf 46730922074131) (lf 572024230805094462) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174817457) (lf 13422461000) (lf 16174817457) (lf 16174817457)) (lf 57729259987013) (lf 486445941139210276)) (node (node (lf 10404224882845128286226) (lf 3227941) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651826838) (lf 14027448523) (lf 61030211084363)) (node (node (lf 2617548835) (lf 1187975) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 122609976631447) (lf 140203907735787))) (node (node (node (lf 9887797121271134814212) (lf 66528373178456) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064422562) (lf 105565196386356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161584323) (lf 14967070935)) (node (node (lf 47830836387863) (lf 17114833145) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388643) (lf 16643981396) (lf 12282388643) (lf 12282388643)) (lf 128107668906181) (lf 4353927054535982366758)) (node (node (lf 4093878299) (lf 3342681) (lf 4093878299) (lf 4093878299)) (lf 101717107974297) (lf 114912858317001) (lf 68726792478821)) (node (node (lf 11611185315) (lf 14630469639) (lf 11611185315) (lf 11611185315)) (lf 106115557138589) (lf 48934106505241) (lf 9372026984762366017710))) (node (node (node (lf 1695889) (lf 8389615675) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840311491) (lf 9371950412022486253726)) (node (node (lf 118209782210711) (lf 2040049) (lf 118209782210711) (lf 118209782210711)) (node (lf 270245118056103956) (lf 138553095848026) (lf 270245118056103956) (lf 270245118056103956)) (lf 129207314784459) (lf 62129454243941)) (node (node (lf 1302559) (lf 10201636888) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 6107586627) (lf 132507057873069)) (node (node (lf 11745419427) (lf 10200743953) (lf 11745419427) (lf 11745419427)) (lf 69823350956087) (lf 136903761928345) (lf 16175177937)))) (node (node (node (node (lf 873787397950718084) (lf 2023603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637733513) (lf 15436226662) (lf 15637733513) (lf 15637733513)) (lf 140200551866551) (lf 9224371956933029609626)) (node (node (lf 10134659219) (lf 68727664902204) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (lf 127008023060679) (lf 6913024035)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091751) (lf 138555109113976) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 35736342732825) (lf 15436128358) (lf 35736342732825) (lf 35736342732825)) (lf 9224227824150620029082) (lf 52232775721031) (lf 69826572574823))) (node (node (node (lf 1368199) (lf 17114800375) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 10201235480) (lf 129204361732267) (lf 129204361732267)) (lf 292766964886405152) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 4686022498755334094910) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 126457259802696) (lf 3959857203) (lf 3959857203)) (lf 3837319124235667931144) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3178801) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 13893198023) (lf 138004616011947)) (node (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 135804116066455) (lf 132507192058063))) (node (node (node (lf 1286277) (lf 66527433523256) (lf 1286277) (lf 1286277)) (node (lf 4094009381) (lf 119858847760436) (lf 4094009381) (lf 4094009381)) (lf 945866985711370435) (lf 14967038159)) (node (node (lf 84022336846697872777953286) (lf 17114800369) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 125358687682646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 8560262142083443769540) (lf 131407277777063)) (node (node (lf 4093878293) (lf 3342687) (lf 4093878293) (lf 4093878293)) (lf 136902151184567) (lf 16174948559) (lf 68726792478765)) (node (node (lf 125905692565667) (lf 15435874311) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 66526426865689) (lf 9372022478413690945710))) (node (node (node (lf 1433759) (lf 8255266907) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 128655075131446) (lf 7449485359) (lf 7449485359)) (lf 1026930679425286276) (lf 1826977)) (node (node (lf 7896026205551489900678) (lf 1144052860462170304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447589) (lf 131956697071716) (lf 103916265447589) (lf 103916265447589)) (lf 129207314768067) (lf 62129454243913)) (node (node (lf 6375596059) (lf 12214902838) (lf 6375596059) (lf 6375596059)) (lf 4501284810151336230954) (lf 14430134419) (lf 139104127639757)) (node (node (lf 15503581351) (lf 12214255633) (lf 15503581351) (lf 15503581351)) (lf 69823216705583) (lf 4501428942933745877018) (lf 16175145137)))) (node (node (node (node (lf 303109) (lf 137455463973042) (lf 303109) (lf 303109)) (node (lf 15637880997) (lf 16107315312) (lf 15637880997) (lf 15637880997)) (lf 140200551833759) (lf 51133398294605)) (node (node (lf 10403111059) (lf 16980599005) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 119859653066816) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 127008023109831) (lf 59930430971973)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642841239) (lf 15906611405) (lf 16712016101)) (node (node (lf 10805829785) (lf 16107217008) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 4353854988144777773078) (lf 69826438324327))) (node (node (node (lf 9740205138888510980100) (lf 17114783975) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 126454038577176) (lf 102816082649251) (lf 102816082649251)) (lf 12953575585) (lf 1135028616763637916)) (node (node (lf 99516339658901) (lf 17114783935) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405347) (lf 138551887888456) (lf 3691405347) (lf 3691405347)) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 16040714439) (lf 1126030764565946538)) (node (node (lf 12013854883) (lf 12885426183) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 9076770979996205891734) (lf 140203773485287))) (node (node (node (lf 1679533) (lf 16712016057) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 131953475846196) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 17114587295)) (node (node (lf 100615582834835) (lf 17114734785) (lf 100615582834835) (lf 100615582834835)) (node (lf 33538661834789) (lf 136353804124246) (lf 33538661834789) (lf 33538661834789)) (lf 8560262142083443769480) (lf 135805189808295)) (node (node (lf 12684861595) (lf 3342703) (lf 12684861595) (lf 12684861595)) (lf 12953526453) (lf 16174948553) (lf 68727060930637)) (node (node (lf 15369412773) (lf 16107044871) (lf 15369412773) (lf 15369412773)) (lf 9298023808194401697948) (lf 16711885015) (lf 508967238281003088))) (node (node (node (lf 1187857) (lf 16980599019) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 1810641)) (node (node (lf 48930482233367) (lf 3219847) (lf 48930482233367) (lf 48930482233367)) (node (lf 846777897163571348) (lf 128658296356966) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053962173263995074) (lf 66527500738633)) (node (node (lf 10805829787) (lf 12885991488) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 48933972369429) (lf 132507057823917)) (node (node (lf 127005875298467) (lf 12886089792) (lf 127005875298467) (lf 127005875298467)) (lf 96111964126363120197550110) (lf 122610379350171) (lf 974947))))) (node (node (node (node (node (lf 1597573) (lf 1007667) (lf 1597573) (lf 1597573)) (node (lf 11208532105) (lf 14362001425) (lf 11208532105) (lf 11208532105)) (lf 106115691372719) (lf 122610245066907)) (node (node (lf 1187977) (lf 17114816699) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 119859250413626) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 999920078052524192)) (node (node (lf 3246879176145877778440) (lf 3178765) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 34638441930791) (lf 131957099724906) (lf 34638441930791) (lf 34638441930791)) (lf 6241755205) (lf 15638257893)) (node (node (lf 14966579355) (lf 14362001413) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 414379549934633028) (lf 8855504637150434525356))) (node (node (node (lf 1613957) (lf 8121147447) (lf 1613957) (lf 1613957)) (node (lf 1044936280432230564) (lf 17046683665) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 9371810785588483047582) (lf 68725718556749)) (node (node (lf 7748434236364146507923) (lf 2089087) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 136352327729216) (lf 16174686383) (lf 16174686383)) (lf 8486466157489704943750) (lf 486445941139456036)) (node (node (lf 1269787) (lf 3277089) (lf 1269787) (lf 1269787)) (lf 9076653869361651925158) (lf 7449747535) (lf 16712016073)) (node (node (lf 12953329817) (lf 17046683653) (lf 12953329817) (lf 12953329817)) (lf 68723570860077) (lf 122610110881943) (lf 69826438291503))) (node (node (node (lf 630801) (lf 16577650871) (lf 630801) (lf 630801)) (node (lf 1053937981860438178) (lf 139648178307096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 69825364418639)) (node (node (lf 1237015) (lf 140204310257855) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 15435874388) (lf 12148170915) (lf 12148170915)) (lf 128107668906183) (lf 4353927054535982596166)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308769138242404376) (lf 62127843418185) (lf 62129722712165)) (node (node (lf 55528894341157) (lf 1106004) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 66526426882133) (lf 140203773452495))) (node (node (node (lf 9961593105864873607174) (lf 8523849851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 105565330604086) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 100615985488019) (lf 2072817) (lf 100615985488019) (lf 100615985488019)) (node (lf 270246767524986916) (lf 128657491050586) (lf 270246767524986916) (lf 270246767524986916)) (lf 129206509478091) (lf 9076870068535266164902)) (node (node (lf 14832345237) (lf 1106053) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 5704933443) (lf 132507057873125)) (node (node (lf 56628540203047) (lf 16912539772) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244535) (lf 16711885001) (lf 16175194345)))) (node (node (node (node (lf 1335443) (lf 549504032302579762) (lf 1335443) (lf 1335443)) (node (lf 15637815463) (lf 15301640209) (lf 15637815463) (lf 15637815463)) (lf 140200686117023) (lf 9224371956933029675210)) (node (node (lf 1204243) (lf 9372081034554964132026) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 131953878499386) (lf 16040583343) (lf 16040583343)) (lf 127007083520195) (lf 6778806307)) (node (node (lf 88520954929289) (lf 3293453) (lf 88520954929289) (lf 88520954929289)) (node (lf 4353683833214512447510) (lf 136355548954736) (lf 4353683833214512447510) (lf 4353683833214512447510)) (lf 13758980293) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 15301640197) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 102816351084699) (lf 414379549934518292) (lf 1957999))) (node (node (node (lf 581639) (lf 7986798679) (lf 581639) (lf 581639)) (node (lf 1044936280432214152) (lf 102264782405656) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 292768064666533936) (lf 14832853197)) (node (node (lf 46732801122323) (lf 572024230804963390) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 117661166649416) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 48933703852103) (lf 130307766132933)) (node (node (lf 10404368998033204142098) (lf 3162407) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653868811560468630) (lf 14027448519) (lf 138004750246123)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 118211661586583) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 66528373178424) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 14967070927)) (node (node (lf 47832447000599) (lf 17114833137) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 16912449620) (lf 12282388627) (lf 12282388627)) (lf 119310502109321) (lf 4353927053985891008550)) (node (node (lf 2214830101) (lf 3277149) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 14027448525) (lf 59930565189709)) (node (node (lf 12148056227) (lf 14630838362) (lf 12148056227) (lf 12148056227)) (lf 139101174472885) (lf 66526426882073) (lf 8855513644349823500462))) (node (node (node (lf 1302663) (lf 8523833451) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (lf 125907840344261) (lf 1827037)) (node (node (lf 6715326495144419672198) (lf 16712081601) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 270246767524872212) (lf 139652607492186) (lf 270246767524872212) (lf 270246767524872212)) (lf 120410416439491) (lf 66527500755045)) (node (node (lf 4228128799) (lf 12080021509) (lf 4228128799) (lf 4228128799)) (lf 16711622809) (lf 6107586579) (lf 139104127639781)) (node (node (lf 12282290339) (lf 10201735192) (lf 12282290339) (lf 12282290339)) (lf 69823350956079) (lf 1117012018962432152) (lf 16175177905)))) (node (node (node (node (lf 1089541) (lf 2056403) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 15704342545) (lf 11879620745) (lf 11879620745)) (lf 140200551866543) (lf 9224362949183415074970)) (node (node (lf 10403094675) (lf 68727664771132) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 109964048269376) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 7181459523)) (node (node (lf 119307280490633) (lf 3244303) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091735) (lf 139654620758136) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 10625473221738958618640) (lf 15704342533) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 9224227824150619963546) (lf 52232775720983) (lf 62129856897103))) (node (node (node (lf 1630343) (lf 16712130791) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 17114816751) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187619) (lf 128656283091016) (lf 3557187619) (lf 3557187619)) (lf 3837319128084159971336) (lf 129757943210180)) (node (node (lf 102814874558611) (lf 3211569) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 14966972619) (lf 130307900137643)) (node (node (lf 11476967587) (lf 12214255623) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 9076798002144061571270) (lf 132507192058031))) (node (node (node (lf 1417349) (lf 16712130793) (lf 1417349) (lf 1417349)) (node (lf 7315365933) (lf 125356405981236) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 17114587351)) (node (node (lf 84023517438318590189256710) (lf 2089209) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 12416639129) (lf 14027432137) (lf 68727060930661)) (node (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 66526426767385) (lf 1974385))) (node (node (node (lf 1695903) (lf 8255266875) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (lf 1026932878448541828) (lf 14832836817)) (node (node (lf 7896026205551422750854) (lf 3162371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 4228112407) (lf 12482723845) (lf 4228112407) (lf 4228112407)) (lf 4501284810151336230938) (lf 14698569923) (lf 139104127639725)) (node (node (lf 15503646887) (lf 12215001142) (lf 15503646887) (lf 15503646887)) (lf 69823216705567) (lf 4501428942933745811482) (lf 16174948529)))) (node (node (node (node (lf 565253) (lf 2023543) (lf 565253) (lf 565253)) (node (lf 15637717129) (lf 16643981329) (lf 15637717129) (lf 15637717129)) (lf 7084410014100092207262) (lf 68725718605909)) (node (node (lf 12013723795) (lf 16980484317) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 125357211287616) (lf 11879702701) (lf 11879702701)) (lf 7896134315035445444742) (lf 59930430971941)) (node (node (lf 7969822190145161576596) (lf 3211543) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 8707854109071898132676) (lf 15638241481)) (node (node (lf 12953329823) (lf 16643981317) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 4353827965996922093590) (lf 61030076833839))) (node (node (node (lf 13490135177) (lf 17114783959) (lf 13490135177) (lf 13490135177)) (node (lf 129204361715875) (lf 128653061865496) (lf 129204361715875) (lf 129204361715875)) (lf 12953559225) (lf 1826911)) (node (node (lf 702645114753925252) (lf 17114718431) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691405331) (lf 139651399532616) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 16040845519) (lf 1071986469458493610)) (node (node (lf 12013887651) (lf 12886007872) (lf 12013887651) (lf 12013887651)) (lf 139101174472891) (lf 9076798002144061472918) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 16711884985) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218155) (lf 136351522422836) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 2089153) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661834773) (lf 138552827412566) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443753096) (lf 1108016365787996358)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 106115288703129) (lf 8855378520966094717072) (lf 68727060930605)) (node (node (lf 125906229502117) (lf 16107233392) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 14564384921) (lf 508967238281003056))) (node (node (node (lf 139273) (lf 16980599003) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (lf 56630151028807) (lf 14832771233)) (node (node (lf 48932092846103) (lf 3227907) (lf 48932092846103) (lf 48932092846103)) (node (lf 828761849185206420) (lf 131956831289446) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398212802) (lf 66528037642313)) (node (node (lf 10805829783) (lf 13422362629) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 51133264076869) (lf 139104127590605)) (node (node (lf 127005875364007) (lf 13422362641) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405495) (lf 121510733439179) (lf 974931))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb44564c0583c61b825f3c5e510c52f561f6830a979720b449ec3ed115d0ff603383fd1232256449e498783ba1c6435c497b8c8225be1f488ae802f301400b4599904a1a4437984810d8d005e00b8599133e25bc1a18973003a006c5e54973868621424b7c599133e31544b98c3d12f6031c4b78987108e2f9c20589a710420b0c1a4832b002e07dc5ea899298cb077438c8c638ece1ae25eac43917a930f62cc899f068a261c62a8973108e25bc0638c63134e236c4cd8b37187a264a631c599133e0d1400b8c6190422142293c5250a4d317e24a84dc98bb090c59e881c98b70a942234c59858a0ee417d4c5786ba0ab42234c558b32267c00b895498671bfc42a4955867a307248ec9551203019c480891c8b331664602c017180930961f288ae983f15c46194bef889212825e7c82918492f36444881c8b33261c2ee89871072005c0638599130525fe1a788628b33007c00d8bee802f005c2cc85cf179d005e00b8c1e92ef0f144524017802e25dc5e6897a92ef031c4c380171072219446b89a710e621c44bf897713160fb42b8897318a70b2c40e4c5182860e6a4bfc83912fe264c3fd85c310ce21c44d1898b11c215c44cd85bb0f2a30b631f88b2802f005c60f4c2b8ef6017a614c821115d30963d288aa981320844274017802e23c44bd4c01905203fe3ca88aa802f30ac4b9898701fe031c00e801b002e0f945fd896f1812269c4688c0098130f9441c83e912ee259616583590651005e00b8c25134d005e60488390b86259400b8bc1069e218c614882913261b5c0fe8b3d0b7930ae4c380ff185a0fb46154c2d985a30aa618c3af086130b66168c0992de238c60489a2985b30b4614c8390b862f5c391871118612f3e5e7899e92ff31444bf85c3185212544d385bd10e215c44c54c518ba6260a627c825109931364088394989721042058be697ab2f544264c498f2a311e34486c6988b1a243654c0f87fe303a621c1f70dc12ffe1658415182916660678973018e007400d85990b9e165c07f899f11e2238c621897b13460f945fd8bfe9887235c45789a69883125436f4c3f8f4e22b25eac6eb0dee1bbc5ea4c3d83ee2f6261dc28b00f530e623d86c68a4f149c4554c378c7e22aa61ac5db0b752fbe2c58bef0ac2262c619c64d0b75307e60f899e9853170c4c185d312fe195c6144c319336264c617c795115930b6413882d133e30ae46b89a6985312542df46cf8f3a1b3a613c2bb0615309660f88d7133d308e31f88ae98431c9c5eb4c1f8baa260a60ec82710a1306e0c68426983322bc29588ac982f19a403d4c15910e0e52609c799115530461e28394981f0b2c1944c0d904a21425ffcbff12dd302e32088ae9813007400d8bfe980f007c00d8bfc980b007c00d8bfd1305300e0ee871f0d7130064d18bff875e0bba5fec5630b152fee41d82c3069e0ca25fcc3a3112d2fde32f84f30c312fd63c0805e97e706dc1234bd592fe2f544c74bf1893617025f7c01f00362f0a5f6c887080a2d725f5c87f0c252fa631f85ba97cf0b0c1a4832897cb198c2e04be383ba0bea5f0c78f0dc12f7e27a861897bb0ab41164bdb8c7e22d21e8c3d100bd2f66161834b06552f3646c88e517992f5e1b2886297ab259400b81dd05f60b2416386bb17a711ac00a4bd18cc2170223fc47f0d8d2f3e46b88e3179b269c43389a29263257c4984bcb90020baa5e4c7b30dcd2f1e23d859a978b1254372494392be250a5e1c5650b152f06161883b069e0caa5dfc843092a1c3c3724bbd856a0e941734bbb88ca1aa25dcc6890d4d2ede43a8bb58aca203a5d9c6bb0d72146c3be805e97631aec35c851b08e12e9629e8ba4975f1f2429e807a975b090c3a14bab83e21c443724ba9906e20725d3c82111592e96147807a974704ec0a181411746005411b823d00be139403d4ba38276050427484ef00be08cc03d4ba189ea090c00a4b9f8a26097c02f4b9d8a26185a5cdc81b070a184a5ccc7470d492e5e0f281e716932d240004b95813e20725c9c83f083219ac4654b91872a06343094b8f8286184a5c6c40307292e2e37d86a49713033c1864b87819e16725c2c33b166d2e0e41e881c970311942e2858696ff1c7435b4b6b8002071c5b54b7d8af215dc00a46358c6a017a5bdc3c916c12de616882d300292dde39e874304d6144c02f4b758516070248ac9151213013447ec8fd12112dce3c886c891ef23dc0004b7189ea1d025b7c0af016a2db60008b6b809a23dc4b0890696d31be43534b6596ca244a5b3c33b16652d964b0894496c7170c4264b618eee1dd402f4b5f89e619943074b5d858a0ee41ca4b5b902a2cd25acc82d16af0fcc4564b558eae2d4e1d7889496a312542db4b4f905e1b1a5a6c48b169713bc22a4b4980ce23ec4b18914968f24540334b43824e2d0a5a2c33b109d2d0e05480a69683112c39d4b3f904e213442886f306762a9259ec5730aea005259dc1f10dc92ce607285bc966f1bcc411884e966b07dc3724b338df2213a598cb3115422cbc5524b31966229dc19d88509663214419d8a73165f1bcc4264b2d83ba1aea595ca590de62972592cb2516412ca61a08a66964f2b1c3798aca964b0774591c33105f62c8658f8a670682292258fc3370676293258ecb1b15ee2c043768b0e96372c6c57886f315e92c6e37786f915fd) (ReplayFast.packedGroup 6 0x235c4788d11145227f45128051009e32bc4f9834f05860bf41ef888d103932be4338caa994735245084c1d9412365460e889d140a211c6578a291042328c50e85710cde19e447985bb13fa03946d14c1d93ee22742b8866f1b4a362c4218a050cf216dc24a8a010ba230726d2cca3143a0cec47989fc9b1728546578a29144a22742b8861b1b1636944fe8bf913f222345fc89f910ce32ac4f98da7858a20726d2cca311e628726c5cca3143a23cc6d285c313ee32bc5148a2510ce01ac034861b13fa109c50285d10baa28044f78bf913f232ec19d8811102a32bc5148867104222740468089010e013c4b5861b072a050c42786eb0dde137450885b51b16030c08e4da593ee328c50e88f31a9a27f26d1cd1313dd32be6518cae99db004404e8cec9b4327bc07289f69b3f21bc4564d9d81460512651c6791945366e4218011093603bc2e04d97904621326bdc2c3103933863448cb78eae3292651c89d0ae219bc65b8ca3108e16ec07289ef19c228544118a051a2b17544264ce1994619bc44e8571108e16ec07289ef01d616dc65b896b135a125424d8a01002a175c42a83311a2a27cc0e78ce0994732dc44e85710cde27dc4138ca3142a210c2db84951af62802685c5d1140933564b589ad19aa2072651c9f71a16209c65b889d0ae219bc65185b71b2e28a4427833b11be27f26cbcd9713ed36661b484469b2f1e5423d88270116021c4b589ad109a213c198833d066e28144f789f30ba2037c500848d002a073c11281e30d99328e3608d0b104e36545128cb70fae0234043806b00a225ac0368053102220fc2da87d3109a28142e88a0109ae137422b871f142211dc3c68b4119462862685c827196e0224043884f06620cf46854d958c6222726c9c465142135e60778c9d1a1302741ca4cb78dfe34a4500489d8cde013c0298a0d0cf2281431e88e711a2238c47588a3113a227c50e8a29144227f44388821196e282468488ad00da014c3ca8d19142a13dc22988431af136463768829189134663c78d189b1f07c43704d8d8bae21326c5c1dd1a83350435c4d898f1e22b26c3c3e5064d36161628d83911620726c0c7030dc135fe2eb88549afb20944158a2111ae28a2697c3e507da0fa46974d29811a021c37586f31a52137265bc08b010e171c42688510dd61bcc198833b196e28526bdcd75140934261f28d089af3126c2db4d0980d2013c1f683e913ee27e442382cb072a051c684809d0b7535de37f8d758ba221326b9c83f0b6d35c60ee8d6f8e0e1aea6b6c3e9115915ee00780130af535ae4f786ff0bd228026b4c7070d6d245e48b80669acf12042cf4d658dfe21326b1cc771429358638086b69abf1e744554d5d87e622ba6adc011028633b2592c331088e2c926acc8df07c5355e43488969aab186c5fc4d5383861a9a6a8c86b112d226e3ab889a997321b465c4d4f993628526a6c33b18392fe64368bf89a97173c6064d498eae224a6a3ca1d00da01ac3a287570e92284450c87031a8b1f4c39d4d43858a0e526a0c745112534fe07f8a149a7b022404380e506b6048a69dc7911a731a443634d3785660b9a69ac6ef109d34ce22b84d69a6327cc0ee822e9a5f27e44fb82cb072933fe4378cfe9a5b1c0c3e94d2b8e8a1a92694c4951429349e2f088629a4b02cc1754d238566203a690cbcb13ed347e23286ac9a3b1a244074d1b81ca0d4c0914d158112021c19883431a2934663c9873b1431345e2ea88529a2b27bc07281229a27175447c4d11809e25ac07280eb017d32b64178cac9a1f20bc2b18cac9a1b02240438331068a342e09189ee970f20cc5c34cb58b9232d2684c069009e02940a34d0788ca161a682c5630b0d340e04580871a030d641e94cff8f2622aa67ec579028933ee1ac832a99f3158c2c44cf78116021c198833d196d33d637c885499e7158c4074cf183fa1ba2677c1fd0dc933b627c861897a320fc5e84ceb8f3a1b1a674c2bb0619339e1a782c305f533962ee8a0899c7208c377884c99c3022c04381f70449337e3ce86c899bb21a466b4cdb88c61a9266cc3e70619335e3a6889499ab0b1c164801499a7013c4b582fb06060b2405f4cd1873a0bea667c68b0e8e1be435248fb92c623ea48ac91500cd333623d859e99970acc1864cc990de1e74663c3ed174d33160598bfc99870e7c2184cc19046214a65fc341056a0e7c1734cbd83ee0cba483c907009932ee1ce889699730e9444b4cb7845a07dc4fb4cb58ac602cc2c44cb38dfa3292658c85510421bfc5148caf91b6287247cc34510a123de47c88f6995b12042cd4cab875e225a654c0b305d1329e43487491125329623286a497ef22242b88bf692b7019c3d4891b12a6256a651c68b19431d3435243dd8896143c23b43db87ba01641ed4c9f90ce225a64ec09f01dd326e1a883d383ee08b21e8c3d307a132660fd86e4992f15c431e4c958f6e07ec3704c9386a20c9a638c49d18e1324628c8470991f146423b46358c6e18d2646c49708a9322e1b481a70245322624986de990f1c2c3704c858b96313a641c5cb1819320623586ba98ff260c2e38c0698fb07b41154c7b83de0caa63cc81b065131de37b884c98eb21cc4574c738caa12442df4c718f6a1b7a637c7450d6d31b6375884e98d707f41954c698cea048a633c827109d31560f1830a987b)) (q (ReplayFast.packedGroup 6 0x2b325f1c46b0d6d16ce1918a6b1b2e2b3441885b31c812e860bf84431af125361698d088b672b143448ac1138e26142f1803f01be16cc56582ad0e4a08bc11681c3036a005424684db08ae1aa22d9cac101be0c8c5358ac51b2e2b347198ad1129a204c40a88110b66391456783bf07262e843ca883117c52e864e38a05130a21bc4388ac9158608ec31a8ba10c1d39165688795159a0c8c535883110ce2f8e5d38b33060e37f24a6cac51c662b44560832314d6365c566894d159e22042f1832314d6271c4c28e451c8e2f8c40d8b791c0312342db4be3877e220406f803f0bc6038c562832314d620c44e3898507260e545f18b3d0ae2090c0dd81b7028e08ac70081a102492f8e2f18be29c8f1e544188c369c8b20c44388ac30ae220741628e20929b2b443ca8ac10bc603e456688310952280c4e2886717c615c45d388ab109a176456183fb07f2253432189009c870cdc5994e339b2e38cc5664e41946a38fe19e884e9c670c8c7198a6a9c7319844654e3391ba2b2c4698acf0eae1a2441886a703863164710ca511c330cdc4274e0b98562cca704c5711039365e5608c49907238825f1c795115618fc2db847b18910c8e502898506a2365c40f8845108e20ec5638acd064638cc3758b270dde1bdc7058ac5155a2f8c71a8a511c320ab401f81a1045e1e140ed8e089c67365c41d8acd108e2b0440f8e391c6538f601f81a71c7717a40914e399b2e0c8c41d8acd108e207c71bc84d1c6b2b3456085c30b9e28d4715c03f19150c8e1a88d9710762b344238ac1108a2b1c40f83231c561bac59386ef0dee0ab45628aad045a2f8c01f8a51146a173c4b94c778b9631da719caad1c63172c4264e2f946a173c4264e2b9c5638b64798aca9c57365c41d8acd103e38ac5628e2d10992f4e0e88bd29c2f385c3634e2d97c6365c191883b159a211c560881106a20b2c4c285c30b96173c5568a350e3e03740d3803f045a049422080c302b60e52715cd9710822b444228ac710762b34423881f1c5321343ca8ac111d62b3c4338c490b2a22aa6cbcd971c4f23c45664e258eae2252711cac50eae1f7a710c7271a4d365e1a882cb064e07bc0f98c0f138e28144c28d970b86388456085cb0b9e2ab451a80dd007e375c0d38015024a01ec245855109ba083c22383b9077a030a710c5c3138e28144c28b3d01da03ac03d8015092e387e32a85b69c3b125c2db4e1b8ad62b0a70cc9731469385e404859e8ab328144c2844711d20e741de83bb159e225402f87450ab21fe270ac76b0e75365e1a882cb064e07dc563882303de07cc60789c7140a26146cb86eb164e1bbc37b8ac5155a2f8c5288973146a037401f8dd7002a01ec245846b0aa613625f1c35105960ee45f14e1394a238460ee8c589c1f139c278805f002a0ef4706c1370729382e5638a05130a1bac59386ef0dee2b1455682ad088e0ef41dd87851c13017c703c46f0d6d38161cd839302ba2dda615c331066e29441dc84468f0b1df461547838f0601743c24e03814a2072700c81702ce22943f584229bff222439e4dfd8d1220a43ca86c89bf707dc1934df985760fcc1bb4df796b222b46fac3e914cd37ce6f9882d10662b826f9ca6d105629f26f8c825104e29b26f7cb0510562b5a6f6c1fd065d108e02d80590f0d108624986e4865b108c03a8420864b0cb440a8324988721146214deb87f637a632488ae99df21146774de7819e17342cf4de5900e22b26f1c413174937861ca839111160a241234ddf8ff621426eec6390c76017a6edc05b00ba0f6269ac8231a69376617f82fb02ca02fa6ebc40901c20ca26eac8311ba71a444074dd1951a0e8c5514bb19762373e01386ba9b9b1a246524dcb8d221b226e4c2bb1b8f0f9c1854dc583a21ae261dc0351875370e15a82b314c937060c485c09b7f20d441f8adc9b7b184c30a845309f136ee344868b15f9244e4b089129b73112c27c4db7904a28146dac5c7109936ce03380d5123225644904db1818e167a6d7c415065d36b6417859a9b4b048c092809501ed0bc644e863105e1362e1598b889a8f21a46c54ca390ce224a5c0c6ed0d490bc65128a05183a0bc42c8808d010e26b4036861b0cf2235c47888ed145227f450e886717022804651871b09be137423584a697030bc450a8a29143a219c60e8563105e227430d84810b8a1bd46248a110b0e329c4498cab17f2115c50c874513e627e444486b71a8e0b1442b85ff10390bc65c08da5113a222441b808d010e25ac029861b0c62289446b8a2910ce36b450085e709ba137c24782f108ed36b660e866f1b4a227444488d7145218c45128867170220dc2c8806b00a226b4036861b095236b43d58a1d1a92284433c82f191e2218c4fe896b135a224c655874513e60bc435c4dad911220dc36f849f002615dc27a87430c3209146d5c38f10392e0660e861b0e061c3c5088a01140a158c5c04da591da36926d4c88d18a5369650c8d95144a28746d1c74910d22df630d889285e30bc40eb8b7d103933964398b5899ab1bac3634c1d913a18c466a8c1d19ca28826c5c74d112533563378a09183a288441c889d0ae216dc6c589f7144a186c47688d711e228a44fe8867105a0fb465589f3115a28742b887950f26285450c849b111233526c5ca09183a288441c889d0ae219bc30d85dd0b76) (ReplayFast.packedGroup 6 0xab42d98b271c4d38be39b86169c1b1adc35c846b03a22de4706801489ff16cc4788acd09fe2ab4716c6ff1c59384e428855986620cdc70944ff91e216cc3758a05130a237c56884ff073a0efc1de843f08860eec567805f10ce15645658e2f11163a2a717cacd15a22b3c433839d0dd62b2c37c8ac51d023a2a27fc8f31d1a16cc375832314d613fc1b4835d146a294471788f1159a13fc1b48a3506623a342d98985138e1bac5028e8710863a225e9c05f0f1204dc35b8bd30d713a1e37081f51d0d383e421881c89ff3a342d986eb138e281422384ff10221b8436f81f50926067c03d44ff91e22b341918a6b0b662b2c37c8ac51c22294419b84471d1a26144e386eb1cba28141ca839302b223ac33a86830d021a140d38ba11c1e13fc12f878908de135424a8ac11c6a30325d1c641158513fe72e8393072a39f402f846f0a3e135429a8ba3091e13fa73ec1db0d71383e72e83930486090411d8d8d1cfa383c2a04e8d91e22b342d988f3164d3a2e7388ac89c5f204437086df03c612547178ac09cbb205472e4e899a962b0273ece8700f6205473e4e859d0a1dc402f8e87102620541ca8393026e090c39b80151b1a11ac22a4e878dc21b7c71b8d8c9d0b222c39e82431b1a1b8c10186b89b1b124c2478d8c9d0711bc35f4e818ee21cec28786b69cfb05f41ca4e79830e0e5273bc56b158139d63b5876d00bd39ae11d83929cb312742a049139226019a725c25f048d34e62408d389c63143c35e45b38b6638b262ec27b04f20c2a2d9c32314d623c456688270b662ab462e836906ba28d452885d712e538861db82e898bb0c8c53588f1159a209c2d98aad1c62317473c4d8d80f62de473a4c5d91be2b4462e88f1159a0c8c5358e7d1b1a210c5638e2105261f7c3ab8ac51c2239645284e2191e22b341918a6b104e39dc6c68843158e23c45668447034e392a6c6c8f1159a0c8c53588271b1a1d5c7108ac49b1b317446f8ad111e239f456683230b662ab47358d8c9cff16dc2dd849d01c601ea6c6c867138e363471f8e4e9cfb271c50289850f1e1e5456388430dbe1b8424e849b03ea07c403d80150cb2067c09e80e9031d317662e8e7991d62b3a73ace75072931764788acd064629ac41385b3155a38c462e87d711e22b341918a6b104e16cc4218e7c921f01344a9890e98bb23c4566832314d6209c2d98aad18ba38c67188ac09c4719042b5859a98bb23c446f8ad1159a0c8c2d98aad18ba388c4458ac90e9239ac6c6c88b15921d244338e3f14d6209c22381a71b1a28d2711c8df15a2317473c82931cfe1c1c7114e7f91e22b343eb832314d6209c2d98e7d8e5238867088e209cf7059c3434e7991e22b341918a6b104e271c7278e77888630ac4274e4f888e19d434181a5034e067c5d085bb1c9e392640d839498bb0c8c4e38a05130a1e3c3ca8793158e2b244458c5d1c920a9410786e9093a126c03d8b791c0a0e541218e75827a005262ec88b138e28144c283bd16ee0e0c62e4e499116392422386750d06069c5d085ba9ce721a4738c749112938be1598833019e38ba737cb79002a380c1ca4e6d88f616da735c2930fbd39a63ab87dc9ccf219c44a48fb91f600022d9c32314d616cc1b58acd104e3996198884e926f186c30748fd8532013447e89369cc709041c94e618e8e2b2272dc09702b6030a684c1b703c1305e01f811a8b67305c1918a6b0b6620cc2c888f11a1138de0de81bb072538be19a830e9c1700fc2f681229a1338dc5664c4d807e137a60bc32314d6305c7088a510b6620cc4788d08982f16cc2c88323138e382c15282a90882396c07b8183182e20546264c179c160a941548441138e16cc2c883231cb603dc0c18e6114a203cc5628c1714d620cc7178d089cc30b145ae839111162fcc62c4e5d96f2123c36f4e5b801e0b4c04e894d0722390644582469c7f0e7444a4e2f8bda218a705ce2d158a0c8c53585b3106623c45668e2f064629ac2d98833034e382a714c7bd1195305e1918a6b0b6620cc38987270e4a2b1c5658c1711be2b4260bcacd0b2238a22d9c32314d62b042d98ac70e26305c7088e3314a22b34633c33718cd349e3c786de982f26144e38ac10b662b1c24a87131c7e210c1918a6b182e349c566882716c616f271fc84316762cf260bcc17054a2b042d98ac710861c4c24a832314d6397456688271c82271c50289850bc600fc07184dd09b601ec28a853108ee15cc2db4c17958216cc56388430e260c8c53589c7140a261460b8ad1105a396c51a8d271c7d397e33a84469cbb210c3898d269cb7210c38984950bc600fc117822d09ba06d40fa8b3d0b7a16dc071853100f5305e56085b3158e0c8c53589c7140a261446c8acd104e390438984950bc600fc117822d036a07d459e8c17117e35ca72cc3371062213a72bc83103ca1a543644e55940a26141ce83bf077a0eec1738acf00be070c433846f112a394e3a286be982f20fc4438c169ca3205c40885ba9c9f307c2dd8575028d365e28987888b6716cc51a832314d620c46cb8e3f9c7e2b32726c4ed0c1d2d965b280669c970c8c53588311c81305e5c98c171195392640d8b3d1c8f090c1c945b9902616e271ec48d0b7916ce2d98e3c9c8b1c9c43145b3864629ac4188ac10b661c7c7088a511a1238ce41c8d269af320e44314d099c32))) (q (q (ReplayFast.packedGroup 6 0x524dcc989138526d64c289be936325f44dd49ad92ea26e24d2c9a5136926664d089b0931b26a44d649639332258a4b0c98112c1257e4b8895e92b325b44ac4953932a254a49fc991127d24be4bc892e925b263449649cf908a37b24e5c881182125ae41b8baa80f725ac03d492b92d624aa018c0210061271e0128d0892cf09f473f40418042010200cc07f003100f603f803c803300a400c403d805200f203dc96700f50036006807a8017002c03d4009801201ea00ac9df0029270e4e58014937f271c00a49bb937e00524dcc9b9002926d64f380149363278c00a49ad93d600524b1c9db002925864e1801492bf26d400a4959936200524a9c9d7002924fe4e98014925f26ec00a492d939e0052495c9ad002901c6038801480df01bc00a4037806e005201ac035002900c6018801480e701cc00a403380660052026c93f0099019e4a98066921b256448648ff92b223fa000c95f0001246e4af892c9233258c495491192c224ba033c91b00cd243648c8066809b2444026490b9216013247fc90d0099000647f8000975b222c5d64e9190621b32702c88b1c09385e4178e169d1f1bc46e64b97805a2e5a6f2c8011bc9380e0518e0299db15e46764e8d8dea338268bc3431a2d366e0068d9a9ab715e46ad4e8b91161cf26f5c82d1bd5379e4198de68b331e442cc46cf8d221b3a6fec6ed1bf9378e01b8de29bdb0b346f64e0b86de382a709c8451c2537ee4228dfa9baf0d4c6eb4c11858a30425d7c8451af52d7e01b8bae81af00ac06b429b81060a6a14ec0830539065e04081968533020c14c41c9803a07220e5c01d0395036601580d881ab00ac06a41eb805a07aa0f4c02d03d1121e0178486891300bc2444549810a152201dc88916bd006600c803a8a9702142a5403d803200f25cdc81917352e0e4418b829d13219c5a94d0984b6342273fc08b1cfd38461ae8e109a7b179469e4bef806e2fba648c0271921340e3888d02991f009c6474c9d80663272253c037094d127e01b849e894700dc25144a5806e1292250c037094111d601384749727221c5c9455f811a157a060c023018102fe01180be8187008c06141a9811206a2020c03100812e9601b8ba481df00cc07740f1806603c207ac03301e903ce01980f281ef00cc07b4471804e11c2062c02301890abe04582ae840300d41004b7191122dc223bc02708ed11ce013847288f3009c23c41e1804a078272dc0231cb536e62878db887bb009c1ee4e858e3a218a666c311061a078c4068ccd0dcd39fe12c82ae9c270b2c6fd4da580ba0f8a2d9c03f02450c8e47983228ab32cdc5634323959623c4566855906460ffc535840515a220b4201843b087a16cc4218da51caa384c5624da59582271c2e185cb0b9e2ab451a803f1b4939be279860e9cab1be44264e4f89e61d0271ac54d09ad38b61f288ac9c4f12743744d8d890219042b58dac985713cc39d4b3d87ca13fa2acc8f3064610ec4788acd1856101456883ff14d60f9459e87071c22156452882b311d62b3c4338ba7105a1e3c62a86e0967b2b2c19188f1159a101456883e511d62b3c4338ba706460f941ff8a6b138e2814200840300f610145688c2b11e22b3456288eb159e3634556882d0f1e1be44e38a05130a2ccc426833d0b86172c51a8ac10caa127473f86e903e22cf26c6c86709261c4c6938ba699af13cc3df873a985723cc2d94bd3807e13725d0c4f30a8116ce56385b3159a0c8c2028ad107ca2b2c3ca88eb116e2b3a5bcc3e5116f219c5d345b3958e0c8c1ff8a6b080a2b4441683e511de23945658acf0f2a13fe43388ac86470c8c55685b311e238b45664421892a176c26a4323884216cc27f8e8d073a11041df8acf11e20c8c5358acd088630ac45b8ac50772294415986eb11be3954568494d8c7e1a1a45bcacd0df22b2c46e87ab15a22b244338cd6884323cc4788acd1d1a13fc2d986eb064629ac4e38a05130a2b2c37c8ac50ab2253440b88191022222c45b888116f22e8415282a90fa21544249842103e208346f084d908de2f4a5bcc3691b1a1f4403b84930a7e2de4706c5db0b6d36361b48075051a2f145bc4ba191e22b344a68811102e0c8c53585b315961be456285591d1a111c33a8683033e069c5a88b7994d6271c727494d9d1a23c456685b315961be456284ff0dd6271c502898511be23ac4a68ba1054a0aa46c688151c1a2de41c98e2703a2392a6c6cd8d16f338347138e84929b0c8c5358acd0b662b2c37c8ac50ab23a344e3836916f2210c71a894d01e52de656685b315961be45628e8d09fe1bac4e38a05130a2de2727c0f51c692de65bc8e0d1c4e1f4421081f1040a32047374e278ee61ccc3b887bf1c4e0e5a5bcc28d05121b941c9848f16f12e864788acd064629ac2ac8e8d138e111c0d38ba11c6a210c7274e35959a209c71a88509d0b383474286ba9b1b07441018d8d0dc93a1e01f81249c1b1adc35c8e0d08de076c02f4c71908631c272ec641115531064218c409c4f01ec099805e89ff16cc27f82ad1596397455686ff1c4d397674384ff055a2b2c15485b30dd623c456686f9158a3974408888b11021b8410186bb0d723a1623787889cbb23c456684ff055a2b2c2d986f9158a3a1c4c289c70dd6397422082a9054a28141ca839311d63a141238bd303a211bc35d4e8789fe) (ReplayFast.packedGroup 6 0x25c41628c7711e20f7a80ec3310006001400388e3134a205480e896d11ae17ac811c9a910c623b400a871d0e2240864c8901f9faa254a80ec003000a001c19f901b91e226c280cc4811ffb1a447fe50178ac640562e48b86a02721c45e55011935a0b0c4b8500f8dc21ba4387849ea01b1bc4805c689169f12045a7500980ae0154162836707be31da803c46708be2db2802c7450eae1af44c85003830a107a800c3391fff20cc5c44ffd8f222d3a7fdc7730ee2017a7fcc82f0b3d379e2408de69fef120c2428b489feb0f541eb805e9fd7099c7f54ff38ac617247be4fe59fca0ba27f8c55d09b93fbe22484a69fdb0ebc1734feb82ba0f8a7f4c811102a0e541cd825d07c53f9e1ca825d07353f960598ad09fc705f43434e4b9a860e641438e4a9f8f077435c43eb861a3f1c1f589129f13225444983b30762140c7c44fe18d4e202e40582e69fbf221c20a83929fbb07743b9877105f60bfc0b2805e9fb71a3c15b880e96d707145b54d87905237f445681e31b0d3f661da876311293f5634486ed10521e547ea86c69faf0d3c1934fcb805e3f2a7eac8670f2a20a445585291fae00bc4568fd502f61bb434487571f221f7448989450d4a14a428085489f9724247e54fd78f2a1bb434487570fba12ac3524fd584ee37f27e9c3a505d13f461af8c589f9f20fc33487c711953f360c180ee9f9714a47e4c17b168d3f1e1868277061d3f160fb8359045502ae05582b905d13f0e38f803f09b52dce3488b729f831ac4359851e9d8320647604fbf801600340194fbd834e04927ddc643179d3ee62eb8aac9f6f23cc5534fb591e62a5a7d9c7ab0dc13ec62eb85cd15b93ebe2eb88509f5b15946e94fab810a01fc25c89fe9f53190c4554fa78c822b522fac5650be93e962ea8972820b02cc0824f4d903a3d343074fa391e226f27d0ce2515ed3e7e19f8ca89f3b12fc2248472923b0fcc617464b923a192a7cdc44f0a6a127a7ccc73d1f2f08c41ba4f958cb219547824f938152162a7c8c08501061f8a7c7c87307ea3dea5fac77f17e93e3667f8b089f17069c2ef8d1a9f1315247c3c04d128d3e1630e85869f0713b42af4f819b1231027bfc5c715953df6059858a96a3176c5a84f7b8f3622b27a4c2cd1e913de61d38f778ebe22527bac78f116d3dce4a08a4c9ee3178c7774f6f8896143c2394f6d890212ca7b5c5650b0d3d1643e8f449ed317b44ef4f678d721af438d84709ecb20dc41d8a7292830fa463a44879282121a4f3c5ed13cd3d8e16782cd13613d862f08b509ebf11ec22a4f5d8a6a13e27a7cf4f0c1d3d6e3b386b69eb302d467c4f578af20b3c40e4f5596121a2c57b4f53818e0c323a5c5470e961f727a8c2cd10393d3e0c386169e9b0b3c16684f513613d2e0ff86e89e9307e41934f478e0a310263cc84701ca31e47774f458ede22927a1c39f06ed3d063b786bc9e7f15c47774f3d87ee0fd45a34f3b85763b9a4a7c9f300120034005895e91ff187c65c417381ca211c194412f958e1e54565409182e60244097462b8c5623fc4a74f398016266279bc79d16013cd607281209e67191c5e74f3194ba1e5452c4f2f94b61e4c52e4f2d8f2622b2795c46509693ca63858c409e4f1a3c34688fa9e4b115c35d4f239dc6126c5d84f21837609125f4c30d115e031c5f44f1f8ac62b8278ecaab07ce29f278dcca9148d3c6616682cf13193c5e2f184950b793c560fe849d1e093bbe4238eee9e2727dc4f78d3d14113c463ca8aa09e1f2bd43c98af29e1b2a8c3c98aa49e17078c66f46978ace1a5c4074f09847237fa783c0b505d13c16006800900693c0e3b38efe9e031dcc35e4eff8e021ae277ec96f15313bee29b8db89df31eac36f4ef78f26339277ac79519c93bce2b3856911ed2ce64238b389de3284c4ea89149ddf03942dd4cbf838632fa776c0e506513bae2b1859a9dd32c4407f8b029dcf0fcc1864ee58a7a127a771c703106e1b7a770c3f707ea2452506c0c70651035647d891f01a924b6506800d0012002c4964edf95a220ac5604edd95f620ac56a4edb90e621e45774ed988ce161a76bcad90f7a2b5a752c87310e22a1a6facdf51d493b56334866b001914c6298853b09b93b4e1f383a3085d3b461218e049d9f29d43a68a709d9b2134410882714f93b2e144828d03813b260fd86e89d8f090c73a873c9d8b39d439d4ec380f214dc760c74313b6091275fc70b0dbd3af6436886915193aee6f8884c9d7314ec29b84549d6f00dc01985bc9d6b14ec2534eb390d621a45734cdf8d2220a466f4eb19d4a37d46ae882914e53abe1f483f314cd37d64578d5d1be93a9e7538ead961a1d3457d4eab9aba29dc67f8a749d53061c0a24ea7961a3a8457d4ca19b763282752ca7f17962992751c963127e3a8634586a49d273a4c583874d15e9373e0128dce9abb20b46ae4e9f804a008c17f4e9d858e207274dc7e70fd61cea74cc86d10ce2a5274bc18b01e13a560c580f69d271d243ab8af29cff000c00282d49bdb03ac1944d9b90d621b45434d5b85aa00cc01a83249a13016c0a24c77804a008c1814c11806e00d43744bab8e76276c3c649eb94f226640dd832693cf1c3c43149e389ea11524efc71b10c5276e39d825f0e85275e4118c7693a71bcc42a49c38ae6366a4dfc88d1ab526ee2e28d0e8d9f20a43674015933a)) (q (ReplayFast.packedGroup 6 0x40ec4b68c151372177c4ba82b30666008c010882d07da0c34063901ca0cb25e44be897511a226a44168003000e001419988e311ce41944cc508b8ba22142844c93103d5421e15983331ea541ce1478426982b41cc60a908591ae26a2840c241082e0e6a60ac007000a000c81d896d20e617ac4bc82d700ae015484089a507c640ec4b6897512f225f41f683af0666008c0108c15203b407408e50838c3e32ba840c8e320e541fe1d7842ea0fb0eb4783507b8526078c01080250dd608a283cc881114941ce0038005000641cc4cc4cc386660f9c6615077851201ec3e18246a0eb1e4c6cf4c1592ea20cc2c882b312f225f41998501000e001400180c701ee060c186818907ce0fb44978c15135141ce4c285c712ea25e44be8333181941c63888862a0df22bc60c864aa077000c002800712f225f44ba903b1332209c6898984a0bf0ebc654503b930a25e44be8003000a001c47189a5075e25d4159833319514086387901e86db17ac1b6497992f223c44d049818e46406a4bcc9790a02008c012898112e20ee41804faf8f42244a729c5350dd131b641683fb061a05e44574981a0be26a46368975066e20b48378e5313020cdc4168007000a000c7de8faf12b13dde1da8f76819720b41fd80cb0619394e4168007000a000c81d801520e23ef44ac8e530e261c7c8104e53866e20b40138021000e0014001802509be136c2a19073137212544a98fd50f2a1bcc4c88e530fb941ce2e788509f7b0da47de5071866e41be2e18850a0770cdc3928027004221442e1903aa0d71bf46045049804e009438c86be98db25d482f89a9000e001400189a518da23a44ce50418b160bac350885298db0cdc4168c6c92f325d482f8979208241ac837896d1352001c0028003133226940d380050006001c824895f066e0fcc15d882d0046008418680c706d2046a837c007000a000c4da8003000a001c4d29049000e0014001899912be26a42ea882d12e541ae0018005000e410447289a4a0d30fcc15d8ffe86db0db47de5045800e001400189b4a08325e482f897520d225c48229041134141164ba905f20d225c44d49045105a41ac428506d8c4e224a835c5010046001c0028003004a0bfc1af904fa09e2612834c9a90576001c0028003074a41a4478899920d60ba465c8007000a000c2c089b4a0d720b44284fbd804600847de5069804600841988335066e25b44d090678bd63ef221bc2ff086e0c02832cc6d0029417e82f8974a0c72214309506191ae268282fc0050006001c46c88dd13320054413904518d94176333860ea0b7171c4da505581663f4a820c50100460094820504f8baa2562824c501004600941e78300a08b140419883371d3e25c2820c36105fd40463ee884d095e1b1a73fc869101d33e646c89a098ef0ee41c945018006001c0028501135a33e44c28007000a000c63b8999004600842e190550b8e25b44dc80e52092411267cc007000a000c63b89990a0226b482088551cfe2132280c007000a000c63b8999104e404482741518866054421741558a02140c682415382aa10c40a9814f19f105560ab815519f1411640a881b208941662f185ba9827191c6095057854a0a42808c005000e000c80889b1066231dc4cc904100460084413833d109a25b42e18fbca0ab001c002800318ee2664829c5d5136939fe0028003000e0b0c4af8c7713320d0c4b6901113620cc44108823104a26a44ca89b91cfe07dc0728324a0a307cc2038324a083001c00280032082005463b8999207b1bac37c903ca09f001c00280032082005463b899918db009c0128b33132231b435d50498cea0472822c5df0b754016013802520094106479897d2022236c4d49049000e00140018c771332214460486eb208a26142ae9040a023001c002800318ee26641a0833b202141361fc8c5d174d412e120873ca093001c002800318ee266441088db135103f60c880c7004600842e180fd023a25b2823c8731ad941160038005000631dc4cc80270042170c821c4df130a41062e88980a07f1eac794503d9b9e264273fc405081639fa80dc021004a406a81dc55d09bd40e60c68187072d40760c88430a0370ab41174ee78c36225a63bd01d12e20b147738c772036015c02a88e111de0f7a80dc007000a000c80d901d12e20b0c4ba8ee718ee0b1402a805708560f7c46689a912f2001c0028003002a40c43888ef512a53b9e77385dd203a25c41618975058a25e41b0897d07ce0cc477388150562206c00380050006235c47189a9134a219c81bc82d17d1407600380050006407481ac8e3134940ce346868f11ed40c602b8021004a40be115822f04fe0aba80ed01d20562642816c8671a9140ae0038005000623c446b88ed12fa26a400a902990ce2d5280ec71d2039409e3ca87de9e6b008c0108f34a03f407c00a501d9dce205480e83310bba218a812c3af05d140767738985102a4074059896d0bca408e1b78862a03b0ac400380050006408c174500990b61a1a773c0050006001c773895f130a40244ac80b3203a0ac41748003000e001447189a51dce257c811c3af203540261b785eb000a000c00388e3134a205446b90229dcf238c01180211dce25b42f5900906ce3ef2773c989058625d441982c512f2407415880cf11ae3b9c4d4501d91c6015c02a8331203a) (ReplayFast.packedGroup 6 0x397284ec50f09ed426e13182aea063000c40a8035006e1bac3799030a11b05740a250458df2077449f504384b609125b5c00316d540c63728952a05702fc180501f90320bf27e4c5251f913cd61988c089353407c00189a90ede24fc471899912562d841eb8769002a00d401b88eb13623cd45998b37103e254c3de86e8a03f000c4958b6107ae238c4cc89a90ede1da400a88eb13623cd449f898d10422cca79ac331068a0bf405e8958979320f437449a991c626643b480150ede24fc16189ad104e23ac4d44b6b8f1e1e54608895293532d9c4d8499190861ba20d7c1af03d525f632483f1116525c6233845f16d525b63d586e28fe3167c294859c8a030d441ff8e1280ab071415b82ea8043102c003c3510649001607683288007015400380050006008428089710fe20d3c1a6904313311fc64be8501800e001400185011332008482285d512da01542e185c713720d5c79a45018fe2264400380050006238c280499d91161f04825497b90f225ea010c003000e001401089b4932b060c078407b8c8233fa011c70d188500860038005000601540108359133201ec4ca81f7108a008c3f8899110aa373c42886eb0df21bf44dc8821133a258424a8bc9135101ee01087f113220154003800500060d6403d4e9f8756071c1774d878cc616ea67cc4a10b812686063832e930335bc36448d98cf2184a03dcce31331009e076832e8043008402a8007000a000c01389a908162364818402780f600840118007000a000c01387f11322001c0028003213a260480f49859faa00524bece9f12e101ee0108023000e001400189a511a626a4472802798c22662012c56b2055008601187f11322001c002800312fa26640108cf5002900860028003000e25f44cc8cf912c2008401280050006001c4be89990046361c03d8054804326840038005000625f44cc89850046009c010855309b212448465031804a2662815c6410b39361e63089a899f3001c002800312fa26643f889910046015a605c5270a9526860038005000625f44cc802313131bac42a497d800e00140019035000a000c0038e9f12be25f446b89a911da005443387f116aa2642280d02b13490db64388c0a80af1bf442a40258fe2264402a850119c637ec4ca4023800e001400189b506621fc44c880550a02001c00280032136268441d8e9f12be00944d4802312b20cfc4d8909d1302254c00a8dfd0f2a078c6c3832710e60ffc4974023804a26a484d89a100ae0db4198802280af001400180070662015441d87f1132214041948327018e03940f18989213a254c84f8dfd0e462672012c0050006001c198909b13423a7c4af8055107633e44be833f12da42744a980232062428c39389608047015401180212142015c0108025044a08ac3919084a14701542808329018e03944c4856309023fe267cd09b19f1428618f85eb0241427e2b18829004e008400380050006167c23d848112c2179c26d5031866223548184e9f8a023a7a84ec055004200947e2c7111f89426e19887f11322015402b8021004a338c4ca909d03ee089411582810dd61c34157909b1099427602a87f11322338c4ca83310a0237ea84dc0550a02208c41089951352102c6fd50998ac6167a84bc60f212b14fc39d50938f861994465416f82de05c4457508d9b9e2622842c281055d41ee1d28894a0a70d04427504f8fce232a824c35301ca303a81ec0e50bbe307a6e7c5c7181901ee20d841d00f51fc63f889a10e3a373a818c8d920613ef61a981a7088d35be0f1832e92eb21b444a47f1800e0014001897512a6208c3f889b11ade3ef400a903d1099406e0cf86869f7b01541a88719203535be02a8351000e001400185c31ade3cd48274d6f8b8626242e78fbd12d91fc60028003000e35bc4af897512a6208c02a834110a21fc41ab9043a0a625623f8c0050006001c6b7895f12ea254c411834110a2170c0138021004a41ec8248719045e1fc4821507b800a000c0038d6f12be25d44a9900586822cdc00a4d6f80aa1404011802506960bfa5b6c27716d933360d881ad05cd2db6138842e92eb009c0128d6e88b311645b640fd9066333202ac05512ea209c4d0882d210901560018005000e01544b8897501fa0aec497908d134a201c2808023004a0c041ce907b002a401444a507ba0f623b44d050918c7e2f2a846c501004600944bcc3c5060103f607e8003000e00144bc907b133125e64ba897912fa0fb484240fd81fa01544b8850106623a7a83dc5010046009402a897105fe25e44be8007000a000c1b189591a2626d26a8c61f1aa103f607e908d134103f64ba830d061601544b8897912fa1404011802506020e74218842f01fa41ec42a508f8aca187c2c4508d80aa25c42808023004a0d9417f4c5585660ccc62a5077882e0e4a832c3ab05ce0946128842ea0c31c34370503b85660ccc66c501d84820e6a7a9c875101d305629486c680ab015c02a82d712f241941f1908d1352000c0038005182a26e441f8657207625b480e907712ea3d4c4139060a0ef25e44be89750a02015c003800500060f941f3892f110e0e4c83b88caa03b177c0118021033a038c08e4f5392ea0acc4bc897d0666000c002800720ca269481d896d182a26e47a983af0bbe008c010901ca11b25e44be8003000a001c83289a5075e)))) (q (q (q (ReplayFast.packedGroup 6 0x14e034806b00da22744968c011afa27bc2e48d0b144a12a46ca8d49144228441788cd31126014c3a287491432222435b84710aee13d43078d19186d334e178885b0e0643cc69f489d980235f44f7889d196328a446f88d718c3334c4fe489d980235f44f785c90116021c44e88f111e6288450e8e5514223034426897306621bac698489d9802342c512886b1afa27bc4fe889d1422344c6588a20913b342c51289ef180227f484189f3011217c444e808d0b2201b403488a70cda1a1c320886b1afa3184669cd13144131866008d7d0b2201b42f388ed143a03fc50a8bcb115622bc67f89f70f1e0fa450c82c31dc627e44458ba908a2127a600cd0b144a0234044806b00d201b45048c1d18c228842ee88390d0e235c47888ed0c7e193451489fd143a24b430f8cd31422219c84189f31c521c0c6008a149c53219c431834f1a4131be22b8c6e99a7342c51288d71452219c658c8ed1a922872630c9ef0baa32c45088c61068a27f446f8a291042213467186eb19ee2852630c5d5141231842ea8c1d1412023404486870bb6015c5004cb193de38a466985d5183a282404680891962176c6308686996328044f78e2919a6175465885d510a1318632b8c61145138a64f785d5141244bc899913110a2342c5128051009e207c4138823104227dc50a8a290cae236c46f8a1d07be1d2444384151c522862898c39d226144ce60e8a091a162894035806900da2194435886710da24b451489f90c9a15c45cd883f103944c66858895144944be4f7833106860d1419e89f313fa27dc0ee8439108e0b0c6f68dd8a25b21b41d18894a257206c2ba902a99a727bc198834313e6077466951298a4a14ac3ee51278f26411a685c8e3144223444738d0a97130fb45c4512389ea183a6cac8211ac92cd63838b349ad71ba410986de9a1702246ca808d1a1618fc34385c311d627f45148821143a448c6b5884c9b4324940cb4d0b91d627f451488211b2a2874035806900da3684508912707d227e467f8a191e8a0f144a783411a1544960468089224a1a1a685c8211a16448c4f75127945236845088a1d104201ac034806d19fe22bc4598a1910ca21cc438878f0ede27e4496873b1bfe18c427a82431e8a24ac1c385790c2619c4892c64d189e2822685cd0b1412313c2e185e910aa1bfc5004d0b8bbe342c5008d291811342e37f8d0b10a9448e6898a04a2431bfc6bf4da19042287437c8b6311d627f437c8c4f14123024686c33b1a1a0d146d0511f8dfa213288ec2ff012a376288dc253085d44661a1884ea22f0cbc1098328a22b050c1cc50efa1de3072889c06b00d201b430f8651125944465978a14a21f172c656510d8c3e224a885c7451d1d440e8818a14a21320a4823510783c61b2a882c7570d49440e47188d7144a3f5451451018df642fa87fc3ed116543f60a18616972b02845ca50f98112021c03490fa989f43bc6274db78116021c0fb83570459313e6db8a150b22022c044808700d2313c5028dcf066233dc4f7822d024a048c0fb90f8a1f7049409190f9812a03da87bc7450ff1313e3758c4ea1eb211440e50f3811a02244a650f18c36161a6dbc5911b6e1b04046808700da1bac37b8fef140143be2e38a049fdf13747f784dea1db1dc4236873b0a7a11525f9c3ff06920164875815b02c22d741c88447111609f45f982faa1d70d2417e50e9858a0b0c53383a314c9255e3838956a1cf0f141628392a1cb20a46cf50e382ce3244870c011017d437e44582430e81435617f82fb02ca435286ec2c505f6436e1e083c300bd436616390d785fe0bec35c86bb02ca146c86ac26b00bd434e3758a150d721aec3b38fdd15fe0b1c16486ff206211ac55a50d18df23b325bac73104d22dd470250cf85a20b4c4d650cd84821f1439e427384e63dea865c71117ad432644988970eba0ea448350c7902220541ca839b02d2097402f50c5851e10a403b87d0a187173465650bf8e8e329285ec51d02d2017a85dc60f0c2222340be815902891b9e2ae870b13ee210c24a85db084242f485f90bb08ee0f7428d86e7218642d432c868702fe16fa861c7b5218319542a046e78f6e1b9c13f87f8a17f42f44fb870b092a176c2ae84212176323a85ec9f70e1612542ed855d217613744218f4718e21b943db90b50cb216fc07481f1006142ee42180130ae61b7c2db86e50f6e3e52405c80b0d5142e638690b783ea1b8266dc76119b542d64fb800b001200344d650b3859220541638c11058a3b04289844b089e1b7c6b889578e1a1e323b2c04d12ae1d9274bc0a11d2d42c64f7800b001a00244ac50af85660ccc18550ad9036204c193832b031203c2855c09b018142a63c88a5aa14f133464850a585fe026c6ec4ff5852e2452001c0031fe93e560018f949f7f000c7df4bf580062fd27fdc0031ff53f760018fdc9e2b000c78a4f0580063c12763c0031d8d3b460018ed080e3000c0384ec580063b12037c00300dd00ce00180329ab7000c6ad4073800601ca01ac00300693ade0018eb6806f000c01b4c11800630423c2c0030f0937760018ddc9c0b000c7024e75800639d26ecc0031bb10f4600183d08c6b000c31a4b9f80062e7a5d9c0031765017e001805e96ef000c5bb4b6180062d825bdc00316f5428e0b4815f072d42862408d90a13f1bd480c4e5d90e2) (ReplayFast.packedGroup 6 0x296289bc0df0186049289ac1f3064d44ce0b283e2a2631a24679512f83c627f2892c04f0016003400489a4a23f129c889c4db09ba145423b51118e8a1cec7495103850208b2880c189174943e601f822ea1e700fc11650ef851a385a876c0ed0b75439e533905f1459385e0278e16a11720a46af4b8986722e22778c821211537b63818ef099431cac6504d8b866a362a675c82919d532de1678dec8f9b013c0ad805e8f971f2c03c87cc92e31bec65b401d803a25c27fbc02f1fed3f4e15a8fd29abf21bc6af4eab90e63aaa271c4e321d941562e8911e971320ac5c44f23856a4152778cf471e45264e4c98ef09bef21cc6fb50e5904222aa658c82b19612f564168bd49b1720cc6c5505f867e417a7bcc86d1ef13b0e29f8ec299d71a4467550b98d164402849c79d21c942063db90b8a0f722248495051911642021b6c82b06d9009641580249f9302147e44fbb90e23eea78bc8431e2d279e41b89e69abb21cc6ae4ded908e37b26fcc8731bf1410e44090e699af222466b4bc98f7a2f2281ec84720793fd61a890509fbf0b2c7ef4f21850a3c82044c53501113f360db90429f9702747e64f35809e002c004800d12a53c4e3ab912c9e0b013c0058009001a26c2644cc891c81265604e89949c83013c004800d00163042714c1f7160130ee0278c3a9c2f002c7824d4f908e353a6dbc83b06b63da2669c3af067e334a6c9c7d30e7935f671683269acb0fcc6134d6383c6309a4d0c9a10b3d353e43f8e089a7f003c0eb8dd89a7b0ebc69bc3331a6d34ce22684709a630b4440e4d2f875e3542694c841059610541934d218586211c072834d065534662f184de9a2321b483d4d0d86c60bfa685c1dd19d30d7417d4c87907a221c40e4c5387da42ba627c2cb1b052f860f18be0983b1c0c41b88629803113c7604bd184861cf2514c57117a128960f783269443003c0614a1d87ce33a250ac6ef1771284623b84de861f0acc1874a09868a35fa502c68f035a1a9a500c83d0f66321a4fec6890d9127e61ad80f093ef0b0c7eb492b910201b244ec57100d90fae3ad8906811b20b46c44089889e1282027c04f1409021e1d782b305d101b64238c5280d7120470b40698fa637fa029c00f0289013e0278053011a0224035806900da158c2b28a09183a24b42ef864d0d0d013e44e804f13fa0fac5148053125617ac2f48a2114022084043408b915e05dc2ce40878116021c035806900da213442886eb0dee1bf41988a151422326c11789f703ba0cdc4a7492b913a013c4fe80531a162894044808700d601a403688f11442313c60e9125125a187c2c480a906d2049244ec04f13fa342c51283eb1452014c046808900d601a403685c311e223cc5108a1d189e43bc2e88a090d0e4494500892d1a52187c2b28f35011a02240438125024602a42d88d330b1911861d982f18c52225a027c053009e17a450085c307d628a41788a21104222746b140518c4e11842c3404f87d628a41788a211042342c512842b10ce014c0468089010e01ac028804f189e282460e86870c7e24ac5e588af13ee0f941f480e5069a27e408e83e30596396c0618d2f0722003c720492b8c7e313c5048089010e04940918d111a410bc61f58a2900a6342c512808d0112021c034806d05e217ac343863f18020d9c09280b91a3234341f283ed07d227dc4fc8d3d05860c9c336888d103a181c2bb839b037624aa68cc839107643e2686c3eb1452014c07c8d0d105a35f47894d0d8112014c2f58d0b144a0fac51482f1011a1a1c681c63f18bf219c4574c0190ce30041ad8d2098030224043804f024a048c04a80c293df0d6c431490f9116350a44ec3eb14522084029889d1412171c4268d4d0dd636dc4fb489d87d628a44108053011a021c2ef8d0d2116213c50086eb18bd0fae0298d0b144a023404488db11ae2874510889d07d635f4487861b222627bc3434bc786760c424f9c2951fe9243e02983eb1afa227446b8a2111be27f446d8a1d121e44446a689f71b6e1c4c3838d93140127be2f48d6514010fae50485df07d5243e682889d91ae28842e185c707d702340448a09183a195c343407d8d6e087435e40539802158c4f785c91a1628940358069009e01b46be80530c52187c313892d113a0fac51088d711e223b451489fd143a243c4fb842712d227cc03e839d074627e444682c5072a0e4c0a180bf06020bf40db8859125626ae2bb881c80fb0fb419c80cf062210bc5c3859f0fe222b45b682970f2a01f24b4c33905662e22487c3eb1442243c6818a14921f342c51283eb1442235c51488ed143a30046be87951faa284441d8c010116021c1ac871d1d0a08b42f381e31402120437a86cc87d730046be89ef0b920fac1a2833d13fa27dc4798a1d178e21321f5cc0113de1724606407d80fa26ac4b4890707d60af448789331f9607ac1884cf78f360fe445b4cd381660bba658c0cd0c921672630c3511bf52f1e04580870dd61bcc6a74a198af2050c4468612913b342c5128c011afa22744f74053980235f44f78d0b144a014c44ec8671961014e6008d7d13de014c50e88ed11e63182029cc011afa27bc6588c011afa27bc2e4805314022274375884d14421c6c387910314212276600856313de17240468087113a288417885e721e62f1c26e489d981a213467b86f31429)) (q (ReplayFast.packedGroup 6 0x2fe454252438ca22b4c30f8ac0a46314bc412882315ae0b0c40f83492482196c89c452f904a208c56b881f246214bc91ec8df153548c691f86eb247a2abc8ae9231092644e291ec6eb05861bf456a8a018696435a297c10f01e20044297923d0a6a280424f523d903e20944118ad7246348fc921452f904a208c56b923f103e14bc5579231140215047a591389403207c412882315ae48fc9178a850ff6124c89c81ff0836464c43d888314022b7c56c8adb24670e8c7385231904a14bc557882315ae48fc40f92310926130c8ae9138a46320942978aaf103e208c56b923f1e96154489c452f904a043c5048a36821f0b0c412881f069a48c4919852f247a0384072923f24823efc922807303fa1b8437486eb092614ec557810f1582491e2e88854a48b48f40709233103e0b0c1a692310a5e49047df923f0932490e0fb86e8a48307fc20d8326a47f1f1c3e49138a47b14bc1a682c30b7d48ee0ef90d50d7948e68f885510a820f7426b4eed9daa15cc2e0452fa466208c4128ad71a423bb42b9852ea46f12442dc4eed9046209456b9231069a0b0c40f8eed083a106c79a8669246b177c7775233869a0b0c40f80dd01720cac919820705fd48ce0908683023548c64118821104a2b8458281f71a4148be20a88871195468632991a0a45b1ec4915c2a70ff148a61b481a7023d489e16482c713193ebe3d18faea44b0d4c6075223817a0bf22dfc1f7108a0caa2dcc5b90b7d31ce2f482c3108e34840728eed1bae31cc61d52218fea1fac136521f879a0f2c02f521d8c26183c09d921b89da017a488c3af16da0b9c83281eb1222072a362c86707da20b436288aca433205c3a189db1e41485e2bb857912a539ae44583c71cd54856411882714e5484e1a582c321a948469088a31067628b2908c345067a299a907ca3f068a2a8a906c87710ea2a1a905d0ad0a5f07bc01a410f86624824420920b065644e43748499137203c42978327081634a454d833111ae236c4688add0682294c0e781c112ce0894088810f02161a1c181825d2391482e16782cd1c821ba424c89b8a413211420d81ff232620641935207833a1074070818ea40b074435d520395b61e5456b5201839e0bea772c6e11dca1b928ffcb3715ad47f611f800aa3f706ec12480791d9647e637486e10e0a127a8fbcbf5114947d61958426a3e70ef41dd805ea3e31c1464451ef914a47b61e491eb878e017a8f4c817175a1cf45bd826b0a261e3288dc8711159256e1d78e7091f3208447c425790422e9c60c895a84ab095c88d425184aa09428f3c237072547961c691a696eb1ebc3d88008809f013c5ba50bd809e42f2863c04f218d435602790d4a1bb013c86e50d9809e4362001c04f00053e560278f949f7f013c7df4bf5809e2fd27fdc04f1ff53f760278fdc9e2b013c78a4ec7809e3b1a768c04f1da13b160278ec48017013c0054009809e0022006c04f00193b560278ed48f0b013c3c24de3809e378a6eec04f1bb938160278e049ceb013c73a43d1809e0f4231ac04f0c692d7e0278b5e973f013c5cf4bb3809e2eca020c04f00812e960278ba480bf013c02f4b77809e2dda5b0c04f16c12dee0278b7aa3c71c2c3da91e189261b8a8efcaed06da2c628eec6890dde1a928edc2ff039e00ca6b3c5cb1acd47661a08b36a3af099c0f051d5809e08945e28040a3a705740a351d186ae3bb2055c33f01553ce6027800d1e71473e444873aa1af013c0ee90d6a39b2c4c1f68aa4a39720c469d50db809e436a8e4c16907bd471e13582690605471643e8e80a387013c5b0873ca38316dc2e085e301dd4406027884506561b9488086e0a37f170c5978aa1237e2b5c6068825068a213451e86ff0bd22ad28dfc5c3165e2a848dec5c30bb6177c55a8a3d0dfe0d1442a51bb8e9244b28dcc539236f15c430c8a290c1e057c89e4b2f90462cba8dac887082e0e4c14488ca9cf3063473c51b3a36215e42bb89a510ce26328d8d1af163221ac57751af90ce21c457651ad9622219c58949a9809e002400689a8a3571d0439d8289048946a6027800b0012003449751a7850e0912838c83720e1469629a844f09ed468e00984f1048d468602784ed00be18cc09a8612a33f20dc38886e0978b1c4c5e2519d81d60cba8cdc1d11d95466616982d112bd465e03a8079093e465600880f0a3271f24465513d830644f28c8c7ed0d0d463e3a48a5aa31b1c04370518b82760e628c4c23b0e79461e3778a58a30b175452851838f3a296a879c72521e5460619e8a48a2ff1574343517d916e2982494c745225924464888928a2f7209c5a25179949e172c52951779b9e294a8bac03f09ad45ce3458cb2a2e303a4037516f8312029a8b6c61b19450c4e1f982bb062545ae06d806ea2d30f944585167905a22aa8b2cfd514b9458e41488aa825b07cc6494093812604b28b0c1f10455457e2ee85b6a2bb07fc370515b8c9222bc0bb85a0a2b312043ce8c46a2af013c27a84ed0276050c02f8b7500e130964338c24a2ab187c65151538c7e33fa8a8c867115532b66568a58a29f1204623514d89ba1124647514b8de2311a8a4cca714b5451e52582bb1491451628884f8a287062420f51418c32183c0af8144a27f2a3c3ab8a88a27b02740a2513b8de21bb455c5139809e00247df4b818d122e02854ca5d2152) (ReplayFast.packedGroup 6 0x30cc56d528d883a4a260708324a0c31ecc830528389ea473a7f2c7491a212d0e5a18fe49fa702cc53f8fd315513f962978fe5059e49b493ac49b006d49b640d81f7103e387e3748e1f217f03b491f4fe583ee14bc3fe881f004e32fc20d925f166a2f2478d86e50dd21bac38687c7001a258449f8963217e005278dd2730cd2002270fc6570b8132fe013832f233a48fc9428032968707dc297881f059a009c92e841b23a21f2437086eb10aa26262ea85d11465009e20e80268a5f043c4118821104a200440f8ae1160a298c4c4881b24d22b440fe852f06560cbc1988b4324da4a2c5558a95073e0d5c78d4b43904a2084570852f10462c144c4926903fa206c40f832f0dd249dc2dc85c30dca1bac195833110a914be4108823160a2094570898924d207f440f92751042207c4118b05104a2b84076898924d207f42d7928316262b44374852f166a2bea4c4c82110462c144128ae1103e3f945a180ed131207fc78a8e1f1c2d26265a1882110462c144128ae101ca291c65f8abf092a26246bfc5d515a132fe5a1882110462c144128ae101ca291c076810f14c635fc5558341103e175c4c4849d227242046198b129313207c4108823160a043c5318d7f15560d044c44b43903e20944108ae11fca16ec4118b050b7a126c78c9289065e063424e810f14c635fc5558341197e2d0c4c64cbf801610441438a95197e07025a1c3e510021fec0048411152a0e7c1748b4306ed4a264108823160a20945708fe5103e16ec0ff81fd1f293f964108823160a2094570928909363c642d4810f14c635fc55583411002207c0fb85bf065e0d5c523928b152a0e7c7f2528b893a378c20884131c814a262e1810f1042298c6bf8aab0682208c582881f03ee262293bd1d524ed4a1e87786e4a5033e542e04d7f9042208c58281f71afe4a044108823160a207c38686e4a5071ba43da87b700154a064108823160a2094570849b1e323184936c49d0812101c9364d7f90422c4c4118b05104a2b8440f8ad125064a0478c849b1afe291c07292870b8135fe087882114c60d0c4128ae110462c1478c849b103e07dc5e28b5b157e1bac6bf52819042208c582882515c2207c94080ed03ee0d446308bc5080e440455f8fbf0e0e127457d852f0dd14a06410882325022c12941c82110462c14412928315c14a1e1a980e503ee16fc00382cd1e3249dc942c49b0dd14a0e07582cf25030d442df527f87fe0e5293ec0eb0b7549ee8808c60a4f31c1c933c1d1176114be076925321722c32087c823104220942978ae1160a043c93385b124a9499e41088230a5e2c148de88210a5e2094570810f031a499c32a8c3aa4cf2084297810f24ce49dc4118b05103e1ba293bc18d0a7e0a3c935c009001a2632933c10f1042208c2978b05104a2b8440f81fd24aa46f42d886e923ab14fc0c6828f0015043e41088230a5e2c144128ae1021e207c933926b093a49dc0fe834b24aa073c0c491390502475293bc8210a5e20945708823160a49ac24d898d01d64952935d2671042208c2978b05104a2b840878a47103e49cc9358aab068a49dc4c685730b8216dc18f85c3131326243725277903e2084411852f160a07f467786eb021e291c9358aab068a20945708d7f24eb2f1455f527381d615d42e0526b8a5e208440f82c3104a2b844118b0524ce0d24204926b16260ffc9388407021e07dc92a80eb22021ba438392530a722c349398073039e47540e082a9049149ce4108afb104a2b842b9845508ae333a938c40918760b0c1a4840724df44e4195526d8016497a935d26b0b820cac2ba857303fa2632935c31f24121ba2934c5750ae62632933c8210a5e208c8de8b04a4a71f043df9138a4131ed43db91388a5f0b0c40f852f083a494c0769208a4cb1e143fc526391a22b7a930c4f52355494e412852f083a208c56b91bd85860d2c6fd452f9046209429791bd24aa2b5a8ded253082a14bc62592552379497e24d849d001200da92ec1fd00161f1c71351bd90462a848de8a8aa4b7058c0d45259874635428dec823158e234458183a3237a15c46a88ae4a37b207c32b85bb104646f446d8afea4af0034004800b13714956161834b0b7d494e161881f0a5e48261a58328a36b46ec56d4e3983fe3c542e04e1d910a38e2297c8db1046482457f852f021e03ac70e85db236a23445818ac70b4a195c161881f0ff60d2c92583271f7e07bc0198dd903ba2bc46a4861b0c3e2b9444284ef0c1d46d655a8aff147a102c55086ff14113876411920915fe14bc32b810f01d60b0c70e91b5092235cc2b9807324a60c5c0e78dd8a4a7208c32b881f09222b1c6b9857115ca23449278b0315fa493630f8ca6a36b208c9048aff0a5e195c16191390836234458188df154249343e28afd0e9246d2926c823103e1fec91788cb1516220c1d18e7115f946d640f87fb112a44b41ce91b51515387641192090a5e207c55a924d0cae03ac161881f24a60d2c19381ef006615cc70e525390462bfc37f810f147a102c5048aa0a4a308b41158261055d493e44187c31195493689c841b24970b0c1a59134a41314bc40f923f03ee1ba424e85b122720d2c904524980b60584921524582c605a4921c55f0d0d48c637081ff191114be087882524622a6c29780f10142208c56b88d115be490c5d78825110e))) (q (q (ReplayFast.packedGroup 6 0x23d295fc64f0c1d4af617d830106c602fa95dcb11162a2c2c6678af8a5732b145648acb199e2b3295bd2b7106620c456b52b794da20bc53951ef911a4ac427291eea563223430a838111494aae95892aaa56b120469d52b394b2294c52f8a5d14b6166452752b18cca0b4444688c1117a20742b8871f255f1acc168888d002611c428785150c2a15041c684a30dae0702956c02114f220cc56e52a7a54e297a955c665002623041ee92a988ee11d428a84bf0a814a9e0108a4914ba295c58f8b32a54b1394009888d08ee1c6c8f788f4a5470f2402f52a18a2a11c294fc331066e0cac85a529d908616f294ccb9706154a5e11d929700be04ec5fb8241103e22342b886190c2e18fc3318635218e48cc6129124a52f08ec1208243108622342b8805b09da4a6494b91cf0ee214745b086170282050c919800d1e6a44944c2c985127d4a66276823b111a15c432f9299243a4a6e28e91cea53313b411d8243111a15c45fb865f0a7a050c90e80730a32115294bc05f09da3b128c5d0db23154a560c4818307354a4e0c1809d01ed0c4e4168312a5232c0c30f8ae487c3016c02e83e09d8f222c763528f80421bbc4fe526b8b8e19345705123911215dc8914b8f8af22e3a920c1dd06ba0c0a91fc7910d221bcc36352398cb21954919c00b24d525e63ab86a6904f0ab4386822c90430b144bc40218042209c41052259a0a161c2b28ad2a447017c90f9222a0c7073c8b04ed78a2a157a6f8c71921ad32ce01f85e90249208676b8df1104229f48318cb314d548563de9232a0c719a433590b4997f207416382c9006d32ce4108a7d11be32fc53b922514f6418c90a8df11966125424d881f0ff648fc2ef8c1f0b7629bc2ba861f247249d291fccbf14ee48546f88cb3092a29a42e886ff2481489641088d114f9418e4108a7d244a3b5c6f892151966127485a80e9093616a440f85af1d6e060c24a8cbf14ee208453e87fb20c648e66a49292a0c7186c30f906314dd448646f8a7c99eb1c1c36f4cb3904229f446f8cbf14ee37c465985db0bbe4482659d2152522208453e8df11dae207c2db85b90ae615c45378cb3251e29c467a80e31f7e48fc01f923899eb32fc53b8a2d2422175467a528fa42a32fc53b882114fa37c4382928f14ea23449268a7a99674a44019921514d232cc949d27914e132ce413802114d60084410882714fa32fc53b87fd19661d5c9125291804237c4410882714fa195c65f8a77103e15d42e085b701be176c890ca2d24224484534528f8f7a3102936c2c9058e49d2920d21110a948f60ec8302a17f35cc2dd849d01c644e276bc827004232fc53b90bf104229f490a87c91be2207c3fd865711a2232c53d88df110e220c5338ed714c948ce44188caa17f0084413881f104229f490a87c90516103420b8a651e3629c485f922591a229ea85fc827004232fc53b8f1314cd3c6e38386e09daf48cc53a4e1f8bbe03ba66ec66b0cd2385a65fc0211042209c46d8a7c986b07745d84c33883a19744654823863e1ba2013c2cd00dd0086013882300422b1a412c1f3065d14be20d841d0019043e0f98324804f00842978825103e043c0138ac091bb1c4c2478b5a91a70d5c946402783ee234c01388dd24ba106c3e49241139e318437486e1043a16c438381c1232648bc11f887b15322b3c5628ac915060e7c66e48dd83ee234c0138cbf0836497c374841b24be3c6c3e3800d1369234e16782cd24ea206c0fb8e1e821f043c5288021903e14bc412810f0042294c4118a5911a6237419881f7251e293c2e89061168730cc52e48dd83ee009c2df9241217e497492f86e891a7043c010852f104a294c4118a59059e0b344af849b24d90086297810f104a008419883410686234c91e81f7103e237451880e5065649b424d8f6291bb207c0fb8d290816324c65b82cd24da126c6ad48d380420d0c1a083310a5e043c41188250ffa207c56b8aa1147a102c0729225196e47441928ff5059a356c76b8ca91dda112476a8ab50336234c0c788dd1606396c57f897102362bc410382150d750086411852f1686209456b802101ca28f461a8b030166200446f90251541498e1528224986b2344297402190462d0c40f852f104a2b5c61a80210aea004432b92730b7612842ef853d147a23449178b031e462a2a010c8231686209456b852f1002207c010841d0cd6498c4a985730b764a4419491d106a228f455080b311a240945815291904a208c56b852f05962a2c46885df16063c8c51e5263859a07bc013402190462d0c2978801103e0084412882316862b5c2978657103e32a420d81f31fea23441978aa11606206446d88cb15fe1f149498afc9953003424b8eec986b208c5a1852f1002207c76b8c350043254c16681ef00420cbc1958aa1082a0d5c5458a3d073e32a261ac82510462d0c56b852f103e15d493192910cd630d2948c00909223c6a931c2cf083607cc8ce4ed7904a208c56b881f0ae612342ed85bc968714bc412881f03ee2d0c389928f23c24a443e49257083a3b5c19789cf059e2d6c24789b89daf14bc412881f16864a3c0fb871323c24a443e49257083a1ecc56d88231dae039c372848f13720b346498a9b24c64a4e3fd895aa52307dc5a18713103e1b828f0c7c723c14a3e0fb8bc496872d0c4128aaf0ba207dc297881f20c2) (ReplayFast.packedGroup 6 0xa2c14783e508ae239c9b0935326b94d8e0ae913ca6c3115c43b932f13224d7a43bc87710e621bc5464877952a21dc586535fa6ae4d76457935995f62c345898ccf162d4d5e0109357162d4d4e0108b0110522c5a957c07507ba4b7c5b3931b0c2e4cec307863f07ca115c37593530ca24d6420392af1bab1c3c6ea52afa6aa01d499d84d105020a2c1f284570dd6193421d935d255e070c112535d80ea1c4c99d4e43962e390c531535b812e4c229acc3dd2636185c307865100ea4cec31f83e508ae1bac47a870f259a19346f79355115d4d5e4158adca6ab3af4549887716154d4e03a872526754d3e04e934f1f954d4604e80f1269f4c24092531b8aee15e403852dfa63623c496f534d95a24d2655f8b0513762b829a1c39d26954b7e442832d265e0a2c14788110dd2206440b886526720f741f284570dd64c949a184cd25be4d229a5ce9311294d26308868710ba42ec04e832aa6871bac22b9325110a4cbc145828f10221ba4432807507ba0f9499d861125bf18fc96f532590fe2214966531ba65e0a2c14788110dd22214432828126720f9422b86eb264a1ca426684d12686101c98e93192636070c9a3ce6504494d167ea8b0ea6370f9498d843ca68721fc44288f4a64b4cbc145828f10221ba403a83e50dd6115c442887f2632008443283dd0e4a4cec308863f26494d065678db515bd4cfe55b933d8ba22b2299dc47508f2004468453398996145423c53378e4a11e299ad0bb0d0d4cce6da8ac8a663016c02e83dea65f12fc2248474a65b2a7c1d78a56a63b4c7453e883116094c1e9838b0ea6472af45858b0315be166458852df8c9a4b7a721c02115f62c4c7218a7ca61b3a4c9918af8a3df00844168a7896cf47bc009930d111a2d9c35993112656002c0a0818d0c2236e4276824308e21cf438287170fa54cae168828b265308f40e05311882e10640054b67a61a47bc009845708ee0f7423a805b099a134425f93110e261c9c5b34dd5a64e4b746ea5327a5ba4c9645792cca6472c2c3a38b1096cf06340058411082e100411e8c3b0c7e437c168888d001e1bac5b389770186070410e87250c9a03dc0908def25724c7c56e932194f2405c521531fa422213a5b3d0df0c7e0f9496e931900421c94457802115f62aac5898b6714f94c4686f82d1111a0f9437592b10c22183c0a0838d1026002c61d828f082e070476481c3259a36ec3548af121262bca96ed2a525b94c368f793110e3e4c3298bce9910e62a4a98aca9115063e945175313851e0a1c39e530da3de4c4425f801308ae11dc1ee930f00b64c34007800b028a0a3c30891cf26264c5430b88130ae23b243939317114a23ac0e78ddaa62f070c1f286eb255e3a6496ed2dd16314c56005828f07ca21944089317065a23c498a4dd59baa4c76414882d14e5375640087ff160a2c346ea8a7ca62b002c76481c326294c6e32692af9b764aba935d26b15a14c5e14788111d920f942039316a6334b1458b53179b7621fc43281c30dd64c5439086a915122bcc57c8a9f23762bd298acdbb0dd61934957c6a91bde2b1456a8afb255e171c9625313801e0514328861097332be45888b9916154c46009847508e21acc02d850f261b4c34987c18d030a184630888170c294c360058c3b261a0a1c40c81c0a61b003c0058c3b028a0a1c30b881b03814c2e20e841b00154c260ad8144a5874b0c52e530796022aec58492e9a13e2b72961ca5914a6296c84f8a4ea3df004c97492c323dd10f621e8686a60b15c442385b6a6071d243ef53018242048c0b080c2a5f3476452952ef80424bbc56e52f79596158c56d52e58ae235ca8f7d1ef25d201dc03c92f708524b9432792f887a321fc1e888a4a5ff487c1a482faa5fb2a142b18a82a5cf0b34009847103de4b9a97cd2f900ee004c00792fd25ea185297ec0770026003c40b88890c221f2c0a2805b08e212fc2658540a5f7133425f85b6a5f30b3435980790026335c38281fd08e24b9e0e0805d04914b9603b91ef25d2004c007871708e2016c0a292e700ee003c02d814525c94bde8f780770026003c33292eb25eb051402d815925e711c4978c4cd09961a1a977c021105e2c02974d1ef00ee0f74007801308ee016c0a292e8a5db10e445252eb910a199430a52e9a5ca4b9e3278614a5cb205c3278610a5c72c3458c8ca115f54b865798ad515e22acc2408ceaa59b3a9c58c4defa59a37bc57052df9bde22ba96ec86710de2c2a962cb0921262c02957c8ad109a3cde79b8b08a5532bcc3ce8af0a3df193c8f792a90e2e4b143f392aea5b7213458052a98c9e004c8f783dd0fce4aa23dcc6650f724aa296cc02110994b5e1b29200a58f2af496b8b10a5570d9417d51efa3de4aac38d864f258d430e8618ae0a5af2b7c585909f16054b566878b04a5a72bfc2408ab8a1872afc58290c3148d4aae8f792ab002611dc1ee84750a2a12fc387864f259537be4148dee9b7736ec579869115e14b467ea8a56a59f2c645858cdf16054a964338869161947be32791ef25564b1c26684bf09961c1495292caa59b20bc6f752cba1be4b263e58540a58f4b1435992ab05a222340098471255e143c86f86150f960e3436a81c0a58b223400985710c1e4b0e27292c18e3e11c2952c687087a4a928f7c64f2556004c23a8477099a14548f78687087a)) (q (ReplayFast.packedGroup 6 0x44c31f87070c9a1c7c98c88af26fe2132887c563221d044e9d4842900f236e498d828105161acc1f286eb272a184440c935b086e1c1c47993b70d661c7c5f785c10b6e3f2c0898111044910f601091ef162d0d4e45e8ee927522d9c1f286eb080e0d4c4098811103e20ec4228847278610f430743539dd223c47748407117a4ea45b383e50dd60d4c326935725824ef49e1d3192783213432793bf801a002482dd05b24ad4ef632792d58fa23902960c7190c150d4e45e8ee92752182c3598b6725aa206c2bb85710af24b049ab8999136a00d4019895f06563e941a98958a5ab3ba445e93a90c161acc5b383e50dd64e5440c92c125aa1c1c47993b78e3e4c64991931926ae4edc9dcd2af276b2ab42e58ac0887b36e429693bb099a10f29d8c5cb0b8e2ab29bfd3b115a13cbe7978a62a5ab182c35993a91dd22d9c9ca88192582101c45e8707276a4b5426684bf26094b5637592d526fe170c9dc53bb8a1e112c23853b9a07a4edc5818b1516222984522834313a54ede9a9884d276d4dfe2dd937f26094ede5488b091fcb2c3c7f28a5ea76b23cc77453a5a27a184296ad13917de1702960d2ff0692143c9c7935b0c2122f65b393a925aa22f496052f3a43e0c0296ac5770af24e4c32892f50c214b06442865127293ba69d4860b0d662d9c1f292c110ee0cb42128079263636e4979863f1dd221fc452861702ba4d6c0a282cf1a9e2074474935706324b521bbca9114be0ad41bb535f84da017a774d2f30c7e4ea4960842500f236e45b3931b065a21dc30586b307ca3ba4408881f1076211c18c861726b64b569c793a4a3774abc54c4ee9a5e618fc960860b07ca4d7c38a87030e3619346f7887723763ba458c51bb9bde21dc8dd92d5115e4ec655f85c515c146ee5648a83153246ec56552d59bde22bc55f92d515c14d7e979863f258221dc1f2935f27624d5c9d2c8af27494ece957834115314ec632692f2a6fb0084427535fa5824bcc5b393a9084a0a2c1478079065a21dc30586b307ca1bac326937d26ae1ba49af834d271e02e4038846b26323bf631f884d24d64abc77e8a82a6bf4ea4212828f051601e49be86e9065a1acc1f286eb275e0cc49ab935ea75f0b0c88e832aa5e74ea4960842500f236e45b3931b0c1e21fc97953ad961a1d2458952c18ca24b029d5ca9b152e2a8484f8aa4a75301dc6dc930ea5e7204440c92c1065a182c5b383e5084a01e4147828b1b7218449ad93a90022027409c832b27564df4374885d06621acc37593ad06020d3499881a925e54eb66f793a5109e4b127a1c2b51e854eae40885c1097e1c1c25053a9884a01e46dc8071217611ac23693a90e2a157c80453a98e3223d29d3cacf1b9e2b7a9d2cad115562b845318b1727470d046e753a1963220a4581539fa6a621329cecaa321262a829cdcad114c6291c7d28b16a5832d9c44292c1273615dc2bc931b00de107a9cdc6130c1e06146dc939980f2107a960c8850c162d9c20e8841272a15dc2bc93930c22051402d92c0a72f221441f8571272b2074309860f01464e4e6dc844b00e54e46338860ea71f0b0c17f538d951a2a245488ccf151d460e8c18a58a7172bdc5848abb15ba4564580538994f64e1e5308adf270b362c522538394fa0cdc53153818f3a22d2428c02110a14dfe0758497006d4df625f9376a6f7344452e537990221c2c37493778892127a9b9c09d01e14dc6426936fa25a2a9a9b5ca911a22297a9a8cb0b264f1e745815021a13e2b526eac36305f9182e6ea88e30c160f746ea935116ce115c81092b1261e193c9b7502191ce37569a8860b07ba4c3c5b383e526d64c9c9b8902126e64d9c31f84570dd6375423a5375801200529b9d36b264e2234165883b135611d43878da90af2485c4d28985131936a641d8da8a04322341ee8b8f0c1e15dc23a89a5131a408449f537196ce182c9a89327111a0f7439084750aee185c1c588e8a64f4dac1ee930f07ca4c9a9b7c00d00123ce44b1893f199e0052993c4570dd64dbc31f864f00123ce40109326a6df22341ee86eb171e183c2bb857126c226d44cc925726db4d5c6da536b911a0f7498784570dd64da40068009224a258c49f874d1d454d46305888d07ba2d9c1f2841708224c6c30b860f070222949a8535f909e4c62594cb2914f20ccc5534b29963e2ca29a8c4570c7e1bac3268df3264d4b7e54c833b14d54abe6da85d1155d23a642b881c8c170f749878b6708ae4abc305935126d610a421292df1a124d84307863f0cbe23a4472887707ca4d7a9b5c3dd261e4da468488c30c214d461ee930f265e1bac9a88429084a4b7c6849361257d4b7e1ee86171026206c2bb8579006600d496f535187ba4da422b8d0926a14da6332860f26c315dc2bc8072a6a34bac30b8611001a002461d9125102623244b1893f0dd23282305d2af26724cbc1ee9361030a182c99d84cd09a234242a088170c1620442db8885030a109421488190e4a1f2c36a843b0656027485d93509a1300340048d0908ed4d8695783dd26c218429b3c64f001925c657d8ad1161a2afc58c8b130d1625c29b0c885031a109421488111032193c61d913925bf10ec19552afa5be4abc97692df07ba2d9c98d86170c1e4abc4618075065a4d8441d8e0326cb42344525361a5be0f745b3931b255e183c46188770c7e) (q (ReplayFast.packedGroup 6 0x4c7ca0554118e922a929e3cb410d660444a04844b02261464319805f0cde15dc4468619071a0e049104b41822250249e38721889615dc446874126262d041c68619031a1c829e3c1130c62044444694090aee4f44089851908f2133499c94110892112c30d83e508ae1bac986866f28424b749e387130042224c5818b11185e2c629e3caf716121a2c9e35423908616daa10c6eb082e1054972800d255a15043e38dbb261a1a94a0fcac515aa36d457b4b99a61a1a945cc541d882e1994006541b8c320e2c40e5419909e505e538833714ad505616590f4a82708ec3a054118226146499b540f8e321c9423953d1831a4f42a06c843103a0b4c1688eb6a8172c245878ca716292e8633287c317414b9633092e4a7970b149e554098226501e6488c8ea80b2234989823b1bfe1d04a01c4f30fa54fa60c491389d8729d43a48a7687130e241be826c8223044c088888926264fa4444801327a63b0c0c6800ca7ff17ec8e7853f0fa54fee5488cb914bd4fe617d8303059202fa9e9c57727a54fde40e8e9d059201ba9f9c8411af54f4e444801109ea4f4a088c1110cde044a9ecc63300bd182e40a82c705923ada088c60b02264fa400885770896112423593fb0e3a044265dc6770a81231e56493f315a10446463861910fe2214408881910ca1acc28c861b07ca1bac65d870727ee16dc2e093ff03120cb49ec80ef085230ec0888369050208929fbd35326324fe49fb9401997245268a48a5ca7ff231c30c88850f9620442db85c10b86062418b831f01ca19dc020939f0a8208941408f389977186c9f88cbb086e0cb265dd3fd197640f42e083171bb132ee9ab8cbb159e2af456f93f516294ff618082fb069a02fa9fdc7190c1510de21b921f017e0d7c17d53f995062a0442685c515094fde5678abd15be4fd62e2884ca7e7424c56353f182ce05a418053d980ee4f629c7c34b271d4fbe6538a8ca7db2a140678a2ea7d7487c92051cb8902472a9f4c60b0226324638f8c90a5ff0b0c97f53e7838201c29f2c5d50b8e28da9c2d38514c14f7e8ec8a608e4314fc006460b8e42222408993df0bf6182c0c68c8f00263b0c00653df8e4222249ef8112a7c72bdc5808689278d393e44482391c9e002a9f0c3a507462932882c68922094f7e1ee8c8f002215dc9e953dd95122fe454f53db8a3211e29ecc07908514f5e2db85b9102244f430c53d5859a0b3c03953d3918e18629e8c077030a36e430c53c795ee2c548828b0e8e43044c31887209733213457b4721822619bc22b81130a320f749978c8f08f213349aa861b0dd64f1c390870f1b762e629e3c5770022231c30c88110b6e186c9e38acf15be2c542b185c70b0d4f1e9aa87251a594ede564936d9b9e2b625cccd2d17314ac65678adf1b6a2c52696d30d11252d9e3528af8918f057c0c281448227044c44492b1276e231c7a283c707920dfc02f850f0e81231e0898889276e4c4c9588b6707ca231c9b6818d278a34b4382871b08d64d4c9e3898c9a5b4db40c6811311124edc98988c716ce0f949dd91cf0a7e49dc006912510ce34b461148c7a562044c9b688c9118e473c6ff86050712360a9b6d2b102264edc9b693cf8e3e4eea9e5d0db06014f1e68189a4a76f4ac4089888916ce0f941ee930f21fa4db49db91cf119249dc29f800d278e1d041bf88a4a78f1e3c23a8073134a4f0445b8f38a7831c8438787d2a76f0a3c5a08070a6db2224308838d0e81308e0048f390042308a696c7151a594ac6089888925624c4c5b386eb276e0634761800d10ba11bc38d93c1224a0f449b653c1831a002479c8021001a46a431f83e510da4f340048f39004219849e053b782262224958931316ce1bac891885d099a12fc38d93a91cde00cc4cc85b900424f2a737c8890af239bc00453a9830a01bc2bc861290bb4eec42e8470a72f056434352b182262d9c958536d918610929a2caf7162e2c549a28b00a6bf29c419e8a3aa56322241ee930f0c164ac49b08ec30c1d4ac61ee8889001a11dc42ec05d2355182e147873a82272d9c30586b32752044c446935f26da22941c083c707920df41df805f0a1e11bc23690fd2562185c01a80330c7e230c4098427065621749db4c23984626329b6c60b0e3a2d9c30586b302264d7c9d483e50dd64e5c96e936d07fe10f49e3863f278a4d9c9e6c8af13194f1e21e93c7111a2e3c9e18577279726649e4c9b51b6a26e29e3d2dd0ae24f0c31f865f115e48ca9e1c88d171e4e4c307536d8dd64e5c9d4936d084d4d7e4468079050e0a0498d8db921fa185c0388381027611b49af536d8dd64e5c9b693a908221c7c9e153c5801214dc87e53c38c7e4d9c9dbc89d277643f44cc8073276e1c0442292d4a77b0b2c446857708da207418c90dca1fb22342bc90fca76f26d44dc8961221e254a44ec88d11394db64468b8f2726183c2bb8571133226d49b689b8a72f194420a8417111a4ea45c7939727264ab49b4800d25db3ce4774d2571b6a26d2488cccd1221044e774811310fe4bb27f2ca9116123f9458a5395887a2c5c9c1884e917b2c3455f8b13160a166457041138c161c7408943538b8216dc2f28fca822722f49d48353085201e46dc8b672636182c08988110c1e1c1c3268848a6ff2a5458c8a6325834eb46884113917a0d4c21e93551dd2182c5b383e50dd6) (ReplayFast.packedGroup 6 0x3c44552540985860d2c17d485d86f24f9c44493bb08e2217439d874128ea016c007940900ee1f4aa1dc15d1b394d8e3269362a85f2aac8bd8a7ca6c715c430993630b714f9e38f8444a57f222427992bea5eb37fc87793e70fa5406e329901a86f323441bc4665910a184c30b86651b71417640d8813065e385ca178034a09f221446594510c29094e3f182530fb90de6442844502224bd4333904f20ba4854a1d8813103615c42bc88df0e3e0de28fdcb3115ba2b342e48a4296634f9456085cf14690de697784450d66044423893bb00b6145499887410c2a514c95e8231024e50f42e18dc316620de282ec66700ea01dc44286b31b72183c409881b0ae215e4465806f0f9e1c1436a8471038201748fd504f8cce01dc4428111209e204c82e86130a1e36e43d69438a8bf002409c945f00bd51ee1d78a7ea8f329a453b8a7314ea166453654779e0a45ec85a4d5b9af60b3c1a88d5aa79f083c22352f5910a1114328943b0af24bd49e78614a87719444428445279e183aa17c81b102607e4197538d90363b2c98d4d09909a2c52222c44510fe323c684857908ee11d499c83dd00b61334a29938ca62b4c54525538d9a1211dc02e805b07ba15e42228c8f10fe4e3439d8741281246aa9c6c44510fe34241ee8c8f0af211dc02d81450c2a18fc45285711036204c9e8811108ae1944475864f1bb6333c9aec34b286d4d6615d8a789fc739047648c109a131114647887f1a123d3c7b784cd0996194c7f18bea9a1334242228c8f10fe11dc1ee805b00ba185ca1d8144a6432b749908acc9c0702540194d09888a323c43f8111285e1944327864d1b72185c23b8d09266a016c02e8e030289333e9ab887726b24d7466783f32719380e89e88a51c0623ac42483d90696043a99ac71308e9333e5388a7514f2333c53b4445888a222499a8579191e11dc23a933907ba016c02e84cd0e761d048d5940928a7194ca1a544986ba0bfaa04c889028a47f429f8614a66b4f442229449191e222437594090c9a4d5c99a8729268a1334268847707ba016c30b9431227a2134427926b066204849f28ac528a62b3aa3ac73b05121d0299ad335088950262228c8f11125022a39c337068628b2a38ca8919ca29c2a24cc8f11125122a37cd5d14ed51b6a36879514ee3574547546d95163574539546b963e213a4c2c009224a3cd40058985246551a611a807128cf07b40e051dd8012449479a800b127e00543ab91dca8cb07340e0546380ea1f4aa30ca8f19722972a2fc7c5046a37faa2ec13f00dd009e1678026a8b71d5c6885215907a485299accd71112323c23b83dd00ba1d047a791fd235511169e8845726aa111440b85710af2323c23b847526720f7402d84cd0e264bbca1a863f0ca24cd27dfcfbf26e707cc193832f06ae4dca222d3d1191e1112a2cc1d905f5515e57b8ea1161151565388fd514ed512e7ea8aa4a73f2ca49534445a89611dc23a83dd00b61c4c222860f0c2e3d3c754913d1c06193c326838910923fd447a4445a89611d4389935308ee016c9aa8457088a18fc99ad35916cf4b1c455444590321c4c3e58dbb099a4cbc1ee9339261a115c375868727ae1504308933511ea067c2228443071244f404b81a71fea0bf4721867716ce390c9cf93e5158a514e5658fd5158d514629c8db8a89f194ca26c64f0015512e4428c8f28930f74a23c6510c1d511653f83ed14c9510e5488a791aba2c5aa20d1fd1bfd50fe11c8740a87304d409f943900bd50f60c1813f065e06ec03754318c1e50c430b543b801e46aaa1ccf0900dd451e9ad830086f32a4458a886d06f20dec9f08aa907ce29ea6e1cdc3228d50de1948327006607e489c54358c2a3f8c0a2543387e629aaa18c18726b550be43f9408a85b2bdc5848ca1162950ae51b85cb146550a65488d5d14f14de6422881926f23efe0048fbf1c2e0cba9bcc7b703fe4de2a13c8470b7920964238824963f2c7c5948a48871720441c5542595260fcc53d54219d9a19daa04c3dd0c1d4f463928474a78f2a241f48a9e88e73dbc23985190c1d472e308913d222d351e54983e915512d063ce90468e432a4455383e926311c5654683e9154519de5488a7907e64c621c5c819222d0e2600481448227186c9ee88971a8e3742088c6eb07ca044c28c8111111a19dca04857708961c849e893c70d6611ac38a8703118a472c98e93d90712003421388e525ba193c30c838b103a20e4a0d8b40a83b2bfc55c8adb14ee4bdc6f38a40a83722b4963d2c70f2a1e4c57e52c795fe1e745834389911a186c14093bd07120e741e3881d25ba20e444b92c6a78f19dc08985190e4e11e29b3c64f0a81472e2bb888d283a20d4a0d4b41960a2afc5898a7d15c2472c58648c5859620ec40e467f91262c6233bc1130c6250245a086b3022222342bb872127a2112422581130a321bac9e3863300be231433b867f0e0e212440e838b06fa18649b393bd850e0a04136467f911a193430c838d070209b414082a9084d19de2258449111a15dc9e8846b0c6600441f284110596505444e93bd001a20743e593190186193c18c83210a8219dc33f811f273e4cfc9f28aad15962b1c2cc8ac0918b18cc2bb8011111a186c3758417082a1014a0e800d0c320e341c0838b04da2074111881f118a20fc95e854101ee030c33b867f023a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f44a7692cb08ea134499783dd267215e4430837902221bac5d094c1299e1f2ca429367130a4fd411e81ed1ab308641484ba187ba15e444684571ab2437ca3a8ba129b226626acc81308ee017402d8457209e53bc2b892ef111a35649fa8079285a237c1f182af1c6e4d1a6acc81b111a271c6ac8392a9df15e440d88131332257c01a803300e201cc90b8015253e2cdaa76d2cb266953ae038807300de4b52a74c0211aed4b2e38392caa9cf473453b54e595420fb453954df956a2a5c6648a68a60f0e1c30a52cb8d6615e42b8881b102621841bc86eb25de1c7c9dd94df290a4b2c4cc89b512be00d44b0803300e201cc4dc85c5253e214a965c379277611c428a805d00b615c4251886102224b2c98393b391e60f8a983d4851036223471b93290fce4d9a965d3bb06f2437ca42886108e214542b884a30dd64fd432792cb11be4acc98392ef109a4ecc42754e390d22a844ad8afea9c3166455654df8e3e11c428a857109464eec359857906f2239c4689485299e1f2c9b394c7a7ea26644b094c7242d4fd640d93f4a98b2b3c5818b1115be501e2e38b2ea5db090c1cd4d09953e1d345514861a80e4bb426684750e0e4bb426684750d660de408894c521fa0b1468488610bd63762684c11106f2531497684cd08ea11c402d86b300ba1c6468454a19026183a684c88d286a17bc4bb90fd2056170c16286eb257a0d8c686811729423422a63c015137216644b153f5801607b49944d09873a2234a1a92ef298e4fd47398d08a943437ca3a8035055e0892976d4a108ea1c9c976504f8282199c82752eda94211d438992eca9bb002c0fc9328a9b72664038807329b301bc8ee52eda9424f441bc8111298a5214a50888d12ee4cbc99c90fd058a115c37592ed2982437c0e787cb26ce535aa42c1412909535e99481ed13094bb6446943525de43f44bb86510c2a0504976941f9b764c3435292ef283d4bb64468ba128ea437c97654a18e3a5282a6ad2c725ba37bc45654a18e0e5282994d3290015528638c94a0a9a72ad42e58ad6a9a329e455383ed263140ae16283b91fa240aaa50c379111a25dc70894a111e9533e44690df00e6532aa66d2c725ba22aaa65d1cf299351d43e954a186f2044438f847100b652849778111298a43f435982c5257a0e7444689770dd6194430a83870e82531c9fa8e73162a2b3c6ba8abca7eb2ae45878acb27ea2b6aa63cb09267e2132a62c2c5111a143c1ee90db0d660e4c6a193cb02861f3411d82372725530ea4480f0a95f2064a5754c180e201cc0378984a97f3f5454454bd83fe0c9a992c88926490de61bc94b329771c9c23a54b98f2a1b32a5bca65296b1e5461e4d45911251d484b8d44a9671c741bc53a5a74a16eaa58c30105f60d9c05f54af9036185c7a78d9ca95b0e7464f54ab9036182aa54ce99112d529e74c889727c22a545258caf14fd52965418db51509528e54c8db51535528641f92e51c3a14f42504c91a7c251ec5254445859226621bcc37919221112a4fcb151522527630d92e797f22a9a8ddc0e122712d8e8fd884c90bb225c4498dd10e922a3c5fc8aa4871315c45424379888a46ec1bc885d071221fc38f88eb0e021bac9dd8471286a016c28a935725ce50d49ab8b62a6bb2a045418d77151d2d8ea1a887716c63bf43074b6390ee15e4a1a8efd16c546ee1bc885d071246ec9ae5479a08e2a9a9aecb1711d61c828ddc37926a62174222838910fe229438f811111ce23ac3e586b30dd64eec23885151bb650d4251936726ba51e475d8b4523754d76161938f069650c4409857926ba445c070920aa86b15c4326860e96c72d8ca1a549b954e52663ca9046a92f4d4ca35548390e6250478888aaa893411c5264389888a1c641c4542b8e422c5a7d8d42b1f62173c5574eab95020fa454b4715915e3aac38a501b9c2e44e41924eab8f3a522a1c4d01b10ba0de422283891d554f9e5ac8a789d573aac38f86b30dd64eec238805b11ea15c421e864d0c22183c9ad913d1b3a3944a2494929d5723d438f843d0dd611c428a8707117a19dc75d85c31662069c343863f1d56520c54652e795222c2458b8b0f224e2a9a1c4c85d06f21114359811107121c7c42388f506a232dca288f4925cd0e261bc901b10ba111408893e70e0e0e22a49c5c3109a3f92a48d13903e652421c4c8bd258e128c3e5935726aa4eec238805b0a2a0e24a49913d186e1842a49c51527763fd400393671c2d0e2602d88bd258e128c3e5935726aa1c84455863f0c22150489e86eb0716524c30b8389109e52560f983310649524e2bc905ca9233994193548f813a00ca8c7d18f14b9406e222871920353c7678e8a9497cb15c45f2548d902620447a7548b95160fa4550501b90ba0de42228111203552260c59488a90f0fb453f5421952a2c6455593ad2259406e03b8db9290e1c1c38f84710a2a23d403b84a10dd6194c80d86110b86060ca458f4f10221704a10548b8b861bac2b89421a84222f645e8b16a913060c3084f1f9e3e2b42a43c0771b7201d4359871f25ce01bc2bc80e707163d3aa42c6530c21520e67f8a8e90bb111442e871711124eec74d485d888a1c1c42e5481952251fe6728a78a12f22242799096a8fb08d4150c2a104d9514e8fe81c0a8a300cc01a8006a12b22242799094a87b298c1a08aaa9e23) (ReplayFast.packedGroup 6 0x223422585770c2e04ec3dd86649cbf11b43ddd1eb114919963288221089622341bc85770c2e3d3c31f84570dd619943dd87071cbe4aec96e8ea7282a10f423a4ea3a1b60e4a72fc64f001a22342bb81111cbe0e141c3881d03ea0a9436882909cbf1bac22b813b0e0e4ae498681111cbe017c2348501087a193486694569cbf0aa4327800d0542087472f4475915e11d467f94e69d172b2c6da8ada854308cc15047bb8cca0884225888d06f218fc22b86eb0f764d4c110844b111a0de433287cb0aee185c09d8f4f02221bac236864f00be003414f8dab04660a441ce90db23e607cca3546658442112c44683790aee3d3c30b870d0cc9218653c83ed154d19963fa87e7027618fc08884570dd621841c38719285a199486d84690c9e19340068e8b05223dbc0f18ca1259d1996375845725c61fd43f381110cca47cc2348ea28ccb1994327800d03e60a42802ce8b1ede4014866d2af109940165608aad22b22b1a7b7caf115662b548878ac490c3218422b86eb0e4a4b34751d35325ba18fc326938b1d1622ac75192a89d173a2c55b4ea399424c9a745cac915fa2b6499f8d0e9b5708cc94f826c90c31acc236864f00be003411992208f73172c54d4665a92e50b223acaa3179629d2239cdb515a10de62bb8f4f212e51d40064221844211d41bc888d0cca1c7439384728ccb0de4446847504421ee43328efb0c2e0e1447447bba5ba4b8c96388ab274220a457e8ca115e11ee6332822108ea0de44468111114a1ee49e194f705a2479a3dcc88d1df63d3c39187b905a21eea3dccefb21fa115c3758963134a00543a4871d1d451996332837908ea40141ee8379044211d438d90cc8ccb088423a8379111a04447238665114a1ee45c7860f243a01c4039823b1d16235c3e993c10e063dba3dcc22111ae19940888379111a391c11084750f72218487e8617298220dc6d5874090c322343048f6f072a1c3c16994c08f73199411084750e061c6c9dd8d448ccb1c8c110c221266a11d41bc886102221bac33291dd25da4bd422b90050a1e47b49cf8b9b0f72536a97ad33525da0de4110866508ea223484b92f5299622fc8e752f584424cd48ee92ed02220de4332939f111a115c30488a5072a0b4ca6d52eda5da0de411091dd08ea4bd29cfc88d21be18246ac530798ce26b297ac3dd20094bb61108379111a218408886eb1c8e503c28794ea9c8f0b4472351dd8cca088499a847510c20de408886eb0d66425c38c91dd200a143c3288b9b911a40143048d59212e01a41cd823b0482017c0b292ed17364f12976d35313324bb44af406985a60e0c0388068a3bb22348ee8651233322349a994cb0c120e54169919913324bb6a6c884ea3bb0b441218e37038143369dd9005911a185c1c387409ab30b449764b9b8316029a3dcc66705a6050c82893c48ccb088499a847506f222340888457171e183c309921d260e143c279814104761994a0787b907260b444cc807123b91ee611d8141111a2e3c5cd826725ea050444690cd23ba3ce2332c86104420de44468475243a08ec5c7933502221acc38c8665072609b416882cb055226644a98015163e2cda332c88d0c1e13cc3098141243a08ec6ff90ef171e2e6c1dd946928ca26c479c8f35200a253a110c22111ce11d41bc888d0cca3bec7a794ed05a204443dd8221281e01744308379111a11d43328efb0c2e04ec9d9466584420de4a798475111a1c942394221a66a53cc332837929da11d4446886102221ee477d8f4f273e2294088837910c24cd4a7994ed0cca11d43dc888d1df63d3c30b87cb05a20e1c110864f0c9a002c42481ed1ab25372110c379111a11d40888861266a53cca7686650f723bec30b813b0e523d3c9cf83bf070e134426687cb26a60b441104fbf83de0c9c10e81c08443003c061863f0dd6193c326800b1f7e07b4949829104424c040d49320a73f0b44446845725ba4aec9a5839d0f770e4c11e944c8f734d4c168888d0dd653dc11b8393078e0eec9a2946503de4e7c4274665a9da53cc23a8379022219940a094470e4a3dbc3dc800b0f7608f40f682a705214c86949939f023a213c99054f38e320de4446847529da0b4440e86b3266a2184088944729e622941e394f70c9e193432994dd109153ce44682d1103a207c35994f329ee3bec7a794f90c9e4ca2a7cc1ef03da212432f8e16a9ef223430786130a1e04ec02f54f385a21bac11b92cb072607bc1ce94f2a9eb29d41f68aa2a88f0de4446847529da218408894470cca04ec44682d1103a210440f86eb0a1e017c11b8393073a0f1ca79c3bb28d751aca78cb09161e39cc58a54ed88ea0de443081110dd64f0c77d94eba1fa26644af937d29b300cc01a8331066e0c944d6530788ea0de44469307243952ee169881ca6874d0c1c953358e0e4cd29e8c2d126524d1e0fd800aa60f0f1c45252cb846e0702827c81505a253aa23ad04f297611d2827c71d08e940665828abf15c229f46f38a46974315e42b88961242e26e400a901912c511d623a88e706f2223423a88a529da4b2c1ee85791742473c3a094cf117e4c1a5d0d4ed25960de42b892ef265e0f7499c85791036204c43081111742413c3e5948526ce4fd400589c704324a7e1048290a09f234423a4ba19332257c01a803300e224fc039806f002a4a7c5994475a596)) (q (ReplayFast.packedGroup 6 0x4bbc0a288db11be4ac435993e2828b088428c824d1f3a0444853863300be0f7422b86eb2826236ca0f41118442146412684770aee390c31983dd0c32004423c84d1099a3e7422b8111227a05149eb807717323a6ca654b99a6a61bac6dd8725173223d464591fa82234d4c1108519049a18cc02f83dd0c36115c3759413022236ac9a2930d2682328c9664dab844214641269336853f2a9c1d78a5e8223088428c824d07ba11dc2bb8e430c66017ca09861902824d4c23c93391f3a0444375889d0e4a4d143e58541001a213c14f8dab078247cc58f424d8e3a0884318824ca573526c5484eaf9d5e3c72150ca8d152a2a2c53f8cc914c9093615094b308d611242bb8e430442146430d81110dd60934408888511124d4c38c91dd117a502c9588633294a2fe402f94a3055221348fd81a706d252b422351dd8cf216da126c2a1296611242258e430442186c12691b725de237c37592b125661acea518bf92949093615094b3089615dc7218619002208840af814500ea01dc28c805f0892004c359861b0dd64d4c38c94cb049a4774a0592b1294a2fe4a5182a904da0e74a5452b3a5ce2a428eec15f227a19e42dc42a18542235c8ee52a9911a206c3008fe6a3bb47743188220a53f0084580883114f1477638f82a10e3222343598e430442146430d86eb277611c40088577089218640af805f2826429c8ee90db058a4af28eec8df25de4acca0591dd0682528a8eed2ef109e502a853c67925c90a8638e82a0a0333c7c80c50a3a1b60b14a584ee99072457a150c2210c624d4c4468e430442146408886eb0542017c09d81692146431c1ca881b05a20b4c30c939309ea13cc12090a71d6e01bc77442a18e3e0a82774cf3900163ba2150c2210a32016438c9353111a390c30d81110dd64eec2389413002215dc22487cb23ba4b7494f814105424ae495492b0a57304441108e430a3201649dd84710e322234a0987cb0aee47740a082a10022112494f861b113a4ae2150c44900b20a84006867d0a814ae696e92a9162a2b3c5888abd16062c7c2e889d2a553225c449914924520ebca08529f8d66436c9e582c527fa437405f8119103a04342dc8848a4532c3452d8caf1545488613182909a731f2c25185412466002c79a9257258e34e2751d3cb058a096c7514d3992c234e44b14069911a504c11d860309e60e2c7f38069072d47ae3a68a9ea3cf00dc01985b8a3bb18641c58fe705a64e4a8acd1f3072d42ee4178d38a11b04542234efd85864ff276bcab50ba22b1a721c66f044123a64238d7a87170b4411b839a84430884008857708960e2c4748e432176402438e933891d321fc45286171e9e23a41c2908c9c870e2c46b8ed71c8608842258ea9071618fc22b864d22b23bf4387864d26aa18fc3758f4b25c53bf698684570dd61c449a68dbb1df94566235864d0c7e1c0c9a693551e9527de41d89f6a28f14fc3e8510f8c9e194c0065005a7562a8a76bc22108963aa41c58e4311e23b5a7b7cdef16ce4d3277ec6a525c13b5e2bb888d11ae193431f84570dd63b5c77e4f4b9bde2d9a77ed2dd111a18fc4628df308ea4b3276bd2dd08d61c0c4628def08ea4d32150c6b308da47cc150805e9d5322241bc4e4391da0e2a5f2c715155e174c51b47158b8a172451943bf911251d21c5c22102220efc38a8011089615dc85d92f1089618442bb860f10fe004c89193c3002242ec22b838b267601dc5f285c31dae1a1a5f2c6eb1c864c3442694568717112c2bb801322464f0c00884490d6611b4383860f10fe221440888190c2242ec3758ea900ee52242af8be507161a1c45e86770b863aea754d3530dd642349ad87bb1d52524c2db4ea9917a23d43758ea9252619dc75d85c3245247ea754c351279e324a3ddd08d228d1c561108011089615dc1df90bb199e13341df82210022112c2bb90bb0c1e1c64408801322464f0c22487bb29122f943868ccf0b86183c43f888508ae1bac96688f30e29333e3f986868f7718449e1933a8e2b4d5c375884d0e410efe110844b0aee00441df871510fe185c7a793648e2b0efc11081110e2a1eec6674e43a61a1ff401086a515ed333e721863f0c9e193432986eb08ae222444293571ede204440c8ccf29220e2a721c46b0c7e19343838e429d4f2b342b18adc9c8722149ab888910ca2d9c45e47bb84420efc38a8865110a22243dd863f08ae1bac32693571c861c2c47986d12649390e38a88850c9a4d5c329864f04420efc43288890f7618fc08884570dd623cc9928e4326f23bf4a144e43a6ae401439047bb8dd611ac38093530c9a23cc77e942a8e2b1944110844b0aee185c1df83791e9e044438a8ea711ea00447548159211a1bac31f864f0c9a00349ab82a5088e0cc41ae83510f76390a753c725022208841df857708960de430b80111d521c5402d84789cbf21147a547bb909e50a238ac0130022112c2bb86171d52016412581591e9e423423587190e0e1f2c327800d0e2a4d4c9aa863f0c9a1b4445e4715854a111c10982908da31c544554665959a26ec56e43bf8ca219940888221111a112c3dd85770c2e04ec72f84691d4e22941df8387070a25dc00880c31e9e193c326800d26ae1bac31f872903ea25dc40e94150ce219d4368829104464c827b7cb0915ee2c3c3a394569d4f239c33247bb8442) (ReplayFast.packedGroup 6 0x40ac39b863f2229308e03484371ff61dcc3b8813b0e8a4d4c6118b17162a297c8b692e923e640ac31f91150e6e13cc8ac903908023ce2974cb171d122a9a611c13b26a61baca4b91f325c640ac31f91150e6e13cc27a9159073240e41f2840105a2449461188672465445687e8617103615dc1cc839504860f948d993cca0574874308881b0e6e0e627a5ca61066e29ea75dc8bd235a219c5818a7b15521e5487f48bd915e22aca73879529c910de45e92ed00d21ac447a84370f12016c289851d21fa40aa21bc3b9058a017402c825f17422e6c21b4d39a58e2e9a45ec71f11792e861dd825f072522f697a92dd25da01a49a98ebb113a0ffc9ec88bd0f12144c28e85171e960b2c3758d390c1e204c2bb8fbf17413aee9768ebb222a3e3631f9353161e3e3458b5115a6a61bac88a8a611c3229ea88ad353266e4f0275dd2ed0f9601a43588ebb0f12144c28e851721fa184430781410aee15c42518541298d3aee97692f500d201741dd825f1d762c245878b15194e186c88a8b01161e2aec8ac83930282206c307808926d24ba275dd2ed25ea4d4c19193b300d2097c97a92ed0e8a4d4c9e0832307764b749a986eb16fa4f8c9578ebaa7c74b1c2b8860f0c2602240a08b7926d30e4c40a85c10b6e177c64e52f5a5ba4bb403493530dd61c7c97a889d117a4f643c4805b0a26147428b83e326d234e47a5c63f1e9534e687e82cb0c22183c0a088130aee0e349b98d38a7b3097c1359368a5eb4bb437592f4a6d34b749a982cb113a0e4c45e930787ca506a97ad2dd292e2c3c58a8b09053e39c2976c7eb00d149fe165927e90c3218458b51f582760f8a7cecf9d26d117ee55e848115bd0df60ef92e280d308842fd837d0d7a1c648cc80690c6a3d141e4805f09da43f4a67406984ce50140348f449f8335dc568437d86fa2c5c97685fb04421bac35e860914c61c7c45e889d18ce29f2332c3e51b3d0df62fd82210d7a0df4580871f03a2076c55d8635114a0f2402f8fc113322e3c31f864d0cc930b6209841100150df62fd82210d7a182497692c726a61bac0e881db0412087431a88a511d60f2402f8fc125ea0f941c0837d185a2e3c9d48beb00e200cc40991f4a5eb4d4c97882d30af22e3c40e864d10920c9406e8b62a5e301cc037807112be406c9834fc18aee4d9427486731f814bb647385faa22b0f9498c4c8d85a20e6c148814100152e6e16991148c1325dc0ef86348bf708843758719191a4bb430485fb23322634169857902864bc484a94cb09da2e6c989818d246546662bb93ce8c13466484a94cb09da182427a899905a64bd45cdcb9b2727436c1ca52f5a626063479c52ed85a2437c12193c909da13cc6ff81d500be1f4c09d93131ab146668cc85770af226628ccd3cf25e226622fdcc8d0e324d4c11086eb23320b1435e81df03ae4e4c9e792f50c7e4254a6584ed0bf6182486d8e631cf2350c9e2912507ca219c9e65199991a1c6437592ed212a532c27a8b9b07ca4c4c0c6800b224a219c6114b9ba12a532c27a86090c0a17ec2768d5917364662976cc8d0e324d4c375884d27c615dc2bc94cf09e618349ec92eca7c71c649a986eb109a323411093cf25e2533c27986bd25da075497a52ed8b8601bc03891e70e3e4bb29ecc2431ab237fc98987d2a5e30b4c0a19335171e1864a02931309da13cc02f92f100114f3e27a8455239e14f4a6553c9a1be090c0e084f31bfe0a343e94c8d991a4d4c38c8b1716324f065868b0516261e4434893ad0dd61b1c3ee884d095e1c7c55f4c8d991a08849d5c1dd0d794e4e2bb85710af24f22993c48d08a9323638c92c725ba4d4c9938e2d19194de69718b8f0c26183c09d814100be170c27484e523ce01c49765337a5ba4cda646c71f0e320884646881b05a20b4c35e81db043208249bc899925c64d929bcc81b26f24b8c309537985a60b4440a881b0f9604ec0a0838f00be0a449c993aa991b088464693790d7a07449718b8f13324e7e2bb93658c26183c09d84e900bd323638f92dd0e321f2c11086eb26f24c940e8821904124e7c1cd83930522050c09d8141073a36ac02f93c10aee4d9464653c192be5144983539f848e4c6c40e9335273e184c30c8511218d4e7e123931b273d4ece5888d7715794eae4b08073002a254c4b18cf90b32495a9b2c4e926c94e7e09d805f048e01c49c9c4e927174b8c30753798442076c35e53659dce183a646cb0316162c4455e9125134a16642778c8d15bd4cde31f8b66a66b050c5c78fe725c54c9e31f935329992d365a68072a64b088435e435f86be488a978c18925e13ce60048f38a6434bb442652f5a5c64872978c167014d4bb6005800d0012495c2e58960a19f0b2c86752e78f6209046ff4e63a626398a971c62f27b14b86375884ca59f02242e04cf9801a44e467c52bb89e61ebc8e752b1a77221327cec4ef00e53a6e277800c9c87350c1cc8287048d36ae13383e2973315c430c8143046e08cc01b849709a11ace5808ceb161113462bb800d02821862110c1110442134428c871308f113463838110849b508c2ef89c2822308843188110828b2b1c6da8ad68223088428c824d08f21c9c12682210a3211dc2bb84791c86186c375811110ca2044442888925f64d4c6d59345261a224c9a04111849a088428c8f9d0c36115c3758111214e))) (q (q (ReplayFast.packedGroup 6 0x1f9c78444b9911215e430992bf027e00245ba82350e79006600c84b8a92713d44ed5491a3ce182c05c8d0ca8db2a2c5fc8aa0a89313b486f533582ce017a3fac22123961fd44799448a2df0b4c99a916f001151ae444918b09da1d02973c88909ea4aec97384d0a3170b148c5805ea89b22242ff9412a397156c8e5542f87820aaca17544991120b1497a90db285e017c971813b22462e3c90e83991026090c14393a9006600d45ec8426a85f08ec0ec826ca83f2c04584879d22a14a0e768928313314f3e44493cea7c722240a182d3266a2fdc1cd866304820022768c2d11da14f3e86f8e47277313b48f953ad85a64cd29bfc7a5090a1b1a98cc41308223ce298ac4f5264d41264239048a5eb0b1486d92aea5e3020404184328a47148c36352a3a55e39ac95152c580062292957c889072a0e4c09d9212a4771d8c1d88e66a4370d241618847092212349388cb7286d484e11d805ea3971dac276862f0a3d4666444863524393f76276851e85e30edc1784c8d911a32327c6c4670ec21a92738d0471511044628d81108e4305f40ac81a880fb0f945d3406980d2219440c8889111a21fc03e8b19161a1c84589937f03ba39c4a10839d19d11c8603e86eb26a62c5c38b8abf1aea2b4233bc0eb091a00da03ec06910fe01f44448721111a204440c8c9f1fca3e340ee86bd0cee0d2ca04938f125e484c78c83cd217a144c308913d26b6102488b472180fa01a44798889111a1c8203ec06910fe22344448819193e4d4c375807d1fba1c7c8cc835d03ba3c6435e82ff05f61e2485e81650a26507c4468889102220644328d3916ce0f9431f91caa3331c7c7ee806926a61bac9e68889109a4cfc7dc903d29a64abc56094e11d153ee64c48fb914693f76479807c9f8349c41944f1980ba48ea6adca810ba22a0a03ec06910fe22344448c9f26a601f438c92c703ba1af4150892fa4264cc4a04407d80d221fc44688891022206443293530dd61c6438f92c7279a4f8c03e8745208e29346888aa880fb1c6464f86bd00fa082419383e51a7101a60348d5b16262c5c9a9871f1f822afa21bd1d914c50f4678c8fdc80d310dc9a98d5b00d20f445808b0f08771e54475947915210f4664f843708761dbc35e8d5b233201a49a986eb03ba07440ed821f043a46ac31a84ed1e8a0f4402f816502c60574a4b92c5243621cc497931501ba046a962cf3120a63c4290dc8ab115a18fc1f286130af24bc27eec1df0c6a3d1278cc2670ede075c00184ed235510ee21b88eb087601a45488d5b258e4d4ca3c443b887610dc64f8f1903ba50241eb8bf50d793efe541904715313c6621b88eb0e3e10ec6ad80690dd64d4c4269353281e3b36a6992c3200a47647454e49a892292a21dcd5b258e01a4a408d5b258e01a421b88eb087522765478ce514ed10ee9a982a19bee0a82034c4370dd601a43b78bf50efe1ac409d863707922274162882121ba272c72580bd06620f9421d932b1c32109c97691fb10aa4b1270cc0770ca636f244ec43700d22fd41e486370276356c3b793530dd63864165889d072a0f9498c8e4910de4cca70cd3531c3223aca684e199c9221bc52d8e1914e9392669c8b670c7e0f947248bea9ab7239c21bcc9f086e1c646ad8a9516322c4c4368ecd1e320774161834b28123f741ce8e7116193c666ad871f157e1c645898b17160a3c6457085cb165d3c6621b87191ab64dfc5318ecd1632211c2b88a95193e34443a291991e322072766c7191ab610dc58b8c9f26a61baca178ecd272a07741ae86bd1fba1dc47fd881b244e4fac27a816728613b3638f8abf0dd62c645898b05161a4eb43c88d3b1d9a12bc3ee4f3d8c52189c4834d5b993e4ee4a268d5b05860d2c7ee4d5ba5ea2c049a98c9f0e322c5421b8a91161e1e549dc944d14be3efc6ad8add143e27844cf9317115a3ccc79e921b074a399a90dc7450ebe1d7435e890903a2076c0a5921b23553efe1a894789ab74ee44238571289a0c1497a8b010e322c3c3ca843715224c5c64f9353115a411c45583e5154e18fc65b93cf1ab627ac7df9450a79f13d49e7912328af18640af8ffaa89b4ee497a8b010e322c3c21b8b090e3e2aec7f2909f25da2b729dcd2f516021c645878795086e520297ad3b925ea0b0c21b8719193e4d4c375871f06963f74426940f29a64abc5658ac929c22b027eec1dd1fba1af2a23c0dd00654cce9998ad8a5eb1c7c97a542b817a0c0a9aec6930d8d4bd69dc8437262e1c6464f93530dd6507c97a935ca8532af45888d779aee2b3a97ac1dd1e021af43b8884d109e4ba4971833106763f7440d942928da4bd47885429915637dc97ac63f25ea4faaa0fd35326ba4b1c4268ce525d14ee638f93b8a823170426385baa773504421b93530dd621349dc940f8c9a503a6adc2cd1ab63d8aa08d3530dd64f32a07c5c3108e15c498285bb281702249fec60f0c3218cc89e53e395022a2c5478a8d14961664542884f06864f6681e8a2ea79b213442793c10ba24eca9e0ca4f066e29a29d9ca51066e29aa9b4cdb515c14cde03789b100e20d2480d41718272184a083c17902e2041a97ac7cd0c254bb62b888e8a5d329a488ac5d114d5327e357811098470e9464f4437a6a601a435892ed086e1dc47fd8773222a308c09d88f522db47cc93f511582760b1486d93f10732) (ReplayFast.packedGroup 6 0x1934305863117d621fca1a8363207a05142398877078a25dc09d82fb0a26076402f4473a58e21fc45682a107ca410c4bb813b173d05161b185710bb61934305863117d621fca1a84ed00063c243e68dd4812b02540b88069268a4d4c375884f028a298c9ca8343148e40f42398ae0828b4d4c0b88069268a0254375884d028a35fc5234145a6a605c40348729268a0254375884d113a213c2e18b1915a249ac2e38ae10ae2182c0a28e99171e3f420a2c3310b862c4c57d8b190eae069c44981450c360764343855724452276375884f15562d141a28a7d148e2b4481e85c715c105166688894812b0254034935302e21ca49a293d7028a2b543759378828b2be44338af115ea1e540a290e4897f12fc56241458dd6051452b889d223228ea44ed03d283112fe2ea8a3a828b0d742ed864d15e22bd43ca8af9085622dc1f28145097e51c49828847196e12442468a25266d12fe1ae864d0ae222341dc8b8f1a864eb49738302828b22dc0bd83e506ba176c2c889d1141e17c40d3803f207a048c538947101c633dc44683b91a86192c44e85212271025604a935300d205c4394934527ae2d7425f86eb028912fe37584bf14b231cc42744bf8c9a2c0c43386eb06ba2b1c42685d5147a12fc87252638a861f725aec6eb028a1bac426884f06622d7452c8c7386860cdc51e903d14e52d762ed85910c7e2c0c57f8ac70baa28f40d3803f207a048c53980e3097e275450985f119ee22dc67283e502f62a2c325888d077214845ae889d1e6912fe01f85db034e048c071878f258e15c42ed860b034e00fc0928123017202f425f88890ae2380c0e79451227a2fdc3098f3528d24b8a44ec2a5034e00fc092844708024d6a04ad3d702e201a49a2872926a61bac44e884d109e4d042e18095148a175456740958c9a0cc45888795034e00fc81e8125024629ec04a80e3066e29842b88ce518e62a4c248848d006e2e3c89c895183da498a316c04d12a218b2905c5770af2482a639c35d0ae2176c9828a7b19ca2a4c5c78c58913b219c7ea93d702e201a49a2872926a61bac965889d109a213c74585c30baa0cc452081a7007e40f4092812314ee0cdc52e88ab017a15c4326860b18e522760b892cb1faa4f5c03493450e524d4c375884d109e36d474585c30baa0cc42b88a41034e00fc81e8c8b14ee038c19b8a5d252e29dc31f89dd143617c445b889d07ca05ec1fc888d0772111c32582a9054a1484971936513094a5e7ea92cb0dd621342ea8a41109e0cc42e1803f034e0494745903d14ee0cdc52e80bd0ae218fc3058c8b18e7038c063878f258e31cc25fc8890ae24c5427a92fb097e4a5c3a14c738bb60d740d3803f18e6322c0928a7701be380c0e79451151e4c241898bf703c6514aa28cbad09e6535aa17c24303814f7e9ef8aa8a83f476452b5403954a414c52e53e3868228aa9ebc17111e938065888aa929322a4a305c8151c02182a25fc571097e0f749eb4f0983b215c444493150c16524486a800f287e3c24a349402a6f336d456249d38baa274a973c13b017d2e3e44681d9039e4b8c9b28b8f29814b2e5658fd5159d4ac656d8fd515bd4a0e16892ca82e305c458b93530dd621343928abf0ba22b428e5c2d1073133ce6798adca2170fa445a4cfd850e0e5230ac60f19fa18527dbc23307253ed60e18bba9f57003c05f4f7386ba07641124f3fa08e2a7a482ca0308ca3eaa00cc905003105c647381709de7211c1a88a25196e51423f5c39f068210ba0b8d35302e21faca59941f162928961668a249aeb3dcc52547f5a3e64aba3f5c1710e4a4d4c3fa8b01162a219c45588af0f1e1fac54889411f6d1fae1f28acd157635d46878add27c61fac9414d758ba617145218add207a23cc4304ca186c6290a3fad3530fea328266dccdb10120142650c7250dd64ac43268f3e8feb01a49a987f50e4a32823facd750fea05c49a988f320aa2a0c4a08a989aeb1fd40b8872526a62a044a08fb499431bac6ba47f58e4a4d4c3fa86eb0c9a4ac23fad42f26f105c603487250dd652cc55d8171159a2c2457b8b1508ca328225cc7451a2105c6a598b1510ce01a457b8b010e4a2aec9a986eb159a1fd40b88a5f1fb2219c54883a508ca1a24a5486270d52287c178899f120e0ad434489e1038a3bcc40741718fd652cc3fa863f0972498411092e302e112e6a5987f5162a18fc9a98a9129b6448c4798aa7097226647848b758f1e411a3fad4b3162a18fc3fa87eb16ea442a4fec7a713fa09dc456510ba5ce22249718b8f1332090c3f38dfe96eb4b9c52f88670556472c1dd8aa719564b9c444861b171e2dd44cc47f5a9662b343928abb00d22bdc580910b0fe950be3b6942ea39708ec4448b9b292e26620b8c8892396017ca4d817113311fd631f87f4a9b7186c5fc8fb6a9b3296c1d28a8c874f1d8c1d38e66a98f33340f44d759aea2acaa59c72526a61bac42692b11f7223cc81e92e9168a52c654b85d115314de6446872526a61bac426884f2562170c7dc88f325c615c4a1a8ccf207a4de40448b1f05a2073c2dc81091a193cfe42692b10b863ee479f93cca95b01cc27c4d759aea2b12a4dc8890e4a073c163949b033204d466786130ae252b2a4dd2bb2936002a930c889002649820b8c57902e152b62f780bd1a19526e3d89440a92f073411c826c96eb)) (q (ReplayFast.packedGroup 6 0x2ae03488df08761ca401088850dd602ac40988151082213c98f8331163e334496782fb03b24b8c726805ea59f2ddc12e83dea5732a7c8bd8a70815701a446f811308761ca401088850dd6232c055884d109e3a2c2e191fb06623f7401f8cd125364ae434086852246185425383dd22e94ae694d812321f6106c89c529b83020624091529780425292055c43b0e52008403486eb0ae24bec2ed9315113a50449728c3b22721324140841b109e4c7c1988b1f0156073c112513fa27e4f72931c6130d0e44f40d18fcaa27f224c44b913f0eae0e8c55251cf86ba073c1814e0d89da4a6a263c2a9088d044e21d8729004201a437591cf0f0608842a88e0d022614f4931411380d210ec3948e0d0aa2237c8e787830442008437592a302264a5c2a88077110a15049758615098e4e5a951c02126814a5e29a9263909a45d62e1917523f5044e9aa81129c1b15c441f84911c19473e034888509e61f0c21d8077239e2eac917c05b0a3a18528e7c4f300d21f0c8e751e5959e2b7c65a8a60a333221420c93ad00dd446628886189c3b00849704d7fa6261cf46afcfcd0d79345673a92ba98e720fc70e4b9f88363ce25c7cacf0b8e2b7a49fc00b001a24fa4f1c0212665274e00884f892eb2104917489d8cc222140c481850c321e1e41f9411259d1ace20b8ed100e118de9f0897488e708ec6ff443b91b601a21bcc4f506f110de40a82fc85430d8c092821f06050a5e2bb89e284e3221433393a882e3037c0194111910a230c8f28618815719842f191e701be504204ac23b252e2dc44c64069812a23ac03480ab15f62c140b88b13162e025439493530dd62aac0888271086e2c5c9a982a10ae219342ed82970c1611ca150cad1162e4d4c9b4429786c617a4318887f286a1e1c289800284e32aac375843715a22c34318887f12ee229469d8ce31b6a11ec2e1936315c104460558aab160a05c45898b17086e02549a9806902e21ca40558b17155618dc5238d1315a102ae04a806902e21ca49a980ab15ee2bc457a86eb02222bcc1388a3b11d6227454f427191d62a7ca0f88eb0bd200fc31886eb06c633446758b7308f6078c1388a9f10fe357c8498cc90c7e0f949e38a71058a410c1938b9f294109c6318887f04424b140d4c55709ad044657a8af10222295c47591d9153d044663988eb19a22a7c51d834513a62b12055c1711a2a2c3c14b82a10222297c04a80690e524d4c37588eb16021e545538d7f154e18c45848b010f2a21fc05585710c9a06a409d86128157290c5668b090e8e2c0450f89e1133e2b748fd827119fe0eb42b1833f161221bc5808a1f133e19247ed815301561acc9518dfc83531d1c2b8864d0bb6184c0a081a924c61a1a00ec6891772007435242979a2a2c040b88b0f054202549a98b8f0eee10ec56e8b6102961d145218a1f13c2267c3758acd23f609c44758aa684e31a242b186a508ce1e546588dfd0fbe09c414b890726fe244a21dc5710c9a466421d4b8f812a18c468a8b0102e22c3c43f80690e524d4c1108b8f114a23ac8f692b89a2b0a8408893530dd64464375935302e2025408882a11a2a4b9c42791d9068623ac51852e7a5ce2b2a68aca511a2a28aa973cfa51481446652c911914794a8e13b8ff6a52f08ec5cd42a1812a23ac1505223850a06ec1004e2f828601ca150c171054238bc5848aa716024b1c0348729007e044404a887f26a61bac31885e9208e424c54883e510c240f41ab82cb24460e4c8f685571142088428f8cf709ad488e4b389c71e160892829d1d914b538be04a806902e21ca49a982a116022c3c5538e2f0f2a00fc2f4905316c22dec0d1816515220494439835727cd414e318879504422e3c8f68d7e9c5f0a845538171161e2c043ca809510fe4d4c3188e2f16c21ddc6bf81a3027640ac0b5864f0ca602dc79c82410732206c168861709ea01c2717c0950c6238ba150c2a102224d4c375922320a50a86088817126a60a82829caa120a62962911c84f1fba40f458f4fdd9e124764a514f0994a236d45294e2f90fe22926a7cb6111490a863759402828b2a841a08a588223025443f81710dd604445808b0f0f2a353c15083cf06ba05144528f0918b25024a404b638ae2482a150c17102222c3c15094d1012a2a9c580879526a638bca048171161e2c243a386eb16c50a860888aa7160205c45878795012a01a4394935318e60a846bf4d4f812a23ac6a74f098e8a2d8a6a7c06902e21ca40888b01161e1e5404a93530dd62a9c31b8d4f1c5f0f146bfd0471521353e5878b090e8e2c045b1940910c2424a5b1cb0113531a246a947878ae250d432685130c1651643c3463799a231ca088c09511d6044231ac13b1c5e462a0a2c35d079e18d431b81d927f1044604a814500d205c439493530dd604445b142a190fe18c402d92c507ae0164162813b2546462c81582870486193c32989a882231bac1b18cd118e636ec15080030222000c2ab803f0bd218c426b8cf71142147a67bc4e509d2129a150c63110fe22943a28d53258e502417d82c5054131ce318887f16c2088463988a499a317a41b180bd03463a1a639c631000622845c7c5571fb92d764528dd5017a2d820a2c09500d205c43949353028922761a2884e828b1bac2b885db0c9a182c318887f286a0f740a284739a9e4c7a0a2c5710bb6) (q (ReplayFast.packedGroup 6 0x4da47eb931d11e23a345528b0716822c4a7ebce8d1fae2c4a9b4c03b0e4e2d944448f00a6cb119455f4b6580762d9456f88d7105e4c1458c803b11e23802966d04711e22a7a8adc8d70075453e5688abf08ca4b325b2c03b16ca235c56a882f260a2bd401d8afb11e23cfe3ca8f3f15112d9601d88d700761c9c34493050dd637bc74c8e8d15b62c4c4ee8a1b15964bdc55c92d308ca171479986a51eda453c8ad87610a961e9c5b24e8d9faa2b447468abea6c723c401d53418eae3f545688ca5157d4c8653b82bb26414cde444805b00ba13b431786b10c294c8e9918a94a66744b4555493f801224fa991d4bf151d3f5e7ea8fd7160d4c86439880ea62b370c4074fb59f6a0bea984c1b500694c16476803a9faf20ec1618cdf2126078c1f28fd6a26300440774f09a8662a0a780c8390bba3b362b88c1f281616da64fd18314c530ae55b879d157d1326564879d15a110ee03b805b0c5e139430a40a3857644c201dc0690876028c01d84c9161e2c2458a87491d9a2a4244ed43527fa30aa136c1db04d900ee03488d11e12327c01d80a30aee15e44cc81d10d7a1d1438f8abb0ae22b749778acd152201a437588df0b8a4dc458a403b8076237c034403b9e12327c0518069110a00ec3e187c51e724c1489186130c1e04fc09a84ed1332017c0ea8f008077028c5538b15152201a44429305224600ec309860f09da44b43a2889ca60b028ca4f52fb81a20c3244ed439113a3ce2784c4c91e114b86548936f162946e62ff91759c1a2eaa784c0a315ee10ec5878b150eae2a440348ecda25a237c5534b9f908230cc5cf88ca99e74bbc6794e8b8a7213e2737c1dd271d3996551833b14e936f654c8d9d9b9e2a6a5f5c077273121368bb8a508f0f3d145f5872984ce057402f40a3814613264688068863b2a0c6e78a8484930764a0440ab869a03c2051c0ab0e3e132464f843b00d22214375824913a6028c4098815108220fc991831d1b79028e055843b0e3e0084a14843b099209244e980ab0e3e4d5464f80690dd6028c40d85790f0e077439487bb271a184429c87ce8f0f237c2b88e6e814701a444280ab193e10ec264824913a61c7c9aa86eb103a028c4268dbd03ba0b1c16486bd1aee1f3c252807108aa13a43c480591b3a1e1a6bbc53d0a721154039484d88761324055871f00d2221437593f311be39ba051c069110a10ec264824913a62074055871f00421bac051940f1099274e03b80750f9d0926055871f087609245888abd004235da124c0ab0e3e13249aa8c9f004210ec03488850dd609244098815108236f40ee87290d7a183c2898e6521a90c760ee86bd26aa1ca430785130c260c744e987ba9b7b00849e6431da6aa077435e87290c1e184c272935b0f1209ac180424981561c7c2648c9f087601a444286eb1196237c124831d030a3a2c40d85770ae215e403781d10d7a39bc766930f0a2636f2766d2e30c6609ac95e4e8b830a01a444280ab193e13249aa843b0f0f1ca4309431d815601a446f8249087630ec18e881b0f0e0a1c98d8cf983a207023c3c5771876107c89c800b17b253ba18ec0ab0e3e01a446f8249110a327c264935508761bac40e831d0836028c2528e6f03ba0b1c16486bd00e21154274878900b236746de87298c361ca2051c885014618cc33c8d9d25ca022430c40a3910a183c30980890f0e028c70f92e4863b30ec20f913919f22f64737424980d202ac64f88df0e3e132421d86eb00ee01e420f831d10364d840e881ef0d7a070412f8248863b01dc03c841f110a20749f993d5063a32a4737459995162a3c5408a850b322a32737c0211d9a21326bfcffb0e6218cc7454c2b8cf2307a58fc8850f8630aa358d2e32342183a264c0690156327c61c871f25c6448c35884a1163e1bac737857909921f146bf806f03a21af47fd87311d1704d43084d7f80424c82264ce6f102601a40558c9f18721c7c971843b0d62008444286eb119635fc26487710abe21342e18fb903461a1a737c0690156327c61c871f25c610ec35888850c1e184c276855f00be056434385c31c392c7e9719123110a15c441f94350b824b948d0881d013e00cc2ef82cd01dd1ac664f80210dd601dc03c87c3257e13cc58f8e6f103615c430887450d621eec9a08021252e34447844ced910a14f48dc409d813a33b4726c6190a22184a5b8c25b16e1357e27a912328ae498261cc1db1e012d1624892e48e53224c3a286bd03ba1ca258fcd5f1bfd2276a20945f00e1213e0eb806e8e5350049f7946089a713cc4ed44c99ff635fa089c4f3175502ae01080690dd6237c0558acf155221349a08d13168a170c2b88a451dde29ea055c06911be044c21d80210dd64b840558783261a088442684c9108220fc97d44c98dd60084034843b0e52237c42783310b8636ec97088850992232c3c787cf00ea227497291751d163f748fd84d30d0a492c87d489d8dd630e2264c6eb0b8601a446f84c9252e44b497344c98dd60084427833100d222142b8889d25ca16ec7268c3b0992130c140841b24c6089458f81d925c54b8657f8af115423c4c54540ab80d2237c089843b00421bac05587c5118222ec426884f0b860cc47268e8b23f63f7497092fba5ce2d145358db514d94b9e01094a2a5c3406c07082c3222d393601085710b7644e407680e3263d) (ReplayFast.packedGroup 6 0x27c16a81b90d761ae425d877325c6498a4acd31d1ba625645814dd39ba6379453f8a4b151e2a343a48e889bcb4b1c98e8df69ba7298c9608a949b2f33140ee822f04560a941004d7b83ba50226afc8891af533160eb90d898df077486b86bb08d6489a42cc8f110b1305e3ce8d9e96af2af46f38a7a90b321646f249599c022c6242cc99b00762164476895910760d3c16189ef1e7e218c39485e70cf2184430993bb11123c646cb86b692b3235c4768def1d3225645458a7f152a52dc547495991ae23b49b7803b1336216446b88ed16ae22241b28d5f21ae179c40a8c2090b3266c01d885913de4ccc4ac8a2f150629fc525833f075e02cc2e48cc51e4a0bba4acc8d71bde00ec42c89ef266620ec476895915422a941ac920b10c6179c33c8a9709021bd469d8aa311123d324acc8d71bde00ec4cd885913de4ccc4768b5712b2305c52c4959907622247ab89ef06b2482c431881d0cf20b3489189b518de25624f7c83b0bd627ba5abcdef16ae508242cc8ed11ae37bc74c899b1b86374c42c8a8b25fa29fc54a8a4b14ca0fb49f748599bde21645558f111bed21666f7803b2076216456d949915c1473695b86b8a0774f846e18ac714b229cc6058333147a40ec2f5836f018e34dc17481c301521ae408f81a31ff521666f78859182f2974a4c8a6290b337bc8e685631b863a6442c83e929324fbc53b4859807637bc6e191cd0ac631bc9ee8813266e222442c8a470c6e1d1435b86b903a2076c971805f2356184c0d193bb1cb64a4c60b53dd9d324f9c1f493dd145a4fbe40786c5215d4f9e52393dd8bd6408a8e6cad129322b2a6e9cdc311ae37bc74c91cd15164bf46e98a8ca39b23b446b91cd26df299c5558f1119c9473647688d71bde47345ab8b04a39b47347eb9047284147365898a77239a424c583533395822a1454d8a53181628da990d2cb067228aa6f3cde714894c161cf9340a5ef2224687c76702f31adc35c93bb03b607448d540d58902158c417880f05da343c2cf86930d2a02bc0bc80d498df3fcc6378d10a56f070c69b510983ae2ec26afc1dd21ae3f1c5d8881b0ee6357a7c3d4751f9a1d02792c1c31e493da65f588ca9c130dbc7b4499b9336382446b85711072457c23d8af9160623b458c8d9116213826478899b1bcb2b7c581882f11ae2c644768e00933723c446b88ed1bca266c5788a9f15f64e64884499b91da4c144cd8571107217742dd80c711da00ec46b9315263a38247ea8757266538265898aa514ee3824520903b14ba0d9c4314e0986723cea4cdc8f113362b54578882f151223b443688d715f64e649e388ac933723b44cd8de59516235c991499b91da4c146f288ed00764adc41d913b11ae0d644cd8e091112218c2f58f86a56f1a246f288ed256e235c74692f726422c4a982caff1e262a826f2d3050bce00ec6f293050bce00ec01f914d06de4d8c431514d8cfa453426f53639022204c307861307ba4a4c2f3803f1c161a1426f530590da23b49828aff22b62a829a0c2b51f3d4c162f3803b260a20ec98ac35910c54bde97b8fd51e3d4c1643688ed260a2b6c8ad8a9aa60b4adc34485e7260a00ec9a0885917ae4c529a0d2b70bce4c1401d931510c600ec409881510221ca430986190cfa0f7426a844f0a6a129a98ac56310da4c52982c8ed15062b145658f1315314b4e35182eca0030f9c80052cb86660cd45185001857640028adc3a31c4942b654d8cb5146140866728a7a9ff34b2c5624df9824e37e27c3cf3f1af53db615d8b888e5302fc17e82ff26621ca279fc2c30af215dc85693091bb102fe04b815b017d379641d89ee98170ad482f435394ae1d1c52d403b86a6238c01d4b57a58e411a1a9c35316064c1457f803b0e3a2bc43ab8a8b11e244b45504b41a2720024980435380761c741a94a0d9bca0f945068ff886a7456c5a0931d00761c9c9828353107215c4780915f10ca222423d8b5715f23e1c55e4b57a63a4c8c6058a7115f64e645ab4c0b98163f547eb914b157d302e5898ab9258e452a1a9cb4100761c9c98286eb1e7e22249b18352968300ec41d872716824c143758c0b261a3cfc2b8915f08f623c47b68af9157a4e847c3d3cd22953db631b93229e7f402c704cdef229e4b1c7048af315ea40845594e09a5623f5455c92d32295302e444936318150d4e5a0930500761bac1a9900b0dd63cfc704899a9e7f3cfc57d939928e13cfe34493409c131bac56d8acb15ea2ae42e28465283a3db40d3854320110d4e41c85710c26183c04483529817448c01d872716824c14375936f1c1223c4805899b9bde266c7468f3f15f5266e74c8def15b62c4c4cd8a1b15962bd455c85c50d12119435294a71eda1d8c28286291f0e302a704c83b1c11453e8a78afaa7af0a2c10053cd96221e5458c539995ea1e5457d53978bd61a0408f537980ee518a9b1c03b0e4e186c5a093050dd64d8c78094a720172c4457c8abd16322b7c3ca900aa6df0b3416794c0a6d314743c651e5a3ca2912966ca6315a22b8465a8a469faf4b1c3c88b0c9a7f002c9ba4b4180761c745a04b65858e34fa5a0d30500762d9441c85711fae2d0458c93a116222be43ca8727157a452c23d915e96832d947eb803b260a4c8c5a08af515f620a43ca92cc9faf00ec41c88850e4e216c7664b41a60a00ec37593230e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8408853c59fce091a9d4c83b05960c9a9aec82f09064d728e6c2b3066647349b753178dda4c5a9d2c83b059633ea94cc2b307da0ccc94c51998832199a359c6b305a6050c82846678282356403a866726fe46629cfc5ed20471c9c811537f89ea1342359c88d0f8a090435984f50e85259641d8964a6e722bc45583e50f1e3b429b7c8671a454ac654d8caf15bd3fe627a824300dd3a369588ad49aeb515453d4b879ff22b424b7c8f1013e19446f7863f12de2e1c5454c6f91c62a2c54988ed264525be04f86511bde18fc6ba8e8d11c6456c6378aa112de2c12637cc6f013e19446f7863f11da520a9a7c71d1f8d31be04f865115a22b846f7863f18dd3b9e2f389de98df0d9438e8c6f1dcd3a367468aa1269e238c581534f95e244b43ab88ed15fd3a366ba88e3013e1944746915b90da21cc58c4e8d813e19446f7863f11da456ca418e8ca653512c54f4e8d9076027c3288b1915f62c4c74685e71841456e994915b1aba29ec7ea8a70a2b72aac58c915b15f535d604f86511bde027c3288a630c7e35d2222c1dd0e3e1aec66290d708d6111299bc1dd198a4cce117822b04fe0802994cdef162621cc45e53219aea298a06ac0d50c7e093c9778b011522194458b8873264223cc07f8b0ea643093c06a865115224bbc31f8b1712822a9a087c357021d4bde8968aa2a39b1b145ea424f81aa19446f7863f049e2a2c58288f112822a82127c0d50ca237bc31f824f170f2a544718e9711da2e1a127c8e3049d3e7e37a8b4e9dcf26ec97b424f81aa194431f88f11bde3b9c1278ae112822a6a127c2b51bde0b5c12783a5137618dc3a292f711da520c5898aab0eae3e7c57d8a471b6e1c6c8e68a7ca5ef2a5c4a08abe9dcf2a644a08ad0970f03fc5474b63948e2e1c53e44b58012003425a44b9801200340058960896b002c4da424f9552250458c40d5813e00ec9778b01049e4bdc4798b0f15221a2457b869111d62c54584880315ba2b3446f8b17123a29e45b184b9074a3b9c07c899f123a29e41a88795056a27849908abb0dea171424080d50d9a070c0f186bf0456115c01c84b4a643448c0d383510bd200fc3438e87191615440708e0322725104166919a96c70d444448a9116c632e499b861b22464afc30989951fea1f4c79c9439026a3fea98fc2a903b6379297bc24f013e2a44475931e849f093c04f8aa715222c0497788e7161e2344a4c8b16849f027c58093210d121a543498a91162a21b45538acd049e2c3c7bc8461162a21b497b862719554bde1cf82b513c2287c4cf82ec849f027c58093210d222c243448af70d2a1a4c58a8a91154e0e7c15a8acd13c2287c4cf824f17f2189c31482ec8a4b14ac29287e0933718a42c4424f8ece027c548803b159a302c521899b049e498425392f717a717a42ae8bd285db241c48588f7123602bc0e582eca643027c548931f962a21b415a8add159a158c977880ea62f1d6c0e38bb881ab171406a50c99ef2432231ac8890c6945be446916e849b15cc126504f85a6413a866c0212199013e168804ea5fb22349cf52fb911a4eb28dbc885236d3f5e3eb8fd69d5313d47544cf1908a33c285ec2cf21792fce1e18bf2a53320bc18680d301a24a62051c83301453e260428f88a19321b486450418042410296bc83325f518d631a805e88eb229c23a516f828645ba960c82b01fd38064148e00a057222c81552bb8ae24e9275ec8892995217675e885ca1a707748694c139056304a8a6c67922992d7643e8b5c849b126c126495b90d2256a721c2c51c854a2e0c1934ea4f3008498f527780ea4dca4c2c00d130949ce423928a9c73211c71c50bf908642fa8f4c24323d149260b39248a2af1cdc8ab404f8486013a4b4c83312d1392e1628e4a97cf20a45f34d7f8ca635fa931c82b26fd0f4644483d0969b4d845a64e639116398a268c88d09a13a8e02e8ea2a4bb06349d4523985a24ca2913c01324f14876420925ca417222c90e49798df225e28d0c889234146de33091b69acf00846b350ff905a43fa72ac0211ca94156010905492fb20ac4be4d178042345a305c81b0c15134e44484d28d671f143594f7385523dca7ebc6c11fad481e4459412a3a32114a5e518b911a462a7cec8851f39470e9e28a18a3474f4c891519d858e4b5a619c8411865464e32e92069ddb20fc7764ca9907e32a27d2c0211f49418641e906096a3210c5a84cc18dde33028afc84723a136d60108db4a1f320f48c950d990fa470a85ec84723392f164218bc49e7720b479d4bf385862fca78ac1ff1e29344e0108d1292e700844b948538042214a599c02116653abe1b98eaea13b10ac9904b9b911a2e6a723c88b1c8d35664458d5896530b5c5944fb190963ec281dc84724e52cd64228b349e9b195c91c4f3f80f2468a4bbc88112ed3c661c2943a9d2f229c98b48c9919249da2d6c5ad1d2d3c06225909c9bcf09ac85e4de586d243e221ac081010610d26e9c76f0d71372e5508b2f15492f9e1f787a711651e7e3cf81e71b95266e3b392ba92b3367455341798ede05e204fc8e3013d21665708b05161a2c4c84f8abe8cef2284741800285ab20ec2f085bb0cee16da0dcc83917cd027e01d885910721774431836510b220e401d85dd10c60d6442c8571107217742dd899b007623b447888d722be25644448f01103a) (ReplayFast.packedGroup 6 0x183467e49f98af215dc6ac8ed11c8e18343c7839d299e1d14733900c92cb5394a7383ed258518064468d3129761296a6084f5224618bc23c8bab052e35dc25244a391c60e3c80584731bde3e7c96e87cb227636a42bb857929824c1c2bc888d12ca183430084a292cb0b2c1cd81bb12ca27e49d444a38aee128c2bc82cb111a184409d943726ce153c02f823726853e7e16588e3071e402c4468def1356258c2bc94c104863e7c1f2946909e61d0c3c784ff201b2c145708abf201a2bea987d32915414b0e7ea8a9e9f3f15e4a608d591c8e04ec30694cf28ae07bc4fb4963911a0b2c4d58d312982050c9d6861909e651a21c7c96307ca238c1c792dd1bde506c42c496392c64b8c30d838f11c6223495488c50e3a076c35c87451f3e485e5898b0d194e2c627cfd2dd1bde4b1ca0d94e529ce53d4348889315be3e7c55e5009a9aa539c65394f492c70e3c2398a19261e51341f289632012109c0e8932aa01328641f289630aee128c40d87cb185a402409d860d26ce153c238925d00bd428e74492c2a0132864471888d0c224eec29684e52012016411b81d507323d9c8519456a013017c3c486b70d7a40240db81630731258e2bb921712c6424c4c6544da61e15dc251881b14320e3c3e5847311c622346c9944d02761834a618393046e08f402f800b0a9e4d9aa61c57729860f8c6d5945700ba3d9aa61c81b27dd513644686111fce0e6c9dd823d036e002c35e84e50f1150de40d943720ba0d6c4ca530f871e223469893c31432364c97e925d8e3a226a6c9c96312c200544a989b9131a2dfe2408b578dea33aa1c7c88d071e18cc9718ffb289a481c11d94051a6213cc27a8dff25f601c43e9438f9432448c1c78b57027618347fd94ce96af0e3c40d93f9224611c450c847311c6223430884f30abe34b45bf9073084e4c4c98d8cfd1ff6058c34385eb16ad05be0b7843096ff22341cd873716fd34b640d8d2d185a0d64a1d4d2d9ab200cc82e438fa246286444692bf0c26482c6988d83071e1dcc0388d9288e7238c446814108e6204c40a86130c32186c31792e3218e4eec42b889b2016453c96e8d2ca29f2234a02823b1bce0e6244dc6bb04d21ada239c8e3028222346f784732016226c74992dd22764b1c9a58ca3073a186c309881b1c5a0e5289dcb05229e44ec57d51b982822234a7b9484913711cc03b80750fa6238c4468e3126fe226c7c191b90c5e18cc9718d31047653045cd916f21b603127c1ce310282223450c930f0c2649747fc881b23d20e6244dc8e326fe38c4239900b00ee01d43e9888d0bd63e0c30d91b925c634c411d94c117360e7444d4f83830201dc9878f830d0d402e5818af92276402a80cca7d1aea29ca44dc89710ce46b444d8afaa017402c581447391c6530c6f794f908e653ec96e94fd07ca506c80c54fd8282223497d80f3031e19eca4286131c324eec274881b0a2601bc1cd81b70d7953ee47194c329f201dc03a87d3028238c45ab806f0af253be1698d8296af406444682d1048634c439e83990ac21d141ce8e6715be2d5c581537f9c62050497d8d5900dd38c603a807726fd11ce47194c329f237bc23992dd20324b1c71688e32986050444692fb01e6063c0cc94ef103615dc1cd8fe700de4b8c02f81b7290a144c71854ef911a1a04309447380ee01d43e993f929de06647fd847300bd53e62f594f2a9ef1a1c2868e18a9e70dbc74254ef80ee01d43e993f90abe1a1c31992e31ff611caa61c141111a0b2c209896507363f9c97d839501c24b8c97e94c300de3fe40dd8e1913ee016c1f1526f9c2e49baa76cb130eae2bea8b2ca5914c629848b28a56942f016c02c878c899313245634997932e276450b8914931f263c4e88a0f122953ae28e8788a9c300dc01985c09a4b298453d82b314c229ec52283351a49514641c80e506b651440b9501b884a406aa6ec2a729b707cc116549b96062be4344949aa9af1c8ca514cfd99fa0e62a68c5bb0b6e037c2468d311d6d532e3a68a5aa97f03b489c4e3d9d6e03bc71e54bd85660fb4a5bc333206d52ce0f09332a9371bc45dd54718ae216dc2dd94710922526aa52c2b320bd06e61b381b8a90f0c3479d9486a9470dbc0dc54a18e3a0d9499b4bc1978230ec5fd549f9c2e4942722c3591c89526e7e591458c32451430951358596104489a5497914a147c8f6435386a62972665c333199552465388a750e8e29daa41c1db0d7d52060b280c4a8e315c42db85bb089e3f2c30c54698822104c4c254638ae216dc044860ea8c34c744488ebaa8bf0a0c116545784d60f8a63dc0e518f5515628d8478a8a7099c731545198760caaa1dc033006a0caaa19c3ed09fd50a631f8eba9a8b22346a294190c2d507634486f11f69504e27993610c2d4fe6a0993f8a83304ec7fd53f98ee213b49fc93611d79504e3b89448a8230774955540f882a2892988c0b901b6029a333c6b300164c443334b87970e2b1a5cec78d26d22e72a05c77b1c0d500e02d80590f11500616281d7285d4ffe02c81df176543f687e898ca7f322343b884ed28ea3af46a293ff09c618640a194cea7df1c741b290d6a7cf0b1486d90dd05fa077c05e805ea7bb0b140eb824327921dcc8c5c77123151826446876f0c124f4e35e82210d71433e1f790929b5f385c0069139216a433c6d741118e86)) (q (ReplayFast.packedGroup 6 0x123416a947129de00da127c57110722234698864d1dd21774a31808925c618640a191e70892497201cc84b049e23c401c410788e62912027c88d18a100e6476838f058a013c2f38def0e4e30847b7836510264fbc4719019170e12141f28b4d0d0a4b74358941b160a2b8478f89a7144e2c4c5558afb161a291c3768fd70672033c2e48b631ffe0c443f8935d26060afc0f18293172e08b401c81068d634b746f7941b16311a16162888d0d0a1ac4147828105160a1c113874303b213b43c646b1911a109c03b865302821f4c7c1914f0d611a164469313280a109c9718653241512161c782c5009e179c9f788e31ede12a46f788c50d0a4c3496e8965160a2b844d38b1315562bec58686ed1fae3ff43ee84851f11259647192dd058a4fbc4fc90188d0b0b142f38c2127de1c9c4718b87118a40644098def25ea3e7c02e862f0aae13b490592bf1d7a18fc342851b09aa11ec4b28b0515c23c7c52385c91b5925964b28c5e918b0b149f788e3203237bc58c8aa907da231496e941a918b179c4718b191842204c6f792f500ba18bca14920a871f013c1c788c5169a33dc46289849b270e747334cf791c6013c462838f07ca37bc5a68cf725ba506c4a94cf7871e0f9446288e3009e2d344d2888d1bde33dc98987731ff64b8c09d8d930c2618fc62f89aa9737223467e8b9b05a201c26c9c07500f24c6c0e893f499ef4fe41c783e5118a238c0278b4d134a109c03b865302821f4c67b87450ee64b8c815839d1cce254a67bc653280a4b8c6c949a5934a2c625a6c5e7007e0dbc94d842700f21a12340d44b15410e3e1c788c50d0226164718b87203226145558b1914c652945234985894640646db847312ca362c52e92d114b11a06340807500f2231402786858bce1c9c01f836f1fde1a1487d4681809e1c9c0278b4d11c623141c7888d0bce36a43e58681130a193c2a892fb19ee53041688ff9072a0e4c390823725c61a1a7fcd2dd261a496c343861b0cfe40646f792c71b6e38664b284fe9b6f2aa41f6938699ef15442458e9b26cd1a0644685e700ee194c0a092fb01e6063c34086850c2238646dc8cf69b532d34471838f1f3e261432784f325f636dca608e471ab236a486f4db789e6193c47191230c364b8c903874523ca328c9664b4d918a0e3c02785e70e4e00fc1b7914d10c649449b1944f0401231602785e71edd0e3e6db88e3009e1c6c44685e71ede0e3c03a80f5118a15e41698143014e520467e48c580ea01e4462807103da074491c48c588d6226c97192fd0c7e23144d5496f94b2538c57e438f809e179c7b78db711c61c6c446838f1ff225bc32792fb169a40240e89403200a1aec71b846f2506017a804cdc516994016a019456969b2d3423580729ff31c6c44685e70ca6050497d80f3031e1a043428e19290a11bc67bccf709a90e3e4468f9f12de193c1c74f9f8ca64dfa7b7c83b1c8936de6db804e98a30b4c628438f89e60e3c319885725c536de6db871b111a179c01f836f1ede01d487d867525f603dc9804f6fa4a208040e88e371ecf426c117404f91da013a75dd0db0702379c28986109d232054746c2411c0936a609d94569b2705044468a19290a38647fc873c9aef3b3ca7a83ed23d5351697192fc9a5b204c44690c70c2526c603a8079111a0a24877839b072608a409d8daa92a72b8453e895314c526ae5688ae114fa405c52349a5955229ec1f69388931b286411e823325fa01c24b7cf0524ae48cc85a90b112d2253a027c84b009e093e127896e809f23c40274601834a05aa027c6010cde013a42bc23b1ff61d02300c8570c02013c31f8def11c62e1c75d934890af013c31f8def10ae4d3447194cc92bf0b2c41d8359274a30ec19448579076215a300c04f0c7e37bc471860110763aec9a649539b16291a462cdef1d751806471804f0ca618fc6f794f9118a180496e8b671e3e430a300d3f90c020b149ee92f51b064c6c2134601911a1802462c04f11c6215c96e863f1edd18064628d831a62351416984f50c0123162bb85790c0e18143008bad20e6356242bc04f0ca6193c44682cb118a3d5c4d586071a59129644d86b70a26017a251ce8d15ad11ce51e8a411faa28ea027c8f1009d0e3e8918a19299e5064308404f91c637bc239838f1076128c80c900b1aee2054409888d009e18bc971823b094a41cc2139405229e455c5d544a5902a223495790c71bce180c3a0404f911a286430792bf24161294005804f1cc6099c9e444a3871e20ec40a881308e6238c44684a310ae00440a193ad14321864213862f00f213e242bc8e308e60e3c40988151076128c6f7895f10ae254c4d248578026075c42b8bb092a7254c96e8def2836539ca7a8749214640124afc8e3071e20ec2398813102a128c4c6895f1b2526366f7861b131a26965828ae1157e2c4c58686f525692636804895292bf204c9e192fd10ae226a4a9cadf16062c645888abd16fe2c2a251c88d0946109c98987730d8b4b8c90544a3a7f24bec95792f5094618046ac813b1ff636ac7b346019bde257c4da89a5135a258400a8953137226c44c686f50f2a12042b1936f0d8a3a42251c4f522464b8c6f39206871f11cc4718def071e402c25190190c0235de96e913b13f32594a0d4601a0162234300881b0aee15e4a60824313f241cc213874323d2) (ReplayFast.packedGroup 6 0x1af27dbc4171f6d41de442898d20ed50a6442841902823f9aa0cce5325b150165308c6714f54fe65888a5d074a2a3a961d2c315154fd641e8705250d4f76585868b15f14f2652e86f914ad4f1652d8a5d1ce629829e1cb2126f94ea62e18850a6e31d5c9b853a5a3323ce288cc84122314e5e891860f0c2613b409a8e7528714e2e3a28fc6a70f2c0c5978b10a6cf2fbc35b52cda59a29ca9b1caa1160644b45454daf9b5e210485a534d869a0ca29a4c6f318cd4d0e37986f71571328653c900119414cb615581d9045d4ca60ea86b8a60f1bbc37b8ab2a5531bcc95452fd97ea017c45282670d714bee58e92d8a5ab0aac11782690ff14b461b190d6a59b353455052c394b20e9458152b5965e2bf2954c6ff156944ee1a088508cc3198441e888500f212747b4903b22754a1e4b18db90d6e500c252527da4222142764c6ff15653a6e37d8af69ca72c4437c8af88d5f2aa48008a7a84431abc11049b9969600324b0ce9b107a258476481f10f8e394a4b0cf9d12c226e44cc85cb24f94976442925d0c1d49f696c8f38a4bb20f44b14d998336366292dcb0915ee1d3458a520b964221428fac1f51e3547ae24784d4a3d34ff427c914500b644f28f2c1f50dc545be22786dea29f127c36f4f698f8e3da28a6c2cd175144ee89d9140a29707dc928513b9d363e24a5651198836232a863c6f51a75430ea4f90ef28bd428e44b93e128f5413e1648ba8a0571f0485b501791121efc0894f61906e3d82807c5dd24f940360fb8359201744046fd49bf906e257c2498551137d40265258a7f14ca25a4517500592c6113c4c24fff906e1c440fb8359233e36b475e86e5174a113c6fd832510324ff433888629ffb19c48384fe38f821d0a764c0130016127c3e48ec893cf0d9c4f34f0f882e43e275dc8d7009d38c603a806f05a626aa64acc950015013e478804e99ef2aa41f68a7a809f23b40274c2b8a7614fc36f404f91c6013a303cb1315f61bec55f404f9856086c446809f106e33dc40d85770ae2181c0278e3100ea06341cd8d5903761f448074e31906e002c11e839b1cce0a3c387849f1d9133de446809f19ee013e04f8711009d382e44b8757265926ae9e2839a809f027c615821b106e194c4c28e671c1626ac44687c104821d0c02784f5006d382e329910f001236b24d5c09f0436194c41b8c2b25aa12144d54da9850609fc3704d4195f642e455f4d31850a0a2437049ab843619346f992dd0c7e027c41b867110c60dbc23a89aa9857086c04f88370a7614fc38886de843723b410d45ffa5524b8a10dc09f0e2217fc04f821b106e2d8e0f8895e93f327e456549a5893a3ba22ffc8f1013e223410d93610bfe238c41b89a50e061e0c1108b4b209e20724d2c8e3013e223410d93611a6217fc03b883712be258c30786190c5e4b8c0a18e5b00e62d8c24c84550dbe14cc41b861b25ba07dc07b8c2b134a26fc23c81db1a811c5638a8d04937f179c26e821110c526c635582e1101d17fe4468f9f09e61efc26993612715086e47688f1013e1c446d4809f106e15c44df80130bfe2e6424f85e710c6238c1b282d103e2467c3e882831d9636dc10d89b09b533f8c4dfc09f0e2226fa5b1d2751dd126fe2ff888d013e20dc75e8b991a6226fc93a80371b521124227863325c6134430c80c300ea399c44d88f111c64c3404f883725c608cc30d888d1d7a34c496e8b6307260b2c9498c2b11262692615c36f272d2d8e04f883700ea223478c881c92a73c3c57d45ff813e1c4404f88e318562d8c12182d1111a20dc71885711cce104c2018141073217fc3c789531d76512486d4953813e20dc733818103120f94009800f1ffa37cc705895313493ff63f8809e92a713fc4a945ff84860b44446883716c6399c0a08399030215c40098bad0dbe1b848f485ff093e06d435d85e71ff312ec3434b63a6fe2d8a718cfe31857027c38888e3013e20dc75e838f0d8a38c44468e6725f630ac6d6877309ea00343e08baa9c63027c41b8ebd111a38c4a5d806e937f22340a189bf1431369602d8da49f3f13cc7cf4fe385a222345d4809e9f3f1efc5d64f898a7214d46784f83846e0e624dfd119137d3af62bb85791b59399e4c28c3b174a1b8270cccfd22dd36de14787d09b5b00d401b86e49b5322343078613028226142278036969712645a54d31858a2ea267bc2d117513236006800b29c1314603c80770aee3a6c3074c2ba5f64dfc4ce800d169b002c01b8b4c97331b9436f828d0fa12e5e41b871103ea1b925b1ced10f82002a5a6d2871fc527e63c98ac8930b1b9487786de8fe31c4441b849f12d61fc24b2c48f08d60a5a4b1c5390a6a1b7a4afc6e10a7a1b92462c46f23d91fc624f80350dc9027e46b809e8d0b121434246b198562ad2342d13912bd1a06340932c890b0d6489a438f80ba18bc905424f807e0dbc980409f91e223b401c864d013e223441c85711dd2093c24694bb1a6200da16ac2d1111a32341c9839b04c647d2127c0390c9a027c471824f0ae23ba423d888d0bba20e4a31861b071e4b74986889327422c649a882d4871f00e4326809f111a15c4774808910721774a3192e31732238c127847b12c64c7480c87430f1e0b541c78b05157e452c57d438fa63a386216acabd1606452c57c424f911a15c43268ee90bba20e4698824f29a2))) (q (q (ReplayFast.packedGroup 6 0x236c46f88d1159e2c447878b030de6531441f8ec313a644945c28beb207a4b9652291dd8baa4b625c2c8850ca22e14853c9750a7214f485394349e1f236c4688b11159e19448ee85711e1d477646888db159e237c56f951123ba23045678b8f283254a48de8a451f4a29828eecacf15be2e3ca889419107a549a8a0cd25159d43e656c940715f941deaa68aca92df3e94520409d91b6237c468809d16122c545878aa70e92482c468809d162a236c5878b0911be25ba761c83f0ae219444428613228a47724b7d0771ce60b1414f409d813a15c446f88db00ea1944442896f207a106c88c90f9051a42f4761951b22824b945658a4125da552a972c6510ae220fc8df85b69d8725bc04e903d11be236c76192e195962a948f4cd1314813b0e46d88d112de1944442841b21f244641468d2906620b2c8f490771d8547a69c68b1092df027446888df11b625bc97091e926c64b9491f5363804220fc5478aa514ee0aec19d8cd91a9a031c2e18c1ea5cb00843a493630de634ec8df847b25c95346a858a6aa3d320fc2b8807500f21944442824d23d2307c2e185df24f94b8653d8aa916220cec970938d966e2c0a970cacf0ae21944787cb512a7525be46f88db0ca22214787896f160e48fe7328ec3966e2bf24b7c8db0ca222147878075013a105c9d682d508f631cc3c7883f0ae225bc57f86911c3e4d0c6d38acb107e15c4328888514ba3e9452085df29a1387e01086c692df19444428075013a105c9d682d508f6008491f88db11be234432888851e1e2e144b782c520ed2e1653d8b0315522e1458842d5907e15c43288a291c3e16da04ec8df11b64b8497782d51d8602749c680d514bd4e360559386a0a72a8c8298afca70f2b2c56d9221954a4e8c52e40ab81561bcc7ee40ab958e02ac56b409d910a194488c828d0836210403a807901393b0e442865105aa4464144841b10820b2c93b839a85ab234446f88db05aa2c2458a8b0f154e1d24761920ba25a2a42761d2e105aa2c2446d8b0f11a22c54566907716021a4443482b119e50b5697088d111be236c16a898d931a55442e39387259a2cfc5338a651d8644b259fc5c7167d0b5697088df11b60b544c6cadb153629b45c28ad685ab0b5445d888525c2237c46d95510b8e26349058da72636075c9c6498d8b8e4bea16ad2e111be236c16a8b1d131a3ede54d917b14d9263697088db05aa2c7446f8db52aa10b5620b88850ca2232c40a881311a24eb446d82d5050a0e4c4c693d31bce09ac3c485130c1d2636328888526123edc6a242d5882e221432888cb102a23449d688df00f248847db8d4525c601c44c681d705a93ede1338fb6a0ef19446538e730c360e7483b5221882e221432888cb102a01d403c923900e235147db8233244155465358a992a172c9c8bd52e191a2237c46d807500f21944442883d1e1e1f2487c91190516542c8fc930d25c25544aaa85c715b62a6c56a955314d955565358a9915962b14aa9c6f922f555469aa94192a9f4d2c917d22f07462a7c72a8aa4a45f2a2472a8a8ea02f48544428e41083a13cc66b922f202d46de227849e8efb1df43fc466180ee15c424e866109ca46daaa6ca412a973e9452e55498e021b7aaa3ca6b158e2a64a8e8ac497d733b45f58c72a0c307c4830554581c649e282cc0e320b1513e2b88885031206148a28a28991b002464650c989e6204c2698743289e003c1224f3d9ef23cf486455439a9a29ea3ddc7bb25d5550641e92150f7a468c8fc4e41908248543de841d1c810446442883d242a1ef420c8e4109e63e7c26981109bcb37940da8200aa7f29b419b8a52aa7b29dc19b8a5caa7753a455e5539873a355aa9bc0b91cdd14be420841d0a5e0024a1d5535883a4d32a99c84115423cd4689841d269a28f2a98c88527e61aec0eb936094030b0c500552f910a050420c8394aa5b2a8c6a68a7484b7096c123552b83ba0d8c17d4c079f22301c3ef87dd02aa27ca9bac41d261614bc9ba534d85864d32a94c83d166a07dca9388d316bd549e0fb8f1aa69b03849a65099805e00ac84c89c8aa4b0f9c6b15523aa0e29daa8ad51515e9548674d8b0f1d932bd437e8ab89d373b2474d8abaaa3f2aec2328af6a38300448e0551d8dde45eaa8dc079110a47a40fc8070aa332a64a8bd17b14d5545682a8ab89d931be476451c1891a4702a89c03f266d544653d95071551543e19d8a9eaa1b2ecc0ed805e815705146e7409d858602ac1978579013902ae161832701560cba1d0d2f113e624241d0842eaa1700448a086e8aa1329dc72a8a70a28315dc227914097b32f644a755078676373aa82c3371b9d540e6a48a9e9b6700ac6d955018e2240aa992c76f264a374aa7fd12d150553f6a748ab4a9f74c1c55a94f78dfa2bc2a7ac851159953be6da8acaa9c71c4c8f254e19b9e2b3aa6ad343156a1bfc57f54cf80ea01e441e8e67242953363f7827d0e7932865488ca1154d530e0f7832ea977338c52b51e183ee47828a2d1450c3152b64b98a3aa90b091c7ef5481807e08a20fcc841083607e4166832ea8e70d5c01f94dca8e300fc7f7546995f2311c581545f910a21047ab544f80ee13cc8a0437186e2089aa26cb291642297a902c71f24094606a3991811455512e16482fca28b14d4227914493a7274c0c288caa8730da42d9543783ae) (ReplayFast.packedGroup 6 0xafe6e78ada8223027432881110ae22d4415f83b194d653a453442bf91b6237c05586510ae22d4415f896115310afe328857116a20ec415d82be87630cec3de883d00420ec46e3917b03c61bac37043b18ca215c45a882bf9ab63532088c09d11be19440888a6d14ce29ac46f8dcf1b6a53a437586f9299e372a088c09d11be236c055865102222a6c54c89590662484415f8db485ab1c1c7e342bfa42a20f437586ff299e399c54b9143030217a42d941118676194490a83e50f7a20f401081112a0e2a148bd86eb180a309a088c33b0ca248541f28021150655546b195408157194435981110cce466400680091e6a00543799476813b24dc0558b0911b6237c4688b0f154e2c543a4809d057e1f3c90542bf813a3b0c0558b0911b62c3c46f893700ee19445f5814305aa166423d849116024a7c8638aba813b02ac15f8a79108202ac4688b151612236c587874911be2a9c49b8077013a256c653912d14be186c548834b2386503c7ce42bf8156267c50f8acd161224dc46d8b0f11be2a9c4688b1515ba263458092ef14220acc52f82bb15220af415f82b110d201dc4f0809d194e39cc3ae84610c360e741d891c3120e3e7447b81cf090634ec3758b3f1639284634885631cfd263641e8937131a2d8c49b86510156234458a88db161e2c249b08da324b9263637580ab159a2c244688b1511b62c3c3a487070e262bdca8f8ea0926f02ac58488d1162a236c587874911be2a9c90580ab1612234458a88db161e02747878f3890bb18cc97181db17651986565952315b517fea038aa0827f373c8ff40ab813a194444288db11be02ac2b8883f1d8617fc583885d126e2a8c41f85710ca22d44330933f191a3534a278183027e29d451489cf24e9217646d8b071d8620fc2b888df0ca2050c0a08c8d0b321f3c91f45ff815602742ff885c926f274c64691bf126d2586a748a9690bb3b0c41f857111be236c328888510ba00ec4e98c8d19da2fac639903d126e176c33c8041286a14d45148317063e494249bc83f0ca222145a28ecc90bb3b0c41f857111be19443308c8d289e060c09f8c1f1452170c2ef9275139e49f22ffc0ab1d8620fc2b888df11b62e1404e8651110a050c0a08c8d0f9e0b5429a94350c3634b405588850ca220fc04e85711d86050464681430f9e0b5429a94350c36125c01b8b8510d2236c2ff8cab1d3a29723e7c651110a429a2ffc88505aa14d46d194348b33221424e8fcf082a0b52055c8db170a17fc0558ac9160e2b642e392b511b622449aa8ac911be2a8c6e8934b0b8e353453a85992a52483a2cccdcf159102ae2ff88df11b62e140558a85236a2a6a055c8df11b602ac5528a990b8e46e404e8b850bfe02ac2cc88df1532171c3e789371e0a2e1446d88df154a1d2453f885d1ce618dc30d8e4d245d24de198841d237a29341a181f7251a28c23e7c83d0662236c46f8aa511224d5432888851642553c3839287198a3af449b8ca68b33237c6e78a9881572e1444885ff26aa236c32880ab151e0e8c2cc8341068a0cec52e8a4114ee1f3c01d934b05864b4452047cfaa524d2a2ccc8db1b9e2b2a055c5ff11be2e14010809d0e921f3c4b083451b5e3da4055889111be236c4c686510076221421d912d10ba28bc2cc861b0aa217a401f8c51140228427b4c5c70f9e237c46d8651110a20f47b48749225a39cc5179529245d25865c285ff12c1393603b8651110a20f47b493f30586517c9b081d71f121eea6d7c74929fd1f3e3a4888512c20cc46d788df11b6224401087cf131a02ac6198841058649ba6d7c33b068a0d0441e912d1b5d372e19d8331216a2c849088a6914e2067401f85e91ae23314091812508d6380a6d7d1a9149628bca9a8a6492c31d2442885c729fd17fe46d89610bfe2b2487c8b068ebb1d7483645ff92c217fc46f88db170a36bc6e58ad715362b6c59b8331067644945364dcb91be236c2e38ac71596554420a8b37066239326d7c96111be236c6d78dcaa3732cbc5504daf8bfe236c4428daf10a20cc41a0833b14ba29dc420940f26c2369a6d7cb850bfe25844288331067636bc892c4151c9b34a44428651275a329c739861b073a38dc7ce4daf965e29ca59fd2bd28063f1a4b0c5ff013a19443e3897512c21f1c41e807711be236c59f8ac114da2a6c56d85d106762abc8f88b3315a92cfe3e3883d00ee237c46d85c70b962b2c54c8a6b155a0cec8f88b33158925862ff87c70ca225d446f952d170a17fc32887c712ea237c46d89610c36214459f8d2d994e2a9259fc33b194e29da4b0c6510bfe1f1c4ba88df10a22c8404e807723863e7416887c7110a194441e88cb16c607c40e786eb0e2607044b0838d25d517fe46f88db013a194444285ff0f9e2cfc20c81411a5a232a59fc4b524ae36bc59f8f348bff237c46d8b85013a19444428e4d0832050489285c31662464c0ce91b925c617fca148619058a2c849c653f59592171c56c538d91224e345608adb0ba22ccc55793f515a94e3644885c70b962b2c5568b3327ea2b12892c09d1c9a221420c8141224a0b2c1cd89ab037634a41988850a24b2e1446f809d1c9a54b446d91251a9a3c3c53b512591be236c5528f0f828219444428e73194e0e7430d952f1036184a726c8df096a495c6d795071e0934b669688131c992e1604e8651110a)) (q (ReplayFast.packedGroup 6 0x12342b981a909ae11a490f805f03b23dcc9de820089f70da405e81a11d0d06a699c84550a1a14b427d410981ba038c06f85e906d200fc0d48321091a135c2ab8108879f2c3c5808b73161104262f4836902123a1c0d0896082130da405e810916890c86a558033039e254489c849109ae153490f82fa8353037407180e501be036c2f48369007e06a408481a1064244e44b084690066073c4a8432180f20c84009846904023dcc02f4321a956476a0d4c0dd01ee1c7c99780e30bd20da401f8e87017a2d142348e03039e254489c86551439037601f83690bd203dc0d480dd10da02f408483210e4e1c9438f86eb01b62e7a190c3cf131a3bf470181d90432017c2238469064249c42458e34835317a41b4803f0352069c87d4069807601a20d4c0f70e4e1c7c39286eb01b617a41b4803f0312066c74380bd168a01740d484c3170a37745cfc8df14512e160c58686835306245a28b851c0611a40d44b8583122d140c5871f002628725b8c5650ac62b4a50ec55709ae323c343498d839e0b1c1e792bc81ef036c2f48369007e03dc03b80e301c2365c4c68013223d26362f4836901ee066c74380bd01c6036c070803f00ee3fbc99981d90aae017a07bc5e906d203dc0d38e8681ef036c2f48369007e02e405e810912b2380c4c684db0916123489c80f7054a536a4acc013039e331463e800b12b21244889498d9c0611a490f805f0552287206dc5e906d200fc3898b3f01b644e4249898d09ba02e42998c43188203da06dc71306d200fc83185e901b606240cd806f1d0e123c05e84dd09b614545a2d21f098e017a59fc1f5054a08b2598c2030dc92c7e57c8b111caa2c52514c95b170e36d49a24a1d942208b4223831f0401284603c8075054a08b461d8446931b0da401f8e8709ba136c0d0851512c3487c91e805e92b7128c5704959806603dc46cc1cf03de08aa44ed2d9162922166da8ada90db0da40d38cb290d320646fd87bb83ee4402359c7050d6d199e57d8b1315de238c58c91b10ca3187c6a445ff8b76038c646459989a641c404f44d386ca298c568835914fa0acc1b78a4706d62aac471905f163112d641b870312be47e20dec1bd1032205440d895f0dc21f043988f4f0015120e5b8926082232a6c2e38a988157373c53640a395a24d9457d409daa3e2b3201dc8d7013a02ac01d84b511a22a4458a88df09a62a9a01dc0ab0ca2236c46f88d1161e2a9c58a86b3152221b41d180a3102a20f441f88411b7e00ec06a8a5f1942435c7d040a3815623443598a91162a237c46d809d0ca222140518b9f0222120c33388c100763ce406a8a5f269a47ec2ff8d7f0b3117fe9778b0f15ee2c749b840a381561acc54888df154e027453c82bb0f763ce4434929f014617fc06380e319b209c619c8a42814702ac46886b3162a237c434865100761eec79c8a9114f22a9c566809d110a2b7406a8a5f0146232c8d1900320023284521889d0c2609c440d81cf05f634340b292ce913b234458a88df2939028e0518d7f1f8d028e580886d01462bda434c7bb0d66237c04e8651110a4854801914310d215c446c8c1e90d302ac3598a9111be2a9c53c809d07ce1ef43dd8651242a400c8d18f3915ba4ab48008a4310d21b840f181f1215e3af46088a5f05924c42434c0ab013a23443598651242a468c58a8a9110da236c58787130e0e127c57b8d491792186c0f882708f7702ac46886b31522237c5538b15013a1f143288885119624a498946b38156027435993a4883f077c35c40ab813a236c46f88d1015612d420f8a8f1622134c552441f813a02ac27984b5110a194403c87c32192107c32888850ae2227220fc09d11a202ac46f88db0f76107c43444d3a25a1d1458f441f8de612d4328803b00f201dc44287c3219241ec20f91a30876008459791bf1fba2cc42698477126e43349da49378aa23132434c09d0156236c46f88d10f762b5c56385c7013a02ac25a86510076237c03c8077110a1f0c864907b083e236c6e7814509a64bea3ddc079096a01dc44286510f86432483d841f2a4e405a269c4b50ca2221403c87c3219241ec8d193d509e601dc6af8b1f09a654c42bc86b525c61eea25ac4f30f8619444428bad26c21b1430c94931c5d02ae46f88db013a194444280ab1082120c33384b515b62b2c5529375109e373c1a0834514ba4d34520484f801a34fa25ac09d0156199c328811111be12d42d94667910a19442418111108215c42ff80ed191912d604e80ab11be12d433347cfa272385c5ec44b5896a2214328848310822cdc1a08345280e495c5299535146d12d644286510906210425a841d166e0d041a28a51269a28d2333c8850ca2120c0888ac715ae373ca9981448b33357c2bb8579109e1ae2241c7c52231044690a841b1c8102ae46f88db013a02ac088848311b6237c0558651007622142cc85710bfe4ff427a86670f9e29ca333c8850ca2236c46f80ab007616642b885ff27fa13d43338aa10f9f1bccaa291390f8a31cc61d8281166e0cc45909211045a089c06f81cf0061199e46d88df0b3217fc06380210676287446d88df01560cec59b8a8a8bff20fc3288c1f1452176c33c9123094116662cc8a6d14e6501c53545998b3216ce54d85ff15311666a68833b027d044604e88db11be02ac0888483959629dc552833b26c6) (q (ReplayFast.packedGroup 6 0x398441682b1290d327640a8e8511ae2aac533882d29e628c419882b1193a2a6c06794871cc32aac518804f153a00942e48a98993b205440d8ee90b7a196464e4e17805600b418789b684f722ac13d88ae97bb19640774bc194fa29b46f98e5c977f107400a49bb8c8226ea5b5c079084d2d0641488b1168222ba5a6c8390ae616ea5a0c8710f2a2ba2459c07300e201bc00448b191661fec45849e79dca114437249b5a3fa1cf24b6ce611589253e3138753194524fe12c82288f9f0f146bd43558aba1c9426e40318e1a25b200ac0091e720d543e74009801600240069035112200544a788d711e223b4006800b001200c41b2949f0e3a1c44a604015927e42d416b800b001200340189139002a42c41b785eb2601005646b923311e23c141f680151b16495a49fc8d711e20d6449f49ad90e239fa00ac5dd002900de31f8d5c802b002c0068009006e44e42dc8657002a23c47824015801a20e4004800b1d6e15c4496923310e223b400a8b6b006e44e42dc863f136a26b48b4905c936b002c004800d11da0054919883916d600dc89c85b90c7e43fa49fc00d0016002441d943b0596406a25cc333010d0d5612785c3001600340048031227226d41aa92570b8a172425c90b1169a048c5a081a71782279c782893f21692d360058009001a093c4da835524ae17241b790b0927f027c496884f11ae48ca427c64120250d56127835511da213a1aac93f001a170c004800b049e20e475b8571125a479c31f8f4d16d621c45a68f0506aa459c85a4b4d801a170c004800b049e20e475b8571125a479c7a68871103618fc5a684b90ba642c4a288bcb21692d3600685c30012002c12788391d6e15c449691e71e9a21c45b5863f1c2e2efc8b18f34927f00342e180090016093c41c8eb70ae224b440d91e72272385c19590b511e23d34782882d16d621c461e424f8b86003400580091e72008449f8015049e204c5a691e70ae218fc4968f4d16d63ab24ccc3311665093e79c8999049e4df25a6cf3900164efa4ccc5c300160034004803722722664782833b135a509c82d49998b86002c0068009006e00c489c8b4d284e42d419e8998969b170c006800b001200c489c92570b9e266664590b0927f3ce4005800d001224fc4da85d10e4a12e249fcf3900160034004893f097217444da493f8b86002c0068009006e2d32127c5c300160034004803700621bac4cc8f35049e3ce437b86f317b9093e4cc8f350dd6170c005800d001200dc018913911da005437686f5127e12e426e8f6f294226d412790b10b92495c33991e6969b00c47f84999801600340048fd1133220dc375800d00122d327e8c0091c2e002c00680370dd6416c42186e497bb213c7f884b88f9f003400580090062385c42892d906621bac5ee8f050f9e0d0479a894f0dde08ac0ee893e97bb4b643758331001a002c00480311c2e3f4479a8b2f17ba213a7e8c6eb066200340058009006244e470b8827045600548229031129e0cdc2df89ac8f9f0034005800910a235341a089ad108a1f3a7e7c059047643627d0c77323110e5e2ed84950b710e461cb8819072125664e389670449037e2f1803f06c6038c06f8959006d3e7616190d69f07038c06f8c9500653dce42185b1031626127b4d1b11a913c7e78b8f2901c6482278ecb35093607dc383884312be549c85e8dad059a273c8cd94be9e1f20541ae90d69dfb204440a93929d9f20ec4bf4ecd90760d647424ec386f243f2757c86b14fa00ec5374ead90e222aa73fc641258137b61028dec9c9b220c39d4e4183760b142138e3707360f0c0a34e359d762bba717cef90f56222c8d2873a9c573bac54c4e1ba3c644e26f2d16f12c6453a6e5c5771d7a07f47724dc78aee15e46d681f11dc936fe66c8c5e9b5f3c7c01d8b709b4729147b68ade9ac70e641c9818520e532ce1f283931abd2dc66598b711581357e78e8eaf288934fe7678a7a9a5b3ab458c4ceda11e162c66dcabd08ca2be266cca6f07da2a72659cb711c353286554861f1531309e7578c26991b20b41f6831098e720b45cf4c518cb217742dd4c4d905a22b2608c72317ad30165278d1115012fae688947b11292f667f3913307292e7e6fb944511592e161f68cca96e721bc4388ae696df0b447c14a1da8b2017a4d3d1b11125181e57d8ad10c0e415458b43eb8eb20faa333c6fd25b1181e47686670952028c5688afb144e27a44d38b130c0e238c58c8cdb0eae1a9435688090d1e1a340e38b6f0b1526363a28b808ccf23b456885c30b32199a4a8c811002606d4772486d83ee2f122a6c81b0ae64c2417d44fb8caa48da21cc39d1aa11036388900c864312f423841a992c613e2084cc43166a10245d240f79036115206dc5e901b503761b4803f1bca08b206dce2b11d604240d480dd01c6037c06d80f70e4e01a42f484fb028e03941b4803f0642103421c82a5051608947b981cf00be00cc23484eb264d10e689c842909220ee4162888b073208ec121805f006611a471a440d81c6039406f83690ae600cc0e789511fa210a2190c40d22721244334852d0c1615cc21c9201006506a608485e901ee036c06e871f01c6037c3928369007e1e0c0d480330642073c99c932f07ba254489c88df0f964302296c6691ae506a62f484fb01ba039406d80f70e4e01a438f803f0026) (ReplayFast.packedGroup 6 0x15d42b9806f10861c4c59d489d85e61c4c44e494d8eae455244ec5c309e247ec3b6c843284616f40c586d28db31c14369cc2b130919f638390d68b53206c85244f1a3f61254179cfb914862b342e98aba843f335c571420f8a26469433e4117822e2b349d894351581045e08b93b10ba250d4557411795761714a1a8adc81ef366c44a403586ba16a405c803500de0b1c9004035806a16a405c80db11d63b4c7fd945506ba004c24d84510932113c03880f704d20bcc3c693691706145c08b820f102220dc3a1907b043e3d3ca1882411371087e8d8821f0b86417210fc1a70d0e111c74a82170245083e40e88651112083c388821f20ba170c0d38c8b0d0e062c87d420fa0561b8400a82070406366494d85c311e2417208bc72f0db2207207bc035093201c42278451093616a44758ed31ff6036c1ae90b101ee1e3c39787bd0f821b4c36d8df3002a08ac113819b022e0aa45eb878d26d2145c7a7894d2362405a07bc35d216200d42d480f70dc20bec2278499002623ac1ae8819058a1d0c4ed8ec120f61db4152908c81ef00d4227801303ea33a41628ec0806b16a405c80db11d63b4c7fd945506ba083c3df901321621ba40f8803509e203dc17d420f8b5202e406d88eb1da63feca2a835d1662404c85886df0dd21bac38881f503e2085401a820f002a4a6c14b840f0b8622748d892d9203d42c640a82faa02709a40e790a70f1a01bc409851308a92cc603885a90172036c4758ed31ff651541ae878f0e5e1cc43de87c1002a2cc4409881508aa0bec0e7806e96630d7459882fb103603dc9fb4b31833602e406d835d039e0bcc037881d236615cc6f98b31088e0f948094b3184322cc2833c4030725406e3df89618f8200522d4c1a706ba23ac76989610a260c0c7fd91c726d210dc06d945520360a9410c8203042e1b84372895f023604943de80152912170c2d4906723624176858905ca0370d74a25901aa16301cc80f50a78dbe0824374501f961e2bdc7ee8d48a0370d7422391cf203e036c80d82fca0f7469c143906d8806005282ecb15171e506280dc06f07ca0b1416194af01ee469c93a87430f1e1ef48d88df3202723c44569012a02f22ac809cb13162e400e5688f4da9d22afa769c05b00b20f3405e92410f19083e0fa820f1b320052764d2751322309c61d4ebd8dc2257c3e84e9b8af215dc0374e2f867a29026e0cea51155335e37c8ae8984f06346e049a7a1a24d7c428407380e64b623f6c793161d1e0e38682ad044d01c64229271237901be037807080e73a6c764407180e601c400a476d8e0e1c343c1835d0dae1b4c11282a521651b7658b8aeb14f22a4456e86411ab919f639886de8a1b0614223420b8a1a1cea018c70d0f562c5c018820b0ed6156c3fc420b962e239c0188ff114fa23cc555833b16321c34010820b21023ecc0f8867d0e8a1db44d380211fe229f44798aab06761c347d98031210207c433e8e750fda1eac36f86dd1912497c55f8c8315c11b760cc81f110a2170c3438f950dba2b82341c889026a185a33ec8f30f561fe433e86730aaa00546138ebd0d05309e7d981e314fa38bc3fbcc2715291a0e44493968417210c5708b171fe229f44798aab067640c2018cff114fa23cc555833b11ce1c343fb87ef05560a9c01886750d06082c02f8199034600545238c711a962b82105cff114fa2aac19d8cd7054e0a4c7f8870d0f563ecc36f81f1041a406c39d850f09d6258c26f8015093e05fc93485ba80630a9c155870d0f5600c402f820b002a139c39d8f4d0e7e2044801420b8f563fc453e8aab06761c3410586e119af210c81a46dd8b8e2b42105c07705561eac018805f054e0a4c7f88a7d15560cec38681f1041a406c39d85110a1e13ac10586df10a2170c34384df1f2a127a105ca7d15560cec42186dd15c213646418abe80630aac7f88a7d15560cec58c870d0f56016c66b8ed311161cf439d82430062082c10190171df2204c86e91a114c62bbc8d8905a80631c343d580310dc2204c8094ed385262aac7f88ed314f9335e1498ff114fa2aac19d8b191da60a9c00a8cd723622bbc02d8b1915561eac445873b234a00c4105820321ba298c82dcad1208b187c6555035a0622b824d3c61b25c6269a818cdcf15a1406e5558a7d10fa222c58c8ed39da62a5280bc6dd234a3af4809d1a12349400e7908fb2a003069c2f494389fe321140fb870d1f653f76566861f15d53f463db87b5002934563208aec97ef2fdc27988890cbe15c4307815f0f7e335c4ed8d1516c24da27b1c4931d7d3d364458ec49e732c548a88b169e6b2b1437c8aca86e352041b84f05869a05ca75bcc2b1ee50d562f4803f06a93ab605e83de81bf123406f4e7f883610748f080149b5b0d8c01f871f03ba4b4466293370d762054164846b1b59009e42195271e3a07dc59a8ba503120cac24d80269cc3220c01d8e610e7a1cec8d3805d23493986441803b0ee21dcc8d291a70e853276766883b06b21c744348b352a4e40343c7881b059e0b347b192750892113c54d889b1056327472e8a9c993b4b8c9c848b3902a1c7474283311d9a299c158881b11ae238c64e8aab1552219c7308a9b1166357c81b48b391c62aa446b8aab05a60b4402788b3153a112454c86b70e8a4552730c8151d0a235c5558ecd29e628c41988a67019e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xec466806f16c607c437087d1050636dc03a809f00de07c438888370fe217745e28c1f008203bc1ac822c8fe3027c388883700de07c4370878f16c600ec02787f101e223c42f389cf0b321ca66af8df311590b261648365013e432c41b871111da00ec02788e30ce2179c33c88f10bba01046e3906300de0f64308860f10321ca21ecc03b09d20f62164c365013e432c41b871111da00ec02788e300220b2433885e70cf223c42ee87290c22258c24f8b98a2df179c0204e8b9d162a926a0cad1161a350458950cb906e432a8a3c35920e13a2e5898a8f15b629047b68a7687b30f648b781a89b33126c36f43d98a721f44745807520090be60b2826705f20f62466c8cd00763aec43b48cd9b322334759ceb325662c2a6cccb73161a21d457746078c0e298a4b5c8f111c636642b888ed12d629728a1c8d71625417e00a80e30b714086056905d103620e41ad8c7a9b33366436080ad0fae40842b9905d103620e42d5836f18f6238c46b9018a043238c6cc857120ba15cc3eb86c10b56235c8d891650c0e20c43eb86c1296a2ef26ccc0ad0bca03e42b8857320ba1644a6b85ab22860dbc5788a5915fe235c47888e3202646c45aa8aa099f7235c582496b95d22a945658b1111ae187c6578b128e4741744b585a320e116ae38e9266815b23c405641cd9e462a52058c39b23a60e4a056c5dd107207342d58659016223b447186d310c615cc82e926706b202b2058c1cd0caa196400a85ad20ba206c41c87110e3a1c8c0f68cfb016131ce2b8857520ba4ab48ea8d5923a6391a0e6cc73039a4af438e87230163238c056c8d7170e459405880ad163102c680c909d0ae246c40584c7391ae4af40e685dd0ae215cc82e883911da238c43191b10662499c2699019016302c45de83ed10bd2ef69878aa890bf4c7482e881b102e506c45682430f1e42345b58e0481632e1c083916523623f4c15780b1256a225a157ce011605073695e85dd11ae15c42ba905d1036205c41c91470e2223b44718863066207c48cf84d30f1e07346db87d11a6236640e18c7307262ef20e6d05d257a20e42ee871110c607c48cf878f11ae134c40d8041039a0cc447188ed0aea451c2b89501055e08a40e181b718e6217c5decfd323622ef48108a9298e736949228daa977b370c6398bbd25d6417c52a4c7398e629aa975c61f294d451e03b9146a57b4af4965c81b08194af62ee88d70082417440d88ed11c60d640f78ecd12b207045c381c3257a526c55e52bda2ca2e1c08380b3015a4c3c058833f05dd041e0838a46977b28ac5de8a2ea56b187c52a8c0b150d4ace43a8aec9fa72a645188fd314994ab682e881723fa4232950c7c30f8a0052944c1330735451e24e80ef0b7138f62b98013002220e462485e1091a0d642db85bd031638f284ed09d2596293266ec1f11789270e66e87d100ee270a66eccdd228d49c61438e5f236e3f8a297d30b0a5d3c267848ad0a4df01dc03a87d481cf029c037403381ce00ca906d20d151a21e4573526995ae19045724fa79f4e2b8a7b0c5e10e1e12547b0853f13712f362b88bcca4c31c5ca0546818a3a379c340525d97760b942c54eab95722adc75590749a9f21f46a75163858e458a92bc363285548fe40a85b6a40311ec900523da34648de02088f1205f0d940ee82d5045e09948174d798bba35e2917ced120b940be0ee902ea41721f440e510980264422904c46d00bd48063c78ee2a3cf077416a8bf5114250aa8f0c8e3162105e643e8178a3b7417403651cf858e0b2403751cb817a0d3417e51c3999229aa8dcc0bb00dd46d63c0841ea35312ec950465d8cb619728d1c3670bd630728cdc0c70049466646b85dd15a226b456051898bd63a128b3d16722d320549f7516786ca3b9a8b1c819058a0b248d5844b00dd453e38e93371d0a1aec2678040a2871c44a5151398026114c8d5465d8cba0052899c5dd17370db456041bf911a2e6c67e81bf05a70b4c03751258a76062c00a511f86ae4a2288cc0131dc943fe12186b721663c0486f50fd82ba356274fc013001e4c2436a86b88f5f1ebc3d88014875b46847a742eb9d3e0bac02a82ef05720eb48034e0fa0ba383a87cc18102fe0cba3cbc8370e260d642f388628a471bb43cb85230fb94366344868f03d5430e1b68ada96d701dc5b550c194aa298c8aa8a5088bb23ec22e8908a17b1c941b850b5858a0e62859c817214b1cf429c87409c4f1efc713508d8ae615c483dc73d0e86144c27b485f91160e4c1cc8a19030a3f2c00a86690f86217c2dc85350e8541762ba857300dd407e1a88c0ea03b222c208901ca02f01dc03c842496b72d6c2df5013a0e21f5c34c88f111ae238c55491b116324e844ad8a4516061e5445588ad0c7e0f941f68c791ae93ec655c8abd15663f5455a46078c0e2afa50cc3990726061421344178832105c00a466b8cd60052340c3951742057c02f4459a246286403740b1875e1a02056c09f155634bc57740518aca174c847858700a202c4056845897bf15dc5ef4f739116090c8e543f58f4e0fd45d3493fa4a201d486141cd839a24fca324ec1a5662c5274aca410b9e2b6a6ccc1fb1d961b8266bc49b0ed926e694e8f73284517367d88add1486173455d489d82fe1a1a278d1fb09e20bcc4dc889c9707291c3c98a3e966329042ea8aca9373) (ReplayFast.packedGroup 6 0x2e5c53c421b95a23c2462f41bd95c229b45cb8a84833347d400a40098ee64b8c0df88891ff61dbc00485790272184c04f8837209e207404c88f10cea0f6c0b540098ee64b8c444800900de448c27a910f013e20dc3818d311fc500260cc877325c606fc4448ffb026a027c41b8703037a207430680090f7e48644af41998ee64b8c7fd8319102615c404f8703096a184427987311bca3604771821b0bce06d400586bb03323fe225ac8890ca6193c3028009801247f47f143198ee64b8c44486170c264afc8d087310c9a005404f821b802607ec25a41bf9d76086c18c8ffb027600ec3b9864d25c6194c3278015169a13d4169901d037e2c5c5709383206106fe10d86530c9e3fec09d877325c600545a684f505a61dc40df91f3203a00ec326935706321dbc31f863514c22c5459493a6969b22245a0931b0c2d2d066ac91d5175918d644484f50e6e0b4c612839a84373fec09d86351ee600ec3b7876704361dc48f988f48c6b22247fd813b17be0b4c3b98459168201bc6f381670af2386218ccffb027622243b9877121b618d47b98737063218645ef857900dd0c663b98ffb02761dc486d8f7311120b1467e8e79002a384418c4635a31651aa18cc2c500764d8484a8d830ee23fec86d92f50c6a059c21b831916d52d0622c888d26c213cc30c815f0286017c271806e85a70b4416947fd88d647aa2f6c1a70bd21a1a2f2c0150f7e322227dc5db09f515362f68b1287b317ac4718b410bca027c57483d915722bfc2a68adb1b1a450a2a6c54d0ff92d062a68acb07b22ae42e28adb0ffb23c40dc8a5d11ae1ff245ece4720b9153646b88f11626078437585e518922d0445e85e507b22b2c04f8ae91622312430f86eb154a2fec5a08c6b16260db456d88390ffa29740f0863f0a9a36145fc8a8e8a9b206c2b9905d0a9a12842dc80e3002a4ab40e78eca8a9b41741b3854d169931ae58981e128352d3640d8b4d047206dc12182ff1d5a0bea5a6c81b039e07022a6c07900ee15d482e85731036205c04f9309037639042a69331115a435485992c69683179457f83d9013e2ba45898bfb06da2b6c3fe8a5d01ca34845a0863f1dde2d342dc8e5120ba11ec04484a10a7a06ec6758743160d2d062f28aff013e2d045894bfb8ffa297458981e11596179404f8ae90aca0f6455c8aff07ca539c5fd80c701ca2b6c24086410b411ff65528b130bca027c57487fd15953126588886b235a17b601d8ae887b323c42f68d4107b22ba4182836f18924e7c56d88351626539c1b649f78c3e2b2a3fed083162117962f587f086b7179486542c98e1e3e020f0c021161e207c5898829105620b457f8adb14ee07841ad80e50592206c635905c85930d6c2f28eef16720b2465b8d6c8593179459c849d1dde0634a288ba5059a0b3c76441e1962620b453b882b15b620a457f82c900422c3c40f89f70ffa02b40f087031b0e03b46284d879cce257c615831f1c711ff6589882915fe20b453b882b15b6008458782c3069e2b2c1648ab90ffa17747678c1d0dd6238c57a8b111f6a0e74589882d14ee0b0c565882b15b6207c3fd8d5126962f3457449f7962620ac56d8021161e17744fb8b1310562b6c4148aff05920084587881f219602b40f09423253a1c0c75b49f7962620b453b882915fe00845878d871b523b3c36b89f69b532c4c6d481e180422c3c589882b15b60b24056882d14ee20a40f08afe9b5320b453b882b15b620a478e8afe9b0f2c4c4158adb004217745874d6da4ea16c44e74bf7831a399a164cbf705922c4a6a0cf6f14ed2fde01088d7161d0b260108b0f105220ac4168aff15b629dc387849519de4174164472990721794a79809f0e52013c5fb9501002930160e18fc4972f0fcc62f4b8b9fa21b8a5a5cd890dc103a6388835901d1270e84e8a2d14920cfc53349a5949a0fb453147f186de41c2394c5710bca038c6c3404f809e0f661b7809f0bd641c2164cf6118810786388835910d231248a6804101d33f141e9826103c1013e47682c9013e00ec02788e3119a23c407483d90f2e1ca42f385988e534c343f8872915262b7c5548f6d14f51ca65f589a487b303a447888e3261a0b2401d804f119a0f644d289c316961ca43f8c7f114812d2e54c8ad115063b7c4fc8d6c93872bec54f89531dba39c23f8ca47170628bc51b87f114611ca660284650e5126965268f2f14c6292c52987f19056411a394cff31a222a121ecd30d15f24f745678b11157a336c5c540e991e20f642bc8011001e238c164809f0e2220dc01d804f119a17743268b51183e16644d2900f008203a46e18d5f002a07d46d4907104520cc40f0805d00b213e495d861b294e40dc53d43d9919a00ec027809f0fe2270c0098fff106e1c441ec86df091e35046f988e30e522c2c58894251e591ca601d804f0fe2004c04f83d9138623347ff88370e221b7c2478d41169623c43944b4b8592238c986809f106e1c443f8803b07b2233436f848f1a823cbc5a989bf91e23c321ecc03b013e1fc44e180131ffe37cc0278711106e23343c783d9172e07d46d4848f00823504116836b173d0f6604f88370e220f642bb803b009e443c3e88077169626fc9ed933b0c213ffe04f87110076013c7ff8c4300ee01d43e849c380261c4441b92751b322e5c37281f713851fc604f8711106e)) (q (ReplayFast.packedGroup 6 0x30a0a4c0110291051e0088146801f003c0a4440b801e051a077c00f01dd03c600780f08163195c2058847016214ba46acfb925b114be16181dd03e6447429783288163102c16180b1092240ec0ee8dd88163102c16180b103ba447242dcca1153902c6205804100f201dc16180b1108e0ca46548c4b0b7610540ee82fb1a36235442d8f669a370b0c0ee82fb073a170c01d88d1266224bc23886bf0dd64b644f5caeb159a354458a440b85863c140728d21083a106c65481ef2a6e01ba058c81b108e02c419581ef20b902c6058905d01ca2d9407680e520ba211c512905d0816106c90e89eb145628f4518834111b62cdc52049eb93d63e94526834511b633e6595937c93d7294454c88db068215d65638b37159502c62d2905d01ca2d9467c80ed0ae615d440d8817108e290c5668a5f01622a449828aa708162892058c03b060a10544f580b099f3211c4ef902099ef3e9451e4cb783a20894113871f008132ce0c88686916703dc7fd876f0ece2c4458a8b030de622cc5eecaa917ba4df25cbd1b1172e2c6263fcb4d115931ae2a8849109a930f60eb905c97bb0d1419d8341148a29ec53080bd1cdd2f1e0108bc6927f170c96c48b38ede03dc58a88b316061d9c3b78acf16221bcc97287670ede2b3c58886f32a761dbc7fd81a5127e4df453d83371b5a298249fc5df007e346a459c76f01ee2c543b394c481ef00243b787670e8a15e407b88d71bde22cc5818aed15be2c649e68e5c916723c486091b1164a2d4c54e8ca11945217e567886b158503de38e857900123fec3b787670e8a235c47885dd236235e476684d31166206c82e8bdd01ee090c49f885e97bb4c745818b9794f64f3461e8aa891671c7446b876f0ece23c46bc84d3294620e45ee8e3d172a22cc1574b9585a6360a459c7450ece00242bc871d11ae23c43b791b10bba3b346bc84d3172e4c7441c88b31b06357c5a98b9497bb1c742ee88d70ede1d9c4788d7909a60cc476680092362528c41c85790ee21d145ee86bb038645045cb88b31b062d4c7e948b396a622ca5cbd31d134a2e5a5eec5dd107211c400884491dd22f742de40f7992203da612c3d914812fee4788a9c979b2bbc8868ad0972f3cc44564b959e2222b25a6ccf7163126964d28a48964b2bbc82d8aaa92cb2c441ec8a5d148229dc55294a5159524fe44583e521fa32ca39bced50b6d129e00984a681e72e54079463583ae0702305c64114da0fb454d45e5958e4a4465144bb89762c4a2bcd16927de0b0c1b281dd2312453a2acc8390977430c57444b58f2a2e7a1d6c889108a3d5c7a8806e83f740ac2f240d592be24fa053c847196e2894037400ba5c622241d640098012029c034876f0ece06fc7fd874501aa002c5888b0f151e4dec1988f9d14ee0cec19e8aa51da62902005c00b001200ec05393530ede06fc0cc81fb162a278458b8a91159a2c0456e92c11f1e12d20fdc0d50662002c004803b014e4d4c3b78767037e3fec3a281fb15162b1c5818ad70b8e4b6c8698d11165507ee01d81990be21bcc0fd803b06bf2b4410dcdb515c107ee37992a30de64a5c3a288930f2a1bcc8238f791a2207ec28187dc83f71e54379814b03f631fc7c88db50c5507ee5608a9b14a62cbc76993e481ab002c00480a70ece086c0fd80d523fe2b720fdc559159903563b3876f007606fc00480a7001607ec016821b26a606643b88dcf162a2c5c5488b0101aa1e5452f9047154e0d7c45584b5943e267c01d8b170c92191c4898f3c86bf079c53c81dd25fd086e56582bf161d07ee004803b014e1dbc3b381bf03321dcc3b8874503f62c445878aff151e225489693f904362a92005c77325c622247fd8571286a1934005861309ea04e609c806e84372b2c01d8b1310a2373c60485c316622b6c9a1835f0c9a182a0fdc1fb0076029c582876f160606fc5458009160206643a28895225a4b0c5508c0906ba434a0fdc00903f62cdc56641fb801206fc0fd803b00120c643b7803b037e066400480a726a61e5445680090076029c9a987450ede06fc0cc84b51ff6086c4448b37143e267c4f0814b0eba3de46888ee114be4bb47998adc896b2cdc58a421b83f6086c18ccb37162d086e59b8d6514f107ee59b8a908333456c74c8a9281770cc46a5400b8012029c3b992e3037e222401d8ffb0ede1d9c2b894350c9a4afc8d087370c26002c0ac88f50176066440a81bd83a2519a0ccc5710c9a184c00981991f96177ca3185b70d0e13141b4928a833316ec2e085db094102ee16688471799029e05380bb09e61cdc3988199001606f442191f4837b002c0fd801323f2205467c419981761cc427980a700261dcc8d088130ae207c48fc4117897612f434340bb814e1dcc97181bf111250d405d81170e863c840cc864f21923c6a0ccc013001652348fc4117814e1efc6bf800a817708fc7f140a780121dcc97188891ff6029c0378577224613d488789650c7e185c3e0811702ba056405d80f5908a549a05dc1bf0ee6222427a8fe3234e00eca21827d1c3a34c440a8b2510a1029e3b992e30af24afc4448ffb0272002430b87310ede06fc3b8895702724b8c2bc86130ca6005401d864d0c7e066440a8845037a02ec05392d101e906f68f2847b037a298458a8adf14f6541456741bda6ae06f410d83190b8e3baa18ccb171522) (ReplayFast.packedGroup 6 0x523c0c18146979f2b248aa8ae69753241c1f581c70d59142e5e787a51829117688083268033012c285850308ba006259cc70700d123962ef8b388e130cdc1598c6c88ff1e9423f44b58042413207ec64507e222ba06ac8e31ec2229c54980d501fa299425a870f0e12179c76788f1294d120e1ac802681ab0e2407e8a6511da2a3c38484b5106e23c44718a931a922a2438189ef00820d640fb80d518850eb600483ad09061ae2431ca932146292a166c711201a1e5c4f782cd0586010407440fd9d86218c1c488ed096a03f43818709227d218e07e84b50e062a244768a8f0e12239454987691a9103f647888e315261da407e886311ae35e425a8a95105a0c1441b8b9f0f1e37b46c0486391da2a3c3848d49151103f646b8a8310c628bc54285c927da0c14471876914fe0ce454a8d5f01f9218e25a88371752292c1b385eb10c52ea676188f111221da416b87091922225a384ca83096a1c245d485e7219503f6532882d096a20dc5cf878f01f930162ee90ca975312d438488ed0c36432c1b287110bd619c44718041246e2a4c831861f150e013c4448e9b2246473c5d44915905648ec48a4709871212d45258c050e121c0c5478a8911e229fc5aa8ec2980b292c25a8837180a2a142ee88d711c6335c54a8a930c3e2a1c60f80c711e229fc6378a651abe20b46654c6f896a03048064c059ece31bc2f58e451d8628bc21580410c3e2a1c01d8a952012292c25a8c0519a531be5258389096a20dc4718a930c3e2a1c01d8a95105623c47c089ef1abe31bc7704f81896a20dc98a90089c8b39147b3c8f114fd391625a88370bce238c54983891c8a3d9a7bcc4950ae21934a114f678c3e2a1c01d8a950856292c25a883714ca357c41690af18df078c5a544b5813e2a1c54184b50c3e3b0a25ac09f150e2a0c25a839d1aa23b0a25ac4b51ece0b0ca088c6e9ecf0e244788a7f1496238c6558a929ec3235c54a4f579106207225ac8f111da2a3c1c484b515153b865328a7f1abe42ba25ac8d714ca20c425a8a9498df235c6374e979f0e4f4a6efc0c124152ed62ea885090ef1bfc9be43898ed20e243c3cbb524191da654981990076366a1c4c38911a22a521c4c8eb0ed22194752863111c62a44452838914961e1c54483d126491e1e752863110ca1da447588e3152222941c48a4b258a13b4a1a8a851bbe2a0a1c4ca8314fe3a9416b83411bb6373c1c487868ed323ac3b488e315211da653f8e9711a22a54752876f15121da4547877516c221dc5418ee11496000c68d8f049dc30d046e78d1727b22a1274bc76f1512238c5488a651dc21da45998a8e9bbf36d443bc6f911ce2a3a3c3c8731d4a3a5c3188865258a292c4718a911506229c43b88eb11ce29fc54783410f0e2ccc54447878c624c943c38ddf0c9a3cb62e38a849e0b28bc1a28b329dc30cec4758a7e9dbb07dc4228137065d14ae295827512253b562e889d29d934174690923503e63e52761c8e315253ade0ed8ddc9d5b2ecc1e692569ccf196407183969c9b1be46da49159c8224546f4c3f11bd139063cd83ef115937de1a08b32986b1c1c0848c60976b00ec43b41eb926607aa22ecf270d4e1a940e2845c93d729c437c8a76888b2c3c2228b1710f62c544418b090e9200ec4328fdd112511163758e41161e229c2229521163a27ac56e9357176a29e46218e510f1e51e25dac3f306da2bac4448e6693d731044368c348dbb205c24a85db0ed911165668e4106e62c3c36e8b010dea2aec5da887d11122c547ee8ec113d60d742224bb5961e2c043ca88a726a639045da844506ba0d2c6fb4bb596022c2434888a726a639041b98a5f1fca0ad4432887f176a2baa36ec6eb1c82204436e86df166a30d63c7947e93d721f44448b151fba4fea36ec6eb1c820dcc40c8e4d10fa222458a8fdd0dba435c9fd46dd86e61bac43e8b1511123f74453881906621b7452192d127f51b761b989eb111221f458a8acd0dba3c8c24a849b186a297a4f5c87d162a22244348e51069632444f54e4d914e1bac7208b0f16121e4c726849526ae339453c8e5128f139365878b090f26229c3758e411d5a3934a3f4ead961e2c243c988a71c8251fc36088111032310c71488690a7a3af41ab8db7232e0cba733d075161139365878abb0dea2c04a9086eb1886393478e853d1b6d1cd640c81d103e21ae439a81c09cbb062c9294131806604c40734e5186a221a2726cb0110221bac71486e49c832a44446888b1612220458a8e39961e3f7465344ab895612bc2c34e3190624732164c82d0591386645394608a471a242914def80763b0a04ac03b0129376682e928093a7212c0394187830e274a6e5c2b325ad371e2e892d88e6f15cc39b45ab802616aa6d4c01324cd0fd643983f49b0f20ac03d4599807616626bfc5711b9535b62b88dc6964352545904d4185065332698c573238131ee1668c7a8c6b04f471842c7858e18d268dc2c32395335e2b98cd6995320ac72e479f90621e7a01cc03b0071312e01d926a91bb0b2c80e452f85863c12167c7bd1c9904de46e80c1859a0302037c13700dd04c6098806e827b04f403740eb81d601ba05bc0b700dd02e605c806e8287050c0374099813201ba052c0a500dd026e04d806e812f025c03740c1859e01ba050c0a100dd023e047806e8023004406040c38022))) (q (q (ReplayFast.packedGroup 6 0x3aec012897097070f6445388f11d152de660292c6937f4b1c3c785ae8e1f1c3c3c988e316164b1c41b89bf29e64c340278bce937f17ac387c79311c62c2c96388a70e1e23344fc89bf2196179c91b8953009e352430f8970937f27e43c988a71706238c5858f2f16f2187c5738ebb01aa53649a089be96f3229c3c988e3161623c49144af388f62de24b8cae90f262b9a387c8e319f61c0c57989711b021e4c3878ab919f62bcc01d870312a64c34375868b194a27e26c0ccfb0e062bcc9868b0b1d76035447892f695e733ec3818d811616235c5738b0d160e2bcc4a689f89c470fec1b64d8191ae33ec381930d0e1e1bac4a98d810f262ae475084651595360667d87030e1e2afc6c089529bd320ac6f44cfb9c464b1c67d88d71fad388e96391429b4f221c6d3470f8e1e4b1c8a1870f258e388c46b8b0c9c471c3c963879119f5360658990b915a125c601d8b131fae2c1438788e312e134fe9e68b0299c32c6c9be4c6f8bba15cc41c8ee90b7a19648984b918e061ada018c84b0dde00c45824537972233f430986170a6e00525c8c141172131a603c81ed24710f4e38983d2983f12a476a4ba581fa244c7d78fa88d0b1c4c62145e59ab23b447cf814112c10d9e2408a96861b221c1cd42af911a0e6a10ac8431e2e178c07186d9284506e62ee883929e608540dc8711055e3aec10a81b90dd620e4471836711e20f6407c88d706b64c7480c80a3177a0fb418685e515e24e6427f45e59d760f647ea87570bc9028e58c8afb160a028c88242af842a06e437588e307b2235c1578b870d0a2c6457d8abf19c22c12342c0d511ae0abc41c821511c60d9c1ad931d013e23c41ec80f9177a0fa418684ff0f2a31ba1adcc7b1d910c3647185dd0b22404c57c42af86b6085647194a31a7e23c41ec88d70e22459410a8b1915562bec3ab8b5311ae027c8d842159a7e235ca5188f10e2245944b58215055e4064159931d0bba20e45de833307da40dc18691b1018e307a157c5dd10721b2c91a86550d09085646b94a311e21c4410a82af1631085606a8d3f11ae528c478871122ca0dbc2ee883912d6360480c86cb01ca239491a8c690112195410a9451064a20645d291110c6d360606a82b503320f6441c83051abe3604a5b8bbc9b032aac7898afa9aef222c66b940c9a7f20e42ee94f298d331a42dd4d09814a207263ec28f27d131be5728783958e496455040518c3e014233aca3901662b0a335c36d14a916be3888c42817722447e088910f0619ac7708e930e4a3d846bb8fd31a12344c6378021017636ec44885af06ae0d8c69f8d8126de16d62be84b88b5f19ac7708e931ec235dc2ae85c31fa634246898c6f007e137c2e38f6717a6123423b805d00b602ec425824f1b0216bc09081231442026c33a9235296516be7b08d770b8e3d9c2e18fd31a12344c6378867112203942da85af297a34fa127c48d092200fc2e180df0242048c05c819d039e31f41274d779fa634247b08d1318de19ac7708e9311224b644288d4d0dd60cc41a08d3f1b0234b601f88d90aba17a45e984df089202e4a2381208d97211c32c90ec8cd722447dc925b1ffe224425480bb1f72496c80492d884f31b2c13c86c682df0fc40b746698cd219aa660c5c71981265e2e78cc08177224405d8fc0904f0cd479140bb912202ec3c1c8271a5902ee7e98d09112202ec69f833b1d261d146bb899722f61e0c3758ee10aba22dc3c787f9052605423c1cfd31a12224405d8d3f22f61bac6a685c31d261bf42e585d70f063d9a4cbcfd3017634244488d3f1a9a3f4c05d8d77116e1e3c6848867004230647118e931f02265c6f48f671e523ffc7704f819fa602ec6bb88b70f1e3a4c3d1933d1dc23ca47c08f66a01b20443704e238ec21d4c5794b799056388a05dc0bb00463a4a413c8db1d25208e4228822898b33c44228d9901d61312204c70d03ee1b8a05dc0bb08123d9c24d80c116f102ee7498fd108123d9c32c88910f6634b47dc925b01da02ec25488450b8216e482e85df1ec207f44138ef096f3224474987b31a5a3ee492d8fd108123d9c076878f108a1b6c5bc832e88133a4c47688911d263f4405d925b0b961022262c8450dc607fc6ec40bb9dc202ec4368f6681773a4c4488745098a0d6492d8357017631ba262c1f723c604dc3858dfb0b7e062400a8fd105025374a7184c50ff11026254885103ee209c070911f24aa10246c083411a11209e1988e9318de01041a288271a11402698394f69ff3198c32f80149f83496c7dcc8ed1d253e4e4218b3b0b791e0e448884318de3f1424e8f931a7e3fe4a5183311f72496c7e0833b282e07c454f81cf0f053e4e1ab8f929ff331bc4488ff92946496a7fccff918dd3ffe2e88f609ff33f1424a8ee11ec23f962e888509fbb196400a4fd391e63a4a7e2c84316764a742db80e30da52cee4218b3b20b93f06749870d18de3e0c24d889106623e4c69f94a324b60ceca0b8a9f0172066c2ef811e9f733a4c7dad08100293e0e24d849d10863e0a7c9c0e516b616fc24d80c0932f3e4c5798763132d3e4e3aa874d131d3e062e38f60811719240454f6795b21d3456a4f6195921d345624ee1956e1d345594ecf880e102400a4ec385863f02722cf93060537b692d88ed26193606a658a5698df28fc3a68a3a982b30540c1840a982b) (ReplayFast.packedGroup 6 0x2bec44480a3162e2c4c37c819f04ca184c3268ae10146226c58b426581460e3458b419f81462c5c0048afb16261be44488889033e1e34276943506bd067e04a82af01462c5c0048afb1626266413283cb238e4d6c0cf850c871b1be42b8835e855f028c58b800915f62c4c37c8a63039b4df49ca8343148e40f41af40959112086c0518b17012a1d140048afb039a206c16582c505a64e0c27a88930c36185c09d8e7504bf2ccc58941cd812a1d14444821b039a09042008e3f0725073604a8889039a3a6c12f86810fea11642768617221e050a12fc1cd1d3602543a2888904362244201923309e6097c3a1837f071a14dc30d867e84bf13cc2018e9b012a222446486190d8a2e840a141cd812a002457d80a3162e090c12f8bad055e48cc3d78f9f0a7e2c4c5828b1b0d1207341ff885d0c220e04303838f839e33a20e6c09500122bec444821b01462c5c3408393286a0ee453181cd12f10abe2018141055d097e39884f320da3b4204ac09505a24f3c86f8fff080613cc91940959112025474d8b2525c60b4c0a18def277214da10dc89110ca3a6495291b11b5e086c59282d3119a437c6f7809525c5086e4488e99254a36bc8d88b8d15a2219440180a3162e002473a8afb16261be412f838f0ae2086a1c7c0a3162e002457d8e7516261be41c78e47080248cc95f8f9f10b90e3e12187451bce2ddc95f90ef1aa648e212fc0a3162e22448d892a500122bec74c8daf1cea2c4c37c91b304be47cc1c78c4b25b1097e44891b301462c5c8d892a500122bec74c8daf1cea2c4c37c8b8d10ca097c72782cb058a4e52727cba10d8a443c120840107252e8627a94931742100446492330c1e1efc42e4b9d84760e6212fc2d302860e6412f8b9c9b5f46c4432863302760ef47b991b3206d02561dd8094971b194c201937e964b13d4754920725c5233627691f300be3ffc5c68e4f01291fde1ae8c588c0f028c9ca45999f4a291a269c6f323b90ce66898a46839b2b440518b1715c236bc010880f05b2373a051c0a311e22aac4718b19039a0ebc2f38ad10b323a820e6c0a30bce298c47690cb160a30848b48afb16261bb44718b190eae1a2440a8f612075028e051871d11da0734531923d0af1073647888e31ec22c640e68a470bd6166459241cd91e22aac4718b19075e2b4419f8ec90399028e26988e31dc2181c58c8f6115f61d5c8278041148e41343eb88cd059a29f405195010e22432c47885dd155649446f9833903c63a4c3fb504fa09a17ac47890cb15562d4c531504d91da413458940a395f62afc41b8b050de223b447180a31625413657d8abf160a1bc447180a2a0771a9c44a81c3073a4aaa6f7d0df1bdd40de30b853709ea0b4a818cb1715c2172c56882d710a253a4a1e88f316253de62ed8f789d4f177c753502181d6039a80ecacb0eae2b12615cac50c3e2b8a5a4c9e1133e2d225fbcc2b17ed0dae1b58e84a027235c513485d80762c148098ae104422bec42e8b170dde01a49718ad1203a17542e88a47157e40f49ca803f0b8607641b1824f2666004c889501d8076088457d885d19c62c5a809c03b04422bec42e8b170dde226e6da8ad090bb00ec4768b1304422bec30d863116323d846a4437d86ae265218cc34d017d088644d837d10ba00ec44d8b05013e00ec58982210631403e6e78ae0913700ec44d8aab0c62403c53192e30c36076c01d8b1927a6002496e8caa9137226c807c61b00764b8c31881df16324f4c3a2800925ba224a44dc03b1136291c531803b201e23c458b500f80763e945684b39933a005244dc70711364c7c971489b91e200ec55f803b0e0e2b4442e803b162e53a4589437d8e3a01a2110c03b06fa298c807800904422c5c466809f11de1f9455585af066629f2110d2e300760df4531884b1672088444d500fa7a6076c971437d8662404c1be900f0605404e1be81670c3600ec9e9800917ea1e1490b500f9bce4f4a110c33100760b5c1a1943d2706291c568822100764b8c81e81db263e0aa45708227157e36d40fb86f716092e364468141171940268e7881c9fff10041df84ed0fe93f5e35b889b0f113f4e1a0937c8d073a6c0b481650d0613d40734fc1908a47448dd83289f73177c82e86ca9d17099c0b2805e897712ec75d8e8a9f53213c5354cd999b222aa7d3cebb173d31fe6f98f6118fd3e064ad8fa724d219047ea8aec9ecf1e548a84f61a3623aec0cc4cd9915a182e3058cd88977539c25d42f785ee46e47fd86b89e53155c23784de97472e8c5604ee9a9921cea67dc87d1ba61dbc7c386b71e0211bc23580791f9a33ea770c8ed16253b265688ebb1d4335445774e9395a23aec3288aee9c6b06142054d8196ee3dca602cc051d3133ee39e87410a7213da3e9cecb0fa532961c984130822005260ec07900ea19b2602cebb23612e0e1f68c4c919b233456840cd86ca3a12064c0cd01922d22466cb83161a2c4c3a48891119a224c30f8aef1d7623c4a10497180f24dda387c8f111ae1c3c6028891161a25c45688ca72842187c71a4c058e1e235c5c14bcf9cfe46f25c1c8e316312de656f8d4915a926fe2ee8c1c8dc3417436f86e1093a4d1a4b8d1430e1f1c3c8f085c991e227e43878c25114e17247978f0d18160ebc5478ebb1aa225c22e4c70f184a26fc53b8b7915b6033c4fc85c91706)) (q (ReplayFast.packedGroup 6 0x27c4e6861f1f46238c65789e4905f16444cc45a192f227342b5882f005600bc4f689e10b4219044f8c8d7014525e64bc89e113db20bc2c889c51333171c84c49938dde31124c7c02d005e1bcca5c49798d82027a43cc5910b8a426242dc7051086125462086e509aa1aec0da853320ba26e237dcb8f10a519fe53585c714d918269d38b148c03405c212828f24e117d616181f7237a0d2c88045af9b3621e45764441a7622abc2e88ac08877090c11d813d026613ac02f443580ea01dc6528a188797049c2fa43bf87da540c5a642af833645aca1c42839a2a2b7a089c6df022646dc5d5419f87e613fa030c06114f5020e220822d045e07c48eb408180fe216c5aa8c2a80ff382c65140659f4e3362031c6bb08922ec2030cd4914e1011e33490be808b189c76c40438506288c0308063008a019402180470102264c0418a07105e01fc50f809f1416067c513864111da3d9c50d419f80fe235c50f408380fe287c300807f143e067c1b289f10662020c21a89fa833f01fc50f883900c2018c02280650086011c040899311ae238c47685dd144e288c50d8e851faa263a040c07f143e02044f888ed143620dc3888bd700ca018c0308047008601142f585e7246e27fc4c786fb055d020603f8a1f0e2202044fa8359228e07dc2f588f10bce23b40208d01033e4942040c08113f6020e03f843a8103020c1418a2301020fb41998c30850701fc1df419f850616ba041c3cb00ff0114023806100c601940218083131e266437c807f143502162ea80b32081020e04288510106286c4cc86ff13fe067c4bc8a1303e218244f6867f1407417410ac495042925e60418b1b1435020e5018719010a01940318061008e010c0228dcf10a2281c2e885d513fe27b45e98495132623cc041438fa0ba06d435c419f833e27fc0428fe51405067e1c78a13178a067a03fc8db144e23cc03f89fa9193031c1cb438f871e020a03fc07f13ea02141f692f0810727ec464807f13ea0214041808108660fb446d8a269193286c379897913f50e3e04288c9071e27b4042860910a10e3e156838e9637021459b4a0f8e3e077417d8c81239d2666042937c92f301fc8bd89f4871f0da4879419f940e067c1c748c9966e286a25bc06f00bd01fe042807f10a10df6193837d065d01fe33f84b7108e01fc4fd808506ae039463d905d1f7248d432a8015021e0f94978438f810a214203fc38f00fd1b160d383510bd21c7c800803f1d0e4c7c0708f2900be05940b38a11002a154429885ec871f19fc0308063008a019402180470d8a0d440138993010a0e3a362c045008e018403180650086263c47986c514350e3e59b838e8d8b02145994607a23a16dc0e7905c896f18244f6409586960d6a042c095010a27d419b833d067627c44f689fb11e6036c4ff8a1b0dfe4b62042c095010a27b41a289fb00ff01fc4798a1b11923e4450d407f871e237c51388c900fd021604a83310d8a27c41a089fb0c0e286c46492d880ff1e3c03f80850f2a284c0fb88450dd2310c23d8713096e27fa46ccc010181232637f86f90de627fc5078a13113704dc61a46078662025436289f10682181a362c35b1192226c36285e91c3a00fc46c80b9089a114426d49058e3e3e72362c6c5140d23261ad8a0711921b163628a0f119b38747ce48c9a5b21bac6968a1b0de6284c4348bae9137280c1ad8a0700ca018c030804700860114737898f0d8a36d437586f91a5a286a362c9ff0dfa321204ac331012a27ec1a2833b068227b44fa89f106b619fe0cf8a0686b7211c1ad4095812a19fc4fa8337067a27c406d89ec8cff067c503860913da19c601f8f8a8c1317545014435875e10d2303c8f313f518064718a228b3302ec44944038ece100c7ad443b91e2287a201c7ab0e7a37fc39f88110a1e469477c43d19ba60f443b786b710fa3e1c67d93ba87a318241e843cba026287a1dfc8e3143d0e3e4798a1a855f27fc2e18904843703b49294095812a27fa0e6c49b0dd216dc72e85bc833f171c50140958ba2280a039c2730531002e0cf80a3162e002c5318073012a2bec01881cc812b07449e940738016298c0cf80a3162e01cc04a8a4706860abc9be40958436067c74d909700163aa40518b17012a2b841c78afb00624e540608ecf22bd0e3e0cf807327a50256039800b033e086c75480a3162e0254157c03127a62bea04ac0a3162e4e54642944720022afa018c0310df22c4a039c21b033e3a6c84b80950016298c754888901462c5c7c384ed11e62c4c201923326260a94157805f0272069403986130c9a2b841c78a4706d240c43388e87157d0e3e1a18d4a855f298c0518b1703b6099c57d8b3327060d0c7de8a4680e7028c58b80b70b322b42005c19f04363aa404a8889001601cc0ec8f8709da487c15740738436067c0058e9b212e0d747548889080648cc1df84ed243e0c0ca3e91b900bd002e0cf821b012a23cc0e78ea9239e002c21d86008017073c75491cf06ba028c58b838f07962b4400585710b524f4c57080db0b8e01ca300d4411d9648ca286c1c312f110ee75491cf111213cc327861108764d6c7c392f2880751743298612855f017c8dc81390c01099616190ea843723cc1108afb01462c5c5898e5515a2171c132419f84361d145be819e84cb17445708abf1ef221720cfc8f30012) (ReplayFast.packedGroup 6 0x1d44468fe7072a26ac34183e28423047c108811c90772c5c57d928f16091fb63f68b089073223474d81430c2d20de3aa8753120d20d64988916858f005461d8287058d182e0b885ba8ab33524578403991e220d405180390ab22b0c438890f153220e45d18bca8ab315644718835014600e454e89e110722dc4487881515da38c452a88ed15d23f549f78ae28ab300e441a80a3107220ec41b85590c16238c5a688ed1c31156641a80a313c200e441c8837102a23844fd88ed27de256c4d6855893f723844f088ed106a028c438883b103e30bc4b249f791ee241a470c835014620e401c8b71121e23844fb8adb184a190480a49f7906a028c43889e1103e30ba335c3ed12d219aa4f9ca3512d229424f6d1b10eca4b024f0c839007220d4051883b106e27824f4c913120d27864f08ad693cb2b7c25c8a5293c353941b68ae48ecb256c3208f8115d100e641c88370071010e0218b488053010c3b240198052010c00c40c98052010c06449dd80862ea24ecc029008641ba4eac02900862e9248ac02900862452295c043005214aa1fec02900860ff21f5c04307d50bae021802905d50146014804300a127460148043200d0e8601483a0939b00a460349c980863cf24e2c0431b650bb6014804305d923f602188fc9383010c94c49bf8052010c4f9462d808618b200ec04300520072325c0430052192a12bc0430052095a4dec029206526de01480431f5d26ce0148fc8935f010c7fb499980523c9a315c0430c5523ee01488fa800300a400048f7805223da4c9c02900862d1a48bc0290086245a489c0430052244a480c02900862402486c02900862432033c0290086019a026c0430099242e021890a9213010c48449078086241a4b0c7af1d89243e41a80a3107620e45368f65106e027c53788ed135a29da47cd2b114a521e69ac8a9089ab1c9426a4833a45e36120fdc71303f51da64218e2712c116be1dc890e8b4316bc3b4419b8336038c08f45039efe2b6a1bdc5030a9105364fb8ae881230dd41bd814d01210d864338eae820b36d4536402d8caa3f72015ce7f026e0c9a014c02d13c2271401489e9005626bc2ea810511f226f2082c5a113aa0d844e8870702090d8647989dd138a00b44f0802b135e175472a402786a2009a082c9c5005a278401589af0baa3e9442889b306620cf41b040478cb23f42015c9c5005a27842d089d5008e2774a7489c1090600aa023c9c5005a27842d089d50e1a011c4e085d110a24b6419886fd13a204144de8341067626cc1b0cf9d136d04162d089d50e1a00b44f08105136e0cdc4d981dd1d59041638681f70046042488f8fd0808f16844ea870d138a00b44f08483007e27246e78047137a036c15689b3193627ea023c5a113aa1c3401689e106820cec4d989b703ee4954a3991e3237500be74f86e4805700b44f0802113322722014c3611392271401689e10b422754014802f0cae20bc4e085d100561bac3838f2b13a100ae01689e1138a16844ea83611392195c41789c10ba204144d98029005e00ac82e922720c22744a908f2a805716844ea8657105e270401689e1008e26bc1a1802a808f20f42ef80470f9242da015c02d13c21744015482f892a1c4c59d8b50820b0d844e485a113aa041424a87131676195c5a844838e2612542f18fc4820b2714241803b139a159401689e1138217440828586890700ec4e6861f11a227921b0c9c5005a2784010882e820b16844ea845708ca35c44e8402d9f46120c4db85a113aa04144e08361106e235c2f389e9005a30844d9402d939220cc0168c52890716844ea81050f2e2702082c3611392271446b89e9105621e2015c029005604121b0c36113a2235c47688e311e217744f489dd13ca26f43ab85a113aa432c74489b286c316844ea8483136e264c19883611366235c4f4882d1c2d0d864f6899306c226f4198802d005632324c9c5a1137e27524c7c345166d23be423835718f5168647789e10b42264c46f898f13d1264e4ec85a0822b07741ae82ad0e323314117822713264904a048a0f27ae010408a8c5693271c640ee83cd176525e63bd8e828b4323bc4f08021005a00bc4c989bd12f226cc47789e10b4227244ff89d1140e26dc47789e126fa25e44d982c30b42272442388ef13c21bac37b89c10bb607741a5835b198a4ebc2d4911d03e63e542dd4a0791de27844de802d0056282c50389e907da2f1a505c8ef26fa2782503c8ef140e27824ffc331068a0cec4d7835b136d25e647789e112f227a44ff8a078de6236c4ee49ff91de27844ff8fd3137927fe4bc88df13d127ee19b89b692f323bc4f08979137a27644c7c021131d276647989dc92f3229c47789e1005a00bc1a0897913fe277447389fb0d9e27624ffc8ef166e27824fdc8ef13c20d0421588f511de278469a89d10ece16844e4885126fa170c37586f71eb61ae44e081d10aba11ac82e922d01d61b2c27d801492f323bc4f083410042385a477c02d12f2274446b89e911de37f44ee48ef93f6235c4bc89d111de26f44f48829005a00bc62288290b42272401586eb0de227047198359170a26da4fdc8d713d220a44bc89d10b42272441c802d005e26cc62286f11382178461049f596ee090c96749ed91ae27a24bcc5a1139220e44bc89b30bba03324bcc8e313ca235c4f486c1138a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a6a03fc8ed00fd1bb66488d5080ff179c2f0807f01aa23c43768a5714ba3c4c52646ed8bce178403f88f11922035401c90230dda1c9c51d8f1314611c9e3768c0b11ae22447b08e25153d1bb61ec8a4118162a9203fc8f111ae028c44888ed0bce178475d89150c3e3d8403f8a5d0dda2a9203fc61f00fd1bb646b8bbe8bc300e4610450ba1fe4172267c8ed099d0a0e141809e881b283c6b8846f243d0a0e75d800918024eec5c840e9a5960c7c07441cb91c6064a02ac0b300a9064e4768193039617847b7828280ab1bb4344850b1bfa390407e805503d10a0e0c981cb11e21c9c46b8ba51ec22c6453d8b4d105a2e5c5818495105e10345ed41cb85062b7c0e587f11d76235c58c942514f6064c2f3803918424e7c9c247979bfa2c0a141c8f111ae2c641418adf1552235c48a8b1903263d845e58ca914f61e5c69f4927827a0e52206c0391a4d0b3607e827b1325064e476840d15be235c493819303962c6458882cd13da2c0a206cbc3159e249c48a85650396336c55e8a450ba610347be8a60881b064c161840d03260d3c1618abd159e29142e988d7124e24540e58af9163200e49d08b030de250746c68adf12fe4e3c9d7911d02ca3eac0f181f3188a11ec6ec497f91ae249c48a8b19157a2b3c52285d31606064c1a78d8d15be4e841618f61007217744bf8c11041234fc6be49278396064c3f8c2cd013d064e3f881930b8629ec46b8b190bba249c5768ebb01aa368c5f44927948a29ec56f80cf11ae009458c47f18bd6064e0c987f1124d2fa64788aa88d5f1abc0cb4927957a2b3c49385c515be064c5e1c8ed0371249e01c892714c230444788bc2924f2b3c46b809f122a15940e58af916062c6466d8abd1346249c683861d11da526c58881c7038a364423e89f68327072c5678cdb148a2af42e9819317d22984478803918222f0a5f4cacf0166249a5e1c8d7013e2c0c5cbcb1914f620b45cb41938326432c53048fb8f3631320c9c8d714f629144788b4d15522c644168f6111f617c475d80d511da2c446c58e411986064c4ec48fb83962af45678a450166174c66d88fa924f2b3c04f88fb97862452418c4f300291abe48689268ceb15240268946875b30dc777436b831a30ea0e5c8310e06235c58c836b15be20ac0e5803911da19d447d8ebb0d5e35fc1d68b0b12371c3c6cf46af9236291447d8ebb01aa0dac56f88f10d5d246e01c94f891f719d41b58adf11ae477a33ac8f103962af41b58adf159e171441888d7163220ac6a38ebb122a0a0c33a8eea90632c0c1b58adf11ae2c6404f891511da26b45884675a40232a21b5c8ed039606e42ee836b0e06335c5d881c300723b34066914086d7177446b803927422c0c04f8ecd06d62e5a0e5c8d7106217844788aa90e3638cc19886991632268c01c8acf1ec238241ac836514f62d34530882d05662e9433a88fb0c4218748328d251216246c0e581ab20ba2fa25d2cf79013d23ee38d88311c66235c1ac836514c22c6456780391c12291405988f1155219d42b2858d1e4a3492418c8ed174a20c401c8e0911e2235c5a684cf271120c65d288f111ae2c644768d3f18fd148e23d9468890f20c43768c471cae148c47d8486982f10547684c07907a33d2602c44b0d6d300600488891d2d13464448b9509ea2d247f184d097af057460a44cf83ba1c4401c8bd7205e1aec267857893ef02bc05a89f68c2b222402d8e0d09da185490c8f4e97f72a9419d8a76978f3b6c7528a9497570d4409b81f724f5097e12f8afa8aa7124c2a984dc82fb05f40c1812284c308ac130822c97531c9469649f191c646c24c5c799132503a68a680e8922b238c4788aed13e22b8c4768ae91756235c5d48ae5180a028c56186290c4e262c54e8bc714aa432c2ee8ad3182624525e3ca9d11da2ba44f88ae315da235c6028b549753235c0518aed13e22b8c7ea8ba8977f32bc0514bab97562ea444889f115c6235c7b44bab91c62bb25c6c3f91ef52dc62278b8c93e32fec33a89f08af316ac5b88041234615e25d4c8ed15d12e8641690ae941b422c573467588562e842d5867514aa283402088ed16e3077438e8365045608bc13f902f2136339c9994a0d807219d452a85eb019919d601c94f915862e84558871d11c62bb421580391472010433a85d3067e12e453788ed06b22ba46bc8ad316e2409460582b101aa12148a58ae50f2a12045064ba191c62bb401c939f22ce29545d28ba114dd2e9601c83591dcd2e8633a84b8971b125c7744869858a31da0f4c917126207a2201c19d22d604721c5c70108050c7e1ac871110d105fe0bf83db02c60f8c2059283063e0e2a5c2c747153d2df60e7938e96931efc3a14b4783e2446218dc0c10636039a3bec0590efa09845d94b1b82e20472513c41b177d288e6388fd122ba005250fca5520862a1a1bdc6f314361a443ca882920220dea50dc86f0f2a20a489488aa86f721bc37987951436224c1bd87dc94371bcc50d886f0f2a20a44a288ab1052244c0bd8c16943721bc3ca882904e64c0a3f6c70f0fd9284e1a585c70baa2b641ad8a3e94171e3c07a92c6940f01e41a88ecf18b5243e165890f002925e60ee834b12f243724ffca3d0b9e2b5a4fdca3b0b9e2b52315d0db19f9055e0ab862a93c35474581490f882626aa470cb0914b60cdc53a46838282) (ReplayFast.packedGroup 6 0x2b949be891515d61bfc558835d08190d6e48a8aeb16660456561891515d60454537833b153a25fc48a8aeb022a29bc19e8a3912aa0cec54e80db29d22ac208ac955122a2bac161835b13861ca45718c3515ca04545978ae893933e3c48989c89387245457585d10baa2ac406d8a388e530d6c394897f91e62ba2394c9151caa2baa1adc955066224545758a9d068a28e41ad8ad30b8e2334571872915d22ea455886fd1b6925564aa8a5492d71bfc6424955922a2bac1a18a39066e29bc1a08a9d12aa259647780e520ba3fd4016923492ab2b0c48a8aeb15a6171c19b8a6f06822a744798ae925b22cbca74821f15ca226c558494d8e3e3e746d648b995a622e4460891515d60d0419d834514aa29bc51c81dd08ca39ba460c91515d61fc63f88ad29173245457586eb0e2e3214558489d91b62bba43dc8e715d920c61b1871f2a25209e440839307360f2460a480197ae0e4a3f8cdcf1585021e043857d1c611fbe48a8aeb06b64df43758095007e120c1b18ae5266e1da63778ae286b72454575833106760d6c5374765905e2ac2394c91515d61be46da8ad28e4f245457592d926fa45ec1988341068a29bc52a8a3906b62b0c2e38ad288972b8c01d8afa881f0b44a17418191820602108ccdd092a41742e041818e0a20f45fb8c411e361b7c8fa91f103e2123c0c481810422206c04d8727081e00fc2254727891e1c1459681dd1f8e46a425e83011bce1a1a108c83d0e0a1b7c2478211117232fa108c83d23ea47c40c081890e0a1b7c2478f1b03e231045fb803b081e1c9c394846f235212f410880b70c7a1a1a394c83d1e361c148fa91f103120604620840f007e1aec1028e3a8e4f00fc41e848f03e21c1443d881d0132112e08d8211040a12f435d440f91a2103c20c83e511ae47ec9c489c310a2112a117c35d045d1c6e3a0873d26f214e4877471583a21c1c8b0470f8f561fe2335c18b113918de37b90ba84f31a24622827903d1185644881ca8ba729ac2e4c04f039516ae58a8a7b12aa29122acc5db108e12543858cef19ae417407585bc889729e45218a91159a209c52f422f9c2207747878fc71f3a435c35d87450a36206c40c91cf27d611ac870844b089202fc02090e31b2e08bc30b88eb0dbe0ab42d094030f1e1ef42d585591e1229ac6268ad08b5729ec5498b59163115665e6915514de2d64543450b80ca072a25dc7c50cd1119605e8bb287b347b47a28eb71ba50efe477905c86df1fbc223434f90621cfa141c3f121250536445885680cb013c54c809f158e01940a68282863f0fb45d0414d809e2b0c46b80a311da05343ca831f14d64664766431f905250ca141c8d7009e2244040c8ed170d01fe41480fd1f76244a032c8d70146013c6578a9880c30fb4535404f91e2020402785dd00c22454865809e80c3187c04088ed009e0a0c44888d71ec200e46a88599227e0e746c2919d20b9013e14188ed11ae028c0278adb15aa0c7c3ab91551229013e14188ed00fe013c1ec8af515722f94232831f029a4892027c081009e0d3c1618283007201941f28329018e018446b80a300fe0dbc2e2894d15650dbe46b802501450c7e02782830fe1019646b80a3009e0a0c1b680618fe22452027c31f11ae37cc14188911ec2028c02789150c3e2de40308641077e22ba027c283009e3aec46b8d5f013e37cc14188ed00fe22447b080a300ca1e3c457863f0227222401c8711233e1854089406591ae37cc4488f6100ca028a18fc8d711da0f6425d428391da020403f857882470674070812281d3030c0b8408191da01fc18f804101020a0c46b80a311221fc4074891508e63ec48b285650166174c676431f81020a0c03f889111ae3d8405185eb11da0f640dc87f1228e2454251861f135a1562040c8f111da0c7c141889111ae3d84051896506de3aec040436f80fe0a0c18f850b037217ac44888d71ec2028c1b790711d62027c3b2450b9122235c4b28f610146270c2d5809f1d7603546e18d5f0b9220b4185850b19c91726538875717d516ae44888d71ec20204051450b8f1e078c8cf431f8506295c44888d711da25943ab90c11d7618dc06a42839122235c14189150c3e0c7c47688f112ca1c3c2d5831f00fe142c47681b911e225ac14189150c3e235c33594a68b57224401c850b0bba23b446b831f11e22594742807f0b561c744b58283122a335c3b685c90db61c543b4917118a11c5630f870f994e48a2335c03911da235c07b888b172a2dc4637450b863e0a0c48a88d7014600e447894f90cd50c7e38e831f0bba3b3218fc8f113de0a0c48a861f0aca01fc46b80a3063e293c5298a2b0ba6190438a8ca308ae1d145c88cac863f245430f8d2f21590a0e04f870300fe0a0c01c889111e235b428588ed250e1c3c8a3831f0cf24e42387c8d7014620b46f98a490e521c9a285c8ed0a15172638180391e363b8c10280628a173aec47880d500fe0a0c04f889111ae3d84051870f173e411c64e407f9122235c7b080a30072179c03f89df11da23c47b7850b122a027c5d28df300ca00e43c785c91e36002410293d28a1722442f388d700fe23c401c88ed0bc23dbc4b280a3273e1c6c2f8861f0cd638f4a538ca3194e1d14914850b17291c9e400882d21cd19ae2f88727149a294c515866b14911c9e393908314611c9e30f8d2f196a)) (q (ReplayFast.packedGroup 6 0x23c401c40658076021a027c87d21e900e60e5804f1122235c051806501aa212c54c83e9015a29441b2803911da133c8658ffd0bba179c76f904718be1e3c3f68113174500e60e5804f11ae028c04f80872266072c027889111ae00e447680cd170d02b60e5804f1532235c05180390a1623b456580ad146a17aca799029158902b60e5806501aa235c051871107460fa407c833f085e10c414980ad0ba6451c8b78d00815b0cfc79d80fb097102060db825a80cb172446b80a311da064c2e988f115320fb4416806512362b22032c8f1010201940e5804f11ae028c75d89f1010e064c2e9803915320fb407b80ad0bc238244f982c9158102b60c985d31d76021c07b808100ca23b438187230372335c6bb8bb1187a02b2391c1930ba63aec04388d701460fb40e5804f173503de46b80a307da072c027913280cb020407b81cb009e0c8c9a780648103072c02788e311ae02040c985d311ae028c0e5804f06462a641f6882d1d7627c43918a511742078c6c4919e8e47072c02783230326174c46b80a315320fb475d8087007236141b287231735083e4458241133a083c7f145338a7e14cc343471d93ca2a6a36bd2a120e5185602c815d290915e60b483e2861b221c0dd8e3717ae0c32032c06514a1121603b8075121d0d6622886d701420cba0c9c61511da15e40c9804f064600e4242835911ae2e1c8a38711229627bc8b745798326013c1918039090a3b340c9804f0bce23b438e857914a11c7638e8ecd06b227bc2f388ed00ca01048a5482581aa2a4218dc0a3162d05ce73187410e7a286429c8ca48233039408c905d139e49cc678411981ca0b2c4218eef0b82126c9398173065e273c08c831b027a3c523f8c2c30006346c50e47ef857200020d7c8430dbd02460d780908ed3210c0fb8e271d9e318400380c101da494c942476584ee0ff2393cd3102e119ce24e8b8a8b630d2416183268b4f417429dc243216510260ae840a86b7211c1618d8520ba07f41218e271949087e11d8ddc83ff070c0ec8b691bba1d144bb4087810e1c9a08ad26d0b6d021e08a808703fe245457586f30dfe1d945724115922a2bac5618ad30b8e021c3eb8115043e4b6208ac11514aa24545758ac315a6171c1ad8a9d11820cc419d88cd14dd045648a8aeb15862b4c1ad93a31539021e08a8ae315d20d6c54e88b906b624540438a6f158607fc54e8aeb077e344c51c43bf877e48d208ac115122a2ba40438a6f15862bac20485c70ba22b4c55885591a6a2b92204c115122a21445754087922a2bac1ad8a9d0676021c52a8851122a2bac561835b153a171c2ea85d115a628e43f78ab0810f2ba443d835b153a2454575833b15d22b0c0ff80210812171c2e88ad3156222741f6808715ca2324665440986b62a7448a8d4d15d50a2e6b7928e83ff0d6c48a8aeb004218fc14581ff15a6102429d8aef183a169c08a85b10ce62b943858d4b14722f4c8928edd1b7d19ce204835b153a14ec57781ff022a24545758c0911721da22d8c115122a2bac0ff8ad319062ac22d3caed11ce102229dc8db0813102457281ff15a62b0c5748915280e2baa26ac0bf104110261ad8a9d0516102448a8aeb06760d0453791bd14a9102646081ff805a195c57781ff15d2045448a8aeb18122cdc4ef89ec83ff07fc32b8aef235e0d6c54e863f08122f2c53744c58ce61fe2204c91515d60d6c54e865715de18fc010892d0a761bac32b8aef005a0a2c3f8863f059620942d88409098a222c5068ae4881314ec3758655005a0a2c3f8891515d616c42d3866d0812131411e8ae315ca03ac37b8ab10aba11ac26a453b822a245429d8aea8cdb0b2c6528bd7073507fe473835b153a2454575865715de18fc010892d15d20d6c48a8aeb0cae2bbc016828b0c7e00843368a6f108e0b2c0ff832f104e090467f8ae683ff0dcc54e891515d607fc1428ae523b2287a336c37306b62a7448a8aeb0cae2bbc016828b00420fb433681e3050a42bc50f466d93da2454575835b153a0cec29dc65712a90a2e31f835b153a2454575818d0a7601e41458b5911862bbc33689ed150e29bc19d8a0e96b3230c48a8aeb15de18fc473802107ca46bc4574a8786b62a7448a8aeb00421044496c941150d14ee0c687f106b61974016892d084e14ec5ac8ae916e62b8c204872786b61c9c54e4409922a2bac377840915c92dce1ad88b915392d6648a8aeb0fe21f5c08a8b59043e1bcc07a8ae496b324544aa8aea92230ebc45fcba1056624423f8c35b153a245457588bf0cde2bbc3f88bc723622dcc5ac833b06820d145378a5514720b2c1e28b5c96b322fc3f891b111ce2bbc5b98bc715d22454575937d0dd61bfc10f83d915621dbc70347f1917e2bbc3c7863f122a4394575435b922a2bac010835b0f1e1fc431f88df15de23ac8d788aa93db2ba448a8aeb0dfe1bcc5588bc515c91fc64f688f315d22454575811516b21bfc3798ab115ca20bc3f84b59822a283e48a8c0915d512de147818d0a7e005221dc241047610ec00a84e71e7e12da4f6c8df15dd082e28b820a93bf07d4572495598122bba1adc35b12aa245457588df15de23cc5748b3715ca2ba448a8aeb18121bfc10f8ab11e8e23024bfc40120d90d6e1ad897e93871d84484472999e2208c6ec440d817e49fa1adc35b15c624545758115166e) (ReplayFast.packedGroup 6 0x341658841019b105474680f6801b00e4004808710d6033453d8b151ca646c446f800c81ef197446540d58cba4852066c00911b646c2018c90112b900368bd8aa8801700e4004808710d62c542d091b110ca090c60b8bd11da229ec2028aa900163dcc5bb800d15f2285c83089e0801b002400985a10486219483d8bad23623b44202800b1ee6021c4358bd10a26436c5308aa90a6a0f9460b8a7b0ff622cc62a8bc880170024043886b0b4246c47688bad10ca004c121907b0a6a2f440058c071165002e00491b11c6a236c50b400990ca00ec0cc80cd028200341698143048600243a18e0517a2455c279897f185a109a004c03b03320334006814304862194005860300121d02005c03b033203340a087af189203542f8800d05a6050c43380f701f6002c0188803257e00542868eca81ef050409d822101ed0356066803b033200340a182d3028204ec06a811301ef06fc86f860d01ed044e06680d5007606640a087af189200c4006814305a604ec2f88865100603ec00580f70e8a1cc430791d50a7e17943e981c316d103dea24909700be0054a298eca801700ec005803180720c6c4338b14801715c42f880fb0076066406681410f5e312437c800b10ce4a8a005c5f101f600ec0cc80cd02821ebc1c68c48801300e4004803b033203340a087af0f1e00340a180d51bce4da44338e4704d2002c36b840f03c607f441d400d8076066406685f110ca064c07d8113063600c400680f725b1003601d8113063617c44328199019a064c07d8031163217f41bc800b15564b649be917b001a50f453e826b0491044e43380cd01aa004c08940fb95f2219c22540f78076033443284f50aee183c06a886706362b442e885c7157e2b845a8885c801b00ec0cc8d45007200ec0cc80cd0276017c43281930aee13d40a085fd06f239d428d8eb9001a09047f193451896219c07b40cd837200ec0cc886505a603341cc8f7304763a6c9718536819b072c01d819910ca05a414b803b0332072c06688670636219453180fb17a20b24004836115f600c463340fb807606640e580cd02d23694169886501f61164a0982d111ba00540c6818b0d050b46432941308b23a6c01d886714c62aac16987fb06c20b4402f816501ce031c0c5801504820e6c1f28cca85a3219411d826b0e7903ee066886706ca00ec06688670636072c0cc886505a24e0ca1e82c907764b8c07d42d18076072c0cc886507720a5a066c03b05a2072c0cc8865019a0a5e1e090db078613b44fa829685a3072c01d819902d30eec8f984ed175a0a5a066c1cb00760664169886502d223741648e9b019a039c0b28bd928ae0dfc209834e819b00e401d819903960b2446e8b1510ca511c01980eb148a005456f94130b9e0332164cbad1ab213cc6164169955229841ce81cb007606641698865169a29ec164845d13ea05a495b803b03323564432932b18360b44309445d8076066416987fb1d36421c07342c990ca05945ec945706fe1cf20e5c039007606641698865100e1e3c0e584ed09e61ce4398839b07324c4c4bf8c7d096e0e7486d801508265134168861302d215e46d582c901ce02a41b2886705d229821b2c03b0636088457d803126f90b2601c82d10076066494181e306ca219c16482211076210c26843658072078ca26880716322aa45ea8a7a85a300e4a26803b0ae21824164c86706c20c6c5688ae12a0e2aaa0e5c03b033221940e586190c223a6c12187411bce3dca0e5c8650076066416981cb16820a5e971883884b70d1452341cb84760e641358740837300ec0cc886509ea15dc5ef861725c6524c29f823b240e09ac1c89039051e003206ac03b0332219409d860301aa050c0c981b91d8a45d20dcc03910ca00ec0cc80d50286064c301814116322c543d78e530372003414794750a3a379c95792f518120b2c7a541b98072219401d819901aa050c0c98b1502821ebc7298af90c0604ec401853d052e115c28c805f1a56481a06ac603007606640a0813b163221941688243175a1d043d7851d1bce0024588805f255e2be4134928303c630ec7cf8796819b06e401d8199019a050c3018bac819b18cc01d819910ca03341218d80819b219474d80cd00720354554803b03322c5400a88dd2a8506e601d819910ca13d40dc813b0282258401c8865007606640dc8193163d06e64328bdf007606640dc949325c506e6971910f164a08ec135828f0721064e0a0813b0aee13d40df885728ea017c2718014822700e401d8199028604ec4328b1506f239d40048e5325b200ec0cc814309ea03de01c8865162a50d45c740d58076066443280d501ee03ee74d94130c2e25fc27684f505a61fd207bcacf1d3600ec0cc886501ee03ec066897e81f700e401d819905a63a6c4328b150b5e0e6c3fa8a61048214447d28619148a3fe4a23811315bd03de01d819910ca13d45ef80fb031625fc0c9800c81ab03dc06a80a90c3620142c48ace81ab3a6c01d819901aa03dc01d819910ca13d45ef80fb12fe443c0c9c24128ea14748ac4113aa0a29ea07dc8650c9e2f7a07bc0391d3600ec0cc8865162a185c27684f505a614dc8f990db155244ec53040d585a6039a066c4f30c9e1862056c03915563c4455388b71551028e0fb8845013f04dc22e402b90821baca9481f7153e1bf40158a968073))) (q (q (ReplayFast.packedGroup 6 0xe48fd436580724e6a1b0c03925dd0d3e01c92a6861b00e471442d1807223d2164c039133d0a5e01c8aa6851700e45844285807229e2138c039161d09ae01c8b14849300e455d424780722b72110c0390bdd084e01c8acc840b00e452f41f98072290a0f3c0391091072e01c8b00837f00e457b418780722c720bfca8b1a6a2a220bac1cf28cd024e2f985f902ea024a0afcd4d14e2338c53941478e4a51c2089c725007e17a47f740fb8072484453c8271154d023e0048896801b10541658887108200ec0068075011e0cbc0fc828507260e6c684815d028d023e0068079082a221c01d866d051225d432b803911b6023c58a803b0225023e01c800d0076221c03c84150cda0a14694833106ae03ea006c2cb007610540c38887011e2104006881c81e300e4a16400d807600345ff815f1829003620a8841144a0d5c2d6897506960b2c01d830d1926221c00681b7046e05fc2bc80f101da15ea0dcce5326f903c691c81b901e1057e20a8841144a0d5c2d68975059600ec1868c93110e00340db818306fa1c840af923903731694299408f9356023c4004187882a0b2c443884100760cbc0fb81ef1356236c0c38d090c2a051a0c9c55709b104f601c80fa822700e471c8b0881f747ec42840e7889a1af2047c9ab048e016460a400da52a0e4c204839a801700e49518b1480130024759803b25b9002601c88030ff6002404391b10b4221ac58a800b0f1e4a843de87ad08322c0c62486f301ce0b2c420898100720024043886b2362002c95087bd001a2be404780e7162a2c0c40280c701da2b7c07d8d6708d62af207dc009010e21ac8d8800b0f7a003457c88b30d7a0024043886b2362168400587bd001a2be445980e70d6e082410e8d2881cf023c004808710d646c400587bd0b424a8420c800d15f222cc43280e701f60b146a18393026608ec02f846d2755039e01c8009010e21ac53d808f002646c400587bd0b422c0c58a87ad18921bcc0e580e720ba1bea073c0e701f700e4004808710d629848d8800b0f7a29ec5818b150f5a044a073c039011e0024043886b0b42002c8d8800d15f21ef45818b150f5a3124379878f1006436c23684eb1ebe387a047c009010e21ac8d8800b0f7a16849508419001a2be4459886505a603ec6ac8395032604f40dc8a7b011e12ec82e818f1b0a039c2218bd883730b4c19783290426066610286b8811f00e4004808710d62b7c2d091b100164a8420c80fb1ab2023c3de8b03162a1eb462486f302da1e3c4d188030ff61b243638e5703ce26ba09ec1930012168443291b100164a8420c80fb1ab245ac8b8803301e503ee00485a105a646c400592a1030604f445d8039001246c400587c30b42021c43587bd254210640068af91166437c7808b03162a1eb462486f30d7a06d40eb832f28090036004808710d646c400587bd16061684950841910ca03ec399819907264a540dc8a7b0396003207dc865001216848d8800b2542106407d8e47037e083e1698926837f03ec00491b100161684950841910ca06641c9823b041d064e00491b11176002a07dc1bf032600e407d80092362002c3d6808710d62c545998c4881f700248d8800b0b424a8420c808710d6072c53d82cb1082445c0c180fa839700e41108b14837f00e434c8009010e21ac8d8800b0f7a2c0c58a87ad18921bcc3c787fb0a45066601c8009010e21ac8d8800b0f7a2c0c58a87ad189216841628a6123b2072a0c9c0092362168400592a1083221940c982d30332391c49341998072064c0cc80090b420b4c043886b2362002c3de8b032542106458a81bf037229ec110c33b066e2aa41dc8a60833300e400485a105a6021c43591b100161ef45818b152542219494a8183048603ec8b59171148a265c56f41938012168443281930e82481c0cc820f070e03ec01c8009010e21ac8d8800b0f7a2c0c58a87ad166e312207dc0390012021c43591b100161ef45818b150f5a312437985a10f1e1fec19880fb14f644bc69440fb807203ec58a420f8072004c004808710d646c400587bd160616849508419162a37840c181b914f606fc19d81cb91be2aa20dfc009001906e601c878f162a2104145419980721a64004808710d646c400587bd16062c543d68c490de61e3c2d087fb058a0b2c0dc819928d106e601c8009010e21ac2d082cb103646c400592a10f8a12ec7768d7301c6170c2d5419980721a6400491b100161ef4043886b0f8a004c10089c70f5a2c0c2fd88df12ce0dc20c9c0390012021c43591b100162c542d092a10832219439c819307263f7c1628a7b14c20cdc0064193807213ac0058009010e21ac8d887bd16062c543d68c490b4247cc86d93de82d31cf421d873a81f70cec19b8aa917da2982006c039010e21ac58a91b11666236c624400b807200340058009010e21ac58a85a12362219439e873b048205a455480fb12ea29ec19d819320ba2e4c00a8535275214b20c9c039001216840b480fb010e21ac56f8aa9162a46c44ba8a7b0676373c42f41698012237c8d84113a692312207dc0090b4246c4432800d0e7a090432e400d801246c446f80092362021c435800d11661d9c62485a110ca03ec01c883d019a2c5437586ff041e2af40c080f681f700e4004808710d600347fd8bdd1629033616580cc801b00242d091b110ca) (ReplayFast.packedGroup 6 0x2942282c70b0586402a245c7df0a0a1f8a1b3c70d03ee19ca0a2c5db005a0054248860680570084526802b0a7e0d0c5508a31028a2a6c08783bf01ca232c551863f0cae1934590887515560f949c041458a7e00ac5508a4d068628c40a2836700420cc42c885af152e1c9401f83550bd215747f7853d09163ad496a88db1556235c2c881111c55235e518855d0bd200fc39284df0b22190408888cd00be4b6423786ef153d23360d186330d0d16be01589d715410d9e23d85a506aa0d9c54d4145949a0d0c518853f005605142d78a9b119700b41df45af8b5e2a82433cce3154101262f4803f09ae3f0c2ab855112b247b440040198092006214ec867123901ce039829c8127203404948c989362dc2461c56519d905a6381816886f71d241bd41cd90860732460c8172271223e42192848c7b210c713414d80b205322f8c5f1111d185e2f8863c801f17c4007440b8be2102a2bdc5f10af513f62f884fc89ef17c427b40878c2e021a307c60f010d184e30980869177517404341438286021a09cc139010d13be27780868c07180c0434135826a021a09dc13b010d05060a080868c1b183404346058c0a021a274c4e9010d198e33180868ca7194c043464f8c9e021a326c64d010d18ce31980868c6318c4043462f8c5e021a279c4f3010d197e32f808689cb139404344f589ea021a276c4ed010d22e674d80868ae315c4043487f90fe021a446c88d010d22264448086916722440048b54811f224404745079122002465540198a0e0062127c363049d024e403809282e7222c0b942cd90e20b3221fc3f911f5020e21f808285d721bc4ea408b9056022a00fc01f05d512ee0c384ba8da31e1c3684475884e11d2431c00910c501fe438807e86431124190489d884e2e7a44bd547042521ee96681ca90f32204a4b482d905a4dba435d2b9037d2196a6f824890c3109c6fa4169911605a2414c7192a19006e00d89f68ae7211451144358e2e25e2098c0c1026107362b981cc8193419c21a4017802e032223fc82908fd03f643880fc90bf0d345d4485d86c6479a42bc35d1689212e00f89d0909317a449b412d880e04b23f8c34d0fe106063cb81808aa71c2c2a9483b8e262f3a41cc7131755209e1a58904900b20b46b248039026279a400c2cb19491ff603a8c688ff70d2476146e190261b8239bc83f0e6d1fd638287fc8e6b1c1c39a47d38bb631aa3e2c84522b91eb63da8f628f2f1c4c73f4739902e4232391c71f263d042638381088e231c94a3946e78ab21b9a20ec35708391c0e4458bd08df70d8c4a646d793f606fa364cbfb04e11a0e4ff81ca8cff19fc142441f8ee6107a336c8431b3118de4f582848c332cc413846159e6a084a308d3c904091826a9f82468223044414b45fd9ca609aa2fdcb8f04d517e6732828a8be74f0412445efa82e06fa2f5d3b30425179e6ad88248bcb4e0c18d45e1a67e0a2a2eed4d30395174ea1e831a8b9f483c14545cd964e084a2e4cb2b0409168622491a8896f11ac7e141458a7e29341a18a31154a12dc0878a9b005616840a245af954a16863798db5153112de25b847b0056051437980211a762a8a25bc02b028a2a8c37980211a7600ac0a28b2f0a7e29341a18a310b4a2a6c551802b028a12dc2d0943c8b4b23bc82e88e48b43165484544b788361684088402b949a0d0c518853f0662056c0158a9682b700fc2f48123096d00ae198853f149a0d0c518802b287a107454d81f70b4a038488f818d030a16fc1f2881b103225ac5528ff10e1a056c5ad45a5866214fc52683431462107454d85a50b5b3f4401145a592d62a92015c41d153607dc015928d096e321454b44b783ee00fc25b441d81ca23bc82e841c823f00fc389811e86d7457c1b585a48b57184404344b7826e1c4c2df811f29ba386a20ec84703ee16fc19280c109364a1425b85c087a71864043415b86da4514043414983de0c9208fc1f7026e0f4c13090851bf500ee0348a4d068a28ac29f83310076210446d92a114ba1074070819d23260ca416580c10292056c8df811e850f1c9438f9164821f0394477905d246a239401681f3021e1694143828f10320304227874280d329341a28a2b004214fc19880690b56211c477905d246a18fc32b802d287a327c89a8dc08b5701a42d68c9f11b642a20acc9d7149d01a652d85ab028a00ec0348159287916b652985ab0a7e021c6548a63001a32446548a6311b64f120acca5d231e0dea034ca5b149a0d1451581450a7e0cc401d8c9f207a294c0348637149d01a65298069007e2f4c2ae85e91fde137c32785350a7a4b5497186110d0e056402f8a5108de171ca5d45ab94c209ac1a08aa88b4b211c072835706551686072810e8af32c441358b2f160500e601c8f368aef00e4470453f8072513229bc03929e114b601c8878808700e4021452380723a9a28ec0391ea9093e01c824e888b00e4222450d80723b021b8c03906e1142e01c8f3889e300e4a9044e380721732179c03905e5136601c84f089a300e485e43cf80720f3a267c03926d512ee01c8a28813b00e404e445d8072547a22cc03929e9112e01c9318888700e46794069807201a221ec039253d10ee01c8860853f00e414f4427807247ba204c0390879101601c8b28871b00e49a9437f80724d121bec03926ad0dde01c837686f3)) (q (ReplayFast.packedGroup 6 0xb24102850b09fe0fbc1f8864b122617147ac88368797236c4798ded07960a8a0efc61b03be255435d93cb048e115c05485630b190f2e30d850d086a09ac18d8297195e081218cc5650d2221bc40780510b0e06c466f84ad0d9d0bae654824684f70a2c43a88f3052e09ec13541298252236c18d42b180ba016430b4129935604a4473826b0012091c30d88f3052e0a8c182828b04f618bc4808caf1aae2fe4102839d21d220940ef844b111a4f2c17d83191fcd09ee41582c90c82355c1d9883704f60baa094c2131356091c2b1861b11e60a5c14582c91bda06fc28e88cf0c6237743a7875106360df443a86411ea60ac441283e9025222d2158c2b1051621d4151888108960f2c7f349ab9356239c6f649e584920bcc68344558026126c82e84549357239c4d549c78b72114425049ab8546084c47982970516002413589ab1202271c00a857304de236c18d838d00720b2445589d78c86191448989e4938f0a8c479861b01da09ac423828b0a1a0b2c22583291aae0d2c14f49ab8c36017402c8c970c2e26ac33c86ca935709ac14580150a1a0b2c2258233111a54e41c945738e0215ca480c62f0c66017a47dc4dd0a7a3fba3a9cf2304251a5e0fb800685470a8c47589d704d512969dd84a487cf42ec1234399911a050432982ed872a206c30942a393a20a141cc853f0546019421d828b06361024109869905da09ac47388fa85db0814159829710de0b243aa8753053e0c7c25c8697199a02d417643998546019421d831b08120f9c3a287a31bda09ac1ac83990c5e18cc02f81df1dfe00e427f439987321d141f382a30f4609ac1ac8ded00ca10ec18d90db13562404032843b08120c6c145850f08da271c0a181d71dfe00e46cf49c7858a2234032839b010e16ac45c8c1b03ae4caa4d5d0db00ca0c6c44683871202143c04385ab1172194c32781d7037648e2480c90105150e663a283e705461e8c13583591bda0b1444680651356271c1c980c907322dac163813b0286017c274855b08da147a4e3c9ab0e8a0f9c15187a304d60d646f682c5111a271c77f8d61036e23c409d92090285271e151806508760a2c2fb831a93571d141f382a30f4609ac1ac80651bda10ec145831b03be26aa3d1c63112ed0a8e14587a304d6271c151827111a20c6c20489eb887641d2151c7a311ce09aa12cc259054628624e3c9c70f470d6447987a293d3014412449e785e616224f0c3b71e0d275e47983588f47275c204831b04260a2c43a82c9052e27843d189e588c220da3d1c7a305d5278620488f50635277e479829693af236c1ac49cf866a07e2227c44f1eb90f9e1f388f307ce0d644e3c8eb04d50f9e412828505160a5c1f389c7139e14fc1028285104a0a5c1f3828b11ce37b434c88db13ab09ac14b82850636424c48849cf939e27466f688e70da9273e14288250a5a084c145874503ba273c77f81cb087a1a444e88bb700c9274614b828b03960f9c849831a939f0a14412829707ce0a2c4e3c35904e209ac468831b081241d24d5ceff0bed268e0ee8300933f0a7c6a84997907a1c1c6e280f503ee2cd435b87c708922d7c51380c100660cba288c3d30c2614440d449819172183a4bcc84503ee3af24bac4090876367a4b6c285087631324b0c1e3063d257638387b703ea0a9c37187f90b421ada4acc39d073e35ec10249558ae22234036494da1260a2a49bcce5050924b677b8284924f1c1c73e491d86da091a48dc39d075e41e41354915a08e2092487cbf9104924168f690788e4f417477785bb20b21c9a017c7051086280c7a38495005d24066b085f691f741d413848f5887613fa478d0b519fa0202472c07501020322469c3c5139602fc1a582fc8f43198c32f801486ef049c1bb472da08e0a5a2fbd093039504ae1028023080904a643787a10f461cb42fb812b025227a23a3cdcf158d1cde5528b8515450b3e46882ce8dab0a2c1388747037d172e56c874715a9106e4b68aca859f0b3c066874505aa236c986435985161d2413842cf8e8a210406682c311061ef439e82cf0f8a106c72f823f06b243d21a7cadf29c209aa167c74511061ef439e82cf10820b0c619865d01aa00544ba85351f12469c7e686e904ba0c5417d40cd8076237c526820511ca1f243e38015069e1b6c066853f068a234c51540cd840a033401d834f091e293c24d8a530b96236c5a1434f91be00ec41e80cd069e1b940fb853f11b6297410288e51666295c3e4937d10a21bfc2e18a4f096e1cdc1bc434f807623943e487c7002a237c52682050dd61c4c36a8a4f069e234c5048a2a869f00ec46d870711be0d3a472c03b107a237c10288e50dd21b7c0fb86eb2785239646d8a5d00760334102848f09361e5e527896b14a5033606688db14b9033610287d711ca295c46880cd149e1bfc9be879725b10336530803b0e0e01940c080cd229223b641e902b01a9239610288e516661e5e01d88df149a0814198853f068a03046fd8a2b0f2e10748bc48e59caa081246bc91307d5181e5998a5c8077236c01d40cd8c0e298201dca5911be081452e88d1007601a459b403b840a237c52e8a5911ae2394525888711a2081446f8a5d14b22104066803b166d23964688a6111be0194471d3e111c3354452848dd9b6a294a46bc53f166d19ce38f86b68c0f187c52845af9b6a) (q (ReplayFast.packedGroup 6 0x1d1402886d506b209ac14582710102091c05288d111d60a5c18d81cb030618c44528267104a47b4148909f04910a46237867284cf072c3c88361208d060e028835904d60a2c1388081048e0294468831b03961e4465440a58e8a0a8c02886d506b209ac0408183014a092e59a870726ee1ada10cc31b048e1fb465441df8c6221fc10e8087103a22943298f18814b234438286b306361ae4237846b0fda029446888eb104a0df4396831a814b03044409415089647b4452839511ca18c431d840b0149060e02881df06361fb404081830daa0d6413582190aa2091c1258ca90c61092e412874520f247b423788791952139210cc05103be0c6c3f6808106fa0d6410c826a825304a414b41df80a20d64468826a83071d1415180510daa01e4138808103be060a10ec63110fe26020efc9970e0e25e20c1c24704920a2c84f81ca8103014436a835904d609c4151828b0e8a060c0408b3503961e4417581df12562094468831b071a0866475872c83bf195482e81d10d7a4eec0ef8d32841307e405982f30b15077e28a88d12591020623d849d09222344138824903961bd4040418380a21b541ac826b05461d14468818304ce077c17a8f1d0f9612845f7801308a21af410e82190412076c4958325049603b4148801485eb3c749b3427d908e474413e41df88f623441458495091a072c17a8495039611ec0ef831a85eb030418d884719d6111440e8dc520b9099e3a282a300a21b5413382eb8bb606c2133c18300a20a8c1ac826b0daa09c414588d10636169413388eb052d09f6a5f832884cf092459a81cb0dea07e44238cdf03c609ec1028267104a0b2c19780ed002a08f4495426792b24d020c1c05105460d6413588d106360a2c36a83e51b6e060c13385f684f707741a593ae84cf211c4c8882319e2397c6ec41b1908e1c7c6e2905d0b7a2f8c075418391a20f9418d8183092a17da0c1c47b11a20c6c138824916ae03d40e540518426236c14582a311e60a5c0c181cb00a2239c133827d06360e3401c81b1108e411c41282cb111a20720d8c31b04d61d54004827b0aca48d40fc88470d220b2440782eb0d9616dc0d88015092227a2175c61f0592170c2ed8319049109ee135831b052e0024164826f13ae09ea13ec1cb051618fc32b827ba1160c6a133c183051623cc473829711b6084c0e582470636424c18d83f107de09ac00482c904ce20dc799891284cf09ac0048460836b00e48234199911a050c309408199d60c6a028c8e71bda0a2c3a281830546236c18d803911e6020413d805081031d1447982a311b60a2c0c1831b00720e340e585550102066435c86bd0fce1c5c12480790d224eec36390bb08f6091c01685408333060c46d831b0072074445c905d05d5020646d88e704d60c6c01c828b10de1bac35b844d0102371405040818dd61ae446d838d06360a5c04081b5130e22e4102818da106084a040c8db0636206c4098e2d065d01463a282a311b60c6c40d88130306072c1458051002a06340c58329065e078c66f86eb033101460c182a311b60c6c01c828b10de0e3440d88171026072c02888f3052e1d14473827b002a09f413386eb0fe61c5c823882501024a54785832e8103206c40b88130102039c31a81bb065e038440d881321f20cbc34380ed044109fe6a8821284cf236c18d881b102e204c35c80810e5a2094472929504ce0f2c1ed427d91b638b418d427b91b60e3418d829704f6104448a427b91b60c6c1c681cb0d220a5c13d8249208e209411e824709023354473881b102e204c35c827f05120a3413e880084ff1adc226922b0ab611c213ec39b064e0bd47f5427b9036204c2ae87170d6e113419087f904fa09fc13d43219036204c144828d04f70cbc0de80a0847b206c82e823d0379060e3a288e71bda0a8c38085ad00461ecc6b083e7063601dc42280510306206c13d86db21f20b3c9bb9261097a0c845fb8686859f19642d1868684f7084c3a282a311ce37b4380826b108a1b94677838f04f622e20c1c7450546239c6f683e30b5a0b3c03a808100461ecc6b08051166a01dc6dc88450db61124060881d095a104c0c18390895b17c432985ab026a44f40c2832e87cf0a8c3f4802287c7239c6f687451dfd060e0c1832e84f709ec12342cf91ce37b43a282cf1dfd0c8642284490b421b6c238832f097a19aa167c2a30b5a1d1415188f311ce37b419083e7048e099c109826b00ea02041ed82d7175e075c16788b9063609ee30f827a87b701dc1ed83e3059612b21f3c7010ab231c42b9865907ce3582256c44b25110f9e076884507ce11c46998bf087cf4cc46d2846d0896442431a43218e02211440b88191ac212b4638857301da196436585c107ce0c82256cd61095a112459a44ad84ce35842d688170e0212b49308e8b00be371409844ad80ee2064422895108e200cc1f3d3311b4a112c1e5c2f5065101464738050825321bc885405191b60c6c09482a31bda0f2c01c80510c9e195417543cb8f6a03d20efc6eb19d5014614582a30252236c0e5838d063619e41e582490d2209ac3aa886f00f20b2410981df0aca203c4dd8247108e06c402888cb03f106c60d581b120ba39b436741df851623cc094852111b60c6c0e582130c360e3401c850d1bda0a8c3178901095a077c4aa86eb07cd12b6135831b052e) (ReplayFast.packedGroup 6 0x54f40d0800929d217cc01f871f024a294c2e382ad07ca0c241f98025149647cc508820300290ab60668ba714c5066e0cd83350be61c7c15643358216030c19b80cd14c60cc429f918107ca0fcc52583350f0a06841de836e866b53a4a9e42ad8a7e23cc085853f23021c8c01f85e91e5223ac3c4419b8186042c19b80cd0aee298c010819b20ea54f2092c5e3007e11442508125002a03a40b28a1083370334531877922f9042e02c80c30a7e0cc4102833505ea179408587790f0a09ac0fc8745095a068415687451b26111a085c20105ea002413884090bca030c102833503f2016429f8331034e042c00a82a507c6111c1f2907503363fec14543e385ea08042f287451b2609aa0cdc8af115a18fc3c7879503961c1c18c91f5167e07d41238813102200fc37186411f3618cc307410b840209ac17a85e50e8a364c29f80c300b2081419a81f905ea17942048271040209ac25e81a70662131c0858ffb00be15dca7585171dee33fc412863f07321a1c6c385df048d042e29f83310186081419a81f9034e016417a85e5081209c4100800904d612f4223829300ea500c1f1810b0bbe00b425092490335042e123810b19ca32a441282038c660e62085c79503961c1c3c7824702160fcc454882502664dcc1ca820f102a1b7c78d848f26ee080c35d410b915e0db431f8633026a184c0b5818f1172042c38a44bd8e8a12b64bf84a79a222092250c0e308a3178ca1c43db8f9247d21e5c03f0e3e34621c8c5170abd016629f88df00b1037601f8079090612442f180dd09ba0a4c2a187e0840f03fc0e54059866214fc02c9181034e099ca9e85eb040e15dc7fd811b064300fc38f85510bd23a1c2988e7a840f17ac02c853f11d646042f282672a7a1024395940322a6081c02f94eb0a9e17b408d4207a30214fc391811ba9d217ca02cc4090bca099c061853f066209c4102833503f2069c02c8bf51ff609ac2bb87ed02361f2c0e59153040e017ca75854f0a2617b42a0824908f6431a103c40900ba0aa41e584fe823717941338ffb0fda2fd4004853f0186081419a81f9034e1024198811b00ba0aa41e588ac82371c1c7fd857717ea099c29f80c3040a0cd40fc81a704e210242f280790662017ca75854f0a26146c42491530d0e177c38382710812091c03d85ab2526396c08d820d0c1e204435d82071d7908366d488b880b314fc0618205066a07e40d3826704e210242f280770e8a0cc402d805907220a4c475878904d60f8c2288247041a43ec2e1822303961c1c1908715061200941574223935a0a74319864f09e60f6a106c293007e088c10b820d049212840e586f5204d12863df80630dc5114629f88eb04d600240618205066a07e420485e50bbe0f9c0e58795115a0f941f9882523e6391c15791550bd50f9e383849d1f890f8e1388745111622243978445104a0fcc62f902706da18fc0e58319048d0e4629f88eb066214fc061805b040a0cd40fc81a70bca0f2c02c826704e2102400487890722255c1f14391866214fc061805b040a0cd40fc81a70bca0f2c20483e707c60c86123832106da193a190c7bf048e030c102833503f20e442f4832087231efc123853f0186081419a81f9034e01dc19890fb007e0c861b68633111213cc1c8832087cf19541f187bf06310f8e61781ca87b716ac09d882487970f941f9844723e620921c8c8130c1d0d86279873a864b017c09d8612864337945a389db1172240430743198e0e177c33688431e3607c482e860a855f240445c82a389e60986327860e820b177c66b40c3818617cc14282672a7a0bd42f281051b2908b6276860e840323ac29f4105a22a0a12074ca2101d1030e14291810a7e448414280c30aa2099c01f853f0bd2322c19888a7020a080424180e314e60054152822c8403229c082828504ce14fc19880c30aae23ac2f4803f034e049464586090402098480c871f096e08ac0e88e0284c300fc2f48c8b034e43ec0c59293018e049438982610dca19fc02f8813102200940b38612840300fc2f483310a7e069c87d8609050a099ca9e80c3098608ac2f58db50c6e1bcc0e88a73091e0aba082c53f06620a1413380c311d6154401f85e91916069c151801501c6041418c84a70401041601f853f0bd2322c14280c30aa20cc40d3826711d60a8c00a80e3020a1c4c0f884db055e11ac33f9508820b00fc29f85e919160a1406185510662069c13388eb05460054071953d14e61bcc08285ea854700fc03a81f503da43ec80c832102e1030e8c08267007e14fc2f48c8b034e0cc417a85e50546030c03a81f503da43ec539817111d635d4190c48d096d030e01f85e91916069c061818b005a43ea061c5e9007e069c09280c30bda059c18c8a2104010c662f481a7007e120c0f8848f055e43ea151c5e9007e069c0928c8b054629cc389848304c2137c87d88eb0cd6059c28c861712010bd646f853e854717a401f81a7024a08b415488eb1aea1c7c79484dd0456137c02f81d1089202da116c22d0e3e0a8a061c5e9007e17b426e84d702ce1c7c0618c8e854723ac6ba426791e614fa0c1c13b010d029696c85c912e6029451e4129848e0d0c51b40a586862cbc520408186862cda028c213051601441ac826b0102091c05281cb06c223440c1888110fe2094475831b0c8209c43c881288307)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102a14ec2f5053a2a6a212c9411e1a22aa19bd12715090c2628984fc84c313bc13042f590e2190423a429d95b229b456d83ed20e9089616181cf04490a065198345152d08960f78a25065608940c482810849083e010880f0d4e0b649be420789e6183a100c88909da1d020d0cdb70fa20a24434419b911a0ee41b0899d12fe00540a08d42824b04ec0618ec7028503761f98c748187222427a873a81070fe461f407b8ec6071c35340598a7e23cc074853f00b2237c18d405981d2084c074819b041e080403d80590a3a17bc3f68051084e0024061820505660684407407b81d201643f680510aee080413582710336083c061853f06621c7c3918427007e020c123807b034e17a479482ad12023a1c87d805f03964a6c0b2829d07322092041c1a701ba049202cc2f506120bd430d82070c7e03a41008427114e00240cd820f007e0164061853f06620dfc3898483048e19040d385e920020cdc4448e8721f64a4c0418613098e0e6440988c1013620940f883f316950bd6074820104d609c417a902d0bdd0bd6100820f01d201640cd853f06620ab41358271040a0cc40e58c23104a1c7c391803f034e17a479484ad00be26b41908125048d081e074820104e2109c004820f03360bd4241820685eb03a4100826b114e066c107803f018614fc19881a70bd2400487d818903160bd430d86870aae0c241bf87130106131c02f85eb0c3e357444480b710490c26107819b084e03a4100826b04e20164061853f06620ab40e585eb0c3e0a74256882485eb083c0cd83310a7e03a4100826b04e2109c00482f50eae06fc156820685eb03a41008ca304d506860d082708553178c01f913708a10a6677b8824848b08ec903897f0c064562107c20104070bd4074826b049209c4061820500b2066c29f85e505321e3c3f6879503960aa412285ef041e080c2ef8157061211162ef8703133a41741334203849209ac13887570405083e13582710eae210c101c2470406083c25343078bbe099a122c707060e1cfc39d881111161cd4493902b04890aa6375844509e20c1c39d429988121794074805905320aa4375844509e209ac0048c370c36111c30f8212888f08343078307a7761ada154c29901d209ac0048271040a0aa47bb84090bca066c29f80e904d60024164805901860cc45c68ce5104a12dc2238307121218a42f54447896e0b2421584ab088d12de3138212895718943ee84ad00a1111e47e87e2855310242f280e904d609c406182050bde1d5c3ee826b0eae002412482c90a8e0aa444a83b712120c1e5c688ab136622b2154c26b00123dda14cc0e904d60024124827105320aa46a485ee855303a413585e504e20aa43ed8ca2855303a413885e5081212dc061820504d6066c29f80590662111c2f582a909560c1c27f44ab8aca12ac36642a983961c1c154444781d209ac2238270896f03a4102826b184620940cd853f00b20cc42568446853303a4061820504d617940cd853f08120024124827100b20cc414c86eb0dea13c41548446844f07440f882268553072c1358c23104a002425684b1055222aa258c1d103e2103a082c5df005a0412154c63f0c82091c2ef8105a0ba0414421860a8533308c412842b112601443ab81bf095a2e3445586450c860a62136c2a9077608ec13644ad834e121c4bf84ad0776131a256c88b034e240425084ed23e602dc02f44a1911651d486f80151172194c3074487911613cc0a690df055d0a66449875f00ce24e414c87e288c72e344c94447994e15da107c99d11121c0c39d84f309ea13b44bf801523e6083a1f1c79b13150d863df836086df18fc3074287850e1cea19bc03f090617a494d90fa855b069c2f482ac850f13b402f4267805a17fa074c0c3066e14fc07488eb14c103a606183370bd603a437588dd01d217ac0cd80c3066e224406682672a7a53a42f98483050d03a64488267033614fc0d380c3066e54f42f5833129d217cc2f480e914a636d42e482ad0c2103a60d385e91d0e4004066848301d204941909164866b0c8409240598a7e066c479805885c7210c7e28f830b75066e0619181139e08120abc655093a18f4a1181f120b9042e04e86a480b3055c17a80590336042c2f7853f034e177c47582e304250c26a2d882485c709c4004826b06fe3524421861b0c3e15c432685b70d0e12741c840d181a6034402141578a7e042c17a85e5018601642f782050336091c47584f104920b243a2800904d6080c7ec8ca3112a0b8c3568d1f08c6055a101c26b001209c416482030c4618947ec8895120e0b8c35683090d4e03444de430992120c243cd87991c46264a184ce6909620092101c26b0012224a0cdc53f11be042c02c853f066223ac0cd837e834312a416485630ad2159c1238483090e072a085c059018614fc1988337019a042c10091650337120c01f81a70bd2400487d929b0316066c6f384c726d1066e38986870106155c263878c816f04ec7b9816b117202dc08dc4f5010d042ea9e85f329d217aa02cc0c302160cdc0668a6300b2066c3b38f312a7a46047fd85eb034217a408d41a18a7e46040d0833104060ab601f8e8728721c54701848f096d080e08d953c833714fc061810b066e033402c88f31e5d01662f580c302160cdc0668a632302016429f833103361d9c3b88ffb0ede) (ReplayFast.packedGroup 6 0x21f43a28b610d4a052c0ae8019108a136c40d811b01810dde124831b0426091c38a829706ee180a26dc2050492091c2e285631fe6162c0fc80b5003207dc1ab85bf09b60c9a1bbc63116c21c6c4128205073e08142e285631fe607e40d1858b01520ddc0b540198d1a1a3c10285c505920a1402c8d8b1b9623dc682801913b90b5e1238715104a0a5c16b83d707aa2dd414342d78c620924138821309e211740df82470e2a21f43018d4f0e8a0b5ca048baf039e22e216bc71b104a0a5c14286a50d1e347c0e182d724ae03ec12842d785ae072448c8ce51bd20f8a38ac36d0daf21f431887150dae194c3278fcf050e00541e4813b048233f43a184f505a50ec61d8879195a23d34589474b8bbe4eec236873b28ea3ba486f8171005a14f42dc473f90fa18c41c384ed25891516326871486b721f41e2835a87630ec454c8a9729d22a921d8c5450e7e0fa41d88a8329d22a022f7c84710fa15c41c384f51bbd0ec63a582810bde1dbc39f83e50a8a21f41d882cb00da169c82e823d002a3b443bc937887630fb41d8474b850217bc3b7854508821d2a3c6cddd10fa19342b883870c2613b43c4c13b00bd1de642387c10f7e00540768cbc8ebf11044e9475585960f144698d1b1a9d1b5e3e087bf0e9e1b5a3a8c3eb13991d3e32980148e7f151401082810bde1cfc1c4d047115a21c41c083888e97365496c88510dd60d047e38a4e8e7f1dbc43e878f0f2a1cec9dd873f1ad253f239fcd69158d1ce63b7887d01860a1c45c87358272184a397c6750fc51c5631886d71f9e179236bc7c10f7e00540a085ab09da1cc448245ef8a8a0a042f787150dad1c8e6c2883320ba2dac12187388e3721cc1c4471589e2274ca74917b05e61b7e0878a688cd7192c33589d88db715942338f848daf0a042a285ef0dab13c486646a78c9237a4335c941071118068de9255031218022f7c5ef14d619ac4e9810f05e519ae55684411b290a1e43e8b61050d17be278917a8bcb18c42f284ed09ea47b402f819902763dca2a2c28115722b2c2e885450bde38740bc45ef95723b54565454595962ae414085451de20b2c1a28341148229741e287f10c722d722f2cbad04391516565854515710e063b784870c62180c25084ed23d900c601887a885030a041458b0d156e2c1c2f08d9485030a041c085e50bde400c18d460390fe18c445245ef870217bc30184270c6a0e32301c281070217943c986030be118d638380f51e3a0a3c4bc46039d561e4ca748fbe8bdf0a041c085e50f260df42f785f1922a0a5a2f7c37d05020e042f285ed0dfe3aaa2f2cab915962a942538b1303c21e1c4568271141615163648ef087030e042f244e995a2307c55f438193a6110417984f126fa0e0460f8a9722f60d045348095149d0e069be8a9922f60d04535809514a10a0644085ef05020a2c124831b04e21fb443784e9070217c42a286f5039619ac165896c8a8b0c6c2a28427071a0b2c3354545840a0a2c18d8271052e180c16587ed04e2092414580510e961f743ef824904e21514145886f0fda18d2335d2271c1d18d61098565059222b407e83e5137e457c31080b513cd17c61e2831b0be235ec21345f1878a35ec30144e9850217921c3c64d0c620e162b8860e850317c41408ab729d22b22140c5f10502400a064c881114a377431d80c88703220432686310ae20e143098381027647da140c66b0be217bc440886f0f260a0437594d50dfe36a454b905d282a2e0c53442818be20a0431a4385910218c42b882ed20f2183c30991ed070a0e1c0a084e509d200540de81988cd717c414084f10c6b17cca7484d5149d17ce52884d5898e4df2140c5f1050213541e285f3152e45ec6bd8a688be753a41e28a9922f635ec535428189e217c42f785f329d22a5c8bd8a6926fa0254140460b8a5e234a2f9ca9922f629ac9be8345012a28d22f8cab9159617442f98acb157217442f895148be7297426388508bdf17cc145831b048e09c46c3837d0be60a2c13882490c0617bc440860b0dd61bd40e5820d2829182e2f9827105160df430185f3063609c4124824705161e4c30590bb0395182e2f78881282a489c45c460393d60c6a2f9c5f30882180c2e988508c0717cc2f68603270e1bfc55b8d87155d18262638dce8c0717b4a6a86eb088217cc2f78881041a505425e42ed91022fd4450813b05d917de440941511720b2c3188bf5114204ec1ca8c2d0c9e3e242d545f38bde17cc18d824704e21fb4124828b0bee2dfc0e545f7995217da2ffccb103f117de1e288810f4613f43c092271c8517ce2f784410be34b6426ac3c511021baca6a910910ba077416a84d51c9513f627e87a28bdf13c42f285ed88824b622f5c34d0b7917960df828b049209c485c82128b7b3eac05f8e4a833322e40cc45a39542168659b8aa48aef21dc540455f856e1fba2adcf5111b220722a3d42309365032275c4eb0e75049609281410f5d150e1be8a530c824c82298ca4f0bae28aa28bc02b068a4f8a08fc357023d097e2e9825e8a2742840e544fd82762fd226dc0e10c01135e205836d23fd131e1a0802a898749f493c86d70df23a5225ec05910a112de83a828a8957429427b41bb83761c6a253cb1307d22a3a228ca3706da291a205d0c316250bd64218e9c846f021c77d86128193220411b8b6f0192)) (q (ReplayFast.packedGroup 6 0x5a4064818720ba45ec0368a7680df2c1c55281e104e2007c0378187258e45ec53b81c18cca06ee162860a80df0f14001801f0bb6220424a816900de1bac2fa848319ba3e4c7e58e4a82d30f1416289770f4619bc064905d16a101be583886f003e000c211806f15ea2c1c3458d5280df0f14162888110420bec2de810d069a0e5c31f8474803f000c037801f02d2172c56d416980de000c00f805106a6131c6e7841a803f0df400f8dbb030e023414b831b042606fc12382050516158c13887ed10de348c0e58a1b12fa39041e78fdb03d102360468a9b15b64be456b408d830e05a200fc37d011a0a2c18d8213037e1474123820510de06ec2b18297101e0acc142811f03f202cc19f8ff30d42007a0ddc2470426158c4378271052e348c142811f06f237a4352845f10de1b0425490751c82304c1f289171dba250c06384890b3d02360468adb15aa294c0bcc6f909a902360468179158a064e3048a5682f31be40b4cdb50be502369108aca80df0234037805106361fb40df8247039605a465487a282d3108c0c389a9078a0b14440816880df023403789771bba061c1e282c526fa0cc4a2c4173910a2b2a0b4c82105f60d8c2de406f811a061c97381871b760f14162816900de2b549be833103fe0bea037c1871b7636d41e28ac500de07fca04416988461d140c383c5058a220457a8aff22f629dc50a81c3104217ac17d408d800602344bb87a31bba08641e282c50e2607642fa82fb16460d8c09e408d86fa023418d8271096e0f948de843a82672b445898afb1c9a2b82093caa5153e04660888e54811b000c1e288810e2617d42618713058a0d8c6ea803f05f6418c478826901721f342478469032501be30a951680070ec414b831b04e201bc1c681cb0f2a24541d88281052e0c6c001806f071a0234123876f018a081408c876f1bba228c33c866f047605340b98089103648fa08cc213070215943b7887d1e8a246c8f6811908ae1d2c104411990fa3d040e18d3703a2476c14240c5858a0f144bb821f02e5023613881cb0f2a26b41c0891480df0a04001808d00de04649dd80c482331dbc43e8741029a437c6ee8e0f07063d12062c76f1ad1023614080030ede0ec443e808d087635a49dd873b0f7e092a046c24706360064037c70702f100661b6838080070ec410982710636092414b82c9050221f427881bf0032000c1f2843b07e20fa41f78847104a0b2c7358ddd0f1a1d54438806f071a072c3ca8dcd0e8a02342e182f301ca0eb419781bb20b902362b2887101fe341c321862111ad000e00c83b1037e084c22e827106360a5c1408003071a072c3ca808d208e20944c6800e811b1e5488d400f90fa18c42b883870f1a1934309820709ea0f1c11d8141002a050c1698393051e26d2001c019076206fc109845d06360a5c140887d018a1c6c4128003040a0e7c046800f0232170c1798157021e0a14099881b20ba07c469b81c3038208e46ee8127114904ce42194bc824f0e7c15a871b1bb63e5c42187410e7a13dc3e0845304cd003e43e8631001d02361d880c5052e000c18d871b003206fc109845d05021ddc5b08ddd011a04642e182f302ae068c0878391050a4244343408d85020ec4102882506361c6c0468296823308142b28133021e04567be81f8811b1ddc6ee887d001f15c43268613024e3d0a001c0c500320a0443e8119011a170c1798169022a000c1eb83d50c7207340ef800f0f82232c19641cd8caa1efc273854f1cb1003e421800e822b0464421887d114a377431c866f022a207482e8013287e08e425541159086206c08a416996c20f5c05e81a31baa0a8466b91ce811b031400c83b104261174140887d02d202345d7905d03fa34840e683d71f562df20e6d05d114a377431d81d32255023608c88250636084c43e852d050a0734452839d0e360232007c1df0f8200b400a8267033a038c82e800f031d077e421873d09d6082c79091cf0dd22074956819d059d02360468f98839b159487841698502006408c83b1042621f43bb8b610eea51546ee83d70aca11744218169239e126c22a8731214e35ac72241699086207482e81f1039e18f40e0830121aa0e4439991fd02c20b3c6b5411990fa18c42b883870c9a1cfc17a861309ea04e45b040c5850200641d881bf0426117418d82970a8a046c03784090266170c17980c50a8a21c442181571b121112062cb6103461ddc6ee884302ae0e443438659005a31cc0fa81cd172901be43e82cb03be01bc3bc899d0e0605a4016905d072a04648f683c9018a13ac81041df9086104422587bf093a1ca431e4133840a159418d887108120a1402c82b3101e0acc346868f0aca162c36d90650035046e421887d058a0f141ad8d850e4641741218d6280330ec40df82710636092414b8281048e00641f2843b07d22094289887d108a1b5c0378ca90f1e1cec7cd811a80df2114165887d16c22dec7238395072604cc03787330482005424c811b9ad6384a00cc3b10492091c0df82710636144c1d8824706360db41d88281063609c410984f108ba06fc1be82d700321d643ad82490426091c10285c50ac60b24448858b016a18b42c340198d4a046c124831b0426091c38a82050b8a158c43e858b016a006442284db103603047a884f503bd046e1bb82490636084c12387150c62) (ReplayFast.packedGroup 6 0x812025c003003e012402a809f00fa2a64555804b25b217540878a30809700ac19880fb19a2120c5b08f1100961cfa03ec09f0232000c024801f068a03a40bc807d021e291a03ec12702e600843ca807d208e05ee0878a2e80fb003c438807c82f3043c28b407d80fa06ea0b9c10f147903a604f833b003e01241988119000629f407480fb018a120c5b08a7302a71cfc3ca804b90e2227416283c512ee012c17d415182f61d92099c5710c9a16da093c12702661f04016414b892a2642099c12704360e5a097c2cb108e06ec2098411002a13ec07283170289049e24a8cf11cbe41740168b5082330124552809f0d920d041a281cd14b9027e001801f00924df402ac5db0dd6061c24a8157167626e2007c78d0eee003a024c0490265012e0ec8ddc80930df40248055052e20940259046811b211438981f7013d012e02a824700920df400f82710f2a072c3c78297104a0fa4001836d0c62012c0b98205011a1a14062ccd101f5012e138879b0f320a5c3538913124a20941f487950f1e06fc062828500961f6421981511eda065a062c1cb0d0a000a025c2710f361e6414b86a7122620941f1894104260a1441283e90592012c2cb8f3a809724642b1815307d60e8402584670d4a162c356868f133202bc0e4405580920df402a81270e3603149e38ba6818b03148238a84818b3efc8238e4d151d01560018055158a2b549cc8af1153e1e3c342806faa0e29c202ac05502322a9202ac055030e480c6da812e80ab1e3c001805515b62ccc19d868514d90156001806f0c2a1be402a406f800653bc6da806e811b21f45b0828700ba4b12037cb33068a0cec51a811f14d501261be808d048e031403780488247084c123856306f217fa024c205042606fc1388297003e000c65486d7030e072c344814b067e07e49318003003e32a419884050bd200fc091817906661b5c0c3863112fa21f46238dfd08f6078c0f4804903560f7445c821d0306193c5b08ee882f317a4318887d04de2f9c00a863f0aa213cc4668207043a2d8429d414b99521b5c0e5868924c60b2465486d70396064c2548c471bfa4d744e082850596052c1f7829516da05441d581e0829725f4654817911620f9473586890c624c5c0ef814b16c2017c2ab84ed0a3e115c0f481ad0d5105e648988070b2a05e20f0c48b0e5d077e4c9891312120fac2338b80832725f44558e411826244c48b8c4726ba16542af8179a0fa1d42037c0c5011a01bc14b40c5811a091c138801f00061e3c3ca81cb018a1b5a0b9c685080903160e5836d0d0a10ea046c08d024d02f6276851e80df007c0378871058a0df445683e507da39ac5e08ddd0ea9023604680bd018a05cc0c98ad482e71be46da8b330682294a062cac502f2294205ec01f00de21c405e8ad50c82031444f8c2907ca0fb43aa8a70817b023400f806f018a2d841e282c516660cc41a2833b05fa02f4516845107ca234a037c3c510fa18c43d1806f1a9e1ccc09d90b4811b2b6c5658003110a01540c3406f878a0b1443e86310f46353c3bb813b0bca33f473c864f0029007e001801f011a01bc14b828b063609c44129127084e21b41c6410d8ae22d42037c10d04be01bc555410d82e6043457a8ac514ae131c7d28b371476120c578410d821a185430881870df2120c4b7410d821a077c01081791c91077e3c792c703831254a71802d105d05ce01081df0bb605cc37581870df2335c24a882f19ba2a3c7c9863f01d651ba0b9c78702e63c345518aa50042227483a884705860f942978b3306620ca492580ed028905ce3c3817303821e4c0109047113a41d41f2852f1e0905ce0108a8f02e6411a0e6c095148105ce9638a8f00421e1c212863f105d05a64fc8fbe811b007c001816902660df40ff837d011a07849c3408d93c605cc1be81cd011905a60b4813382660c6a0b4c37d003e05a496385f10412061c9734209830e05cc10492c70f0e506c823948b280e2a12104d2c71f7d05a61be801f02d207fe14b81d38fda24520b4c37d003e000c0b481d303c31be40efca9f12a639c20e9c1c1039b1e4c9be92e7068a1e1c44e9047023e28ba0b4c00315962b6c02acdcf154a0cc4364834502b6290200fc05506362c4c57d86f9003e174c9be401f80aa2aac18d801f00df01bc1a2833b148e025453e406f96262bec599831a80ab000c00f888100de03240c3805500a213541a940558006220400f806f0192061c1c685db02d2073414b81bf040a0154198833f080a07e4423913511950156109828b0396286c4378297258e0e342c88d9f19fe390421d83f107da18fc32583bf00aa07e20e6d053039a2a7ca0f8af0839b21bc9638d9f16ce0f9431f8b330662145c63c805882d3061c138810d89aa2972064c4950bb620bc66e87130cb200b466b8f9329c60b4ca4780eb051241cc1cd406f8006007c44082c5078a04340c3806f0e8a014439b87a30192476c8bd949080df000c00f810d071a4b1c0c3806f02d20a2c83a83e5037610ea0b4c16903832b2496c937d142617e20b4c02102d22a7c8bd81c114e105a60109075078a0b141f281bb29ca2ee459b81c3164504361e282c5110205a421181cd10420bec2de810d1cce13ec78b93d120b907360b4842304d2017c2ab851b0e261082037c3c5058a000c00f888104e22a9403787450f46))) (q (q (ReplayFast.packedGroup 6 0xe4738002807b0504329861280330cec53e400f867629a437e8a708007000c007801900920a5c18d8271009602841c6803d10fa1dbc06285ef0e3e045c064403d8142072c25480c5040a013c01e8824809f0fa425b403d851621bc028830504260b242c883731102046c09b81f9096e3eb41f783f10f2a3eec03f890d122e240c4a28923124200f4059833f0572157c06c84e1020610b40ca87e1012618742a4404b809209c418d804f03961e5421d8409052e003c1c4804908761024025404f8032003c001804f02aa03ba050c5db0e0a335c06087050dba0282024c12f0092006400780030e3e031408c887d0ede17bc064cdd305d603247c3848d0922376c27b411982d218d40a5811902d2058c0a941698bb60cc428b80e511de00fc2d283bf024213ec246809906d5058e59b814a82a74b1c0108aa1208e2a2a0a5cb13154a129c0a9412f82d201640248003001e006409781550ede21f42ed871f1b8a03246e986b71bb6228c17c846b25fa058c0b9814b20ed05ce01f8b1a82d3000c0078049025e1c7c1e841558ede21f42ed8f470e0a1254421885b0f7e374c66b813308de13dc7c3412f8092357c00c800f000603bc097805901d2054e3c38d38825f000c007801901de01243c38d5f0df603ec69c80e881df176c7a38705092a210c372876d173241741c7807709f603bc3c08bf51bba068c2994049801e000c08b800f0032000c4408049059602843e781370a2e04bc5688b13160a134c523412f825e052e59b813f958e33dc52c412f960e04bc57f41378596457c20888ca825f422c31f83bf024f1864428411b8ae201b2050c705092a33bc7074049800600642ed800f009e028402480588143013c05080e882332cdc58240a3966e2a82050c0a3009e4b1c59b8afd29ca0282064c8a51d6e1ae2051c04f258e2c1ca7380a190de2e9a027c8810006032400c4049858a0f14440871f0df607744d180bf139642d467e8b6b1836259c9118015045206242dc84c1240a392c35f4019801e000c1be801901420124051804f02320a5c18d8271104a072c38d83e9185d0466001800f0032012405080a3009e0df406285d3098e3cc472440a386fa028c14b81d30635028e1be80a3018a174c26392c71c91031638f81dd0cee35ea024c00f0006045c00c837d001e000c08c831b04e2091c14587ed0092072c4d680c48233028400c800f0006028c3e780ab898e294c52885c91b69028e19887050145028600c837d001e000c0508297063609c405588250232013ca4c81ca82330c6c14b882507d209c41be84b68157028412382710636003c08c8381015626b40e541198142091c18d801906fa003c00187ed19520a2c062c86f018901261238ca9009102860509034809f049c02741178ede1c7c70383d881e7055433a40a180320df40078003014203cc08b8119023604fc093c76f10fa1c1442286b31ba611bc2358f8712c613da08dca99158225ec5414119954a129c205411781e6003c05080190006007c08c813f009f18c43b780790c0621f438286b31ba64bf42358f8702c6030402788b90c0a045c67741198ede1c7c6e28b3711722b1c09b804e81e70284055801f017b04fc2ba40a186fa02840b48d9d01420df40b482bf017a0cdc56c40bd81420df46e781688143220400c800f000602f415f80f31b9e2b643c98871174e0f9409f9415166a3b742bd848f014103ce001800f003202f415f8049027d0316024863116ce506c31f83e505da180c14891ec817b2b245658ac10aea361c024c5f70189006600780030032016437d80fa80330df4024831b04e2091c21d8285003241d4145836d001e1dbc43e831b0e360a5c00186310c0601e438f8dc525fa22e40ae90910c2501e62ab846f0179006621d831b001e006421d804b84e212dc18d4049a06a012c38d832d1abe003c024876f10fa000c44e88610f1e18fc39d873d01e6135c3828dd3238a30147e6807909ed03ce43e876f0e7a1cec318860309da13cc12e805f0e7219cc0b1815d136a06dc309818f1ba6204c07984cb099a2332025c0490156012c074cb0500fb2cdc589404b809202ac02585b31549012e024800f070202ac1be804b027e01f2055c00f0ede000c38286b308de0f6203ed4e70815012e1c08871158229ac320893c809336f402490350f0e22746af837d00960afc3c9936c80972b2483a8aca809340d4024837d258e012c59b801e80972bf4a728d9e80930df414e804910de4eda024c003001e1c14024801f009601f466380aa818b180c46286b280fb2e0c535404b93f21e4c7978ad92a0a29d2024c63111020b141e291b509fa1e8c4e58e4319fa1dfc60d8b6b002613e42d5401f857e2b2a007c003003e01240258297063609c4007807d024e0e340e58795013e08140978914813f0a5c19f810f03f101f60078331009609c418d8049003e000c02c80fb018a120c5b081530395003e025827106360a5c001801f009201f4093838d03961e5448a81bf024e072c344821304e2003c4388565025e081440783051bfa0adc43880fd1f7639040f4407d809609c418d82970006012421d828500fa209404f8ef50395027e18d871b081222b4412828508121e3ca92814a80fb012c142843b081209c418d8003003e01240078871115a0c6c14b878f0f2a072c08d814b12c2) (ReplayFast.packedGroup 6 0xbc2021c003040a06fc1358043055b1d8c1da81c71fc1010e00181bf04d60814406831b05720adc02182ad08be119c425801b13350ab6001820511e60a5c1598285056a209413580f1111632bc14ec61b0c3e193410f82a0803b1d8c00e40438012091c2b1831b071a072c3448f3301160a74221856305920acc15b82b9135e010c2cf845f1fe6271214ec00913f901363778c0880970134483894711ee152c22d847d096501260248ac5008e2b1c377937d05222942024c8db008e012c02494fb1b8e2aca092c13b1cea0492024c00300962be457d804715e20124156829d0baa28ec4798a9f01b229c42da8e30853b0a7402442ad8092012c56a85c705390a862b8864d0bb61574343861311e61c82025c0470092012ca7d82a080ff1104a7d92d88017000c005404b8012012401080470aba01fc07c85e90522012c2c882ad05761bac377803f01c2137c539845710a223cc5508d3d09721a7c34d857d13610aee1508048855b000c58186ef05430a449be404b80920a44023804b0dde373c56b404b9812012a03fc049008e01fc15086ef19ed0a8660480c191e6145a03fcb05148e1bbc68b4049808e01fc0248dc7149d0126531804700fe23740248059181101262ed807f14c6211c02480e5052a0304479817918110306004800314c202ec88640499456175403f92d8808f236c00480030092084c13580470182210c2ef870d1f8a0bb47c180510575097e30f8f6a8183000c024831b042608141358047048e158c15085c30b8a0924385855d01820a1412f87ab007e0d5447984df091e04441ee847721060baa12fc00304d6147441640c180060124109824705421714124870b04d6011c422825f0f560b3c77c87c5091e32240608dd7133d0a8600180090092084c123856306fa0c6c10281bf04d6097c15082ad00b20a1415988f3052e40944168fed1fb61a340e3804500350ab63d588f300060024135829716a632ac3a2861f057d0a8612f8049048e0c6c02382d70aba17a438587ab063600fc1aa88f309be123c21d83dd08ee0db4175425f8092014412bc20511e60a5c001800916a609aa024c8db008e097c5288ac515a20a44024828f20d62ab2024c2a10b86097c5288ad1008e1104385855d00921eac7f8803f06aa23cc53584df091e04441ee8477063e016c0f1900d1d8901260018ac108822b3c010804904ae29ac479811107da20b42c98c5e8543097c528829108b1097e02382ad05da000c00482a10b8e097c14882ad004217ec56a8ff111e619fc088871d05660ebc2be82e7101e1a6c9be42ed90861eac386902b1b1e0412175c8891c290b5e42287ab059e2bcc75f42bf91120d84061849f018233c415f42cf908a22243d5870b1d7e3ecc24781fd01820afe45c90f4855b000c004804704be0a842e185d1055a210c1478abd01761c347e28f830577443414a42ad800600242e393f50bf62b543a688f316a60442150c25f053b0a4442842958c9a15c42dd429191e6131a12bc35704ad097e023825f0b8e17445298a4f051f399c3858f1f1fa21b8212fc04714ae4b6442886fd0662293c02c825791e6056a023c8db008d015e37e8aac808f095c42180470636015c3d58ff100b20a143868d8f1f6619b482e81e3172a201441240578006011c109820503f202cc135805100ae0a1425c89de80af011c0fc821304ae15641798559040a02cc001826b11862554267404784ae097c02c805708b2011c17942878c1e13d40cc405784ae015c81f82f304be12f2140c4f508a9015e12f805900ae02165da8a3a80af0024140825f00b2095c4218057017612f42e182f3092a44340994057800629ec52282b3010a15842b2864d16a2015c55e428184be01645288bb514550436326810c84bf095c2ac82f304be0a044b98a3485033fc42ac94ad04d309a405d8973147e45cc51942698006291455e834300ad097e12b855905e6295c3338a4e84af095c12f820503f20c6c123828512d2277a12fc25700b204f212bc00311e6095c14b826b040a0c6c7448ff100a10976314884a84af0de428b88508013000c004410b821606fa125c057157d08ee3ca893684533bd44124207840e1c4c24a88430cc61b4a10fc5711ee10876a6a92d884370914279814c8433113c0c142119d9e3f02105c5710f420782104d2d9134e0824428409190e63bd44028f3b05760fcc04842099c5e18da103c57119ba210c10881fb1f9645c40ffc4f507a507861038613028200520efc917140a42220e9cacb0ba22ae20e6ca3b09062aca0e4c50303832b2c30c85d109062ae20ddcd95165e214455a86c5014906de1b482ac80ab015427841ad95923c2483a41ab86da0f94630400391d6000a0cac5651ced064e28784f682d307141734163a1720922073c8410cb61974513924a813739bc0ee80e7013502c6420834b03ba02c469093ae82ab0b0c1a5867c80072344001412f8f5604ba0a9c867153d052e0f1812f9086463208bc9750635040e8e780b905fd03bea458a8b14b2095c5d382750fd5038656b8a3d01b31c4446540c98b8e031e56a86ef15ad031623d86ef19d50286179885081270cc428b85bf01c216b2012c845004607dc7e8832f223e031c1bc802480af174402b4047905e011c0e0407fa30e295a027c44110a1012e5708cc116090126564868b1589)) (q (ReplayFast.packedGroup 6 0xb6600488ac85a3000c16842d780062c2a167c00314f509ae001826a8573000c55442b780062982156c00314890a760018ace8537000c588427580062c0a134c003163109760018abc84af000c56f422b80120dd2101c00307bd0736001878a838f000c57c41c58012224a0e0c009112906e6004889882ef000c549416f8ec6270a0b4c8890c1d040681281011861051e8248a46822b1054420927720a103c641e871303f6106447640e5911a0d8459c40d78f722a5a023c003155200845498d47056a0e7c82389410fd602bc13a852b126a419414d403d911a00f2022c3ed122100763868cd710861eac77c902b1b1e497c01691710b7500060018001003a06fc022837f04e2000c004826b042619440324045808a011c02c8043803a06fc000827100860812023c003003a06fc135800104e2035c10240458006002400e81bf04d600041388757042601148868064808b1b04000801d008a13c4023840906fa0c345e2404780020074138804509e20c6c1098205037e000c004826b0eae0b2417888b328b645540238297104a04342808247050a37ac6098462808b000c00e81bf04d600041388205008a035e4598296815f00240b74045803a06fc0008271042608140018009063609ac16482f10086011c2048285056631b45c68044808f00247ec875d12110116004899307c6149c7344043800609aca2d8501104900760018001003a29445628acf159637dc3ab8a9906463444541401d8002010c00e8a57098e338457a937d0dfe02ba00ec001008600740c3804509aa0332022c003030e13548b2401d8002010c00e84c709aa13c437c8aa5008a047c2418660808b1be4093401d8002010c308801d0662016428b815b083a4332021c8df0006011c0228043000201fc6708203068625940834047800201140c3937d00060004022804300b20d0c083867109750116000804701ae2acc57a804515f5035e00180470086000406b82030daa1da420e82f304d1035e0008047016b13c49be4047808612a403d8047015f3e946e781cd15a901ee41c8058808f0004428804716660702024c0030371011e42880011666140a021c00114c629740218a4f008b17446ca40438002297452b804300b239542ea85c7145619c4529404394ae007630380018006011c02481bf040a084c0e58001003a01640218249013a1bc42e2824711e6027c07840438012007402c8049037e011c0e586890426081402188f3052e0cfc0fc80d90885010e2ae801d0002170c02481bf008e072c344820505b223cc14b833f03f21c9401f84df08ae1aac46d831b008606fc0e586890d51007646d8003001200042e1804904260814135801d04920bcc2e2824711e60a5c02282b3050a211c07290450529012e15a82b3104a4124142401d80020124109801d11e60116001820504d60a5c14f82e90b02141a00ec049008e06fc000801d040a0c6c12b804380061bac1598285056a20942ae85c3042609ac3a280510d3e23cc44582970086043c01f8357028e23ec38192d521060aba021c003042609ac66981f8803b081400e80090006072c02182130afe09ac5dc82dd1131010e00182b70572084c2c1826b0ec61a8c42583b705dd00760e586890d4a08140e58689003a0acc14280430d520e340e5868903861c9401f835506ae08ac23d91068087000c15a882500a2222c1598285101a084c1358379053a163200ec2e10d51000602481bf008e072c3448213040a0074124809d0de2010c46d800100b249742b085630aca091c3269235003707e419f89de8003000c0e586f10d1209ac16487d7071a0c6c02285690ace006c5dd81c5000238840e382ad0c4e242a00dc0030fae0b24135831b008a15942b182470c9a159c2b48561016607e42918eef050a3a3c05980b50ec61d84484801b123e0794187830b02ee035a022c6f10d12341c4f086a50b16189c3b180af08fe2eec0e2804a80871bc4344804305b21aa2021c213101a162c37882e105be202a00ec8db008e01240e58213040a06fc1c6831b00860cc402c801d008a15842b18565048e176c423864d0d9604cc14a8eef091a12440fc80eb002a0cfc7a48407052d0116001805906621a24109820504d6045403d8044822b000c13581150b161a7474489de822b02a405981f90bd200fc1aa80d9024211ec6d88246808b000c004826b0426011402c8305040a04542c588f3053e4b4c44a411580061a2413582c9016a02cc17289090d5224ec2c28caf068d0076001855d03961a24109826b101a0adc15c82d905b6007437581150ec61aac22b88f3052e0cfc0fc85e901b221240a341158006072c344826b022a1a742c541158d5609742c4401d80060b6415c82b70d12084c13586a9022a007442541158006203416d899b04d5010e08a8049008e06fc109804300060024102826b11e60a7c44a869f05cd04560018009009206fc102826b1fb2000c024820505660a1415c82b7101a011c0df821304d60aec425816901b204520b4c00304d6084c15d82b9056e20340df82131096162c12382b3050a20341c68213015202cc0fc85e9007e0d541ab812108f636c2021c38d039606fc0218168855b15a4425858e82d3000c102826b055a000c13586891f1a081415d82c911e60a7c15f85690ace242c0b48000857f002468e42bb8012) (q (ReplayFast.packedGroup 6 0x9660ce81410ca601dc44687010aba17a43fa88cd0d0e0b4c3c2862f12023f9c20982590e1e13e41e9932911710a9e15381828557204c64a88b884b3098c12c41839fa20a244468701041a0aac00a81f512ba2e2c3c28f9b0c66060a155c7010aaa193c15582f18efa2402155c88d0e02111c309813b0f090a9e47985e90aba3f443808c4306aa00fc24984df002a07d44ae82a70d6a0dc2144c70118e215c4326810d108622348408015028200f41e9863312024eec3c29482832f065c81a819700020024380810d02362afc52385d710a1065e0048197109a0004380810d023614c4428419791e60a2415582b904ae05dc199839f1282411c1ea82b50fd610c42958925032e352c156419781f2065c83e829c85570a2400488f30002013c380855d051b0c74428811107d21fac82382930f1e43dc68842898512002208dc5711086177c08d428980021c044288571021a076e42185c305e6046e3b68f83052900260008009023609ac102831b0396084c479829703b6091c2b18e31050a0bd410fc2cb111a1d9c092848708fe112c00a8fe71ab2240445c803c83b7046c13588f3052e0814004800108ee0bd208dc00902362c1456888f3201e2aac53180010c9a15c422c885126fa3e9455f85c30dd6291c2ae821f119a0d5401f8a7d0f0a1244794805f0556076c3fc84d103c60a3487790af060e05041f282f08237046c528917702360adc52c8a510012000432688f3149a11dc8c184591a26293c515821f134a13fa08dc001023621442e183790882157438b811306aa00fc327853d1e5223343be805e823723cc000869902362b1c1448ef115690a2655082750c9a3e9451e821f037b0114539411b88fa23cc08d829d06a606f4778825c837b19347d282ad043e0f3c1c882ce823715c4326847d11e6002408d81bd08b2214455b82f3246a21920dec001001223cc23e811b0b2222342ae87171f4a12241e582a1147e18cc480879d09fe45443c282ab03b60f941f683ef07e2192c3fc86bf145a148493790ef0faa0a2423582cb108e0cbc0de80ea8797176c38b855d0ae2193444683ca8913176c38b855d0ae219344468a31079723341aa803f079612442468f291b72017c1e981db0282050c3fe801482372a64264888d09fe0fb408d8a6a890b1d1c56b447d8002002423b847d009d11fe3d8904a88fb1d9c243813d022715740894477824a223432685710c2618bc319882888eb086c480445f88be2ab2004c00100122c14568831b152a116455f855d0e2e23cc1b28aab1b9e17a4570864d043e00fc4668a7d1e52017c6e481db0556078ca40400980120814234c1cb04262094479804688ab186c22a43d7856a0fcc67282ff18ba0f5a023c26b074a0a5c15d8c0b07d2411c057843105d61e9c35740098012013c00480010aba1c5c479804708cf0a741eccdcf04ad011e6488001063a21442e1837902220fa44a09047085e18fc3c78293119a4992004c7d711e6011c00483d907bf29447788a4e87b31f5c4798047001232442b8864d0b220f7c233937d10a21b44179923507b1119e2f3885087bf1f5c47980470012000444487191a1d011e02382b6801323cc0048a5107be2932231c61b19650f7e00085db0aba19346898a2b079623342378828801300244798c910bb61574326859100024df423186d107b20364423813309221234930882909f218cc2d587210d0d0f6615a8d5f08d229cc17583df07b2192a231c5db0c9a118a004c8f311124df4000872b1922176c2b8864d0b221f5c23184671abe11a45398aa107b20022234c42707ea299c05783d688cf157438b8767245a176c42381b10d961ebc2ad44638aba2a0c7d29261145e2334414446194b2293c22fc6f71811115642388890ae21934151860f011213d42e080ed08aa03aa22ec27508b70a7412e84598dee491a0b0c78502c24642119d1f300be08cc40044558f5e26d2228c845111a050424280130a21113e84982d688871d140e2443f884e29a20a8d0932116054466f42a391120a8a219c64518e90bd602882f4885b07d43e084010482415a213cce50d862012077c2cb108e407c09694be8013002407740838012020a212c00917190ac6004910c81ff002407f420f8012083a001c0030561108e00189d48843000c30b434f80060d3a20dc0030af101a60018068801b000c00640ad800602b220cc00310c51046004843e8817000c50b4407800614da202c0090b310fae00188f880e7002403943e180063f5a1efc00909690f66004870887af00244ec408b8012022a1eac0091bd10f460048e40820f000c08343cf80062d321e4c00317790f1e001850c878b000c28543b180063ec21d6c0031da50eae0018ca08743000c4ad439b801222721cbc0090eb90e5600184a287230024626438f800617f21c4c00320310e1e00194028707000c9b44381800647221bfc003170d0dde004844286eb000c700436b80064b3a1adc003125d0d4e0019350869b000c1bf434180064c3219bc00328490cce0018d468653000c1f0431780124392187c00908c10c2e00492c084e7002413942ff801231b217dc0091eed0be60048c1285eb00245a942f180063fa2177c0091e650bae0048c1885d3002443042e780123522172c009101d0b860018c9685bf00245d342dd80122f2a16dc0091155) (ReplayFast.packedGroup 6 0x2ed4560419581a6000c0008701031b310c59a83571bc6384a069c07511e6034c004818d0a8606540278166832b0ccc1b68256831b01d447980d30aba01d400080030e0200242a1834f051a059e0c6829681a740d418d40a1904a08143a981f8800b104c002407581a6000400188f302ce01d40ca80a1050a09ac102829703f2529410940a18002000c0b380750cb220bc050419588263c72069c0010006059c03a8659105e0bcc42880d280eb01d4380828f244e04120b3c0010e0231c44218fb480070024001826b040a23cc0a7c2971a5e084a07ec2f504d5035e847826a8007000c027800311e60024000884d01ae09a406cc0fd1555035e2338dbd029e36f469781951c6229ac09e80318e2e15742f4811306aa00fc1ab853d1e524b5402f81a30641000e004800101ae00c458282590aba1c5c5688bb50006291a018c03107be23cc00480d90201053e6978ac681b300c406c414b9de20a72018c8f3001200c40808a588063000438b855d01ae002401882b7053a000c7d282ac8063000438b855d01ae23cc0048031149a2944001814a8063000438b855d01ae23cc0188009029e176c38b855d0006047460481670aca2ed47188a2c82cf29ac18f83ed0d8622da08ec2cb108e1b2c076841329864172001c5db0cb20674071803f0d0e000c08e414f8bb619641d58a99176a28c40ce80e30d0e16e4001811d0982110c35b411d9e524cd408e40d791e6035c1348a631556002407ecd2f15a1035e06b846101ae03f476b885081fb035c06cc8f30062002422d80a1026e117c2b288510ba22a5c7188a6881af000406b8a5111e6293452c803101fa296c06c814b9a2628aa06cca4d01b2332452440d7800223cc018800901ae04040a582b9053a344c156414b82962ed46978a30829703f454c8ac92386176c54c83af01fa2b241418305108e052c137823d1f76422c48b863f126216dc23d94c70d9d052e2ed87170aba005401684910fa606c423587e50612150207ec5db0e2e15743b3888b032e1ebc916873b0ff2005429a821709b9035e000800911e603e438b855d0952164406c83550922005406b80fd020309d45638d2f154103f607e83cf089d03f642880fd1a5e15945518a670d220acc17240fd9532260c53585d91c620c7c4a4856f0ada079447b40d78ece48b2018c031040a11a418d4031801223cc0a580d704ea116c06b82b711e600c414e8fa507b20ab432c85db033a038c1df803f065a047472d818e81af23cc0048c9111c203f4479803102da0024000869910a2170c6048101029e059c2ee80d70dee0fa41b68aae82cf01dc32c86cb01da271a0a7c14f037a2a820a7c167181104064288c910952040410c814f0b2219044a08110843332446a88ac6829f21441fa8fbb121a252c6a885d881fb23cc10c800880630024018826b0592081418d8825056a0e94479829707d2250407e9047204a3fb4618842f04a2053c29589070c4632e2018c031054e11720b9ca8b0dee2a020b3c6f7087d00c601884670062213401890350062000438b855d11e60a32018c009006209a45318a9511fe2b42018c5db00021c5c0188009054e0adc0bb829d11e60ae4199839f086210bc7d2819105260ab41aa803f0922123479480150842059c0b981ed03a25202153c0310c3623cca53410181f2175408041978e2e318a018c031009e00c415388f30062065c42882f318123b5c37b82d3152e1ac482342d398121bdc21386de854f2c1412ccabf08b22b420cbca8b150611645404031806221344798031206a04f42f480010e2e1574146819702ed00c600488f300620adc4718a4a806323cc2ed800900620d940008219032e32444288d5102030ad454c8a3507d2040210cc1771506187c20c403191e60024018814b84d21bb45684031800223cc2ed80090062052c0cbc7170aba09d415c8333073e1fac218829303221a1c31f908b05ae1d9c3d784c48297002400088f300623244604814b0c7e25046a88a98829723cc2ed87170aba1a1c0c881a30f0a052c42387272652498402f414b9abe10c4550842714cd00c60bb8a8b150629fc2b28e3101b22992004c00100121c040cb8205063600c4446828911e6096410c8247052e07e403b8653028225a414282cb043e112c2288fe7054e24040d44031832e00c4069c1f904d608143a988248063065c102803102da09ac41282b5063603e410989e111e60a5c1f4907f1282052c8234031832e08144128001001200c4069861b11e60f1a0a5cc310a563682069c0091fa2065c18d80010e02034c0fc814b050a1f141698014829741a4402814b048d0b4e000870118e2091c83482ab81ea0a12069c197049200247e8820506360004380811b048e0a9c10985630b8a034c00a87c5050a20140f18b8b231a11ec7cd881106de166a069c26b0546014468840319fa209ac41283a506361c0436086990fae3d1c12382ab050a0fcc79d880501a623cc14b839b08460bac5b68030855721149184197800200240cb825900020a2409e41a98282194c380803d0b56204c45c845324c212c40d442a78e02083210cc1831fa21c042ae82a705e20862153c8130f5a0aaa10ccfd1111a0a9c00a895d29c61d9c3c2877b04310a9e44691e30c9e09840f8819884b323cc4468701054e194c0a08259041a00f41e986330949))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe18d8795059209ac0bd828501fe190c322816703630fe41c8417b8e3e03bc1ff87d308d63bca0acc88b0ae2193448080fd0649012e09f8591004a084c18d800304e2072c3ca834d040a09ac4b2815900960a1412486f502f6065c1ac828b14361e7c17f864b05b505ee135831b059203fc321864502d310940b3c1b7132503fe07f831a827f0094040c2130636000c13881cb0f2a0814135882519ca0a1416d82d906a2211c31f83e5014e289482e8cb9099e186c30f835909ea05a203dd09f051501ce3b9826c805f035c446402591be01cc0018025053600bc02c807b027e09744b58256805f0094233802500e6000c14d8001020a21dc12e4025804a0164017808114a6000c52e80730002294444d8a4f0dfe36d2040c02500b200bc039807b0102069c0938000828f0fdc2194025804a00bc09e40078e0e21140fb889b02122cd47288ee5000e200c7cd8995232a194c1e94025805e009403941278e0e000c422850103ee03d40848b35223e3b944af8449203600541f08329140d00be017813f00b100be017812700e60004082937d0dfe28cc5da8aac820b210c41784950cb21b62017c00300e600040d3802f028e049c09f810510ee2afa082c073020a0002017c5df108600ba082c5df0042120c38383e702ce05ec2bb897f06464df437f861f09063544653839d156e391c216810482f7339406e878f0c7e0c620b3c48314d23f9453541478bbe01cc00088430ae204cc14a849b093a05c413383690e0e0a9411341278006049c00180730002210c0d385df10a2074c017ce670e0a3d1c24a821510b600bc80d898508de0e1c1708532827f01cc094c02700010296382883d14063d1c24a85e319321f1c334905e81030d0c0018129148225ac5194073800601cc14d8275056e029404082ac80eb211c2ed80750b6d02960018073053609d409f8001014a095c362896b04b904fe0018073053609d44b280a580b22cda039c073014a237c58240a580e604fc02c8a59068628f44b28167000606c4000407380e6059c0528a530de616ba052c07302ce00ec531837b14b61bcc09f805925b2043c8c28a2a80e7059c379813f00b20d0c052807302f6051c46f8ae10ad606e40dd8afa83731bcc3448757041d051e46f814682f704fc02c807302ce1bcc0bd81b903d21b142f641e986f22cba0dcc1670de60294039817b0f2a000c654839482f704fc02c83ff0662211c0778ef3144a195424b905d127e16da039c13f0686059c379805900e605ec0dc88df0377291c57086c5190a2afa0dcc16700e6237c54a945b15f505ee4b2834311be291a039c0a5027e0d0c0b386f300b20c14198802108561e54000817b25b20c5c4d68fbb0c8a04a454286c507ea2abc489893500e612bc0dd407384a601cc3f1417b8f2a0dec37983050042211c0bd92d9062e22dc1fa8fbb0b8618fc32283e5144a41742db847b037505ee0bd8a8c814b04fc1a180590006019405281b9148e04dc00081970d8a21620dcc13f00b202941a1816700060dec0dc800103d22cbc2e3832283d304a40cb8ad883730ffc0329049147e06e408340a580ca04fc1a181670de601640528a4706be06ce2b8864d24690296032813f02ce1bcc02c83050042000c3ca80a503d2085c10c86490c8e4b642ca86cd0d8e22dc13b81b284331e5418b421780b204a43628aaf29d22b020f4c7950de6008499183a125b20c5c1fa819505f216540ddc6cd0d8e06ce0d981e8814b01640018571108e193491a80a50b8604cc03a82f28373222c16581b9120218bc340821a836306c40dd41e5911a0eec1228e47033106e6326888d0ae2184c09d820b01fa0a8c11941b785f60e5c15d8908827f04fc0b38b37090906c62ee86c50d0504fe0008167166e4df49548159027d067601e82a30029059e0b3800314ba067402c8343148206c4362821c8363000c0b38092833b059c4284197911a0da40d384ad0ee63fec48083bd016d05661b481a702b1065632483f718e9059e00180010a06000c30c8369034e074c0acc71f066a0aa2095c841189e003207ec571045903060018cf88127061c96c40318f1245b2015c275166e0a6a00dd4d526f9000e001805900361b04479802b040a0a5c095833f0f1e1ecc7e887b7061a07e418d88cb223e0df420989148057000c479805900360084263802b0126033416580230ba62dd4525401b91b6000c0608205003603f4060824703960c6c102826b000601644798297000200c40ac80511d11056610982490e3226ec444821f1a1d030600180c102ce03f45298a5900060164000803102b1059e148800281fb000c02c8167040a23cc14b809f813e03f20bcc3a90c4a52a20b3c00311e601a602c8179098e01a206cc1ef196d034e3b387af0ff101d624684911d9e3bca014c7851d06017a001c8db0005002630f81b880070004001881f0ffe00841be8409071a09ac102831b0ae603b44798297053e09fc38082c904d61a643eb8289052a046c41285c303f20fa410980b3057634442c580510a120954395802880070024479800304d20364531400391e6002406988f3000601d4004846702ce187c42885c707d5059e5608fa91531034e13581670409009600081b7009d000e03a800300120004069819506f2065c165870118862cd46f18025181a0c6a0cbc247146e) (ReplayFast.packedGroup 6 0x1bfc5278a63056e21b47a389a51ee9005e00384c7003e0a7400b83d8804f0b2c42280f503ee2cd46f1847b1341005e001801f0536000400880170dfe041412e401f800e131c00080110006009c1d78043003e00bc00b86eb206a2144220818111da39cc9fa402f805e153200fc0430062009c00384c7003e005c428867f07da22dc3ec907e8087009c02180470096005c37f8abf155a34bc032404b8022001c26380010e0a125442885c316761db2023c0430062009c00384c700021a6400886c10096011c00b404b802204140004043800e131c00080110006010c589907710a202940e940478dfe01145344043914e00c401383af000e131c000869900221b0400194e7117e29da01dc0f5166a378c78e401f800e131c00f40318062001c2638011000600ec08f804e8077001c263813c8063005c01886ff000e131c01d8011083a21b44c48850807700444368aac8063001c2638011000607244284027800e131c54c8d9d000e00440018aa5002e1bfc54b8a9909063e945184017800e1352008c0070022019401d8017029e09aa012c8b3037d005e008803b0006005c01380110076001c0328101004a004401d801700ca000c017cd2f15950096008803b23b2005e00380110076131c02140118006001c1c6801104e2072c18d8795002e0044012802f042500960088205000e0a5c04f80110636000c0e5834d000e08141c68213008e2094012802f802209ac00382970396000c138831b048e1e5410282c9071a06dc1e8897d05f2264a012c2cb042609ac003829f052e081400181c10a0e34bc1ac861b111a19342b8802f09ea183a008c003000e00c4012804b00d2012c01280070a7e004406080010d3247640de4069800e14fc051404b804a001c29f80110182000c57f8aa5159629dc71884b90afa2142021c0030b4500c65318b0516264764555402f911619340ac820b033204fc0ea8eca804f09d48ec829a804b000c003802500d202aa012c003004a02f400fc003003d00960138003000e21449be8b371dae173455080251a2628f2013c00310a218640e980258002001c0018137021e046200bc43b05b10046001802a800f237c00b801100b2009418d802f048e000401381091136001c34b84e3233500be00b80110252016200bc8df000200940e5800304e20c6c1c6802703f200bc1238379008609244d680170062209200bc6f505de1e545a786930d2a01ac7c7801680870094013838d002200bc1098379048e072c001827106361e540008059060a010c41280f3013219041e240438396091c2b182ef059209ac04589c8805f0094008802703f2072c001827106361e541c6800100b20cc410288470086012c1ff80ef144a029c32a849704260bcc82e85b7016600bc06b84970caa032c13084ef0f9632ea025c025071a0202021c01100b2211c012831b066209ac1e284ff0c7e0f9403a8a2520b9009e012800304e203e40088059060a0814164826b08560d1c10981b71275004646f801106fa10241c6802700220e3402184088023000c012831b04e20814164826b009600440488127048e19041098141050a039416d4141804a0c6c16581aa827f222c7d04127804a0044000804b000609c41028127042609ac18d82c9004e0a1420882db0c8619140b34127804a0c6c001804b000209c410282c904d6084c013828501cb0acc17f81b707c503761588212816f455410940918022000402580250636209404882470c8232a406e878f055502463838843004e0a146728be11009004601280b7048e012c0008003063600443f68091051609c41028501050a084c67f86490c8e0b240b4826a816f012c000802500060c6c00887ed012219342b88843111a1c1c28080b700ee2d8c4b1824d02860f4a05bc7070ae2210c4468b99093614440a08143002a07443fe4091804a0c6c4128ce5050a009c44d8007034e049a008c00100962224048807323e6004424380e512fe11d41cc401180e647cc44487731ff624040d2813b02d602dc0084091804a04fc12380010096000c18d8271104a06547c782f900ce24344998923029a0244142414d81ea04240fb8007223e406a09fc0010096009418d82050b22032c412802707ae0a12025c003004a0c6c13881cb0096091c4d68025000609c418d8213009604fc412824703960d340a68249006300c403d40738c5e0542018c271048e0c2c31f888d04d6065c039822112020544018805f050a0694111924282a31dc42768487094105360128205000609c418d8213009604fc1a6814d051603cc0e5869105660dda079c025000609ac1ac84a90426091c13881cb0f2a0814164842b050a1b141bc82ef02460b641fe82730fc2101c1db83b501e50536012800304e20c6c109804b027e209404c834c80f318bc03c4099911a065c039890100f247cc02f81a5027605ac008cf732156004404c8cfd033901e63b88078827f091c164826b01ff065417c89c8819719340ac805d029a1dcc27a84f312fe0792025c13f06e6164401282130636000c13881cb0f2a0d34102826b0856012c0fc81b906b20a2c06582490dea455450d82db05b2054421283fb0c95032e2c8831b0f2a0b24135842b02f603fc14282b3057606c40e083b501960b6c325852511fa189c0e241b9842607e4059826b00e605642b2861f13ce)) (q (ReplayFast.packedGroup 6 0x1e00380370092009400087b30e0220f40829548804b001c0248025006d012600e81c700922ccc14d404991b600de00e80370536012412e82690dfe3022057c001108a0d2c0fb9255083a223c020822501d5012600e8269000e012405782cf066e119c7a3878f072102be000800702aa012600e8049006f007401b825d029609a201bc01d04d205dc003829d1b9e095c3738037105d007600e80af021e001a055c0ab0389043e000937d10a21bac2e182f3088204267e2810583ba018a01ac0011ff60f343838035045d04060e987490bc103e616a8000816b1c0406087ab07163c0c7ad8f211f9a04bc4b886e2803b02bc00e80b481df2ebc000401d91e6007405d80af26fa03bc89680f5952e1bf454f40f38ae21c340ed40ef95021bf4544401d815e007405a404f9e262b1200ec0af009e001c42187ab0e1a363c82e93a9003903a6300800081cb00042b8888910864022065c63f2321025e00080c3239e222439d84ed0e7a032c02f836b0472025c18040cb8186222409a89b50271029638687ab1112210c2b881af0cda42046c7925f0f4245c445d85bb031e19ec309403380020d24161803301960842012c0a5004902be0008007015e1bec01240af815e001c070848300490386428937d0a06185459985c715a9035e4448483040d006e389801a81a7000445c81cf0b5100ce00083490586211444480cb1d9e1fec2d891d104fa26540fe8015117200cc0c581fe819b036c00040cb91120d82060d3ff000102ce7968a82815f001c38580af0166009405ec0010aba17a437d8363007e4cb426f851b039902ce00080af000e39d46688024815f001c051802481570eac30f94fe814700042ae870b0bd20d8c01f835520c6154c24780a30172100a053c39d0381028e7e8922b002900ae00081f706961412012c4d910a1006e2fa8000800f00940158025000e006a050c095000102460e992d8800f028c09e8001000e019401280a1012202c438f95510c3e00049c581c48147000437d80908143237c003409f8c361012048c02519c10216601800080d3174414e40479be20002012c8db000f011c012827504d20dd4000802504d2011c003806900f31c6402d406998ca0d4c1cd402580d203a40008069000e0094604885129aa1bec045402580d2009402385a100f20e8c6048d510b9901e659b8a8e80d300940238069152a2aac1d18d5115a101a60128047010a011c0348d5f004a001c0488079074602646a888c6813331940004079800e011c0348d5f012229948bd807902e50246000909318ca2a8a042c7831515009601280e900020094023800700d2357c056808514e621ec8bd94d51062022e56385d5147902160008025008e01a46af80ad000e2cdc60494d50b9a20c48f4408180021bac50040258002011c0038025160a2aac568808108b2344c55f8831148d0206568900f155606cc19c4025808e01a40128aa1158e29cc040950715ad0206023802515422a2c1d18ac700d2357c326946d08623bc4428861b03222ad42e1917e804b0004003802510a2110437d837880fb1e3c1cd407780021d9c44480c30e76473c40e88b903ae50dc35c87172775009602380691abe00842c88077004901e60008a7f1506344c4188a2e804b0e6c84982eb273a1e9c6e8802480ef011c0348d5f000e00843b388890c9a15c42c8839b05d20bac3c787a701861cf439d864b09da13cc0b6801523fa08d4035c9010e6a017a034cc090dd6001c02dca0100010166000855d0e2e22243b380791eb6107c35c846b00be075c8dc88b9055e04c400a8d4101a5014e2b88889004d011e0238b0511e601f2008c001069206cc5b2864d0022211c16181dd1cde04b413d92ff223a02fc6ec862f011216aa01dc62f00b6222401d84ed009a3fec774404d80ee193c02985aa809702e409040478002302447994d501b6214401880458de61862021c827000100ee02e88891ff613b48d5402791d20002012c0af0cd5001e003802515aa373c5624025800e34d424240078076001c5788a9f166e4df457a86eb29f6000456288511a26011451d4007804e0094003803b1abe05fc0268aa1158e0e8c9be818729f6176c2ae8d5100850116127835480872a841d1864d28da118c218403b80762b14000885126fa1754a7d80db147500ee013804d10a200c60008ac71dae175406d8a3c805f000454185e70baa036c517401f8366222400f82a10c6639d2012c001004a2b1404a8084804f34d458240258b2234d4563937d030e53ec5da80e0803f22242b888470bb61b2c09982950f5e124424689b501d5005e4798186802300042b888470bb61b2c90d8132800f09d469a81c68007222407e4001802e001c102801f00b2004414b833f03f2000c138826b000254a40124001802e0814003801f00b2004414b833f03f2107418d80270001007e00b826b000e0a7c00f831b04fe019200fc007002e0a5c135801f114e000c1be821304e2081412382c907aa0be41e88166804f004400b8247114e0df43838c430f1e00bc412818d04260de42b18026805f001c00b872c803f005c0038297040a09ac00886c1003e0a1400086990089007e0008011002e09ac20e803b0141005e0088003000e005c52e801f00b2145c08f841d0f2d007e00b8a5122ee005c0088003000e03340008a5d26fa) (ReplayFast.packedGroup 6 0x334499684df00be24041ee807d022600c4949812101521c9401f85e90aba137c22b80a300c6012403a8bfd018d01f6326838480eb028c024812f0191018e96c8009025e04dc9be404f800206cc42f8033888200ca00ec001024a0072019d2d9004700041b18007058a1baca7d87bb1c2500761218f7321b61dac10040098002001c16283b92a560004003832301b6002412e88f3183d002646f800111e6036c00383230012274c00e80bb0561007600080070646036c47983b90b8611042e8813f108610b40ab830712fe22f2004c00111e6036c4e98001000e223419180db11e6170c22085d10c9a15c42a3813e800f00040038331003a00cc00480fb05862104031802303ba39bc6bd835b02ca0e74101826301b2026c7ab85cf00f239cc970402380c6001c0198009021e013c97087570045018e0048033000e0ae41a282ac804700cc00e80ab00c9002600080330012008c37d800700ea1b2403192d90dfe29a419d8a9680c7018c01980070ba252c419d8a6880eb000400480230df600740aa80b1025900260008023000e0cc40ee8033003a01940938719130e04a45d9874524ae0e74004806380664b7c003405d826a04da011c0070066008c094801d00ca013c05686c910d61d5c055404f91b60072011c001012a013c22089d300020254027801d004601fa027c001003a025441d88db030e002c000801d11b620ec0c392d90002007446d80950066019408885030166496402740238f66008a024cac70dde2b12019c8df003b000400e8049000e00cc07d805d02aa018c179821c80c70004003801d006603ec413805d8002001c00e803301f6012403191bd24aa405c63e8075015e017203ac007003a00cc07d804900c60cc40464063820a0f241a281068067000400e8007066200cc00c80750126077437d867d0e0e018c40a807d19e9024e003801d00660124049813725b202b636486370df2543a049c075000e007401980490d92120c278886b0266434203ac007003a00cc00c8d5f00921b24056833b14e61e541cd403380020074024800706620b0c019841d0cfa047c3af405d800201240038331058619f43af40338002012401986fb29aa013604a85ec80670004024837f012a0e842e38092806318bc32784e50b5500be019888909e600942058383009a0aba012c7bf111213cc4ed401d809200c402e802509b20074104402580020174018804901b6069c012875f0002012406d803100ba069c012802f053a307c12e40258002036c012870705aa35c40ee8063102a00d41d6851b19ea431442b402f8002036c01885df005e1c1c084402f8002036c02484e90002012406d84f1005e4b62001c64d000500be00080310092072402e802f01b6008403a81ad0bc2174477b8a6880eb000402480310392017401780db00ea17445598a690eae357431f82b1000501d601880210092072402e802f13063c245628c7505be1d5c31f8003028e0f8c1d38ca302f2188c48440038002036c072862f0005017600080310092055402e84d90036274a02ec0010062055402481388063012405e814129aa017401888d480bb012414e825d0ba2106a018c049017a0504a6a85ed0092001c03a80bd02820cc402e87910092535496c803103a60dec2f0405d8002177c0ee81a7028a01743b886bd0a2a146423691630d0e040c016823f02e90516000921f028a206c68541458002077490f8d0b24ae42c440c91cf1ff6017c42b88c928fa309c21441418002036c38f822e817b000403a8049000e02f41bf80db183e04fe1d88abe80eb000403a813f104e0124096d4d50bd901d6000813f03ba0b0c02480070662211c04a812d223a16a401685bb00ea170c10e413f8092061c09f810723ba0dfa09fc0010273036c4b2875e81cb11e414080e4817b0e2419e8106809300040038331009202f433e82d51ae220548e784490fca33d205ec00711e604e40248019017a03ec09b80a325b2003e00780f4817b001c07d870d1086177c174839b0c7e1e3c1718d8f20b9028e000870d19a2028c73a80bc827b0b3c19e82ac82730124003833102330004161870d03ee44048de40cb800200ac8de9255015e405c63e40498002001c19888f3023203ec6af80190252032c09c8719106231940ee8b2d27fe2ecc2fc84650606011c5d8844d02ba0e0440c8049046e19048498ad68273001c09b815f15422a7c37792e6826f19fc19d811081970004003812901f60cc42ef81370e3207747e393ff08ca0c0c5d983810346032c0244137800e04d40af800702a604d607d812f026752c419d92e8825f00041aa8725049d04a615c833b059d006600c8aaa8233000447980070662046415c8345055a217c04a81288233000416188f3000e0cc408c812f01d604c43778047021d04c61bc92d8825f000408c80070662217c094c07f024f000416180468233000416180070662011c000800711e6025407581190002001c4798095020a049c96c800702520d145178a350746187ca5441299532175451841278002001c04a80eb25b2000442380950b860bcc099801f08f633ac2e741198dde043e51d8345153d041612d8aaa81d728f41a28aa080d3193c3a740498042317a01bc001028a13ea012c00106ba19f200ec0010e0e08ba003c01d08ce0074012825d000e0a6c37f806910a9))) (q (q (ReplayFast.packedGroup 6 0x1c00b820d00a618bc08390e30d75014e0268009000e01fc02980ab017e02b2029c007009a001437580631765005e0058017000e223404c804d00260014375800900fe157401480ab017e33f4062805316d624043ea877c80a7001c446801300120a841bc927c80530014375800700ea018c014401781020012009c0e70017005c0098851000a002c3778032806f00dc00a4017802e0012009c0050012043c37780ea800b001c002800900a6004c00692788027014c004801324f1015641f905d02710006000877101b205a2000c0010255014e46f80058012014c156829d0baa02440298009055a0a7400280550012001c03080b3019202e40a680db21c220447018c0e80a70014003807f26fa0cc40a9937d000a0024073810501d603ec07b80530027001400980430bd903de002800900f203ea029c5cf00a60dec077c3451481039e0638006810f039c445807f009a03e425887711ff622e406c813b0222055c67e808681cf222c07788b903fa0482070c88b00fe22e4090824303da038406380d9143103863b8820080db0364445807f018a0e4c09d921280a72a84551837b1549004e4238009000e01fc0098d830ee2417406c80db02420c5472340139116014c036905d0b4e004c0b6819321bd02e60038061001210340a640559a260ae200cc01900ea0152048c13d10a500160028009055a477414e400f801e222c03f809102d606743408901004a25fa02ac88b00fe04945ce8018800b00140048054815b223403f8cfd00d2184a048c061111622e41218f731c8e18345a4897e811701fc02581f1285d021e44581e1010e306c276812e80df1c3444688430ae2193403e803d200a3f446c7819880ab136496c40338012022a005c009097d001600580330012236c02a92d906f2002400286190baa03ec5998a3a80ab002c01988db00122a6451a8acb131e2b1a019c007001201fc0308049026a02fc046400b801204c4005800924f24b64002c007008e211c89a807f000a0054004803705e5003e44584010482053a005c0070646002496c85d511e611cc5234009800e01fc007803300120e3c0bd8090801300cc004800b02524df2005c0330142002a019c06f00aa0024007800700fe008c0a98033015a00cc05c8db500aa00247db40b980660024a8c403380de001c03f802302a60154004815b006501be048806f01c205fc02a800700fe02e4443800d082a210408a8127254203da05cc0b901c3024407040b98122015400780b88123003c048818680df01bc070c05502ca17b205cc3a11b6a0dfa037c0550012003c80e80b901c21d5c54f806f15a9038602a800f110902e6007800700fe0d0402a80b9082a210408a80e7249e05e400a40b9801e407402a8db5074102460b294d480ab0244003805500fe029c0b3409180aa1d1407c8007001e01543a2807f004601340b281470212535435e846d277602e486f810125b1015602a81c501c2003c0be848309e20024050861f2a2e0eaa02ac17d0142003c0038745068201544ce8091005a399c5a885a7002905f60be80a102ff03840e280090c3e225a0bec0a1001e061c04883410e8a177c003817f0cae05f2048c00f001202443ab92b882fb20fc011803f0e4e1c0c3e192a1082e05f46ac417f801e53b400780a10712061c004917b261d0386007806500120b42056c0ad01c105ee011815282f3104c093409b911a0a1a000c09b0001039e073800082ab05540004177834200020bac5bd000105ce478800082db50dc000416b833600020b4cd7b0001059ea95800082cb1bec000415f965a00020abcd850001054e33e800082a30b1c000414f90d200020a6c2650001052e21a8000828f4f9c00041458fee00020a0c41f000104fe17b80008273369c000413790be000209acbed000104ce8dc8000817302e4000407180e20002097cefd000104b67378000824f4d340004121a802000208fc4370001046e721800082273a8c0004111a7e20002084cd0d0001041e9e5800082074bfc00040f3a4aa0002072d21f0001037e8de800081b72d9400040d9a1b60002064cbf30001031e7088000818b350c00040bd9ae2000205dcc59000102ce1a4800081630b0c00040ab8602000204ac3030001023617e800080ff0b14000407587820002031c3c3000101861dc800080bb075c000404f83b20002026c1dd0001012e0e7800080930d74000404786960002011c3630001003e46d8001000e0b14011800e8063018454c402380020d8c02340199202006200ec84308890066000888d058a049400e8062801f003c0e3829d009e0004003800f038e0d8c004803f10be1c942f4855d19a20d54018932d0252137c02f844905ae119c1ee851b21be037c025400f803201240078afb157e4154568400f80120134a7d802300ae003c30f885108820bb405d8ca2809b4b64026800900b90136026800080930064024807f15a24b646da812f15c10126392855d0bd200fc26f84570146012403a825e80ff4b64000885f001204bc09b8c08809f415412e403184d2028c1aa80c504e90066004804f006201fc57d8ad10032092a03fc00900fe003ca7d808d10a1015e02b8ac481271c3408d408d81e6110203fc00925b2017602e8c0880c722e4043819d09da18aa018c001009e001c4468363007e1c9405185e90aba) (ReplayFast.packedGroup 6 0x704896839d104a223409d80170352046c5b581508033026400ac8db000a23cc14b8029050a006418d8015000e001418d82130032187c6518007000a002c00e82130032187c4e8903f0071007646d800511e600a400c831b0876247400380050636084c00c861f1946001401488f30636002c26c85c3052e0a143a289d10f560b7431f802d003a222c2d38546805b001400388f3042600b400c4039813a3daa01bc2470b8a3daa014c029003200ce003800501b900a6002800b1fe2274200cc005006e091c01981f9003e0a1447980fb00ca0a5c18d8213037e41a44128019051600a4003800924760c3c4a78906806f001400388f3006e002c14b803900a20114412809f00dd01168968006807301940058019065a029201bc06511e6001400580f301be032c0768367089500ce002800700ca23cc14b800b0066091c00f843b006e1eac00c8889104a00e411889290e7900e60038005052e20941d1852d045500de002800704260a5c18d81bf051600e431386292476002401b40418146002a01cc405000d00de4838029800a0a5c18d802912e900ce049800a8057006405a401f8016011c08c4015909e091a005c8db0015004e896882480170014003800b04260c6c009805122a9002e002800b063600544798019051600e403c8005022d005e06c888d018a04ec05f811300bd0056002831b071a2094479829716ea001441288f3052e00ac444800b0ece005418d838d00ee1cec061881303ce13b402c93bb128230e40b6863f00d50056003800506360e344798015003200e44aa88f4802b00144798297104a00ac009c09900170014005801311e6072c1c68005048e0c6c6548005037e0c6c14b800724761e943d38017038a023c1d98014802f001c00486250c46242400282470c820b3200ac005000e0024123816f07aa264a009c00503960c6c479800b052e004c00c828b048e0f541778015219e264a00ac005000e084c00a8405000e00243138629121100560038005052e48ec0df400b800a005400b801311e6072c1c68005052e06fc18d82130016007c14282dd0c8a190c04180070012187c019899302de0ac2019c0070766023a00fc5db00fe211c023811d226a00da005c005000e084c30f8565001606fa00ac0050b22004c03f88f3052e072c18d8019002a0a2c1f2843b07e20fbc423908b0c9614a436781e3008e0c9a00bc005002623cc14b81cb06360e3405082850876005400b86450c8600140038213037e020c4c991550012001c187816e802f001405082dd0509005600281cb00322532009c005104a23cc14b831b002607e400a8285002e3db41234017800a23cc00a8033002e001400385710c9a0a1414b88250056222418d83a31bf2184a00ac005000e23cc0098033052e2094015804701a6007c022863f00ae01041108d55008e2224151860f0c2613d43908995199e014ca6e801480af001400b87250aba011c06980b111120a8c307861309ea02fc4ca8053002a07cc916832b1cea057408f4053808e06140a488ba808b001418d838d1281007e002800711e600cc14b88250056007c8968bf90e8a1152019c007000a00c6109802d852e49644124013800a084c18d88f3052e20940e581bf0d120e340168247002600142b181bf060a04dc12486f109020bbc4a0864900620b0413c4031800a0afc0df402d800a001c10988f3052e209401583a30bbe354444485710c9a00b400b8005000e19342b888890bbe209414b82a300fa184c04484f50b7205c489680e300961d143d78096805b15743928355007e137c22483dd191e183a015c00506360e340da40178c360f1a009c52d06ed002e00289e50425002600282c8800f09ac002c00b0012001c03f80130056221c002804d01f202f4643851b089a03640838031070e05d2002c02b0026002c002800909e21364019802d000e221c02480168067002c07880068057002c004800700561364063815524f900c6003804d001603e405e851b020e01fc0a980050dd612c409f402b8026002c00484d9005600b642880050012043c37c80ef154900ae00980090016136400385010411004e0038013018e002c004815509b249f2009c8f3000a00ac07a80571a26004a015c8f30012002c26c802b24f900a61ea89b680430af40f54017800e0184004807f0176023405f8172802700140048a3b0dfa28ca005c005001609d437980170535002e00980650016001400380c7002e1734010802c802f236c009c00b0012001c00982ad018e0ae4689829c8027002c0028013002e17340108029005b0024847927d015204b2014c0170042002c00294d5002600240038029005a18bc06c816924f900b6003888d009a0014375800900fe00b406c810702d202fc67e80c500d22dac2d58db90d7500b600286eb08de057a014c00b000a1bac003814100b6056407081e702ad00860028009008a00ca00bc0130012005c179927d000a1bac02d800a802f005c005804d000a1bac003807f005202ac35d80a908ae00b401085650b19008600580070296004c04c802115a2132401884fe805b002c003807f009a00a4055814b0026002407d8017000a1bac30d861f146a352c56085db00a637143fe802d02c1014e005804d000a1bac01486bb08d611bc003807f015604cc41440178016013400286eb0012)) (q (ReplayFast.packedGroup 5 0x2c0008005000e004418d800301f200d400680b7010d00360058001000a001c00180f9006a0a5c41283a300220702001c005000e0c6c00880b70002001418d80030116003c0068015081210ec00080050026001c04581bf11720b9c30d8d030135005600080050896037a006c001111200941574003800a001c00a831b0022209400c828508120034001912d052d00360cf80068007000400580050026001c0248249037e084c04e84f11112004400682470c9a000c1798d1f0d4a070c40482e70b16186c05480fd01ca0252006c00b0026001400687990f36084c2788249037e00442e2856302161a3434780d10b3a0c4c32481de8033000400a888901e6037c0c4901b003202bc0744019801600040178070802b001c00080050636006c2048019087613fc0008013000a003400d831b0812006421d8015052e035c12382850f1e1e6c3cc801d024607e407d8067019e2e240108310803b001c0008023007e022c45c87130022071430d803d033a07ec74881f5220500560098007000a006414b8015037d0066000800f000a000400d828501ae0334412852d19ca004c00282470426158c0fc80cf037e1e6c3cc82e50626048c41a90d88023004c0038001000a1d143ab80f9037d00363608001800a001c000800d042500060058007000a00641ac8745003a0924109804d0d7a115c9dd800100ca187c00890df00aa00da008c005000e00444878296803b001c0028019042602143a2800d80020ac40324001800a004c0088001087a072c18d843b0f2a0b62000c019003a007c00680290001007e0038005003a01940088030803b002c0028007003200741ac80a702d100760028013003e0c6c00c81cb111600a40138247135a0c2c00e88b90c7e3fec319809a804f4174013402980ba07bc207401f8026001418d81cb00220a5c3ca838d122900760028073090e112c0364019801600140038013069a005e03281bf0eae037200acf131049004646f800b000a0d340e5801100260014142831b018e08a2008c00b000a00441a68005000e05a421c82128023002c002801303960054124801705160c6c1a680c7104a0064123801112590066002807b0025005e0058013000a072c18d834d018e209411d800b000a0d3402680c70076040a00ac00b000a072c18d834d002a0a1400b80c71049005e77a8012802b001400580430699004e005800504e1002e46d80050016006402880328017005400587010182240400b8da91172004c01e818280270014003801d00a223cc0098296803b005c005802b0029005e0038005002a002c38080c1120223cc14b926100be007c020801900a2) (q (ReplayFast.packedGroup 3 0xc0248061111a01fc06680d3028a013c02581731202050c05f8261091e047c0bb90a6801b004c002801700120a1477b831a801300040aa8011000e001418d80b70006001c0058001000a00241be831b0fda2cf406f4009800200140098007001222340df857101e6037c00a865f093a208c29c800f0c1d00260028011000e002405b831a801300040aa8005104a084c00680050026001c004831b048e0df407f400d800a004c00b8213037e00340b1401780060014145400f8c360b9a006c10d0001000e0008003107a220c3de800d0e0e02f41ed8e8119ea363c06a84491cc203c4238400d800e004c00280170007) (ReplayFast.packedGroup 2 0x17000e004c0028001249a084a000c065000a0044003831b016e002c0018017000a002418d87ed12ea000406380050026005c004828505320c6a000c0050006002c00b800906361fb44ba8005002e004c0068825042606fc0b180010016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h84 h106 h112 h113 h122 h128 h181
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2922 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z3992,Z950,Z950⟩,Z1562,Z2309⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3138 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4078,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1754,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z540,Z3328,Z540,Z540⟩,⟨(R Z1320 u122 122),Z4155,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨(R u71 Z720 71),Z3916,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2130,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3000 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z995 84),Z4010,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1582,Z2336⟩,⟨⟨(R u65 Z409 65),(R u128 Z3199 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1191,Z4096,Z1191,Z1191⟩,Z1795,Z2557⟩,⟨⟨Z577,Z3427,Z577,Z577⟩,Z1367,Z1958,Z2690⟩,⟨⟨Z777,Z3934,Z777,Z777⟩,Z1483,(R Z2196 u171 171),Z2820⟩⟩,⟨⟨⟨Z189,(R u121 Z3038 121),Z189,Z189⟩,⟨Z1045,Z4028,Z1045,Z1045⟩,(R u128 Z1628 128),Z2394⟩,⟨⟨(R Z471 u106 106),(R u128 Z3246 128),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u57 Z1234 57),(R Z4113 u106 106),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,Z2594⟩,⟨⟨Z622,Z3644,Z622,Z622⟩,Z1388,Z2005,(R Z2751 u113 113)⟩,⟨⟨(R Z840 u113 113),Z3955,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1512,Z2222,Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3098,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1095 70),Z4061,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,Z2420⟩,⟨⟨Z506,(R u128 Z3301 128),Z506,Z506⟩,⟨Z1277,Z4131,Z1277,Z1277⟩,Z1869,(R Z2642 u113 113)⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1414,Z2064,Z2770⟩,⟨⟨Z896,Z3973,Z896,Z896⟩,Z1532,Z2257,(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z981 84),Z3996,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1566,Z2317⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3148 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4083,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨Z554,Z3373,Z554,Z554⟩,⟨Z1328,Z4159,Z1328,Z1328⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨(R u71 Z729 71),Z3920,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1465,(R (R Z2140 u58 58) u170 170),Z2803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3010 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),Z4014,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1586,Z2348⟩,⟨⟨Z421,Z3231,Z421,Z421⟩,⟨(R u84 Z1200 84),Z4100,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1799,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z590,Z3488,Z590,Z590⟩,Z1371,(R u7 Z1976 7),Z2694⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,Z1491,Z2205,Z2829⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3050,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z1054 u69 69),Z4048,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z478,Z3257,Z478,Z478⟩,⟨(R u121 Z1252 121),(R Z4118 u106 106),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1835,(R Z2616 u179 179)⟩,⟨⟨(R Z631 u69 69),Z3725,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1402,(R Z2033 u48 48),Z2755⟩,⟨⟨(R Z866 u20 20),Z3959,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1517,Z2227,Z2850⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z3110 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),Z4065,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1720,Z2425⟩,⟨⟨Z513,(R u128 Z3305 128),Z513,Z513⟩,⟨(R (R Z1292 u58 58) u154 154),Z4136,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1883,(R Z2646 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3900,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u84 Z1418 84),(R u57 Z2074 57),Z2781⟩,⟨⟨(R Z919 u20 20),Z3977,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1538,(R u112 Z2267 112),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2935 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z985 84),Z4002,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1571,Z2324⟩,⟨⟨(R u1 Z379 1),Z3158,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4087,Z1158,Z1158⟩,Z1777,(R u57 Z2499 57)⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,⟨(R Z1347 u155 155),Z4163,(R Z1347 u155 155),(R Z1347 u155 155)⟩,(R u70 Z1940 70),(R u84 Z2682 84)⟩,⟨⟨Z739,Z3926,Z739,Z739⟩,Z1475,Z2170,Z2807⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3014 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4019,Z1004,Z1004⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2358 112)⟩,⟨⟨Z434,(R (R Z3235 u64 64) u191 191),Z434,Z434⟩,⟨Z1216,Z4104,Z1216,Z1216⟩,Z1810,Z2580⟩,⟨⟨Z607,Z3501,Z607,Z607⟩,Z1375,(R u71 Z1993 71),Z2729⟩,⟨⟨(R u1 Z806 1),Z3944,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,Z2214,Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3075 u58 58) u64 64) u188 188),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),(R Z4052 u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1681 65),(R u112 Z2411 112)⟩,⟨⟨Z490,(R u128 (R u112 Z3293 112) 128),Z490,Z490⟩,⟨(R u121 Z1260 121),(R Z4122 u106 106),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1841,Z2625⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1406 84),(R u112 Z2042 112),Z2760⟩,⟨⟨(R u84 Z875 84),Z3965,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1522,Z2237,Z2856⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u57 Z3117 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1116 7),Z4070,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1741 u106 106),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z522,(R u128 (R u112 Z3309 112) 128),Z522,Z522⟩,⟨Z1297,Z4147,Z1297,Z1297⟩,Z1890,Z2650⟩,⟨⟨(R u7 Z695 7),Z3908,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1424,(R u121 Z2102 121),Z2785⟩,⟨⟨(R u84 Z928 84),Z3983,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1544,Z2276,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2941 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z990 84),Z4006,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1576,Z2328⟩,⟨⟨(R u65 Z402 65),(R (R Z3183 u58 58) u190 190),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1184 u20 20),(R Z4091 u106 106),(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1784,Z2541⟩,⟨⟨Z569,Z3386,Z569,Z569⟩,⟨Z1355,Z4167,Z1355,Z1355⟩,(R u70 Z1949 70),(R u84 Z2686 84)⟩,⟨⟨(R u112 Z769 112),Z3930,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1479,Z2180,Z2814⟩⟩,⟨⟨⟨Z141,(R u121 Z3028 121),Z141,Z141⟩,⟨Z1037,Z4023,Z1037,Z1037⟩,(R u128 Z1617 128),(R u112 Z2369 112)⟩,⟨⟨Z450,(R u128 Z3241 128),Z450,Z450⟩,⟨(R u57 Z1226 57),Z4109,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1825 u164 164),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z613,Z3550,Z613,Z613⟩,Z1381,(R u71 Z2000 71),Z2742⟩,⟨⟨(R u65 Z826 65),Z3950,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1508,Z2218,Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3085 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1695,(R u112 Z2415 112)⟩,⟨⟨Z500,(R u128 Z3297 128),Z500,Z500⟩,⟨Z1271,Z4127,Z1271,Z1271⟩,Z1848,Z2637⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u84 Z1410 84),Z2049,Z2765⟩,⟨⟨(R u84 Z882 84),Z3969,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1528,(R Z2245 u48 48),Z2866⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3124 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1745 u106 106),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z527,Z3318,Z527,Z527⟩,⟨Z1312,Z4151,Z1312,Z1312⟩,(R Z1901 u69 69),Z2658⟩,⟨⟨(R u7 Z704 7),Z3912,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u157 157),(R u121 Z2109 121),Z2790⟩,⟨⟨Z935,Z3988,Z935,Z935⟩,Z1552,(R Z2301 u173 173),Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2923 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z978 84),(R Z3993 u106 106),(R u84 Z978 84),(R u84 Z978 84)⟩,Z1563,Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3142 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4079 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R Z548 u140 140),Z3351,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨(R Z1321 u122 122),Z4156,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨(R u71 Z723 71),(R Z3917 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1459,Z2132,Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3001 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z996 84),Z4011,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1583,Z2337⟩,⟨⟨(R u65 Z411 65),(R u128 Z3200 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1193,Z4097,Z1193,Z1193⟩,Z1796,Z2560⟩,⟨⟨Z578,Z3446,Z578,Z578⟩,Z1368,(R u7 Z1965 7),(R u84 Z2691 84)⟩,⟨⟨(R u112 Z778 112),Z3935,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1485,Z2198,Z2821⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3039 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1048,Z4029,Z1048,Z1048⟩,(R u128 Z1629 128),Z2396⟩,⟨⟨(R Z472 u106 106),(R u128 Z3247 128),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u121 Z1246 121),(R Z4114 u106 106),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1831,Z2601⟩,⟨⟨Z625,Z3645,Z625,Z625⟩,Z1391,Z2011,(R Z2752 u113 113)⟩,⟨⟨Z845,Z3956,Z845,Z845⟩,Z1513,Z2223,Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3102 u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1097 70),Z4062,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,Z2421⟩,⟨⟨Z507,(R u128 (R u112 Z3302 112) 128),Z507,Z507⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,Z1879,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 Z1415 84),(R u57 Z2067 57),Z2771⟩,⟨⟨Z898,Z3974,Z898,Z898⟩,Z1533,Z2258,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z982 84),Z3997,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1567,Z2318⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3149 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4084,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨Z555,Z3375,Z555,Z555⟩,⟨(R Z1344 u155 155),Z4160,(R Z1344 u155 155),(R Z1344 u155 155)⟩,(R u6 Z1925 6),Z2679⟩,⟨⟨(R u71 Z730 71),Z3921,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1466,(R (R Z2141 u58 58) u170 170),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3011 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z4016,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1587,(R Z2351 u48 48)⟩,⟨⟨Z424,(R (R Z3232 u64 64) u191 191),Z424,Z424⟩,⟨(R u84 Z1202 84),Z4101,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1800,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z596,Z3489,Z596,Z596⟩,Z1372,(R u7 Z1978 7),Z2700⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,Z1492,Z2207,Z2833⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3052,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1055 u69 69),Z4049,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),(R Z2404 u48 48)⟩,⟨⟨Z480,Z3263,Z480,Z480⟩,⟨(R u121 Z1255 121),(R Z4119 u106 106),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1837,(R Z2618 u179 179)⟩,⟨⟨Z633,Z3729,Z633,Z633⟩,(R u84 Z1403 84),(R Z2035 u48 48),Z2756⟩,⟨⟨(R Z868 u20 20),Z3960,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1518,Z2231,Z2853⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3111 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),(R Z4066 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1722,Z2427⟩,⟨⟨Z516,(R u128 (R u112 Z3306 112) 128),Z516,Z516⟩,⟨(R (R Z1293 u58 58) u154 154),Z4137,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1884,Z2647⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,(R u84 Z1419 84),(R u57 Z2076 57),Z2782⟩,⟨⟨(R Z921 u20 20),Z3978,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1540,(R u112 Z2268 112),(R u128 Z2896 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2937 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z986 84),Z4003,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1572,Z2325⟩,⟨⟨(R u1 Z385 1),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨(R Z1348 u155 155),Z4164,(R Z1348 u155 155),(R Z1348 u155 155)⟩,(R u70 Z1941 70),(R u84 Z2683 84)⟩,⟨⟨Z745,Z3927,Z745,Z745⟩,Z1476,Z2171,Z2808⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3015 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4020,Z1032,Z1032⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2359 112)⟩,⟨⟨Z437,(R (R Z3236 u64 64) u191 191),Z437,Z437⟩,⟨(R u57 Z1220 57),Z4106,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1820 u164 164),Z2583⟩,⟨⟨Z609,Z3505,Z609,Z609⟩,Z1376,(R u71 Z1994 71),Z2730⟩,⟨⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,Z2215,Z2837⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3076 u58 58) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),Z4053,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1684 65),(R u112 Z2412 112)⟩,⟨⟨Z493,(R u128 Z3294 128),Z493,Z493⟩,⟨(R u121 Z1261 121),Z4123,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1844,Z2626⟩,⟨⟨(R u6 Z648 6),Z3756,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,Z2043,Z2761⟩,⟨⟨Z876,Z3966,Z876,Z876⟩,Z1523,Z2238,Z2857⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3118 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1118 7),Z4071,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z524,(R u128 (R u112 Z3310 112) 128),Z524,Z524⟩,⟨Z1303,Z4148,Z1303,Z1303⟩,Z1892,Z2652⟩,⟨⟨(R u7 Z697 7),Z3909,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1428,(R u121 Z2104 121),Z2786⟩,⟨⟨(R u84 Z929 84),Z3984,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1547,(R Z2297 u173 173),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z991 84),Z4007,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1578,Z2329⟩,⟨⟨(R u65 Z403 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1186 u20 20),Z4092,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1786,Z2545⟩,⟨⟨Z574,Z3388,Z574,Z574⟩,Z1356,(R u70 Z1950 70),Z2687⟩,⟨⟨Z771,Z3931,Z771,Z771⟩,Z1480,(R Z2191 u171 171),Z2815⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u121 Z3029 121),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1039,Z4025,Z1039,Z1039⟩,(R u128 Z1620 128),(R u112 Z2371 112)⟩,⟨⟨Z453,(R u128 Z3242 128),Z453,Z453⟩,⟨(R u57 Z1229 57),Z4110,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1826,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z616,Z3582,Z616,Z616⟩,Z1382,(R u71 Z2002 71),(R Z2747 u113 113)⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2219,Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3095 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z4058,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1696,(R u112 Z2416 112)⟩,⟨⟨Z501,(R u128 (R u112 Z3298 112) 128),Z501,Z501⟩,⟨Z1272,Z4128,Z1272,Z1272⟩,Z1849,Z2639⟩,⟨⟨(R u70 Z664 70),Z3824,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1411,(R u112 Z2051 112),Z2766⟩,⟨⟨(R u84 Z884 84),Z3970,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1529,(R u112 Z2254 112),Z2871⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z3132 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1130 7),Z4075,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,(R u112 Z2474 112)⟩,⟨⟨Z528,Z3319,Z528,Z528⟩,⟨(R Z1317 u122 122),Z4152,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1902 u69 69),Z2659⟩,⟨⟨(R u7 Z706 7),Z3913,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u157 157),(R Z2112 u106 106),Z2791⟩,⟨⟨Z937,Z3989,Z937,Z937⟩,Z1553,Z2304,(R u57 Z2919 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2924 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z979 84),(R Z3994 u106 106),(R u84 Z979 84),(R u84 Z979 84)⟩,Z1564,Z2313⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3143 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),Z4080,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R Z551 u140 140),Z3352,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1322,Z4157,Z1322,Z1322⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨(R u71 Z726 71),(R Z3918 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1460,Z2135,Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3002 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z998 84),Z4012,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1584,Z2339⟩,⟨⟨(R u65 Z412 65),(R Z3209 u122 122),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u84 Z1194 84),Z4098,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1797,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z579,Z3469,Z579,Z579⟩,Z1369,(R u7 Z1967 7),(R u84 Z2692 84)⟩,⟨⟨(R u112 Z781 112),Z3936,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1488,Z2200,Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3040 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1051 u69 69),Z4030,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1632 128),Z2398⟩,⟨⟨(R Z473 u106 106),Z3255,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u121 Z1249 121),(R Z4116 u106 106),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1832,Z2607⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,Z2017,Z2753⟩,⟨⟨Z854,(R Z3957 u106 106),Z854,Z854⟩,Z1514,Z2225,Z2847⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3105,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1099 70),Z4063,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,Z2422⟩,⟨⟨Z510,(R u128 Z3303 128),Z510,Z510⟩,⟨Z1283,Z4134,Z1283,Z1283⟩,Z1880,(R Z2644 u113 113)⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u84 Z1416 84),(R u57 Z2070 57),Z2776⟩,⟨⟨Z913,Z3975,Z913,Z913⟩,Z1534,Z2259,(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z983 84),Z3998,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1569,Z2320⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3150 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4085,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,(R u57 Z2496 57)⟩,⟨⟨Z556,Z3376,Z556,Z556⟩,⟨(R Z1345 u155 155),Z4161,(R Z1345 u155 155),(R Z1345 u155 155)⟩,(R u70 Z1935 70),(R u84 Z2680 84)⟩,⟨⟨(R u71 Z732 71),Z3922,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1468,(R (R Z2142 u58 58) u170 170),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3012 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z4017,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1595,(R Z2353 u48 48)⟩,⟨⟨Z425,(R (R Z3233 u64 64) u191 191),Z425,Z425⟩,⟨(R u84 Z1207 84),(R Z4102 u106 106),(R u84 Z1207 84),(R u84 Z1207 84)⟩,Z1802,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3491,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1373,(R u71 Z1988 71),Z2703⟩,⟨⟨(R u1 Z795 1),Z3942,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2209,Z2834⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3073 u58 58) u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1056 u69 69),Z4050,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1675 65),(R u112 Z2409 112)⟩,⟨⟨Z481,(R u128 Z3291 128),Z481,Z481⟩,⟨(R u121 Z1257 121),(R Z4120 u106 106),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1839,(R Z2619 u179 179)⟩,⟨⟨(R u6 Z641 6),Z3732,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1404,Z2038,Z2758⟩,⟨⟨(R u84 Z872 84),Z3961,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1519,Z2232,Z2854⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z3112 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z4067,Z1105,Z1105⟩,Z1725,Z2434⟩,⟨⟨Z519,(R u128 (R u112 Z3307 112) 128),Z519,Z519⟩,⟨(R (R Z1294 u58 58) u154 154),Z4138,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1886,Z2648⟩,⟨⟨Z686,Z3904,Z686,Z686⟩,Z1420,(R u57 Z2081 57),Z2783⟩,⟨⟨(R u84 Z925 84),Z3979,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1541,Z2269,(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2938 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z987 84),Z4004,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1573,Z2326⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1172,Z4089,Z1172,Z1172⟩,Z1780,(R u57 Z2503 57)⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨Z1353,Z4165,Z1353,Z1353⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨Z751,Z3928,Z751,Z751⟩,Z1477,Z2175,Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z3026 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,(R Z4021 u106 106),Z1034,Z1034⟩,(R (R Z1613 u64 64) u160 160),Z2363⟩,⟨⟨Z440,(R Z3237 u191 191),Z440,Z440⟩,⟨(R u57 Z1223 57),Z4107,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1823 u164 164),Z2586⟩,⟨⟨Z610,Z3545,Z610,Z610⟩,Z1378,(R u71 Z1997 71),Z2735⟩,⟨⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2216,Z2838⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1074 6),Z4054,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1687 u113 113),(R u112 Z2413 112)⟩,⟨⟨Z495,(R u128 Z3295 128),Z495,Z495⟩,⟨Z1263,Z4125,Z1263,Z1263⟩,Z1846,Z2627⟩,⟨⟨(R u6 Z650 6),Z3757,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1408,(R u112 Z2045 112),Z2762⟩,⟨⟨Z878,Z3967,Z878,Z878⟩,Z1525,Z2239,Z2858⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3122 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z4072,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1743 u106 106),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z525,(R u128 Z3312 128),Z525,Z525⟩,⟨Z1306,Z4149,Z1306,Z1306⟩,Z1895,Z2653⟩,⟨⟨(R u7 Z701 7),Z3910,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u157 157),(R u121 Z2106 121),Z2787⟩,⟨⟨(R u84 Z931 84),Z3985,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1549,(R Z2299 u173 173),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z992 84),Z4008,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1579,Z2334⟩,⟨⟨(R u65 Z405 65),(R u128 Z3187 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1189 u20 20),Z4093,(R Z1189 u20 20),(R Z1189 u20 20)⟩,Z1789,Z2553⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,Z1360,(R u70 Z1951 70),(R u84 Z2688 84)⟩,⟨⟨(R u112 Z772 112),Z3932,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1481,(R Z2193 u171 171),Z2817⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u121 Z3036 121),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1041,Z4026,Z1041,Z1041⟩,(R u128 Z1623 128),(R Z2380 u106 106)⟩,⟨⟨Z459,(R u128 Z3244 128),Z459,Z459⟩,⟨(R u57 Z1231 57),Z4111,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,Z1385,(R u71 Z2003 71),(R Z2748 u113 113)⟩,⟨⟨(R u65 Z832 65),Z3953,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,Z2220,Z2843⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3096 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z4059,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,(R u112 Z2418 112)⟩,⟨⟨Z503,(R u128 Z3299 128),Z503,Z503⟩,⟨Z1274,Z4129,Z1274,Z1274⟩,Z1850,Z2640⟩,⟨⟨(R u70 Z667 70),Z3825,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u84 Z1412 84),(R u112 Z2054 112),Z2767⟩,⟨⟨(R u84 Z886 84),Z3971,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1530,(R u112 Z2255 112),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨Z315,(R u121 Z3136 121),Z315,Z315⟩,⟨(R u71 Z1139 71),Z4076,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨Z534,Z3320,Z534,Z534⟩,⟨(R Z1318 u122 122),Z4153,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1903 u69 69),Z2661⟩,⟨⟨(R u71 Z714 71),Z3914,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,Z2121,Z2792⟩,⟨⟨Z939,Z3990,Z939,Z939⟩,Z1555,Z2306,(R u57 Z2920 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2925 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z980 84),Z3995,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1565,Z2315⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3144 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4081,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,(R u112 Z2483 112)⟩,⟨⟨(R Z552 u140 140),Z3372,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1327,Z4158,Z1327,Z1327⟩,(R u6 Z1923 6),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z727 71),Z3919,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,(R (R Z2138 u58 58) u170 170),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3003 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z999 84),Z4013,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1585,Z2346⟩,⟨⟨Z417,Z3211,Z417,Z417⟩,⟨(R u84 Z1196 84),Z4099,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1798,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z580,Z3472,Z580,Z580⟩,Z1370,(R u7 Z1968 7),(R u84 Z2693 84)⟩,⟨⟨(R u112 Z784 112),Z3937,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1490,Z2203,Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z3041 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1053 u69 69),Z4031,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,Z2399⟩,⟨⟨Z474,Z3256,Z474,Z474⟩,⟨(R u121 Z1251 121),(R Z4117 u106 106),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1833,(R Z2615 u179 179)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1400 u20 20),Z2023,Z2754⟩,⟨⟨Z863,(R Z3958 u106 106),Z863,Z863⟩,Z1516,Z2226,Z2849⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3106 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),Z4064,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,Z2424⟩,⟨⟨Z512,(R u128 (R u112 Z3304 112) 128),Z512,Z512⟩,⟨(R (R Z1291 u58 58) u154 154),Z4135,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1881,Z2645⟩,⟨⟨(R u70 Z677 70),Z3898,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R u57 Z2072 57),Z2780⟩,⟨⟨Z916,Z3976,Z916,Z916⟩,Z1535,(R u112 Z2266 112),(R u128 Z2890 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z984 84),Z4001,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1570,Z2323⟩,⟨⟨Z368,Z3155,Z368,Z368⟩,⟨(R u71 Z1156 71),Z4086,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1775,(R u57 Z2497 57)⟩,⟨⟨Z558,Z3378,Z558,Z558⟩,⟨(R Z1346 u155 155),Z4162,(R Z1346 u155 155),(R Z1346 u155 155)⟩,(R u70 Z1938 70),Z2681⟩,⟨⟨Z735,Z3925,Z735,Z735⟩,Z1471,(R (R Z2143 u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3013 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1003 84),Z4018,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R (R Z1609 u64 64) u160 160),(R u112 Z2357 112)⟩,⟨⟨Z431,(R (R Z3234 u64 64) u191 191),Z431,Z431⟩,⟨Z1213,Z4103,Z1213,Z1213⟩,Z1804,Z2579⟩,⟨⟨(R Z602 u5 5),Z3498,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1374,(R u71 Z1991 71),Z2728⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,Z2211,Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3074 u58 58) u64 64) u188 188),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,Z4051,Z1057,Z1057⟩,(R u65 Z1679 65),(R u112 Z2410 112)⟩,⟨⟨Z484,(R u128 Z3292 128),Z484,Z484⟩,⟨(R u121 Z1258 121),(R Z4121 u106 106),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1840,(R Z2620 u179 179)⟩,⟨⟨(R u6 Z644 6),Z3746,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,(R u112 Z2039 112),Z2759⟩,⟨⟨(R u84 Z873 84),Z3962,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1520,Z2233,Z2855⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3116 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4068,Z1110,Z1110⟩,Z1731,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z521,(R u128 Z3308 128),Z521,Z521⟩,⟨(R (R Z1295 u58 58) u154 154),Z4139,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1889,Z2649⟩,⟨⟨(R u7 Z694 7),Z3907,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u84 Z1421 84),(R u57 Z2083 57),Z2784⟩,⟨⟨(R u84 Z926 84),Z3980,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1543,(R Z2273 u106 106),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2940 121),Z35,Z35⟩,⟨(R u84 Z989 84),Z4005,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1575,Z2327⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1178,Z4090,Z1178,Z1178⟩,Z1783,(R u57 Z2505 57)⟩,⟨⟨Z568,Z3385,Z568,Z568⟩,⟨Z1354,Z4166,Z1354,Z1354⟩,(R u70 Z1947 70),Z2685⟩,⟨⟨(R Z761 u48 48),Z3929,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1478,Z2177,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3027 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,Z1614,Z2365⟩,⟨⟨Z448,(R u128 Z3239 128),Z448,Z448⟩,⟨(R u57 Z1225 57),Z4108,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1824 u164 164),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z612,Z3546,Z612,Z612⟩,Z1379,(R u71 Z1999 71),Z2736⟩,⟨⟨(R u65 Z824 65),Z3949,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2217,Z2839⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z3083 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1077 6),Z4056,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R u112 Z2414 112)⟩,⟨⟨Z496,(R u128 (R u112 Z3296 112) 128),Z496,Z496⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,Z1847,Z2630⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 Z1409 84),(R u112 Z2048 112),Z2764⟩,⟨⟨Z880,Z3968,Z880,Z880⟩,Z1526,Z2243,Z2859⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3123 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1127 7),Z4073,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1744 u106 106),(R u112 Z2472 112)⟩,⟨⟨Z526,Z3317,Z526,Z526⟩,⟨Z1309,Z4150,Z1309,Z1309⟩,(R Z1900 u69 69),Z2655⟩,⟨⟨(R u7 Z703 7),Z3911,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u157 157),(R u121 Z2107 121),Z2788⟩,⟨⟨(R u84 Z933 84),Z3986,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1550,(R Z2300 u173 173),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2999,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z993 84),Z4009,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1581,Z2335⟩,⟨⟨(R u65 Z408 65),(R u128 Z3198 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u84 Z1190 84),Z4095,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1794,Z2554⟩,⟨⟨Z576,Z3424,Z576,Z576⟩,Z1365,Z1952,(R u84 Z2689 84)⟩,⟨⟨(R u112 Z775 112),Z3933,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1482,(R Z2194 u171 171),Z2819⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u121 Z3037 121),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1043,Z4027,Z1043,Z1043⟩,(R u128 Z1626 128),Z2382⟩,⟨⟨(R Z469 u106 106),(R u128 Z3245 128),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u57 Z1232 57),Z4112,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨Z619,Z3613,Z619,Z619⟩,Z1387,(R u71 Z2004 71),(R Z2749 u113 113)⟩,⟨⟨(R u65 Z835 65),Z3954,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1511,Z2221,Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3097 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1093 70),Z4060,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2419⟩,⟨⟨Z504,(R u128 (R u112 Z3300 112) 128),Z504,Z504⟩,⟨Z1275,Z4130,Z1275,Z1275⟩,Z1851,(R Z2641 u113 113)⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1413,Z2060,Z2768⟩,⟨⟨Z889,Z3972,Z889,Z889⟩,Z1531,(R u112 Z2256 112),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3137 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4077,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1752,(R u112 Z2476 112)⟩,⟨⟨Z537,Z3321,Z537,Z537⟩,⟨(R Z1319 u122 122),Z4154,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1904 u69 69),Z2664⟩,⟨⟨(R u71 Z717 71),Z3915,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2128,Z2796⟩,⟨⟨Z942,Z3991,Z942,Z942⟩,Z1561,Z2307,(R u57 Z2921 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
