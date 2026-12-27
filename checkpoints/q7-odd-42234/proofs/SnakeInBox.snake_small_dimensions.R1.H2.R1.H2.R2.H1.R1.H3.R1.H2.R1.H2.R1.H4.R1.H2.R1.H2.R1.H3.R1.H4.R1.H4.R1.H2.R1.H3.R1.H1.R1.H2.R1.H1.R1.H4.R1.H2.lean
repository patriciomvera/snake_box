import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1864840 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 10994736874783114616866) (lf 128657893703776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14430101703) (lf 16711753897)) (node (node (lf 927837191354318982) (lf 1785861) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163456660) (lf 53331750412361) (lf 70926084202577)) (node (node (lf 88520954929289) (lf 15301640209) (lf 88520954929289) (lf 88520954929289)) (lf 1414164371881812010) (lf 123709622509781) (lf 70927023743073)) (node (node (lf 53330676293663) (lf 125356540198966) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117047) (lf 123710025162959) (lf 3277077))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (node (lf 4094009381) (lf 139654083887216) (lf 4094009381) (lf 4094009381)) (lf 1486230763086635074) (lf 68727060930667)) (node (node (lf 10403094675) (lf 11275395112) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 1761475) (lf 1040471)) (node (node (lf 120409073885339) (lf 105563317338136) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504365) (lf 136903761928345) (lf 141304359002305)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 96718788228421268288241712) (lf 53332555735073) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 7315497029) (lf 139104396091597)) (node (node (lf 117110136316053) (lf 15301640199) (lf 117110136316053) (lf 117110136316053)) (lf 66524279119897) (lf 1761367) (lf 1711438235534327868)) (node (node (lf 10537361557) (lf 109962437656616) (lf 10537361557) (lf 10537361557)) (lf 103916399665309) (lf 53332555767885) (lf 9482770506747171700928)) (node (node (lf 125906229436579) (lf 123158724870216) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933327044768) (lf 1876069) (lf 3522869))) (node (node (node (lf 1679517) (lf 1106053) (lf 1679517) (lf 1679517)) (lf 62126769446959) (lf 7449747535) (lf 16175194347)) (node (node (lf 118209782210711) (lf 12214255633) (lf 118209782210711) (lf 118209782210711)) (lf 106115288703129) (lf 53332287348809) (lf 141304358887615)) (node (node (lf 6375596055) (lf 117659824472116) (lf 6375596055) (lf 6375596055)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3227913)) (node (node (lf 1384489) (lf 14631485526) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 1974501) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 102816082649251) (lf 139653010145376) (lf 102816082649251) (lf 102816082649251)) (lf 12101460473106039095364) (lf 1630363545496281162)) (node (node (lf 401425) (lf 15301910628) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 101715631349909) (lf 16107044881) (lf 101715631349909) (lf 101715631349909)) (lf 105016045559963) (lf 123709622509769) (lf 70926889590881)) (node (node (lf 53330676293657) (lf 138550679928886) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309471) (lf 140202833862815) (lf 3277079))) (node (node (node (lf 1613957) (lf 3211631) (lf 1613957) (lf 1613957)) (lf 11879686315) (lf 129206509461699) (lf 59930565189677)) (node (node (lf 1269907) (lf 12482723847) (lf 1269907) (lf 1269907)) (lf 66524279136309) (lf 981902380739608722) (lf 8658034777)) (node (node (lf 981871590655615122) (lf 14630977560) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977645) (lf 9150562459341049888920) (lf 141304358904033)) (node (node (lf 11476967587) (lf 117660629778496) (lf 11476967587) (lf 11476967587)) (lf 96718788228420168508112928) (lf 106390194929471083827036192) (lf 3506473))) (node (node (node (lf 7379454313395251101828) (lf 3187075) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 14564384919) (lf 141304224653501)) (node (node (lf 12684894365) (lf 123156577386536) (lf 12684894365) (lf 12684894365)) (lf 106115557138605) (lf 68725987057693) (lf 3162371)) (node (node (lf 8412526040113757855876) (lf 136352864600136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13624713411) (lf 195719848296484) (lf 3522875))) (node (node (node (lf 385041) (lf 10201636888) (lf 385041) (lf 385041)) (lf 91880723694654925561987088) (lf 14027448523) (lf 16175194287)) (node (node (lf 7896026205551422750854) (lf 12885426193) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614280857) (lf 48934106505241) (lf 140754603065534)) (node (node (lf 12819112095) (lf 128654940913716) (lf 12819112095) (lf 12819112095)) (lf 35738356244511) (lf 9298167940976811278492) (lf 3260685)) (node (node (lf 10920724719606218145828) (lf 131955757547606) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 8412670170696942895236) (lf 2040049) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 837765199746654370) (lf 138553766936676) (lf 837765199746654370) (lf 837765199746654370)) (lf 13490512069) (lf 131407546245291)) (node (node (lf 1450129) (lf 16643981317) (lf 1450129) (lf 1450129)) (lf 11437260579666835849238) (lf 123709085573325) (lf 16175194349)) (node (node (lf 6789122479188201341064) (lf 16912449553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637210) (lf 119311441666201) (lf 70926889394241)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833775) (lf 140202699612367) (lf 3522841))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (lf 11879686309) (lf 1053955576194228418) (lf 62129722662957)) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (lf 31339772715033) (lf 1531274456747122708) (lf 17249018073)) (node (node (lf 6241361947) (lf 131951596797976) (lf 6241361947) (lf 6241361947)) (lf 68723570810925) (lf 14832853195) (lf 141304224751841)) (node (node (lf 55528088969251) (lf 128655746220096) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744801) (lf 141302345474209) (lf 3457325))) (node (node (node (lf 9887797121271134814212) (lf 3416479) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 14832738501) (lf 9298240007367613317292)) (node (node (lf 84022336846697872777953286) (lf 17046683655) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297269) (lf 14430036119) (lf 140754468831420)) (node (node (lf 14832607389) (lf 136350717116456) (lf 14832607389) (lf 14832607389)) (lf 139101174472861) (lf 123709890977997) (lf 3350935)) (node (node (lf 100616656707747) (lf 14631469140) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 15906676901) (lf 3408193))) (node (node (node (lf 1433745) (lf 12482723845) (lf 1433745) (lf 1433745)) (lf 8855301943827497320592) (lf 13893198023) (lf 16040943823)) (node (node (lf 84626873552489231146975240) (lf 14227767313) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614182553) (lf 53332287332377) (lf 2105473)) (node (node (lf 14966579355) (lf 139650057355316) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 69825498701911) (lf 3211535)) (node (node (lf 11342766245) (lf 15034171488) (lf 11342766245) (lf 11342766245)) (lf 47833655337027) (lf 2039977) (lf 3440975)))) (node (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 7315234859) (lf 138554169589866) (lf 7315234859) (lf 7315234859)) (lf 14564270277) (lf 129758144315562)) (node (node (lf 1812111379) (lf 17046741118) (lf 1812111379) (lf 1812111379)) (lf 104465954168982) (lf 1794261) (lf 9445818464107209818288)) (node (node (lf 7969822190145161560200) (lf 92369177608216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 136903762026697) (lf 70926084087873)) (node (node (lf 7084274890716363292816) (lf 125356808634426) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588483047582) (lf 8265145767599913156766) (lf 3227941))) (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 5436448837) (lf 110016824868412175078228012)) (node (node (lf 83418980840616371454885892) (lf 14362402902) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737953542169) (lf 14832803989) (lf 140754200232120)) (node (node (lf 4093878293) (lf 98967321215016) (lf 4093878293) (lf 4093878293)) (lf 106115557187757) (lf 14967070875) (lf 141304224555201)) (node (node (lf 55528894341157) (lf 139650862661696) (lf 55528894341157) (lf 55528894341157)) (lf 7121298999747529801888) (lf 9445746397716005191840) (lf 3391797))) (node (node (node (lf 1286277) (lf 3539325) (lf 1286277) (lf 1286277)) (lf 16040452263) (lf 1695823) (lf 62129856929839)) (node (node (lf 118208171548823) (lf 11274616849) (lf 118208171548823) (lf 118208171548823)) (lf 101717107875993) (lf 53332287348821) (lf 8658083935)) (node (node (lf 4228128799) (lf 102266661453876) (lf 4228128799) (lf 4228128799)) (lf 9298023808194401697964) (lf 139103053766861) (lf 3514795)) (node (node (lf 11745419427) (lf 131955623329876) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 1958087) (lf 3522881))) (node (node (node (lf 1695879) (lf 14227767301) (lf 1695879) (lf 1695879)) (lf 1387139475112755220) (lf 16040714439) (lf 17114718415)) (node (node (lf 84628054252200188107194376) (lf 1785873) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 9150449853405299277976) (lf 66526963769417) (lf 70927023841345)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 123710025195735) (lf 3326223)) (node (node (lf 1400875) (lf 16644784248) (lf 1400875) (lf 1400875)) (lf 13893181639) (lf 15369576617) (lf 3424597))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 7896134315035445444742) (lf 1117024664285675688)) (node (node (lf 1187857) (lf 1785989) (lf 1187857) (lf 1187857)) (lf 103366442524836) (lf 62128917192783) (lf 62129722499121)) (node (node (lf 101715631349911) (lf 15302008932) (lf 101715631349911) (lf 101715631349911)) (lf 1414164371881811994) (lf 119311441764553) (lf 70927023743041)) (node (node (lf 35736342732825) (lf 128655075131446) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117039) (lf 140202833862871) (lf 3162391))) (node (node (node (lf 1122437) (lf 3441003) (lf 1122437) (lf 1122437)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 1220755) (lf 12080701492) (lf 1220755) (lf 1220755)) (lf 35737953558581) (lf 1761427) (lf 1040439)) (node (node (lf 120409073901723) (lf 109961363914776) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 9150593986187843240136) (lf 141304358969585)) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (lf 96718788228421268288241696) (lf 70925010214945) (lf 3408169))) (node (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (lf 7449468971) (lf 7315628109) (lf 139104396091565)) (node (node (lf 117110136348821) (lf 15301927012) (lf 117110136348821) (lf 117110136348821)) (lf 35737953443865) (lf 6376054807) (lf 1711436585126035516)) (node (node (lf 12684861595) (lf 116559507521576) (lf 12684861595) (lf 12684861595)) (lf 139100906021045) (lf 68725987057749) (lf 9482770506746634698944)) (node (node (lf 99517413531813) (lf 125357748158536) (lf 99517413531813) (lf 99517413531813)) (lf 9445602263833815416992) (lf 59930162274341) (lf 3359031))) (node (node (node (lf 1679533) (lf 1187845) (lf 1679533) (lf 1679533)) (lf 35737416605737) (lf 6375989319) (lf 140203907735787)) (node (node (lf 6715326495144419672198) (lf 12215001142) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136902151184565) (lf 66526963769431) (lf 141304358756543)) (node (node (lf 6375858207) (lf 14631206964) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 139103053717709) (lf 3178765)) (node (node (lf 26940786663461) (lf 123159664394326) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 2040037) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 129204361715875) (lf 128658162139236) (lf 129204361715875) (lf 129204361715875)) (lf 12101460469257547055112) (lf 1630363545496281130)) (node (node (lf 663569) (lf 15704342533) (lf 663569) (lf 663569)) (lf 846777897163456660) (lf 62128917192777) (lf 111225898279995991998988336)) (node (node (lf 119307817394325) (lf 16107315312) (lf 119307817394325) (lf 119307817394325)) (lf 103916399583387) (lf 136904298930391) (lf 70926889590849)) (node (node (lf 87046200935750735069642768) (lf 139650191573046) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866551) (lf 122610245099727) (lf 3408153))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 11611234469) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 35737953558569) (lf 1744981) (lf 8658034745)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 68723839311925) (lf 9150593986187708924056) (lf 141304358904001)) (node (node (lf 11476983971) (lf 14631305280) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 106390194929469984315408416) (lf 3522857))) (node (node (node (lf 237585) (lf 3219847) (lf 237585) (lf 237585)) (lf 11879702695) (lf 14027432133) (lf 9298240007368016167084)) (node (node (lf 30238247673875) (lf 16643981319) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 122610110881943) (lf 141304224522429)) (node (node (lf 14832378013) (lf 125355600674856) (lf 14832378013) (lf 14832378013)) (lf 106115557138589) (lf 68725718556701) (lf 3187075)) (node (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (lf 1614019) (lf 1603340847750348836) (lf 3309885))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 91882494582086001678942224) (lf 14027448519) (lf 140203907735759)) (node (node (lf 1253401) (lf 12886089792) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 66526426882073) (lf 140754602934462)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 69823350956091) (lf 9298167940976408625308) (lf 3293453)) (node (node (lf 10920724715757726105608) (lf 136353804124246) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8412670172895966150788) (lf 1974473) (lf 3539273)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 139653278580836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13490512009) (lf 130857723322570)) (node (node (lf 1712273) (lf 16644087928) (lf 1712273) (lf 1712273)) (lf 105015777091735) (lf 8855378520966094717072) (lf 17248952559)) (node (node (lf 7969714099905612644488) (lf 16912621692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 136903762043033) (lf 70926621089889)) (node (node (lf 123705863938201) (lf 117660227125306) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833759) (lf 140202699612319) (lf 3195163))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 1679437) (lf 68727060930605)) (node (node (lf 46731190542357) (lf 14227767303) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136297) (lf 1531272257522401300) (lf 17249018041)) (node (node (lf 2214830101) (lf 136349643374616) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 14832853147) (lf 141304224751809)) (node (node (lf 29140078370853) (lf 131954281152576) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171361) (lf 141302345441441) (lf 3178801))) (node (node (node (lf 1286289) (lf 3441021) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 15906480325) (lf 1957999)) (node (node (lf 84023517546408279781031942) (lf 17046757502) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115288719529) (lf 122609976533143) (lf 140754468700348)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 139100905971885) (lf 139103322218715) (lf 3416479)) (node (node (lf 100617059377319) (lf 123159530176596) (lf 100617059377319) (lf 100617059377319)) (lf 46734143692867) (lf 15369543845) (lf 3440961))) (node (node (node (lf 1695889) (lf 12483338298) (lf 1695889) (lf 1695889)) (lf 1482805) (lf 14966972619) (lf 16040943791)) (node (node (lf 84628054252200188107210772) (lf 14228267092) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7084382990303170461848) (lf 66526426865737) (lf 70927023841401)) (node (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (lf 96114251522628260181950494) (lf 53332690001951) (lf 3244303)) (node (node (lf 11342766217) (lf 15302606948) (lf 11342766217) (lf 11342766217)) (lf 47834058006599) (lf 1646761) (lf 3211601)))) (node (node (node (node (lf 73733) (lf 3506533) (lf 73733) (lf 73733)) (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 13490495625) (lf 130857655943338)) (node (node (lf 1812127763) (lf 1187847) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 1745091) (lf 1040505)) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 136903762026649) (lf 141304359002361)) (node (node (lf 8264866511433774596240) (lf 128655343566906) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371806279240076607646) (lf 9371954918371161129118) (lf 3162407))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 6241787981) (lf 139104127639781)) (node (node (lf 99516071190675) (lf 1785863) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023605) (lf 14295802005) (lf 2072701)) (node (node (lf 6241361941) (lf 100066832859176) (lf 6241361941) (lf 6241361941)) (lf 106115557187741) (lf 14698504347) (lf 141303956250849)) (node (node (lf 88255274414894044026257412) (lf 116561655005256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9445602264933595545776) (lf 9445746397716005126304) (lf 3424565))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (lf 16040583343) (lf 5436465227) (lf 69826572574799)) (node (node (lf 118209782161559) (lf 11275477032) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 48934106603593) (lf 69826438225983)) (node (node (lf 2080595991) (lf 105565196386356) (lf 2080595991) (lf 2080595991)) (lf 9298023808194401697948) (lf 139103053766813) (lf 3547567)) (node (node (lf 12282290339) (lf 136353669906516) (lf 12282290339) (lf 12282290339)) (lf 55530505183301) (lf 1958055) (lf 3547567))) (node (node (node (lf 1433759) (lf 14228168788) (lf 1433759) (lf 1433759)) (lf 1387141674136010772) (lf 16040845519) (lf 17114718383)) (node (node (lf 88520954929301) (lf 1786001) (lf 88520954929301) (lf 88520954929301)) (lf 1531963) (lf 53332287234073) (lf 70927023808625)) (node (node (lf 1318945) (lf 117659958689846) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 123710025195727) (lf 3424531)) (node (node (lf 58827831877675) (lf 16913219708) (lf 58827831877675) (lf 58827831877675)) (lf 14430052551) (lf 16712081609) (lf 3473749))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 136354475212896) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 1925227)) (node (node (lf 139273) (lf 15033475168) (lf 139273) (lf 139273)) (lf 103366442524820) (lf 53331750395977) (lf 13577380161132323242064)) (node (node (lf 119307817394327) (lf 15704342545) (lf 119307817394327) (lf 119307817394327)) (lf 1414164371814563866) (lf 136903762043093) (lf 70927023611969)) (node (node (lf 53328528777241) (lf 131953610063926) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117023) (lf 123710025162911) (lf 3211543))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (node (lf 7315365933) (lf 139654620758136) (lf 7315365933) (lf 7315365933)) (lf 129206375243971) (lf 68726792478821)) (node (node (lf 10403111059) (lf 12214255623) (lf 10403111059) (lf 10403111059)) (lf 31339772813353) (lf 1794243) (lf 712759)) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860077) (lf 8265118743802991411352) (lf 141304358969569)) (node (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (lf 96718788228421268288176160) (lf 106390194929471084095537232) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3506553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 13758980293) (lf 139104127590605)) (node (node (lf 7822122132367603810436) (lf 15704342535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023593) (lf 5839052823) (lf 14020102025498287898684)) (node (node (lf 14832345243) (lf 117659019165736) (lf 14832345243) (lf 14832345243)) (lf 139100906021037) (lf 53332555767837) (lf 9482770504547611443392)) (node (node (lf 125906229469349) (lf 128656283091016) (lf 125906229469349) (lf 125906229469349)) (lf 5033730115) (lf 195720318328900) (lf 3359035))) (node (node (node (lf 918828892453732484) (lf 1089553) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 7449862223) (lf 17114734831)) (node (node (lf 7895918115861830975622) (lf 12482723857) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973658265) (lf 53332287348761) (lf 140203773386943)) (node (node (lf 10805829787) (lf 123157382692916) (lf 10805829787) (lf 10805829787)) (lf 35738356244535) (lf 139103053717661) (lf 3195149)) (node (node (lf 31339370061861) (lf 125358687682646) (lf 31339370061861) (lf 31339370061861)) (lf 7822338331541218279556) (lf 1876169) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 12101460473106039095304) (lf 13355938164705535279146)) (node (node (lf 1187977) (lf 15704563818) (lf 1187977) (lf 1187977)) (lf 1499191) (lf 101553310987325458780586000) (lf 13577380161132323012656)) (node (node (lf 119309428007061) (lf 16643981329) (lf 119309428007061) (lf 119309428007061)) (lf 105015911211163) (lf 123709622509721) (lf 70926889525345)) (node (node (lf 106113677910169) (lf 105565599039546) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866543) (lf 140202699612375) (lf 3424537))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (lf 12684992683) (lf 129207314768067) (lf 68727060930661)) (node (node (lf 46730922074131) (lf 12886007872) (lf 46730922074131) (lf 46730922074131)) (lf 35737953558553) (lf 51132995510293) (lf 8120901689)) (node (node (lf 2214830107) (lf 125354526933016) (lf 2214830107) (lf 2214830107)) (lf 68723839311917) (lf 14967087323) (lf 141304358772929)) (node (node (lf 93469629776035) (lf 123158187999296) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389089) (lf 123710025179297) (lf 3162411))) (node (node (node (lf 368657) (lf 3375485) (lf 368657) (lf 368657)) (lf 12819243183) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974313) (lf 14967038151) (lf 139104127525053)) (node (node (lf 12684861589) (lf 128654135607336) (lf 12684861589) (lf 12684861589)) (lf 139101174472885) (lf 12839366271999003951132) (lf 3219847)) (node (node (lf 10846928735012546469894) (lf 139651399532616) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 13624729795) (lf 1603340847750348836) (lf 3244351))) (node (node (node (lf 9961593105864873607174) (lf 12080685108) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 14966989007) (lf 140203907735727)) (node (node (lf 18143619768341) (lf 13422362641) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184553) (lf 53332287332425) (lf 1153061708313116862)) (node (node (lf 10671579287) (lf 136351522422836) (lf 10671579287) (lf 10671579287)) (lf 35738356211759) (lf 1826911) (lf 3326221)) (node (node (lf 10920724719606218145800) (lf 138552827412566) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8412670172896167501956) (lf 1974441) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 1053944579064430763) (lf 131957099724906) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 130857723322538)) (node (node (lf 1204243) (lf 16912523388) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 8855446076609906933904) (lf 16175194321)) (node (node (lf 7969822186296669536392) (lf 17046683665) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643761306) (lf 136904298930389) (lf 70926621089857)) (node (node (lf 123708011454621) (lf 14631256122) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 140202699579599) (lf 3277083))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 5167996997) (lf 68726792429645)) (node (node (lf 46732801155093) (lf 14228185172) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136281) (lf 12544200349672429617172) (lf 141303956054201)) (node (node (lf 4093911069) (lf 138548666662936) (lf 4093911069) (lf 4093911069)) (lf 95509714830349899919622172) (lf 121510733373595) (lf 141304224686305)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728441) (lf 9445746397716005191888) (lf 3211569))) (node (node (node (lf 1417361) (lf 3473789) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 15906611405) (lf 69826572574827)) (node (node (lf 100615582834835) (lf 10200743953) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719513) (lf 999917878962077846) (lf 139104060407996)) (node (node (lf 2214846491) (lf 139649252048936) (lf 2214846491) (lf 2214846491)) (lf 139100905971869) (lf 123709890977949) (lf 3449251)) (node (node (lf 12282306727) (lf 125358553464916) (lf 12282306727) (lf 12282306727)) (lf 55530236715075) (lf 130307497435301) (lf 3473729))) (node (node (node (lf 1302663) (lf 12885991488) (lf 1302663) (lf 1302663)) (lf 1387141674337476644) (lf 16040714443) (lf 140203773485263)) (node (node (lf 84628054252196339615170568) (lf 14362001425) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9150418326558640242840) (lf 48933972287513) (lf 70927023841393)) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 69825498701903) (lf 3260687)) (node (node (lf 11879653541) (lf 15705260138) (lf 11879653541) (lf 11879653541)) (lf 12027628456416746422278) (lf 16712081637) (lf 3342673)))) (node (node (node (node (lf 172037) (lf 3539301) (lf 172037) (lf 172037)) (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 1234000593027235859) (lf 1187975) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 855785096552431766) (lf 1745043) (lf 991319)) (node (node (lf 32437673615379) (lf 100065759117336) (lf 32437673615379) (lf 32437673615379)) (lf 35738222026797) (lf 136904298930377) (lf 141304359002353)) (node (node (lf 8265006124671624773776) (lf 131953878499386) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 9371954918370892693662) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 3408249) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 7315529805) (lf 139104127639757)) (node (node (lf 117110136283283) (lf 1785991) (lf 117110136283283) (lf 117110136283283)) (lf 31339638497305) (lf 121510599237781) (lf 1711438235534458972)) (node (node (lf 6241624093) (lf 102265856147496) (lf 6241624093) (lf 6241624093)) (lf 139101174472891) (lf 999920078253801626) (lf 141303956119745)) (node (node (lf 99517145063587) (lf 117661166649416) (lf 99517145063587) (lf 99517145063587)) (lf 9445602264933595545760) (lf 9445746397715736690848) (lf 3473717))) (node (node (node (lf 1679493) (lf 3441023) (lf 1679493) (lf 1679493)) (lf 35737416622121) (lf 5436465223) (lf 69826572574767)) (node (node (lf 100615985488019) (lf 12080021521) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297241) (lf 66526426882133) (lf 14093889002892771967038)) (node (node (lf 6375596059) (lf 109963242962996) (lf 6375596059) (lf 6375596059)) (lf 9298023808194401632412) (lf 139103322218709) (lf 3383707)) (node (node (lf 12282355879) (lf 138552693194836) (lf 12282355879) (lf 12282355879)) (lf 55531042054213) (lf 1630375) (lf 3178821))) (node (node (node (lf 1695903) (lf 14362001413) (lf 1695903) (lf 1695903)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 9372026984762365821102)) (node (node (lf 84122774184073) (lf 15033171985) (lf 84122774184073) (lf 84122774184073)) (lf 34638710399019) (lf 66526963769369) (lf 70927023808609)) (node (node (lf 35736342749209) (lf 14631223350) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 140202833862875) (lf 3178773)) (node (node (lf 58827831894059) (lf 17047437438) (lf 58827831894059) (lf 58827831894059)) (lf 13893165251) (lf 16712081577) (lf 3490133))))) (node (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 138553498501216) (lf 129205167038635) (lf 129205167038635)) (lf 44535120437257) (lf 61030211084331)) (node (node (lf 270353) (lf 15301640197) (lf 270353) (lf 270353)) (lf 101167217803412) (lf 62127843418185) (lf 13577380161132323242032)) (node (node (lf 119307280507017) (lf 15704662122) (lf 119307280507017) (lf 119307280507017)) (lf 105016045559979) (lf 119311441764505) (lf 70926889590897)) (node (node (lf 53330676293661) (lf 136351656640566) (lf 53330676293661) (lf 53330676293661)) (lf 105015911309487) (lf 140202833862863) (lf 3227927))) (node (node (node (lf 1351813) (lf 3342701) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314784459) (lf 59930565189709)) (node (node (lf 1237139) (lf 12214919222) (lf 1237139) (lf 1237139)) (lf 31339772813337) (lf 1794195) (lf 2039929)) (node (node (lf 837756402579759250) (lf 117657945423896) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860061) (lf 9150593986187843240088) (lf 141304358969537)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268019740704) (lf 106390194929471084095537184) (lf 3457321))) (node (node (node (lf 7379382255801213173892) (lf 3539321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 14832738507) (lf 139104127590573)) (node (node (lf 7822230220957683957892) (lf 15704580202) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023577) (lf 12617996333166656798742) (lf 141304224653533)) (node (node (lf 10805813397) (lf 14631108648) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 68725987057741) (lf 9482761497348356702400)) (node (node (lf 8412490009117514285188) (lf 131954818023496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 195720318328868) (lf 3391803))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 100949364644900102929465414) (lf 16175194319)) (node (node (lf 7896026202252887867526) (lf 12483436602) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136901614280873) (lf 66526426882121) (lf 140754603065566)) (node (node (lf 10805829783) (lf 125356405981236) (lf 10805829783) (lf 10805829783)) (lf 35738356244527) (lf 8265136760400524181660) (lf 3244301)) (node (node (lf 26940786647049) (lf 128657222615126) (lf 26940786647049) (lf 26940786647049)) (lf 8412634141899923931268) (lf 1876137) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 129205167022243) (lf 136354743648356) (lf 129205167022243) (lf 129205167022243)) (lf 12101460473106039078920) (lf 13355938164705535279146)) (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (lf 34638307581975) (lf 101553901350691461298487312) (lf 13577380161132188794928)) (node (node (lf 119309428072601) (lf 16644186232) (lf 119309428072601) (lf 119309428072601)) (lf 104466222637226) (lf 136903762043081) (lf 70926889525313)) (node (node (lf 123705863954585) (lf 109963645616186) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 122610245099679) (lf 3490073))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (lf 15906218155) (lf 981897982156300482) (lf 62129722662989)) (node (node (lf 46732801122323) (lf 13422362631) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023607) (lf 1531274456747122756) (lf 1693423836756377656)) (node (node (lf 4093878299) (lf 128653061865496) (lf 4093878299) (lf 4093878299)) (lf 68723839311901) (lf 122610379350171) (lf 141304224751857)) (node (node (lf 1351717) (lf 125357211287616) (lf 1351717) (lf 1351717)) (lf 141300197744825) (lf 123710025113761) (lf 3260715))) (node (node (node (lf 630801) (lf 3391869) (lf 630801) (lf 630801)) (lf 16040468655) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 47830836371475) (lf 16912539772) (lf 47830836371475) (lf 47830836371475)) (lf 101717107974297) (lf 14967038103) (lf 140754468831452)) (node (node (lf 14832345237) (lf 131952670539816) (lf 14832345237) (lf 14832345237)) (lf 139101174472877) (lf 123709890978005) (lf 3252619)) (node (node (lf 10846928735012479320070) (lf 117661971955796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1663171) (lf 15906676933) (lf 3350935))) (node (node (node (lf 1302673) (lf 12214902838) (lf 1302673) (lf 1302673)) (lf 8855234388183685070992) (lf 16040730831) (lf 17114718443)) (node (node (lf 48930482233365) (lf 13422960712) (lf 48930482233365) (lf 48930482233365)) (lf 136902151184537) (lf 66526963769429) (lf 140203706269886)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 69823350956087) (lf 53332690001999) (lf 3162383)) (node (node (lf 10920724719606218129416) (lf 139652339056726) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1630279) (lf 2040009) (lf 3195211)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 14027399365) (lf 1071986469458493610)) (node (node (lf 1543675923) (lf 17046683653) (lf 1543675923) (lf 1543675923)) (lf 104465954168998) (lf 1761493) (lf 17248952557)) (node (node (lf 7969822190145161576584) (lf 17046839422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466155389082) (lf 123709622493337) (lf 70926620958785)) (node (node (lf 123708011454617) (lf 123157785346106) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751483038) (lf 140202699579551) (lf 3277089))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 6241755211) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 14362001415) (lf 46732801187861) (lf 46732801187861)) (lf 35737953542185) (lf 14564368533) (lf 16711884985)) (node (node (lf 6241394717) (lf 139648178307096) (lf 6241394717) (lf 6241394717)) (lf 106115557187765) (lf 14967070923) (lf 141304224686273)) (node (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (lf 141300197728417) (lf 8302034753247350751392) (lf 3375413))) (node (node (node (lf 1679505) (lf 3506557) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 8707854109071898132676) (lf 62129856929871)) (node (node (lf 100615985504407) (lf 10201735192) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184567) (lf 1777753) (lf 2089087)) (node (node (lf 2214846487) (lf 100067638165556) (lf 2214846487) (lf 2214846487)) (lf 7084401006900703232156) (lf 139103053766869) (lf 3482023)) (node (node (lf 100617059360931) (lf 128657088397396) (lf 100617059360931) (lf 100617059360931)) (lf 55531042021443) (lf 129757741613220) (lf 3506497))) (node (node (node (lf 1433735) (lf 13422862408) (lf 1433735) (lf 1433735)) (lf 1387141674337476628) (lf 14966972615) (lf 140203773485231)) (node (node (lf 84628054252200188107210760) (lf 14362484822) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405433495704) (lf 66526426865689) (lf 70927023841377)) (node (node (lf 14966841503) (lf 109963377180726) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 69825498701855) (lf 3293455)) (node (node (lf 6789194545579406164104) (lf 16107913328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12027664488512300269574) (lf 16711983305) (lf 3391829)))) (node (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 62129722712165)) (node (node (lf 10134659219) (lf 10201653272) (lf 10134659219) (lf 10134659219)) (lf 104465886920854) (lf 1794263) (lf 991287)) (node (node (lf 1270031589472165906) (lf 102264782405656) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 68723839311931) (lf 136904298930329) (lf 141304359002337)) (node (node (lf 8265006124671490523280) (lf 136351925076026) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96716463925156082222497824) (lf 1843297) (lf 3227943))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719403) (lf 6241755205) (lf 139104127639725)) (node (node (lf 99516339658901) (lf 15033491552) (lf 99516339658901) (lf 99516339658901)) (lf 66524279119913) (lf 990910679573102740) (lf 1711438235534458940)) (node (node (lf 10805813403) (lf 105564391079976) (lf 10805813403) (lf 10805813403)) (lf 103916399665325) (lf 1810525) (lf 141303419248833)) (node (node (lf 99517413499043) (lf 14631370824) (lf 99517413499043) (lf 99517413499043)) (lf 9445602264933595480224) (lf 9445746396616225063072) (lf 3506485))) (node (node (node (lf 1417373) (lf 3473791) (lf 1417373) (lf 1417373)) (lf 62125695688745) (lf 6376005711) (lf 13503584176538449985582)) (node (node (lf 118209782145171) (lf 12080783412) (lf 118209782145171) (lf 118209782145171)) (lf 106115288703145) (lf 48934106603545) (lf 141304358887647)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3211529)) (node (node (lf 6715398561535624495238) (lf 139652204838996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042086981) (lf 15973531814) (lf 3162439))) (node (node (node (lf 1695919) (lf 14362386518) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 1712209) (lf 1974385)) (node (node (lf 119307280507029) (lf 15033573472) (lf 119307280507029) (lf 119307280507029)) (lf 11584834534455803985946) (lf 66526426767385) (lf 70927023808577)) (node (node (lf 53328528793625) (lf 123157516910646) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372703) (lf 123710025195679) (lf 3227925)) (node (node (lf 10994520702001000833058) (lf 125359358771296) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14430036163) (lf 16174882985) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p1864840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20fc42287550eb21f4c3c7828906320d3425e834311d60bdc05680b311ce062438b828d00a20e8c1d4876306d2079c3a580f70f06034a09dc8d711ee236c48788df09ae12ac281850111de23fc3a4883f108a1d543ac87d310121e3c09d8b2682bf189435f413b80760a8446f889b10c6020c14682cb11d6062438b80f901ee02ac04b828906320e8c1d4815f04ba034c3c187870e961d3c3be8773017201b409d84810b551d2615086af0e2e1a7c47582cb11c515e65a088db036e237c4278815035e241c2bc89130c4a125c4798283163e0c6447786c30a12150c47f45798006243c3fb84d70af2235c288850711de23cc1ee8749166f02ac2594749811e023408880db164d15e65a088db0006243c0db88df102a1fdc0d784d7120e15e428088ff0506025425ec319069a12f44754579836e237c0d784d711e60a0c18c834d11d6025425e857911fe242c2848b368c4f189c1ef85c48af3135c049808f097a23fc39a850911de0f7425a853f0af216ea25ec2c903121c5c357883f108a1d543ac87d30f1e0ea40f380f880072d0446d81b711be20543fb81af00061adc26b84bd11e6241c2e2861d0c4a187c489890b16762d3225ec4b3012b02ac14340039682236c0db88df036206d43fb81af09ae226c431808300a6219c5a188f7097a23bc28c851d0a4223cc47f88d707be0f5c5a884b10a8a01443b1874b0e92000c04a80c5050e0b445a54b519136218c04180ad016628f225ec4bd169f17a44854b138122023c2a486bd0d861bc43888b12969b1cbc36744bd9682236c1ee88f3168623dc2e181b711be213c0d785c100ae015433f864d097a2d2e35288e296930b8c5a4818911d512f628a88ff0a3601bc44e82d1050e0a0c25e80bd0632039454c8b4b12261c3435f4b4b80e201bc1a1834d072e1c6c3674b4985420b4417188e311d60334133871901ee1a3c3e2c7c50f192d065a08b478be2243a5a1c50f0a0a23bc1ee88f2968320544838b4116852d1630f85c4968717b42e2861f12152d0640a85c30be623bc58f8b3f91e6125c58b40b1830602c40794a43948601b258ac22104360ea2154c091011e0aec1548b1511d52cf64798b3b8aae23ea59cc2bb063609d259bc8ef166b187c58f4b338ec60142598cb2d0dd12cbe0db8a64965b0e045934b2b90a61d543dd82769653144458b4b278d3e238a592c1d516052c8e05a84b0964317cc16488da963f0f742e24b1d865609da58dca790b892c662dd857d11f528fe3a58a3e8af315e447d4b178d3a23da58acb1111c52c4e18c83c311d52c461c083c0961f02d413b4b0d87ba1714585ca77095d2c061e78b010a621b3a584c1b7160a2c1e53785c6960b02d40db82bd04f11fb642487ec86b70f2422283ea86b30d6c02f835895030d445404b0385a60a5a580ca55085d2bfe22883e495fb11441f54afb95ee19143238afa8c87242c38089168c832bdc321864115f7292c0328af986a21b4a57bc6cf0da20d3c5254af5857a00ec07c4a4b8ab6292a579c3810dd52bc61a6828495df074414d47e7906a1f9a576c1db05352bae1f785de95d320643ab87bd04f12006420880095cf0ba435c4ae58922115a3dcc7b90ea620f43574ae38ea61fdc2594ad78042006c56b4779866e0a0a3a8c06d0ea21de2570c32306052b7e24585a895bb0a8435c4adb8fee21444034ad98b0613542ec86e695af122c2074ad584ce07ba569c34d0da51eae3ad87aa8f4b21043d24ad182ee095c1cb4acf94f22992566c38115092b2e51687ba959328b43fc4ac786ea0a62562c38b06212b0e2e48ac1955a1e8a55fc59515352af60ea8a7e9577095c0404ab985a21ae255bcab30fa12ad617186b8956721443dc4ab185c62a22557c7e3155b214440a4aab908a2aa6407878e954f1d5441f4aa58b061baa551c34d05960ef2550c34306211e9e3d383a10eae1f5254fc021003a12ca54ec587153719e43734a9985a20a6254bc31f0d812a563ab87a69527191c0324a9185a60a72547c6650dd12a3641e8a8b90a2213a544c5050d712a1e3dc87530f4607aa51bc37b146d2a1616582988f831d6c3e04a838cca1b9a540c34f00c929fe166829a94fb1d643fe4a7b8e661ae253cc4b314ef206441a87fa94eb09e43fe8a73901e1efa538c8510fed29be52787bc94db20fc3e2c84110611e7e41d879e8ebb1d743e24a6b8e421b3a3b8c2d70d711d36036874d0ee11fa63ac87e88f2718ec368474d8e9a1e4c08f4a69869a0f0a3d7c2d105351e563ca882b0f5d299e191827494cb0f742e4444782a215a422384550c31298e392851f0d7129562238a5494b70f1421a842107c21fb442487dc88f311e452d4a61841e186a52fc61f0c152976312860890b7213440fc85b103d296e12d808094b31c8c3734a5784120c5a52ac4490d9d294e335871d0dcd294640a88511079293e3ab8818949b1d4c3fb84b0949715640324a49868e28e2523c6150c3608ec2248064948b06bc0d64a438ee2290602887658e9a1d9251fc749000528f600180510e9221243b147c390b61f0a51dc71b0dd128e631f863d00c928de19b8310946b18b4519c32b0d7d28c61ee89c0945f1dc40364a2d8eaa214a515c3c90c25139e27389e309f226f2273c4e309ce2702514ca291456273c27189d2945713bc26e89e29453276c4f584d91409) (q (ReplayFast.packedGroup 6 0x1924031864a8fbf21243ef4bc183c6171a5dfc1d5052d2ef61b8830297772eec35186a513dd2eee4bd86a113152ee64b986a513252ede34e869f12f52ed60ed829e9767018402f864c81530c3c18a838901512ec62b2856300c92ebe2af856100c90eae1da83ab052d2eb6030806306ad2eae0bb8396975313642574ba7850e0a0c0a680c4974b0dfc06b82989747266c18f89b08fef21443fb84ae97431714557840a957700dc55d4b9f863626aa5cec8bd01012e6e1c986ea9733233404044318a7a0f3c2184ac1958207aa3b7c8490edd2e5e0db85c514de09d25cac3c9086114664fc8519137d2e4e321890f0f131a745c640d180da03443ba882b0f1120de39082a1106e2c444714b9187160a7a5a9c71b0dcd2d2631286bc961b099c3474b018c5a0f7440bc6bd159212ba3fcc8410ff1190e47d8b8d0a7e178c2f485ef1206242c4778643122618b440b88ff0a9e23cc26d8b0c902f190c02b88fb00a6167c24c856a8ea71a143a5c753105d190e2f788ef0bc6240c2f4874b171a23ec580853f0aa6155c47f88f309c20f7425787f710a2201c321871b1711190e48589170c8615c45a9474b971a23ec29f89070e96178c2f885e90bde240c46d890b11de187c40b85530aae23fc47984e11619205e30f8b8d1602024c047805300ae14fc48988170b7a23fc2b584e11722122c0db86b911be2dbc46b803b1691205e47d853f0de21af44298841102e17141ee849911e52e4638687870d791d2e3a58b8c971f210440b474b8bc61d2a5c6c8fb093e23da3c6c8410f191f9642087e49717036c4714b898cde1b9a5c3c3dd09692e16052831095071c745414b3d89c22cf2546ca97151a1aba5c1c4ff0d5d2e0634e86a1121e1c9448b4833906a20ca5bfc48b081129ce38f85bc8ffb1ff4539827696fb1994337890b120e000c5bb4a698122023c1718a688953004400a84a896c31a1c5b083a08277241c30f813b0b8d20de15082a9106e237a3b9c77300d92dee33283810dd9203e3908af2901b203c4064b798c421af25bbc61f0b8d2dd642d860a96e71a7c4874b718cca1d1a5b7c08f011a0ba428d8b6896db1c9c048808f07020b5c1e04b6b86461b023a9c753109e1af2331c9070cc61a625b4c0c102312d9e545880696cb0b7408b4b118122023c3908b1096c71c4c24584f90b492d8618c861d0da11d663ac880c96bb0d8c5ae868696bf0d8c5aec6530dd12d6e048808f0d3e1c5c47188eb07020efa5acc1b70b8d2d5e1e8841c96ab02d413c4b5389da2cf624585a4963306dc13a8a6f14c920de048808f05420abc53488ea8eb31d3c3ac88368e971d2c4814b13807606dc56a4b018a5a23ea054c0a90251206602988670146031a3ecc0731602184a3c7c2670d0d1d2e3a5878e8eab14fc2dd474b8006241c3ec89130c4a171c40b875510a617a4485874b11de146428e88f311fe150c3abc70d0d791d2e48380030fb2244c31285c710321d5c3fd86b109ae024c047874b11e60f74257853f0a862c6447f48158afa16ea3a5c6b1120e000c48986250b8e17a448588170eaa214c40a8753105e201c35b84d70a36145446b88ff16261c340af86bd0a8e1d2a3ecc003120e2cf43ec85c6967b17a459e4b5187ba12ba59ec6b100aa170402b864d0d9e2cf429f88190eae1fec26b84af07ba2d362f788ee96971b3c4894b43894e049a3b1c2db05351d2e48989071136218c04185e91216122c1f886850482087432986570caa014448b87630e961b9c3b7856d00da05fc2d44b418d5e29442e34b3b83b6177a56fc5530da528b60c48ade907f2c7c1ee8a788fb3187c5a7475b8eb61f623c7c6a1122d1e1e42987838eaa205c2e346c38a861b0c25845cb87ba29e42e546c395921b0a1f8c48b0e1a1a3a001c13b121e06bc483800311d60fc446f81b709890fc617183f111ee142c2828b4311fe0a0c4798319069a244c31285430b8a1b0c3a4ca2d102d0fc6048808f0d4a1a84471891707021c9c1e040038276243c0018753105e1f8c3c589070e920fc4485477d85a20a0a1f8c61f0bde23bc1f884c58be2236a243c48b0d090fc60da81b104ce135c3a788ff0a16145428f88f711e6235c1ee803b0816103c1f884c5090e2d4416180f48e9f1c64245868e8e9304ec2f4890e8277135c0018753107a04ec47581af0d361a7448b88f70e921abc2bcc69f11c60a84162857911b51d2638a8717121623fc33285830e6b1bc43734579812202340ea81f6827706bc048808f0d3a23dc09d88db036e237c34d869f122e238c1c08acd05960f0406d86f111ae0b24357413b8122023434f88e303aa0b4c0fb40038006243c34e813a8a07078c1d043f187aa0fc420544bd8e16057a09dcb4111b6000c48781b711be23dc2bc813b04bb0b3c593413b91ee15e4001890f1682236c0db884f102a06bc483813b11e609744898625163e23bc28488ff0a861c2435e425d835e2d0446d81b7000623dc2bc813b00a6219c12e80a30189097640a80031682236c0d781b711ee15e409d88f311be1fdc25e825d11fd12f648384d701260244047807100de14244778b1f07ba187430f84af121614fc39a85bb05121a642658583069a0d0c1cb82f70bb60a7a12ec907102a000c4878b4111b606bc0db81b511ee15e409d88f30c4e235c15088df09ae226c43180830e92) (ReplayFast.packedGroup 6 0x12041f9840c98f30c7c0c483a298ef237c005800f001a1fba63ac54313a131ce00687c898e3003441a4c6f8e921afa636c4810b5131ae06d811495eb25a432a896a8f3710843cd8a2e8137311c621402d813600b22d0c7bf155229f43de87e7016a13c401d83dd16a22bd42d0840e98d306ac1084c6795f228e457b4c538636314a632c9b906ca262a3fec7fd0961318e2898c2898c30f742594c5f810a02240f7479589b212c2100c3dd0b99047e08f87950401317650686551415316e4d886551365316617782d712392be62ad8af898af21fc4348c4985de312262ac6870d0a097c6004c53816a2fac55b827698a30c6c0c083a2989f003c0058036989b00ec207474d836e1732121c2430e99312e51c86d09893144c35c4c478a8a150452044858a821212622c5e3135d310e2788b229883122c32a8684890b12142d24c3f8caa27da61ec267074130ee06d829886430c840d9c1b304e9073e0f781ed0346073a61cc267112930de50a848b138930d60a88566986730cc4e984db138130ce26c84e1137530c613382b7074130be3528984985b099c3a74227836a0c7413181fb044d30ae28d8c2985ba1ae2613c51b18391dfe3bf8766984b226448b8a1b183e26e2611c48b0819308604580870b51307e1a885650ac628e454086d0973b23ec5ce4c1d85de1ae260dc6a112c130664ef8c178d42273a60ac6a113c1304e5098c118d422792113c629044d0d4636786d306a228e2607c61d0d9d30362a083df095d302e33789e69813302416282bb1271302649f82bf12b5301e18d88a0980b27f44f8857113c1300e2ca8597001d192e107864a980312242418a4297ff20d434f884897fb05c40944bfb84aa09640d64bf983b2177a5fbc07f08e6186c44e821097eb01d403c859897e711b424a437186d60dc44ba4bf197e2286c3128a1297e317145094bef8c4a1712466c8cd142a18945064ba5891600ec2064b5b80f6167256bc027004a0a1a52dc07900ea167251ac6930d2e184a469c17501c922f646388bc8093023402448cf919e24ec1568918919f0b0c155891c919b18843168a0a918f231c4f184eb125523264ca86bf0646258a463c4e309fa249a461c83b09c62182453c011114d22fe5b586bd0c5a259a45eca0513d6139449948b9864618b44558acb0d7d22d60308126916300e401b85de915b184c44e8650915706dc53348a7817a228e1438285046e071a450c2b7036e09d244fc36505560e8244ec613045e186a44ac18905860ea2361c4d90d85219e3878a34802f223c00b486190fe2272428c87b10a1212e43a884a909321bc4244841912a210241dc885107520d64498834905722644154805911a20123f8c8770fe11fbe43687ee8fb721a43ed47cf91121f3a3e4c86b0f911f1e43987c68f63220c3d8408190ce02023d6c8670f5900ce011803284530924114404980460122022c0230089011e01180468037021400d403d810a00f2020c0850081006e015801a807b00ac01e404180560102040c8610101003e0078080801b0034040400b8016020200bc8c9002d227645c801690a322d400b484b915a005a424c8a7002d21064678016907722fc00b4835919a005a415c8d3002d201646380168fe322c400b47ef9146005a3edc89f002d1f3e46180168f93228400b47c79156005a3d8c8bd002d1eb644e801680ef01dc00b407580ea005a01cc039002d00de01b8016806700cc00b407980f2005a01ac035002d01463e7805080db2014036476990561da239bc82b0e6d1e6641d87988eff20ec3bf476190761d823cdc84b0fdd1e4642487ac8ef721243cd409d908202723bbc8510f8d1dd63ed87c88edb1f6c3c84227906a089a233c7f108cd089e3d88226813b1dec04e406d8eee01b23b4c77500d901463b680508ecf1d9c02847378ed20142320c7370c811f663788b5a81630ae405843f78e361f62154c2d5174909ae15082a8839b13e456b41bb811209aa0c5c087031502e600e80b881a7007c0dd402d805a034a017c02f0399073e01781ce87eb00c41fb43e180620fd2010c02107c112360108a5a807f022c246401b803600fa01ec01b0079123e045848e8083006c0204bd38e662f4a5f6c2e30ef108a6048822894d31ccc5344aff80522bfa57ec02915f912560498494880700e420143e980520fa2024c0330091124e0498492818b009406240c7804a031a137c09104dd06660478198808b00cc022419f811e067a023c033008d066e047819a88f300e423c40e3806a038a072c03501c9039e01a80e683bf00dc0ef40e9806a03a21f2c02907c909c604882708393009c0e4419d811e06721f5c02907d50f9e01483e687db00a41f641c7804e071a5cac44517290d6e014835a845308a41384beb83120ae41d14be982a215ac5f3c06306c12f9620085de97c710ac3094be1885619c43094825906a2092021c04302311eee42087ba904321444104bdf827e0ef25eec6a312f1213e427883c97b705c41884bd9840e0c3a3b7c76f00d92f5e117821297ab152419986c08ed70144402876a978b188435f47b586322f1a3b2cbc50d0909a613480510eca1ed25e9c33d0da12f460d5830e979f1a944bc484f90a2213c35f4bcd8cde1bba5e5c20f061d2f2631089d6978f1a1c5e2c6bf17872a2c417464b862e0c3c0a18a468c93))) (q (q (ReplayFast.packedGroup 6 0xec07b80f502f602d41df8851192a2ebc28088d30b75184601480270bae17942f0805b0012001c02e861116ce34e4108864f0d36186c44c86ef17ee14dc2174d39804e00a42f28b670bae187443b8009000e00142f080170bce1f246a78d1f0d5e210c4198d170dde1ba466b8721110a30b443a4c9790de177c14f84d11a152d9e437800900fe07742ef829f09a2100a308cd5b0052009c2eb85e50bc2179c353805b0012001c02e8317062218443278213067a0d0c03f82510bbe355420146119ab60c5c2d08029004e175c30e85e510ee002400380050bc2005c64b820d10821a6c44c86ef0ada335c4428d3916ce2d8a2d0c0270052179443b8009000e00142f085d710de179c3e4802506320a243f785a1100a325c420832b0646212c3e38375061e0c443088d5b9ab61bbc68b4d5b80b2001429c8bfc8b43001c0028009004a009c18c82890fde187400b8d4f00b60174302864f1a3e1abc42188331ab6212c6ae8685091616844424d5d90de194c32a889907021c843744d5b90de0024003800504ce0c6c3a786870f8e2214329865511320e2c6acc71f0dd1355e18c887510de016c02c836307160e441c983a306ba02040c48a531109140e13988470eb620f455988750012001c00287c90d4e21bc0e58d5506c6140a6aac86f052e0a7c06d82f88a070e2c439831b0a062ce26a5c72b1a95354e18c82749aa321bc012802705960a1a6a7c2a1057e31426a6cd390d79352e1c086e89a9311742474d11804a009c687c3430511335e2c38d1081b30024003800509ee1374434886101b2160c687486f90de34d466b4d4784ce122c3464d458dd21bac671805b00b2001c02e807b0b2605c42b383170d9e184410941b3865206ca10dc21b074134d60028009000e34d26a1c7190e2e350644787858bd2224a286ca410f09036628680250046063c06c81129a7f08341c683169a7b15b43734d3b865602d42a184f10ff934e64428d298012001c0028d290f6134de2b78c6c981f0f7460785c49a6b127c3d84d338e1e18b43624b8789ea2e1a13cc0b504f115a602c805d195212642b44d2d8a3e34b2595cb2b0d7d18ce0ef85de8b431ce42d04331866218ca21dc3db08761022691c009000e00146914d319a462142697c0050012001c4288517192934b61778cab804a008c6554d2b8a3e32aa694c009000e00142a1849910a10f161e284209a4f08340404cfb8e4233ea692c2ef14c5348e24c87b099c719ec6714d21804a009c1a682889a3f135c27984f9192a2212628cad710d9093e127826e86d30da46284135874e04d41d04d1d8e3e1b9a68dc57d0dd5346610686148a9f153c3d84d178d36226268ac381151d294e2c38a529a2719b43358d118b120202687cd070dcd343634e88349a171a7443f4d098d3620d2683c66d0cd60202682c69f1069340e2858d018e7a2ad2675c7e90fad168667586d284f306dc2d0827899ff1bc40048007000a1cf439d8875002e18b45198cfd90a617c466187c899f71ba42cb859507060202635c025004631aa678ccf10fb533e6597887699ef17a44474cf587ba33762f787f08beb17d466e8888913f099c44f4cf390ea0adc6774cf1857a33be2f8886a99db06dc13387830fa60e82675c5530f6133a608c811502ce0672591c4d903122c8c56d85a699cf177c672c5ef0805338e33c808096cf2d9c3624ce186f61c9c3754cdf8c5a005a66ec009000e00142fe85fb0f922c6443b4cdb8d42226266cc0250046063406b811082d705ac0ce4cd78d4a21fa66ac7191679334e0dc85c699a30ba4667c0c1050933361a9835500c9332e1a283471762019422986ce9993137c5914cc7862208b418b4bd786220c541298bd6998b099c3464cc3836e1e0a660c6550b8a32fe3c7846d955a20ba197c32f03060ea201fc6bf0d7a0cbc196843b007d0ece2ae86cf0da608ec2368065089e16d42df83b3197b05ac0cc446d829205342364cbb87160c3a65cc8ff001a002c41d4cb7866218dc35f4caf85a20a5a018c031148232ba3bcc2e10ef132d62ca8cb38cf21bba658c72d1549038e0b680e2995f118c0b18a2e995b003400780349957065c08c4ca9804a00a425f48fb8a2a1dc2441c55311f6220a653c08b010a103c4764baf8aba157c2a988fb10f62a044d3488391062eba652c73d184d328e39e8770994318b434247758eea2162587c2b9161d11b6398855d097e16fc2dc846d0896105c2494c9f84760d5a5bbc1b716ed0d3e1a88561069d327604580890d192a4e3228a929937317c0db89009933065c16a83bc992f18ec01380290bad3256012802910f6157425f434f86a2312c1a78bae992721fc47b8afb13c100fe01f87f580a21fd21efc3df0c5e1d32648c2bf056e26d2647c31b1879323660389f29917152419386c099130c94319c6330d7d321e1618189074d1da631884898ec21d9a220c48908821a120c5c7690315321624589409907175c2fb83e495972b2c5b54c81892e12646024c7f96d62d9c2d24c0181163002629c2b918a50fd601d83f496cb036c2898b6487eb313420683d307e931f61b58c31863630c2611c36b0f2f0c6c5f547698ed21e5a457c5a90876169a121c1dd0bbd05763bb87d0805700c40158c23115d02be13b8303060202bc0ae824298f707e430a4219864a1afc10c83008903) (ReplayFast.packedGroup 6 0x20d40bd88890d5e20f454582cb10ea33d4420832d8c6e0cb435f4cf58012001c002886f00ba29d443682cd0f920b2c43a826319b20b4441a817b11121abc423875b108634444398cab044e22541d08805110a0d8c1b588990cde356253ac009000e001453a8ae39a46214253ac17b1112017466c886f0012001c0028a7510960b5c16988350f921abc41e8ab3160929d605a817b1112336457181b714ea02d467a84b294f30f7453c8b2e99eb05ec4448ae3073a017413980eb03c20be40048005000e33d2571c86b1a3e2b8c41e4d1f8012001c002886f00ba0b6c6af883495c721ac05a817b11120024003800515c60f742f987f084fb0ca40dc827c99c7098c0da81e899570c6c4368025004e16c618c82888503038414f405d80ba21bc0048007000a0a042d88cab11320e0414c85ef106a357c41e8a8b1a3e1ba4375817519c5347e0bd88890012001c002872b0e5a005c3168d4c99570a0434d8b868b630024003800510820a042d88b878bde224a2d8c05d1a2e02064378381101e02040ba8298810321bc1c0880f0e420a5c374825901010a060048007000a16c441a8d0b10ee32ac43d8cd90012001c00285b1106a1abc41e805d10de347c6358d170012001400387db10de0e0414c80e11a6a221414088410e423572140ca8b14e205ec44480250012001c00280270a8635545c38281016a1fba69ac86f19630e046584d1f9956002400380050b6220d402e886f1a3e0a6406d852b0d3632c444c4d1f8012001c00288351aa20172655c4970012001c00285b11ad1145e28b8caa99e7176c37745b190ee017466c886f0012001c0028cef0bea214424b85b11a9e21fc35885f11a3e34cc67982989a6721bc02d800501ca0a5403d8167078217a41374d1f90de001414b829b06fe03922fac88502f62224003800500122b5c3f783dd0be21f240db85f51036207453e87c1095e14fc2a188410e66354c3694cef82f62224003800500122b5c3f7887710de34b439e87db11f621ec1ee80b514f20024002800715ae1fbc437873d11f621ec0bd8889165e33ba67ec5431601335e1b186ee987b30f4437488d831203ca265c62511190176013802500ba0a1c436405d99b20024003800500ba20d4357883d155a348c43d84cb111e335c2f6886a99af002400380050bea2c4e2f587f08beb05ec5978888899733640048007000a017441a86af10862a5441e8ab302f6222443a886f09961f240db8267180e07a43e381cb052e0e2c68b44cb8cfe21bc02d8023004e347a02ec17b1112348c43d887519b20024003800515ae1fbc02e88850996210439886b90a3e14743ed8877016a0f7425987fb152a2c4a265ccd910ea348c43d8007000a002456b87ef0656132c296c5f5111d132e0bd88890012001c002862d19fa219a082c86f07161ba414b86eb04b2335a02ec007000a002456b87ef10de05ec4448d2310f621d401280230b3e34d444c84cb10d233c46b08521020a21fc43b811107ba035c02e88410656150c5d487f910a634cc5b5888f0f8e1c8c6838d6c80bb2b5c02d805900ba1c6c6a283570da6159c671852d0dcd351638d886f07163512265cd351132167c003800500122b5c3f7886f1a4621ec43a8cd901d635bc14c8d3b10821c6c6b886b90dd6132c2924d718d72143c46986ea9adf21bc1b1838b18a621ca6b0c059004a008c6744d359a6a358267fccff10812c4e2f885e90f922c4c00b4d6d87161ba26b5c5150e4a1ae26b4cd0b1069359e3e98aa70d5d359638e86ea9abf3364357410590de0164082819d02d20a626a7c86f0ee21ccc2b445b190de016401280231856146c08c81151952059c2d885690e660672679c38119b533c6679886e99b30a840048007000a353c4498ad70fde33c466c88991a9e224c150886f0012001c00286a110c233ce2898c6a99b3001c00280090542353c4498ad70fde33cc1508d4f112621bc1c087271abe33646ae4d5f90de0a841c08007000a002456b87ef0fb60af46af886a810311ec0404d6387ba150c2574d618d4221fa6afc2a1177e21ba6aecce30dd1353e150886f00b6008c0138d5f1a9e21ac0ea81f7049a17b46ae82709abf21bc1508009000e00145df82990f920b24434869d01b62182693cd391a4d3576437869b1132356e1c08bbe9aab0c642a186c09aa321bc1c08d169a3f07545df8d1f03ed34e633a85910ddd347e1268270992b036c563417b8012001c002817b0bc620d468f88410e0e325268fc009000e00142f1883502f62ebc64ac5e1111d30f61c8839301012ebe378886f0012001c00287150df61c4c4258899110a203c1c08cd70b12160c3748259052e0a7c16a80e496cf01ec072417b82f6178c449464f84ce0cac5e345a190de0094013847f85a20a1a0bdc86f005200240038005004e179c3e48d4f0bc2175c00b861d0b4205ec1b1847f10821a6c44c838110ea184613383a10d7e140654587d088ff05ec1b185a10bca21dc0048007000a178400b85e70f92353c4378d1f0d5e211c3ad869b11320e0461e887482f700a401385d70c3a179443b8009000e00142f0801710de179c3e4805b00ba184432985db049e0a5c14f817b0c9e1a6c337889882f703246a7886f0012001c0028d1f0d5e210c422883315521a1c342826708fe122c42588851aa20b5439c87ef0fb6)) (q (ReplayFast.packedGroup 6 0x1c2c449870f0051016e00c8005000e0024420805910ea1c2c449870f111e2b5c3f7805b056e17f4435405b800e001400480191082016443a870b11262b5c3f78711110a1be444c832b1ad621ec387852c80b3001400380091082008c00c86f102f62224437805911321bcc37a86f71126223c44288fb05ae17c4696887b15ae1f243ed87ef016a29e42fd87f080b321bc0048007000a016c00b84bd11260b5c56b805880b70364442886f070200140038009004e132c686405981b222144378381004e130400c86f100b601640028299020a0d7c1de8c9902ce0392265c02709820064378886f05ae34b42fe82971a660a6206cc005000e002442080190e121c346a0402780321bc44378009000e00144308027110a132c44784dd10821c2438886f71126212c44c82d70702036468386e889bb0014004800710c2009c442801909ba350c43a44dd800a002400388610996223c0138885003221bc26e88350dfa226440785971a0e33ea26ec007000a002469087ef10c2132c447802700460064378886f092e0b5c43d85fb18ae17f443b85f5057a1f22265c027110a21bc00c8009000e0014389870d0e321c0444988411096226416b8080804f001c002800910de00643788027002e12f4449850b15721fbc24b887b02f6222435c8c6305420b6c3ed87c9016a06dc57485ef19f112f600c8009000e00143838baf10810366437837f01c20a62013c009000a001c06c88351a2e001c0048005004e212c00c86f110de160c5bd40d980120014003886f004e212c01185fb05ae33ba013c86f00321bc40bd88890012001c002802710821c2c44984970a1617ec43d8ab910ee1fbc19585fd0f92017615b8b18804f006401388990dfe1e12013c0190de22a945298c3c80470064378886f0012001c00284d7004621a4013883500ba218463582d510ea1c2c38a87170dfe2104447888511320364697405d8012001c0028027106a008c43480190982137446188511a5e21043858707109612f44474027804621a426b80190de230a443740238012001c002802310f613d427b8b870fe1008e00c86f110de00240038005004e017442080231126125c47d887f10ea13a438787f1005317ec4474023800a001c00480271082017400c886f09d61c2c3798861109632c444c401990de002400380050032008c436802905a20b3c41a87db09ee13ac428849710c100a60118c50804b1cf447d40238032135c4378029004a008c0048007000a132c281883509e613dc27784dd0fe221a4442886101b6044c1fd84d50b5e1072281c4cb0032145c28188848a2f21bc0048007000a13c426c886910c20b7467845038032135c281817b1112002400380050d721cc467f4503899600644378009000e001416e87db09ea3372265c01909ae0024003800510a232a42a7805c897b01744378009000e001439f88fb106a13ac43482d50a2d017601384d70ad1009e26b8ca90012001c002855d092e230c43f805d004e224a247cacb14cd017626b8009000e00144618d4f1125009e26b886f110a139443482dd1ac100664378009000e001402e801910d20b7441a80271a2d0cbe3398d18804f0014004800702f62224437805d003221a416787ef05b21f240db82d510ea0b7441a8cd90d5e20f45598b390f8e2a2c02d80590716009c4478665151e1bbc38e884106c20cac65d8ac517fa05c419784cb0d7d0cbe437838b1a4d009e0028009000e05ec444886f00ba006443482cf0fde0b643e481b705aa21d416e883519b21abc4218a9504ce07a42818d0a803321bc02e8cd902f622240048007000a29d443682d105960b3441a88750f921abc423875b003234444398cab065e0624442848f097a2264013871f002e099c30f83a1100a0d8c2a5c66f0dd112f602e886f14ea21b40048007000a0b44684448f80ba21bc53a886d0012001c00282d1106a345c02e886f14ea21b41658875065e062444280191a2221cc6558cd90012001c00282d1106a0b343e486af108e1d6c4218833004e1c7c00b845d84ce1e3c5af83a0865f01744378a7510da0b2c43a80191a2221cc6558cd90012001c00282d1106a0b343e486af108e1d6c1d183a906d6099c44c888f004f006453a886d004a009c1448cd90012001c002805d10de0b4441a86af108e1d6c16586651aae1c74374401994ea21b401280270b620062183c83d155a2c7a00cc005000e0024420863719b201744378a7510da0b4441a817b11120b343e486af108e1d6c42187e7107a2a2c165887510ca0064183845d065e225435f862d0c6a170c2478a4110ee1fcc01d8c4d1a92102a247c17b111218b42f5888e88bb00240038005108201744378a7510da0b2c43a8cd905a220d416687c90d5e20f45458267111e1afc5898009000e0014420805d10de29d443682cb10ea3364168883502f6222416687c90d5e099c18381e710861f9c2e18c4d08161174571817b111218d431b8cd90012001c002805d10de29d443682d1106a1abc41e8a8b10ca00643608d290a961fd424743078012001c002884100ba21bc53a886d059621d466c82d1106a05ec44482cd0f921abc41e8a8b097a20144218a9500b6016401280270d7e1874316888f0cc217ac43b803b03d6072c144835d0c2a0c1c64b463799b20024003800500ba21bc53a886d05a2) (ReplayFast.packedGroup 6 0x2acc05888e702c60ed419e8a8f12262b6c2e341639702245c1c0829f00de014c5c240b1836e2e0448b88ab04ea244c18c87210da501b663188ef005e00ec5c0891718ce09c447f84fb03962e4c0c48717170621144238aa90eb603dc064829f06c60e2c1d183a711ce0c6418f82671226242c38e86d2805f236c0e58b81122e00bc4758381160500be039807100de236c6358c771702245c6338c6311de0a3413888ff09f6072c44d808310c6062438b8b83107a210c4228847155a2acc41987e7155220343ad8c6d053e032407b80b119120914017879d0f421dec3cf87b30f9a06e40b1837300da0c6c59c846508c6117c1d48b15081206ec2208a40837309c447f808310c616a445784070ece06e42e44c899702245c636827111fe0624075806f00a61e5c1d188e706322e161888b850252127c0724c6d84e223fc1b1838b0f2e239a635cb81122e319c13888ff18c623bc27d81cb14fe0b3406482970bda0d8c1c0890b11d61c4c6288189108a211c554875b01e60e8c05583190509319e15082c9058e236c6ad88ea98c7072c590c5ef121e2c8413888ff0bd6242c2f7890f18a220f45568c5716af2e0448b85eb1216024c04685df0cde241c09d8b571689315e1fd8b1698a313f438986ae856b0ac415a8b47968e236a5d3c69f174d0f9e25f849b07cd2ba61528ae8989f125c47b4c4b8a861af2405c03b05860624133848b0b52202440587a50fca20cc0f78c4d0b861d3a61ec21f044a0ea260fc27111fe13bc5c64bff8aea31b209ec13d14811d7e520875f00352ff60e481ac97eb0ae469d4b4f8c5a2d3a5d8c62502be171c18c81af05052ebe0d381c68c6318c45994ba78bde243a5c6c49711e52e1e03980570932127424d842f14c21eb25afc08f011a014c08c8117013e031a3f9c2610fe509c65c6807100de01cc5af8b81122e1a74138890e97031a845c64b7b873206ac18b4b5f97022e3256ac03b05862b525aec49f17392c6618f86be962703141444b0788be11943424afb96ba0e8257bc287013e153a571c6250b8d2b6e316890a954b18b455285c4902f150c310881695af150c5bc4acb89160f74342846d0b89198e04980910c3a18943314aa5949e215435e42718c8609c2549c3c106f60d7a548cbd103bd1e162a1878511e52a06047808d00e201bc039811702260b940558c7714f30cac5954a75893612743d64a678232045c04f80e894b706dc5838c0694a70d0c1874a4b8c3e1822524c013018905760ae8300948f083c30c4a3d850628e619f834100c923ee3878bc69093129c252884891a711540a8806491871c3445c48b184fa0d5436948998b2e224e1c286ea911f1c84444c67b07061ba2134cc8b0a8e3224134488591c60034005800f109121fe43f89b70dfe289a43fc6f30e1626e243dc0bd018604a243bc4d9016e21bc56d84b090eb029c469487391ae0034007800b0fb521be0c385450b4d21b614b829b02e60392435c9e91326278c4d48719186121a602a805307020e2c1ab4865850e028c2a7481597261c5427e82c703121abc423875b0feb0e8c18c86d48fe70994521478580e201bc039873f89322e72002c00519951ce60028ccc8cc30014656464b800a2a4a320c005189518de0028c1e876700141d94635800a319a2fec00515ed17ee0028c4e86a300141a845f5800a192a03bc00500ed16c60028bf48b5f001452d4075800a01d201ac005006901e60028078806f001401b4039800a00e22d0c005116115a60028bb08a9f00145d3452d800a2bea28bc0051501140e002864089d700145254065800a0192274c005148d09f60028a38813700145244041816a062413e80f901361d7c02044cb8b1a2e72138cb9d0126023c40a4233846609c216fc143024d071631685c680b7016c390882b0e6634220d8c22b0421016e00281b1069a01dc265805b05be09bc11a86d080b7001426581b1069a01dc3d68ad30da2016c11a845504de0194326814f038a0a2a265c34d0da6001401b803509d20a6c002834d09d20f0c3d684cb189606c403a88490da22a4c22a864d04720a2c275810b156a3412275c19b0aba0312274c2e305962ffa26ec34d02961b4a265caf90f6112f60a5819a869f051409441b1800a1eb432087b080b7016c0bdc005006e00e4040c66f0bbd016e02d88350d3620aa02dc0050f5a28e41aa863f00b61c6c0404105850a0a2417381c681031b4c52587b080b700144158035006e1ebc3518848804f001401340598ae21692014c32b0d89009e39c834e804706d40d88a3c80330b4c1ba8bbe80130e045484007819a03ca002c02719b600a400c86f110de0024003800500b222140118835175e1c5c4478d151095008e2f7802280b3008c5c3802910de00643788009000e00145d7805b111e212c407838100b1008e0048007000a34c443b80270012001c00280231a19016e00c8029175e223c37886ff0e2e22644428a53187a359402ccd130dd1008e00c86f110de008c43482dd1852147c4428cf7005200640048007000a1c64380884b01022262011c007000a00242d087ef02f6222401180b50be229e43e44029800e0014004802910ee34c40048007000a21bc00c884100b221d4385889300b60b6c3e482d10fde0b743ed802302f6222406cc0b514f100a600c8005000e0024420805910ea)))) (q (q (ReplayFast.packedGroup 6 0x20bc20486af0d0a0fbc2bc865303e2177a0dccb93181d04f613888ff09f21c4c5c0891704d60c1c357409384e223fc5c089170bd623bc27c80910126199434c861d0bda236c3748b930da604f441e8aad163e0ed4479413d84e223fc09e803111d61c5c16286ae827b21a4593413b9702245c3168663121504e6138878511fd01b61bd86e880631c84569402f9702245c3908b30800703ac13888ff000623bc018806d11be00bc48785f30bd6236c48582c918a220f455681390376244c0dc890b027a04ea0dcc02f121e000c62b88ee8277243c1388093011a177c20e8527037204ea0ddc27111fe00bc487800311de17cc46d82c90bd6242c628883d15161c4c01888f30a8618b435e41b9921e01c40dd81b905ee077c0f5c011034e153a0dcc1db094612843d6413d8b82015c1e583ea8273176c2ec8b5680db04e448784c51702245c036866f0272243c1228031161223ca09cc03111e609c447f800311de0b042f985eb11b6242c0db8c51107a2acc5aa406d800623bc483806d019717cc46d406d806223cc00188ef00da20743e08b048063000c47780311642076c53a406d96ee17ac4854031800623bc5d388e2805f2d34001c02f00da242c09e890f000623ac01884c481630f742a18aa4806309c447f87190312122c27d808310c60b0c01d8267101607b43d48a950f4a2aa43f487d5106203e4626840d112a321c347868d02720f6c11282470061000e09e890f00da242c0178b81122e2db447182b50be2236c01d80b106f6000c4738b4f0372244a058c5f111b62e0448b87270122023c038806f00e6152c1e0890705c631dc0db8ac116ed000e09e890f0be2236c5c0891716da238c15a8727073a01b4485802f172609c447f8091011e0d8c1bd88e70372244c38680cb0162237c1718ab507860c6435f8853171e1e943f28b7d11ce06e42e0805500da015c3288b81122e04f44878b6d11c60ad4393827111fe242c24584fb005e2e4c038803b016207ac20688df07de2ad42ef800318d21852065c27111fe1c34245889b0106218c3de87b70f76293c41987c310a60fc434282910d7a322c12080cb0a8e09a42e385c507aa008a0dccb81122e04f44878b6d11c60ad40178b9300e201bc0398a690be231dc46d803b036e2a1c058413d84e223fc036890b09162e0448b871307ce04f447588370e422e0c421883303721a143298b3083732e0448b87210c3e06e4483413d9702245c1f3827111fe01b44858713091613ec5c98189058e2e0c4228847101a1d6c2d4856d027a187430f89070cde1bbc1b187f4827b2c9c13888ff00da242c389848b031213ec1638b83108a20342d4856d1702245c1f3884310661a1432986ef06c61a3c1308b0d11b616ac423875b0fce170402a805703aa177c1f78815087604f432643e784e223fc036890b0e261a9c24584fb1702245c489862d07ce23ac3a38189058e2e0c42188451066203434285a90ca634f21f3c5c10d4e101403686031702245c34f88e306e70e04592406d80da078e2f688da80db01b43788b81122e17a4487872b11d60b1c5c188451552210c54a883d151629c413888ff03121c74489866509f600bc01d8ce301ee03e40f58097036e078c4798373152e2d244738b87120d0dce13888ff0106218c2a385490e6e1e0405c41e384e223fc27d8d6280db2e0448b85e9121e199413888ff09f600bc04980910d3217b446d82c9007601b42ef81e306e62c9a1dacb81122e09c40378073092e12642cc86e686e702440498b81122e199434c861d04e2076c58f88f3092e126424e849b0b621b9a0f1cb81122e09c447f881d149e1eac42181eb0d5e06dc38b87090fb2237c475834d122501b601d861d04e223fc27d83ef17420f7459f402f805e238c03685e916e501b601788e300da2dca09ec68f122e181413888ff0106218c0c482650b5216ac2b68b070dde197c1b18829027a0e8a0ddcb81122e1c840dccb2d0a9501b648581b9106209c447f8c6311de122c0e58b81122e01b42ef83ef005e238c15a84fb172601c403780730be2236c01d840d0fc62ab455981bb048a078c37887190e1a152c475891306f629a447380b118ed09165c089170c3a2d3c1fb891283c7072c2f888db04e223fc477848b0bbe01cc34781e3040223cc24b849b080506ee13888ff1216122c27d803b081a1f8c55685c100aa015c483864d0c3e058c5e0868e837309c447f8c6311de122c0e5806d0bbe0fbc01788e3056a13ec3f28aa7081a314401d8b4680db2e0448b8c6311de17045c9827111fe015402b86530cca19bc48589070c9a122c30f81630d0a01b4418416384e223fc378870d169501b6038806f00e62e3c59a873f11e500be13888ff18c623bc27d85c117262e0448b8057005e243c5b685f111d6236c0c482c3007601b432986650cde242c483848b0e32099c3468831171e1e343d28b3501f207bc47980ab00060f9a036cc6311de00bc48785f111b600ec5c0891716da23ac13888ff09f6072c2ef83ef0bd2242c2458719101610342b687e516a620c4489862d161900be5c0891700da23ac1c08c6311de00bc01d8c6704e223fc27d81cb053e03240b1878b0fc620f407b8c510d5e168c485840d0cca2baa0b1c02f00e601c4037806d11d6072c5c0891707020a5c1658c77036e319c5c980eb155a) (q (ReplayFast.packedGroup 6 0x2e0448b80310e4e010c4754053805e13140178b81122e00c438d89130de209c447f88f30a8604ec3a5802f1702245c018872711d61c8c48582670e36244c09d827111fe0fc45a6403d9986236a018c02f0bd201cc038806f007a31dc0188913027600bc321800311ae170402a8057121619440b18083011e30ac61386b900a623ac15080ab14f1023e0188913121600bc32185c100aa015c3288163010601cc038806f007a31dc09d800311ae09c447f88f316be150c17782f111d6236c014808d836e1e1a041c02f0006235c13888ff09ae146c29088f319fa23ba01ec031122604ec017800311ae09c447f8b6f15ce23cc26b85210a8623bc1ee87f7095e17a42f887e3105e1fec48588db149e0fc4245820103ce103a018c02f0bd200bc5c089170c861b4c18c813b0006235c13888ff00e201bc039890b006231dc01e88190196126424b8c270d72166447582a105e21bac38c88db06c633b201ec07300e201bc485803118ee00bc5c089170c861b4c18c813b0006235c13888ff0272236c0db803d05420bbc3c188eb0fa620c438c845c807b242c01880551702245c01786430d9e015c2e0864d0da6000c46b808f011a01bc35c81110a26029c07488690a9500c65c08917005e04ec321800311ae09c447f808310c60ba45b78ae7006223cc26b852111d623bc38c83dd091607a414381af0402206c5568a7d0fd220bc257840f161a1d3c2a08545007a099424441e984e223fc017800311ae2e0448b8ae70a4223bc2458b6f11e60f74321803111d61c6426b813b015612cc2f887fb11b620cc586413b805e190c30e81e902762d2a0f4c02f1702245c38d872315b6244a0f1c501113d06ee1528b96827317c401740438e361c8c4898867121500be00188d7121e1a7c471869d11ee036c60f8b81122e00bc021872111d61c7448586f100e201bc039813905420b3c16c86af18ee236c41e8843036e099c5598a95167207a447381cb172104e600188d7121e1a7c471869d11ee036c0178b81122e010c38e85c1011e023408b829b0a22075430140cb896e2062049c1a9038d02461a186d480a7023c046806f044a044a021c02f121e000c46b8271008619fc3a380cb005e09c4021867f0e8e243c00188d700a61a7c34e88e3192a23da029c093005e09c4021867f0e8e243c5c089170122023c02a805306be2cb41dc4093805e09c4021867f0e8e243c00188d71702245c34f869d11c623dc06d8acc808700bc4878b81122e242c39588eb00860a8416282af04d6236a021c90f012606ec017890b12261bc4357883d03c604e401786f11702245c39588eb00861894483800311ae243c0dd86af107a090454586930d2e18542e080550d822a5c18c88e7041e071c12e828a848329c400188d704e223fc05580c111e6150c25841e3951629c4556800311ae243c04981bb005e244c48586f10bfe0b9447781390d820c6466788f314ca0f740d784b501560a2a049c02f1216244c5c089170e5623ac487807100de01cc63b82bb0656024c12081b703c50906487802f0de21abc41e8ab304e9024e485890f04e223fc27c85eb11dd010e5c08917005e1cac47586f1121e000c46b869f0d3a238c47b8c1f0bda236c16281b90d5e237c41e82cf048900be487800311ae2e0448b8091011e00bc489809300860b8459683c08087000c46b81bb04e223fc384813b11d6010c46d82c50d5e20f434f8a8b11c60b3c12041bb84e206ec47f40438006235c1728043055e09ae471800311ae1a7447b81d504d3036c14d40438006235c021827111fe1c2413486ae808709c447f84f9008623ba134c00311ae0b9413888ff0e1204ec41e82459516090600188d704e223fc35f86bd0632150c66788f2812709c447f89130e1204ec5c0891700e201bc0398c7704d6024c475832b109e09c447f87090372236c00188d70d5e1a7426b869f11ee2e2c54041b98656330c09ec8530d7d024e5c089170006235c04980cb85aa2c9a049c091011e01540298a93078500be487802f11de032c0dc88db027a23cc0498b270006235c5c0891705aa2c42049c07300e201bc63b8093121609c447f87131702245c13584ef0d5e20f45568b77120e2acc475869f180e238c473838b0a9504f6039807100de032c63b81b911b609c447f809312162e4c367861d027a138c62741b98006235c0dc82d9164d089624e849701d106e606581b9164e08945c0891717261b4c4348a7503a20a5a112c00311ae2d7c07f81f183aa0a6a0dcc00311ae023c0f840cb8126242c5c08917172600c436786d311d6187418c81b9019507c60468b290231010e172827111fe023c26b84ef0086030447941b984e223fc3898b81122e0b140dc86af03771a742778b8d11ed06e61338843108e20cc3ad8afa805f09c447f890f0126242c3898b81122e2e4c24584f90d9e187401788db027a237c01888eb058a2c3453686ae827b09c447f87131702245c13581b7168100be5c089170b822e4c48786d300aa024c02b86cf0c9a187413888ff09f2242c245871300e201bc0298073027a23cc0dc8c7704d61abc42188330d0a194c0178b8706ad06e609e88f30006235c047808d05ca030408c8507162d04f60498b81122e2e4c367861d04e223fc27c890b09161c4c1ee813d11be00c447581b91036293c55687e91086) (ReplayFast.packedGroup 6 0x32e4005800d0e26005a48bcabf02c519864d4871713c513f6053829f0d3a13f40ee813b0b2a101a27ec0a7053e0774659813a867f13f46b388d685171c541638b83108e1d6c4218a950076099c46f81ef074202ac0d783190515029e0538a390cc2177c20084d3067d198605380df052a077465a8660921f153c062890b80be071a46fc2c900761abc55580f48b6708c4137433f91be1212080c46b0805029e07d80a701c903ee34e82cf067e242c2d9890f01ae036c51c8a3d0cc2245c03c81db052e177c1c083f908d611dc23889a9137a040407d8a4d13ca1cd45348a7390c6273a534c4f30d5e20f45568a65035e0a1a526c1c1050d03ee34e8993015602fc06080ff01f6049c4e784f3149a16f453985b70de227b429f8a8c949b1a744e789e30e2e2784357853d107a14fc5264917921e035c2d982cf121628f433083fd122d28f60ee8391052d245e485890f01ae245c51cc6790cf6121248bc90b121e035c06d85df052a07742d986610dde1a7420349138e8e1b9a487c69d059e0a6c2d981db006e128425289e08b670b3c06a829b0532242c1c981630176004434e86a703aa19e425188631146179402485b3022a044437385ad0a4516ce0248115022216cc291490b8d361a744f7805703b6241c2518036920f1a6c34e84a113dd0cfe34d869d0d4e0cfc481c9ef0ba3127c4fe433f859e0e2c037829901ae03540ee8bbf03b604ec33c88ff0dd216442c384730ba20cfc19b8341068604a43a38317146a084a2e8c2cf19762b14094805f017e084c14586130ba2071a47fc38b0ddd23de125826e91e7115439988f3077e052c032822f061d23ce22a823500ca051418848ef86960d2403248eb8c36227413248e787422adc13a48e3868a2f622b1c5bf197a16d2207c6d10d9e158c39c410796ee29bc45541018542237c14d84850bbe0ff443080e507f226f42358471052e0e044d4806f13261b9c378810113c6041c4f587230be2178c5a989e9128a27b4133840f04531d3c5e18b18820f26a415082bb058a25844a285ed037a06b4114828701fa07da080c9a905421c94394871f13d60aec1628961128a06f40d6822903ee041c08080fd0b6e0a2c11687a091bf0e4432748d78e32235a46dc7330c6d235e1338c8691a706f414148b184160032457c1bf06a60a2244dc1ab042a01fc5fd85df111b179420148698cf61ba2431c4970932278219dc31502de04a219cc33b06720192427c6d5106f0d1c1a280649053057c3128b74903319e437784770bbd08862c38cb28437088410d40038006234a40ac0031479009e0018026800b000c002473980061ce2330c0030cc1192e001864a8c83000c3204637800618da1d9c003076518d600186348bfb000c2fe435180060d422fac0030be90036001800c8017000c005400f8006003a3fac003180515a600185688a5b000c29645178006145a281c0030a0513ae00184ea808b000c0224479800611e2032c00300c913a600184e884fb000c13e409b8006026a3ecc315061e0d3e0b7834e8f9b05246674047800607dc2f980468f87000c39c86d104720a223dbc003001e31c23d9c0030b22164c5cc42598dd2096414f444d8b7216f422684928f5b000c51c47a182a20d72170c0bf05c20a123cec54316911e6e001827d0c291e2e0018347068a0c2403284eb084e14f23c4c6f718951e1e001800f18e51e163c287070e12280a3c2ca050e1a28723bdc7070e1626ca3abc17717b5084630c861304aa08423a5c003001a002c00787c68e7f000c2ac855b0e72190237fc00311621b3a34cc98d0dfe267a335c471079a10ba331c0df053d197e00980e48c9f19ec37744b782da12da321c577145d18a609083148bff076c03c45fb87260e4463b45b18cd61b9a2d1c4db160115e624985b48ad707e430545278e1a150c5a48855104a297c52e883310a62e3c3128aa50c4e1a1434383d7090608fc3cd4511885a100a283c999036e24f2151c2a3056e24ea27cc173072913be02f856a89c726743168998898b02d402944b7814a049a25ac95b12ae246c4ac82ad06ca0bda244c3dd09da2dfa242c00300161982240cc7513e1074e0e9829688c702d415c888c88bf165433a86e688bb19dc374443b80060034007800b1081103e30e86131199101e2c889e084b3096409dc00302750fde0018597180600340058885006e00d414f43f598ea1d5a058c70d016109e615e8278860f187c18343e78c52334a1eac003028201921e5c4f507e90ed615b8cec804718b447d401f803e008a1afc70f0c9d0c1e3818cc085ef1c4463c40438e1e010a15ac4e11a6d06ce15b81b2855f1c5466242918e0a308a138c4ed090909ae270848082b711ec5fb402d82b600b2132c25118d106c60d481b081c70294071425d80060034005800f10950916001800b001e00342d0424183aa25420f4c2dd05b2251434e895082c7000c55d413b801a17ea09cca2701971a844f6408f84ce2acc3e8889481071db43ff4073867a1b4a038c0110382153a02ac03b058607ba001c00312061e2402a406f87160a5a02bc0db059e0a6a02ac5e3121d014e1918b2a80870c7c44f403d8e2200a2018c3230d7d00be3938c26800701c403780730006235c017813b00a62dbc63b803110a604e401e403180e601c4037800311ae00bc0298b6f18ee))) (q (q (ReplayFast.packedGroup 6 0x70430140478d36029c34e89ef03b600b41fd85df0bca17ac329847b142628840228bb5052e05d424281a305962fec50d89b9035e187c38a8cbf0b8d011623d817704b60032016c0a70d361a744f780d307f6273407d893700aa100406e804712aa00ec0ed81a10ad626e416384ff07de01141b18915112e1a7c357883d1086211c3bb8a950fce1d6c056840b081a03cc21c82190712268c0c181ad03f20c14180802d025e14320c1c69b0d3a060a10cc69b0d3a27bc1fd89cd0802003412981ad0307070450983dd0c45011e0ed82cd157a06f40b98485049a011a056c2c709fe1abc423875b108a2aa442187e7152a234448a889704e600ec46f840b081a03dc21c818301e62ccc39b8781043202b43114219947e0f4c05c40f38436098c0f740dd8d36029c34e89ef01a60ffc10c40d38d36029c34e89ef09460ee434d80fb014e24dc06e89b9058e011402a8363122a225c34e89ef04e606840ed85df0ca603cc55e84d512aa125c26b86af1086211c4198a950eb608c42e085e50bc22734510803b04ce0abc0f78687026a10f411180d284631a6c49b82c709ae1abc41e8a7113be096c1b1869d13de1a9c509823114421a4c2f586670d2a2734295800d07ba05a43aa84ae8463255416386a70cfe0cfc284860281e71a6c05381db0bbe194c07d893701ba26e4163804500aa0d8c0648173052608c40d18a2114360a2c50980f30c3e20bc41e878f170625542f989cc8517179c2f28955139a13fc14540dd8d3a1a6c05389ef094601541ba82cb06fe0df406e84a11056076c0e0829b0bbe06b414181a30692085206ec0a70d36284c34e89ef00aa0b2c1bf82951442037407d8937059215ac2518045092e277c27b86af107a03cc136c4a100f103ce4108aad03b60a6c2ef86530346286c30f8a5f0b8e07e452240dd814e1a6c34e89ef00aa0b2c1bf83750ad60df407d895503aa2af406f85df0346241c03c81bd008e06b41368214808b015434d80a70d3a27bc2a6804512aa0b3455e80df0bda288438a89b9069a0a0c0de83b8808b1a6c053869d13de03ec02284970946128441580710bc20b2c079404583c21a6c053869d13de01542a686f101f617fc25184a11056076c2ef804515a61b3c4dc869101b9011635389ef0a9a128c250882b03b6177c022886315fa107414d82cb13721c5c504856111060314457441d84b605cc11884c9090a180c237841c8a131424504456b86fe15aa2ffc69d014e1a6c07d89370de21aa44f780550a9a284c2ff862390c6277a2ffc69b0d3a27bc1fd89cd00760fbc1ee840b0fc62ab45388b1f095e187429f86ce8ad7058c165837d090a0a6a2a6ca2710fe1c1c165837f06fa288414a8401001a29a214ac2310536128c25081db105508c614a817d0bbd015634d80a70d3a27bc07d89370462153406f80e1019204c44aa82c904e6125c25089df105613dc0ed82970bbe0b2c329817d034626e45108a1b0e2a099c357884310660abc343843d00a915365da84fd89460ee6250882a84630ffc2688bb50433128c41541a38ce619c4242405584ce0b243578843152a245444b86230c3e284c2f289cd0076237c02a81ed0166068c069417d8cce19a424240f39372037638a8a20814f029c07980dc81a7034c3cc876681e703841c98bb50942128c03a40dd814e0e4c07d869d01ba27b4079829f05ee33ca079c17d1352249c1c98131128a0b2445b887d02a61a9c064817502da2a0c37586ef154227a4378871f0ca6264c13388bd13c6218c3578189067e273c4218845108e0d9c4198aa90eb60abc34380f3187a02cc600417d87262a140ba880e81bb029c1c9869d026203ec0be89a9150a0b2c0ba80dd02ce0a5c0ed803504320c641a48337077227a438382308773199439586ec84631a74493894505921a9c4f488f707821cb445e86af107a2a2c35f8bc50c3a279c4f0842d042108661de83b90e5623dc118828282fb1a7405383930262251410c817d05ef164c4f042198e161a743298665181627a43108267178e1a1c18c831f105e264c410856b061d05f605383930ddd04c61668bbe814f03ec34e80a7159a13f41b1838b07220bdc2ff892710fa23d445b89a91326245c55e82c708b219e42c389450e6a34744f6831f02fa1f1c1d087d115161ddc54b8b1904320c0c22181310e6e200c2cf86af09ee15323e3c2c704ce27a42f58b83137905f618f883d108e2a2c3bb875b152e2c6410c830107420e8c09b8443047e05f452145ff85ee13f41c8838b014e2b3407d8583157a101c25084a30b421f243ed884b0f8e194c33786650bfe201400b831f0c4229e613388fa8bff29a426a84d7058e17fa534c3ff0802002c01c45ff86c6128425185a10f92210432986650dc2005c38a82670d5e210c42388330eb62d82203c1db001a19e45f242f789fa0e441c58363014e2b3407d869d0d4e29a42ff8927135222f44f182c7157a251419f89e905ee19943738407122f003c005800d10c10bde163869d13260d8c3718a8313da359c17b45ff89fa0e4448b86e1048a100425084a30bfe177a48bc69d014e2b3427e839114d20d8c07d8917053629fc1508a790dce19e433284a11972002c12e8787001a21cc19f801694f313f41c884cb8b2a132a534c6f10cc229a437385950fea32e453ac71704b929a633c86650942) (ReplayFast.packedGroup 6 0x242f089e480131a7401680df12c203cc07786651a9626a40048945043204dc0ac86e90e3a27b41958729057e2284559883d0d5e17ac2734159857e0e2c1c883931326245c2c385eb0bc2139c11189e4826f1a7406f80f301de199437783910726245c373872b13522a0c4f68219001225140168961026e27940dc86250c3a279c5f089e0826f1784077c69d01e6037c10c8009128a00b44b082bf13d209b407781370dde23fc1b18381132621ac4d4831b0fa6099c4738aa7036e1abc4f285e509cd04de077826d01be1a744f4800901e600b435381590c3a04dc4f2862d0c3e27b44f386150c2611cc1238599122e10b40ee8391111e082c03b829f052e09a606a82f8848f037c34e82f701e504de0ac861d0d3a037c13689e901e604dc4f6862113ce184c23982af03ba0bdc09d41378b82179435d81590c3a15b434e80df01de278c004894513d203cc10c802d12c20afc45b88f510fa26f4273848b0d5e20f44228847156620343ad8b630b5214fc09b844314d61b544d4831904ce09a40d9818107422ccc0288247104e1dbc32b863882b3037c34e802d12c200244a289e9057e03cc10c829513da0564357883d155a2d644f282c1106203bc4f185e5137a122c58689a90e42324a14ac2c110a61a7406f80f3043200b44b082950575056634e80df01de0562160c0ef0d3a002406f894501e608640168961057e2e3c55386af09ce17945ac89e4857700c435f8993063227843ab8591122d0a5635d80ef04da1a7400480df128a03cc10c802d12c20afc353807f00f607741c885990dd21d1c0ac86af107a2a2c01886bf13260c640378ac5053e0b5409280e482b31a9c4318a2881df09b434e800901be25144f480f3043200b44b082bf116e23d42cf828b052a161c48b823d03ba0e44374871f0e5a27b44d4832b04ce0abc519835f1656214c42a8859154e20cc3ad86af161a0e841d48461026603bc0ac818a855f1874310862d13ce27940408613079a223214ac6e70dde23fc68e872d06c6264c4f689a918620c8c3e88a8b0eee28cc5e283010c3a31ec4f3428b87261624377426d8d3a002406f894513d200b44b080f30ca619e433d8c0b122e0e4c13686eb05161c7c39689ed135218841af428b81be1a744f4826d01e619ec33c891702a6302c3298009128a08640168961057e22dc47a887d13c60a2c40789ed0c420a5435782a9118d0a5641e8843151620cc5ea833118a90a2e079869d01be27a460586530012251410c802d12c20afc4d48269050217944f2428196ee187c65f426d81e61a7406f867b0cf20bdc48b426993c626f4273848b0d5e29b4157426382e20c5c3ab822d042509660fc831684331bc410c86790cf6199448b89e907261c4c375858913c5086637886e90dce0e441c083930cc2161c48b40df801203cc016869f01bd07a649a8a1f174a281a06fc1e90b2a037c37186df07ee034e0ee829f01a6134c5fc40df83d216542cb821901be002c1c88258843307a42ca8597043208c637483910489088e3dc8c06843307a42c685970cf61fd420387b083d3128c10c86e70cca07a210cc2190dde05f45da84a1006e0a7a10cc39107261b84203826d048907a60f48abf15e61bac373801918120d8c1c58391072617ec0be84790e96101c005825d09aa1f2400b8c8f09ae359a0f4c6f1157e2bcc37586e700320e441c98665080e002c0f441a18eea0c0a00cc3910726003a004c00901e61a7400c8a7283070b6410d412f8b0e347200cc1d501f6060c0ea80fb01a60e4453485df0722128c33c800f092e2142004c0f30d3a00b4004896100320a840ea80fb06e6256c2f985ed12d61c540c1812e8033075407d81f1147a05f42038a690bbd0026079869d00320a8435586ad05760b040ea81a11352249c1c08009043628e42f98219137906860ea837304d2248200cc5f301e61a7400c86f10342088c37481d502fa0a7a111c1d507220e041c9840714d2128c2f685df0cf2003c0f4c25d0e2a005a0d0c6f103420e441c083930cc22a7448b41a18de2068454789e883431bc40ea87070e2a1c4c4f689a913c6203c00486e90b1228e200cc1d501e61a740d089bd09e600644d481e907260a7c0b680d7124e02d411841e983421a744de8019135213cc0ea81e101e6088c14f829703d2249c07280b5014a08c6357883d156609dc18c831b158a264a111c69d003226a40ea80f306c60e2c1c88993122e0c6c33c84f30d3a17b42ef89e907de179c35789e5107a210c42383dd155a1f9c3ad85c508121a0c1d0421b8726035c14e401989e60754079869d0702002400c8993043219946058a3913d205d406b880f124e27b405a862100a5086637485ed0bce1c8439689e913ca27b467e89e2834303cc09781d501f6060e20383910cf6177c14f84d30c9d05f60708a38825f075407980fb01a60e4453485e70102128c2ef85ed0cf228e4372800f09aa1fc43e78805002e135c59a8a510d5d034e07d829f0cc628e4069803481f70e4c14040f38d361a7448140dd86560e8a069c3ff0bbd02b61ba8310814f1c1c51040558c3e2c22016c69b0d3a029c4f7802d09f9011e005800f105500b6016869b014e1a744f781db008e2af409884d3008a177a023c69b014e00b434e89ef0d4e255402384cd03b6177c23d8045176a05d4242817d17f6)) (q (ReplayFast.packedGroup 6 0x1c644dc45558aaa019201fc4a5007d0b0616085fa90c325ac5bc8968909f0a2414182cf018905460a7815105110e6e03e839a82f70b34143403f893205ec01f88478bca2bfa413ca05143a1c644da477b904e1dec50e870f1369209e4db8a230e2a287a40bc2cf050d200e191831f12b51fd64cc8a97135d05ee24c817a8fb71d0c55c439b80fe0e6a3e3c0090f651ee61c882188d371ccc3b842af8e6631220bdc03f0227129457e403f893200fc2f2817b02ee044c01f85090792184c23d869a82f7044c01f817b055e1e662f283c887c71eb41444137826e218201fc499007d04de350882a807f05ec089803f06b613cc25382af07c6184c23d800f07d201e42f7813687c7096c5158076855f14f4186861882f70abc3cc83e3007e05ec089469b8bc61bf20bdc4a702f620ac34d85e3106905ee253817a8f33044c157803f094a0eb42fb84a702b11e162538074875b0f241d683e4855f00fc089849906b613cc15786ad06b6003c1f583ad80c60842157c25b0c25044e1d685e302260abc37147579346289c4b886e50061044e1d685e302251d5633e82448227044c37146fb8f02277a053c0a7144e288c37d8a1e8d532bd44b843c9888a0f241f24113822600fc1c183810eae1aa227ec5910ea9044e3ab803f022619841cb42c1858213f438789b88f03273426d89ee8dcb286c3108a20822712643ab81130b221b942c68163078e177a3bac4a5094e210440288511076218400b82c709b2205a3abc07d172a13ca14ac0090529044e01f8113094a129c3308075072917e603f839482270eb42e9803f072612942538037006600d439b829b0a7a10f40938061028604fc1f28c83051210642fc811305f10eb624c83ac8eab16343a2c69111091cde5ca83c900f1141e28389588d57270c50589ff18822832208caaf18990f1e20883c708050b1e16389b30e22280a349c61f14b50ed619583b485cb0b9414243ad8d260eb401f86aa8c6717c4319471d8016005a355c71d0d551cd627689e28e3b129416c4707893e2eea355c6ab0dc51bf600581368dc7127c34146ab86b613cc1c586a98d5a221424f86918d4a245a1d6c35b09e600fc34986ab075a0d6c27986ad0d521a4429e46ab86b613cc35583ad87360e5c1d686ad0d510eb6225835b0a7a129424f84a707d200d42d7803708320eb414d46ab86b61ab41e886a90d551ab625284a700f11aae20a853d001e002c21d849f0afa21444308cb9100a1f3c26c854316162fba354c00f001622d41f546959426277c4e68a27144202c45044693807e1982341c0090d062892348c6e30d9d029e0538a250dea28721d6c3af075910f6050843c8d071a844f54669943e26dc38c8a068ccf28a41118295852a288a331c0a501ca10f408c4661894a129c03b43ad875a16fa31cc2f7144e287c3808a068c53233435f444b882e112c1f6462380c2018c1ae45ff88220f1c1f445fb944e287c38189b6807f126401f45ed930a1a944f440a78de6029a2c5c9ed0d4a26222a6c267135d139e46684e7142114ae35189808a1b08240d644fd8dea0b02273ca190c3e287a01fc03f09ce179427e450984b6094c30a44ff8b1a086227ec03f09ce10441ad84f3001a096c5fc44f78eb6235a273c01507d20f942e9844509ce13ce0bb816f0a79139e006816304a606b2230c3930722003221ec141024d101e2038a2508c2289a01fc499007d1076221821883770c8c0dd403f802a107401f84230879134e3108bc688f3045408b8147018d110e1c08912807f00fc20e807d00fe110c23c839a89930b2c14144798ba601fc00a8be10bca076c1f281ad00c60852230c7091411110e20e803f00fa00540088415024e018421ec5e507c90cfe19f89d4883b00fc03f807d06b6004400a83eb00c2049c20a839b07d2104429e847b167510562c8853c807f126401f4407882a101c51144158de61bf4503403f807e178400a803f081317ac1f444078dee281201fc499007d0ffe17388d287730ee44f243fb944227a42b88a02807f00fc2f1803f002a0b6217bc2f714421bdc50142f78dea1c3450442c194421be44d9403f89320bdc01f858b08ee0b0214ac3fb143900fe01f85e505290fee50b89db102e281214ac5d3002a0f9414a84450a7a0c342ed81ac807f126401f437393d615c4502403f85ee00541f48411093e00fc160c47b04150aee36a86cf067a1d12105c3310bbd00fe1e882f706b600541f483eb0832127c2028a470896116415d820b0ca600fc2da85b707621d0201fc223027228a446682c106e60fec01f86a113bd0fee3508bf0807f00fc1fbc37517750ee62b889fe807f206c5278aad14fa215441784af153e1a1464e8543007e26b21b9c6a114410cfe2a189fe8663076c5dd430593ca27a45a289e685ef0abc2f18499002a0abc16cc5ef07d10b1e387870d13590b064f189cf13d2205c4f342bb8576108c42742bb8a7a0c2436a42af8716091a14ac5d3002a0f94222844b0a7a11f4186826d8bba06b2123c49f0431088e3c28a1f14461c4c50342198012261c35289ea841712641f583e90896104423e417f868e01920b0c41508960f920acc07700ea01e409bc0090f6d03ce3d6862881df05fc2d3816101ed011e006804681bf0024512402d8b061b9a004c0090d3e25f4004849f176d002634e80df01de) (ReplayFast.packedGroup 6 0xe1c006474180161eda355c4a50f0915562a8855489df018c277445186220c54129821286c308dc1b043e585c6228a089c85310aa2e3c41985c50d5500fe24c83e5022600fa1f2c4990bca00fc22884a507c91cde4e98571139d0dc61b886de8d3f14cc66345ff93a6122c4dd45fd807200d426a43ed8bc60fb22e9c6a5130116de39985fc8a531c4c4d945238e922b8a286c80d167900fe252803e89bf0b74549444b889625ba16cc4e705b2287a269c2e3050512de23d867c88fb15ec2bf800e8897272c4ee89531422281c13c8934887b17bc02442d99432272c4ee8a1105b2281a20cc8a114010926187824907750f464e2894d13ce25a44eb892f07a203621f5c3d1137a13d449343d189b6137c49142df85be10f21adc61f05b3195456542bb92d2275c4d88a0108c624ba0efc1df02c109b6351898284d31c3400b4221861618620ecc123062d058623b847b0bbd056628681d90019049e10181ac807f126401f810b8bc60b6201fc49902b20fac03185ff06b6112c1f484a7024e042c01f85eb0be6072411086cf0daa1bc419e8161057609b45238835006e09a434f884884db2a7c25383c90f6a15ec136416189320fac031810b07d217cc0e485eb0bfe0d6c2538127007e240c0b087ef0f9e168400b87c9100a212c32982808443127c1108682879301dc03c80750ea908860ac849907d6018c1f485f30bd617fc1ad849f024e00fc1e8890311a615f4110872d0dd505662538159093217941e485d3093e049c01f8a4702c21a0a1f1ca6b13b109b61f1853d08fa0c2c13643e38bb611ec0d6830b0a7905862db816117a2206428641618ef20c5c0d6853919e5043e1958bc4821b083c18b410b8932211c01f812707c6024425384b7083205841f483e50ba601840318737093e178c2f085e70a4614a454f810d06321dd411080a70e82042c41587c9002e2104425880504ce1954269410b821616ec2bd8aae8217042c0878a4c8eeb129c54e410d8512043414144b78eea0fa42f784b69143150c4eb45b78246164c2db44b78dc61dd41f485eb024e024425b82230bfe00fc1e8849f1206231a25bc77507d217cc2f583eb00c601840938091089600fc1f184a7153e12dc55588a1066e0c3c55d807704252aee19b830f094e06a439b48a18be617ac1e8874101be22842bd8aaf0f9220143e78017060e212a557c00d041214e418b4aab87d6018c2be85b50e5a088254fc1230afe14f23bac5e30ee91de618582090b6e10543bc47758ba6049c01f83e3094e02441e885e10bca179c1f2806100c61cdc3ba86e2953b291c0ac450d8a1a00323daca3f14a21d523bac49f04421d1c2a586e90dd621a43ba86790ef3164c0064221894e15f4110853d179a1bac377864f02461bc4329800d0f0e10ec12e8805002e084c13386210f6a0c3a39bc3370ef22c4a1f1c44506b61eb42e9830f06220f8c09283d5040e080c39b4a93875a0392547c949135a0c1c5004a8d80fe2d6a543c7f90965158e35982dd0ac52a0628f8d00824f049c2f185ef09320fa20ddc62d037529fe35986e894e71d242e24a6d84ce008a334c2c70cd11cd661989bd0e6a273a47bc8f713d929ae50f85431405237e144828305d20312427c7251a3510261a9884e824f049c20485e509322bfa44dc6c10d7a2e8c310899d152e26ca427c4a7109d1e664c7836b13490a7609d848505391b963108686824f127c0938682814b029401a46df98ca268a20bc9a1132e150c4c843ad82ea0eb21b9c37314490f1e4d18a2713721b9458c43ad82da14f20b2c57f0a7a05942dd429f859a0a0a093c1270d9e1b5401f849f094e105c1d682df0b6e164436f83c7147d075e14f813b03ae00da2dbc6ef11be14f21d6c499081200fc69c85e50759105e204803f082d087e346821f0d09049e204803f024e105e2c98bcd0b26174c24c849f094e1bbc03a85e50bb60f940d680631135049e24c8126852b050c5ef412788120a542be84a7024e1e6429e4127824e018409f83e50832105c2db4295881200fc24f82951a720f1c4814295893e28a41e885e10529075e0eb829e94d31c2421d4a5197f619824c3cc2111f923de4f18543139d0eb61e483ad04aa003214ac2230529225e4c389788813102444b84a70932294403a849f0d060d6c01f85930a7a05b447b454d8a9a252a528c49f0d06102424c835b112e129c1f58061024e14f436785ff0b22291636f8a3f848a2fe42d04a2b813e00d24c3c365134d10262048499096f0d6c309849f096d095630982550c31244e4ce8b6b12d5241e316803092072f345f0854b0b261b7c040861504a2091225bc66f0d051026204803f07a2126457e83eb06b60184253849f093212dc469857d0d0512de29e84b7024e01d447bcbb50431070e0e1828291bf11d45ca48d38446231e514829485ff1ddc17f48bd931a0dbc4b94205840a1862134c29f052e09a401a443d887a0a2245ac29f052e0b3c43a48af8d42279a450c419082e16d2204c4990811225e2ab8afc8feb1fd43608b49174512d625a8964911b0b8c14243ed8bde0fb243fc2070c311c2e3858a0714461c5c4db470b8e1626d43888a048e171c2438589ac908f211c57e487d82e61212435c7271569218e4cf8b6b12d914b6399852c8bf717ec4318a030e0626b2431c7010e0a26ca2fdca091442))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c58587f110a2036463b4a67862e290e2538209094a01da2d6c2ef032e299a125c73d19460dd416b85ad07820a5c125829c8ef31cc456d41d7894a1ab401a81d6868f1cc42a98adf0ef201cc1a38837089e29542dd85b5153e147c0cc490586f61baa462c0b504f5222e44588c5120a290a5fdc887118224045214bf7854e2d525b0ca2116c2284a5faca11143e2b2c4e546cd8e661b340394ac195820c52360c9a5124224fc4d7827912b5106636086bf0832189419f4809901226ec2788922901313b427d89248f331e644c7436993fe280c4e08b35140109c618d84ed0fa620241b483a104e221bc3f94bef931e351c49e410f935a280c5038a01021e25925f1ca1912de26dc50f828112a5074e1c381d297bf187c3c74bdd92ae260c4ba8985050224ea5edc6d508ae20da234c9b308d226ba5bacb7512d52f664c089830c3e26125eac23903912bbe06d8aee95b72b6c3bc487f806a00dc14d4313862621fa5e9c50111292d0e5a18a1e8d8727fc3618a10969700442ad84eb037e237a29ac4a7094a00dc5a543138a6a0c4a5c8c13b090a2e44442436d998e084a130c36d04c20e9a5e7c48b0fe61a325e4c593071e1baa5e1c9d30e3222cc47888790e6a26ec2ff83f10fe606042b985a8978315242a387f2976f06042d440418ff21e343dd80408ef31b3c3bc86d089bb13740928d3e974f048c355c10d0d55137633b820d09ba10b430d4b4d885619d453086ac95ff13bc5a64a678a3e299a3d9c72b174e16c43d98b1115fd2e9e39586eb0b622c425d2c6a513051c562a987310e2911761c1845c97070b5c5a0c38105392146005800f10a12c863918aff8cda1ba23f8c00b001e00343f84851801a214257ecab7180d23ce4de831b16811ade60085a8816f02dc2a284b08ac71adc2b147fd89f61ff21d9c7310765202e24f8b82821f1c3c08740d38722034a131c17704c51b363668bd285c30d2c170466b8e0631f2232c66f15fa152c55f86e70b2e1192284c66f0e4a1b9c2be85870dd205dc232c1630bbe0914129861b0a121124335404185720102057c465015d102602f84088ac70b5c2b143c785820f1a3fec71910150ece28a83b289b313643fe424986ee0922331c16d0cc5034e33d80d284c701ec13146cd8d9a23ca578c70118811f0e03187c290ef151443b4875801e2c8206cc4f501b1118e278846289bb19dc57f43b1876213721b8c2fb06e114c62be8d1c8a5314c4294443585962bc21e2c4350789133e2678874800708ec00143a9810e02241d447fd816e15143fe4ba18ae606042d34643988e190a3ccc799138226944ae8c5312452e66215849296c711243264469935a26c45c989a482cb154c5b18adf0d9e08ec0b28bad08d20d5a5cbc7ef14412e56506896b1262271c13c894e9727187c5654ac996d62b24664425584aa06c430c4b8d847e1bba5c5cbcf139d2e1e49689af13fe2fd44b34b85846e01925c1c4a7094a21b459c854e970302840a080c496ff2f744ef4b7d93ca25844d489450502279a5bac9670c3e25a25b9c9390f1e256a234c143029210c429e84690b75059656f855315f2145c52a844f02ca2aea5b7c9af1332259c50989d513fe24b41b58c5296db148461446358e6618d25b1c7310aa62b7c36787390892113c0b28b1696c327344ef8acb1411228645088d296bf13cc55d4b5b84720a0a5abc2a5057a24725a2cbc9168907a650f8267140e24d40f48ceb11292d3e334899d129e0f8c4b589b3091f06dc15b848e969b1154328452b8a56284a5a5c0350f5d28ae51588a296930f744e64b478e1e2c625a2c9430f6e269a5a1c9e913b21b0c5014b0b80162c2a04ac1af01292d064a289a900ba258259fc51f18512cde5388b36959f0f741428283015606bc5674b39834e00da38bc42315751c5631d86ce8a631c5438b8a028a5314a44d6420589d614c431f8204905b207c4164b1187060e143a041a1863e2c641b281a08517110c1458b110ddd17e64ce893d0f1e263211fc07d0bf1047e1d083a3047e055408f4b318e421b9a596c4270c252cae4d9831b12d52bce3968af2965319d45f14b2788562272221c4430ddd2c16375825b160922b621588ac86bb13a4116835c964b05a40b981169643002c0068cdf0f9d2c5e030845515752c5628486150362175a589c31f15161ddc58c83010c3a31ea588c3910e812c2e006800f0f9d106620c8a18960f0e443744b05872610ea581c9af163226623cec7f5082e0cfc20c86251632269c3ce89ac95ff0e342fa80769007200c35f4a4793961e145234afd8b1a1b9a57ac9ed11ee26a454b899295b709f42ad809b0da50b9636a82e5017e09f239fc73f0dfd051e0a3814905092b06129831095772d0c29e4aaf801e32e2555c01101892a7647883dd194d29e64de8571138129ae04580870b55231e19c88c687cf0f9c3a48cb6949b265c5b5896485d70bac0cb83c2948f263c54b89a4907721442a1883a81e703cc0324903803607ba471c08701120e9a3c3c00b0f0d05fe46388e302fd234e39c86d4918f0c441878121040e01922a8c55108ad22862138456812708ac0494849955a2a2c5d8456b8ad60a62423c95b006226da40cca15140230dc34247ef8d4626123dbc31f14f11ed619183008f0b272c4dd8543138116c62c885b08ef30d1427547758712) (q (ReplayFast.packedGroup 6 0x49601b85e30bde1294253849f0a720f2410481610af606ac197831480c717a4031410d976a2eea031c037024a129c0318015093e14e4104807b02ee043433e8ce503b1018e03184a7006e129424f83c90ef216ba105c45307d9018e0928037094a127c29c8063041201ec0bb8317021a06ac33e8ce684130034104831704b617bc2018bf880c7127c25384a5024a00dc33085af079216844208075002e17c42f185ef0ca6082c03185350731082e2bf847d0016097463b824508761e1c00b865310ea0d7a09bc36d062d049e5098b351399049601b816100fe01f4356853903b62dea01bc5e9006e04dc0bf83470416005424f81250bc6042c32483f7024d080e1b0896a824f049c19883390405049e34f8554824b082c00a8037026e05fc03f807d068e17c42f1810b0c92049c18683310f5a04941cc841905a214f41418285037e0f52198c42315c90c3601b813700fa01fc10581270bc617c424f817f068e1c1c0ed84190a7a04842188363061a06b40d78139058214cc0eb86a909ce0cc451089b9076a2552198c2c10a661aa42738c5b066228ca299c2c109be14cc29dcbe3142114ce27386a1144226e44b8835f12a9137e5be89e88863076c008829709be11ac2b14203861e0c4410181210a762b9403241278aaa14cc101869f062a0e6411b81db024d0d864ec8a0d1262253c06c89c68663214c5c785c71825082e356813682ff0b6435641378bd204da0acc015002201ec1bc867d03b104de24f817f002a17bc20181370662056403d867d04150cc624f817f002a17bc20181370022069c2ef830b0d822eea16dcae3177d05fe09b817e83af31745094137826e127c0eb87751775075e5d38b94826f1294253849f026d018e25284a700ea1f243e78661093e01240eb82db1096231c2d68063153e071c5f642db8c5a0d7c1338c7700460c6409240378bd200da080cbe9086201845f34037820200dc1ba870685b310ac2ee403785b618e4198803700fe01f408083990832178c2f7849f0e6a1774273869518320b6460883610d4223da1b0c6bd10a61fe425783dd06c117763388a6085b70cc416d80730a660ff216dc10106620b6c24f8011006e01fc03e839903b617c42f185ef00921cd420c847502420c341848533033a06b436986d50d621acc30e823910da072408c80ab0bba30642fa89cd107e284a2facc5d0e6a22bc32a8acf138d17762fd8b610e6a30643508c13159e26f223ac3fd0a79106623a847116750ff62ac84eb106e080c18a43318d5a00de0808331006e05fe25284a7079100de01b84a5094e127c03a817e806f040401b83318eea1c1a185c25b0cf90b6e3c58205041e1b5418a812104f900de25384a50cc200d41e4803700ea18d456d83990d660a6a080c5e90201067e39a8179096212cc1ee878482f31b0c4f240e781ce067c0bc4101893e0402089ca01142a3084505410182021b3418581130bc60b6c2f7832f0a660c42197c63907fa1a52089c32f02021b3418585e309ce14fc31c85ef0e6a1a5416c8c110d7a215c089880d06c20f744e789d313b217fc02c432f8616040436684a70c722e9c2f18aff065e17bc5c2430b8202129c18585f5094a0f242f183310a7a048420c83f914ad106603986490c721a541f483fd17a20c3c101806508ae11bc23585de87fb0b6460884e706321064089836107ba305a1b0c6a113790cc603f8475084611c459d85f106722a442ef430b8bde0404039830b0bc6192425284a7092a100c521430b820201cc2538ba702ff129431c85ef0bc62d9a039c73300e5040624f85ef02fe178c0808c23094e1a54608830b07fa00e42998311062e2fa40d58caf17750c2e2f18c2305b617ec34a82d909ce14fc35e88551066129c25280790a660c4418b831903f206ac2ef86531052206216dcbe105b62bfa080c17f0bc6129c2fa84a500f20fa418586490662295c080847108ae1eb42ee43318bc605fc2fa8649094a0fa4253807914ae040423884570a7a04840328203061e0d841988126977f08044e2430b82fe129c2f18079177e11c429e830b068617761ff8124861717c42ee830b0da61acc14b8bba86170d141858bfc977f05fc253807914af137c5dd4a5193be27344b88955126e036450944df83b62cec5da829708ea137a2fac4a70ce212942fa807882ff17bc2f1817f14a22bfc2538bbf14ce12941e481d90a66295c33e4bbf894e178c2fd8ba7065e2e160078b6694a317bc5288a67894a100a528c49502fe178c5df8649094e1294521c3c907d2076433e8a6714862944090853b061e115c5c24bbf894e178c2fd8ba7094a17bc5b34b958bea19cc0064b678e6a100c51f8673001a21443f88aaf08762c2c67e801684432e54501417f984617bc0bf84a70442178c24a84a508060fa41e481d90cfa299c5218a510a762f6c5298bd483b3177c51f81ab03b11b060ed8b3b176a0a5c33e82dd16cd0c4e36089ac85b7156441b84eb0ab609f4103831284430b6c5dd417f82fe18f421386d5044214f216dc2db177d308e34f84ea959725e44bf897715962602610c4891389307e387883110a61e3c5bc894c981f0e3c1c686918d222e420e9c2db03a5302e5c08314981326a4601c6a512e90f461e88a0a824b0c441878121024a024c46f493593ba28444e5896f12a6036449a4a9f90e6) (ReplayFast.packedGroup 6 0x7426e899f136a281448688910cee16442b684ff03ba0e442ef8133141e06d44a8860304ce101445a896d10ee0c6c6488c07036e1ef45598a4f152a1f441ef81ef112a006c3b483fc836b16342c985910be610fa099c5e514cd007600e81330e4e2222099c58d026600244f541338932007444783310b1a28a42b6833f0d3a285c50e8a050cce288c31085430d7a214c42b8b8f0ff2200440684b1167a0fdc2d285a7090604cc4e4890d119622442f985e512a2283c57183d7036a007c59980970fbe0f84263433f8932043a00ec01d0bd6114a0d9c009133d043e00489da803b06cc2f1849901ce163400e89d913d226cc506899d021e0cfc50689e912d618044a786a5036e301c4c287bd061a293c38d84e70b8d043e4f489c70be2253c087833f88fa30ba087c9b3165601744b5401d836600744d88a0b0b1a279c24c80e7133617c44a6810f12d211f45d2410f84ce0c6c0db82b71172239c50c83630e3621a200ec1b309321634073846b003a17bc23e85f1021e278c4d489e5137a25140ecc61f166a099c090c46d0e9d043e60185d30c3e1a944bb897f12762cd42458120803b00742f78734803b15b42f785f1021e1c6c186801d12c226a44f288f31325043e087895d138626944c789410f0a123c4e5410f89ce076419f8a4f021e2154423433f966a0da44b38a1109160cfc63f410f949e2ab442a882f1006043c3a7826712a507660ec898c803b00743528976803b300c2e9861f166a0f7440d8aad163629f43f4880d105e00743528b51194e22944bf85410a8a0f4424441d9932e266449e848b03b111ae24c81b301ce16344eb899108d62e2c23ec2d1147911ae2f1895f134e275430f8a5b0be2250a0d9c58d036608640ee839111690f4624583f30e9e0f442d443fd96b20ff20d9c453080a12642c68a290ada17940048a17143a28144b689eb136a283c4ed887707fa187c486889116ee06dc15b82671036207453e87ab0f8230340f78b0903661d7a22bc5ff13b10ed636983b50d9d114e2c985910b1a10fe0f4866086d30da44e943c987921eca21cc72b0dcd10c646e8c9b11b110b647f8218855b182442d8628800f0624156800687fb17cc4a843f7887e10e42d243ed8e4218da1eac2cf05310f460c087f2879329a455743b59766327a1bbc23b16c50db62948826800b00143694251905a1a120b1c66f06da10b4201808102c609442a586970c290db60748a3504a6152a1b0ca1f12a61e3c4db403f8b9e00fa1a3c4e7151620841a38629174629745814347943e28645258a1086731ee432743318e562222131c9a512ee227c4a04099942e283c3128a2280a7002450e403d80a60b6401e884d10b2098c3ae875b096a0cac5f58099123d0cbe33c8b8c8613199452c4029983e2e3c184882f151600a4430430d872221a2184c8190d0a1a1c5b9854d16ee32144a442b5836e0c6c47341a5856e246208fc5910b26003a06ec48b100e20bc15a85a90b560fc42b98bc081330cac06e87b515c2061c0d28099023d00f6489803d117e138a16cc9e30d4a25fa131c85310b21eec3ad82630969014e16c898d00a6256a16cc2d9007a293216cc85310b21eec3ad8b1d096900f6401803d12b1098e19582748417164454d42098e4e164c449419f8ce222b20b2c73102c90496105803e8203243c45140e98ce6186a073c03701d201f42c9838f02462f2467086ef179a213c378871b0e46194c253812506220c5c24f8319020207e40d481ab068232bc07385ef05d217c414380ab0bc605e44eb89dd105227520bcc4e7168611a40bc819f0ff61fe4527883310a620643c78bb112a50496091838f00f604da074c5e9006e0494074820907162ed40ed8a3914fe01ba104c037024a03a41c5828d041216445c88a3d0d6621a2092c0370e4e0dec67088690b1a164434840e9806e03a42c685910bde07a4253812483d3005400684030cf62fe2092c03701d217bc2f885e30b220494330800f155e04ec428825d16161fc43c380170072122c38c8081100a076630f8b35024311b458640f3871a21a2074c125006e07a425385f10bc617bc0248209002a0034085867915360b645a986ef0de21ac435984e70c920d8c24f80e90e6a04840ac8203022e153c0d381a90bbe0c541f7831901e607644d789ff141a282c4a5892d0a9a2f142808c8681e70b6407989a713b2275c4a185ff13ba2124125c82f1619080e0a3819c81e70b6401b86790a9e06bc0d381a9037e177c18a80f307de11ac238831908ae076429f82db0e921b120acc73509ce012423c815882431cd41b184e700920484184819d022e2e041428159926a080c1e88159170e27520acc159134e250c1da895e82b305643c28543166a1d2408742098bde178c09284a7006e07a4356800f155e0914428825d16161fc400b86530cde1c645c9880483d30e3432741d9936e254c0f489ca82b31af45808859138226944a084f71245049601b884f0afa1c9454d849f181d018e495892306b624ba01bc5e9006e049409181770d5600dc092858f00c6076403e801519ca05620ecc03704c604960318037024a1294253849f03b216bc16c859c83b314e424f84a7094a15ec12582090be2178c2f78661006616b454f8bed066e024c18a412580c600dc09286cd00e60dd41bb852f0eaa12dc1fe84770c65))) (q (q (ReplayFast.packedGroup 6 0x13ca00dc49f00aa007400d802b001228145e6866f0dce02cc2158be1164e02bc30d8a1d04ca177c1f783f913921074215861b03f20d8c4cf849913b62cc401c809d0d8e26d4244896d082a1f8c18d811b05fd02ce00d801d00aa00fc10c40398072283a057c42b14690276215867500fa2c9c30d84a709d606c4029c2df082900fe5e6866f0726091201cc63b007e2c52015c01d003601545e6866f071e05fc122401b8932015400e801b0056002450289db13d6288c2a18053133e00e410c84430cf21d0404e896d159224cc16a85db0435008631087530882120c2458021091a1f7430781fd0edd014e00e802b06f6015437786eb0cf2014c10c409d8072110c1c082cb0bb60a5a029c28d00a62e42037c9cb17262842029c381024600d409b81db075500e633284388057007402a84991452006c0048a05136a288c4ed8543007200ac4cf8a9710a61fe4257821907261d0433c84430bc217ac09d40398dde2dc4375402b803a00ac332842c803f2a6c00f86ea806b048c1c783108057006c3a3801d0dce01545e48162803f0e4c428401b803a006c39086eb15360024588401b803a2a0c00d805280330e4c23080190e39006e10c802b003a12645148055001228144ed89eb142e26d44cf801b01fa25b42f3831b12a2324426c8035003e1d0433c8cd70bca30c44e487d10faa122c3bb883306022c343038d46803f25b44a88c91094e26d41c986ef0ca6007a01ac31b06ce07f40ae8c30803f054c133831b1196224400f87d30faa1eec419832118021a3200fc267112a24cc06b8bb5094a20d200dc49913b6267c4da8a05121a232c448828d003a0154507803512da01bc4a880af0e82116433c820b19ae007c00d82a100720d5439c86cb0e2d00e633c849913b62b3c4e483f916761ab200fc61f0cb207f43c7882d14bd006e30f8267003e027451787730ec21e7c01c87d30faa2e3c3fc87a5044e2cd40e78a41188e006c05984b0807304d401c40af84ce187c1c986ef0ca61e3c417883910421d6c52f80b71266235c17e8894813b303453b8626803f15cc0c083a70fa61f5c5c7880d0c4e17142e38ba110de0f5c256801f023a033c04e406f82620e4c0374035933e26d424c89db140a015400e869312a2090405782a1057224cc0c187410cf217cc25289c9166a07c440d80d5006a1fa40688b3a815f26d418d8a0509b2232c44881d5015e1d040a9839303061bbc49986530312314c58783670f7a1efc4128aa9101a297c23181fb09861ada057c9b50636281448688cb1122116433c85f319ae27245c98b35102620745c7875d0f8202bc13840fd8432129c0158055094a03f435680750df903f624c81db038206b4204821480df2af40378484816f035c1ea406f9506126403781bd0d5901be55e81d502f60a7c1668af701fa08cc0fb404180b6266a015c01d1506126402a8219051a23fc1c586530cf21bac5c8815302462a845628317026e20dc36481f9035206ac5da84750866111403780c901ae175c15082f900a6078420f8a29005610140048891121a28144ed8a17136a283c4b689330c3e0104411860e8057043c0da8a29021e11a4357883d108621145538aad14e2208441987e715520da415d802b0c1e05ac05b8b74839b002c08841b5940a285c4e48b93141d05ae64e816b13ca221c4e1848b179e15bc1f9846682d705ac4e2861f0c1905ae64e81cd07ba12245e783f30609058e33c86fc82af2f64565413b93920f74507413393a628c44ff411190a22abc007800d0fe22c2c4028b93002d015624f805500f601fc33085ef03d103b650f81a11309031e063899680ab002402a849f13d503461f78488818f281c4bf8a01135a27fc31281a080b7263c59a899880ab130400e83388073238c3f98a41063a0e82019c2671205007624c858d0b22164c00e8851023e245c005800d01a217a400b85e3161600cc21d883b0b4617bc3f840338b26164400e800d023e002c01c80d10932178c585813b010220142f4801710a2163448b803304ba016c2f88c770f0e1a9402a888518b22d02019c0d10e3616442c9801d001a047c00580390932178c09d80810bd2039c01984850b1a245c1ce80ed0f5e0ed4242813b0f5e31dc1ce8aaf001621442b6853f0ab62c8c0b580c710e60b7408840ed803a164c27e40d18f8e007600e80d1026603b42a586b3147904ce00e80d1093217c4076854b0e361c9c59084dd0b1a058c5dc813313522bd44bd89e9128a0c7c0f1413382c615b42c6801d09ba03440768b210a961c9c0ab8bb9180630bc18f85f10cee04cc2a18a9710ae2164406875b19aa17bc131413392fe25241b281330085058e00e80d101da152c38d858d0b15055e00e80d1093217c4076854b0e361c9c59084dd132227644d389dd1286055c23e895f0bc60adc45c89d482af1264068801d01da152c39389a7164227642f8894309ba264438d89dd063e19dc4bc8897113e04ce58987d081db19dc2c8858d04ae094c040861b0bde1442068c499003a04cc0b183830b1a28a433b84dd047a15b419880091196243450289eb13b62874511854309fe0a340ee824307de06d442988570ff2200440684b1098e16942d3809702ae03b424180d0836b22d443141638e421172099c58d003a164c2c881330bd6058a099c4990012276c2c689eb143a) (ReplayFast.packedGroup 6 0x80404ac0950965033e25989de818f166400b859c816711542b340af801227e204ec48113f501be00b85990dd9016e50989df00321e0458d40558d9e113c2df403d88de11ec2de403989361274415403581860ba428d87cd023100ae1a687330da100a639886d10d9e157c39c402189822eea00fc285102a030c11c8064803b039c4fe401b802e265200cc9df1692284a00bc499002e15f400d80e70a121c9442781650612007410586e7003e008458280350e1e0062010c0170afa006c184849f0bda00e400f8021093e1c3c604401f8072006c00b857d0e4a1b9c32984990416007418480e70a1205944278029007a2c1401a8019003e00ac3a586210bc617c42f7803e8073006c00b857d0e4a1264105801d0412002c00685e30be234942f78a9f05c60402014c017003615f4184849f0bda126400b801b0a12039c2be816506121c943738653004200a42f885e30072139c2f7849f181200fe58c87b710a625344a58941171e2cd201cc10f13b100a600d80170afa1c94373865309320c2407385091322266c4ce8621133a17c42f185ef0bf211b402d4021802e006c2be849901ce14240b2849f0b15006e00d800900422d344cf80170cea14c4511857d00fe1b9c378872d136a00fc42c875b0dde01f41ca8729143a0d8c01c85e7164e25442aa8c31005225b2010c017003615f4010824680a705341ae403f963218745944021979a0e4401f401b8036082c24f8009142e005c38f8a230e52287431084990e5a26d4378801b08b2276c48688cb0afa167c33c86ef06c608641c5899f063e2c64429884d10b22e3c3ae875b00a6254413383a1074a0b0c181830103fa0554096818a8037127c004801b0e82008401e82188043127c00480170e5a26d438f8a23142e1ca450e862109321bc4010899f1632276c2be82190516194c02a40218012285c00b871f14461ca450e86210de2006c3a0857d02460e3c0108855104a1bbc32982590c15015642a883310a62e3c3c7895100a7179c2f98a0f166a272201ac0170afa2bcc01e825c8057003c005800d100900a603e80170afa0cbc25386ad038210640294021978a0c6401a401d8cf61b9a00dc49f002e15f419c4017893e006c3788017003a082c01080290b26082418486688053002c007800d155e17a4134843a80431bc444485e90cd1007600b801b0de2088c3858219007a00ac2d883c8802f006c3788029007a0074105830d0bd2002c007800d155e005c38c8b8304b90076014801d0042203a00ec01b0de200f41b685b10056007201ec593173500ae3368b068053006c3788219041600a4104888f0e8900a610c85e900360b642f68719181100862c985910036223c08f87410016003455787130a06005a00ec74114ea2aba00dc01b0bc6127c24c801b01ce015400e802100560c2401c85ef005100e65e6803f072610ac5f08b17033d00a6015849900360074010866f0dce1c9c0738bcd094a0d8c302830900aa00a427c8395080605a404085f10d621acc3198049022e00440d581a711d62e2c30a854f084e18742258651042e0c4c16c8543119e00f2010c01b0bc60082014c49901ce082c393832e8043127c00d85ef0932006c073802b0072082400e806f0dd60e4c373866509ce302432980210a7e0f8c279841f068e02742f880c68043126400d801d00de1b9c332802b09ce00e437583930ca61cd407382091812054c06880cf05b2129c2f880b3083e13cc27787a1005203b40d780af0f3a214c42a8857171e1fe44198825101a0b6c257881914d6283446089c307a60082057c4e717e900a6014853b169e2832037c01b0bde00ac00d872309ce00e4104849901ce015400e80af0ca61b8425284a700ea17c407e80dd0a7e105c1f1810f08d201bc08d853d083e0d1c063c82f06c21e3c2a1894880df11a403780c6821f2d144ee40fd83b61acc14b40dd8ca6039c27380d108d21cd406782d900de02cc08d841f0a7a13bc10a87a101b903b60a888de8053139c01440dd8ca611a439a84e70d66176c0d681c9050a02ac25881790ff60c7c419836081ab0f342014029805214ea037c4e701da139c0ab81a100de2862068c9dd13b2115c3a940b388d2139c1a3882f06c2206418f82ac815f006c3918039041201f40158499003a1bbc1b18173094a129c2f884030092177c59c86b10d662c942a78158807300e424f80ae8073006c24c8055003a2a6c37385e90ca600e2057c01b0bde126400d80e700aa02bc39383950dc21c8c015801d094a129c122807903b6106459d85f107de1ac435980490536034427782150f4206b40e48285015614fc39a80b309621fec3fc8a4f0fce214c08987f5148e284459a8a1e81a314f45af813f0cc502ce4ee899113b202cc5a240cf933a26644d08b01131d02ce39a84e710f223c445989d3139e27744eb89a713b227544dd889b0cae215442b8a8b154a20cc40680dd07b6061c5e140af8036126402a801d0dd61bbc39186530cf200e62f781cc8057006c2f1849f0072126400d801d16a619bc38d86eb150612942538075005602bc2758353169502be00d801d16a619bc38d86eb00720e4c5418653041217c426f85d309be1a945ee409d93ae27644ea845704a2292a01cc499003600745a9866f0ca61c6c54d8a8300aa002c2f185ef022100ae36786d306ee)) (q (ReplayFast.packedGroup 6 0x9a6490895b01b2269a132c9ab06d62652131c6e902ee1b9a130c93f127224f448c894306d61c1462941e993a2258c4f98929137e07a44a3406d8e4e01b212ec2810d42258424f896284b31c9456c4257889a01840a5857884a30e14005424785322a8c0b38146848b005c4a341238eb2048a120c65309d102ce36980b30da108261aa820880531bfc0628003005108fe00b89f2847b005c4b142338d9e30d4368422b817e0b3c14240b98b0e02e2113c47b018d088e37a82c304ce0c7c1b587a715a908461de83c3049a09ba088c015079e084205cc5890015025e07b80f9012e02e202bc2dd1876015c5688110843b1cc459f420d8e621b3a0fbc67117c9038e0fb820d092e07cc0ef820f17020a1416880e2841b01fc106830f04b6128424f82198c2a186c224842e81c70c3c18a820b02de038c00585950cea117c35a84d508e2186a0fbcbed066e0b8c049828503ee0c540508141093e04a20f9c4a303e5085e28d82e90182045210ac2d11015084e03e807f072d016e5108a131436187c02d41a193ee06844f9420b862a0c3c0b7839884132ecc3684203957e07f41c7838d001507f655f86eb10d2165c00541fb8dce1bac12d838f0cf2002a091c7190916048a0a3c1470335077e107831482a3077c00540818cde054404041f786f20c3a0f9c4a100e907c625384a500e907be24d807483d306dc1528b5503c729bc59741d389ce23220e1c01713c107064938945137a273c06c89e48353005c4fb418b802e27e20bcc72d111105960c585b482a3099430d41318b2e132a08cc55d0da504061c9800a818b1b4c2b08640816f26ac646894680ef08fc374847b0dd5017e1718a7a803f007c251807700be2782048c2d10509017e02f871b020201de02f871b093200da038c2850126302a00fc05f0e5e1c6c03b8343016e024400f807102320a140628b8117660c54107807501ce12840bc41198d66017a038c119016e0244323863b0686007c02f807717021144359807082330d0c02f871b050a343c16881c100ea12845dd401f816e024402f83430232192c32280c3003e343c35a85d5097d046605b809100be12640e186b303dd02de02f871b00ee0d0c08c87d9016e15a411584b9051102de098814f016d04c606280b78d660a1202fc3430da6017c05b80170233155c01b405f86861b44369845502a2004402f864100ca2f5c05087c280bf017c0a78104816f0d0c36886d308aa05443ec822f0ad20194076814f0352041203bc34305d2333c141828501ce02fc05d81d30456019403b86d108aa1b4a03bc34305d20a1405d8283199e039c05f81d3035201d411580650de21cc4399871b016e04640f18c0500ee01ec109827d084a184c329816502621b720b2c34305d2333c398816510ba1fe41a182e9050a02fc66780e70176074c14181a904561ccc38d80b700ee01ec109827d012214fc39881e3015607c203cc5f10bc6024a03bc12915820e64188407580f201dc03a800a83c70ba414280bb199e039c28984a100f201d42cd85fc83a70d0c0f441198e360ba41a18ccf003902de38d834305d2333c07389fd06860ba414280bf0506333c07380bb03e608ac03281a910fe1cc438d8119180a1bc40f185e30126074c109827d05ca10943098653016e0c441b186dc816f0d3c05b812883e70d0c5298315071204a20f1c5e30e620ba41a18ccf02ca0d0c174872f199e039c4fb885d0ff20ba41a18ccf01ce0a1405d81190156078c0f8c9d10f2a27820f1c1e310be20cc42e8b8f0de20d0c1748285017e333c073853f13e6024430e827d13a227d459a8655137e1e3c300894682330ba408c805683c71ccc0f189aa83df0d0c1418285114e024c06181e98676294a0e1c34305ce0ffc0e18285003e02f4061863d17ae04a403d816f0426294a0f1c7330932039c4d5415186861b4436987930c96191c0a28151038211420eac72708ba117c44c81d48247062427d85aa8223144c0d5805701b607cc08884d4801f003c08740478c7a2cb2007c09b0245002e006800b001e2d7448b87b1002e1a8402341d5802e2e720e7cbff06de0e8c1d3821d04c2122c2d486430b5507364ef8543144d07264e684ab0b3e1e6401b89be838b2ecc05941bd85c632bc542809f83b6027a0dac3dd09e2122c0d8c411166906ae1748b65187605a410141a789161ff462687eb0fca1d6c41888d70db6351a0d0c9d113e202c44fd419f93a227ec04e8b008317052c0cc418791f2005c48a41838ae2262c0c0c01712f904f63c1813c82ff26e400b89aa82f71b5c5dd417993c2040635089fc813f228c04f810082ab005c0aa416b802e27c20b2c0e713e1055e055815682c70f74539415d8dbe0dc445e415993e627ec31289f482af27cc4e8883f137d05564f081538d4a25f209fc6a113c500162ae800482771a8c4ba41378d4625f2098c9ab06de25f201cc937054e0a3413987bb171e255417982f5036e0e745aa827513be0c642f48a2116ee286c0988733075e289c45589a3179600e2098cb77036e30940e28a2681bf04c406f41358c5e18c2098ca13171e277c53281b7025b17c44aa41238da618fc441411f81b611e208ec1b70c5a1e0a08cc4a116720a0a089c809138213d4495411188260122087c6d10d9e0d1444140fd8006103a06ec0ab114503461ee8aad14e2) (ReplayFast.packedGroup 6 0x6ca128c98f163e26620bbc98f13320f742e485f10a0d018646988a100c2109c0bb424d8d4208ea121c0b90dd508ee00d89a284730e7434c87030bd22672063cd6b0a0a031a117c1db039d089638c8bce807f1c3c01f41a78e02069a110c71917dd087e38c8292810319bc040400789ca001a10dc7191a8d085e3bc8036842b126440542058cde184a0fec715006d04a610281f0817b18d401b4075817a01d205dc0bb00e9028e05180748143028403a4013802604a2008c0110251039600880e483df005c2f180ae83d327dc4fd86f513f90746393845d0dce1bac33a8250839f12740f7418d878606341de41cd839a28220e4c9a313be24dc4aa8971057a13120e0c6a30d4225fc06d89e281d3178c0e0400d801a22c407441c1802e1b8a0d6c455077a0eec0a5823500c906a62cf819983520fea040c89d0101063612685b282cf012410b82e90a362da40b38224830b030440b409b83060d1404d85690d9d060e36985650c81058653b874c82a30e0437485db0cf2086c14e40778cde152c2848b8900ee098c1c68151018e11cc530415b8352053206dc2dd01b62bb40f9414d9442047e35089e9093e27da089c0c119d1043663785cc81db286c5098a270a46057a031c97f030625ea01bc499021a13ac2f1803706a603b201bc5f1029a04342a9811f002e17a42fd8499006e2dbc2f7811304e2018c110414d823e04342ac855309d617a424c80170a5a16dc3998517046a17c409382d705c617bc0a68112824f0f0c1dd81690979047e086855909d617a424c8017006e17bc08f81270b6e1ccc1578517045e08e411a83c30776063400b84a5094e01d40c281ad03b60e6a076c4a5094e03b40df8074824f04342a985ef0a7e17a424c8017093e178c39a8127183222bc39a81270bf6304c35089bd13c60d6c4f4412793be286c51089cd14262cd453b8b50823f0b7417882ef021a154c2f785e90932178c00b8b97024e047a086c5e90932005c01b810d02b61cc428f85e30d722b9c17783b482b7126408685ef02b6127c16e85e9002e00dc25284a700ea076c14d829701ae061420c821302c21ccc57c8b5e830b100c1858a3e82b7178c00b8499021a059415785e90be217bc0c28b97024f056c0938b7e82b717ec556882f0a56187c0ad89b91412255461689cc824f17ec093815b8d46056a0c2c017023d059600b8bba82b726044bc898512fe0d6c4bb411393be286c0ad8a2080c709c43cc811300c60f745478261034e09a20adca09126e273450981b512a90436253810c829b1a8c1458980821b126400b810d0a5a1ccc2f88ad3093e17bc0e086a114a104362f185e90932053400b803702b60ed4398816517661b540a1853d099e127c2528a8d00ea2eac0864165802e126401b85e902b60ed4398814d093e2a4c0b284a500ea2eec5da84f3072d056e24c801702b505de24a8bf300fa2aea0b2c01700f62a3455d415b893e08545dd414d82b61b3c35984990bc617c42f78017029a127c4058bba82b717a422485ef0be2178c326823b0da61acc5ad814d8932005c52886a1093e0702090c14d046e09fc1ab411f84da286a08ec49901cd040e133861f02422dda07dca21144e273450984ed160100f601e81f305ba03ec577804881c317c40bb803d009203ec24f897d007a1a8c24f80e113f903ee289849709460b7408f40e18bd2144c2c1872514c6096455f81030899036638d846480a3219c08e8852807b127c01e89f101f6127c4fe849f092e274424f84970bd2258c40480d9007a27dc49489bf0e02014429f809d0e660d4436986cf13ea145c32a864503f9014624f89bf13ee130402885f1128d0146380848b188629c440385ab030a16942ba85770ff61f9c41988f91176220462683d900a21f841e5405180a21d4432e821e81b3127c4b185e9007a03ec2fd8497093e07cc070880902b627f42f189f301b227442fd83dd13ee220445d88f9135624a415c8189016a12cc3ff8a710eda1d6c4038463039e03244be81d10ec503662fd815b13e6274449480d9128d038601e8176808b264448f898f127a03644cc403d8a1600f439e86b905da328c0e4403d8be200f42c08585099e133425184a103e6178c51f8045176a038201ec03d0485038624b849f03d100f628580fb092e127c0f981db0be217a42f1803d054e1dd420081f71676094c32987310582139c4a389630a7603844d38921134a036462240e1865618a41af88531986283201ec5e903e6076c2858bb5052e134407086b31676066401e846f02c90a9e2f481f303b6142c10982a70d660a6c26880e11676096c00542a78332095e0b4844c834b095c49081a51235095e12b82bd057224fa12bc95b058624e20ccc44d04ae0662149c79718622462129c4d505261ae20fecb9313e503ee0f9825303fa32d4153864f0016090c0ed80fa854f128c25084cd0b2e2912129c1f304a61b84121829988c2100459d41c9893e0722129c1f3157e1184121c49f0be2072624b85e303d107161da81c5053105de24f89f082b707244dd40d584a6090c06a80e880ef152c3378b8902ee031c03b815b08ee2cea14fc5e90a2a0ecc35c42998da22eb411942918a3e2b9a146c9e11562258a145c957127625e448e80d912ed07a60f4897c84e3257c4d389d3128626444928c07156e0a420e0c1c112c1)))) (q (q (q (ReplayFast.packedGroup 6 0x4c41c083630ada00b407685ef0206006c2f18c45141a27fc4f289c312ce0ed410f87190a7e14343eb410396a61c6c1318b07001611dc098802d1572149459d81ce81db009432985ef0b822d4c38d8263160e002c23b8a3b071604c41c08b3b039e1c6c01680370a4a2ae40e240a7848e05fc1bf8146812f0094017c03713f900962f1802f002e025c01281b2812f025c32a815a812f00bc00b8a1b0d42127c4f3402f93ea27ec2f889470bde26fc04b80a70bc603b40ad802d13e227cc49480b1005e2742076c65300da006c393802d0bc617c407589f7022627c44f9870d0206067c4b1828d0982054c171872701d9044e01684d709f621ac4ff810312c9041e05583e482070af408340ed87022b3409a86ed02ea197c51540a7987e27f2052c5151a01025e4fb8097005a27d432a89fc812f27d433485e309ce17c42f789f7012e0294503894913fe26b40288964814b251c4d580a7014a27cc0818962814f28444e5810312dd025e2f185ef0be227c44a3866909ce27ec1398049014e12042a485470a8600d447c8881135626fc4f9892909162c341618189007613ec418882f0f1a2a2c196877f012d029e4d58267014e24a409189be814f099c024803507ea2154419874f137d00d6174851b006a044a012c0250bc617bc34a8099893227f2012ca210bde27342f181d70be225545138a1b004a1bc40b18681167e029c08f893713be006437d81b0804b178c0eb85ef0be2289c0dc802505ba2cfc39e80b90d5206ec04c8185063206bc07641bb9436273451089df0df62cd45678a4f0632215431441b9939a286c510811f092e277c59a8a4f13fa215407383c6804b0094528805b05a204d406e4025804a02e411086a88367005c2f78139092e2eea09cc0170be2255401b80e700321a5400d8bbb0272340c02140a785ee0094053400f8e62003a0cec50b0a1e26fc35d85050bc606820c0c655149505fe1a6818d050505e60b1877a82ef15c40bf41638d760b0401682c682771b9c374838d026102e651389b9142602e45104139944e284c4c5897103762882021c043144104be24b85e3005a04bc07389fd01b604bc0738136825f006c285817715ce1cc409c815b005a17c406d813b0087289c4dc8a13131625540978501008504ee0bb80db0a162b9c09c813b01b61cc400d815b0d4626044bb898912f204bc316816282ef167c07041398e7a312205cc05112a900b62f185ef005a04e439286650cf619e40bb80b9001601f412b415586320c8c187801a81e7096c43e402d8e4a00b4392813901e62ae40aa412f8c5a2d1a084c6e90dce0e3405c40f38a1208fc09c8725033a17a40bc8771025e03cc4b48a1902122852097c12f04c608c2079c725027205e43b886b9054217a411f819d01e6006c28484e70302256c4d98107136d0606079801b14b608f20bcc18102f206762f8824482f308fc09c87250d4a2b740d980f30036142439285e90372279c0ce89e9025e098c349800b02f226a20dcc725005906ce2cf823b12c106764f689e9020e279a084c0511361015608480548147228c43280a31216292209cc1770e4a04e41c8839301722a6c00541398272005c0a9419183220ef41e0834904dd05de3928869048504e628581c281e71c940fd80f30171047e2858ca28063047c00d86d70272304460d862d00621a844298cc3128905b624c897c814b270c4a089a50372257204cc2cf199d016646686bb0bd20162041c62b0c4a2fea02cc009013101161be837f00150106020816d00210106052816d0025006e2f785e3131e17a44ce8999010626441ee817712e6093402c850b0be2006c4d180411946263411c8aa513421cc455c804480b317c44c785e31332006c4d1899700b224f2022c17712e617a40418959008a147c06d8b3f1946067202cc5e9133a1c040bb89730106264402083dd091613b425787fb14e21f9c4038c4d00b2247c06d8992833b25644cc899d132624f44c6819d0e3606ca0cec051134104560df84bb00ca0b441438285046e17c42f181c7092e04d2032c2d10bde17c428d8c2b018206146688049022a08dc01a8b6901ae01941db819d0e62188a0dfc2d10442146c61580c1037e12fa112c505039e04d616881db026906fe0e784b9045e0a1414383ab0d9606fc3d0422185a2125c0e7822f026b0a5c3d780e582e60392020c0411322020e24c8994808321c447288a90956020c2cf85410a8a150c20b89950bd2005c05e899d134617ec4c685ef131e13b424585e31332010440d8aad101a20bc11281350cb617c411042258aee2eda09ac48b0fe60894347865d0ede04d2041c5ef132e020c1298d03049b09344c940838106127c4ca40838be2263c2f18993131a265c0418725036503d60f6840b03962baa041c99907ba265c12985e9133a24f4133899309b60a4448f803b0586020c06480cd12e60b443d781cb03b607b44518b370f45020e129899309b60f744cb8291123e00ec16185e9133a020c05580f515862b5207ac1af08fe2ee2041c4b3010603d2129c997095625642f485e30be217bc4ce8999127a08ec0228251131a01444d0821d1771094628f873d183908ee2f780e083671a844d140fd830603f437f41778d4608ea020c041001205dc4cf40418a7e265402089a1095619fc39f82510c3a12941f480610e62) (ReplayFast.packedGroup 6 0x62011c009121a17bc47685e912120134027806700d201ac025814717f60224042808b00461ea43d287e91062329c20683dd07de23c42ef86530d12327431686f101fa2442011c009121a17bc2f48909009a013c033806900d6012c0a38bfb03c2022404281ed18be008c0d780ff0511031639880c480470c642f788ed035e032447085e912120224042808701fe0a1c17182e90d6623a446a80230fd61db43ad80f7051e0e7a011c8ed011202140458ca7081a0f741f788f10bbe03f43298023122103fe47681af019202240428087011602ac07f8ca7081a0f742e183ef11e2177c0b3865311aa1a243e280f881ff02ac04280870fc61fac538876d01f223540608c6111e103260448085010e022c3be8caf05a21ebc18c836302e60a1c064816107de10343f5876d0eb603dc1cf88d511d203fc1d5877082c3177c0d1829a8017176c0ed81dd0176002c2148612828f178c09cc009121901fe4fb870d13e101be1df826f049e01fc03d806e826b178c4ff412d8bc62752093c5e913b103d654580f5022a048e2f4815a81eb03d42f1849f182103d636b80f4822b1bd448340f595161aec2f185e913e627dc0f489068133026407a88f0821b1c3437a80fb922a00b447e40f5893223e204cca8b01322dac07a890d0de6061a07aca8b01322dac06fc1870dea02e62f4890881332acc2a188fd0012243404c80ab016a235405c80d18bc6240205ccab30be223644558c07054223a421e8d2a813301ac0348067009e012c026832304f6178c5fd81b700bb17c446c4045802e22ea021ca25003317c400c40338ed61d9c3e5876100660cd2017cbb503e5008610480b2803b01140de40198bde00742e88019005e25c401085e90132149402186f1156900860178971003224dc00e85d113de17a42f1805d00a6008202ec9cd12aa282451089b900ba284a017c01904e600bc2f18a50805f02e42f4802e8173178c4e68955003224dc00e8a13017217a451382bd1412288446189fd019f047400d40b9941217a446d8a211372017664087fc803317445dd801d0132006402e85e90087277c5048043039a178c07d405d803200742f480430c71006600e80a3003a28244e68099137217a4510848b005e174416e89ef09c2255405c8a270bc6284c00c853f13fa039c067861d094a0fa402e40cf9426277c5868831105e037c068897080bb277c4e689550daa018418c805d12e1006604c89b90bd2255400e8a09139a17444f782dd1442277c5098019175227f43fd87ff01ce20cc3f387c10036086c2448c070ca60fbc4b88b3b1146129405d40b994122734510848b1372277c2a185e31426006431687f70495028e2f485fa808702f44fe401d803a17a4510401d803a178c509401d8cfe00bc2f789cd12aa00745138731001e009c014801b137225c40db8c070f7a2a5456a8937043a04bc5dd401d8bde19fc00e81630086340c05184970b822942051c9550cfe00740b180431a0625c40db850b0c5a17bc4e68049194a0bbc65189df1a56262c10080ab15d1010e33f801d02c618b42e085ef12aa0124021851f194a0bbc00c86fb1a5602ac68080cf02c225c2021c5ef0b82010c04c8a50808719fc00e81630b820294051401d8c5a170400e811501ea010c0e480a39776014e16881350145010e33f85c10d7617bc4aa862d003a04540178019003609444dc80b900860c7c3db8971021a194c0d7877d00a6205a07ac67f0bde04bc2f7801913be006c4e68955126e072401d84f51a0626e41338b470f6e0b0c42986530f4a1f9407a4115803a006c33f86bb0b82048c05c8043022a25c2091c515003a006c4aa8d01194632944b88b571171007604c801c823f083c0e7411982de0042083c1cf041e13a40ef405b93f626ac4a3862d06bd00e61878389070e002a017c02f023e25c402d88530072049c08f897100b6214c5c78a1b14422734300812312a900e608c8515023e25c402d8853020e1cf46528ca30d72178c2f8898b0072284a083ca211436016c513862110aa20cc01281070259049e2f180de8233286c5108a270c42016c42a8833004a049c08c89cc824f04b408f89711436288402d8853171e048e5bb85f71425047e02d88551066214c5c78a1b144200942f889550bc6284c30f802f144e041c5f8811f023217bc4e6411f814a340428e8018823328845048639090d041e51089b905821e3a02dc05b0132277a06ec73305c60d341dd83c302d20ec40cd40978bde059a02dc9fd00b6282450d8a21006e025c31c8ad680b7037408c81630bc627f42f785f1095604e402d825114a1016e5408d03026a041c02d41198d7612ac4fe80e7078e1d5c68182e30bde178c0dd8a12822700b45dd40dd93fa025e00b8037144d01564de89ed139e2c044f240058a2a1cc435c855d000a046414f84bf00aa20da04acaad14e202542e44025804a00dc4fa8097004a00dc61f4097804a194c04b8b5301ba04c42668bf903e5037601280dd022600dc0a940ed8ad2000c0764113806e2782076c235024d03763298097004a1c6c1318a3b16a600b401b8b0707020e2c098800b003611dc0768b6d02b60b7461587350be2178c59d80dd020727d44df894713e626ac0ec89d081bb252450089ff135a274c099861f0d262c6c06e896481db17c4012865314760e2c5a9871b160e)) (q (ReplayFast.packedGroup 6 0xa0c049831500722e040a08011002602ea019c2e3066e2fb454080a500e10006002804113e2178c0ac800112c600cc4d582e3066e029468082850bde135c0ab40338002258c2f189f313ea00140ac89fb003217c44a386f90bd227dc012878f105e2124007c2d1026d00064fa80d10bc627cc00289fb05f600642f8894711021bd432a8b7707ce204c5278aad103e21544178a5f03022de45e286e5194210dc199825f08b601a43c887ed03fe00042104005808227c400c85f1128e178c4f986a7001617a4398801f000a043c007896313a227d40db8b77103a1f0405b89ab00e60cf4366888306ea08d44be803317ee24a205bc703016d03462f489f68083006402089d10d42033624b89e0816f19fc2f889470bc627cc4fa802504b9010600c8041026d02a62f4873305c60d340bf86ff029602ca020c59f095601042f485e3034202e202bc19d0fb50106054859f003202dc00f8041055e015a020c6a70016167c06680411355033649485f1128e178c4f980b9019313c41ee81a6816f02a44b180b90be2251c2f189f304f202da062c137003102e62f789be816f036c49440a993c2029e3508018813327d44f889f700fe00943108486811f26ac18d8719128e023c05b406f870206b4169806e810311cc23b8080808317a416880410e6603740fa80a681171ccc61340898fda0f12043c733184e037456982350ad101e603c897e810b0b0401686688107249c4d48a2d137901e64c08975130a247449d80630ffa25da035c3910201013e0c5837280671cf4177819705d6013a004c0090065011600480450a4d01a60048b3280cf26b40bb89a880c31ebc6578b3f01c9017e0b8822680bb25fc4ba87190bd22612010c017069a1c84010404f878608d41084045809e22dc3508044809f127c45d404d866e24141248130808b0114468404b84260e5c12d80d4807301ec03e80390415002e4fb85e913f10026004890d00160172020c34d0991002e09c804d00d6013c034804b00ce002c445814717f601040d78089011617a448480250c3e1a244188b8f15c6017c488404182720104488800b00bf00dc47c40418016010446e804d00d6013c034804b00ce222c02f85e90016037c044808b12120094345882f0132239408e88f880bf01ac0348067009e012c2f180828083002c004890d01a20104143828905420b8c18c88e907521f5441980b88083002448680d10156018446a807909ae017c0208d01019217bc4764041801624442f48909015220e43ad88310f1a021404388e9058603c41d488e306320c7c3be88e511c20dbc066891511ea00b4020820280bf002448680d1001617a400f80c51212239447480a9058620e43ad88e300be0d9407f40d18bd224240868911018a23a4381871901f503161a684d280f30024486800b00f202e605c80a98cfe009464e407980c223540558009121a0134035804f00d2012c033800b111602140438831105e1e3454580f905420b0c14188e906320d3448885e302be2fea030c00b00122434026806b009e01a402580671116022404582e90bde03042f4828311da23c44848025063201e4488834d11d201843468831171e2cd406840618de21c640304079811618843b286f10e1a018614888fc80bf0c641a683a911d1010633f87430dae061a011c2950081002e0f0802300be002c4868061004e1cc407b88e9034a2cfc15188dc8017017c01182a1028e078416282c905660afc47488d511c223741a6843505c20a0c13e82a90126002c0b085d90f35018602f8023054217a42f7807911ba007c05488e111f2129410a849902521cfc085806104fa1b2411540a985620aac46a88e905c209f4015407980be008c15b88e9017a23e202fc04d009e019c034806b0096051c5fd80891222017c47e8009121a17a42f7890911da18b41f8882f151623e40c38789093223c202fc91102720134027806700d201ac025814717f6008c1508089011617a42f7802d1212006431686f50d1e20c441787e5151601e435c805f0e7a237415b88e880f323b426b85151539017e35f83191a0223a416182ab1632235447088e50efa08ac08e80790151008e026804f00ce01a4035804b028e2fec0f08089010e022c004890d0bd217bc48488ed0092008c26b80c500be244431680c91a0200b447482c100321a3c418882f10721e94545875b18be1afc1d381af06320dbc07fc77d11c1017e26b805f01ee23f427684fb11e200d446a40f78e6200a2062c02303c2002448685ef11da17a4484804d009e019c034806b0096051c5fd88dd08621e8c3d28ab3106203dc48880c9004e031447480ff005a1c0c00c40ff8112022c64e868f0ca6187430a820d045a220a064c8fd09da1384478849711e9008e004890d0bde23b42f48909009a013c033806900d6012c0a38bfb03c20224043802311ba10c43d187a9152a1e9455987e9101a1f544188ca707ba23c407b891111b623a460388e50136003c378871b019103de044808b115618b447286890d1e0fc432986f10dea23f408489148047002448685ef11da17a4484804d009e019c034806b0096051c5fd8089010a022c01181cb03da1ea454a87a50fd220343ea8831194e0f7447880f7122218b434783f102f2029447e40f78112021c46d80fd11d21bc438d873101930e9c64e89870db6) (ReplayFast.packedGroup 6 0x278c005c009014d001e003800b0db20062005c0070013005c00140078d76013c203870902d5001605780038bc627cc2f88947000200b44f885e913ee00144fd871b000626ac38c8267000e27d4012861f05021a1c4b1883904121d6c004810301660c6444a89290a422b9a004c00513f6001c4fa85e913ee178c4f985f1128e000c4d58001005a27c438c80250502258c00f801b0c3e099c34388390eb61c6c004897d06ca235c04b892880132ae46158224800f17a44fb85f1128e000c4d58267000200b44f88719000a27ec38d85e313e6001c07e809b0306258c00d8319036e0adc04788e712520d94615897c800f0004016800513f61c6c00386d30166053c0048963012225f4352846513c1002600289fb00021c6c00386d3005a02cc0a2812b0da218744e885e913ee17c44a380031356099c4f887190bc627cc44081b7056e002c18d832900362b144be800f171e1e943dd83df04022fdc004400f800a27ec000871b000e1b4c01680b3028a000c4d585e313e617a44fb89f10e3217c44a382670da218740db82b700160c6c00d8ac510621e3c329813b00ed001e2f489f70be2251c00189ab04ce000401689f10e3200144fd871b0bc627cc18c80070c3a18f439c8963036e0adc005c7830fa620c457d4007800200b400289fb0e36003c1194003800200144fd871b000e0d4400580030a2e003e52a82048017000400381d513c200144fd871b06a20fb42f4802d0da202cc31f814b00de054a003c5f1128e178c4f980010bd200144fd800712c606dc016871b13ee27d45bb881d0f82002c0458929057a09d418c86d10da603b416b897d0d4a0332005c001000a27ec38d85e9005a178c4e8800b06321b445d980b28017178c4f985e913ee17c4000800513f6001c4b1894713ea2ddc40e87c1036e1c6c13a88c505420a94494897d061a0542003c02d0056021c0548020800b17a44fb8001005a178c4f986bb00fe001400381d513c2002c4e8809d0b4602e2005c0050002001c39385e913ee00b44f885f1128e178c4f98c271252002c4b182bd1186006c337806c8017074439382e310d6002c2a583850102031a003c001005a27c42f489f70bc627cc00389d1016202e2003c5f1128e178c4f989ab0bd227dc02889630002001435d802d000e00d406082e90a36012420d8cd1050e12fc0498446800f17c44a385e313e617a44fb805112c6099c00080050c5a00b403f89f11252001c329801306320c7c00d80e3001e278440e875b190e0d8c37786a5099e2a644be401397a61afa007c49b0632171c0d78289018601d408381191795001e13387b70f1e2f1c00d883906321d6c24d8c8706c60c441878bcb0142081c08240058bd227dc2f189f30c5a0004016807f13e217c44a389f5004a00144b1800f1356099c3c78bc7106220bc18c8b8f0f1a2a2c4248ae307ea0ba416881af092e24a44be828913c202ac003400f800a258c2f4802513ea27dc2f189f30c5a0004016807f0d7627c42f8894710d6135c00789d1013a0fd45c9804510a6215442b89bf171e1e34419880d0a422b8c372892903ca079c077400f800200144b1800b003621ac17187270bc627cc4fa85e9004a27dc316802d00fe27c42f889470d4e22046138519151224a42458099007627843b28753106220bc19383250a8e2e3c3f2882100d2171413580890c11002e1718727005a28dc482804d00be01b2002c5e9004a27d44fb85e313e60004016807f0d7617c44a3827316ee016c4098a4f103e215452f81d3178a07e41bd815480030344000801b008227c400c86a10d4627844be850b000a258c00789fb0d362e7c009400580321a844f086a312fa036c494804113e2142c0028001003617c44a38d0315721df42f789ab0e6206bc4df822313f5001602089f1003200140058d031829002e00589fb12c60344007c001003600642f889470bc627cc316808d0229002e0028319008227c42f889470bc627cc353800b069a009c4b189f5036e2ddc40e87c104ea0a8415e8a7b0a3e24a2002c019026e0c6400085f10bc6004c1ac800f000a32bc11b8bae8027000400c82651356006c02089f10be2251c2f189f30d4e002c2f48731043a099c381892905860e843e987d50f7620cc6038963005227d40128bde801f000410989ab0632006c02089f10be2178c1ac862305a200140498121046e228c5d780150f5e10bc079800f0e762ae42858060801f178c4f989fb0be2251c4fb86510c5a185c01287b6800b0b444d5801913f61be400082650be2251c2f189f3050e02ac2f489f700220b0c49480c10025000600783190be2251c2f189f30002258c0db800513f617a44fb81e90c5a04f2007c5e90002258c00289fb008227c42f889470bc627cc4fb805113561cf406282d7158e0dd401180ac800300640078000802318b430840018bc617c402089f1000200cc4d589f3000a27ec4a380110a2a1ae439d89f70c5a099c08f8071050a0c5401c887a80e30c641a0824111f500462f185f1008227c40008033135600144fd894713e6004418c834100e2228c10784a909d2142c32986b90e7629b44fb40718bc617c402089f10066004418c800513f600644d586f9015609fc432801393a2178c4f989fb008227c4148873b13ee17bc097862d137e278435f83dd09b62a1c4294011850a))) (q (q (ReplayFast.packedGroup 5 0x244c4871b0e0d00364be82ef12ea25e400485e9130a0bc449d82670002017417489570542005c073897302ba178c15a8980800700244bc849900050026004802d0032003437a8122801b178c00480210056340c0168c13000600ac2f48021001212ac00e873d0be2039c54082e3001a0a0c0c68195111a2aac0f8400d869223bc1a58555084e003455d807b09e6064200ec4ab004200242f8812515020b8c2f485ef005a006435d80590c92008c5c782db035e0a0c4778031003a108c248855080631a8c3f78983166a25da011c4ab004200242f78d0315020fac2f4802d0032214c314831905c61a84011402b805617a401e89e91352000c01d85e30bd200842f780090956039c2f8801b00620164012803e807b002401680a680630124168802d007a014c28f8030807b012c0f881db195d00ee08980088063063c06b8116804317a42f185ef001200b400c859f09561aec2f8800301ce038401840098012008201cc0d3026100be33c817d00d600ba01bc03700d619e401a403785a217c454c8caf03de027a01ac29903e500862f4802b095617bc39a8021029a006437b86bb0956150c35085e300a900ae24f8002805317bc01e402783820062010c0090032000c24f813e8003004c2f78021004e00b40148001073a1cc42f48553006e2b7c1068bad04fa050c0a4800d0b762e6429e400d83e215ec2bf8537001900a60168731005200aa019c02d183100ae01b8000804f00b408e80008043004c2f7802d004202f40004023937a2b3c4e7402180421cc44d28921004607f401b849915be26bc39f89a70632256c05a85f1034a24fc0f18276804700b40004021805a0004398851f0d720bbc14885e90aa600dc10b8adf041a2eb413e81930b7216fc2bd8492802b039c0014013801200040048a27093e032a003c5e9001200642f18007002a0ee2003c0130ada074460284990bd2178c009856d03a200640038c0501ce008c0cc856d0026074460280e70036006400382e301d20ee4316802106320d2c47786bf084e21343ae8027157614f403e83ad023615ac5de8062804f15b400981d1180a1aec074819900320ee4316802111de109c0f882e301ce2bfc5f082550c32219445886a30552018a011c6bb0be200c200ac6d7180a033c17d81990dae17c400a862d0026001c35d86a11776278c16b8031109220bc57885ef14f1008600b80190772004c17185ef111a0a0c53c8735015606bc2e58736803f059400140159402279c2b880090031004e0078009003217a40d480130c5a178c1dc4013835200642b88067000e004c00d85f10bde25144de82670451004e08e8c04801f) (ReplayFast.packedGroup 4 0x17c417480150bc6228c05f80bb04fa0f3c088825506a61df2007c0650be2025a001c001001e17c4013800112ca25244d685e91406005400d8003003219ac3e987bb180e04d2001c0030be2007c075802705e600e401780350ddd009e35380210056000e000800d003204fc2f1800113fe005400d89ad001a00641b580a3003e17c44a482c30006259418d81b711ce099c2f48a028007003400c8003000217a4501801f01d617bc4ff800d003217c44a489ad092e04cc1838a01093e07cc250886503d6024c0fb8caf0f5e03cc10c401f801a0004013892a8023127c002400180021aec00885e9010900462f880010012007c00a801b134e250c008895f005a006407a87d10cd6049a008c01f000200244a180150036269c18f802d00320dac01885ef0066249416185e913b200440964033825e1cec1484031803e0004004803280570b44001402380060062010c00d0085000e3518002802b005400fc499000900764a289bd043627a200bc0570025003600b80048007000c0b6897900120072001c00d00060002006c5ef003e25e42f485f10bc6003424b8078803f178c4c085e9000626244bf8975130a17c449d800d123a17bc4bb8079036a03244c180d9131500760108988801b05b4006801d0d72144c00f4021817a25f200ec97d12f2)) (q (ReplayFast.packedGroup 3 0x305a001c009002602f40024001801a008c00180010051000e2f885e3002a006c00680190bd200040ad86a112c226a44a289e515fa19aa000c0110d4e00840bd82d10002085400240018bc6000c0058007135217c40bd8017105e17bc0008015001e1cd44e789bd05a227941ee8094802f17a44a285ef137a005400789e904ce00743a78653004a18742f186150126007c3be84a9008e1ce2003c00b0006000400a801b002600242f78017137a273c4d48007001e17a4388831f124e27a427d808310221d6c61c85f11289005e2f780010be2012401381ab002e125c01b40178bd20004013849f002d009e0068022803f) (ReplayFast.packedGroup 0 0x22000400686828003001424c800100061a9c0108005093e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1864840 : (runProg 6 (evenMask 217) (s1864840,get4 s1864840 0) p1864840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h45 h58 h59 h105 h115 h116 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1864840 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1027 u5 5),Z4142,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u115 Z1789 115),(R u116 Z2693 116)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3921 u45 45),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1316 u89 89),Z2016,Z2867⟩,⟨⟨Z558,Z4001,Z558,Z558⟩,(R (R Z1450 u25 25) u61 61),Z2250,Z3272⟩,⟨⟨Z749,Z4070,Z749,Z749⟩,Z1567,Z2413,Z3417⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3803,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1074 6),Z4164,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1874 u5 5) u45 45),Z2755⟩,⟨⟨(R u65 Z399 65),Z3946,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1375,(R u121 (R u105 Z2104 105) 121),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z616,Z4019,Z616,Z616⟩,Z1486,Z2269,Z3294⟩,⟨⟨Z792,Z4088,Z792,Z792⟩,Z1609,Z2450,Z3505⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2793⟩,⟨⟨Z463,Z3965,Z463,Z463⟩,Z1391,Z2170,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u70 Z664 70),Z4036,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1513,Z2340,Z3312⟩,⟨⟨Z880,Z4105,Z880,Z880⟩,Z1638,Z2541,Z3570⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3898,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1172,(R u7 Z1968 7),(R u115 Z2833 115)⟩,⟨⟨Z519,Z3985,Z519,Z519⟩,Z1413,Z2228,Z3246⟩,⟨⟨(R u7 Z704 7),Z4053,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1533,Z2371,Z3353⟩,⟨⟨Z951,(R Z4123 u45 45),Z951,Z951⟩,Z1716,(R u116 (R u115 Z2674 115) 116),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z4146,Z1041,Z1041⟩,(R Z1820 u52 52),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3926,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2025,(R Z2882 u52 52)⟩,⟨⟨Z565,Z4007,Z565,Z565⟩,Z1457,Z2254,Z3276⟩,⟨⟨Z758,Z4075,Z758,Z758⟩,Z1572,Z2418,Z3427⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3820,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1086 70),Z1890,Z2760⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3951,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1379,(R u105 Z2112 105),(R u59 Z3058 59)⟩,⟨⟨(R Z628 u69 69),(R Z4023 u45 45),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1492,Z2273,Z3298⟩,⟨⟨(R u65 Z824 65),Z4092,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1613,Z2460,Z3514⟩⟩,⟨⟨⟨Z190,Z3866,Z190,Z190⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2800⟩,⟨⟨Z474,Z3972,Z474,Z474⟩,Z1395,(R u105 Z2200 105),Z3199⟩,⟨⟨(R u70 Z673 70),Z4040,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1518,Z2345,Z3317⟩,⟨⟨Z897,Z4110,Z897,Z897⟩,(R u65 Z1673 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3904,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1184,(R u71 Z1988 71),(R u115 Z2839 115)⟩,⟨⟨Z526,Z3989,Z526,Z526⟩,Z1417,Z2232,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4058,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1537,Z2379,Z3376⟩,⟨⟨(R Z973 u52 52),Z4128,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1743,(R u116 (R u115 Z2678 115) 116),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1051 u69 69),Z4151,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u116 Z1828 116),Z2730⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3933,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1343 u25 25),Z2039,(R u116 Z2886 116)⟩,⟨⟨Z574,Z4011,Z574,Z574⟩,(R (R Z1477 u89 89) u125 125),Z2258,Z3280⟩,⟨⟨Z775,Z4079,Z775,Z775⟩,Z1578,Z2422,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),(R Z1901 u69 69),Z2766⟩,⟨⟨Z433,Z3956,Z433,Z433⟩,Z1383,(R (R Z2140 u41 41) u58 58),(R u116 Z3095 116)⟩,⟨⟨(R u6 Z642 6),Z4028,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1499,(R u105 Z2307 105),Z3302⟩,⟨⟨Z849,Z4097,Z849,Z849⟩,Z1623,Z2477,Z3531⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3875,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2805⟩,⟨⟨Z495,Z3977,Z495,Z495⟩,Z1405,(R u105 Z2211 105),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4045,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1523,Z2357,Z3328⟩,⟨⟨Z926,(R Z4114 u45 45),Z926,Z926⟩,Z1693,(R u116 Z2580 116),Z3615⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3911,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1213,(R u71 Z1997 71),(R u115 Z2844 115)⟩,⟨⟨Z548,Z3993,Z548,Z548⟩,Z1421,Z2236,Z3264⟩,⟨⟨(R u71 Z727 71),Z4062,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2388,Z3384⟩,⟨⟨(R u116 Z981 116),(R Z4132 u45 45),(R u116 Z981 116),(R u116 Z981 116)⟩,Z1748,(R u116 (R u115 Z2682 115) 116),Z3683⟩⟩⟩,⟨⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨(R u6 Z1067 6),Z4160,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u116 Z1839 116),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3938,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2096 105) 121),Z2909⟩,⟨⟨Z579,Z4015,Z579,Z579⟩,Z1481,Z2263,Z3284⟩,⟨⟨Z786,Z4083,Z786,Z786⟩,Z1585,Z2430,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3832,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1918 6),Z2778⟩,⟨⟨Z446,Z3960,Z446,Z446⟩,Z1387,(R u105 Z2150 105),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z650 6),Z4032,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1509,(R u105 Z2315 105),Z3306⟩,⟨⟨Z863,Z4101,Z863,Z863⟩,Z1634,Z2484,Z3564⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3879,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1155 71),Z1958,Z2810⟩,⟨⟨Z507,Z3981,Z507,Z507⟩,Z1409,Z2224,(R u59 Z3217 59)⟩,⟨⟨(R u7 Z694 7),Z4049,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1529,Z2363,Z3337⟩,⟨⟨(R u115 Z937 115),Z4119,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1704,(R u116 (R u115 Z2626 115) 116),Z3619⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3917,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2003 71),(R u115 Z2849 115)⟩,⟨⟨Z553,(R Z3997 u45 45),Z553,Z553⟩,Z1427,Z2240,Z3268⟩,⟨⟨Z735,Z4066,Z735,Z735⟩,Z1563,Z2409,Z3390⟩,⟨⟨Z1004,(R Z4137 u45 45),Z1004,Z1004⟩,(R u115 Z1778 115),(R u116 Z2689 116),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1035,Z4143,Z1035,Z1035⟩,Z1794,(R u116 Z2699 116)⟩,⟨⟨Z315,(R Z3922 u45 45),Z315,Z315⟩,(R (R Z1317 u89 89) u122 122),Z2019,Z2875⟩,⟨⟨Z559,Z4002,Z559,Z559⟩,(R (R Z1451 u25 25) u61 61),Z2251,Z3273⟩,⟨⟨Z751,Z4072,Z751,Z751⟩,Z1569,Z2414,Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3805,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1076 6),Z4165,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1880,Z2757⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3948,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1376,(R u121 (R u105 Z2106 105) 121),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z622,Z4020,Z622,Z622⟩,Z1488,Z2270,Z3295⟩,⟨⟨(R u1 Z795 1),Z4089,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1610,Z2455,Z3509⟩⟩,⟨⟨⟨Z187,Z3862,Z187,Z187⟩,(R u7 Z1126 7),(R u6 Z1925 6),Z2794⟩,⟨⟨Z466,Z3966,Z466,Z466⟩,Z1392,(R u59 Z2189 59),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z667 70),Z4037,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1514,Z2341,Z3314⟩,⟨⟨Z882,Z4106,Z882,Z882⟩,Z1639,Z2560,Z3572⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3900,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1174,(R u7 Z1976 7),Z2834⟩,⟨⟨Z521,Z3986,Z521,Z521⟩,Z1414,Z2229,Z3247⟩,⟨⟨(R u7 Z706 7),(R Z4054 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2372,Z3372⟩,⟨⟨Z952,Z4124,Z952,Z952⟩,Z1727,(R u116 (R u115 Z2675 115) 116),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1043,Z4148,Z1043,Z1043⟩,(R Z1823 u52 52),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3929,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1321 u122 122),Z2028,Z2883⟩,⟨⟨Z566,Z4008,Z566,Z566⟩,Z1462,Z2255,Z3277⟩,⟨⟨Z761,Z4076,Z761,Z761⟩,Z1573,Z2419,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),Z1892,Z2762⟩,⟨⟨Z421,Z3952,Z421,Z421⟩,Z1380,Z2117,(R u59 Z3059 59)⟩,⟨⟨Z633,Z4024,Z633,Z633⟩,Z1494,Z2275,Z3299⟩,⟨⟨(R u65 Z830 65),(R Z4093 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,Z2461,Z3515⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3868,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2801⟩,⟨⟨Z477,Z3973,Z477,Z477⟩,Z1402,Z2203,Z3200⟩,⟨⟨(R u70 Z674 70),Z4041,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1519,Z2348,Z3318⟩,⟨⟨Z898,Z4111,Z898,Z898⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2566 u49 49) u58 58),Z3603⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1186,(R u71 Z1991 71),Z2840⟩,⟨⟨Z527,Z3990,Z527,Z527⟩,Z1418,Z2233,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4059,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1538,Z2381,Z3378⟩,⟨⟨(R Z975 u52 52),Z4129,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1744,(R u116 (R u115 Z2679 115) 116),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1053 u69 69),Z4152,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u116 Z1835 116),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3934,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1354,Z2060,(R u116 Z2890 116)⟩,⟨⟨Z575,Z4012,Z575,Z575⟩,(R Z1478 u125 125),Z2259,Z3281⟩,⟨⟨Z778,Z4080,Z778,Z778⟩,Z1579,Z2424,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),Z1905,Z2768⟩,⟨⟨Z434,Z3957,Z434,Z434⟩,Z1384,(R (R Z2141 u41 41) u58 58),(R u116 Z3096 116)⟩,⟨⟨(R u6 Z644 6),Z4029,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,(R u105 Z2309 105),Z3303⟩,⟨⟨Z856,Z4098,Z856,Z856⟩,Z1625,Z2480,Z3545⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3876,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2806⟩,⟨⟨Z500,Z3978,Z500,Z500⟩,Z1406,Z2214,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z686,Z4046,Z686,Z686⟩,Z1525,Z2358,Z3331⟩,⟨⟨Z929,Z4115,Z929,Z929⟩,Z1695,(R u116 Z2583 116),Z3616⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3912,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1269,(R u71 Z1999 71),(R u115 Z2845 115)⟩,⟨⟨Z550,Z3994,Z550,Z550⟩,Z1422,Z2237,Z3265⟩,⟨⟨(R u71 Z729 71),Z4063,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1560,Z2389,Z3385⟩,⟨⟨(R u116 Z987 116),(R Z4133 u45 45),(R u116 Z987 116),(R u116 Z987 116)⟩,Z1751,(R u116 (R u115 Z2683 115) 116),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3782,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u116 Z1841 116),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3940,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2098 105) 121),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z580,Z4016,Z580,Z580⟩,Z1482,Z2265,Z3291⟩,⟨⟨Z787,Z4085,Z787,Z787⟩,Z1586,Z2432,Z3498⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R u70 Z1103 70),(R u6 Z1920 6),Z2784⟩,⟨⟨Z450,(R Z3961 u45 45),Z450,Z450⟩,Z1388,(R u105 Z2152 105),Z3158⟩,⟨⟨(R u6 Z651 6),Z4033,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1510,(R u105 Z2320 105),Z3307⟩,⟨⟨Z870,Z4102,Z870,Z870⟩,Z1635,Z2485,Z3566⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3881,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1156 71),(R u7 Z1962 7),Z2814⟩,⟨⟨Z510,Z3982,Z510,Z510⟩,Z1410,Z2225,Z3231⟩,⟨⟨(R u7 Z697 7),Z4050,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1530,Z2365,Z3339⟩,⟨⟨(R u115 Z939 115),Z4120,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1705,(R u116 (R u115 Z2627 115) 116),Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3918,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z2004 71),(R u115 Z2850 115)⟩,⟨⟨Z554,(R Z3998 u45 45),Z554,Z554⟩,Z1428,Z2241,Z3269⟩,⟨⟨Z739,Z4067,Z739,Z739⟩,Z1564,Z2410,Z3405⟩,⟨⟨Z1013,(R Z4138 u45 45),Z1013,Z1013⟩,(R u115 Z1780 115),(R u116 Z2690 116),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1037,Z4144,Z1037,Z1037⟩,Z1799,Z2700⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3924,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2022,(R Z2880 u52 52)⟩,⟨⟨Z560,Z4005,Z560,Z560⟩,(R (R Z1454 u25 25) u61 61),Z2252,Z3274⟩,⟨⟨Z752,Z4073,Z752,Z752⟩,Z1570,Z2415,Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1077 6),Z4166,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1884,Z2758⟩,⟨⟨(R u65 Z405 65),Z3949,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1377,(R u121 (R u105 Z2107 105) 121),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z625,Z4021,Z625,Z625⟩,Z1490,Z2271,Z3296⟩,⟨⟨(R u1 Z798 1),Z4090,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1611,Z2456,Z3510⟩⟩,⟨⟨⟨Z188,Z3863,Z188,Z188⟩,(R u7 Z1127 7),(R u70 Z1938 70),Z2796⟩,⟨⟨Z469,Z3969,Z469,Z469⟩,Z1393,(R u59 Z2190 59),(R Z3184 u58 58)⟩,⟨⟨(R u70 Z668 70),Z4038,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1516,Z2342,Z3315⟩,⟨⟨Z886,Z4108,Z886,Z886⟩,(R u1 Z1647 1),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3589⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,(R u7 Z1978 7),(R u115 Z2837 115)⟩,⟨⟨Z522,Z3987,Z522,Z522⟩,Z1415,Z2230,Z3257⟩,⟨⟨(R u71 Z714 71),Z4055,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1535,Z2374,Z3373⟩,⟨⟨Z962,Z4125,Z962,Z962⟩,Z1741,(R u116 (R u115 Z2676 115) 116),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1045,Z4149,Z1045,Z1045⟩,(R Z1824 u52 52),(R Z2723 u49 49)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3930,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1322,Z2033,(R Z2884 u52 52)⟩,⟨⟨Z569,Z4009,Z569,Z569⟩,Z1468,Z2256,Z3278⟩,⟨⟨Z771,Z4077,Z771,Z771⟩,Z1575,Z2420,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),Z1895,Z2764⟩,⟨⟨Z425,Z3954,Z425,Z425⟩,Z1381,Z2135,(R u59 Z3062 59)⟩,⟨⟨(R u6 Z635 6),Z4025,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1496,(R u105 Z2303 105),Z3300⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4094,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1619,Z2468,Z3517⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3873,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2802⟩,⟨⟨Z484,Z3974,Z484,Z484⟩,Z1403,(R u105 Z2207 105),Z3204⟩,⟨⟨(R u70 Z676 70),Z4043,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1520,(R Z2351 u45 45),Z3320⟩,⟨⟨(R Z923 u51 51),Z4112,(R Z923 u51 51),(R Z923 u51 51)⟩,(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3609⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3908,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1200,(R u71 Z1993 71),Z2841⟩,⟨⟨Z528,Z3991,Z528,Z528⟩,Z1419,Z2234,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z723 71),Z4060,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1539,Z2382,Z3380⟩,⟨⟨(R Z976 u52 52),Z4130,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1745,(R u116 (R u115 Z2680 115) 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1054 u69 69),Z4158,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z368,Z3936,Z368,Z368⟩,Z1365,Z2062,(R u116 Z2891 116)⟩,⟨⟨Z577,Z4013,Z577,Z577⟩,(R (R Z1479 u89 89) u125 125),Z2261,Z3282⟩,⟨⟨Z781,(R Z4081 u45 45),Z781,Z781⟩,Z1581,Z2425,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),(R u6 Z1912 6),Z2770⟩,⟨⟨Z437,Z3958,Z437,Z437⟩,Z1385,(R Z2143 u58 58),Z3097⟩,⟨⟨(R u6 Z647 6),Z4030,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1505,Z2311,Z3304⟩,⟨⟨Z858,Z4099,Z858,Z858⟩,Z1626,Z2482,Z3546⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3877,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2808⟩,⟨⟨Z503,Z3979,Z503,Z503⟩,Z1407,(R Z2221 u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4047,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1526,Z2359,Z3333⟩,⟨⟨(R u115 Z933 115),Z4116,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1696,Z2586,Z3617⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3914,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z2000 71),Z2846⟩,⟨⟨Z551,Z3995,Z551,Z551⟩,Z1425,Z2238,Z3266⟩,⟨⟨(R u71 Z730 71),Z4064,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1561,Z2390,Z3386⟩,⟨⟨(R u116 Z990 116),(R Z4135 u45 45),(R u116 Z990 116),(R u116 Z990 116)⟩,(R Z1769 u51 51),(R u116 Z2684 116),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3783,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1071 6),Z4162,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1847,Z2753⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3942,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1373 u123 123),(R u121 (R u105 Z2100 105) 121),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z592,Z4017,Z592,Z592⟩,Z1483,Z2266,Z3292⟩,⟨⟨Z789,Z4086,Z789,Z789⟩,Z1587,Z2433,Z3500⟩⟩,⟨⟨⟨Z162,Z3859,Z162,Z162⟩,Z1110,(R u6 Z1921 6),Z2787⟩,⟨⟨Z457,(R Z3962 u45 45),Z457,Z457⟩,Z1389,Z2156,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u6 Z653 6),Z4034,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1511,(R Z2326 u125 125),Z3309⟩,⟨⟨Z873,Z4103,Z873,Z873⟩,Z1636,Z2486,Z3568⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3883,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1168,(R u7 Z1965 7),Z2815⟩,⟨⟨Z512,Z3983,Z512,Z512⟩,Z1411,Z2226,(R Z3235 u61 61)⟩,⟨⟨(R u7 Z701 7),Z4051,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1531,Z2367,Z3341⟩,⟨⟨(R u115 Z942 115),Z4121,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1707,(R u116 (R u115 Z2630 115) 116),Z3632⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3919,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1295 u58 58),Z2005,Z2856⟩,⟨⟨Z555,Z3999,Z555,Z555⟩,Z1430,Z2242,Z3270⟩,⟨⟨Z745,(R Z4068 u45 45),Z745,Z745⟩,Z1565,Z2411,Z3412⟩,⟨⟨Z1019,(R Z4139 u45 45),Z1019,Z1019⟩,(R u115 Z1784 115),(R u116 Z2691 116),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1039,Z4145,Z1039,Z1039⟩,Z1812,Z2704⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3925,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2023,(R Z2881 u52 52)⟩,⟨⟨Z562,Z4006,Z562,Z562⟩,Z1456,Z2253,Z3275⟩,⟨⟨Z755,Z4074,Z755,Z755⟩,Z1571,Z2416,Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3817,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1079,Z4167,Z1079,Z1079⟩,Z1886,Z2759⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3950,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1378,(R u121 (R u105 Z2109 105) 121),Z3052⟩,⟨⟨(R Z627 u69 69),Z4022,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1491,Z2272,Z3297⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1612,Z2458,Z3512⟩⟩,⟨⟨⟨Z189,Z3864,Z189,Z189⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2797⟩,⟨⟨Z472,Z3970,Z472,Z472⟩,Z1394,(R Z2192 u41 41),Z3198⟩,⟨⟨(R u70 Z670 70),(R Z4039 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,Z2343,Z3316⟩,⟨⟨Z894,Z4109,Z894,Z894⟩,(R u65 Z1670 65),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3591⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1181,Z1979,(R u115 Z2838 115)⟩,⟨⟨Z524,Z3988,Z524,Z524⟩,Z1416,Z2231,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4056,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1536,Z2377,Z3375⟩,⟨⟨Z963,Z4127,Z963,Z963⟩,Z1742,(R u116 (R u115 Z2677 115) 116),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,Z4150,Z1048,Z1048⟩,(R Z1825 u52 52),(R Z2724 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3932,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1339,Z2035,(R Z2885 u52 52)⟩,⟨⟨Z572,Z4010,Z572,Z572⟩,(R (R Z1476 u89 89) u125 125),Z2257,Z3279⟩,⟨⟨Z772,Z4078,Z772,Z772⟩,Z1576,Z2421,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),(R Z1900 u69 69),Z2765⟩,⟨⟨Z431,Z3955,Z431,Z431⟩,Z1382,(R (R Z2138 u41 41) u58 58),(R (R Z3078 u52 52) u58 58)⟩,⟨⟨(R u6 Z641 6),Z4027,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1497,Z2306,Z3301⟩,⟨⟨Z845,Z4095,Z845,Z845⟩,Z1620,Z2470,Z3522⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3874,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2803⟩,⟨⟨Z487,Z3976,Z487,Z487⟩,Z1404,(R u105 Z2209 105),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4044,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1522,Z2356,Z3322⟩,⟨⟨(R Z924 u51 51),Z4113,(R Z924 u51 51),(R Z924 u51 51)⟩,(R u105 (R u65 Z1684 65) 105),(R u116 Z2579 116),Z3613⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3910,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1212,(R u71 Z1994 71),(R u115 Z2843 115)⟩,⟨⟨Z540,Z3992,Z540,Z540⟩,Z1420,Z2235,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4061,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1541,Z2387,Z3382⟩,⟨⟨(R Z977 u52 52),Z4131,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1746,(R u116 (R u115 Z2681 115) 116),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1057,Z4159,Z1057,Z1057⟩,(R u116 Z1837 116),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3937,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2093 105) 121),(R u116 Z2896 116)⟩,⟨⟨Z578,Z4014,Z578,Z578⟩,(R (R Z1480 u89 89) u125 125),Z2262,Z3283⟩,⟨⟨Z784,Z4082,Z784,Z784⟩,Z1584,Z2427,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),(R u6 Z1914 6),Z2771⟩,⟨⟨Z440,Z3959,Z440,Z440⟩,Z1386,(R u105 Z2147 105),(R u116 Z3098 116)⟩,⟨⟨(R u6 Z648 6),Z4031,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1508,(R u105 Z2313 105),Z3305⟩,⟨⟨Z860,Z4100,Z860,Z860⟩,Z1629,Z2483,Z3563⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3878,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),Z1952,Z2809⟩,⟨⟨Z506,Z3980,Z506,Z506⟩,Z1408,Z2223,Z3211⟩,⟨⟨(R u7 Z691 7),Z4048,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1528,Z2361,Z3335⟩,⟨⟨Z935,Z4118,Z935,Z935⟩,Z1701,(R (R Z2592 u113 113) u122 122),Z3618⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3916,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2002 71),Z2847⟩,⟨⟨Z552,Z3996,Z552,Z552⟩,Z1426,Z2239,Z3267⟩,⟨⟨(R u71 Z732 71),Z4065,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2392,Z3388⟩,⟨⟨Z998,(R Z4136 u45 45),Z998,Z998⟩,(R Z1772 u51 51),(R u116 Z2687 116),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3801,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1073 6),Z4163,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,Z2754⟩,⟨⟨(R u65 Z396 65),Z3944,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2102 105) 121),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4018,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1485,Z2268,Z3293⟩,⟨⟨Z791,Z4087,Z791,Z791⟩,Z1608,Z2435,Z3501⟩⟩,⟨⟨⟨Z163,Z3860,Z163,Z163⟩,(R u7 Z1113 7),(R u6 Z1923 6),Z2788⟩,⟨⟨Z459,Z3964,Z459,Z459⟩,Z1390,(R Z2169 u122 122),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u70 Z661 70),Z4035,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1512,Z2329,Z3310⟩,⟨⟨Z876,(R Z4104 u45 45),Z876,Z876⟩,Z1637,Z2487,Z3569⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3884,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1170,(R u7 Z1967 7),(R Z2832 u51 51)⟩,⟨⟨Z516,Z3984,Z516,Z516⟩,Z1412,Z2227,Z3245⟩,⟨⟨(R u7 Z703 7),Z4052,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1532,Z2369,Z3352⟩,⟨⟨Z945,Z4122,Z945,Z945⟩,Z1710,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3642⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3920,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,Z2011,Z2859⟩,⟨⟨Z557,Z4000,Z557,Z557⟩,(R Z1449 u25 25),Z2243,Z3271⟩,⟨⟨Z746,Z4069,Z746,Z746⟩,Z1566,Z2412,Z3415⟩,⟨⟨(R Z1025 u5 5),Z4140,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u115 Z1786 115),(R u116 Z2692 116),Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1864840 ok1864840)
