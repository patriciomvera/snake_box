import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826572574799) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 14630469639) (lf 55528357437477) (lf 55528357437477)) (lf 95509714816837451367415836) (lf 14295802005)) (node (node (lf 1695919) (lf 16712016057) (lf 1695919) (lf 1695919)) (node (lf 128104447402121) (lf 117659019165736) (lf 128104447402121) (lf 128104447402121)) (lf 12953526449) (lf 68725718556749)) (node (node (lf 118209782145171) (lf 3211535) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 116561655005256) (lf 12819226795) (lf 12819226795)) (lf 8486466157489772093574) (lf 15101321425)) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (lf 35737953558553) (lf 14832771277) (lf 132506789404841))) (node (node (node (lf 172037) (lf 140203907735759) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 12080021521) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244511) (lf 999917878962077846)) (node (node (lf 10134659219) (lf 68726792364093) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505150531) (lf 69825498701915)) (node (node (lf 84122774184073) (lf 3211553) (lf 84122774184073) (lf 84122774184073)) (node (lf 97318524526761) (lf 131955623329876) (lf 97318524526761) (lf 97318524526761)) (lf 114912455614601) (lf 15638241445)) (node (node (lf 6375858207) (lf 1187973) (lf 6375858207) (lf 6375858207)) (lf 136901614297269) (lf 14966989007) (lf 9150666052578913616040))) (node (node (node (lf 1122313) (lf 62129856946225) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 15033573472) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372719) (lf 123709622395033)) (node (node (lf 86321931657363) (lf 17114734785) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703019) (lf 125356540198966) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3309873) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 128657491050586) (lf 33538661720085) (lf 33538661720085)) (lf 1663051) (lf 131407143297191)) (node (node (lf 35736342732825) (lf 14362386518) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405433495704) (lf 62128917192777) (lf 62129722712165))) (node (node (node (lf 1417349) (lf 16174948529) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 102264782405656) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 47830836387863) (lf 3227907) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 3162443) (lf 120407194820755) (lf 120407194820755)) (node (lf 279253966913847318) (lf 139653278580836) (lf 279253966913847318) (lf 279253966913847318)) (lf 1053955576194228418) (lf 66527500754985)) (node (node (lf 8265006124671490523280) (lf 1187847) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1548349) (lf 8855446076609772716176) (lf 132507057873101)))) (node (node (node (node (lf 1204357) (lf 69826438291535) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 6308945990)) (node (node (lf 270353) (lf 1024091) (lf 270353) (lf 270353)) (node (lf 128105521225897) (lf 126455112319016) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 123709890978005)) (node (node (lf 7896026202252887867526) (lf 3326223) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 126457259802696) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 15101272273)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 35737953542185) (lf 15906611405) (lf 136905372803301))) (node (node (node (lf 1220741) (lf 131407411994799) (lf 1220741) (lf 1220741)) (node (lf 30239321546787) (lf 12483436602) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 119311441764505)) (node (node (lf 1220629) (lf 8523604031) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 128654940913716) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 101715631349911) (lf 3195173) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849705) (lf 119861129461846) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 1892455)) (node (node (lf 14966595743) (lf 12080021509) (lf 14966595743) (lf 14966595743)) (lf 101717107875993) (lf 16040714443) (lf 7449960491))) (node (node (node (lf 79791760605864921497911300) (lf 508967238281003056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 15436226662) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117023) (lf 9150562459341049888920)) (node (node (lf 117108525670547) (lf 16711950529) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315267629) (lf 136351656640566) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 140202833862871)) (node (node (lf 50029725442067) (lf 3244351) (lf 50029725442067) (lf 50029725442067)) (node (lf 32988905898004) (lf 139652607492186) (lf 32988905898004) (lf 32988905898004)) (lf 12175328519692063703115) (lf 127558852591782)) (node (node (lf 87045020344130017658339344) (lf 15301640197) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4094124075) (lf 114912858317001) (lf 59930565189709))) (node (node (node (lf 1679533) (lf 2039989) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325284) (lf 125354526933016) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 53332555817045)) (node (node (lf 47832446984211) (lf 3178761) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 109964048269376) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3211601) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 15436054630) (lf 105015642742935) (lf 105015642742935)) (lf 7315497035) (lf 62129454227497)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 6174711828) (lf 132507057823949)))) (node (node (node (node (lf 1335431) (lf 110621361574202983892762670) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 16107233392) (lf 99517413499043) (lf 99517413499043)) (lf 864795044787683500) (lf 122610110881991)) (node (node (lf 1319057) (lf 1040443) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 11275305000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 3277077) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 13422788680) (lf 62125695688745) (lf 62125695688745)) (lf 468414498119122952) (lf 59930162274341)) (node (node (lf 8117414157133615939732) (lf 3187075) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 6376005711) (lf 136905372803273))) (node (node (node (lf 73735) (lf 140203773452463) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 13422960712) (lf 56628540153895) (lf 56628540153895)) (lf 34638576148511) (lf 136903762043081)) (node (node (lf 46731190509587) (lf 17114718399) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082649251) (lf 139650057355316) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 3211559) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607917) (lf 128657222615126) (lf 132504104607917) (lf 132504104607917)) (lf 128107668971721) (lf 60480119693382)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 106115288703129) (lf 8781650092566125297862) (lf 130307900137643))) (node (node (node (lf 7379454313395251101828) (lf 16175194345) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 16644186232) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 6376104027)) (node (node (lf 6641530511650192507012) (lf 139654621561024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 122610245099727)) (node (node (lf 10404369013426501156891) (lf 3178821) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12685058197) (lf 131956428636256) (lf 12685058197) (lf 12685058197)) (lf 120410282221763) (lf 62129454243941)) (node (node (lf 123705863954585) (lf 15704563818) (lf 123705863954585) (lf 123705863954585)) (lf 105016045559963) (lf 123709085556937) (lf 62129722662957))) (node (node (node (lf 1302673) (lf 136354744402100) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 10201563160) (lf 97318121824421) (lf 97318121824421)) (lf 12953575613) (lf 51133398294605)) (node (node (lf 87421443301523) (lf 3326217) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 53332622934096)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552431766) (lf 15704490090) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241755205) (lf 66528037642313)) (node (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 35738221977629) (lf 121510599237829) (lf 1067481769849749676)))) (node (node (node (node (lf 1597603) (lf 132507192090799) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 17046683655) (lf 125905692598437) (lf 125905692598437)) (lf 864795044384964764) (lf 122060287959238)) (node (node (lf 1543675923) (lf 13946306041454304903226) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 105565196386356) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 1008927826794610844)) (node (node (lf 252215324504653832) (lf 3162395) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 62126769446957) (lf 123159530176596) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 486445941139210276)) (node (node (lf 6375612447) (lf 1089543) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 7449862223) (lf 9150666052579048063176))) (node (node (node (lf 1122439) (lf 9372026984762365821102) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 14362484822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405495) (lf 136904298930389)) (node (node (lf 46732801155093) (lf 17114800369) (lf 46732801155093) (lf 46732801155093)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 105785658228184424664121374)) (node (node (lf 6789122479188201341064) (lf 3195179) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497320592) (lf 139652339056726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 60480052314150)) (node (node (lf 1318945) (lf 13422862408) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 62128917192783) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 16175177937) (lf 1286289) (lf 1286289)) (node (lf 8486322024707362447494) (lf 17046839422) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084410014100092207262) (lf 121510733373595)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 123157785346106) (lf 11879686309) (lf 11879686309)) (lf 47834057990211) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3162439) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 128658162139236) (lf 34638307581975) (lf 34638307581975)) (lf 129206509461699) (lf 66528037642343)) (node (node (lf 7084274890716363292816) (lf 1015813) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637210) (lf 8265082710607389065360) (lf 68726792429613))) (node (node (node (lf 1433735) (lf 2039993) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 102265856147496) (lf 97318121824393) (lf 97318121824393)) (lf 12953559225) (lf 68725987057749)) (node (node (lf 118208171548823) (lf 3260685) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (lf 127008023109831) (lf 53332488618016)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 139654083887216) (lf 31339772813353) (lf 31339772813353)) (lf 13758980293) (lf 128108608659657)) (node (node (lf 29140078338083) (lf 14227767303) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810925) (lf 14564368533) (lf 62129856929871))))) (node (node (node (node (node (lf 548883) (lf 69826438324327) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 14630838362) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 990910679573102740)) (node (node (lf 927837191354318982) (lf 16711884985) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289445) (lf 119858042454056) (lf 128104984289445) (lf 128104984289445)) (lf 12953526433) (lf 68725718556701)) (node (node (lf 118209782210711) (lf 3244303) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 119860189937736) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 15101305049)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (lf 66524816023607) (lf 15906513101) (lf 136904835915977))) (node (node (node (lf 303109) (lf 140203907735727) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 12080783412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956091) (lf 122060220711062)) (node (node (lf 10403094675) (lf 68726725247036) (lf 10403094675) (lf 10403094675)) (node (lf 10994736881380318609451) (lf 123157382692916) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 101715094462613) (lf 3244321) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751783085) (lf 136353669906516) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906183) (lf 15906676901)) (node (node (lf 10805829787) (lf 10200743941) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 16040730831) (lf 1925227))) (node (node (node (lf 40134926082057) (lf 62129856716849) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 15301640209) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372703) (lf 136903761928345)) (node (node (lf 99516071190675) (lf 17114603713) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009387) (lf 126456051843126) (lf 4094009387) (lf 4094009387)) (lf 7822338331541218279556) (lf 140202833862875)) (node (node (lf 7969822190145161560200) (lf 3326257) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 32989107363876) (lf 131956025983066) (lf 32989107363876) (lf 32989107363876)) (lf 58829040083011) (lf 130857454854342)) (node (node (lf 53328528777241) (lf 14630469637) (lf 53328528777241) (lf 53328528777241)) (lf 9150449853405299277976) (lf 101553310987325458780586000) (lf 68727060930667))) (node (node (node (lf 1679493) (lf 8892402629997261095088) (lf 1679493) (lf 1679493)) (node (lf 26940786663433) (lf 105563317338136) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 120960977551514)) (node (node (lf 47832447000599) (lf 3260675) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 9371954918371161194654)) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 128658296356966) (lf 105015777091751) (lf 105015777091751)) (lf 1679437) (lf 57731273269289)) (node (node (lf 1335331) (lf 1105937) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 1744981) (lf 132507057873069)))) (node (node (node (node (lf 1335429) (lf 69826438291503) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 6308945942)) (node (node (lf 401425) (lf 1024059) (lf 401425) (lf 401425)) (node (lf 128104984289417) (lf 128654135607336) (lf 128104984289417) (lf 128104984289417)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 7896026205551489900678) (lf 3178773) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 128656283091016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 15101272225)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 8707854109071898132676) (lf 132506789388489))) (node (node (node (lf 1351813) (lf 140203773485263) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 12885426193) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956079) (lf 123709622509769)) (node (node (lf 29138736029715) (lf 69826438225983) (lf 29138736029715) (lf 29138736029715)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 69825498701903)) (node (node (lf 119307817394327) (lf 3227941) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607919) (lf 123159664394326) (lf 132504104607919) (lf 132504104607919)) (lf 114912455598217) (lf 61029942616103)) (node (node (lf 10671579287) (lf 12080685108) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 14966972615) (lf 495455339819909162))) (node (node (node (lf 110512261243017) (lf 508967238012370992) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 15704342545) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 9150593986187843141784)) (node (node (lf 99516339658901) (lf 16175079617) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009381) (lf 12214829110) (lf 4094009381) (lf 4094009381)) (lf 8412670172896167501956) (lf 123710025162911)) (node (node (lf 32437673615379) (lf 3277119) (lf 32437673615379) (lf 32437673615379)) (node (lf 270246767524872212) (lf 125359358771296) (lf 270246767524872212) (lf 270246767524872212)) (lf 113813212455107) (lf 1071984270166769830)) (node (node (lf 87046200935750735069642768) (lf 15301910628) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228341803) (lf 123709085573321) (lf 59930565189677))) (node (node (node (lf 918828892453732484) (lf 1876181) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174991453258285064) (lf 126454038577176) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666468384) (lf 53332555817037)) (node (node (lf 47832447049751) (lf 3211529) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 53332690051153)) (node (node (lf 981886983952629915) (lf 3342673) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954168998) (lf 139653412798566) (lf 104465954168998) (lf 104465954168998)) (lf 5436448837) (lf 66527500738633)) (node (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 5704810516) (lf 132507057823917)))) (node (node (node (node (lf 1597575) (lf 132507192090855) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 16644104312) (lf 125905692565667) (lf 125905692565667)) (lf 864795044787683484) (lf 122610110881943)) (node (node (lf 1450129) (lf 876635) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 1008927827197329612)) (node (node (lf 13745439023113) (lf 3162391) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (lf 468418346611163144) (lf 59380608049220)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 7449747535) (lf 136905372803241))) (node (node (node (lf 188423) (lf 9372026984762366017742) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 14227767313) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672815) (lf 119311441666201)) (node (node (lf 46732801122323) (lf 17114587327) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361715875) (lf 102266795671606) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 52232909938719)) (node (node (lf 88520954912905) (lf 3227943) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607913) (lf 131955757547606) (lf 132504104607913) (lf 132504104607913)) (lf 119311039013001) (lf 60480119693350)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 1712209) (lf 131407411765419))) (node (node (node (lf 368669) (lf 16175194321) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 1015825) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866527) (lf 423388948615217178)) (node (node (lf 7822122132367603810436) (lf 139654084690112) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 87421711769747) (lf 3195205) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148056213) (lf 15033401440) (lf 12148056213) (lf 12148056213)) (lf 129206375243971) (lf 66527500755045)) (node (node (lf 106113677893785) (lf 16107217008) (lf 106113677893785) (lf 106113677893785)) (lf 103916399583387) (lf 132505178579145) (lf 68727060930637))) (node (node (node (lf 1433745) (lf 2039929) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 139648178307096) (lf 101716168335525) (lf 101716168335525)) (lf 12953575609) (lf 68725718605909)) (node (node (lf 100615582834835) (lf 3178765) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 125357211287616) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 53332622934048)) (node (node (lf 4093911069) (lf 3162463) (lf 4093911069) (lf 4093911069)) (node (lf 104465886920854) (lf 139653681234026) (lf 104465886920854) (lf 104465886920854)) (lf 7315497029) (lf 66528037642281)) (node (node (lf 24741763391523) (lf 12483354682) (lf 24741763391523) (lf 24741763391523)) (lf 68723839311925) (lf 14832836821) (lf 1080994217999302828)))) (node (node (node (node (lf 873787397950718084) (lf 140203907735783) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 17046757502) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 999917878962077846)) (node (node (lf 1812111379) (lf 8389501021) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 1826911)) (node (node (lf 252219172996694024) (lf 3195163) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 62126769446953) (lf 125358553464916) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 15906709733)) (node (node (lf 2080595991) (lf 1106053) (lf 2080595991) (lf 2080595991)) (lf 106115288719541) (lf 4058707078566841499718) (lf 9150666052579048063144))) (node (node (node (lf 1237127) (lf 9372026984762097385646) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 14630469649) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405487) (lf 123709622493337)) (node (node (lf 46732801187861) (lf 17114800353) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053937981860438178) (lf 117659958689846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 105785658228184424395685918)) (node (node (lf 7969714099905612644488) (lf 3309867) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497287824) (lf 123159932829786) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 35736342749209) (lf 14227767301) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594024) (lf 53331750395977) (lf 129758144315562))) (node (node (node (lf 1417361) (lf 16175177905) (lf 1417361) (lf 1417361)) (node (lf 8486322024707295297670) (lf 92369177608216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 122610245001371)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 56630151012419) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3211591) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088619008038) (lf 131956697071716) (lf 34088619008038) (lf 34088619008038)) (lf 129207314800843) (lf 62129454243913)) (node (node (lf 8264866511433774596240) (lf 1089660) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 8855378520966094717072) (lf 110016382146554406048989228))) (node (node (node (lf 1695879) (lf 16712016089) (lf 1695879) (lf 1695879)) (node (lf 128104984289447) (lf 105564391079976) (lf 128104984289447) (lf 128104984289447)) (lf 106115557105825) (lf 53332555767837)) (node (node (lf 118209782161559) (lf 3293453) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819243183) (lf 136352327729216) (lf 12819243183) (lf 12819243183)) (lf 7896134315035445444742) (lf 123710025212121)) (node (node (lf 6241624093) (lf 3342687) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 16644014200) (lf 31339772813337) (lf 31339772813337)) (lf 14832738507) (lf 128108608659625)) (node (node (lf 55528357404707) (lf 14228185172) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810909) (lf 14832804037) (lf 69826572574823))))) (node (node (node (node (node (lf 548899) (lf 61030076833871) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 15033491552) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 1761367)) (node (node (lf 1187857) (lf 1040509) (lf 1187857) (lf 1187857)) (node (lf 128105521160357) (lf 123156577386536) (lf 128105521160357) (lf 128105521160357)) (lf 12953460897) (lf 105180088500219139439820828)) (node (node (lf 6715326495144419672198) (lf 3260687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 123158724870216) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 15101305041)) (node (node (lf 10805813397) (lf 3162479) (lf 10805813397) (lf 10805813397)) (lf 66524279136297) (lf 14832738501) (lf 136904835915945))) (node (node (node (lf 565253) (lf 140203773485287) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 12215001142) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211759) (lf 123709622509781)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 96218878664867) (lf 125356405981236) (lf 96218878664867) (lf 96218878664867)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 119307280507029) (lf 3277089) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849709) (lf 14228095060) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125705) (lf 15369543845)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 106115288719513) (lf 13893198023) (lf 7449976939))) (node (node (node (lf 79790579942186610048679940) (lf 62129722499121) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 15302008932) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 9150593986187843240136)) (node (node (lf 117108257235091) (lf 16712081633) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703013) (lf 128655075131446) (lf 3288703013) (lf 3288703013)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 32989107363860) (lf 136354072559706) (lf 32989107363860) (lf 32989107363860)) (lf 12175256455500821782594) (lf 130857454854310)) (node (node (lf 53330676293661) (lf 14630821978) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 101553901283135817486237712) (lf 62129722712141))) (node (node (node (lf 1417373) (lf 2040037) (lf 1417373) (lf 1417373)) (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260897) (lf 122060489179290)) (node (node (lf 30238650327059) (lf 3326211) (lf 30238650327059) (lf 30238650327059)) (node (lf 8707709976289488486564) (lf 12483264570) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 9371954918371161129118)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 131956831289446) (lf 105015777091735) (lf 105015777091735)) (lf 5436448843) (lf 66528037642341)) (node (node (lf 2617548835) (lf 1187975) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 51132995510293) (lf 130307900350669)))) (node (node (node (node (lf 1597573) (lf 110621361578709332567834670) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 5839044630)) (node (node (lf 663569) (lf 1040491) (lf 663569) (lf 663569)) (node (lf 128105521160329) (lf 131952670539816) (lf 128105521160329) (lf 128105521160329)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 7896026205551422750854) (lf 3195157) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 131954818023496) (lf 1450033) (lf 1450033)) (lf 468418346611163204) (lf 8302034753247350751392)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 1695823) (lf 132506789388457))) (node (node (node (lf 1613957) (lf 140203773485231) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 12886089792) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956063) (lf 136904298930391)) (node (node (lf 46730922074131) (lf 69826371108926) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204227498147) (lf 136351522422836) (lf 129204227498147) (lf 129204227498147)) (lf 97926090784102505085681668) (lf 69825498701855)) (node (node (lf 101715094462601) (lf 3309861) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 125358687682646) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906181) (lf 57731273252903)) (node (node (lf 12819095707) (lf 12214255621) (lf 12819095707) (lf 12819095707)) (lf 136901614297241) (lf 16040714439) (lf 131407546245323))) (node (node (node (lf 6198790635083801870468) (lf 508966138500743216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 15704662122) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 9150593986187708924056)) (node (node (lf 117108525703317) (lf 139654621692128) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 140202833862863)) (node (node (lf 10404224882845128286226) (lf 3309887) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685090997) (lf 126458870415456) (lf 12685090997) (lf 12685090997)) (lf 120410416455883) (lf 130857387475110)) (node (node (lf 88521357631641) (lf 15436128358) (lf 88521357631641) (lf 88521357631641)) (lf 279256166205571098) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 647215) (lf 1876149) (lf 647215) (lf 647215)) (node (lf 3837174995301750325256) (lf 128653061865496) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064398032928) (lf 68725987057755)) (node (node (lf 84022336846697872777953286) (lf 3227913) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 1286173) (lf 3195229) (lf 1286173) (lf 1286173)) (node (lf 104465954168982) (lf 131957099724906) (lf 104465954168982) (lf 104465954168982)) (lf 6241787981) (lf 66527500738601)) (node (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 50583239688212) (lf 1080994218402152652)))) (node (node (node (node (lf 1335443) (lf 140203907735787) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1015815) (lf 125906229436579) (lf 125906229436579)) (lf 864795044787617948) (lf 119311441649815)) (node (node (lf 1712273) (lf 876603) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 1008927827197329564)) (node (node (lf 18143619768329) (lf 3211543) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 117661971955796) (lf 35737416605737) (lf 35737416605737)) (lf 468418346611146760) (lf 59380608049188)) (node (node (lf 2214846487) (lf 3342715) (lf 2214846487) (lf 2214846487)) (lf 66524816023593) (lf 6375989319) (lf 132506789159081))) (node (node (node (lf 319495) (lf 9372026984762366017710) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 14228267092) (lf 56628540137507) (lf 56628540137507)) (lf 96114251527134608856825886) (lf 136903762043033)) (node (node (lf 29139004497941) (lf 140203773386943) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167055019) (lf 105565330604086) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 69825364418639)) (node (node (lf 119307817394325) (lf 3309863) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084346957107568115856) (lf 136353804124246) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 57181517430822)) (node (node (lf 14966841503) (lf 12885426181) (lf 14966841503) (lf 14966841503)) (lf 106115288604825) (lf 53331750412361) (lf 130857723322570))) (node (node (node (lf 630829) (lf 16175194289) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 1187964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 122610379350219)) (node (node (lf 7822230220957683957892) (lf 1144050660901912768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 3227973) (lf 102815008792731) (lf 102815008792731)) (node (lf 846777897163456660) (lf 139653010145376) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314784459) (lf 57731273498697)) (node (node (lf 123705863938201) (lf 16643981317) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 132506252353741) (lf 68727060930605))) (node (node (node (lf 1695889) (lf 2040041) (lf 1695889) (lf 1695889)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (lf 12953575601) (lf 68725718605901)) (node (node (lf 118207768879251) (lf 3195149) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 436900847076114464)) (node (node (lf 6241394717) (lf 3211615) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 7315628109) (lf 132506789404901)) (node (node (lf 29139809902627) (lf 12886007872) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 121510599237781) (lf 1957999)))) (node (node (node (node (lf 1089541) (lf 132507192058063) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 10201735192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356244535) (lf 122060287959190)) (node (node (lf 1812127763) (lf 8389500989) (lf 1812127763) (lf 1812127763)) (node (lf 25841543503907) (lf 116560312827956) (lf 25841543503907) (lf 25841543503907)) (lf 55530236715075) (lf 53332690034775)) (node (node (lf 252219172996677640) (lf 3277083) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 91880723694654925561987088) (lf 126458065109076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311039013063) (lf 130307766132933)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 101717107974313) (lf 14027448523) (lf 9150634525732254580904))) (node (node (node (lf 1368199) (lf 1974385) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 14630920282) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691405471) (lf 119311307448473)) (node (node (lf 83417800140907063963435012) (lf 17114800321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944579064422562) (lf 119858981978166) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 105785658223678075989245982)) (node (node (lf 7969822190145161576596) (lf 3178801) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 53328528793625) (lf 14228168788) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594008) (lf 62127843418185) (lf 130857655943338))) (node (node (node (lf 1679505) (lf 16175145169) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 122060556427466)) (node (node (lf 47830433718291) (lf 3195139) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3227975) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088619008022) (lf 136354743648356) (lf 34088619008022) (lf 34088619008022)) (lf 129207314768067) (lf 62129454243881)) (node (node (lf 8265006124671624773776) (lf 17046683653) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103366643761306) (lf 8855446076609906966672) (lf 110016824881924623630434348))) (node (node (node (lf 1433759) (lf 16711884985) (lf 1433759) (lf 1433759)) (node (lf 101716168335497) (lf 109962437656616) (lf 101716168335497) (lf 101716168335497)) (lf 12953559217) (lf 68725987057741)) (node (node (lf 100615985488019) (lf 3326221) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040468655) (lf 12885917760) (lf 16040468655) (lf 16040468655)) (lf 8486430125394151096454) (lf 15101321437)) (node (node (lf 10805813403) (lf 3178861) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 139654620758136) (lf 66524279136309) (lf 66524279136309)) (lf 15906480331) (lf 136905372803303)) (node (node (lf 55528894275619) (lf 14362001415) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 121510330671253) (lf 62129856897103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 61030076833839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 52232641372183)) (node (node (lf 139273) (lf 1024107) (lf 139273) (lf 139273)) (node (lf 128104447385737) (lf 125355600674856) (lf 128104447385737) (lf 128104447385737)) (lf 7121298999747529801888) (lf 105181121531399715726917660)) (node (node (lf 7895918115861830975622) (lf 3293455) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 125357748158536) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 15101304993)) (node (node (lf 12684894365) (lf 3211631) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 15906480325) (lf 128108608430249))) (node (node (node (lf 1122437) (lf 131407411994831) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 119311441764553)) (node (node (lf 84672462880915) (lf 8523735135) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 88520954929289) (lf 3178789) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783081) (lf 139652204838996) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 1062977070777794724)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 136902151184567) (lf 14966972619) (lf 61030211084363))) (node (node (node (lf 79791760533807327459983364) (lf 508967238281003088) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 15435874321) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 9150593986187843240088)) (node (node (lf 99516339626131) (lf 16712081601) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094042157) (lf 131953610063926) (lf 4094042157) (lf 4094042157)) (lf 8412670170696942895236) (lf 123710025162959)) (node (node (lf 32437539397651) (lf 3211583) (lf 32437539397651) (lf 32437539397651)) (node (lf 30789882642452) (lf 14630748250) (lf 30789882642452) (lf 30789882642452)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 53330676293657) (lf 15033475168) (lf 53330676293657) (lf 53330676293657)) (lf 4228358203) (lf 101553901350691461298487312) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 2040021) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 119856968712216) (lf 26940786647049) (lf 26940786647049)) (lf 292768064666533936) (lf 1810525)) (node (node (lf 47830836371475) (lf 3350935) (lf 47830836371475) (lf 47830836371475)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 9371954918370892693662)) (node (node (lf 837756402579759250) (lf 3178833) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107859607) (lf 136354877866086) (lf 101717107859607) (lf 101717107859607)) (lf 5167996997) (lf 62129454227529)) (node (node (lf 23092294615075) (lf 10201653272) (lf 23092294615075) (lf 23092294615075)) (lf 68723839311931) (lf 6174711876) (lf 130307900350637)))) (node (node (node (node (lf 1204359) (lf 110621361578709332567638062) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 51682885550102)) (node (node (lf 1187977) (lf 1040475) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 136350717116456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 40686628405315) (lf 121510733455565)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (lf 360328107062231048) (lf 1876069)) (node (node (lf 14832607389) (lf 3252619) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 5436465223) (lf 128108474212521))) (node (node (node (lf 1105927) (lf 140203773452495) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 13422362641) (lf 56628003282983) (lf 56628003282983)) (lf 34638576148527) (lf 123709622509721)) (node (node (lf 29139004465171) (lf 17114718431) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167038635) (lf 12080611380) (lf 129205167038635) (lf 129205167038635)) (lf 97926681079912863791333380) (lf 52232909938767)) (node (node (lf 119307280507017) (lf 3162407) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833321) (lf 126458199326806) (lf 132503030833321) (lf 132503030833321)) (lf 128106595131529) (lf 61029808136231)) (node (node (lf 14966579355) (lf 12214902838) (lf 14966579355) (lf 14966579355)) (lf 106115288703145) (lf 16040845519) (lf 131407546245291))) (node (node (node (lf 7379382255801213173892) (lf 132507192107241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 16107315312) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 1794139)) (node (node (lf 117110136316053) (lf 139654621692096) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315365933) (lf 105565599039546) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 140202833862815)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 1908841)) (node (node (lf 106113677910169) (lf 15704342533) (lf 106113677910169) (lf 106113677910169)) (lf 105016045559979) (lf 132506252353743) (lf 62129722662989))) (node (node (node (lf 9961593105864873607174) (lf 1745077) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174995301750308872) (lf 136349643374616) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292766964886405152) (lf 53332555816989)) (node (node (lf 84023517438318590189256710) (lf 3260681) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449485359) (lf 119859653066816) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (node (lf 101167352037526) (lf 136355146301546) (lf 101167352037526) (lf 101167352037526)) (lf 7315529805) (lf 57731139051561)) (node (node (lf 93469629776035) (lf 12214919222) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977645) (lf 50583239688212) (lf 1080994218402152620)))) (node (node (node (node (lf 1597587) (lf 132507192090831) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 1106044) (lf 99517413531813) (lf 99517413531813)) (lf 851282596235411612) (lf 122609976533143)) (node (node (lf 1204243) (lf 745531) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 102266661453876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 1008927827197264028)) (node (node (lf 252219172996694036) (lf 3277079) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 62125695672361) (lf 119860995244116) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125765) (lf 57181383196708)) (node (node (lf 4228128799) (lf 1105925) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 7449731143) (lf 136904835670185))) (node (node (node (lf 581639) (lf 8855513644349823500462) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 14362001425) (lf 56628540203047) (lf 56628540203047)) (lf 96114251522628260181950494) (lf 123709622493385)) (node (node (lf 46731190542357) (lf 140203706269886) (lf 46731190542357) (lf 46731190542357)) (node (lf 129205167022243) (lf 109963377180726) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 69825364418591)) (node (node (lf 101715094446217) (lf 3326247) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855234388183685070992) (lf 14362312790) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 495453140528185382)) (node (node (lf 8191210140627843104918) (lf 12885991488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184553) (lf 62127843434569) (lf 130857723322538))) (node (node (node (lf 9887797121271134814212) (lf 16175177961) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322021408760414342) (lf 17046683665) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833759) (lf 122610379350171)) (node (node (lf 7822230220957885309060) (lf 136355549806784) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3342661) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 123708011454617) (lf 16644087928) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637226) (lf 132506252353737) (lf 68726792429645))) (node (node (node (lf 1302663) (lf 2040025) (lf 1302663) (lf 1302663)) (node (lf 101716705222823) (lf 100066832859176) (lf 101716705222823) (lf 101716705222823)) (lf 12953575585) (lf 53332555767885)) (node (node (lf 100615985504407) (lf 3244301) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702699) (lf 128655746220096) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 53332622835744)) (node (node (lf 4093878293) (lf 3277151) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558581) (lf 16107143280) (lf 35737953558581) (lf 35737953558581)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 55528088969251) (lf 13422878792) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311901) (lf 14564368581) (lf 62129856929895)))) (node (node (node (node (lf 73733) (lf 132507192058031) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 11275477032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244527) (lf 118761685827734)) (node (node (lf 14295127719955) (lf 8389369917) (lf 14295127719955) (lf 14295127719955)) (node (lf 58826892337187) (lf 117659824472116) (lf 58826892337187) (lf 58826892337187)) (lf 46734412128323) (lf 53332690034767)) (node (node (lf 88520954929301) (lf 3178785) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 128657088397396) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035271) (lf 15638241477)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 101717107974297) (lf 14027448519) (lf 9150666052579047833768))) (node (node (node (lf 1630343) (lf 62129856946257) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 15033171985) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117051) (lf 136904298930377)) (node (node (lf 83418980732527781374738436) (lf 17114734817) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3211569) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286629) (lf 126458467762266) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 53330676293663) (lf 14362001413) (lf 53330676293663) (lf 53330676293663)) (lf 9150418326558640242840) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 1286277) (lf 16175145137) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 100065759117336) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 122060556427418)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 128655343566906) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 9371954918371161194702)) (node (node (lf 102815008776339) (lf 3260743) (lf 102815008776339) (lf 102815008776339)) (node (lf 30790016876566) (lf 15301836900) (lf 30790016876566) (lf 30790016876566)) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 8265006124671624741008) (lf 17046741118) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 104466155389082) (lf 8855446076609906933904) (lf 132507057873125))) (node (node (node (lf 1695903) (lf 16712016089) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 116559507521576) (lf 128105521160359) (lf 128105521160359)) (lf 12953559201) (lf 68725987057693)) (node (node (lf 118208171532435) (lf 3162383) (lf 118208171532435) (lf 118208171532435)) (node (lf 11745452199) (lf 139650862661696) (lf 11745452199) (lf 11745452199)) (lf 8486466154191170060422) (lf 15101321433)) (node (node (lf 10537361557) (lf 3195245) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 17046683772) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 132506789404873)) (node (node (lf 29140078370853) (lf 14362402902) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 14832803989) (lf 62129856897071))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3496048808f06ea0e0c1cb8a25143a03ec31481409a470eec06783c09a43080c38a4d1f84be212268ec7bf0e25346e2788a489827304c0374d19812a023c27887830c6214f268bc0b9068d34562e086f09a2703ec1d281409a23024404783750722287407d81409a1f05c43794d0d846a1cca685c05d00b21bf434c4d09838e1bca683c3f304060d2a682c2030e2d340e18d826c9a03133429b4cff99f228e267ec86d148933ee071860a99f303643054cf78636212267ac7f50e613206049808f07563202679c8b9149d33c6266853899df0eac1b74ced8ed6301a675c1bd0ded33a64438a4c9933024c0478375070e3262673c24f0e993396127874899c715843324ce18b82213266fc093011e09241474cdd8fea1cca66dc25f08cd3366253871299af1274267851099ab038c669c41d06b933461188734999f1f242558712999b27844ce8085015a02dc5dc4ccb8f821d943894cc9838202d408b4cc7800e24c446ec99311b933160e28bc3978601ba661c38706bd3306071860c997f0254049805d00b6206c3f88862997b0b2c162846e9977038c1af4cb98b82211a65bc427196b03ac1ae4cb3816a0d12658c0b90bd532be0e386f6995b0f8c2344cab8fea32a61138732994f0e34652c3e30685328e0f887bf0e2932863058a3891e723cc02b4c9f8406301a64eca4d110e295264dc8c114b1326614b82491449325e50e8c95817217a2649c7870732287a648c76b1909323e4618a2c91b722fc52748d991b62362646c4d70c11322e381869899130b2c5dc4c8781720d12642c4a90e2525864c889608827124c2bc84c88823104c032841099070e8c640c249052d31fe40f8c7d849a1d1263dc3a306d5130e2c284c298f313dc63c87430c46207c40e8103010531e600c84f70e861d2440f825298ef16142644a7d94fa2c243b78a8894fb1d543ab8a7c98eb187428e862298e70ed40eb814098e313bc3a14c6f8efe1d12636c29705fa1d12635c20d18d308fc14a4c6784820dba632c69d0de5318e266874c9873089c1ad4c23844e0dba60ec9051312252a4eac759136b135c39849ad983a275406c8c6306ea0e441c38397135226b44da8c53186226c461c8c2298c700940118021068e17ac4d4886f137525ce4c88972986f00940108c3698c30ebc1998486921325ec473c06f11ce242260ec023004230744da886913520e2c1a34c5f82ca199262ec16507bd1fa63f4806a98b711146184c598ff61cc262bc4d70e6931563fd87510e65314e21c836c98a309243a24c4f889e0f62626c4f10e85312e182808298931afc30e4c47927a24664c88918988b1b4c32f4c438db6020a48dc993123531063e687510e2930fe1b6847907b130f63688c3b8ab6199261cc43f1362222c4ec4c378cf217ba61ac025004217aa619c43f174930c61cd836c985f1894364861c985b1b543114c2b8ea63082614c55d0cc9309e344865e984b0e741b74c1d917a3072611c89113b9308601280230e2d307e3698622983b277444289d89267263c4994c1b804600841a34c1989e2303260bc4df0c1216643984c1589e21d22609c90312bb263c4ae4c1189ae1442357c6af09be1822607c4cd0e613036313861e98170fb41a14c0986f20d1a603c4a90e2d0ba63e987d500ad0a8617482a097ff16b45ff4c05906216b40414c03856e1ef2600c8130f792ffe184808297fb157415b801a97a32f445a78bfb910e2d4a5fcc57d0cc52fde3a88bf584621cca5f9c4990bcd2fc607580e917352fbe05485e897a32f445a94be988a61b7445b4bdb81520d1a5e8cbdb17a20ad415b82af148228144e3888511122d5459d855d0ab6155400d808300d62fa40b28453031e0f625f6c3d917d706d432f4be997b62f4415a82b7148228144e3888511122d5459d855d17ae006c5f3c1650cbd2f9621e83d897c7038c1ae4be18952179a5efc23106b52f6e5e78bdb17a20ad41578a41140a271c5a988891676058c0ae8bd7178e01ac32e8bdd8b121ed25edcbdb0cca2f325edcbd1056a2f7459d888f16aa22cc5ed83d897bb29045028bd7179d2f6e5e882b5148228141e98bc916aa2d4c4448b3b0cca2f5e36c86d701052ede0038205176d2f465028a4117922d545eb8bc70f7a2f445a988891676156c0418bd988a20f7a5ebcbc916aa2f4422983de97a3290450289c717a206045e6816317a62f1c5e74bd38f6e1ef4171857d00d52f465208a05179a058c1eb8bd10f7a156c5a98083110a2f4a5eac30503dd2f4e2288b5497a306b45208a050612020c4158bcf97922d525e6cb3b11122d4a5e5c22703e207ba5e4c88516a52f1e416882b01052f1602b81cb11ea264c4904bc392022f0602b88df91be23d25dfc7f70e65236646c8006977b15743dd4bbb81762ee60038bb780ae23644c888f2976b1d9438a4bad975a23fa5d9c2d707ad2ec63048baf899a125a5d6c99112cd2eae26686089753156c5d3c6d70cb92e9620183d8974713c430c4ba189ce2e7e2ab8496973b0f5432f4b9b846a08dc5ccc00700de23744c98900972f24040374b9581b22e4e05480a69723124c3da4b8f875205025c6caa70eb22aaa5c5c38d15692e2658e875916412e1e5c28ab5071a2a525c2c37d07062a625c1cb8316ba2d9c3a88b7497072e0c5ab875916b52e0e3a9876516c92e060b3800900d5) (q (ReplayFast.packedGroup 6 0x1fd44fd8a3507460dac1228c530206020c4de824104922c743fd880316422c7c19987950b9a36fc4318dcb8fbe21c26e4c6db1b8936f66de8b2707460dac1248dc911822e226e4cdbd164e0e8c1b58249163a089c62980d91b8f37046e2ccdd116d370634d860a9b7b0e8c629836b1b82092458e87fb164203646de4dc38d4e182a6dfc403174a121c1eb81ab02fa0abc0418dbf00d61f843da4dc187460dac1248b1d18a603646e08b891b7b36f43054dc199520daa6dfc54f0ab201ac00d840702b20f626dec6a711962c626ddc885164936e61ef83d703022f4a6dbc37506fa2a746dac403090d1fbe53f8247163a089c3f78da7164d1fbe53f8247163a089c3f78c5716291fbe1838305116e1b2458c86d3162e1a6c68a866d16491fa63f587e88fdb1fb403487ee9b6727ec51a88a31112222c4438667162e2b4c58f865f02c62f1a6d8c31d1b5f01bc47f893c9b572bac59288c116421fd45808a3313f21d3c6d58a7f0f0e1e3c58e8b1b0f9a1c543898731108e2124245858f058a0c746d6c4e1127a25664c889589b571d3c3fa8231163a1de458d87cd109236a612f87149b4f1fec3994da5917a368e5928da1910a2c9a6cfc24906d536763b48cf69b37135c3074d9989f6167c2d688629b2f1a9437b8d958b1e18226c9c47908e20daa6c8c5c10fee1d6c3e188469b1f1d4c39a4d8d8886362e07b836c9b1310741ad4c4b807a312a6c3ca13010536160d8862291ff264447f4d81892615826b4c69d0c11322e40d8a4e97fb29246978a591aca29546458a510d2e016c4d089e500ba199c6b487f31b021a2451a888b110e28a452688250bd21edc3da88b701520f545fe841b087e113c0538a2d144a03646c1c38306b9360652a8887149a222c4128a291aff22dc21f88d69ad329246978a5914aa322c52886970122023c02c805d103622dc20d88bf11821a64516888b1452113c512886f0bfe17cc1c18a2307e60d14234835d022235a24c2c991130935f60ff83ef068535ee03780ed120a262448b4d77883622da6a8c44f06e534ce11387349a4b0c6c4264d1b812a023c26684d71aa134463a887129917016402e8c8b19ea2952685c8251a6d323e45e8a2c91b7295446d8a51191e33d645d8d36991f236c528805900ba322e433869891b728e46988c8f1916236a647ca551916293c6858c8e99c7005c0528ce2991f1a5c6458a4f14aa016402e8699116e106c4608a2d11163494514844f0be635545124c8b991617cc6474c8b991e016402e8c8a999b1f346424c8f9aca1a5c3338d1b14aa323c30e861901f6133450e8d11149233d4511886f146a21b452287cd0e6a1c4c38a88a30956128c0f282cb199a17a267ac61d01f6287430c84cd0202295468d883d00b626844f2805d110e222c5268a291a662ff464a8a3510d61fcc67a87b49a6734cc4358c95146935ce3df87f50f6d34ce02d805d0fe633d43db4d11991e1a5c6b2861d01f6287408080d90c32295468d883d10e6016c4d089e500ba199c27884f71462006c1278d11110e2934699888b14520adc0f78d7310d61a2452287f314821f343db85c10fea211a6b9ca23146a21c405c820f0232010c50f4d3390da21bc5228be1146934461ba8d110732288c50f820d19bd323e52a86970cce35cc6478a490c3213c45188a250122023c6bb83751a660e1c1be8a35143a288c0a1886d015229146bcc4a90bdd35de4438a4d01b2289469b88251aed323e5128d7301b2295468d86970c32221452c8c8f181e1fd46bbc8b708360d72647c05900ba34cc1c18c8f0d3135d61da84869ae71a5c30e4d71895229126b7c07113ca04146b6c0a507b1346e3b88d1b146135ae10183469ad3036409d8a1c9acf025404987bf0f8e218c4098a4c9acb353451e4d639a6634445124d1b812a023c3a787591a3614f26b0c4d71abf17042864d5d904a32726adc35d17e20d6a481c90300dd356626b860c9aaf036409c4c998732326450f4d559a9618726a9c01702ca338a6a8c5371461353e3e087149a9b222452a4d4b81b20d726a4cc0f092d351e3e687129a871ecc2b04d0b902a33a234bcd0b0d2e219c5284d3b81b2183a696c1f10e291bee45e8a508d2f2954698869700e227946a18a2d1a5a1bec6a38a2518b6041c0528d3a9a8f1a5c51c86fb143a34fe34d8cfa9a7711145d28d3c8df734b46a18a2d1a7e293c685869b0cce024404780cf0762050c37d863d1a7534b637e8d43145a34c43338d490d2e28e469f8a4f0d3601d40388a410dc2345437986571462351c51286971472342c34d80950122023c305860919f603642668a1d0c7a34b409d4d4794aa288c4458a291a8e0e9450e8c4f07c2182c08883449a8f1114049809100b601646a384869a93288c6a18a2d0d2e28e4698869b0126024403a807100b601641ba837d144a1bf445986e1090e195c6a3c41719f230fa6a1c66714aa34fc5278d0b1a86228c1f98d4590de288a6a1c7cd1a8321ac5224d3f9a621a5c685807500e21bf445988c10dc2195c52a805b00b221bc20c83d91a7b222c5144d3b948234545184d3990761ed269bc88514b134d620d83e1090d34ce048808f06ea0df41c38a23143a18a406781428d2f1a5c698ca591a5f221452a4d2d8bfa14da34bc6c900b2017436986969a571fdc3984d2988360d6a693c4cd19e9) (ReplayFast.packedGroup 6 0x22a43054dab8c0a118451989f9114a230c6fd8b250c8e1cc43e684cd1b95369e3ca8b210f0e2c74145880315720ebc54e8479076a1414230825d13f628cc4fc8b151bee2c646d58b271b4e31643fd8237099a36b47018dbd1bce188a701c7c1163e376615a83d69b5b1c543898849108e0814245831d0b7236b26d5cb150f0e2c744018ab90a0a11844fd8a351bb2310c3fa8733046e36aa6eccb25162a01f46ec4df79186368a6f5c3e107ad379605483449ba725a44a9c99312a536de051817f01a92f6e0f5822285d3012c09c428b9b46200c55c8bdb051636dc6e98b1b064e0cb423e8da5164618144368a9d06fa0ccc5908485061a11841e28a33137627e445288c3164a2c646f58a650c8e038c1af835d05e237dc6f281c3037a10d44a3894d132625e447a890705d201bc4248593109937de11388a50f1e0f1451989f9052a083c7018b1d0e8a20946fb4e039bf6212c39885b3099a14f26fdcdff0e5e06843074deb953a1e3c4fd8a35137a012c09c80a9068e07c414a8df904b637ac00b84b509d6035429c874300ce168c2ee4df983da0f5a6fbc2bb07ad374e6db833316420c9c1868dd31b4537ae6f5801a9bc3012c32181409ba727ec51a8b250f9a21243fa88b71b8f2f5c6e94db790062ae45ed8dc70f1e21b454e8de107c211fc6db4de190062ae46e3886d153a1e3c5ed8a33137628d44de848703723694591837d1bca0a6414b81f10432089c1a1834706be05dc07180e914ca02fc0e9890f00d6263c2b188f700ae0fe45924dd58e962c726e3c80315722f6c58d8dd51bee0f84201847f153a36de5928dc7164636dc1a18de103e2089c14c835f0096038c5324df7963637544018ab917b6121c0dc8da51646379414c81f11b4623046fc8b209bdb1f3438a4dd590062ae45ed8505146626ec51a89bd0f0e1e5c3ca8b1d16462c846ea83e10806101c23f8405153a2c946db806b0f9a0d141a185630e26228c102817900ae23e447b8989131e24444aa84ad0006137466080be9bab200c55c8bdb0f2e2c8c3ca8b210f0e2c7424381b91bca37546fb8b269bab121c0dc88c3164a375458c4de58082012c53280e3070e046a6eac7cd0e2a07c44fd8a35051e37543fa88b70d361bcc3368b171bda2f5a661c04b0a7d0a2e4018bdb0c0a27ec145847d19850a2e4018ab9051621b454e878f01b22f6c30289fb1b4a2c8c1be835f044e0a5c6f0804b090e06940854dc7917a3682145c28b08fa2f6c30289fb1006330e6b68de502190a2e6d18b1b051603644018ab9117a23045918b21164a1f3438a81f105220a64113804b19862992145cbdb0c0a1e1c3ca8b1d1642371c23e828b1bee37ec5934df78ff637dc6ea4dfb900627ec6b68b25021a1f340d98dd51b9f1fd445b4dc79b762c9c3ca8b210f0e2c744018bdb0c0a27ec59287cd1b8e012c084810b1ada06cc1f08db3116d371e38a81f101b20a3c1138dc697b7200c55c8b1517b62c7427887871b9e21b44328749153a2c8c113824706fa37764fd8a3506be03646fd4dcf93f62c545ed8b1d09e228d46e783271bba37ee3118dfb1b7a2c9a6fdc8af188537766e7847d064e2c545ed8b1d0f0e13c440189fb1bba379a6f8c22706bd37764fd8a350c66012c07c853d0106168430c4dcf9b462c545ed8b1d13f628d445e8df10f0e13c4319804b052e091c62188af0c312f6e58a8bdb1b9e37726fac7bf0e4d373e6e78da306662c8424283270f1e27ec51a89bd1bea2c943df87c3163e310c4578bc70c4618740db815f09d2145c00d820f0e4d373e3c7886d153a200c55c886516460df46fd8dcf1b4538064468b1e9b9f29943c788651646200c55c886d153a0df423083c5146627e451a88a51182230c5908dcf1bc2089c1af835b01be1ccc6ffc7fd0ffe37f60378c1d086937ee319804b027e05040548485068e07c414c4bad975a01ba6fcc7151bef1f345924df5861a0c9c42487f518872fa462188b69b7b27ec51a8dbd111e020c36a8b169be70adc1eb4df1918628d46e78def880621c26e7c3d91b9e121a6f6c2ff07ad37ae05183d897b72c545ed8ddc9bd323d449482e9041202d41a34bdb8f1e200c55c886d153a03645ed8a6506f60d7c1138de113f6379a5edc86d153a1e3c319804b10ca2c8c1be835f044e0a5c14a848503e22f6c0a14de79ada04146f2c1ab07b137861f0847d1bc1378e3e18b1e9bbb2c6c6ee8da29bc30d0c6efc1f1052137764018ab9162a141423088c116422c943e6871503e2376c3fa88490e660c3417582271b560a426edcb2517d237626eac71510921ccc0f88dd49bb327ec51a888711122c7c58b8bc71baf1b4c45b4dd5861a089c1474dd391122c5a6e8c4cd1b7d373e0d1817d03b537364438b1e9b971c4c4238dc9893236fe2d985369007200c6d28b229b7b1b444478b16900736f458a83a306d6092458e82271b9a2c043af8cdd07460dac1138249163a314c08189fb146a09140418dc9164e21cc39989fb137a0e8c1b5824118a6040400d8a35048a040c0418249163a1fec4018b21163e0ccc2ac8dbf1b961ed26e6cdbd162a27ec51a83a306d609146298103010626f41208101003613cc1248b1d1b9a2e243a98b1b096a125c2ab88c1162e223c5934dcd87460dac1248b1d13f636f458a8a35048a314c081808310e6089c6e48b270e66))) (q (q (ReplayFast.packedGroup 6 0x6a4c9c9e700352646505801a931f282400d498993d2006a4bfc9f3003525e6501801a92db279400d496393c6006a03cc079003501de03b801a807f00fc00d403d807a006a01cc039003500be017801a929f265c00d407b80f6006a01dc03b0035015e4a78056800f253c0034943929e250a49bc94f126d23c64a788f080df25e403748f9931223e2472c98911c9238e4c488e292bf26244af48ef931223ba470c98f11c124ae4c7892a921f263c48748ed931e23b249cc99312fd24be4c9896c9253264c4b14913932624e2486c9931251241e4c9890c920b264449748fd9322244a44cc995113101be483806e91f32414037405791fa015a47bc8f700ad239647c8056800f239400348e391c6001a470c8e1000d381e1c38be29bff1fec6ff4e058eaa321263cc01318f12fc60198bf0973700d45cd4d99807e3662666c75b199933261c58cc893ab1fdc4ea4c3f889e30fa6f0c3b91bc136361d28d8c9c071d5c6904dfd86fa306a602c03f180903be01980ee863f022c18f41c9811207220e5c089039502fe01080be863b022c18e42078046081a104c023041103b601980ec847700d411d4239806a08e211ec0350479138601b84e089cb00dc27244e3806e138a257c025095d12b601284ac8b8702342e14047803e011a022c01f0089171e04685c68b8b02342e24049803e012205ec02101792f6e1698bda9bef024c6fb44c3805a130a640c785190131de0168c768bbf02542ef4503807e140a27dc03f09f513fe01f84fe8a0300fc28044fd807e13f2263c02d098d014601c80508bc302542f045d9812a17622eec0950bb9176e04a85da81a300a406840d38052034a06ac02901a90cde0498336866b024c19a433b81260cea0ecc09103b1077e04881de809b00e402641e181220782027c039009d0a8616082a083b702440ed4bff807e2ffa082c03b0209041e01d8106821700ec08541098076042212cc03d04b1094e01e8252821b00ec08640d78052035a19cc09306710896015822483bb02440ee4257807a095a12dc03d04b5095601e8254899300b426444c5805a1312265c02d0995088e0158222843f00ac10f42218056088210ec02b043936de0148db69b0315e46c04413805a104a6fdc20d042e0aea6fbc2d1067137a60e3838b08d1379e0c786991bbb01a420c4ddb809605026eac55b0cb9372e2ad87ba9b8f172429b4dad89f21d326d5c55b0f6936962ad88270f693686025853c9467156c2d8428b851610fc6d1428b9b9637dc6d288cd051628cc4128d3f9b9a2c925c4c04b02850a2e1458da51646372c5c44a339b4623045908a3316492f5e3938bc783e20d0a532c2a7061528ce41e828b0e9e27ec51a88bd16462e2445b8745048e371a4fcc1af07b124b63f087e300d523fe47f806e9157153c3da428b8516379a401c2f505e60d6a145cdbb05151fbe05a83fb06890a2e1458b010fde0ed4532880315720dd423083c5146627e459388c3163217044558b1501c60d741af82f1125a1aa43528dfc925b1bdc30781bd09a637f2455c28b1602230c58c85c10fde0ed46d2864d164a29944018ab9075e2a741ba846104ba28cc4dd8dab115634fc4258847116e0b243e18b1f104a2c746ed8d0d046e37723f7cb250fde368247dc05712f223ea3f7c28b1602230c5928b19125a2c543f785c10fea211c3e18b1f104a26d458e47ef85162c0412e89fb146a22dc34d8d150cda2c5c5eb83270fde36b2496c80315723694591828b16022c642e0825d13f628cc4dd8a351a7e22dc3fa884710961f0c3e687d50fa60c3458f8b1b104a2f1c4368b1d153a34341be8dd507c20d0c1a28209125a25e447d80570cfe378e0b886f89bab121c0e781a51b67193430e4d3f8d361b4c68a8c438cda2c5a60ec227120303641af48dd983a01ba146c8dd000d0a2e6d1828b06ea200c55c83af153a0ed4532890101c60d741af828d163611841e288c111862c845928b191886038c1ae835f05e2089c58d878f04ba34fc58e8745115e20946f18db29a7f038c1ae835f05e209746868cfb114a28cc4dd869b0d5222dc21a8db3128e264c6ea4c4391822c8445282270f1e118451989f90fea37ec3a28b1c92030a2c1da8a6510062ae41d78a9d09020dd41468b1b162a34fc12e8c43163a24046d14ddd9baa0c744c9893e9bb70d7c39b80d9099a1882480c4611182230c5908b2512022c62621c78f09e21d2411382471bb924064fd8a33137627e451a8d0d0e66089c11b8c43115e36cc3ea87c3163e2f1c0c98dd51326240449f806f063a16e44254dd58faa37a26d9ca33137636ca621c9fb146a310c6d6c30b056a373269fcda311571fd46ed428d85160dd44018ab9075e2a741da8a6504ba0a346d680e306be0d7417888ab1b46118451989bb1182230c69f8b21164a2c6445787cd1b6721244238db30b7e0fec1fc88df863a015c46f893e9157089c07187f51a7e2c9c455860f099a1cbc6ea4d3f9a7e22da6d6cdad1bcf2c846e5c8c11b4536f602b84ad11ee25564c789549b5b2c541458da31b570dd44018ab9075e2a74230825d146626ec4618b2516321f346ed87f5115e36cc424884707f60fe42df88f580ae23d44c9893f063a369e17682eb06b50a361458375076e200c55c83b514ca0f143c38795051a2c745908da701c60d7c1ae8dab164e) (ReplayFast.packedGroup 6 0x2b47bfc6790bd13df60d581049ef70d74178835e9ef3133c3064f7784920eac14a4f7581560d127b9c78f009614ea7b8c011002600ea7b7c1d702853db61c78a0a9ed7204c3a24f6991962bf27b3c0b311c13d963e688469d4f0e947534f638716321a7b0c519092213127afc7691ebb080c6a746cb8d961b1c75e4f5b811a022c4254ecf9d9e080c5214d1383ae18bc6894f59806e00cc3064f578b863d5602b896a974718ac5d14f5385de0bcc1364f518726071c2364f4f8c663a7a7a6c7d110913d2e11587329e93124c2bc84c49e8f0f1470f8f4591222dfa7a1c8ed11ed3d0637881990df13cfe2df8573108d3cf626786089e7707140bc86f29e333c640e54f398fa6211a79bc3170faa212279ac08d1cb93cce3ec8bc09e631e0c6264f2f87c63a2a796c59f0bb93c7678e865c9e57243c05f4f298cf63c9e05d85e89ceb1bcc3788195039216fc73a4f258b8234540ba86f69e4716f43e288469e43089c6314f1f8086144278ec1af0cc53c6e0e48f1991f2249278bc6f70ada1bca78ac2510e993c4e125836a9e2305fc05180d09e1f21ac5af4cb387d632ca786c5b509a6144a785c7d913ed3c2606481909e0f15bc5e14f058aee1762781c3e7038e11a2780c4a50a29310e511800f002600444ca419b8cf2310a04ec19b013a053a77fc1a10d4a2e5a77ec7570e2d25be34288e512dd3bee00889889df300444f24e998cfa3a6277bc0990c153bd62da86f6935b008400f89ad02313bce07d813e9d270d0c7498ef183ea2ee2777c1970de53bb60e48d969dd7165c3044edf91fe3b7c5cb4ee989562f0a773c8ff172e3abc2f485e70956128c47980b105193b9625485109dc71dfc6264ee191fe2e5c75785e9016e02b476fc8f3093e0a3276eceaf19293b6e47f8b97120623844798eaf093d3b660f682b89daf03a446c4ed5817602cc47988f711b223b41158ed3806209aa768c3e31bd13b3e043808b04dd3b3617782f304d13b2e47f8903172e23cc757849f11c23b2605985e8893f127c2f34ec789521c62188c849108e0c4472e4ec5855a1eda761c3e31d8306fc2344ebf81760d1275ec013001e00f275dc04304d93ae602185149d6f1f3c2df88469d6b080c38c4eb38b4e3602758c8130e853abe33d867717813ab61c78e929d5719dc74c4ea98ede301a753c0fb02793a963ee805713053a8e28386f09d4318a474fc0fb0c393a76117822b17313a6e47f89509d3316ec3784e978636119a74ac0fb06d93a4e1f481ff06853a464ac89509d1f2db42e08b0a9d1b16d45e14e8b86360e242334e89921602fa743c7770e853a1625d84969d07238c4884e81921e23da73fc57511e539f62e085129cf7023404486f69cf32d2c596869d167928f651e8013001e00444bc4007895e001c4ab416f832a02740b7814c9cef072473ac8e5124939ce33b8e718956179a737cb170d3a2c52736ce6d072a0e3453a4e6d94f60e3c54c4e6b9cd60e141c78a949cd729d41be8a76941f0f8c5074e699122223c56b46b19cd239ac59d86b1165539ae35086a7165139a65aa8b390d3a2d22733c2a90f71399636d86dd0025398e2d085ab0a79398620e83e708cd397e15b8db89cbb16fc2dc8bc29cb7221c5984e59910e271272bc0e30c1d395672a8a770732297a72ac387070a296a729c4930cc5394656287c71581393e0d781689c9b0e64021826e9c972d843b68a9283b706a40ed4e4986060c1c0f74e47849a1d32722c2b7125a1eda721c92d0f69390604085a70f7a281415c4e3f8efe1d0a71ec88b110e2b7a71dc5ab0b4e125a71cc03f0076187a71bc1b30215177e2d085de9c6b16ac2814e33911238c64438b409c5738ac717cb730f8e2d82716c1af02cd38ae3898b609c531f1c3894e278e26263a709ce1316da1f1c5ad4e2595262dac6688acc8dc701f437346df8dc601fc36f4e2380f601dc3734e2190a2215c3da4e1f911622145734e1d8366041a70dc4bd0a6d386625985369c2f06cc086404f811e013a70ace1514ee0e0452d4e1587260dfc52f4e138f861f345ac4e11802a0bfc15c805b001d383e5608a171529284e53380e315791a5e34b868f14253836080836c9c172224704c88b15ad19b64bc866d13cd37de3a2874d0a461e8262cc06702cd2f6e01f803d0e99286e3da8a050fe527fe0f589fe942f080c6054a138caa1a44502806a942323cc0ca88fe941f0e24505c203068528262ae8496940b1ed416b87bc9407071c1c9846e93ff0b4c10e49fb883a0dfc5ef49f784021c524fac75118b1006e4e9801a93e727044fb49ef937a27d24f6c9b713e527a64d789ee93b7276c4f649e7938e27a24f2c9d713cd278e4ef89e4938b27444f149979372265a4cac9ab1329264e4d28992932327344c8498f9396263a4c4c9a7131125fe4d9897e92f327144bc40839342020a4b6c9a112d9258e4cf89628073009c01c402f933200ba4a7c01d129d266e0158bda80a30bdc6fb404f804e0142026c02700990126013804e8063021c0184045810e0112023c087009100c60188046808b00c4022404980620122041c99b0105004e009808280230044041400f801e020a00dca11003527de4ff801a93eb27ec00d49f393ea006a4f7c9ef003527b650b801a93d3281400d49e79426006a4f2ca1b0035278e507801a932f27dc00d499593da)) (q (ReplayFast.packedGroup 6 0x2664014802720d223ac5cb84d30c1218342c880d90a26011412e83bb0e1604e20ffc1ff1de141a62a289b7135e0ddc82189bd001a002c00489e50cda26948018641208e277c8268ebf1372267c4cc801d099e23a447688ff09a61824306859101d21434252849b11ee0a341f781f906853afe1f88ebe899f00340058009099e419e1f989daa09b26e43b88f01917e274a267c345068602cc4cf8999003a133c14681f503f2011478044cf933e007424d84cf0bce1434288856d209a0112132c30d044e009c015874f04ca0a4c4d350658d6a418e26986089e032f0480e8f00995b0ddc20e8caca0c30c0c041882b0575417e4d786050a8a26dc1bb800d0016002406c810d03560d740d8841d20b30f644bf5003801a002c00489af0c0a19b44d28545136e0ddc19e806100be00a401389db08320fcc82c813b01b204340d5835d03620f6480150598cda26942a289b7135e0ddc030805f001a002c00481b903a211a420d841d085225fc4ef83d907ae05a436188b706061c1c15d8dd50105410e33689a5001a002c004863b13b64014344902aa00b00b401486028cdb26bc33689c7200a199c004800d001615144db837720b227944ed905b13de41744e080e307e63dd41a187ef06ba3dec1af842703ca199c82e89c1133e26640168029003a180c4358637139626e4102876b1ef20a344708b9711ee134c821505d805a00a431286029dcb1afc62486230c56133477289b8a00b401464a89bca0b70fcc64350058cda271c006800b001226bc2a289b706ee267c4cc802d0052007480289790d12276c30183f30c6e189443589b91382272c07188a31f460d0c7ba87ef06be3de43eb904583ca2ee2802c00d00160024802466d801a002c004866d13b53c1e34e8cfa8cdb00340058009135e15144db81c70dd20ddc19e899f1332018402f801d07e61fbc20c83431bd232f420d841d084a109c4bf83d707b23c1c33e866d1782058c5cb90451cb13c1e0e3899f1332007468488a30df216447835059801a002c0048fdb138e276c82c8f7f81723dfa77ac6a51de9416643389eea0af2f8c4e050558172045a829c4291176277a7edc009001600347ed50518f9a228a754c2031d51413e129874c9c4f1f1c713504d83fe2f02825c5a50e9915162a2904993be411e4429034a08b163481e5043894e15b42865041876a3dba81bc02d004e175c315853ea06b0034005800913b50ffe1ff902391ca25127b7c029004e3dba2a2d03711660024005800d13b640dc811903f0db21b5c0419035110e271415a83df0cb61ef2246c48d0a8940d6004800b001a40d281fc00900160034803503d856a020a81bd023206d3bbe3548eeea07703ac305503987ae1edc1f087bf114540de0058009001a22dc21f90359fc226ca811d023118600340058009117a27944e389ab08c2267c006800b003a002446089db003621bc43689bd139619e43b285e709561f3438a85e911460b2c0bb888b204f23944a283fca047003400580092046112481389f30dba276c7df902b001a002c004888b12fe40a60b190290cc9409e4d79027204540ce36c865ca063003403187ad0ac140be0b1865ea05b058c33090298f660f7a813c00d0016002445e89e5205226940e78449114a00340058009118622bc4e389db204e182c06c81b7111625fc0b1902b911225e2813c1cf06fa064c230800d0016002434e86a512f2409c06c81b702c63eea813c99f13323dec813835ca05300340058009117a27941be8193114a11844cf899901c63dec1ae88c3138e276c67d86a5204f23e44a5888b0869409623e828ea04740944169022a04b020c415902393a200340058009110e276a810c6290209407e17e83369d871a6c45b442188423b0a7f2c0d901f63f920b9c46d02e6119a80ec56b0ada179a80dd01908d205d40b885e8a03305ec80bc1770bd14056319861ca0270c4c4018848a0230c9c185500f9062020a806c5c10df1402e122844106e14026344900792f2401644489daa00710744d95001856a1eda7ffc13b13493ff6214835a9ff714e44cb4ff98bca0d1a7fbc8131dc53fd61a387110bdd35ce6b989c49fcf009c0158fe69fe713c44e64ff19dc627327f7c76d1a413fb60da81af07b53fae06c8fe9837204e27f3c33305313f9630589c09fc7208c41080829fc3222c4ed4fdf8cbe25e27d6cfad13bd3f763a282f906693f6e45d8fd993be3f5e44289da9fab387c4ed4fd380c2009c015829505320be419c4fd1846209a27e5cfcb138d3bce01480271de53f3e33c89c69f9b0fcc5054fcb91763eca7e4c4d71a553f1e0a1813f034a0772796c02d004e018c29d8f2d0a7d3f163c184fa9f8722f44f64fc1904a3efe44389d09f7b1f3400d4fbb911626ca7dccec9040a07f405d8fb78956128c5dc4fb593b622f47d9c88513bd3ec609c888302753ebe0d5865e9f5b22444d94fab8b4e198a7d4c029004e073c07b81389f4f06b422c4fa5835207727d1c7d907ea228a7d0c2050e293e7e3f387e500d53e7626e84df17313e6e0ae86629f3312442814f9781c629ca7cac3df05aa10627c9c3d905aa0f7a7c8c31b0ee6212a7c7c3f7038211ba7c6c35d1ef6109c47f4f8b889e0f5a7c4c88b17a22b627c3ca410022003c4f34f858cbe19940c7857b00d52ede0fe8bb69f071b6c41788b69f03) (ReplayFast.packedGroup 6 0x15144db89af085219b44d28377067a009c006800b001200ac32183bb05261e1c4c888ad06b61cbc30448ef91de191249cc31b122f170442544d98a8a0cf42678009001a002c48b897f09b2331c33689a50052009c49c8fb0998f018402f81dd034e3aaa26cc009001a002c48b897f099e19b44d28545067a018402f8029004e136439c841b127241cc09d49398a8a03bc4e0833d00c2017c20c905e8e7326bc267866d134a15144db837700be00a4013835d01b241bc09d44d9935e03bc4e084cf138e15144db83770cda269419e8daf137a136412e83bb12721ce4212822d06b51ce62a289b7135e0ddc07789c1099e271c6be8ebf196e0024006800b122e25fc4cf8999003a2e5c7658eaf178208a480e835b06be1ce437849398052009c3528d971fd6182a26cc9af001a002c0048545136e0ddc26c84251b4e419c23344d9934e15144db89af06ee03bc4e084cf138e003400580091b5e26f475f8cb712720d741ad80e920e213640f29067068513664cf8999003a3b2c35286091f3a1364663823aa0e30fbc1a1904d858a119a49cc0ef099e36bc32285050a8a26dc4d783771382271c006800b001226f465b891712fe267c4cc801d209a03a41ac87390c12133483889911f3a137c5cb8939138e00340058009136e276c46b83f30cf2221c41e83431146179c0fe81f90ae61f6a838c9c7005a009c006800b00121e1c29c85b30de2418e33c89da8e97091c3a5473988360184006800b00121a6c34e860712f21ce44e688b7201e20c4412816305760f7a39ccdcf0e7141362a289b7135e0ddc07789c1099e271c75f8cb7133e266400e835f0c16183434e8eff0d4a246c481815112ba3bd482685e709162e6c271504d933e00743768eaf07de32f41a14ef58166027a6d7c9af0a8a26dc07789c1099e271c1bb8cb70cda26944cf89990c7a26e4477842520e236bc00080e906be182c30686a509ae41344814daf933e26646d78eff20c62e5a6d7c5e3133e2664483907b1dea36bc83c507b838a119405f8344a0f3241c2f1800d0016002480680bf20ce0d12806c05307e20d142378179201a0c7a838c33d0a8a09741dd8009001a002c48b897f11de106c267866d134a018402f8029004e41c406c813920e70774755c1a31d5541c6477841b135e03bc4e084cf0a8a26dc1bb835f04622734305869b116e206c46b48ef935e133c4e38545136e0ddc33689a5067a017c014802706ba036483688ef04ba0eec09c906f837207740d3905983464162836c3f1038a11a2477c545136e178c006800b0012419c07789c1135e15144db8377099e271c1ae80e906b632dc336899f13320d1423382651b4e02fc485891111fe23bc0228f0c922f003400580091fc103be2a289b7135e03bc4d9841d07c632b40dc906e81df26bc006800b001219b44d290710c6a15144db84cf138e245c07c9073137a01f419e806100be41b40d681af0346058c4bc866901de10a44ef88b70832018400583d7057641de40a88d681df19b44d290710c6a1514267891701f241cc4de89af136e0ddc4e38ec9067a00a401381390776097475f86331372064c302835d01de0d6a836c545136e26bc1bb866d134a133c48b80f920e626f4006800b001241c431a89c71d7e18cc4dc81930c0a0cf4014802720ee106c0da8453034e0d741ad89df02720eec447825d12f2197c3338ec901df41b41f780eea0ef0cf42a2806100be3aaa838c5450cda2694267891701f2017c014802720e141d65c18730a0b315144db89af06ee0034005800908d232b41f09058a0e7017c01480270c5241c609d8fa50c39245e48b9048a0c31e043a24eab88320f6248bc009001a002c83086d312f21b6c041805f1c9e225c4bf8bd9122d257e15a83de922f224c4e849159e860112287c8f709cb24ac10440ef933e266400e80ef122a245c7578bc111de257c2dd8eab094a127c022828d0a1e08d42ca84e4a0df181426789c70cda26944d78545136e0ddc4cf8029004e00741ae80d9027618a44de8343068a11a4233906d058a02640df8eaf122a03ba836c4cf138e15144db89af06ee11a40df84670c0a19b44d2833d0052009c06c813b027218d43198629077626e44de825d1d9203bc48a834306b6243416281e517c20822830c545099e017c0ee8605138e19b44d289af136e0ddc19e899f00c20034005801d0012276c20c83f320c241b43198629137226f433c8ec911460d0c75f835d08d20b340df85e701de12945e08914a0db15144db866d134a26bc1bb8029004e352c09d506b86ee0d72267c06100be0cf42a28419208e277c004800d0016133c4f986c90cda2694836906120d5403e417900ea0c315144db89af00c200340058009083610744bf83d720c222da836c62f0052009c0e880f9027541ae004800d0016133c4f98545136e276c33689a50c5e26bc1bb888912f2352c624506985fe1eda826c93304753f6e184845c899f3f6c267504380be003400580090d9a1b3c3618e4f010625e44498897138a25fc5ecc2b517b1400e3618e4e9de30aec1ee44cfa08626f44d786e90cda26942a289b706ee0034005800913ca400c32089b9208e277c8268ebf196e3bc42128da708da072c490892311da133a65bc377196d3bc62a2800d001600244f2866d134a400c320904713be41344dc833d133e)))) (q (q (ReplayFast.packedGroup 6 0x15bc2ba86f091df0034005800911de27944d788830a8a26dc232873908d2099423382c91d8e265c822906713822624187902d137a36a473f876d01de266400e88ed121e00c405e85eb0e22128c135822911c139fe23289af110615144db899f1332007407181bb19f60d843068595045223fc73f8edea0cf13642a289b7001a002c00486330c56264c0e389c6a08b11944d7800d0016002426c888306ba036c07489a50c6627ca6d4c88308ca151480d89b684cb0034004800b1d8e265c4418545136e119439c8467061a39744e99045044e099482b8da91311415e013802b0f2a0a4a763c00d0016002447789e50ed6419c82b8cd91d8d415e006800b001223bc4f2873920ce1dac4418545136e119423382c50e293b1e4418545136e1194006800b001223bc4f2873908ce419c82282eb0ed611a472e899f003a415c0ba8bc1127e40b418f89bd04be3b1a833c88308ca26bc1ad899f20ae15d400e88830a8a26dc232800d0016002447789e50e72119c164846902ea2f044b4893f0ed63974175902d063e26f413184a90a2a1444377905f8b1e171a82bc00d001600245f0902d13dd41164d7888308ca0d6a816c0ef1fe321bc4d547398012002c00689db113a1ce27f5c1c71a1233c637c85910b891ce62a289b70012002c00680ef1356276c1fa83f710de26f44d788ef13ca220c72e89d308ca267c4cc801d19e222144438c910bd2179c1ae835b13be27144cb84a30956026440a88f711c21ce411a8ff113e533c6004800b001a03bc4d583e113b621bc4de88ef13ca19e44e38cf1192226e2678c0ef135600a40158009001600341aa8e5d13a626bc47784d90a8a00b4013862b0c82175c4e089930782038c3ca8cf10c19397623289af001a002c00484d9110639744e38feb132e18ac320902c9fd703bc4d59059001a002c00489af09b239744e3846511063fac4f7863b0c4a40b682b89929fd70024005800d13b623bc4f28fcf8f9a324272ec00d001600244ed800d0016002447789e50a8a26dc4d78465110603bc4d5899f13320074437886d137a272c33c87650f9a41447d183f70e2a1c4c2f4835d06b6128c255809920891196006800b001223bc4f280ef135615144db89af133e266400e8425084e276c7e783f707ea118c43689cb08ca006c3b287cd1fd6213472e89c688cb03bc4d58fcf07c221bc4de8009001a002c4d78545136e10744bf842913be106c1eb846513b6018481689c70cf21bcc34d88b71046205415d502d8a8a26dc4d78429117e277a7e7c00d001600244ed8e591f9e274c2a289b7135e10a44ef841b01de26ac40a88b7117e40b482cc86d139540b6004800d001603bc4d5902d20a721bc4f7502d938e15144db89af0852277c7e789d3102a00340058009083a25fc4ed841b0cf2228c75588890f7e0f644bc865b0f693f3e006800b001215144db89af01de26ac20e897f13b610a44ef841b10de21b44de89cb1cb23ec67d88fcf20a1400e415882d205a020a7ffc99301c60d82755c3e1001a002c00488a320a2221c44487bf13a627144bc8815116e1b6436b808317b20ad432d87b889b33aac004800d001626bc2a289b709b210a44ef841b01de26ac43489db11ae3ffc45b88151cb13ffe006800b001203bc4d58eab138e21bc4de89db0cf215144db89af09b210a44ef805f0052009c34d8fa51a122694444813b12f21b4c70b4eab8a8a26dc4d784d90852277c004800d001610744bf841b01de26ac75589e5117e276c00d886f10da26f44e587cd0eca3fac4438fb113893fae004800d001626bc2a289b7083a25fc21489df0836017c1f0846307b221243fa9003116d3ec6006800b0012410c82888b70cce19cc415882d12f240bc0414eab935e151482989b689b31364441c0ef135615144db89af0706220a740c99f1332007439a87330b2e2e5c5e084ab0e26331e2ba85e691df03bc43489aa910721a44eb44d9935e0d7406c80ef135615144db805f0052009c006800b001221bc43689db137a272c26c89c70cf23e8c39c89f30c3a1a6c7d28d091ffd1ce60778545136e26bc4cf801d01c603a480d85e70bd219b62558e810179136607789ab10da272c43789bd0012002c00689db135e0d7406c835b0a8a26dc4cf89990052007401584d908d211b41f083f707ea09941aa888912f231244e080e301d226941d989890452097c7db871689b303640148027001a002c00481b90276264c071811113e6133c6248978899f19cc2f440ef81de26bc2a289b709b2277c214873881df03bc4418545136e26bc26c89df0852133c33689a506ee017c014802706ba036409c81b920b20772077c0ef1382133c4e384d913be1a9c2a289b7135e10a41bb833d1d5621f41dd88ad06b61fd430488ef099a1cbc66389cd05121d1a755c4d913be15144db89af085236be1bb8c38910715144db89af09b2277c2148377187236bc0d3866d134a009c01481b1027201f42a289b7099e03bc4e089af09b2277c21489c70d4e0ddc0308883066a0a24456835b0c121fd439784cd0e8e2732441cdaf034e19b44d28027005206c409d8883027136be2a284cf01de136433689a500be00a4013800903ba043422e813b02720bec1828883998e220c477c9b90a8a26dc4d784d913be10a407784cf11dd331e07789c1099e271c26c89df0d4e) (q (ReplayFast.packedGroup 6 0x3eb46cf4d33801a002c00489e504ca272c3a98729004e00ac31e862913721e644e084d71a660a527e1c63b208123c6077836d01b203ec6ac89c08b8f002c004800d0b8e275c82389df1f86002c004800d06ea21a44ca8389134e23c44d750038cf2179a7bbc55b102e1ed24d7c8b920591ce6013802b052a089c13289cb01de0034005800900363f4c62a873891e309944e5800d0012002c47889910f261e5c00d89b9199a276a478c0ef004e00ac3c28f768b8f09944e5837501de018402f8029001a002c004802b0b8e271c47889b7071a26ac1aa89db082a19e444289df089e3aaa478c5c7138e23c44d2837501de26bc7d680ef1f520034005800913b63fee4438889111622144e2897912fe277c1eb8fc1970240f26b9c36d01dd26be006800b0012276c1f08265139619e445188850f9a277c46089d291e30dd4014800d0016002401583970722344c4f645c790e6178c1ba8265139603bc0308029004e0034005800900563f044e9900313221d4c2e389ed135e264c1cc8391134e26ac1998fe706aa0a3c3ca89db0806089c12289b9110e0ae43998d731921171e13289cb0ea6274c374837500520034005800900560e341ca83971356269c4d2835513b60f847fd87951372324425487d7201e1cc428685110b26171c02288f112d5403e077800d0016002426684d713e603ec317861e9ff703bc0168027001a002c004802b05320a541868329044e1cd42668fe906da03ec07b89c10106135c2e78ffa9fd303bc014802708360da47f4846aa0070dd407780270056232c4db8395134e1e0412482949f830dd40778029001a002c004802b107a3f044e69003201e367c4c4838f1a25403e41e907b200539fe077836f0e9a036426684f91cfd400e1ba80ef00c2009c01589b7072a269c7efc2491b3e419c1474fc184ca272c1ba80ef00c2017c014800d001600240158fc1136e0e344d5835513b60f8420a8887110a27144ef844f1f613f0643985e306ea00a4006800b001200ac4d789930722344e4d5835513b6100c7dd49af81de009c6898f6f0c8226ba132c00d001600244ed82651f653efe32e89a18b5e1ed2132c00b001a00244ed8fc113da09947df886b137a21b44ca80ef1342221c44589c512fe3f7c80180831b1a32544c950038012003400589db110e27147df8b8120553f7e41682ff20713f061328fbf001a002c00489db10da018402f84610832411c4ef8887111627144bf888907b20f5c4bc816305fe020c5c0c82b0dae22da4d0c2651f7e21ac4de8009001600344ed80ef005a018c01586670cf219cc4e389790d8622dc4d0865f0cba0c1c2d481ab0ac240c41b688250e4e09fc12a42658012002c00689db1f663efc077836b06ea0dcc006800b0012276c43589bd10da265413280fb132602e426789790da63f04461905b136d26867df88b71342018402f800d00c6197c32e8b810b52400c2b04fc19f7e22dc006800b0012276c435805f00c61a64445897f110e400c4e24265801a002c004886513ca099400d8fbf01de0dac7e0899106e6036401680271382183430584cd09ae1a6c4cb88b70fea3f7c08383a502620ea44db8537131216cc7c84fdf801a002c004886b137a276c436899501de03dc0d589930172325426786671fbd3f067df80ef06e60364006800b0012276c80789c10c1a13347e0874ca01f3efc07783730206403c3a68617116d3efe20d800d0016002443289e513b6099400d886d132a3efc83d89b7071a0fcc8408e9713114206030906701de009c0158fd306c60a4a833c2fb06713efe20d800d001600240778fbf13da3eb622284391f593efe006800b001221944f289db04ca006c43589bd10da26541c683f308ce11a418d81b9134e1dec3c7899113723efc4f9906720b6264a833c0ef0052009c07d90669f7f0034005800910ca2794132801b13b621b44ca83f3071a119c18d89a708d206e40778029004e135c30680d91f7e2694833c3a902713efe43589bd001a002c004886513ca21b44ca838d20b6276a132d0671382003400580091f7e2644015802d04ca1c9c3c589b9191a1a6c4ed80ef110a222c4ef897f20ff113c83ec851116d41ee006800b0012276c07784450872387a83cc3a520e703ec629506f81f618bc62450678012002c00689db01de2224443888b110a25e44e2897f13be1b4c40a9059889e22da132c009001600341324fbf801a002c00489db005a00ac3ba87270fbe3efa82bc45508ae020a82ac373074a041a822c1c720a940b645e8fd29fff03bc2278fba9d8f20944ef4e7f8c1a270272ec22706e536a612a837299b70cf44db800d001600244c4887301de089c6d4841b19b536a6077836b06e603ec1e14cdb889e26cc1f18cdb194d355e1b68c53088a3eb24d7c9b90052009c4e086490c8a135c0eb88ef9aae1832441cca9051d1ce622289de8a8b24c411c446585e2119226cc1e506851196175846684cb1f7c23240ef81de26ac132905888cb3efc4ed4265801a002c0048e5d13a611944d7888301de26ac2a289b7004e00ac39c846708d20c34763899720ce2704132879520ae0a6411383b31ffd09962a289b711061194006800b0012136439c84691d8e265c83389c1208a119c13282c9133e266400e8989205a0c3c4de8da91cfe269432089c7037e23bc48188f70d4a) (ReplayFast.packedGroup 6 0x9944e58c9104ca272c477c00d001600243e689da8e1309944e5800d0016002447789bd1f862794478801b0e1226e47e789da8e1326dc006800b00123f0c4f28d7311e23f4c4c480ef1d56277c6bb89c10e1213343068c2301b227341b684ef1fd11c26006800b0012006c18d826513961d94016802700c614e429d85b3109a3e443df87c10fea27147a887090bb93d460778061001602042d0859d116e1ee422782b89aef0034005800900360c6c016802700c63ec429c853b0b6618ac3198f91138e17744c987f51ea216846bb4fb184ca272c077800d0016002426684ed09e23fa44c8836b044e363a755c9b7001a002c0048fc313ca35cc478801b1fa6262413289cb1f62133475589f51fe627ca7d8c02d004e14e42d98f910fea1fec3a189cc9d570034005800911e2006c13289cb01de13344fa860d139a0364277836d1fca403a6dfc5b30a7123c66df89b3136e002c004800d1fbe26541f18265139623bc4de85c701de23c44cb8eab201e0db41b58a0f068a269c05c82451f622692807c9b3136e002c004800d1fbe26541f18d731f86279413289cb0b8e009c015841b1eda269c14c830d08cd3fa682b80ee9fbf018402f8029005610541aa4eab9ae6003400580091f86279401680270b9a14e426684ed09de270461189909b7f35cc0168029004e0034005800900563aac1aa89951b7e27cc4788997206e271c7ef8fe50b9a13b429c4fdf91de26f44db85c701de3f7c1b64fe581de1134225808291e335cc006800b00123f0c4f288ef137a26dc13289cb01de009c015876b0952327c4d3829504920a644c8830d180e17ac05c8341134a3fa44784dbf9d56002c004800d005600a41aa89951ae63f0c4f28265139623bc4de80ef004e36fc4dc876b193e269c14a82491322135c6114dbf91de003400580091f8627946b980ef1b7e13343068c2301b227341b6836f04a213bc22680829b7f1814077802d0052009c29c853b0bae17343238dbf138e04e406c80f71fca370c041869b13be208c22588b6984709944e580ef0c1a363c06c8c229fbf03bc006800b0012036407d904513253aae006800b0012276c7558fb29f971f1c4e84eab8012002c00689db04ca272c47789bd01de113c45f89c70cf23aaa7d8c0f7010535ce006800b00123f0c4f2802b005235cc4d5835507c209944e589db110e271402f8061082a23bc4de80ef1f96265c444888512f2277c227836b1f62274c3ca877f102a095445b8e210cb62f627e5c265139612a46488ed59136179a6b9c5c7001a002c004874f04ca272c47789bd136e266400e8d7313a63b544d387950f0226e44c884a90e26301c16681fd0bd602cc05c80bb1f9615bc2ba849f0a2a236447480449f97267c4cc801d178223cc47588d9008a13442884ed58e9e09944e5800d001600241018c9f132e1dfc4c88efd095639fe25182651396080c4cf8999003a0d1c6be80b91da9327e1328c9f139535ce2e3800d001600247e1874f04ca272c4db80ef107a35cc4c4879b04060c6c7ae8a0f04d227144bf822706d611342258083104e39fa6b9c83d0b8e003400580091f861d3c47789bd04ca03bc7e589910f323f7c6b9836b1fff09944e580ef0012089c122873318aa1fd44ef88b70d3606cc7f280830db638727efc00d0012002c41e8fcb132209944e589b701de018401480270056106c833828f044e0da462a89df089e26cc1f18c8708d226940dc82e89f9703bc030802700563f7a7e1c00d001600244ed8fcb001600240068265139623bc4de86e91ffe26947e18643137212a480189da9fff002c004800d10d2265447789bd1efe276a7e3c1bf17853f0e02f8029004e3f1a477c867001600240068fc311de402482e48ef9f860034004800b13ca23bc4ed900f1ffe3eca807c00d001600241328887138a03bc44289df06da0dac70e8227116e22fc3fa882517061ccc4c84fc3801a002400589e511de264c4378995136e271c0e38fc313b6171c07783f308d2106c1b64fc3938e0034004800b11de264c4378995136e3f0c20d89db07e637a27fdc44f12fd3f0e0778009001a002c43788ef1a6627cc08189db1f77002c004800d00c2017c20c8ffa9a67002c004800d00c2017c3028107036206ac4ed841907b23eea477c2651396002c004800d10de26544db85c701de00a401388ef139a34cc31d8dbf0272276c1f9900f1b3e3f0a807c2651396171c0778027001a002c004802b08360da4233830d051e3f0e50589889f5b1a743054dbf81de017c09581dd034e0db2699c00b0012003402f8029004e34ca477c00b0012003402f8029004e23bc699c143027e40140d2900903b923be13289cb0052009c31d863d0c5226e44e084d71b1e089c47780ef00be04ac0ee81a706e1171e006800b0012171c4f7886713ca21bc4ca8d33071a26da699c00d001600242e389ef10ce27941ba886f132a0e444d2838f134e09944e5802700563eb44c887531a660a3c11387351b7e18f431489b909ae27026dfc2651396003400580090b8e27bc43389e51f5a26443a9837510de26541c789a7004e00ac1c889a51a660a3c1138735099a3f0c4e380ef005a00a40a18ef3200a06e44e0866709ae1be46df89969a6700a40138333090a34cc0a14fad86ea003400580090b8e27bc43389e510de26541c789a701de))) (q (q (ReplayFast.packedGroup 6 0x18c1ce89950226271c1d4899304ca272c1d589e513b60fcc6f4841b138234cc26b8e5d1b1d044e13289cb001a002c00480ef0052018c1d589e50ea60e744ca83a91326097404189b70b8e0d5c4cf8999003a044c82e9005138218dc4dc84d71b1e1cc417989db07e63dd426c8239126224d41468f79182e32340cf806e8227003400580092011018e1b289c1001a002c0048989010626dc13289cb005a009c03189c704ce178c31c81131326191c0e389a7132e15a43048dd10ded15a60068009001609944e5898906ca2704133863913ca044c4c989a7132e178c0318647138e1ca401680270d3a15a426685370a7621743cd463984ce00340058009131200a42e380ef07420eb44ca87091325099e006800b001227bc4338009001a002c4f78989010626dc01485c704ca272c07789db04ce0e7c7e68994861f0fcc1a1426791e200a2131c8dd086d018e006800b0012018c803426181c21acc305411384ca272c006800b001226243ab8083136e00a42e3811301dd018e13289cb001a002c00489890eae020c4db80290b8e03bc31c89bd00c6044e1d6839f13ca26547f7820311dd018e1b289c104ca272c32786e9001a002c00489890eae020c4db80290b8e03bc4c989af0742279460b856904c21ccc13180e10e72018c0fb826b04d2044c13385e90d06276a131c2651396171c04189b7001a002c00489890eae00a407789af07422794374864f1326098418a836513821ccc3fa8569182e182c131830f03823a0439cc80b0ffe3c044ef4315862a0804134430f86ca270413289cb001a002c00489890eae020c4db85c7133e266400e8117023602dc056826708da09a417a81f71f39099e13289cb133e266400e8315061e099c774871684c71a6c077800d001600240dd86b70342277c23488b70e723fea130c56906ca270413289cb001a002c00489890eae305c04189b70b8e08bc11580630c1609840dd81a10236098c2364261845e08ac031826513961d5c4cf8999003a2e5c7ce892f015a17a42f589b3022e12ac13081c10d0e3ccc38a4063933e266400e80628ad30d944e0826513960034005800913121d5c60b899f133200743068d8f0e62038406e822f1d3a2e5c251848f12521c4c2b487a70a9126ce13289cb0bd6128c3ab899f1332007408c811d01c203740e08e9d04d609b4100830f1d0126be00680090016264c4c485c70e1226524d3c75709ae12a478f46398d12401431c863b11e321bc1e1436586ca4122477cefd193e15cc73f473d801a002c004867920a51c2605c82651ad6272a1b2d03f06ca03bc006800b00122624394844f0da61c2445b87f51fc6006c04189b704ca272c006800b0012276c3e68d9c86cb26cc44889df0b8e020c4db89b30e7200340058009005203bc4c4903f0e7a26ac1cf899304ca272c43789bd0eae1ca402f86d306ca23bc4e3862b1372010c772810302ce1c0c32f48ef801a002c0048989038e280c234831b0836274c3848fe3116d1cf64d982651396020c50789b686cb03bc36986190c3a13341b28dcf0e611ce6006800b00120f9c4ed470981de002c03e81031b5114260818372810709944e5800d0016002401480ef074e27941cd8995074626247f7904713be09944e5800d001600244ed88c11f79018e07080dd1f3900a638480ef001a002c0048029208e277c222836d06d6142445e89e50e7a089c077844504ca272c0168027001a002c03180091182230c041899104aa363c04084cd0e71020e79689c701de00b4013806304a2020c45b8741105e1ce62ee853881070364006800b001206cc309873901051cf638480ef208e277c222800d0016002428488bd06da03641b582651182230c3cd89c704a21cf445b81b301063e0c39cc6d713823eb44bc4509a08e277c014850913ae1e5c4d74509801a0024005870901de411c4ef84451b3e2644014873900360dac284836c8e731e547f3450984ca272c3a98ffe8057142412a402984ca272c006800b001226e401489bd0952179c0159063138d00ae01489bd04ca272c4dc800d0016002401589e50e12276c64887cd1196274a284c30720d100a6014802b0e1214240058009001a099407789db111625fc21c836b111222144bc89df0da623ba284c70901de142406c8d568a131c2428488f1138e03bc7d4800d0016002401589c10052411c4ef844506d63eb439c897891e318ec7b7473993721ce4077869b0dae366c041825113991ce6077844504ca23ba284c00d00160024015802904ca1c2407785090e7238741b489db1f6623be45b88c10e7a1e6239cc7091aae03ba284c0ef00120dac1b78443020d00a601489d700570024005800d1f6a1c22014c9b90e1209944e580ef004e0034005800900561dac01489a7052a09141248fe7044e264400d8c551b1e1ce44ef84d70e660db44f987f50206020c36d88b680531c24014800d001600240158d13137223bc2e3826513961dac384820311e21c5413289cb0406003400580090f7e14244e887c713b51426004800d001609944e589b9095227bc3b580ef1846264483d836b044e363c284826a984726e4077800d10263ac43a2822704d209ac18680431b3226943148ef291e3099468289ca91df09944e5800d0016002400d88ef001a002c004826513961dac00d88f113de21bc690899491e3) (ReplayFast.packedGroup 6 0xeec52a8f6f10e618141ab8ee9183a11841dd8d2f14b20254048807300e201d4796870d0d86222451e4f6f90de2954520805900ba28d434c8f518c0a0244047807300e201d433c85e9015204ec06c810d0c163eb4052869b0cbe28f2799c6670bd13cb6394886d17f9307630283571dd20dd4039807100ea0ecc1da8c43145a307478fc3f314a93c0661c8744983b024c048808f11ba0d140f880a90526307409d4ef387e60d12774c091011e01c47634ee5899a3ac2769c093011e09241d482969d9b21ac51a4ec782860504050810c9d7b197451e4eb98a7a3e6429f4db5812602446da4eab8fca12e43da85ad092d3a0621c8e8102fe2e92740c86d00ca10e41cd835506d60f5c1ec81ed02fa087c13884869a671dec69941f786be03a4071835b033a1ccc26b88031f3a23fc0fb88e91da539fe45486b88fb7221c33c85e71d9202ec3ed88a29cbf0adc3dd4e4f8812102c0354e4d91ce26325eac7ad05c22f544d94e4588a220b445b4c858f823212721c6d502c2197a71cc8851599388e2c4818f00d537460be81689b731e046d4c2470e8933663eb8cd89b3313ac3a44d7792820c726b9ca250022003c00989e89aaf2bf45728d89159534ce3c087f29a27154c3dd4025804a008c38c4c9f8e8a327c3a14cdb89d600fa64fc4eb049e00fa4c1c38d07e61c24764888706863b5475f87db859a18e42b9805713061f6a643cfab0cbd264e50e80110026003c4c94c2386ee0d6a39cc5bf0cee1ce25edc1c50cf61bca5e9c18b01a12ede53a8aa7152a2a644fd8a9694072f7c59749df86322f0a133c20504cd275e2458608801300247c246cb80121b2a4e9c0091ee127460048f9e939b002475e49cb801239124e3c0091cbd01e600480789383002471149bd8012390a34bc0090d2d01de00480768077002401d407b801201ea01ec009007926e60048e38807f002401f49b780122f6a3f4c0090fd126ce0048db8925b0024496406b801201aa4d7c00917a526ae0c7818307b5269e7dc85e8934b161c262499f8c7a04ea4ccc5790abd25e616d833891e30c3414948ef85a60ae246ec37d06851e9e3538cfa8e7b1adc21688ac8e731a9c378470987e6228a31cc4ab09462eda2e3c009007a00fc3a787531322204c3a343a180c6018413283a08ad318342ca860a80c31c544fb806087433a745cb826905922f02132c22f1d9a1cca077c0e10c16066408b4063840201860fb8bb880bf0e446434029874610e46cf402783fa0d1a00ec3a306e100360718116801720a48004009801200340058fd9001200340058265139603bc014801d134a0e7c4ca83a91312080c1d289b7075a27943b68ca712fe009c4e6806100be113c03189d3103622dc4ed84191f16313c72781af07423f2c38a43a181de113c7e04063801200340058265139603bc014801d134a0e7c4ca83a91312080c1d289b7075a27942e3876d194e25fc2278027139a0c6c7ae8269138a089c66d88250e9a0dcc4e088b7099a036434d860e803b0034005800913b618e444f873900c626ac31c886f137a0024005800d13b600a4077839b136e0fdc2b483a113ca09944e5839d13121db44cf8999003a1c5438985e903ee12ac25180ad177118e6004800b001a276c2b485c7005203bc03189ab0742279413289cb073a26243b6839b136e009c4e6899f003a221c4e286390f4e3e3c501873d0f9a1f5c3888709178226e44b480431d72417c288473d8e7a22147634709804e2734077802900c626ac1ce839b04ca272c03087bf0f9a274c409877f1fba1c223d3c00d001600244ed802901de018c4d5839b136e0e744c48887138a009c4e6831b13a6204c39c873d81de0034005800911462214445873d13be25fc4e3844f208622da39cc00d001600244ed8265139618e43888ed513de018c7f84639804e2734006800b0012276c01480ef00c626ac2e383a113ca09944e5839d13121db444389c50e2a1efc3e689d3102618e418687170e1226e425490528e1300a4077806313560e6c4db8027139a1dfc43185b30bae271c0e3873d0df118e613289cb0eda003400580091c9a09a44cb822718dd15a6006800b001200a4077806313560e844f2826513960e744c4876d0402276c3ec871484cf0fe41a141138356041a031c0630012003400589db001a002c0048887138a018402f833d08c21064077800d0016002444288891116277c4bc897f089e313c7c58b8102c640f2041c78118a1018e004800d001609944e580ef0052171c4f683a31312080c1a1800d001600244f689db001a002c004802901de0e9c4f2826513960e8c4c4876d0406227438a40278012003400580ef0052018c1ce8995010626dc1d48993004e26f42e3905b206900b626b8d68804f0024006800b200e044c4e3800d00160024077802900c60e744ca83a91326020c4db89db07e637a420d82670ad22704699800d0012002c01480ef00c60ea44c98083136e071c13289cb075627943a9802d004e0dcc113827f1b1e1ccc26687f50a7216cc37b869b0d4e22dc4ef4569936e002c004800d132a271c4ed83f31bd2106c0778fbb0c4e040c36a861c84cf020c4db800b00120034077802900c60e744ca8113138e0ea44c989db07e637a420d872904ce3eec03f81030daa0d9627e862284cf26e404189b70016002400680ef0052)) (q (ReplayFast.packedGroup 6 0x31bc52780e3147213c468c87490e9a29443a787870fea209450f8a4d0f82347c6a74e579a5e296481c8e56a07b1334278860d147140e61c08387206f1bec5164e57844e395a81ac7c11091395e6978a5906ba106c72b8c9ca063080c6a24e57904a22dc3a6869b099a13c472b8a3898df206c6374c1981b2038c60c8a38a05b11cc516502b812602441d18439090d403e124836e9a6b024c048808f0282050c06c8daf1a6a0d72350c46b148201cc03880750d361a8451e8fff9ffe197a804c5750ade1be2802cd05143d05ee0bd8bc09f9f1d3c3b68fce9c3338641114fff8aba35927fdc55d19393fa63e68a4f0efa359a7f3c7d111e53f7e16587149f1f10a45ef4ee987c20f9c6f98a289c33024c047829903d20a5a6b2c07100b2359400a82b702cd3596039805b12da059415c4cf5892a13f264cc6290c39324e4348a2288d729542358cf498c7324c64c446b9a620244631809508d628d46b28a310c6e1c3434d8ee9175622fc527809118c602542358a351aca28c431b870d0d8622bc047807500ba14dc70c84990982157c5228a1b19962932796c17508d136be0548345019e288a6b2cd6514aa22fc69b4d659fd211845278d6514b222ec6d78a509dd311ac51a8a390c4a3f7a6d7ca550ee23fa42358a350dd202140398071133a01d4437886b188629141c683f320a2099c4448cd9068a05e44b74d6588d628d44528867119d318e2358a350d123592235ca5508d634da450c6810dff12942f345ed893217b2324c091011e01640a1814101420352235c649021e295404a8091117e230c45d8a4f145a29447f386ff0cce1a0c33986811f1e1c343208a310ee2318c52488a10c1618342b484cd1b5e06840cc846b0636287c7ab8227049228941c1836088d73cb4235846d200a22da6d7c8a514aa1ba477486b91e5a25cc45b841b1ff522866318a4914aa19247f388bb14a222fc52780910dfe199c04a8f8f0e1a190451886730d021a0c4618a2d114a043c3748085133a22843fa8d4d116e106c6d78ee91ff625cc35c8609099a1d0c7ff88e5124a072c235846d200b0f9c1c18a29089e28927ffc3f50faa32442338a45072a1dec50f4ffb94aa1ba4042899d123e23cc0e583f508d53ba64f08085133a277e18989de9b5f03ac512844f1a7922866318a4914aa19247f388bb14a222fc52780910dfe199c04a8f8f0e1a190451887710ce61a0434188c3145a229408786e9010a26746b888f311ee23944b988ed124a36bc30484cd09a63ba4075819d032a2894450831b143e09247abcd5d0e99228642488a108d53ba652a86e913c202140e588ff06263cb442488b71142106c2354daf8ee2067c30386b90b6e144c7c880449ae31f5418c884898c729543248fe71176294445f8a4f01221bfc33380951f1e1c343208a310ee219cc45286e909ae3234306819f0e6227840428d4d0ffe3baa37fc6491fce22ec52888c3145a22fc5278a550bce126437f8c631a362922631cdaf144a0d9c50f8ed30f0e1dec6b88a3086cf36bc5128091011e1dcc18d85e9015204ec0a18f2d01b20d9c631860c9b5f1814048808f00e601c41ab8c1d1dd217a405488870276293406c810d104a183400a84cd0e9a09fc12946ff8c923f9c2f388bb14a2230c51688bf149e043c52a86e9010a267437f86411462221c25284a9149a29142f4888b1eae28a45248825116e106c2278a250706406c6d78a1f0636119c23683f307ea23dc472890f124a02f40e581991ded36be039807100ea1dec43687451b5e310a7f3ca390c5e3f7a7abc64909323d5c68d8fdf812a024451c88db0d921c3268dc091011e346c2f4860d0152036409d4f579176294445f8a4f0eb219244f08091011e02144ce862f0c8228e451884d70936182430685e901b2067c04c80a90272305c39a8e9d1736287c1d48a249dd7239c4bd86b89cff0e8c6cf4d4d8b323baa324c07100e601d452a8d4d0ce628f434086830cce3f7c50e86050bc61ba404a8091010a2674442888b110e226c52c8a29149a22fc36188c31176293c3868a2d14a219241cb85051fce22dc3fa882514921d6460b8849108e0c647ab4d4d9fbe287452a86e913c20214039807100ea353451e88851116221c52c8a29149a22fc36188c3117628b4528839720b6288c2f384991fce3fec51280e319f63dec5f18569034224264848e7e9ff729445278095011e22dc3fa882514921d643998731044e133426b836b14620e7429c8ff390da1e6a7f3c41b089e2f8c5124fdf94aa3f7c67accf514a13f7e7f38fdf14893fa67f48a2c9fbf236c51c8a55012a0244039807100ea22244428a3d14b21afc45f870d149e18ac3e68fde9fcf287452a807300e201d47f3888514b2230c516886d20b6310a7f8c3f300bd3fa652a88c31a6d3f9e50e83911fcb21b45114fe38b2216644234fdf992228c27eec55d0cb93f66023811c9fa70c6c2374fcf98a2287a7e5c2031885353e3b28d4e9f87037c0de811a9f83025c4b64fbb8592119a7dcc37304fe0db27dac16507b93ece3e387149f630fb41a24fab87f60d0a7d4c8c114593d567aa85c49f3f25a42e24f8f80e601c403a86790ce629043618a3c9d7b1a6c34e8ebc990b1d9c6424f8582ca198a7b8c81514993dbe6fc82529e5b1fd441288490f86293260ec8730c0a0d5c7748c1d08c2) (ReplayFast.packedGroup 6 0x1ff447f817b037a12b408d848b01be2e6611c873492731f342358a410ea202144ce8cd90b8233845e08847127e1da63ff831c8df7010c524875108d629043998c91108e21242dc82eb02f509ae0218a490ea211ac5208731099a1ccc51a8873021e0254047871519221c4c4238849199228c424c84a30b720b1412f82070a6e249c32389590c0a13820bdc043149211ac52080b9004e2784042899d1c061c541028edd1dc223ac0de8fd881b713342358a4100e601c403a8a390a06182424a8ebc808729542358a41008628c40bd8787143e1dfc527874f01b628d44f08085133a19e43e690030956128c38a8f810bd202dc031417b84d6036c0218a311a5e2964087870f1aba05ea288c019099109ae64980db146a08a62358a41192a19e452a417b88d60254047805d0e8631342758647099214fa06dc043146201cc038807510ce29441148a4d01b61da41248a1f0eda21bc62182031a5e296404a80931eba1c5452787bf10361dfc43140db808628c406d8d2f14b2289481c817a8453219c52880431462036c6978a5900e601c403a882510de310c1c88229093209ac0bd8a2484d7010c51887691f9e0924802422990ce294403a807300e221bc621839108d629546978a59104a010c51880db012a023c11484cd09e228e40bd8a250ed21cfc124853f143e17e450b826b14521b8482c426b8e8a1c3c3948bfd0492327c50f8a1714522f9c0b2869b1a76029a114ca551a5e296441287431c7e1d3c3c38a4f143e1f34818871482f730641af404381b61c3c3948bfd1a5e296402d805d0a0a05ec1148a4f04d629442888a2d0086287c3c28a550fe633a41c9c07300b601d402e88250f6e1ed43a28743092a090c76c84fb12da157c0b28c4480870e4c0218d028a2334bc52c86fb04d711ac114887311ae327438788730a0a08a413587a1149e29543e6846b148217040bd8d2f14b224e45128847109a0bbc2884939888a39fa288c7a30452293c3e6846b148217040bd80db0e5234bc52c90390a2232041af451188d6290428985971f86323a135c229149e29543e6870f00b601743f9846b148217040bd85050e522ff46978a5900ea211c3fa8743110e3464526422982f611ac5208d2f14b2043c049808f103622e44608a550452287c3c08c511ace1c540f88299077a21bc0e18a34845305ec6978a59117229444608a2d072e295406d804304d6080c5118229047b21bc51a422988d629040e1c67917c105ee6978a590ed61d9c6798a5081b734bc52c8227184a28c406d874f0ece322c3a240db9a5e296411e8a25207211ac5208c251462089c49c874d0e8a13340bd8781143e08a411680430a2614442da849d01b6046c0e38fa881b72784042899d01be036c5cc417b844e34bc52c89390e9a13343a2823d144a40e42358a41184a28c4394870f010a267452785c118c629443d0825d0a1a129c0bd8a4d0f82353c423884d19920b14179823b126224144868bc1127a081c0e1900d063905ee61282271a5e296449c874d0e1e1ca45fe807500ba05ec3df8d198f6a1edc24a84fb0abe1b4c6b2865e82f734bc52c8c25146211ac5208a4f0b82089c49c874d099a08f4512903918c614342548a35094e127438787450f42097439489e1010a2674423884d05e605ec0e18cc9047624c45e0828d058e3dd46a24cc983ca1c52647c9e1010a261a0bdcd2f08d629046128a31047a289452785c118c6089c52c89390e9a133481c884705e61434253817b145a1c3c3a287a10126023c37b869b116e11cc696828e990311ac52089e1010a037c08a86f71fc6261e726881082f7213452c87a30e5211ac5208085133a071c18c86f70df21a6c7f188b71022106c4c3817b08d1318e5278c251272318c7f48a5498c734bc52c82270e8a1e1450f846b148228c42e08d25191d24e66978a59184a28c42358a410fea206c4128a4f149a17043b7c7c1108d08f62358a41184a28c46978a59047a294445e8c81145a287c3b78c630fea206c49c8a4e98c73094518823d14a2320450f80430ede11ac52082270e9a1d14266877d1cfa293a11ec23d00ea01cc0388cc9145a089c6978a59088a0dac1cd8c4304ba318c6128873021e346451484791a5e296422283730e1e1ca45fe807100b201d402e8f8b07b235b44608169020e1e84369865d0e8a3fec6a14d19942e2952664cc25146208f40218d2f14b2318c2358a41044e071c08d80d906e6106c227846914520f9c52a423d943e089c6978a59047a28b44a4c44518f508f603a807300e2287c68c8c431a5e29646318c2514621dac1ab846b1482089c39489e1010a26740e38d1f06e6036408d8cc91cae0bc411e8931126a2414499893d12923c7c0d0843700de0f8c65385990b2a16442378cbd0a1a0c7c79f8bc09e3f1dac2358a41010a267437b8f170a1623dc10287169caf11ac52081c71e3e11a268fc46b1482106c2278ed1145134666978a5918c611ac5208227073a0dac20d844f088a28a45168f0314a9318e1ba8399072e287c51684451b3d30961138d19144a1da63b48a5118c611ac5208d2f14b231bc5278d1f207a03641b9841b089e11145148a2d1da2071c2368a230636309450f4d1f9a5e3d5c52c47699a5e29646378a4f117a32043c18a2d143e1d1418d87690fea209481a8a4c9a33395c6978a59044e))))) (q (q (q (ReplayFast.packedGroup 6 0x2784042899d116e1b4c52a819b1305220e0218a451106322e4328a50910711ac4418873190320f446b4883990229543e18a4d08d62904439883d0a0a010c522886b0e4228d433c8d1511161a6c51488cd10e61d3c049808f087e22dc3fa882514921e7c6448479110532262358093012240ac24383b51ade36ca640cc4514a9318e04a808f0c6614fa622c043148a11ac520808500e601c402c899d00ea017437d8a350d3219e44368c43110a2964384888b1112228c5168a29110e28f41f083f907f610fc2f48a4d07b20f5c46080b91aca293c2ae865d0d361b4c73a8ca0984b221464d4c1d97e614e2511c417090d24e616582c704d11bee6a080438086219c02188691a5e29640218a5508d6290451a8679117a28b437d807300e201d43848c428df7010c6978a5914aa1f34679466d80e6016c1b6836f1162113c76c87b68b8f07ac10f44dba046100211ec4db0e61010e5288043143a11ac039807100ea295411e883d0f9a235c3368c430b8e0ed47f78a1e8b8f01d403980710cda310c235823d107a235c52a87cd0b8e29440218a1d1a5e29643878a41012a024c048808f010a267437d843f090e0f8445187150cce19e433e867f03e2080c1028713146a239450f849912220a6414782271272288c5128cdf0f32036c31e853694470df41af8345013202fa49cc043143a3a543148a251ac634d237dcd3d14a919b6235823d107a235c52a8043143a34bc52c83b11a7a10fc6da423d94a234bc52c8a4f118228b411e8395183a287a11ec043143a288c5278a550cda214449c87c7149a215c3db8e210b8e01cc0388075183a287c444888b047a28f4514877f0aba0adc5248d6512da030c05380f3144a1bec6684c1d94aa293c336879504792ff625481f10bde2e560548354847b295452789391462288c44d823c9447293c52a866d10a234bc52c89390f8e293442b87b71c4223045168a5100e601c402d805900ea310c20c838d07e622244458345147a28a42ae82b71aca25b46278a2507b2106c5ca835c927334bc52c88c1145a29444458a290cda214442b804308d62904042807300e2267403a893918860e341f982670e12221c44486790cfa19fc5268345147a239471087b71222157415b8fc1017d24e66978a59118228b452885c7111628a4336885110ae010c50e8093011e01cc5118a2517fa0e0c5248715127207c450f83b3051e221c12d8a4d18330adc3db4bfd8cda1dfc5fe8a31047b2f8411e4a239a5e29640218a1d089e0e7c45b836d0d36036407d8ca08cdb19b46978a59012a024c3df87c71ee2218a336c5c71a5e29644608a2d00862874039888b14523064512844f0cda287c6908a23073e2ff41b6836b110e228c06c80fb149a3ba451c82551dca1832336c043143a1c3c049808f00b619b41d48e190531306652885c71a5e29644608a2d008628742358a4113c2024c047808500e601c44ce80750706306445187150cce19e433e867f03e21c4c51a84991b5e180c43786290c7a310c51c8a311fde099c0fe849d143e23cc14988d9044e03a41af4c199a5e29644608a2d14a20e0c1ab85c7111628a403983e107e6288c3368a1f1272292440d8745044e34a47b7466d8b8e010c50e8093011e0ecc69682988b8f29440218a1d1a5e2964387846b148202144ce874f0ea61dac3b2876d149228c45278a55143e359c7698cbf1d6223046378a2509e213ac51682431472171c60e80970c7a28d433c88a31f461c242f485e707ee19b25fec46b148219e411e49398462363c37dc4cd04621ccc2cb8d2f14b22784042807300e2267403a888903ee0d7c51e8a3901b2307a1fec24106d509ae1d9863d019e2e220bdc8b10f6d010e6978a5902f6293c021826b117223045288d45145a0e5c1878a5484d72954021817b149e34bc52c846b148202140398071133a01d4433886f14a2310c1c88203040a1fbc13587d71782230449f8a2d038e0fcc234846f05da0c7a135c39108d629045278085133a230451681c70e120fcc33e846908de2f04176893f063d010e0bd8a4f1a5e296452a88b9146a11ac520867902f6293c6978a59010a267452880430fb21f5c4608a2d016e2f044b48be11fd502de05b85e8808711ac520804314921d4c33c817b010a267470287150e26228c25582cb111617a464a80b7178223944b489451fd60ff20bdc46b00b201740bd869904d505ee0218a4914aa1f343a887131bda11ac520883d13c20214039807100ea219c4378a5118860e44701820511ae11843f7893902f63cfc2df85710ffe1ff437c884d037a36c2135ca55008629243a88ded03e21f34049808f00e601c403a8a351c0a28c45fe826b10d221f437d8c430532380c50f426b94aa010c5248751146a2ff464e846b0f9a1c4c2558e050e1e016c41e805d0fe6043c6978a5900e601c403a8a510c8e05ec13588890fea28f43db8a1b0da63ffa5fec46b148229540218a490ea21f347028a310cf21c4c25184ab093237b44f08095011e02144ce8537099a17a44518735015a02dc6648c888df701cc03880750f2e21a47e58a1e82f729540218a490ea20e443f782670f9a1c4c042899d00ae255c0bd86fb0e62122c256417b94aa1f340218a491c0611ac520875107221fbc4ce808504ce2f04475804700ae255c47989051bda07f438989e10ffe) (q (ReplayFast.packedGroup 6 0x29664328b5f16ee1a6c6468b1106da2b2c52c8b710fee224c5fb8b4715221b646228de1189733ec5384c4583ba077c0c2804b027d29664328869155e2d4c57e869b06da2b2c6468b1114a229645208c1d15ca107476889fb14e22a446f0804b03ba061409f4c1d80860ad44d94a5980861a6c0d486d9035e2d1c67d889714e22b9409e89b307b20abc52ac18b083129462d585a10b4e14d450d85870f69293e224845315fa0f8c5724a4d861220da524c6db148b13b430c4a4180860044009800f13b528e62818a358a7614f42bf84c894631efc3da8e12945b06c45ff487d8086115c22a805d0022004c00789b913a621f41b74a2980960a62512c04b052d288e183805b8086016a50fc0430dba3994008800f1ae600f401d8372943b3dfc53547db86821f6a4fbc7cd1c0527861bd8be2906b1f2c7d04833808605fc03546959066020441a46938d26019c34a47db80421f6a4e6ce7b1ce926763b38cb880c7008c0314639804618e24b6c76117e9240601b8f9c91df00d474e454b8a963aaa392c0891e351bee1c48d7c8cdb1d5c4fb46498b5e39022f7c7571e1511ae40f8db8872720943a643678746402a114c2ff1db1044e2d28cf481b707ac4774095814a3df2049c0430022003c00989908123222c569408f80860044007801313d90216638807280eb029408940738086003c0098011136d01c606280a680bb010c625405b8022273202ccb7f1b862cda021c075133a01c4039808513c211ac5208043148a0d9c5188c8f18860164432886b14aa294451a8c4507e619e41c687bf1116221418781f1059a17a405d87db0bce1f4c24c8bc111ee1c9c4a389550e9e1e3c3bc84af143e2924245831b19a21cd42378467045e06fc21b40599a6240dc1c98a2d00b6287c52a846b1482010c522836714621e3c03a807300e2323c62180930122023c62286790f7e016402e8a25012a28741da8299052e07c4113834701522404174409580ea01cc0388c8f1886010c52280b91a2e17bc0f884990e4d017603a807300e2323c621888b1452010c522836714621e3c049808f074640ac14c83e1178d01662358a410cf201d40398071191e310c02e80590bc61a640218a4506ce28c43c780950126023c1ba837d07220a5c5128a1d0492192431980db1839016e03a807300e2323c621838f045229542358a41188a1efc37d8a350cf209740218a4500b608765f9872680b731143df86fb146a323c1b38a310086291404a808f00b601d40f88725043a27fc29c8019193a1edc3368a1d18c6342c281466d80ea01cc0388c8f1a2e310a114cd3114aa010c522836714621e2c527807500e601c46478c43071e1de45248a2d045219b4512823106be0d6c0ce874f13c202144458a588cdb010c522836714621e2c527807300e21de412e8059088a0e9452a866d111629345148479189e0f5c15b825506e635b4083896d02d213a425a8a088453010c522836714621de412e8a2d191e024c048807300b601641148255147232245118a24991328b40218a4506ce28c43c58a4f00ea01cc0388c8f18860e3c3bc8a490e9e27840498091010a016c02c823106be0d6c20d819d090e105c1e28a599bfe2fd251cc043148a0d9c518878b10e611ac4664229808629141b38a310ef21d3c5168a391d9a287403a807300e2323c1148c42947300545248071191e0d9c518846b1482024404780590df628d406a8649191204e431980d9021a28e46e18a59088a0dac1138cdd1d85322664783671462024404780590bc6035432481390c6633fa612c3f311b70ddc1a146a1837e3312336c7c318890d9e52a8c4506ce126476a83938df628d21b3c3670086291452a8c450f7e1c9c0f8886514a201d4039807110da310c1878a2d0726309452743938086291452a886514a201d4039807110da310c2358a4110d628d433c8367188a1efc39381f1061e28b44458a291916236c51c8505107a1f0c68a8a4d0d360e4c350843f0cda0f5c64489fe8cdb010c5228c450f7e1c9c0f883e108f2017c46e8a1d144a03ec336430f871a0c3a350c07300ea296441d87b70d421ed21c9ca55188a1f0c52687bf1916236c1b38505192e0e4c69b4c978086291452a886d188a1f0c52683670f7e1c9c4ff8d0b0f6d322e235860506ce14140218a4510ca21ac52a8645188a34bc3df8a590e4e010c5228a5508d629044358a350cf201d4039807110da310c02e80590d32016c64a8a1d0c92222c7a883a514520ea4227841913fe0f5a441c75b1f910d9e0218a451916220c0218a45192e1dec3ba8a1f149e11ac5208a3910e614140218a4500e601c403a886b10da295451a8645188631143e186791a5e293468a8c9514b2209434d8a1d06ce22dc8168648992f220c2828043148a01cc0388075149221b464b8c42944711145118c9b889e0daa64bc8731472010c522846b148221ac52a8a350c8a19e464a8d1b1439323e0218cfc9107010c5228883149e1e243c68a51143e323c1c78fe4991f010c5228c8f1fc9324e07d839f06dd323e4418a4f008629143c48a5108d629044f08085133a323c51286fb146a295433c888b130628a45168439192e03ec1d2836c991f010c5228ecd149e323c51688c11a61323e0218a45149e1e24528874f0eea29243c68a1f04620d6c20d8ffd14b233742358a410bc6) (ReplayFast.packedGroup 6 0x5741ee4e9d855e1eda6dcccdd1b713a0e3ca8a249aab031407a813c99bb22cc2524cb59d0602f25c6cc171ab52ba62dc884693d702c404f44a5894a113c2dec9eb152d12965748aab155e106c5288aad144226a454a88b1094a2a9c5c685bd13d62a5c6bf845308a210fc6218a991da632d44358aa50f9a31043898ecd19ba15c46a1c8f712560d6c698c231046a081a66ec86b19ba221c3448ba9155132d60218a51152e35fc5578871110e2aa44448aa11752156c34689d10f6927ae4458aae8b7b2a545288aad155e16f45c244a5955e12942dec43f1a61129654a88b114a22ab45748aab155e106c51089a911ae2a645c286e911162a5c2298451188616346a18e9d1aaa133427c85a5153e3b4c25285bd13d6239418d892508da29445568e07039603ac30645bda0363b3454e886b146112962de8ec30a1a2a94252886b153927ae53a8a21135227ac65a8aa50ef63c0265ac7cd19693b4e1fa831908cd3b361fb8f2d114532d665a8ebc9d8716f4253850c9d7b23cc80988fe9d3b2a6c2778d5598721d326a1ca51155a1d3c3b8874309de2a6a574c8b1155e350c5578ae918862abc74e8aa51aaa3aae4438aa89aab1f7c3da855b1aa93a765578a510e1e21c4021888715522224550855b17521a444de4e7d99f20dca72bc0ff00ed36d60d880a694a321a45578a51155622e46da4daf87722e2243ec8bb10ee21f2528c83d10d236bc5548aaf10ca222c4428889152e2ac45508a5108a61144621882b1752156c3da8589143529464348aaf11122a844428ab111162a5c5288daf155222dc8148b811cae310a73ac0f100ed29464348aaf1b5e2aa45288e570b5e310c4428ab10db2355272bc82d1b6935960d981b506d929464348aaf1b6a22e443488bb1546359434d8aab14a2345454d4ae988a234c2528c869155e22ec43a88771cae29443698d5494a321944348daf1552294434d8867153e2ba43da8a1b0b06161c5d585349caf21a443a869b1e621d0c5d58a9e9c8318c40894e1984860a52707c0ff02c2029a6dccaaf1b6b22145584db38c5a18626d8c2510e8935964348aaf10ce2a7433c8d649b5f21a44438aae9acb35945514d7d83d240441124d6f808605940ae81630ab615542ae8c4300d626541598d670f6e0c2472482df07ad359e021855d0aaa05740b2806b17aa01e26b2c8691aca22ec5584d6590d222145574d63849a07ba6afc4d70eaa1cc26aec57b0ac135564448aa09a8b1a743784d4388a634c26a0c37719a534f65708adb14f227dc56e4d1b95b6080c53c4a779c1e29da685c377071229da66fc1b108b13226332865d0306059a574c413193a14d424a850290fb219c43288690c32187443a8d0b1916328457485a50226125429f8d1b116e06c402e887d19e60c0417d8c8901ea012c4dc81ef044a01a41708cdf0ac132260218619092a169430e887910ea219c43288691912013404a80150522197c111857b1a77019434c4d3191162a5a68dc6190c3a342c57484950b4a22f452c88691162346c03e81ab106e197c3d9866707be34c44328d37911634d657087cd15b534c64458d2f952e1c245674d1f91162b3a68dccf3105a0c0c2b0806700d215ec20c865f07ae346605281669a17219c52c8cbf10ca21a445e8cdc99ff2a6454a8a5d152e0e0420e8f0299bf22dc3db81b1060233ca66eccdd19fa1f3466f4cfd91122d0a647c767191d33d63aa8751161933ce021800f13a533a618087bc99bf222459e4cdd91122a843848aee943b2c745538a1d169932fe0cd8b190ce62cea644c04313a626e464481048a37146c290858a991321f47894ae98086187443a88bd14b2219c432886919163284332865d035602940c186671bce1a640b3858919122ba429f84ed09d2337c4e94ae9808622f452c886710ca21a4574888716b21ed472f8e450b5a004c4c74ae995d22d945908e05161932260218e131462397c72285ad002626e2574c7cd15d22a9c3848af495d31f345748ccd153a1c245754ae995361c245744a5990ce21945af8b69164a22ec5a988b910ee2ddc3a88a5919122c4425485c1192e2cdc30c84cd0a19322643388bb11722da452c8b5310ea21dc45e8afd16ee32245a38ca110ca322c5af88690a6a14fc65f85a5092a140c30e8cf30cbe06ac0528a41007233a4033806902ce106466e4ce9835629040528561105a22dc67484510fe601940b34cf390ee187445e8afd11722d4c4348aaf10ce21942bd86990ac201943f98ce9116220b43d989ab14822b9408180f907c62b2c538841d1bd133a645b87b703620c045204cbf95fa2abc592865d0cce32fa66fc03919bb1144662c2b107ad32fe5b480410ea2294c50a8c950bd2179c7648a71017618e40258a9106360e241374ca1993a199432e8183193f160434c4c9d8b3a15dc2ee4c978ea2135c647c4a91abd322e20986650cba060c2c28698991321945af8869155e219c59286691912186459b869d191a2c442f384990a6a16cc3784c89899a32245658c8b1ad22cda645c6691d3e318a644c4cd0ea20ddc69388b70836322c34e8c889917106c1bb86091913355459b4c71912e2b92622c0f90c39296645c88bd10ee21e443a88b3115e296436d86d30dba29046228b4698c732545384c45912e2b9460e889316e1296634d8b3719f229625fbc24506d5))) (q (q (ReplayFast.packedGroup 6 0x1e2454480190e9e19742a6855b098a1dfc3ca9140a2931f1c7f75141893238ac4378885227938ae7158b7e9513321c04080190e9e113c36b8ba70a9a13143bf879504b2113c1ea841b093221bc25281ef03e22a2438b8b5d150e2b047358bde8f130a2400c91410f221e2426351418e3e0a2400c84990e9e104c263877f0f2a45028a3c88d16dd44fe89f8ab0a28b22145b44e019c022dfa8a0ce5f0102198c32e83d50d821b5c8a081ef03e244d48a1c71716bd450612c843911a12a265448d0516ad44fe5498d0516c138065be8a9316c238bc7f78ab085130a244338e00a27b2d7c5b48a911f922aba89dcb7f166e1a9c5a9513995262d845b589f715612cce5bc8b330d4e2d42700c28910ca380289bcb0b09ae2cc289ac8852267221c5b942898e3e0a22894cb5520062c9a144c2892266156c24c874f223a44a488f4b75951a2d6c5ba8fef155544ce14484991cbe44ca700c2890932104c7005133a25a1d3c894513196e2353c5af4e019cbe1974360912d0e9e380470987130bce44be33c8b4aa25b2dfc895c88d16e138067008b26a25322147155127966a2cb45998ccb16610a2614488650512219c36b84130cb90a2638f82889b232adc5638ac51586364455f51259d562aba891c38d17bd44864438b6e85130a241e88c8685131b5c21f844f00fe006400a88d70cba15342d2859d0826131464386370c3221bc300852f07aa0574386810d00d6076409f83bb05120a14172511f96ee2dc46658b5ea23b2dbc88dc88716f5446638f84c8a22f0dd41be836f1ae544560ae818b07b9444e0079111911625fa887cb9b06b5443644290aaa21742ac884c8851481441e0358555137944167278ec2a20706c40d583dea2030c1422e50ff8356029408650fd96d219cc59f50fb8ea61cca87cc42f08622e5a87bc21b075e0d5208dc1bd0de6067c08d50f5845e201c39950ab802242aa609c3330f020a5a0fbc2310e66165c0fb835f06b6200c270819d182543ce6438d810cc543c640b881919e543be258853921db15dc24b4e19841a3862875c825116d43a63a1874d0ef6094a873c0ff0c4543964128c4ca1c7085c1aa4915838a071c48a50e1929a10da86fc1710e4943763bd8744a1b70e5474b50d9860a094a86bc4130a71435636e86db00b5434e22b86cf116d3ba612883731dd2185c72350d18cd23252867c627148943361228372a19707f446c50c9848a0dc285ec3a92179431e3c39038a18b0c9c14750c38e061972860c01309e6424285fc45701fa0dca81cc82f207142f622b80f706e1418640d9060a17715743da50b189ee00fa774c50906e63ba484a90b10075142622b8508a1730fcc23450b78752013c09d50ada15242b285aca230e9142ce3a6881d103e0042858c4f70e9942be21c83d8a15b06d42d783092157003c00989e2a15316bc0da83090021429e49588f6a14b15747b850a3873a367a850c4f709f2003c01f509f8026003c00889f2a01f0e74807509d904620844e9509b905622da84cc39d17ed425e588888716154256417883119e5424e0278645027d42467328622a11f13b4310508d86aa04e40c381dc8e17013c09f81390e161912785c6c51e15422e40c832910c5422617c8336a10f0e94629508590be215c172440d881e10340354ab58cbe19740ae855500d5298e55a8a630706297a55ac397070e2ad2841c89511262b5a6a2c6691a894206026853685670acc008507b837211a2834c74d0e8a1de427d5063880e1014035505f8ef202125e5cbcb06b541764448b28a0b710e41b54fbb859e3eea826c2cb2099415e15583d6a0a70f547a85049902e206400750478c9e382a822d045150e1d845ab50458ea61db45444bd596be1db4548404380862f52711c0431c45002602180088d97010c36549d38086274a4e8c04313a1272e02189ca938f010c4e349bd808626f2008c0430021003e021800e8027010c0094e65808639923f4c0430fd126ce02189b2925b010c4964c79808631e2602c04318090136021804c8093010c0244bff80862ffa035c04300d526be02189aea0872d7c4328b7aa083010c1eb83d9055e0574035503f86860d1c38b81770ae623da81ec753040a1c541678342a07313bc3a35037968e223c5bf50358086016c0078013002200fc3a35031903631bc3a184ef00b940b63a98712a057010c348868f00d5408e1b5812906e5404616f822287170e2c7ba4ef98086004c77c4d8780861b5c36c8d86a01b2afc1188b4c9c9f010c727500b8bd21bcc77b81710222072405e890712413d563788f3b1ea9401630c86230c66041277dc04300263bea516c04306de1d2451687449fff221c5b14ffb8d92235a7f5c62b11ad3fa62d48fe58cca307c32e8fd9830634627e7c45107ae0c0c45b49f9836a27e27e5c4d50b6a144a7e4c7571a093f0e34786629f83276c7d4c88513c53e767c08b7f11122d227c0c885111e2d1a7becb77110a2de27b8c7bb0f6a0c0c15c4f4d86323d327b7c0430022003c009897e9ebb10747abc3831ab53d4618082b89e6308c43b187349e5b169424a855e9e3f1a3432f4f1b8032156415d4f0b80861554035868d02ae197a780cbc1051a02c40a3809e982b1e1c60a4ee982020dca772c831116d34660d58d189db306d476c4ee18eea1d1276ec5f30cbd3b660d6865e9d87) (ReplayFast.packedGroup 6 0x17c48e98649235e1244249817b0b0a45ac8f58689096617843cc91ed22ad192624987bb1c562e441ea8665036a1922591c5e716362c8c5908ccb163d47b622880130dae20bc2d851eb82f645ac33384990e9e46aa8f4cb7723cf221c5b651aba2ba1c4c8d551e388a21b5c009516ba3a6124c2f8817b22d640ac8f285f123a6124c248915710ba478a8f2c2af0f7545ae2f891d3092612448b591e323ca19941ea8bbd22ad47962f891d3092612448b591e3036a455c7158b91102e004a8f1c45108a6004c36b88210b61351e5b08b791a8e2dfa8f0c78d0f2a13128d7c1b5235d477e5b18a8b17be2b128eec68911a146160089184a3b72cdc5578acb23b3278453851d382f617ec8e951d78dae20ac51951d58da618628e9c17b23a31c7c63b51cf9c560abc8e6c7b70f76156c41d51cb836233ca8e4c5e713dd17c638f85f0a38f195445a87b4a38b26444f2898913d2470e1c28bdea2df005c2ae916ea3832c9c55891bf992a29ca8dec68d00d546de03f91b695372a6c55551b396e22c4459b8b6911062dda89cc40d21ed38562f38ad29b9707bc03c46498b5e004a2f8d15502f617c432a91a3036a17ec3244c0d8dae46b2324cc770032192400945f18be23162501c2ad1b9600422f8c17b22aa303450185290b0a3d842f891390892111c70a5139a27246f43cb878310de2ede8d98bb7111634f28dec68911ad454e1f683e7153144e622b84551c2b385441591ac9c2b28cc8d64a03882631dc00b916e8be305ec8aa8c0d0a5214bc29685f10b0a3d8424c88151722132434485fd1466230445c877f0f2a106c3a791391c56116466f81a7027621bc52d8a032375296e7368e1515f5280e8a991b50e2e296c8c48a7717c6280a8ddcacb16d22f7c54851b991162b8a8dac88b15b544e622b8455235930362c284cb1e9213143488665002e44e22f8d15502f616147b085f1036a195436891a3002633cc2648c0d098917c60bd85851ec217c429686188be316142658f490d2217c48da51b78102117a8dac6211a3219928d9cae515962bf45b489fb152146c65208e27802600440078e26a2df45bc33251af80fe06b46c08664a357179c58d51918bce2c928b7c183227306b40b3417b8e3e05ea22dcbe71f810a261c18bde82f744e48b78ed908b605ec8d591a123220a248d784b31f8146be76c8f490f6a16bc88490aca27322cc0bd4fa9a2722de20bdced908b646441448fdd17ce01e403d8a411f52464422d8ab5055e05ea8b7c45b2322104c3dd83d50cc53f863c887831075116e38f845a9fab003c7f08f6e9bab222c7b747899baa003a22dd1ab0512464476c91af08b61e24324800e88b7117c22d865d0ab645ba3c4c28923221e2476c91af236212cc7ea51b19e92198c0b380651ee146be8d591911db22ea48d6cf6f111629028d5ce2b232146a61a28ab0a34f2df48d2c88516f531668a491968f13104c3c491a318b2192432e4c598826316433151a386121ed28c5cbe7231619728d0c00f0b4e3e128cfcae311162dea8cec6230c3218d404a4f45a2662dfa540c83900e5280e55d8a03150126b67a28ae4934726b44d1519b9cb2276a8ccc9db13de400c4f351979e8e2b9a8cacaaf07c6017a8c9c08108b146468aa828921e605948c58ed922ae11445d3918f8026463672c8a40a3173604249807aa313346c54b5187959a0df455851858da2004c00789b8a30713cc01f51818a3245f28bfc88b15c145f624884faa2f70294083517984420b928a5cb0b22962d8a8bbc9b91381413e3c2904e9c4f2714713898ea2eb08c45df517399f629b28b8cebf1d492e2e5c58ac906ee2bea5c5cb8517153166009800f18b213228b7c05d19e611cc1b7516d83e20a3a8acc0a322b138be5b08b2716262dfc5b58e2f1c09283e5578afd141e2a428b5c5290afe132a8a0c5190922131a144c2891db200447159140a2d32bcc1f98aa4a2cf2d845588a9316d638bc7015141a2820a2476c801108a2455a8a0c2891db24504008516596222dc45b48b3713aa2dda8a0ce2b22ca45028aece1322ba2d7a8b2ce2b05123604459865ca2c70c148b0c2b103dd457e2288453002145765b887c116ed456e72f9157a26a44b28a4ce1f11222b9252dca5b17be297a8a3cae315a6017c5304e2b86120c043db4c8795262df4558838f15262dac5ef8acc8f1306d40d68660894b115c22a8010851312641448789094a455c29685190982321c2ad87b521521972643c07f0102117c22d80150e9e321c0b3915902fa21bc4338db9228e1b447155147802a1864715ce2b228e452412083a31712041c1b7514991222b9453c8adb22922b7a8acc17f02cd455e38f807f0512006400a84c500ce059c64344a58f120a2424c86d7175219742a69157098221bc43384a522b238f488f8b7aa2b31d3c3ca8e3d16be3414548515780321c7c2624a9b954e2a7c554888315351e2638f8788a2ab38f4572889516e1061609f8141030a03528a9cb4d15ba2bd45538ed114d545465bd8b7716e22a445658b690fee25b2806d00d1509453e22288d6a29b14b428c8618a297323459851419c3e44b2897d12f16351e26144807f0826005400c84c900ce059c33142898e3e1e24433828895131c5c7148aa904062a2a144c7892282169c72f874f09320a245448e2b2257221489551418512)) (q (ReplayFast.packedGroup 6 0x458260dc71f02f60f9c938874f09323e148ad84c72556466472f852f22822e9c60d91d500220ac41eb865d255a07c484652ad8e2e47d2846c4030d3600448b0824b021a0d441a6908d1897474c4438acb18962cda8fad1f516bd4aae38f83e724e23e1424c874f2552397c88f9156a553279403c807b00ee48ea952ce5f1f81456e1f392711f0a4a948ad8fc08cc3058c3628660a54f458411f910aa54b1b0c32e52a3815217aa8b0d16100214a860b1929f8022463294ec815220d4a6e72f807b25331ed4923883a956f2adc56452718e3e104a371c0810dc534e6128836a94eb29d45fa8a9487cf0f9c62c4a9da48e3efc69c43e787ce2a743bb878310ce131a69ecd3d152d2a761f3886707ce126438f84c70f221e5c45e8a9d1c2b38542f39270953b22ec941886925322c6c5928b1d164229fc4fb8a9ca5334a5433c8a0f941e2d7a928d251166d4a5e5bb867916a11c6638c8b68a52b222c5a943e78e3e0f9a949d1d51bae16b427e4d6196d22cdc5bb8b531ac22c42948c0f719e54a3e4458a7915ba25b4559528d8d7e1972945c19d172d4a261b5812306e54a1e0ba846ea3a7474c5b8437180b633cc1b847c38f862122942c0a500754a0e5728ad90cf22b4a93fc1b324fd4a060d58622a4ff06ac330527d912222145724fbf8ab63efa93dc32305c949e615981eea4ef00ec01e801c9343156c4d0527595620e3457f527395a649c64458b24a4df156c936c6c10cb9372e3db8a231b9620ea935c65f0cc61b5c6c044d189a22e6a934cf590e66305c11b806ea4cf01241de828ea2e745cc598526590960b24423526396d2498659b89b51621497e0ab806aa4bb222c56a525b91162b4456e9259936a2b5260dc6d902f641f255dc00f02b6490255bcab7158e2b0c56289d5157526a660d89a8a4af135c7985255877604e2922c7b7248a0ae6032815b00f20ae2929ce7b147d444688889daa4a32cac33c8b14a28f451c54b524f8e2e1c4c3e890a7a14e081a926c5eb02f2179a925c0732493391c4db51f796722b3467d8a72a3e3028401d47198cf22d321f3c3e722aa1c648fb874f093247c2923c7b506061eea52fc37d0722297a8fbd1f70d862ea48ff865d0cbe14b429485550e1a068c0be9245a3f24906916806a8e330f9c38c88cca453224457051f1a292351a7b8c2a9248201e238cd22907ce455438c8f710f3214a428c852f0a5a05ec24c91d723aa1b648f892450c0221bc923923b1b0d491e91686d9105a483c3da87b700f2088c32d822905ee235c053828f18f60ed471b52458992104c03386630f6a20b48fc5243905a399a920c23f03dd48fe5608aa506fa0d1291dc00f247548f69078078a47729040498011131e48e600d92378f9a40b291acb25155e32c4538522987ce48a44665233841607ba918c99f027e0ed40ee522f80fa20ea914cc8b0bf648a269bcd37114548b641682a90f6d48ae0b08076a453455438c8f7107ce1e6428c852923ae322c25e817b0e9e197432f88b70fea20b43d991ad02ae05840358077244f082c912c1ef044e1ccc5b487332447222c56e4f718f0e36947b88f49098a47fc3da8fc300ce20a40d791f8a443488c8754719a2aa0f9c3d0879b0a323dc424c874f2442488c4378718a447369436c88af07261edc17f8072a44345541f3879b1ee205ec24c874f10de43ac38cc9ad1e8e2b6c8c48d350e313dc66d28c770992104c03487bb1e3a0acc7b85207a40e45ee122836b06e60ea48bd521f9062091c3a6521d9c92391a897c8b72432197288fd15d0932104c32e86c3223a2c8c88f8713225d486e35f8618a43316a46c052178c16038c56543e787ce3162907c2b30f6d483615687baa2a73c742aa902322a6197a811c15702c2408c03551538d8a2342656c325061525fe4bf8a4094f719749068662942f3d243ce88130f690f9e8f883e692ff003c77d8f6f1df2310c4c791531ed90f9e460897f02f6455490792170a5a14648ea88bf0f2a14bc40a849923761ed483e84130db2196c437860108220eec50b8ec7032238dc88380a71d8a26541f389ec942f0eec0dc81df027e036450b8ae315922bec6568aac942f39ac50b8adb14f2462477e8adc942f29dc1ae841d15e629ec50b8a98a0473b1403b497f82f645549079217117e1e545d48815118241f436c8e210f6e104c32d886f0c0210444bf91071d8a0aa4015800f13a60dca4bfc065032208a481181de87cf26244c7897f07ce3db44f25217a2aa483c8ff92158d361b4c908921391162b4456a8c8d15b9484659b8b69191a2c42907c77f1e923882906c1af22b1482e26e8608a41309441b95207801e274c02d8372a40b2e145c58a949ca32b047288712a4071894624520182c2003a8ffcf49098a161432e51fd95ca108c57e51fb84062aba8d8c6d70db246c28fcc00f02cd47de3448c76a3772b945bd8a9115962bf41c2841d237547d658d912f0bcd474e58f9003169d46be5af8b1116d22dec59b8cff89ae363a5c8c41d15e517c667f8aa282f71c7c0bd85fb0be1192634d86648be317c48e98649235e124c5c8817b0b0a132c3c8879722ae0064228843f23c60cec332818307aa0f4403582e510d208828f9c44d0896442a8f8c5850bf613228f7c88723db1c2457b51eb910e2d625c8c71f172145ae18082fb05c93bc62258ef09723) (ReplayFast.packedGroup 6 0x3b2424d80a92422419406c88ef014e44ec39b89db1e161fd476252e381260044009800f213e265c64686a71f0e4b8c3fa92e78f6e0abc972d1bd15694b8e44292629bb338ac6ec51bd8d1646f278fc86b0f161e349718f771e3e4b7c20d8885148210f42269122a5c73ddc96f836502c61994089861925c3188c07c864ca5bf38ac96d52dd8226188a78fd2db06ca058c8148f1f1f26441a96dc81918390d960098cf306c94b660fa822b03cd4b5e2ab807aa5ab155c0094d3b80d234ea966c6650af6393c963c3d907ba0c0415d512396d22a445bd8afd1596448c55751ab85be106270ac7030c311c7e875915486a3004c0b1866482f74b341a88667093238541a88585259a1c7c0bd8c8b258e1a3403584130cce12643a791e5117e46aa963c351259a199c24c8e1506a21614966871f02f6322c346806b08264b1a969c1830cc949560279254a5a31c0c8ea51c9802247224dfcb35146e27f44df8b15153e260c57652cf8bce2c7a966c5fb06a14b2e16d830aa593446446b52c7a3ca455a961c03f00761882960c2d50f754ab62e08b10a54b45fc5bb5119a0c60f6a37ec88715ed05ee43a817a87cf0bfc3a6417b82f60f9c1a8866709321bf495291908dfb1bf41a8417b87ce45540bd929706a10f9e1f383510caa491c4d080130db249ac46683510caa38821f3c35102f60f9c2c29119252f195c7c9902aa4f70aac1ef526b8d821b14009435190ea0d428ccd199169d47d65858a8b15523aa458f44c7a0c649ac0354351898e124c1a8865ca35f0f0c1b64b9197222b6a1a8c4c706a2124c50b9154a2e70aec88fc2ff06061d321a8c4c70926285c78e84910e9e49ec36b80130e3e0d4488f84b30f32312e90f87a086a3131c249866302ba285c93d86d30d863c7436b80130e3e1a6c248817b093223044118fa522e61dfc3c0804f0e9a089c17f825121fe46bc32283d710e20d4409d8c4aa35f1dfc3c0804f09321d3c25b83d707c2393c95983bb0c0217dc0a18a5b256a2cb45608cbb14d145ce38f869b09321d3c8b992ad03e246bc258921123ea38a48a551af80d60a9c19282e51c9e21c28b9c71f11823e94411869b09321d3c25984b70f3a01ac19082a70616089c13f8281048a43fc3008139235e39444439172a4f7131c2498a1722ad49ae153927aa3c309141854fc9854e09d41724a179e3a3efc9238012911b0c9c8d844c790ea223450b83e702f649ac38f84c71f921264960857922a64afc95e92a89f93285c263888d24d63efc7e49299115e1ed27e4c17b07ce4b0c93544c787ce223494b84c723c215e433183d310a21ee2263d29702f60f9c446926b22a61c7c50b84c71f91454e72f865b0a593f2624c92c10af24b1c960865b07be0abc15a87b300d6101c7e4915323414a5e44683e702f637cc94b91e100ce01a42bc8f851e3a01e44ed807b253a443294bca170e3e49ac44683e7098e05ec24c9297258f4af47e45297a52e15e482052bfa582196c29683df055e0ad4035818b1f824afc8d052c5a5324b0e32d83d8a583198c1e987baa57f06cc05352bd8db205945ec91a0a4d7223450b83e702f6126432e865f156a15e42ad82af0e3e49ac8f083d7055e058c5f382df1b96058c72292bba4763be2935c71f098e22341f38ab5055e197c0b1865d0ab6285c0bd849907ae2f9c16f8fc9138e39240084fc9932a263c4c88fc91311492640a88b6a36308fc185518b991a2ce2446d157111a1c7c1f3817b24d6058c8c591b10f2a3d245d3801110460ac411f8329061546c68c583e7111a1c7c50b84c702f61d3c924926b02ba12648d8882305620f5c1f088c108320c94185824b257344f495bc887256549260bd912ea3170f9c446871f142e05ec3a7879b0f3249ac0b1912f0dae004411f815d223e12f4035820b255522361f3918b1d663e144e2888d07ce1c7c8c58eb31f0a01e424c874f23613ad632e865f0af205740354a1787ce05ec9248da500161c7c50b8eb5056e0044910c16307bd285e3bf8781142d3ad692492210e3e0f9c75a87871e924a5a75ad24924421c7c1f3800b098e12643a78eb51f8205947c291a1082606cc30080a69d6b2f9c75a52219b4a05ec91088250a32375c27d52979f0a3f02924c71f07ce4a5c3bf91ff2492455a95ac7170e261f1c8fd52b396de2d645548a8b158a080c46e52498efe3d247c284990e9e2e9c40d86d3230249248d852978e3e0f9c0bd90f302c6059494b9156a56316ac2d7874ca52f126489786d30dae460494b80111062492a957d161049a0042446c88d13c54a5e4f29297131d4aae15581eea54b221c8e94d05932a263c682898884eb09d418552978036332c4e251fba3f62a4275ac995131e276c00d89890f9a3ad2938cb5f15223fbc557526d80f201ec03b8a80a3a34a5c5905057a4da006a7e9c06b080a415a60dcb6d15ee3f4c545452d856e0f7a263c86f23a2306c296871f098d49b64ea89c4983721a460d51998cf22c7a8add1eb16bd306e38f84c718361dfc8ad88cd0e3e131c60d877f228205ec3a79221223d456e38f84c718361dfc264806907ce05ec9388f850e9e456c88f919908060f5c9368079057549b620183d70cc237e40f5926d22c146663bf88cea2b70f9c0bd927122823e1491092a498370f9c9388f850932456c8cc8e5f1836455a846c0110496)))) (q (q (ReplayFast.packedGroup 6 0x174c2c5405384262464164805304d2494c6dd842304d2084c8ab879d0e9e45244428bc915fa3474739842d070a0e3c5658aaf0872100c6f983d907ae05940b182b517422902216ca1513b21e8c282883d09b6100c21680690fc215542e9858b1cbe199c10f85e90bce02a4251835507362b2c355c1f719a1136e4ec8aaf23f6380c81e87dc885b136c98c841b17be2b2a211ca2104d309a41ca86aa84d3455c109879d0bae0dbc3a782690d8a1b0421684230d55136e20684db174910b64428a52884720f46dd8461006a30843d19149110a10b45208aaf056a393c8fe83d717be112c56542698426455c3ce8053084609a4355c8851ed1136e1eb815d262d09a66dd84610e9e00d461085d706de1e8c41e82690bde1aac81f42698e9e22442309321006a30842eb836f0f4620f4442842d155e47f44568bdf10122b2c1348b37263e182c80d84db178211a40ca8b968d5747f42168aae8743071c80486f90ad640b2029c05322890dbe3f0817b1d9d014e02982c9910a2a42134c62b1892040c87888571dcd014e35a93150d36084c8ab879d00a60e141cc888522762b2c7a78a708457171437c40538e9e4c8401a8c210f46141441e8a21110a294c5928afd16a61aac356822b11fe014c02a866d04020b24474871704de09a42518031044e08c44be83a115962abc056839b0bd20dbc37680d9022d3b9e30c861d09da13a4080920f258508ae990803518421a9c35586ad1dce08ac4814a2188c2234235ac2130f3a175c98a869b22ae1d3c68e8a211d9e4c6c442932111962bf48fe83950d694c86117880b0e6547f620d91fd114f393c82046b5806a308481f88a7166e1ad499048a78d3618ac30c84cd114e1cc2990cb25166e4c7c35b901b17854c7e59284ab23224c762ba8712a637108c1ca931a8847108c98dc8cb1455108e0458089084611b298cc40d08723a041eb9317855e01aa767c7e10aaa1a2c2c544238116022420d842308de289c1f083d71be60f641578165237a3f744b14a218e9e00d461087a3107a28844428aaf164a10b47b44035806e00d439a4a2194420e3c767531584262462989c5550b1524664428b5e82a3246446c81511de908ae4ae822a9a3b1d3c24c8d1d02f53b065e084db1d822e5a8b8c2d30b8d40fe7dd866c9dcf1ab4773422b800a08ac27087349ecf12ac3eb87129303071437c47dd871e1f744c088fb01760d1a216c203071e1c5c7f7857304ca3d9c404897d085a3eec8b8497d871e23fc4be903d0fb93d9e101838f0e2e128c7f78f4b0df640fc7b38346a62310e41eb4fb384063eca987c101261b13a401f530b91162bf2981cb6d169e3a3c4234e5586ea4c0c72a53098d8a197a30dc62b0c354c1e332818313a14c16079803aa607032c1aa51cd8056477c12591cca603188c291861ca5e70c74425421384264bcc8cb52fd91162b9a979c2132291477e0f6802a91df06844774fed94f20e14559471d8e3a05ea6fcd063215d084e109915713a21f9c3f28df902ba233c83192f3156a198c3d8855b22323fb4798c43b22153be62028bb29bf3215c1094b9da056197a580cb01162126fe2b08f848e171e2c3c6821323be21ac390886d0e16106c228844f08a6096497f8ef925fa1b5c5ce81ee8e1705ec3a7907d0dae1b6438589bf002245841588df911820f7c50ec15d083126fe36b86d30a0220f498188c10d861b4c36b869b0832019c0ae818b030e0f7c33182bb0ac20bfc00b8a1d06e603643058b3724a226fa50ec69b1c2e49548a58a1d26023cc2981c3d707b20aec0b2919b8cb640a624b80788e171b0c36986d70a021b6434d8f9302ca36dc32d849723360aac0f79029211a089c1dd8e170e16452c50e87352603221c95f4b01960219e458252ffa3422f9a97ed2c5002635cc0498efb19e6265c01f8c1f24ae27ca96bc82306560c2a962d2d7174d3be66b980931df2470c77d51df8f1a084c435886d258a46f44608de725fa106c2278db922462e2c44391dea5fb0f6432b907ca58b22fc69d52bf9622135c59b4f31910e2da45488b111e622b2a832c44d08960042643c3df0616058c008421382f6321c8ab8213258a4bec4f1906513424afc71581b52155084e72f82b725f215542ad87b7042601ac41d815d1c5614b2962d157190e4bf44d092bf1c5606d488452bf93424a642ae86550aaa4afc96252fda2ae321c0bd874f1efa22145b487fb0e66089c97d90652536276c2aa855b056e07bc10987b7156a01ac41d8e2b135541960b292ef17ce19948e78e2b0aaa156c0359065001d4bee2ae84970f6a16b494c52f99cbe0adc0f7855b0f6e0c1c41d52cd82ca4b345f352f789d2125a97ac65f0cba05742a8806aa5e746f446652f196e234ac5bb52ef82ca2f9c7c983d90cca40ac8de818f25db15ec34c52e39f263c7a814c4051bf24aaa78fc00907b1287650e8b6897432e8403d4c878f1a1e2c8ab8f7725be3c7c8558b6b1626321c34d86d52315321e4368f7725be42ac0b18c872052197c1ec8f93031e441a643c41b089a321a78fcf1f22ae1e2c34d92e30daa4bae4429210a0cb06c483252e9801e3be278fc86d1e3d4b8e96f8f77221141960c680a69e3f455c96f8f770f161e343a78f1f10d64b8c0c981630cbe1994333855d110a27645298b6915222c445578b37164a464426b85e90c1a) (q (ReplayFast.packedGroup 6 0x3eac6de4d078da21b549754ced93961a6c109805316c22dac5be874f164e19e468e88870de62dcc6838ab1071e33b2683c40313f2341c0ae8165125a4cac99689e29a0f100c4fc833d08c21a6c85783d9159a106c21d8385046242ac1b086d1032a402c59c4bfd91960dbe109879d0a0a014c5498b7f13962d845b58b7d107a1d3c57f83951a3a17bc1b78b5517fa21bc7e68ab097fb1a6c4ee8a57164e3d9c33c8bdb0de22f044b485c50b260b221b7cb7d16c22a4c57f839516fe2ff41b786370c0621bc0548d0715610dbe36086c5215620f43a78b27226a0dbc7fc8e4f1e893fe65b08a9316fa0e5450c89dd14ae2ac489f8ff913053d161b782b507ba2c2432d815d109d2ff636086c52156195434691bd109e3d124e5c053232e014c4e58bfd1e8a2f9c9768fdd20c6278c3f08fd697fb014c5bf89cb17fa2c9c8159135080a1f8c15792e7202d2ff6333805317fa2ac45bf821316c22df4676838f15261e545f08b1299db2d845be8ab117c22c4c3ca8a931fde080c44e834297fb014c5bf89cb04262d842018bfd19da2dac3a78691205634744438b73267a24b41579017a6720f725fec9cb0806014c5bf8bfd19db4bb48994bfd80a62c9c4e5840316fe084c5b08b7d0cce232c5aa8d3b110e2dcc8ee8acd202e0dd41c28a930f2a2c4c5fe8ceca02f014c1098b61202e1e540e18b12a02f272c10980530e9e1e742829016a3bb100c21c9319215e37cc2c4816525ce278a80bcb6b16c22a4c2f78667110e2dcc7b38403067a118450c89dd14ae405c45190030f7e128c2f480a923420d541cd8acd03ee38928d0c21f03d64c5280bc3c513ba295c8138667202d08ae4798bc111fe25a40df822a9ff3080c7fc4c5f8556084484249cb80a6084c5b08b7f2342387c5bf888716e6317c21187e325ce47745f3865f1396278a99cc65902ca48344f14c5f96fa2c9c62f885716fe221c5b98fdd17ce278c15b933898bf2dfc1f0888716e6199c0c7892d25ce4d04727857b1cbe317c4f15341956249d45f083431626080c3ca8a92a343014c5bf8e1f00a6468497680531e894bb65f38fdd13c60adc6f983dd035a0574496932ca3432dfc57f8b7d1e8a222c573866716fe28644ee8a57107a46842c487e3125a108c0c18b2713062ac458487b10cc946868d092e725da4cb497589e30ab6317a976c16325da2e7499fc2af07b94bb60b183d907ba06c415b89e3014e19940c692eca5d74cb485589e3056a3ed28d0c68d237a24b48d082af102e2064855816307b9468615792e71d8a3ed44f14f9b9d8605747c3c30107b1399e15383d69443004c7c3484f925a20647334719875e085c1474575991a265a046c3e3071a119a044c08d01121be2029c05322ad11c64e38a2113ca1f8c496855d20563e6a029c213123245242ba871900a61e543a7888516d2347499e921108e225f44ed89c70a5a213c4e5c163265911c697588850e321d3c02987950aea2da468e933d2422106c45687f508e2272c4ed8be71c86468421d88d093970adc60189cb0f6e156c03287bf08461c5436a81f100ba4582238d02b0fc60abc76289db11a211c47da533d8aba4cac0ae86910cc54cde2aa9336a5d715d438c80530f2a4bac51bc6890d7e189494681130c31021e0468087146e135c289533b8872469683190408aeb15d48d250bba36a2d7a1b7c5d506dd15d63d1821300a61e5441e888513b2294c5af8b11164a42ec2548ced059a2f8492685751d491c6638c91a4a67321443db4f4f8fc63d3a38cc71922ad4cde42e858aa66b2f9c0348409042e0b9415582a70cbe19740b192d500f61582996cf77265a0042999c0f50c9a1862998c1f11729429600c90a4a65f27b4047932d9032483a38cc71922914cae2ae84971a4e26f2994c88b15b14c9e10582ad05c94c962ae8a04a6474b0c07a861ca643222c568531b82c23ddc8fc471990ae1c62878cb5f21772c446488b248e33084c38c89189faf155472f4f698aaa0634035471980a61c647b491450d36108c1578fd71d8a42ec9194fd78d36108c15792e71fae3ed420288d09ed31a6c9738689184e49bc5f3816320123f5a38cc74f00a61e5434d8f690e3243c455a49e793de19e44f350f18d364b9c87882b7056a4c6c34c85550cca05947eb531b831a0574332855b1fae36d69778db5001d43c698d90f10d314c6e0ae818f07b94c568788b08a5cf15747bb92df06a147f60358e4f031a0d52882c15d0cc943c62aa87ba9613441403547199a763f745f390f116122c7438c8be0a1e30abc7eb8ec5195648ca85dc7f5207f089c87d5009a5be0042767c5d51d9d3d3e204832f1e9d3da634d885125cd3d3e157821705c91ab63788bc10b1e25a43564ee78bca3d52675c1631f262e72510c9c7217627924bec16525de30f41ef86d5056a003a3eece5f1be61554831405380a6469237dc057178225ac5cb85c519d51ad64eb84ac8d5b2e5c2e281bf0de9014e10980531231108e8158ab487ff157497b4053a28a455c029883d08461184448888513b2294c548886f155e47ec1c78fef1dfa40f41a383430ae605dc1ff44238f4622144ec8a5315222bf44378aaf23f6108a26dc7e10aaa174c25e868f0b15022e044808b08d9014e0299144885b003c77d44239fde0e541a186fb1dfa0fc42b98ea48593163c39842698aaa) (ReplayFast.packedGroup 6 0x14c46083c08b8f114c8af85c687830f04592889900a6222c5698e5500ce060c0c7904117b23ddc45484530b8f004c00789ee87832264333805307821e742e389d31e07179c61584a9217530ae9908b1095db2cac59b8ad51e062bb24e9cd3b1caa019c0c1818f20822c245ec8c4f08a60adc7bb91c706ca004c4c98093001e35cc84f80e31ab2265a2e3cd3b0766171c8528e55031a063c0c48355041a0a1c0a181390c8a185607a803a8b8f0ecc69d8e5500ce060c0c6818f031241048fe8bd908a60a1c0a181391eee471c32286152666274a1e0c8991a76014c40a879518564314829818d031e3ddc3db87b50b8e19541aa83c120fa12947a850c58f2a34ec02991a120a6019c0c1818f23fa313c1e050539a764a740294c2b8f2a226469d8053102a30ac3db87b5253a171c32a818d031e0d5483e8375073e106c8dd9223111629e478fcbdf1565395669d929c98571e5444c8d3b2342014c40a92df1eee1edc3da929d056e19542ae8659031a063c78f90591b6a106c2298e551ae626445ef8988973339ec61585ef182e3d52498c8b320a6199244cc8bf00a5052e38a81fd040a40b468384ab09462f0402b8931127e256c44c90af063a212442687fd1e6a052c77a80e701ca13845cc50af8ffe1ccc1758848a02f08cc3994f418ffe20fc7a08b969ff30abc4a18bbd13c53eae05986389bd706540e54d47858a0d0a683c7150c721c4a676c383084e356a5caca97192a29824a1c2af1f6922a615b8ec288b7059403d421385be0b6c14741518a9a154428140d38bba14da029c21300a61e643cd874f234e05445b58b6116f22dfc3e680d316aa341c22d8ab10ed22c9c5da888b03e22b9c68e915711522e5459c894313c6059467690630aaa3f0a676c1651f6a0f6418082af087a40ac97f4b9587fe278c0b2897d187a10f421d90aa9397183426e897197360d7a4a1c55d092e133430487310d361fd4474ca05084522a615b81ef044e09043998acd230e1fd41ad841b13651da63e686791bda17a41a088a288b72d545bc8b6116fe0ebc22d886f164d116e33c8ded1c3e07c42f484031729046e023811a86df2fbc1aa40d38dd2014c0a88b7904262d845bf87cd16d6277452b91a70f3609743cc874f0c9e351c6208d1d03e20dbc59c80d31562222c1028ae71152118422d8a7307221fbc48c8c170ed22c9c34486370c0602a4788834501de0f8435c90af19f62b3222dd15716fe0ed40eb86410096050c0a080a108b62c9c344926f11d21b1470b90ab08722fda474c65f0846058c4e5445b81522ac42f185e91b6e035444f8067068a37e48c340d382a20dbc59c8b7f04262d845b5805316f231040f887990f36341c1d7845b14e6455c70f840306aa21bc0548b270bd2199c93780d30d361b1467d90ab159a10ec84c40d397ce2ad403280d288b70ebc0f88b7f10de075c320804b164e050c0a080a9018603642f4860b22ae387c333869b08063f7438689e30b96197c6f9916302c642aa1b7c21302a22d845b58d1d16fe014c5bc8c410e9e351c37487cd234e1e643cd864f0d7e18ac1b78ab11116081457388a922ae0ffc4748a7312322c9c344845b184d246602f889f19291da64ba897b1782250c2b588470ed22132474cab10c560ed40eb804b20de050c0a08acd230e02a406c91f106ba0d1415b841b1bd522a655889dd14ae2bfc93a83f30e120d142b881790bca25ba1b7c21300a61e6431586bf02a22dfc5b08b6b16f231040f88d1d0f36341c43788a91c3e0dbc21e843b148a42aa454c3af0d7e18ac0eb804b028203e48ab8e1f07fe4c8c52292a6906701bc79a894125e5007600e88ac82a3014c466821302a2246222dcf110c050dbe1d786bf08060dbc1ec92ef08b60d520a8d1451a0e014c10987990f3622140a88b770ff627d462a88ad099a1adc0e1860b003b106c11380d906b2007456546b78d7e33b20a8c053110a2ddc68382130f321e6c34d81511f5618dc3448d1d13ea315430184cd044e21bc613861902fe20cc788832d076a075c025828f0282266c16f90ff262234620bac23f218905460298dbb110a2ddc3fd8a53142a27646838213234e1e64282879b04ba1d3c3278d1d13ea315426688a9155e3fe40e1931f0d6e181c26e897114e202e41c88c95022e04640138175008e22440a888e892e31ba41da81d70c82012c0a181410a6e02a405080d50b6617a40b692650d0f015c4b886869ff31a6c67648a9844e133434d8b770ff6469c67681c30c0e3fe453888a9202d3fe63208ff8a02f0ebc1138acb20b64522454c38711520d727fcc3af03ae012c0a18537019616cc2e8884b00d60c3438c4fab8c6e1a2425e85d10c061c344378c2703ae3c427a2c37d06b9380615b81ee9a0f014c4674ced8c5618625feca61111629c24e5cfdd1ee2442a22dc15d01a50dbe10b820d237a4bd422d41c3910a2cda029c9cb0426014c5b0874f16fe0dbc3ca8bfd1a3a33b470f8b6116d62dfc5898b5503862c9c34d918b16fe1b4436a90ab087644d499e881912fa271c4f14ced91a22ff61b7805313961e545898b6b0d7e2ce434d8c8c86df014c5bf8e1f04261e74282805315262dfc4e5869b16c22dac5be89dd14ae1d3c1b78bfd16aa33b42f1886f15623804101838f1fde136c3df87d70fb2418c0bd8717267a341c59c89d71b7b))) (q (q (ReplayFast.packedGroup 6 0x4c7c5488bdb0c160e5487a8c170cda2f049458ec08cdb1f2c33647c996b22d8c5b88af7169e2c7c5458b3116363d9c5cc85e88bdf1d3c8a5891518422c1a1a5c05304d21b4c34d88bf018e20f43a7834b24a617bc28287951cda1f2444389d916d22d7c57e8b2516a62abc59b931f15224ad46b58835182e3b9a3e4cb71155228344e78af7163e2c6c4c145efa29627245809251110e43121a5c05304d21b4c34d88bf018e1d3c2f18a430a0a1e542f785050bc63a7473686d30d36221c4ec8a5315fa2d4c5578b37152247ec41a8fef22861f244eb84ad12ae015c1f88f3b069517be7368b5916c62dc45548a4b139e2a2c5988a890bde348410189d70fae36f2521d14b140f221c9084805900a150e5f8873484d3014c42888bf12fe031c3a790590a8614143ca8a0710de290c1348e9d00a61e54282885120b21d3c44389d9142a294c5b48afd166e2b2c548838304621cd426e81f69457022c515426996b22d8c5258a0d139e2bdc58f8a8b158a2c6c967838304d1290e82c8be91bae4c042288cf309da401400a8be71a764b32503c053018e25fc42885430f2a1d3c82c8a071d3a221c5b48aaf15962a445fa87a51fdd281e5b88aa90f3b2bdc1f992b28a87014c4bf885110ae217c45f80c70e9e1e74521854310de4cd46528a071d3a24567e69251110e24545a94a079636281a652cbe91bae197c32e845107aa0d942a68b088a87150c4384b1ba3322dc22a1c0530e9e25fc428905914862f9c063865f0cba058c0898b1b0a863bec74e454396b22dc45548af7071a099c2a14b1b863e186482c90209487031c3338ca5140e3f3474e4a0796b22c7c5f08b0a939327247e68b711552292c50689cf15ee260c58f49c99392290c5038b5f16362bcc4c18aa49f9b221c5928be11621329642f885100a622fc4bf80c720560afc652886f0a853db657e8b5315962cdc44c8a709df7221c4ec8a5316d22c445658b37188f135c39a89b5100a1e946ac8713093a2fc22a1c8bf10a21d3c82c907d240a106c2288453188e150c74ec88716bd150e44389d9142a294c5b48afd16a62c445208acb155e2cdc26b906d0b1a32dc61182371ab623fc24e848f0a8623ca623cb631662305c6234ca5a056014c5f48dd720b2106c228886f06ca163415f879d0e9e4814623888700a62bf45658aaf06ba308c06c8227063e187431190c10cca18a40b29267041600fa623cb5916c62dc45548a4b141a273c57b8b4f16162b1485c8cd9184608dc3504c2196ae32345964c118fea208c0498011001e004c84f89b5132d27a622b8a4093a71b4c0d881ad063e19924bfc0c722a924565b48b25182e2d7c6678a53142a276458890f12422135c4da84a90f961aa439a82f3249a2f0a44cc1c700190c7e98092dc818f215c063427588a2271c03c40c780a623040634221801e3dbc6218efb131e0fb47b640c793a605ec0638053102a22fc42e8899082208843ce831f0dae1b6436988b3265a245450b9313235a01e413a806b02b6032430181910c9604ac053427590be3f341548274922b1b6436b902b0caa490c4f6431f913221740bd8053102a0c7c7ee8ba90cbe4c4c74e431f8e9e226411080c700a622fc3ce825d0822274c0bd8815107a193c348902b057e3b144bf8ca5122a2da457e8ae5155e2d4c1f1838d194e4cac0f89111210a025c14d907d0326106c22b846708d20f345658da7038a053c623831e922b1d3c02980c702f6274c45f889904421e7412e8667102a40ac762897f194a01fc15f8c2b0d224ca491191b51116308466c89e9152e2b3c9958709071a444427e871120fa289c20d90b921ce24546088ad4994b3ddc4f649e9911627a24f6c00f002644424bfc9d320561d3c44c80c700a610447e681f124921154902897f15fa2b946528aae92ff46d438a888b113a2a5c46e8ab28443014c0638899082222fc4e9817b102a1e544f686d70db24cb41108697142e25fc26d80791f9a01ac0ad80c90c06064431e81de9f9b0aa484249ed93a6136c44c8053102a27b47ee8ba90cbe3a76811932d248927b6029907d13a640ac02980c7113210443ca88151d8a088484282a922de44447bb89ed001d226602989d3102a22643ca8fcd0d361b64369932d1d3a4af450b8997132232344f94e9d9d3a40aa7e6c8151d3a108a44cc9d3018e014c736889920562ad495e8a1717521b64997932d132a263c4c48fcd13b5414e82990c5991a2da2829cc8d2445285e2ae8a169e9f0d7472acacb171b222c55949ed88ae46ec445918913d32a5c1878ace93a7031c438489980a6205474e40c790de215c06346ab888e4b5a1d9c3b302860a1c1aa43c191460ae6445928285131bcc994426989461aaa063c05311820f04029881504d20a240338065214a1edc44c9111018e0ae4888865f014e1a6c36980d90c1622a692e8b3691334cb436c90230cbd0a2613483c100a64a7440a8ec51eee1ed4916855d22224c6c00786d90cbd09a61e0889900a620543a7826900ce0194205815d114e2c245ec8c4f0836114c3da82b725fe156c2ae89db13de2644017894f12c627b44c7803b007e27a44f38c1f070627cc8e484a3171909a61e082891e9e09a2144c17b266e01aa134c3c102f61e74134806b00a620540348ec5055e10244a190411f162ef44c889ed131227a420d82888783) (ReplayFast.packedGroup 6 0x51c06384150e1634043c78a331ad60ae4230928f11163e246ad89f115ba2b845138ad51dde37fa6b5c0c711ad356e4458add14f23fb478f4a33934e13b46508a329a0345540a3871d018e014c60789a70a02282438d88b71c56235c2248d009a43483c55d80789a03004488949a780a6269c46b4c0f8ab61c6c3da4b01944e409a4d3cdd71602274c223930106c91c2e43581468d0f156c5024415a29e22da142c55b1435052e26e8bf0828f0a145b48b5f00a6052c4618afd028e2c94063870b0f361e643a78415166e4c7c60b8b6911862bf45728a53142a27645bb825d0c9e1a1c3fa88b10e621ccc26e82271eba2b2c8aa882d148242f4538836b073a4652343ca53142a276437488b7083620cc56583831eae406c00284a30bce493c81e86869067434c22a8a40882b2da43a7862b23aa187426680d90e621fd445b841b13a6290422a8d8315950a16911915500a6052c46181470e16031c3cc879b106622c43fa86e90a0a1d3c20a89a7236a20b43fa874f0e6634743988227099a28246ea836b1f7242fc142803b03de1ecc15691bd24fd10563a7862b181e475216ac9af05aa10524d3c88b006a2b6c4d88ae1144e2b4c5678d3515aa2acc8578f67205a305c1c184a31eae109c473896b0b86213418c84631d7a1a0c69b483380a6052c46181470e16031c3a788b71066269a4e4c1a7036205024d3c8b70836222c01a8adb1362289c5698acf1a6a2b548168c1709463d5c55990d308aa3dba419c41b018e1e6402989d326020364679845511162b3c6c18ab28297455406388d7028e1c2c3cc879b00a61d3c4e487f5105a22c44198b7713b228545298b6916be2b945928b5314821ccc75b81930e6234741138c7b1596052c68682371a022cdc26f84dd172e2fc41d7cf010fa21c5416288488297089c2668a09164a2b94333814b166e464426f84dd0bd202a4113819314a628544ec8c7b15962e6c4d38097015a2abc03b8a71075e08345ee804b2049052e3338b53164a294c50a89d90f461184282825d114a193c1ff8fe50c46439c63d855501f201dc565869914e205b40c6818f070e2f74557814b01723fd2680c65f03564c02652c00f00223ef44c74bdd875e08341aa4b998596409a4e4c0c711ae1c2c02988331949269e25189a706fa0d0c1e38d5a9067031c46b81470e9e11844458adb13622b845138ad915a64a0c6f687691ece17a469b827b859605dc81342138aaa2f720a3d1550e16031c3cc879b00a6051c4618689184e19742aa827b04262d7c2978d1d139109ee344865d1fba309c3d687b302f62724785816110de01dc208820b03de09ec9934213984e084c297c1ad116d084e31b8689139221bc0bd85290a5e22dc6dc87f30e1a106c02e82dd05c206e41478375111642e456741478bc61c2c06387990a0a1e6c12e80530e9e235c230821317322ddc5b48ae5184220cc32f865d0aaa22dc3fa882d0e662904113819302ae31ec0358acb057e051a419cc2116d21d3c1098ae516ee11842f1850504ba40ac15f8ca50fea20b43998a41044e064c0a38c7b1595051e59b8b5316be1cc426e84df1d6e1ccc5298a1513b2343411b8bf1173620cc47f8147124e254404f84ad015e081c8a14ca5916e3086223844914812e6602980c70f361e6438588d70e9e2e64610922298bf0cb42434c2184261d3c45b87f5105a37546108fdd0cbe40cc0b081570aaa1ecc03b806b195248ca610c8b7105a3754815832d057e199c0c987f508c209743a78d3707c2308462f87bf11161ccc5708a2715aa2acc11b884924d235da62fc6671a6e0f84815832d0e9e05ec9938c5f0f660b940f8917f188246d262fc7f50cca05846a4807698430e8c24381a506d92e6646b8447089211d42398013001e016c008898f0072006c8b68dec8427189c980914d23aa0ffc2938b011bae1fd44168cf301fe06ac961865f0cca2e74156820b0cce1eb419682e507c211e410982271a6e2da487d8b5e9603111c4e98cf28e171c2c8aa4a4780963402517d13116ed27263448c270c6e26268ac86028e17031c029882b0ab61c2c3c68a1a90a3488c5b4478d8b121972385c55b00a620ac3da45ef964a15d664a8aae818f014c2ba85ef16f6031c6c389c92241031e06385ef0aea014c42b88510f1a1c2c72292e70f6e4ba415b8a428f1b215c7bb870a8bdf467c2bac0c700a617bc3c6869b0dae1b64369870b0f161f7c4e490090026427c007857501251e3602980c70f1a1e2c2f7907f13121c2e42b870a931320543ef8e4525ce1edc7bb82b7145e290c84f800f012635cc4cb92571311290e22992ef00ed28be5f483648bdf031c029878b242a014c2f7907c93d3067c77549158af619922f7c053018e1e3442b88bf118217bc8aa883d1eee38ac4368cdd122a27a48dd49158572222c4d889f1144e2b3c4c18ad28bdf21ac063c0c700a617bc48a8d87223a272642b92de88e3361c411845108e24a5c95e491580a6245483e497f8ab619b49698ba891d3156c474491580a6031c2f7845108a64ba45bd88571eee44823e4c40918bd19b64968f768bdf467c063c0531182031a043ca47010e28ba1a5c887166d09a60088013131d031e4bf83c5018e20f4029874f117e09a434d86d306960cf443792530bde14143ca87c9110e276450a8b6916be2bf45928b53166e)) (q (ReplayFast.packedGroup 6 0x17042574fa19ce63d54793cbc11d5e3c9a7aac7d11f411d5e6978ae3111634bc5bd41f78eae07da010c0211ea901863ab8060a3171d7c4da51758096462a55dc1611575445e67991169afb35f41114ee988aa3ba2887c75d22e93a062058e809d7b0d7407580e9221d00960128ebc9d83022c76046fb9cf61bea7aace7b1ea90186012806086233d6c1885191802648ea6dac1651b69462e31e923081a700e40694abb8e162aea88bc05b222d35f64cd8d7ca15f1d448574b0193622c028bdc07d22f53ba64188ee89acf1ec46b34a1f8db6287a021c2b7008532960098ca492ff1b5c4bf5189888631ea85bd0b7027945fe3b28dec9fcb1b4c7f250318efe40c28b7c38d20d9213e032884e84eb20b413a4719865a1c628b6d2bd17cd4536312921aa29345bc7ee50ad836a478a6aac6291aa92e2e19e8b8a9e37020478d448d8ace123245ac8b5215937460d18dd09333124c4cc4e2385c6388a8a1cbc111e62e5c80b88d894530ed4514513f992a1bc437c86a9039140f64798ecb11b21aa49054d079e7e12ba11ec759207a341c0fe87cf1d9623cc3fe823d11b144ce3549131837e1bca80bc7ff202d44863ff84650e65444e479896111b2137440551118ffa2e5a405c48f0c121a942a4442b8856202c4564807900e43e611b8732a1eb1f6c18750f18fbe3dda862c8b706da208c4109290a17b3dfc1f1805f16f5390630e8e410c4536fe2668dbea10318c430e930f0c31325e5938b7916c22ce45b58b55192e2c4a83fca23052d36be3218daea04b12648014fbd8ffe1c927d7c15b014d34be4328d2e9e0314f429f8f990b5a356e6ad88b69a5f3c044d688bb1a5d3c067808d2e9e3f0e0466a4d2f98b222f46978a5918b134be4348d2f11723162563c00f0026322456380670af6059c32f4f138c86012c6458ca10a7d3bbe7c48b52976f2dfc5b2ca731efe2ac23b1c763150d27ee57089fb16c90de600b8ac70cc9051e589899d16a90406428814710ca04020c2ccf3001e0612080c14710ce3c7c777814718b204041bc8faf0f2e22f45db43799e3e040462c8eef028e3c4c3cb8fbd15222b2c5578379046222f46ab4fbd828e1e5c4458d3c9e2731640a38eef0e9e3c4c5af8b2511763582789ceef2049040662c81471e3e3bbc45e810111763ef2440c00f131d04060a38faf260218c408081030c3213b42748cf32586220422a8f129f7b3ef43cb8d2f141f283c5724d2fa36a45fc3e6888b250634ba819c709152d3ef63a78fbd204b46d4048917f0f9a222c7028ad0a043197c32e81132339402e5888b371fea26d2804c30504b53fd65bb87fb16fd3fa603f922e9fb317bc5384fcd8b121fca7decb5f1ac22c92069c03f00f6034a7d7c14710fe3a727d5c4a916253c7e43481469e0322ec70f4d61962212a46b04269801e09a2777c14711723bbc8cb4efb83d200f2777c1471172452274ece9d0c393b9e4458b689d3b18640898dbc9c8b1a2c2a6865c9b7b19747ec86649b5724043984d8381763eaa57cc0e906b9051e0a3919e958f16a42b049fb95f22b1c4fd8a8c9aef2cc45f18a6c9ad72bdc1c18ac491332b645678ab315aa22645304d5b80fe464a671c455116d337603f80170aae059c3324bc58b7216543784a338ae24c724d3c39f020d051e0a39154906716b42d4849700f51c8603f807d106d1c76317810483e72b745708ad115aa275456f414783e61ba40a380c700a61d3c435883314661c6c390886d0e3a1fd441689a716ee27645298ae5164a2a445208aaf032610c4461838f057e2bf418d8f9107c63afc424846f0ade017c5e24c0f9242072a4d3c82d0fea375421888c30676104417287b323be19744d3866522de06ac1b9928e949f0fcc86d4a339056156c4e9c687237a1972419c14703e6014c3a7878f0e361c2c38e87f5105a274c5b48b11148220cc4da8b3693a71c7402981470e361d3c0f9878f0e1620b46ea88330fea496a4d3c665241a48aa419c8330226199432e81ab0e063122419c62325a23eba38ec053028e1c6c385886d03e621ac45b87b5118638ac66e85550aba1c745208833204610c40d88a4f240a3b141a28b9300ed1c7602988b71baa408c21881b10cbe3b14048866700ee2fbc053470b905636aa218d1bd1e1619721e5c82d23590c7e2d68fe883e707cc8aa4259814a338c332857b0cbd07ce0f987f5028e1c740638053105620b418f878f0e161c8465082590862140c4d38a3316d2290454889d3079528ce416882b0fea375494789d39b1a235a4d3c647210109661ff930119e606ac07f81030076199412c87b303dd10c67ee82b99a760ae21e5c96d15950c7e0f98053105a20ac3fa81470e9e21ac18f9263028e07cc029882b105a21ac18f87f50e9e496a18fc3cb06ca34ec32e865f03560c7a1e5c05306ca274c15c84fd25c24a4a15cc55d1fba4c1c85241f3a2aa051c43582b900a6031c20a8acb134e2a441c28b6904621e7c5728b5314a628544ec874f164a28cc8dd8bdf166e1184218842f06be03a460b873521f224041e58c0f03ce07cc7574c0f84620e141af80e9085e10c466883cb1202181c96c900a934f0ae402980c7082a2b2c0a3874f0f1e303c4d3886b16222da459b84d716a6294c4ec8b250c1a03ac0748d61218a126c3528b9b0e690ae615c91549a0313b48ea42b980a6) (ReplayFast.packedGroup 6 0x10ae37180d5074e314c08184391c1a0dac3098bf707fa016c93b855709e6199432e815d0d3216042c285b11412231c34a4289865209661228296830b19e45fe81c70511035662c88d30dc60354528886910ca10ac0c286d10daa09643aa8b7e84b3221457e8d0b04b1061643486e3030a18c44698cef22ad10ae43488d3030a1b8c31891570856461467748099f0e0f7212ccb6915fa2a447c78aca830b035446986e314a221a44329157030a4c1c36886d504b21d568b390aa8857112c96d4259910a06165928b5f162212a489e40d591a61b8c3aa886908562c9c5aa81850f262dfc12c8b650da21b5406a418588562d5459386e311a61d544348809176d035631888690772012c0c2832923fa3a0c6f0814305fe03d488a80d484b318c44348259148a186430e83b923c613a407a8cf313720ca411f8e828857455c37188d30eaa18c4434850514a21e4c4048bc919de1b544428a7115fa2b2c2158429056e4cb46f4892d07c23b0a677d205148a18748f18cf2901318c443483b9009620249028a4523c60612404c04b0da21b540c292db0652017474147938c620eac3098cef17ee29140818cf2885720f45b489d914e22abc57e8acb142a10a46f483e107de0fc43c9869b085622b44048f168f27187497392c301fe25f494583011f691d5643488d30eaa2c9c4328b6116d62c4c70287bf1c5e1b8c98392df1eee1b54855475590d2390443288d322ae1e4c37188730f464c1c36886d51b7645143aa83b91af22f223aac88520862c44520875509524b6c194805d052207c438b5307a40a4c1a6bcc885107a27645388aaf16be2bf45658b1114a635e42148755095219dc33d8de907de3a943895183844647226bcca71155e2d7c58880b91af1390637188d307562fdc4348613260e455a677c613075633bc3118e4106da0904332844d00ba05948c1461387562fdc3099184a60f44148f18364a5e725ac2e2461387562fdc30951d58c32187497384ed23a94bb617f830507ad2d4629e853b0afe1772582cb4b16a22c146428b4ea3ab02546aec6651aba197a12cc61d148a09648ea46138da21b54309805b19dd461636886d523092fde2258bf6a5d7086439352e78c32187424a80950cc94b8697c8dd905be089296ed1df0cbe19740b1855b1ace0d9296bc30910754b4e1708224a58f1864089865ca3ab187452291e30209466617184189f530b8c5fc4c6781f6319a64bc2df1bb11b8e37188bd192e070a6fdcdfb22e1325e37188c710d21b8c45e8865179e368c8ea867914a2221464b8fa9233246fa953ce03152547564328bcf0dc621cc3ab8b6916fe44ec5bb8ff5191a2c4496391d519f629c49538a9123331e5c8cc8f12a58f0e9c62980d900b14af62ad8662a56b45145b552a784621d7439952939e9a384c84f528f86962cc25f5cbeb16d54a2e0b2845d001e4bfc1ec8e231eed3d3613a801122be3d32934c21300d52fe63f98fcd17f1498e36c8a42a4b71bc44438e8ea4af2b2c4438ac4a49f2d8c924c88716d14916727806b02ba4b1a887cf8513c52fae5bc8b73159a443c54946e390d21b8a48bcbeb08b91d6e3ad8916a48709d45c08f4d0125354602d8cf31aa235ca73dce7b0de2164c726ce4d101d24c649887bca4773e4c15d5231a3aa2b32917c4dd0e6148560ae83de8dc72194371520b837e1bda4c0c98117813c5e0e38f170df51c2e18988488dc71b8c43987570e162abc4428ab11d5609d439c91c1188547b652091c188a63d32440c8811e9a09a413ac27502ca2f627a6c1630a5a384a440c45122be114c00988809c2701f436c873d1485318e2288453011d1cf62ae835084eb20b415a82750aba1ef239cc6d71702156c4158ba70cca34ec7e683d50f71171e22885c68e171b8c439870b166e2d4c5b48b2515fa276450a8a5314b2410c7fa8b7716fe44ec5ed87510c12137c39c842b0e7a23fc7a688f28e171b8c46986e32382318c3858e131f12221c33c91ec98c7470437188730eae3e244438c63242a482c5ac910904d148ae5989109213d485657b9109011d482e631867907e6482a906cb632212024a905d05111462db48848ca4a3831b8c4398757110e2c7c88491c10e172ea438591df9a763f328e0cc6313dd4426228882d1839318e36c91e28f2327e47c98a55014d1b8e52888b922121b8c2d085ab2382169c439875722ae19b47bb815d0f7e198c333888516d22c948218c631c0a1e4458851c18d362dac5938b3916aa2dfc33c8c8d23822c4c3c8c6430f222fcc29a510991721b8c439875722ae44162ad91050cd91b8e45c88730eae442437386e313f206bc0d981b51bce0f7c7c986630832019c0c580a723bd442645c88730eae478c88491e3241642aa884d1092417455c902d2df0fc624b455a8de71f3547f60ee81871f35459e5b08b6b1526459c70187bf25bd478e03e81630cbe19942bd8de71a761a641ee818d1b6a477e8ee856100320aea8eec55d056e01da8eac8851595070e0e18b38a3930a6414a82f904b5471e2c78020a343013475c49ef801e004c4f751998c86012c3cb8e630dce06cc0d48de0a32b003c0098011132d27be00889eea3271f7c7154da18b0617725ddc667237a17a476482bf17750e2632085d71b410d2647988f711b224ac059834506920e24104513f91b2247c4a8913f0ad6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc4ff87e5234921f6021899d22ae197c0b1883917ce010c7ee8ab5080a37cc01e803f136e01e43a48fe10c7d20e6021886510fa20e497791df19162edc03f84f91b4a186431189ab0c6a041443d8ce4976f010c43e92ef10ca322c41c91df14fa26ac43491e31bce331454049ab9a7649b485884970af61a648b989aa94fb4bbc371800b144b004c008814690732f9c32e865f107213e451285a9233a339c0a3483997ce197c434815d02c629f45408dd907ae46ac95790b10c3221ec41c4a7d8cbe05740b1865d17ce3f742aa8147208246ac957487d90fa21940218a7d16cb455c8ef8da494fb010c43e899d933a455a512c08100fe4b5432e499d97ce209c7ee89c700f521f6432804310d24bbc8f1899d0f0621f48ef8de713fe0f5c54088390562336a4cec86510fa477c4ce915690fb21f48ab49ffa5de1b8c0058013002200fc330499da5de010c371800b1193004c31f48398e921d0c183883890fb4bbc02186e31fba18fc3c18661007e1e4e4e388290021198685a924a8c7f13ec9258829221518c63a2824d03da488481a462d8e92288c3a146138b5216943a143ad8e8a16b43a44043808622ec30940439a5e184c4648613118a010c309862d0d7e18c4522861d0e0e33cc330886510d20eb48808fdb05f618fc8ea8beb0f2e0ee4512463f87564b948e78a1b00ca466431f43ad8d7e0eb2383c16303624b8a330c86921021e4c0819065211a27fc53e83d68c63184c462861300861afc6d981130cca058c31692c7237a18c45ff8a0522ad18c635f8869075b18c48ab40438c26232430988c50c26010c8ab88650d8a1b048858869075a0ad443e866120863f6c383487d87ae0f7c0ae86570cb646648a240438086455a39ec5a50a69010e43288690c26010c1d5863110fa410c18487078fe60b8c50d863f9ace2022318c3ab25c64bbc0ae904119de46648d592f91f810eae034868b1569010e30980430c7e21946d18a510c621c1c1d591f30b9649bc2ad86670d1646f450d91cf17fe1efc39e888516d64a9c5b0473d8f2e14f40258885237d0eae3098631008621a4971815d1b6e0eac39e926f0ab61a2c8de90412332479239ed10b056a30741eb8a231e2d1c1e3098631008618fc43288690e0e47cc2e5926f0ab6199c34591bd1436473c5ff87bf1f0e1e5c29e804b1fb11c1e30986310086219443492e31b6e0eac7c387bf239a0dcc4ce836a87570eac903836d24de1c1c6d780748087219439e80430d36342a1d6c44b183a0ad45118c5d06e60dac1d68e1c8087455c30988650e7a21a4643804309fe14045b28fdc808733d4021866110fa410c26582b50fe60b841718a0922c63ed47e04043a5de3cc45db80431be6271c5b28a231e2533d667a866110fa410c26582b50fe60b841718a091f6a3dc267ad2ef1e622edc02182b7138e46f45b28a232465321e30988650e7a21a431880430d1a46f41578b6523e633d49779199235633bc6e54b658d162d925f5cf8f17d5287664383d707be0b6c50e4ce985ae3ed2330c68b0aaa19847ed8ce908b945167c28a17253540be3ae8cf690fb11743628163205e21f421850439c56473c22e91bd0d8a2ad2810c0130022402e0078e589f1f45744428f8796d22d7c5578e0315213cc636286e29e2f4bbc0408cef00f23c4e8b08a7d93fe48548d5476394fa1d8c5834ec3a3ea2d623b1c76316ad3aa65928b5f16222abc7548a909c8310b4134919513de3aa46214e2f9cce01aa706c2d723320f72702c7df25bd37665f382b1054e4bd403c4d79855e27443dd4d0b910a2dac59c8c8d16252d965b2828499eb46f44a18df3176d010e5f3865d24de2ad45db80110086376416f92f899df15747ee91bd1c4647925dbcfc10aba3f7434584cb14362824419850096cb1fd44428b6b16722c4c6af8b60933b0eb403a487da39e0abc71183dc8e7b2da45af8cf520162da2371c69502c64bbc29680768d2b01f403f873c8c63058c2268f93237a4c22309c6e301aa22e4369887c885701fc8f140d581aa31621dbc06700ca1fca1b8c9cf141a292c5e140d581aa455a0a3c03f0076188a06ac0d5118e1b8c0a3863106e2035421586d10daa0edc4348865221610ec15a8c1d234a288c0348555044a1eec8b0858707fe45da215c6310c32187427684e908560adc881886910ca442c21d92e1183a3be41128e4888574b0c8f8897d087636d20a3c0d5118e051a1dbc6d50da225f421d800e828f219406a86e3028e10aa1b8c86922ae1b8c34a86d50da203541db828b06e2184c3cb88c7179e442c21d8327056a30741eb91a507be288c1f0847f0aaa36dc1488daf253207c43df837b0fbb19e4451475598822d82309c6e30d2a219406a88c7028f1b543688bcf2216184c21d8c1d028e454a34ac7550d2a455a3aac8650dc603541b886310f2e2914463861d1e260254971843d1e611a5606a88c70857219406a86e308564b7415b8e5f0fba1edc2ad843b10750dee5578acb14e20dec68b4613979e442c21d82b512fa3f042ae8bbd0f7a051e3df87f50aae22145bc814716c1155e5af8b77133a2c42215c6e319160dc406a902123be4bec7e0897d02ca10f421d8c3d06c90dc606a84390dc60e9c629810306d610ac3688371144630748ab442b8856035421c83a706d6455c8d280690aaa2ad42c48e5f0055) (q (ReplayFast.packedGroup 6 0x2982190c2a906420c2a67ad30b159d2ee64eb8bb899df2b9457e8b5314e2339e7688aae99bb222c8194c3b8dae30ea66dc8291b51323e4138284976f13ec3164ab58c2612543164a7d8aba32224e9c8290f792706332865d030633721d6c3a7075a26fe36c89b988a621f2265c16308a6132a4d5c81b20690eb643a83ac91a7006400884fb1062391a1d6c3a7075a1b5c021863111a6003c22888c518b918c6008915f106218c2469c865074e0eb44d586d7008626e441882750e8a21a412388d29373004c53e49ab874e0eb436b804310f622bc81a487b906201e42758742875b21ec1d38043118e26ac43a83ac9357010c1d388c7002a05945f3800f0cca156c2a689aa918f114477243ad90ca21a4463801100860e9c41783ad0486021454088d39d52221c76148c7874e010c53e84f516ca3b9400944f5905e13d43a1487b91760e9a3c9ce2310c51df631f8de7137d184617f8c5c874f1df446383a6899701f44ff43a790ea219406b86110daa1df40da8163174a1b1403f869b0f260e9c26684fb092a3c74333887b11a50e9e06b86110f261df41d381b502c6455c2968043036601f43a1874904a60a2c265807718ba029c3d980a91e663c72265c55d092e132c78e479381ae18443be81b502c6455c29681b30f2601dc05391a50152155478e866712fb2ffc44285e9164d0e9e1d38d6491a7234c4428ea890f70a2c469888516ee2d7c5888c8f16a5132e2c284ca8f27455c2ae80d70c22010c3be81b51e3a13ac24b85852349184602180d722ae1e4c43a8c8716ca18b437384f70c2225f44dc8865176e00423c9c04310d21b043c987850eee1e0c5db8e408f271b045b2862d0f261b044e989c08f23196c2a891188efb035c021887b0efa321c3c88c7f156a00423c8c04301ae21ec3be8c8710d2455c4098eb106ee441c0ae8cdb0d8a1e4453e855d1e3a379c4fc4ce595fa10a45654cdb96ca274c81a4c878b5616bc3a148d396aa2de468a8b1290f7035c469887b156b058c0da852d22ad21ee02180d710f6234c4328011176e455a469c04310d221ec06b88d30eee2ad48ab8bb72216058c3c880770aba3c748ef87b502f61cec5044ab58086234c3bb887b01ae455c55a8bb7801620a415a87bd0cb63ea44044ab58d8a442a4f0c65b092d234e4f088d28f2306cc0da879093ff48ec1ef49e1808621ec06b86c50c5a2d944e0915713a720a415a87bd18ba157401f49c18d8a49ac0078a7c92870bf417c8744918b0bfc181874490f7010c5db804310d2035c2d585af1d0e1d0c2d386c1010201fc43d88c51b4a286c8ef858725fe26748bb48c58da21b04040807f0fda05ec4ce89c125fe34ec6f382bb1f691a561088b088c6b2a94215cb2d1582278453440d78856010c06b91570ab6209c4e940d78856231406b4377855e1f8c3db40d7a2ae21d406b82b70856010c9728a510c6a106c5b2844d087a058c1ee83e105be07bc12183768c6b1b8c4ff82e1255d035e43a80d6875726dc2ae8a1a81af10ac02183ab25ca21a40328ab500fa1a5479880771b6a06c421e80d7128618d46244ab596ca4bbc4ff8a7d0fce157400988291435250e021842b075621a49728065156a01f434a8f3100ee3b646da841b0362069c4a186670152035c1f08a51190e1d2427d8de106ef0ddc4428b7915fe3a2c549437796ee2b2c5488afd06ee3a5a643ca51044e2ffc4428aff18462b325ffc5e916492ad655a8b6513fe46648204ab5889a3cc248ac165122a2f9a419c74110c510ae21591568c7f019c6ee442b956a10ac021877d1066204c15b8a810e8a1edc5b282430fbe10f431f4beb95e22afc6118aa2956b10ac419915700861df4882804316ca10f455a49ab9a761a6415d818f1f6910ae21589ab00862ede8ab8a818ab6209c60149ab885602044198043176e10e44d585a90c26169482749ab8856010c540865d0cca34ec0ae816500d601ec4d584b909ea125a540c04310ca2a025dbc043106610ac434808100fe11744328a81135605945f38d3b1bce3bc2540cda50ab6477c32e4915922a354a215c83308562a0421e843b00212a068ab804315021ddc3c2842b0c7f010c434863f00224abc969800a950320cc0218b65087a234a31fc86923c510ae4198043085610f421d8b650c7e2a02215c42b22ae18fe02187830eee20cc5db816302ca0f5431f8fdd23be2ef25dbc0430f061ddc41986650cbe15ec2ae91df0d3238ac0c68db500ee18fe0a3863e885720cc0218b6510d210aa55ac16315692d96316805d17fe1d1255ac04310d2197c3328de70af6157434c8a7d107306344048db4906720cc97780430efa20e440e874309ea01ec4e391569073231c021877d107231fc008887d82c64b8a0f0c10903c206da41cd2ef00861df443e8a7d119220e424a83510cca207c0ae87450d320be42c4858110c529f601e803f0e91232632e865f02c618b424a803e90fb4bbc4ff8813125a26dc0ae8c28907334ec021877d0e921d0c40f8a230576058c4348de707b520ce021883925de21f4464807f09f218643118635020a0e9c1b5886510f6093c64588330e85232643e886522ae4bbc0218a7d23be19747ee87ad138e051a43ec04310fa23244328b649357010c9368c8b133b13d45cf48c9a2ae21f4021883925de1b8c4ce91df13fe002c3c188c8933b) (ReplayFast.packedGroup 6 0x4574369886f06a21e642ef86d70a020eac318880907be0f8423e847905fe266c64d829125662dd43308b5d16f62a3c55689f716cd198644392708c63196c0b2858b00f2418c66243ab892e196c2a8906307b10d4643583ab06a21984460897f117e1b4c87586312292106c41288670e761a44815868f125a17643db8ec51c560b440a3807310c621bc22b81a70f020eec6aa8a5b233e23265fe87a1178617c4445889d1a360d0a3d0cb5315ca339c57e473b92fe43ac8a488250cba197c7618555035a215c69080728cc321ac1a883ab0da643ac318914923fe2ad43449203184e18940d889888c63209436988c711d22fa4039435190d645541a883ab10361b4c4638ceb17d201cc27c86230c3218a41f3c0951db90d468aa83ab0e760f9c3698867118e33ac1a887a1105e2454318902b0d1e1984229816311ae49ec831911921620b44311874901b20694113848706ea0d7c92b4661905e267460286608c63197c46481630c611e8636988671afd1cee3699203184e453405281ab09f213dc602803f1ab6457c6eb43e7a2aa219c1f383ab0da62edc8ae868f0e9e35fc3fa882f0e76188c679845302c6235c33291190a820a6c3d5930287cf219c3d083ab0da6197432f8f4907ce3a34532882f0e764a045634a658da6197c6eb8e97035a11148ac80730c0613e431480950c450f9e369865f0cba219c4638be702c64b540a38011105e35fa1d5ca6507561a243618c2717523f7487581ad09f601741c943ab90d6299441283e7075643ac8a48ab512fe13ec1c9874300ba0c143c08857035a115c3db8b9d055a094a55acab51e2f2094875886720561a1c5db88d71e2711240394ab5a1d620945d4865f1d1a06b403943ab94ca20941f388670dae1b644d28697075623042358ab518972094710855d09f60e4c17f88570f6d0eae36b86d911a629944128697134a0f9c4338c4b09f6005c2ae83ab0cc6019c7164c4b989618b2778c771160d3b0e32e86131d851d9e3b38b5c9da32ddc3b28b5e84e70cb4243827305c93b0e32f81ad16c93aa65bb8a9119ee2bf215ec01508220af274bc65f0cba22dc0d684590492412c0394e8d90ce2ede772844711ad2ad65db804f002e2ad43a1874514f6198c24882510c06059c87f886f0776192c0be81388b7730ac71e925313b228545a98b3715fa1bcc3789133038a16ec7464a0f9c7a283a5e1c88b15b629e47f78a9694cb45541f3c3e7104a09d44d288e921d6114c03949a58dae1b64039473f8e7e1e763ce8eaa8e7f27645298a1516a62b2c59b8b1116be2bf45578a91184647ec38b916f196e08b42538bc289eb4acc4438acb16be2abc8fd88dc87cf269440d83e7118e13d483e8453117e10fc433873f0d2207743ba841b19d61e04027886f0be636e41dd8ec70f3a2b2c8ec8b36933b2674009473f8cba197c5f3815d07a20f5496a8073136e16942a690b300d63bec84243e789ea269436b86d911a60f9c81586550e7e2174007918c90bb114494b473f903642b46d782a7064a215c185817b0e7e125a1f3c6d90dae234c4d2881b07ce01cc03c88c102ca3e14404856110de18fa1f3c9a509ea206c8568daf10be215c42e8a650cb612541f383de94cb05ec24b86630b161cfc0ae8a6500d5269643584f5134a1fb40bd49a589ea219c3d089a5118e3a5c3448c270cba2f9c0b192d51d52234c121882f20953aa6962918c9d2f219c4d288c71d2e35fc41789151aba058c469918c9d2f2694463899d1372004a4d2c86b0dae13d443387a11d2e46040bd89a5243e36ba74bc4f510ce1e8412e86c30db21b5c469869b0e9e3a5c6c38daf1aa209a40078a21232a006c4e28963129e00bc2e08d4f1a2a1f044378c43146621344238f250dee0df41028da70ff23f1c46f4e9789ea219c3d086d71062091c74b84fb0e993a5e43386c308a233a427a87a11062177c90f84950cc605743f688d70b16418c1938fc900d533a6815868f0cae0a9c96444f599d221ac74b8351918e47fc7a484f506a13a5e67486d70db237868be862c99d3219c6f088c719d63a5c40d88b71182114c81a84f51d5221ac6744ea98c261972674d035083640ac674874510de36e411382430f3a2b2c6118afc8f3b221c3ce4ce980f60594332859d0b4a1d1c129832f10c60b8c6744e979bc23aa474b4ceb918e0d5c82c844f105e33ac6a84ea9918e1a24613865d17ce058c96a86130c62463274bce8b087e37844338d7f105e2454463887d1d2d35d60e78d749d2f18c48c74e8b90ce235a6f0c6d70db21b0c4358de1103640d446088b310de250e462894307be0f5c0ae91990c7e176443147c796de2d743e38b7a9d0f2d7c8b4923e8f2740ac3478657054e0c942ec879307b5390612390dc9bc33784720843f0d86177c36c87ed176e36bc55a88c50b16418c1eb4e41887e4a5a6f0c8671bc1384e5a78d151615378636188d694ef29dc5594d5b9b7a15846ae80671a312ede36b86d9176d290e4178d5a8beb005c0b28a4302162f9c2fa80a683c3114c0b181e09bbb115490442bd857a45e26eccafd15222b94557831b07c6119a6e5c1c714c136de7cc8b509b6701d41b94daf8dae1b640094c3b987609d46218da98dae20ac4744d53801e004c01c4c3b80fe384a4cac27524c626546218165187534be00780130035342e56a8ab317c6))) (q (q (ReplayFast.packedGroup 6 0x2c446468b3683e71ee4168886282270e7c1b6403583e60d4401a86890cba044c8a6803511860e2a1d5c7590ebe2c321c5c867223a455401a88bf10de219c0f980350d12309c32e816302462e1c1d58351156e10545b189cf14962cc45858b6d15522bdc1f98345015232dc253863b14da462c071838b0ffa3de44b844a78d1221ac7a48602882b221c1d54123a0b2113c2d4921914460dac90383730786048c31d8602875700d41a888bf22c900d6433911d10de00d41d5902b057e199c0f98351082a129c74e86291c7a2da44ec8a53142a2d4c5888b71155e2b945388391196613543c9c8c116ed13563af85c10fee3454791875b1a562efc37c8bc105d613540cc8b96894f1054433803506a210fc4608dd70fea129c3fa886b0c95129e5b48b5316222dc45bb875f0b821dbc7874415a2aa0eac01a902b0cce07cc7458763094e21ac1a88867018e07cc7ff8997110e2c2c5ac8aa915ee2b143ce8709061e0cbc3df87110f2607c420a47938fea375c431841b0b66308c397850c882b1cc439984cd044e1052253c1f3075640ac1a880351d161d8c433866716d22d4c5888b7115fa2abc3af838d15961e4c25381f116be236c10c91231522118c7e84763889e1d8a253cafd155e0e34588835116d21d7c50a8a5313b2181415f88a50c9e2b2c3c981f111b61c5c38a83f1094e2f0447989750f4a1cc426a8ea31f1a067c35e479395960d445b48b110ebe2abc57e8867018e1e4c20d912318463d14197822701b23264933479395960d445b488671bae1fd442a87310e662fd4266822715221056311861924ce04c41484087865e085c14c4035a2aa21bc433835103e60eac815868f010e230421f92ef080a199c8b28035082a3e2c6fc8fcf0fea20dc15586590b5a01ec742864b970645743c9403588c22adc4358b8322ba46cc54d8fff114600d45e8888707f62cc45858b6d16b23a3c6ac8c1709ae330485786f901d61c921bcc165122a0de4332859d10c60b4416d8fb4810f3a2c325844f10de0d4441e88a510d6021a325c35103e6192a3b1c35720b23e4c411882102c63542325c86b116e1fd432540878c961d8c7ff8997010e1bf45c38035110e2cc45548ac5196e305c4018e4c8ec72da44ec8a53166e2c445b88acb16be265c623464b8c963ffc4438b311616357c5ac464b96d22cdc588899713690eae0f983510cba197c08983ab0c964b1c3118629014a06ac04a909d20b24552325c64b22a91cfe59b8b111abe3c3a325c3ab118221ac43383ab10de07cc32e864b0cbe058c96a815d17ce0d444c49059100a106c1ea929f0b1a1534962806b057e1cfc10581ef044e1d8c7ff8991132f1d4c3af8b0693231cd444391368ec72da459b8b1119fe3c3a39fc7630e7d2626410929e900b07cc45b43ab8c960d440f9865d0226197c43383ab258e188c31481ab19e602542d4841487570d440f9865d0cbe192c7459155087e2f9c0ae816325aa0eac008854d1fa5192e1a881f30cba044c32f808100fa192c2238805258e188c3148dd7012a288c181915511d3364c7c54805a2aa21ac43381f30c9623041a88b8322ba46cc6bf87f50f27221c981464b9d1607cc8aa85bb9046131622888b683e707cc46081f306a2219c06386c3098a40ac15f86670da61a6c31882e70c9616ea318c6d90dae18c2325c6c30dae208c2288792898b13148aa46319b5e1406007929e898b219c88e81f31182140475990f31f0a21ac437815d03e60d4443380c70da61b0c36c86d7098a0d5c22792071aa222bc3b186310bb223a40354631893212dc31f85df1a09131624c81f306a2219c06386d30d861b6436b869b13e6494c40286310bb201ac2628daf064a218c3df8fff205a47aa318c499096e18fc2ef898f138a265c3b58e288a0321ac36186d310ce21bc0f98351018e1b5c28086d90c620d5c6a888af0c9617643f8806511d30c944c4464b80d218fc44146318d861b4c433886f03e60d4406386d70a021b6434d9253100a27cc31886030c9623a42ec87f100ca26247d28325065e33cc92a47f18dae01ac3f8815d10c6198c459856107be0bdc6d748e98db21b5c034863f0bbe220c6d7900a91071b5c36c85df08a220240b288e88c630d4436986d70db2219c0f986c310de27cc06388830bb22644035863113120cbc1dd49f39046304413487530125264636b815d0316198c4048daf0ac118c62ec869b24a620140358631009e0cbc4c488230022354a4c4c863116646645d9488386a21a6c36988670d8607cc9298805018e1b5c28086d900ce01a431f85df110618c41de80c511d242b472c48e987b20f5c32d90290575220e0248d53018a466c404480596d2276459b8b1116e22b2c26b875f1b3626d479e88048c6318c42ec806b11064114197907f0e75220e31885d918221e7439dc32f05320b84431463180d218fc2ef91830f39177e00882b122be0f5a0f9c86b03e50eae4e2801b13e6265c441899083e70eac43383510da6467c0f9888b23650eae1a886d30d861a6c1d5866717a2496c8d943ab90ce0d441d586d90dae1b4c856845122be361c049909f001e415c8ca43ab90ce0d445c186d3075612648ae91270e262d5c5ad8b0711062d621d5c86706a22e0c36986d90dae0eac6d78093213e003c8ca801109ae2714695801a8757219c36188d70fda) (ReplayFast.packedGroup 6 0x219c03a902b0d1e17cc2fd8d7f01de0e04055844f25de235c831810b1f1620dc1558ba08157219c01a804f00ea1a3c2f985fb1afe40ac077838117061fd48ae82bf0cce14142f183e7111a02aa1f3c035009e01d434785f30bf6219c6bf902b01de0e0421684c7106d0e0641785dd070103be22981631f2502ae8ae8b7116ee27645298a1516a62d7c5578a7116d22b2c3fb8a5f21f6211c66582370b7216fc978848b095a25444ac83e711fe138405580ee911b228c755870907f6297c5e888871346292c5b68b59158a212475b8fef11e910b62d685a30859131e01a80750cce1a44347863d10ce2e0c04085dd22ba1fb44468eab0e12221c5b68b5915ee45fc0f884c6911b45749388b69148e4bc203ac04f006a219c32e865f17ce058c6bf85a92432288c4468f110c06189c03a88c9106e29347e7837307c2235c83191250aa2297c03c8bc71c912326463889580264a7a446c04f0cbe058c4338d7f0cba16a45119219193a2f9c01a863d0c060e0441b8a4d1f9e4a241f088d7080a4bd403c8e4903e2220c4438aa911ba2b12441caaf11ba2b2a1c0c8c7180a00446a98536801b071c1c0800c809f21ac0274855a0422902027c867223a22bc027473fa4924832027c04f0dae1b6439f8791801e21748aa473f8db21b5c39f876f9b5e4a7a39fc04f22aa219c2288ce88e233dbc44a89c48cc3125471a45718ae215ac3784631806a219c1b9894900ea0e2c64e86628c532254572460f94f6180c28685e180f2492c126851b8a461d12286c4eb092d013e0279154894f38d4216c5350a6e012c3cd441595822e4421543e7945e28545af90cb155d0e2e3cd804d0a71013e318886f009d05465bb8b6916be1fdc3b7404f9d161144027906302173e6c717404f88a23a2c02786d90da600d403484bd0716198c2a8815111060f7c1f0847905620bfc03c83cb224a0dac0858b9314be0d121e5c0c50c7a180a1c5c4511d1601a46be8035097a219c027915d0fda1b6436b86d30d36196c0b2838b092e220c03c83e107a6423444692b724e10e2e25e858b00ce133428f851b0a3a180c0688b830716421c94480d9044e183c39a8b2e871745741c583d705fe0bdc14992710c12396a1c5c47908fe3b1a027c4510db21b5c01a886711ae0f2c1c5856120c6013a1c5c8d722ba01a425e8d7d255e01e40b28c5d10120bfc17b83e108f2364c1c583e70cc22aa21f3ce6b05fe37dc6f28602879712cc275874d092e0bfc3c8438b8f0e0a421b2c7f7177e21241628d30809f3e142ef8078806b013c4338035233d0d46416841511ad00d6027803510ce09d46d482dba3824ba2027c04f117e21ac1c5804f006a1a245d48c2705b60d4451b91c1035a22dc3fa83652446222c5688adb1abe2b521b2c73f16d10b6e437804f0d1200d45d482db0796219c1a8838b009e1a2432e8c2705b64564253863b009200d47ee87990aaa2ea445b805d06ca34848d643658f7e1fcc16e82e105262f0c93842db90ce0d443cc804f146e00d41c586891fba2ea4211827510aa45b47a6899511023544157805b012646546a9909f194a258c4a7801b06fa27dc5da842d03e20a4c8c88d5f05b612743fe83d708363af2027c86f0bc225d41a88867018e00d440a838b009e375c8a483e709fa0d940d88c1e87cf20545d4855b0d2240ac7f2892d0b3e07ca1b2c035071620546eb914906a23a7431484fd06ca307c22a83e6809f00d42f088150716013c45b44ff9fba197432f855502ae24b4811404f806a178440a835110ce031c4ba886b09fe01fc1c5841b229211240d381ad08ae06c45ce8991170e1f8c762804f238a0eec46480c5027113fe4c48035071617844ba835113e6265c52d8ba90ab6270433384ff23ae23042d98c2b236a222c54b8ad5159e135c1878cdd0e22143252dc035071617844c48975102a0d4445b8db91182375420d84551c562e1c3df888b2652484c56787090dda42e24f9c9890bc225d41a8922293130d445b48b11166e135c4c48035071617841a88b6916221d7c43380c7102a1cd4297822700fe00d41c5835116d220543328b9d132215743f18ec5152201dc11890bf159526463328b9d1e0a1f8c19788629313219c01a85e106a22da44ba8ae516a6031c7878b1109ae1d7c50a8a53107a1e8c4528d5f0e6a089c1798989148216345d4880f0cce262c03788c122662bf24c4cb110ebe285452989d9155e230457e8ca703e247ec19482930522010402483a919ae3c347ae8aca92eb00d41c588db902a0ddc2114855806a09d46d491ec900b375c22488d68bc320141c5803506a221542f08e9d11b620ac1b285f312e33f7432f84fd0356307a46dc5e106a221541c58e9d1d16201401a8dd708920d942f98ba88bc321542f087f511b60eac93093210756222c3fa925891b70d4442a88508bc321542f08e8b071620148d68449116d17861c5803506a22ea42ad89c10d1e13fc2f091d690ab0e2c01a842300d23a2c21f8405208120161c5803509ab20b47458415888e22da08aca1516a62c4459b8b77136a135c6cd8f250b821ff428986f7032a0454392438b882a00d434d86d306a220141c584d526411056369869b006a0d44402838b09aa1052402c35116d200d426a92228f4b40b485d44d58db21b5c369869b04ea46540498c8d213d1056646925c8717)) (q (ReplayFast.packedGroup 6 0xab4875870d170616cc29588c30c0222dc4cf87f5244e0f0c143413780b6004401f83932551048e02780270d86309c01a886b0d122ea47ee80b510ce18dc30180a91e22048c8e081d1118606b40d5870d21d622dc61785b3170604043fa85030a76012c09b828786da46ec4fd8f652369048e6218cf300b64ba45208011222e00e401f83930a763bcc3cd8c73011d02d603e882d0642048a013c86f004e013c4338287016a17ec1a88ba92402197a0becabb245a2e7205ac287006a009c25e84c1009e219c36986d70db217740078275105a17dc3008a1b0cb6029c06c84c702fa03cc05a879b234105f626085f7097a177471b817d233e2e0c24c88511a3a0af40258eb8898f0b9424087f305ba0b5c1858227048e09448cf8e6b094f0d7c53b8aca890305ec46287b685cb01745b28f610e990af68168717057a47ec10187cd15550af654887cd15190a1e01a8027097a12cc2608499009e219c14382bd1706129c2fd85f70c020d4432e865f2576470403b84231db2068c0d58101055a22dc30e87f50f5a235c6db82e5244e0132172c13d1b1a0e041ba847909020b940f88851098e34f46058a74898f2d7c77e8a90894f36a41df4423a4be2e7220ac415205a2cbc5358aa715862bd456e80e31a81105620a8aa4857b00d425e84b30982013c78b90eb104a2ea476c8b651ec2492a143c035004e12cc2608499009e219c36986d70db2034c2fd85f7050e108c050882d06420af43cd804d1b6d108e433804f004e126401a84c10966034c14386010bee1b6436b86d3084636dc01c8011056620b43db87bf233e2144816817c884712f425984c102f61e6c3f982e100ca3dc4679917483b71b6436b81db00210a1e36c86d704ea3d344408d87012648e452040d38db21b5c412924b134a26dc28c8c7c81571cc45b44027809e009c0698f170d1e40ac01a82870be617fc0558017082e0404211882b0bba003c29a8e0f0a05108e027886711ae22dc3438449001d02ae433804f004e034c78b886b0be60a1c3478035015604041df85dd0a6a133421183ff258600441f588048847034c2f9804f004e3c5c34782870156040401a83bf0bba14d4266886710d640ac281932507d71fd41f544179b52470400743eb97060cea1e5cb3714e22abc565839119750efe03f855b19110cee39888508157013c01a8da91e9a4704055428789aa013a0b3c3bd0521034e43780d2824701f413a816681a7009c32f804f10ce0d4406981610f11034e01a80270cbe034c78886030c4e219c027835110d6197464e85551fba2ea40918ab502022e0c2818539071600e40088157035a01ac45b820b055a1fd4912417da36a3c3a091c035004e197c0698f110c06189c433804f06a221ac32e8fdd17521e8c21181631afe35447a68d6f2456220415f92e9148228844c987f5104a37f41c3802f00361d943e681230126211c35490af0fde3cd2069c0350cbe197464e804f0aaa3f745d4863d0796180c06980cd1e9a346455a861d0202140c29a4027804e05f402780a103b720b434b41d997162e1c55640a18db23032013c86f02fa1b6436b91ad10ce00d402786d302fa028443581d90db21b5c41682870676005400b8e35004e115405a88d7071618c46d0802a804f1b4c71b8faf004d02d6122894911ad009e0ed8097009e20b443386d317061a6c71b80a70cb628149238a1b0f7a105c3df856306020bdc46b848706ea467c42889a924a616f45fe8e55004e02d41df8b77142a2d7c59b8f55205a1c540fe8bb8804f0d145fe8e55068e0b2c01383bf911633ec56a4027942a2d7c5728b37205a009c1f58bb886770c8471682bd0cc61e6c0268c9d0cc214e2190c06700ca286c3f9855d24790af671686630aba155403c806b041608fc93c4287809e20b443386d3006a05f4050886b03b21b6436b85f914f615742aa8c9d0cc214dc29a838b050e0a0493c91f100f20344064806b0642106c6dc8447055333bc5c5888b1a15076631e860314f6157464e84a681a3115486640a190de00d40278825134a0af40be86d90dae1b4c433886b03b20cec32d8555098e180c05480d1019202840ed806b245a0aa417182dd1bba467c0068447090e0c2c12383be801b2e1c00688991f623db2068c0d1136e01945fc920e898f17e42f080a71c6e3c54128851a867729ec3de860305fe23143c38df6857b157428641d98c7a0f2c301860f019a15742aa89b700d60acc90782e11ac505f636c86d70da61a6c027886704ea3d346c38daf00b6003c84f8a21007e006c4a7802f0726048e0278f4d024621bc61d4123809e09d452080931aa200d428285e310d622048c88c4103fa15c44eb84ad12a23b5c305400d9546297454a8a9f001a2a62027c03510ce013c34486c30c6e309c435865d0fda048c25e8d8102f601fc04085cb0b4a1c3429e88c302fa0764035886f00960cec89784c7057a059a263d15d16ea1fb41ea83d105ca456c0f88bb52239048e8aa8035009e1a2436186370cba180c613886f1e22131c054886702c6230c091852f2239048e75081228a5f2e1c42a8fcf07c20d1489244c78b96169438681330a6d10b62d284951ab90f9e390852e809f013c8aa4381876a376a027c86f009d03be2288e66809f21ac02740ab8026034a03ac0350c4e18f400a85f4809f219c88e804f006a) (ReplayFast.packedGroup 6 0x4032069c02700ea00d426d810b00ca20540f0800d0c0222cc06d84110982219c10587bf01a600540ad8269014e088c33180d9024e04a407987b105322e1c1858227094d034e01a84b30982219c01386d90dae20540698079056646c4125828881b700d400684b30982126436c86d70da61a6c4338027041601d440a87a30c9e11c413a8f4d082e22044ca8d51206a2884520909f0126023c4a7802f12c62e141f9902d068a23743eb87d91e763bdc0fe9112801b1b6436b8867006a009c1058075102a058400686912056076c4358655125a4c9442787b91b0e016c5208d5301b60b441498220801b058436c86d7235a009c01a807509b60034085c92d2481003636c807504ae077c0138815006a0784459816108221b4c433820b10d609a4083810b026e08fc1de8411001a02a40c8865b0f7a491c17f87bf02460a265e191ba84d3056c7844257804e00d431e8603019a24b4916929c83c3216c17b87b682c31b6436b869b10ce00d4013820b00ea09d47a684171b5e28840478d53007e14e429d85b30c7a32bc4c9407590de009c4608074816b012c4cf4075a2aa00d403a84b3016a009c0b092191046208433289152541058601a8075097a130424c8867004e02d4105905903c21a4481585fd04ae0a940b08289116e106c2288269010a00d2152d059004e00d4152845119e6433c87f810d1c1a0de2152d05925de375c08641e1816a416401a80750982126443380270416197432f8d810b4a184c0b1815d0b9a433c87f81e1225e106c134c269155a2cd45378ac917162f8a134cb870c6a476c7ff87531ca238a46bb41e18c7a058429e80a9009644f488e904515123a1a0eec42d0cc901d68aa802710d6230413480b510ce00d4013820b03ba0ab4348902b0ec60a2403a82a51042078444a42a590ce00d4013820b016a0ab4815876300ea0774144826904ae0aaa03ac027006a01d415242ab877a40ac3488667041622542e682ab065e218c3df919905c20b5c1eb82911b72089c15e42ab809a14e427784e7007e0aac1728aad16ba1f1c5b38e03151d0b9627a83e10f3a0f5c20d9122855b09a405a865d0cbe2f9c0b182ad0b522252156c035004e219c10580b504d20ab4313865f02ba058c5f3865d03ba14142f19059010a22dc44a841b1b720f542e6854d258a16945c5806b0a720afc026832f2466218c11387bf057a0b9459a8a6f17c62b22172c42b17d60f2c4d1867f0cfa3ffc6c7902d091612b44ab8a2b00ad0af688e91ef0795077605a8867006a009c105863d054a07740b182570cca10b44298534854b24540b282a50cc9077605a8027006a219c10582690c7a0ab481587630d22199c0ee425788a622da0eec63d03ba22542e6853f0096095c86783bb0152043409e425784ae3a1c3ce8aaf23f62a446048aca855b197432f8be702c64b5415280110ac200fc6a985d31c350a962e6873c84d309a48aa4289806a189c8ea416183ba18f40b04269804e02d42dd4257955a2dec3e3870915f50936025829284171dfc06340b590de02d410586d70db21e4209bc455026d08fe5568ae3166a2bec5648a6f17163352105c6d7016a1b640079155002e009c0b28f8508a20f642b088c10c7d02d643786d90dae009c01a8867016a1264260820b1b0e290471382690e9e1d4c4d58092841700d405a84b30982219c01386d3104601e412b86912056195c2fe8325054a092c14488c11f4a09341de8a0f064a1e5411f820b05210a26228927a84971154125830a84af009c46080b5006a12cc03c825722a90a1e22a824b06e5095e8798867004e208c01a84c109321b6436b84510bbe057415883e123562874957824b047e4ae2126c63d1c2e068e09e899f00960eea05ac6d90dae1dbc43580b522a905f61d4804b051105868ba83bb027902d642e8027118202d48aa413781a246ba091c29113360c2a085cc6f0efe093443d40b590ce44740138867006a1b5c36c81230c0602d406386d30c7a387422888230d36042c4048f9307be0f8431f82b113360bfc3f883730b6614cc1de91c9256604dc5a58a69195e2bca085c6d3006a048c301863d1c3a114436c86d710ce042c90391ae821700d401386d70db2048c30180b510ce1144411810b00f2177c15883e1143a08fc27a410b806a18f443383bd0cb6009c06384511046006424b851d0a4a05f412b816102ba042c03583d3195905f639d9182816b208c2f08e3f092a02d2091c1231e222f4c404412388a203340918f951011048e06685f901521b6436b86d3004e00d4433865b016a031c88e812300f238d42ef853b07c246ac025908d25663a1c09bc88723f6220a091c867223a196c00c8497099a1b4c22886d90dae04dc9039289208a089c0914137899a219c369865b019a17e436c91fd08a2009c4118035026e095c6918ec70a420584085806b07a64b2a0b0c58b0f7e1e749384137804e219c06386d3019a17e422886d7006a0ca40258eb90ba6042c8d58293044e493c6c78b59110e3c3a091c7350e7d02d62868c6f049a01e2027c32923c1009e02780270d861a2432e855510ce00d44358c27175218dc05a815b22da028c0b0860323f21264416817d116e1efc172919f0f4a214205ac86f009e009c3618c27006a21ac3448ba91fba02d443386370246126409b91c1086201dc76c81a30356)))) (q (q (ReplayFast.packedGroup 6 0x492c11282bd1116182c06c8b7715962a4467d80eb14e2092c06d8aae84973d647948ead1e6a0c4437b8d4d0e49089661a8ad915c22b949418ab31fda29e41e086f101d6406449c8f3481b7030c0534061806a09d467a86d3006a09d4454800d0d361b4c173803504ea092c3ab88d7018e0aa41ab82ab10a209a441e823f044a00dc26684df09ba182c03087530ec23bbc445835716be036c43690bd155d018606c828724a630d422a828905ca2f6c44580d90f460a7c84c886d15220dcc5af8395044e39cc18a8ea500c10a7e06c835705ce2abc14f90bd084235ea172c275057b4ca45a942ad90da2a5a134cad92506342451389f1047e137c2f4860b226609a2155c00d006a09d493942a9a4e622a467a883d05ce0aac428823f006e137c26e8c3524a60aa2155cad913e2289c56e8ae5250608fc26f84d7200644cc37888e70ae24bca154cf5d054b222c565429f86ea43247364289812e3bdc03c85eb09322822134cef71af5095e01b8b4d157e137c26e8f5c809b191c0268a348497235c01a824b099a09d4369869b047d092e41686d70da63ac471f8c4a84430034939407587060d6a01ac075117a4474369928f00ea230401a41f396d22d4c56584df0de21bdc67d80eb0cf61c9201ac035001a01d422382e70d3605f40ed91e883c3221c5bb41db88c2076c5068b4f16c62c6c2f4860b0c121bcc08884df032a437a0edc1db0eb249220edc60b0c12494c0bdc0d9186a221c5b48bbf1cba048e5b48123159501c633d8d0f0bd100d6369928f22aa44740be800d00ea20c446086d3088e118434d8609099a391c0ed803510f618443a340358d36182426680710c1630d423087790fda45740bd81e116ea49c44438aa9006a19e45ac8a8b1e520e3c1338c95139907867238ba502ca07ca0edc1db03bf2db458d8e1283b720c45fd88870c1213347ac860b05ce2ddc5888f250b82134c37b81951e2a485c392417d801a34fa03ac1db117201d206dca9114e205f45654075a2aa4474369928f001a076c110850503be20f434d807510da114469f82e7186a18243058f5924a6036c7ff8887169e2bdc5ac8b1b17b61d4c7b38fa30d59036e06c82e716e22bf45b48b5316be2f6c26f8753199e036c56580d106da0dcc5488375073e089c18a86fb14e1036e3a984df01d203ac5cb890117821f2c06d4075801a1a6c0ed883d1a7e088428282e70c12182c7ac925317a201d433c90030de21bcc2b8858f0b8a06545d6407583be076c006869b107a34fc61a86091eb2494c5e8860b01b21334110850505ce2dc45578afd16d22f6c26f84dd04962d7c0f08acb01d203ac5f8807483c31b5c228828703c20dcc03c82ff096a27841ef424b8ea6333c41a8057178225ac5cb85c5241508968298c2a84431a6c36981df22961b4c34d8a0683bf076c36b81df0eea31fc110886d10f607848aa422183be21b436b86d903b6077c3ba882316ca250c8aa41df83b6077c110820b18fe21ec1129154847f18244544225904611440b28c5d07b20bdc72785d310c6388c2be8f8484434554369800d0d3634fc1108b2d16962c1c5af86790bce3a8c3044221801a34fc1108b0b163612a496742218da60d2c00686d30dae076c2288d3f0db2234c41182251bc20882112c00d0da61b5c0ed84511a7e1b64469882310ae05ec110c69b0c16182406c84cd03e6059405380a90bd612a484b41f380f21d3424b82ff0cb60f7a0f0c017001a05943be880883bf003443841db91ae068e0068161875a45520a5c31b152104de67d80eb01d22e5c4838953017a17ac2b884ae8247305c0a58bbe8217137407580e9228624043e880db83f61c5203ac0a512022e5c14f8074814b137c5ed8cb701d224045cb81e703f201d67578bc1203a1bc2038c7870e9500d659580350f0e091c30484cd0e8d00d65a78b4b15463d7c5424027960a2c62006c027117e009c460886f01b640ac0138075102a1a444968ec5264a01c40068867006a02940858077233e048c31380ff0c39048e45b841b034e115c66f8b87024633bc7a78bfd15da038c5c641238c7a03140d1410b80ea219c01a80270416003403880db014a20548158691125a042c76289ec821717342ad81f281b701d45d48071001a009c40a84ff1482375403a800d014b236c0134071806a009c03a84db00e21a44085407190de01d413a807d001a197c7ee8027102a338c433803504160284460808100e212642608123170e036c3138dd70c3a106c18280d9014a01e493c885103e204dc445835d156504de5af87530e2d048e03a827510ce467a06dc03500e2130424c8867004e003432f80751fba2054671820b0142230413a807d0102136c2fb810b1a4222dc032815b0f7e216418280791e0249e4112804b0829034e445875315b5028603e808116ca43aa038c07504ea01f4006865f22b2009c40a8ce3118200d443382570c06189c45b841b055236e2006c027118221bc03a802700e200348158655109d01c606d80a0801b009c06d8411006a003425986d90dae01d426d88150c02042c03881df04d2064403c865b05661ef2038c0db10ce467c0138075006a136c0858065102a0784006860101b6104425984c110ce1b6436b869b0416034c99688631a421edc2408079044616cc295819100e238440dc80d901e60a4c5c384a70dee) (q (ReplayFast.packedGroup 6 0x457c697406183e61d9c5874055806a003402a8043075a3b944188301117201840b080a11c561ef43bb887f23be15f43f9861d0cbe019468c4061806a01f40068055008620c41d68ee5060a0184040816101423f141c94161801a058402ac03500aa05ec22388b7105a44720bdc05516f600d40bd8451237105ee45b882311ad04be00b817a80ab0bf418a882d00aa04bc4548dd7232600d409782fd105a0c5402a88a91bae0c844288287111620b46eb83210202452417d830508362304671808115962d7c57e91bb0ea60e0c1ae80d9183e187427e85250a3a0a4c651908a850f00d44168ce31182375c20d8221064200344288101107a26c44f88a2715ca4a0c5678ab315b60e0c3a98f671f46260c14387bf1d9a350c38a428795b20bec03e8081265a468c43182871e0a16cc63a86f901ea372a190c0a110ae38aa18ac03506a20bf60979154850f01f453e8078847f2b6455f841d15e107ce3b28ef0825f015413a8451025e208c6eb928e825f114413a805500fa02049478dd714460c0c46b88e904ea47a45e8803508a2003402a827503e64a3c46b8dd705fa020403e8a230fea4bbc4638759047e3d6c143812f16e221b45628eab03bf1d640068b1b006a0df476489cf001a1cc439984cd183e401406c81df16160d742ca82bd83421342097c75925de221c6959151099a21b460f8619020a04bc1da812b051e121c0f883e111050a1e3ac915d0e621334802864b0aad08fe55c828b12da29fa0f9c035118e09d4927417b89d2401202ac00d050e01543ab827522390156143800d006a193c0bd81f324e60af441188c119c6214402a888b1046221c56f87df1c5622da02ac60505ce294c4ec8a1516a62b945658afd0706107478f8d8906ba0a2480d823501d2240411f86a511fe23e402a891d11e6027604e811085cb0df4154c86d155d0a7e306872f06bd07ce143803502f6181400682e7114a193c14f82bd107a208c4608ce322aa1e8c154885103e6034e0698f89236a347c80184ab095219e42f48f590d521a9461a888b1f46289c559822b11ce0e0c0588965059f095c4e541f394a6276450a8b5315ca2d7c5658afd0d4a1aa43a98e4d03e50b064c5880e857b00d40bd835122a90aae7b38c410ed20b2c4458b00853f08840bdc03508a205ec41188b684bf221c57e41e1999e20d479341db986a406447982cf1fbd05ee13a828702f6493c3ac91e882f70034143827508a20a7c12f870f05ce493c1558bd102f62db457b8275001a292c7ac8c350e1e00d422882e7182e13143fa922f136a08940ed417ba49e078460b87f713aa34ac917817a8557118446b417b9eb230d47ad822502f6182a12fc3c505ce45745c18c35249e2f4446b846104be292c8e98b1b16e22db45ac84ab11461c543b490191731097e0f08c350fee2efc443825f16bd0a7e13a817c85131aa481d42878c0a00d45db88c722aa3b941828081014231bc62542578d52181c074873504ae2e6a12fcf5b1a9e1f0466781e51092097c162831d11be24fc7948269921a081a12bc4a3101509467ac8c35169a28fc56c82570c12183460b89e884970dac4d38372844b1aa44738b9712ae341c2f386eb24ca3aba0f9d22f1eb904de64e90d6822b137426f8bf10c1504461f2846705820f3202ac8f91222015433b85e91dbe02f40f28ca680c3005c3a68495191100d600686d70db200d46d7805b001e004401f806100860eb41c9871080c31b6436b8035002236bc0078a210da6427c006869b1b0e018452089e7007235446ea4039812600344f78011001e258c4a7802f0072023c08588c10035042e3ac8d150bce275c2b885e90c16182467d8ef70de603ac26f81710e4a042c80b80068073024c008800f007e258c4a7802f007217a4801860b191a182477b8bdb0de244cc24c89d70ae2465426f85b30a721d3c063801b0216001c25790171d35042e07484df09ba03ac5cd87591ce6042c3ff873280c300d436b86d9002236bc007803f00b60e4c2804035806a0184088800d008620b412888750e890446088800d0d361b4c36b86d9006a09d403080431172222c56c8ad525062eac570862d0f0634545684111806a0184006804301b622f413a8afd15ca2b2c548841d06fe22e4006804316ee036c45e827510d2376206dc78519b5018601a82750da622a401a811506ae0aac13a80db05ce1a6c17280610cf2222c2f486090c163d6492986f315ba3bdc26f8195022235ea030c69b006a003403080db04ea1d5c155811505ca230423082e716ee294c5b489d9142a2b94304860b099a137c26e80d9050e316c1b38289155e2a44794838f1d5a04dc33b8e93207a0f2496c413793b217bc4e64115806a09d436988a9055600d413a86d3001a036c3ab80610d363bbc460846105ce01c433c888b13e22b7455985e90c12182c67d86f309be03ac86f407196ee294c5b489d9142a2b945658759022a1414304860b182e13745f880e901d607cc48088ff0b7e089419e80710c1213743ac8c170c16042c09b4225959627645298aaf06fa3ca41ad88f3078e07e444140db806a036c5bd82752371036e01a86d304ea22a401a882d0d36036c5d58f1481b70aac01a806111820034230882d04ea0b9c36c86d70d3630d4304860b1eb213341c9862d243e089c17f874f0f6e1ef43df855d0cb6) (ReplayFast.packedGroup 6 0x1e8c02a88a50c9e01cc0698257089237546104257807222a4039800d0006193c45280550f4600e406988c110a208842308eef029e222c006803917062144777814f02f630d4019803500061e8c3278a5316ee2b2c5af82891ce6076c03888e7172e259412b860d09ba373c68683ae83b71ffc87c414f95ca4a0c2f48adb0ea634dc57081770555034e454885124e6053c67a927301a602741c182a4813b30d4152803302f60a2420e8d890116406c1ae8237046a2e5c074891b013a3b6a0a7cabf16961d4c0a740d395b226c44f88a2715ca4a0c5598f6f15b6064c3a985e90bce12ac7d1817b068e0b3c2128b9711fe2f040ed8bdb20a2034a1a3c76921e901ce00680390006015401a90eb104a01cc20d84492292235c93988a9068e1d1467a822706960cf4167835180ea0a92167cad91362289c572928315662b6c1c182cf0bd10d2e5c38d5706b62e321a3c8250efe1e0442b84fb0f6e0e4c0f6c1ed04a50b0e8758825229241a2128d0eb104a115c039423f9fba28240bec66717e5053e5a68af1047e09441c182c282230d7407488e303e624740a781108073000c02a8035001a00e40be82da8073000c02a8035001a028401c929302fb20ac2ad8ba70cca34ec0ae926881430d5c2278b810dc6354201cc003006a00e4415897f1afd00e60be8453087e106c006803500aa000c0448a411ae6003c00980111442024c631894f005e258c4f380390d4a0d1c6bf80a10fea1d641a5434788a6290400685c7087e318c1c1841b203617a400780110026258c017894f107a43d4621835110da220213dc2130d3105f601a92ef00061b8c00680550112490c5c088b713de29046b98013002228843fa8815129e00bc00d89e712c6235c3ac85e708c217a479f922f1a1a05f438781e110da310a0bec00d13de1d6452083c5110232948bf876904f6228a044d0eb104a114c039855b15021a1c4984003a23a4554001808902fa00d44608445116e1c849778347249e00d445b82270fea0f04443837916d90f065bb83798eb21cca1b2cb830e66493a1a3c44520aa326a044c08922a90c8651481e904b50226947800d000605f469f8321011223048f34089801a000c0be8d3f064211845e8834710da19e44438c370bd2493c755803302f6022456280bb01661d64085837d0512272c30387310e6a1ffc11a8edb0faa0fe445143478cf220f48ae8b230bd2221c7ff88a302f62b145ac8177051242bc62084ab05960dc2190ca1516a62dc45b487930eb20c820bed15502fa00d400188c11afe20bc01a843f00aa21f481042a18eca1da20bec17d000507ce47b88f311c207cc0748f7a82fb05f48aa425f868a0d1c1f4850e83c33ca4764913f0bcd05f601a88c100aa10fc6bf8161905e21f45204003a23a000c8aa40b188ae0a1a001c00306ae015401a9059089e235c41081608007455494792571902097c0be81e1016247a4019800317a219e42f48089110e43d4052c86d1551000e01983c5006a193c5298b5316e22da41bc80a50782106c1e3866717ce4b140f18003046e0d92001c3830066294c5a983c7051205ec61a8b970006244c4948eaf0bd612347dd82a110da1eac557872b18450f1e1c185e900060b0e11b835a80070e0c80d828902f630d45cb89071eae2f8c0018005017a41c476d40a587062d4c144817b14a600cc61a83c5006a193c4038b97122624a41e0841b078e17a42f586671d5e12345f392c51f76078c15087ab014a0aa2150c2a10586119a1e3c383203605ec1448807172e241c61a8f5717c6000c91780a501790f0641088b686f3015401a89b9148102c60f080b124ad078637e8afc8163493c327803303c202c43a991ea81630e0c61a8c1717a219e480185e9110e292c5ac89831ce63e8c254802101620b3e80d835081630e0c33c8fa31ce6292c2f48289084a3bfc1b8892901620b3a0f0c383006630d492783c523d200d45298b5316e22d7c0bd82890ea6333c4038b9711fe07840ed8379104222dc20d901b08ce3b0416287cb0e290de602a803514820d9e26581630032357212fd155251e00d446b881b116e106c0be825f06f23b844368227170e0d9c443835b15890d9e1b38afc86f3015440d8035116e114c3a7903508360de44438b4f158a2d64703876d0ed629b45458b0b009613bc2e690250a710de63a78035103622dc20d800d15962d7c5ea8e070ed629c4588804b09de1734645853884bf003446b817d006a206c45b841b190200cc61a825f14962d3c58d8b7115ee2b146b585e91306406c554835110da2d621a8ce731f462394488835d17c603a405e425f84be05f401a881b116e106c1a88ee1110e0d9e1138acb06cb308c1544351806a206c45b8453078a01545e88887186a106c5298acb16be29041c18289199e163480d83510bce1c5c38985eb059a3abc4728b97128a369c233834108010d46254903116210d2e9178f568643221c1908aca814b05ec1448c351e520a7c3d480a5046a0d648388eca814b30d439a8607014905ee26f817a864b08dc212835a86431fdc7ad8c17245e2efc4ea8c35051208dc5f88b970c16243411287c11a9e3e841b2431593be119a17ecf5b186a2124423901d13bd0bee12490dc850f03dc08941f391fe2364074856882f71a943044033806e00cc30689fc82c321f46a840a188a6))) (q (q (ReplayFast.packedGroup 6 0x68c001c009233e002402a8035000600dc04e82da800700240018055001a00dc16d882b0ab630f45c08739180605740b283d5004e279201bc00916de446c004c035006e000c004831f001a00e461e8ba9077e056c13d4039a2aa002600680370006015401a80090142113c82c8f83104216a42d685a311ae19743328c1f0c32199c0ae80fb0d3219342c2803910da00d402a80a1001a34fc0638eab110e325453640c78aea29c201cd0590fea0e2c1b282271291002601b8035001200e404ec82b21e235fa01cc0370006027421f8dd7104247a40048039000600dc03f8035013a10fc97790051bae20840068f830b5219743338d3f10da493c1d58c1f01b219940a291251dea1fd42c68f5b17a2031c6c8888703bd031e1d589d915962c4497883c11e8a0af468a409d8006002401c8c1f01b200dc04e8dd71042235a04ec41b10da36e47a2925680c31dd43a14039806e000c02a8035001a13b42d685a509f213cc2cf8dd71afe1974332843f018e34ec261815d00721fa43938863041e0cd2004c03700060034004882b0ab630f45c08739180605740b283d500f6009e4968bbc801300dc03f8003006a00340048061087e375c97787f5104240140134061800600d40048619183e0034645803700fe01544388b9f0072005408290050262049404e854d0cba160403085b0813b393c1aa8dfb0d2901863fa8821004d0026004800d006e000c02a8035099a13b42d685a509e6167c6eb8d7f0cba199421f80c71a7605741ea80390d321624431833510e208340f78227249e265c39a4009801a000c01a8c8b006e01fc02a8f8309f220bc4ce843f183e18646bf8039002a42cc0f481050e8621c409881250f920d541e880088073015401a800d00f62f9c69d82bb259a379c7da40378006015401a80710072470404e8101006e115c08180d3183e1874030814f030a145c1b683730746120c12a81b703d2055c4e8872680c3040c60f84cd08ae375c40a83ea806f00d4001803900aa01c48e0809d006e053c03084491bae040411081e11fca30b43d681ab0cbe21b43338b95111629c41bd8aaf03e202e42f6872683c3000c01a805500e200e400691c1013a00dc03084491182375c3fa814f0442133443681e1254a3b9c112c7590e6107869418b94829f470400680f900e6307c4b882b909f9018601c8037013a00d402a800300e24704069841b229206c40d68c1f0cbe13f4436866700e608845fe87a1192a17c201bc0030072003401a8c8b00aa01c48e0809d00c21124460814f030a0ffc6eb87f517063284230819310a249cc19d8037099a439c7f28c2d0716051c2aa80d90356197c333869902da063c0c68bdd03c24a944458f5b13b22d4c5658b5f06f62abc1be8f7b1d9208f20f0cad915c22b6c57282ab228d0616006864d1d39053e8e0800d01f201cc60f897109fa34ec7e690a480c3027401c803500aa000c03891c101a606c460f84cd10a201843fa881520e901860068003006a0154038803901a606b432f86650aaa1a640b691c1229202740d88c1f09fa01cc531822110a2141433384cd100a20f40c28adb029e1d4c0304185800600d402a80710072034c0d8861d2382452404e8c1f09fa01cc531800d035a197c5fe86650aaa1a640c6841b0a4a040494a81852616222c8dd81e1041a1e820f0c351038e089c478846c830b45247078146829f268c5fe8ad913e2289c5678adb15ca06141d08d8f1f461664179822a813b00e401a8055000601c48e0800d21d62094128841b089206c40d381ad100a3b8c30e86650cbe19342aa866704421a640c6809d10da3c0a04ec34b24aa089c830407381f24052030c73115b900e601c9154804f47a48ae8061004e4c0c4238887255901c60078a248073000c02a8035122a0d9c51240038072000c8cf404d8ab630043438e2104521d12001c035000600e4026882b1702156c03f86870f7a3d4400a8c88809b003401c800300aa00d4026807104a201cc22288c1116e1fd4939810110a20274994867911163dbc0a78a61192a0ab20a7c3a51b1502765a98ae514822ddc3ac814f10da02720a7cf4b0e662a441139188813b2abc7948759032628544ec8a530e1e027433b8d8d14e248d41c880b900be345c24c825f07d207c46fa8310813b36347ec4073806a0154001825700e300e44548055000600e4039804d00e202742248dd4813b00340018039009a01cc038803500aa027493988511f12222c460846115662b846e786790eb227c44d8870f1a1a48bc0f082ac80e300d402a809d001a49cc2308c21118200d44288b5316ee05ec3ac8acb13b2294c38788b70fea48bc03882e51d7901c65bb8759245e2d4c0bd8acb15ca28544ec8a53085e462c1128070813b43ac4128f1280e7000c026800d0072015401a864f115249cc039885101a611640c9809d1f12222c20d8851136227c45138acf15660e0c4368db906960fcc57c916f068608dc11a904d02f63b6a04ecb5315fa2b945658383013901ce0018039009a00d487582c30836089c436834a809b00e4001800d00aa00d40398251054a111446088b70fea214493984610202053c4458b8314822d7c0558d610e661334113823f23123634026414f829e2b62152c03500aa000c03982578072034c8a484a508ae3f52069d077116d01ce00680390006) (ReplayFast.packedGroup 6 0x106c41288c3001a2b2c57e8b2515ca2c441c18d5719a6089c06c8c490e06197c7d38e2b0f7e32445af90dd0245009e0048003117e230c006801b0d8643ac8a4841b0dd2009c5c6800d00061ba400488c3117e006c36190eb083645240138d1f24ba0e0c00186c321d6452420d88250dd204a41ad8be301d6089c4458f5901160e4c8348d351d9a1d1426684fb0e9e18243c38fe3018e29e2013c82515962cdc57e8b2514a6285457283831e3e355c669901b044e03ac1c98745099a13ec30487871522031c6a685911f21006e00186c3001a09d40448f4d238229044f7801319e6003c049808f1ae6258c4a7802f003600fc3ac8383183e427c60b80270f9a1f4c76a889d224200cc20d8427006a2e5c3fa8953136a0772019cebd08ce210491740278eb2305c1c180030dd2404c013841b084e00d447f87f512ce211c4da901d0b85009e766835b1da60d7411a80eb01d22e5c76f86811781002688e8033001201540b09155000622fc5b6800d163e00e4361816502c601c4058810716c6009c56285ad0b4a13b46eb928d1616106c381861d199a03645ac8f450149053e00186c31a023a72083c0030d86053a058c4f91f06113c013405580aa455204ecf6f152e29840588ab280ab000c46188bf00660024361809d02a205845b68b630eb201541ba8d6b193632ac82c4055801a2c7c5988003117e2db43ac88c315ee292c4e7858d0d861ba4452864f00aa45743e687d50fa63b5444e9121020e068c47b88f3158a25544b99059030a1fd40eed22f095d041e57b8ebf01490156598875900fe000c3618055158a113c82c92ef0fea1ccc81782271516326c1b983a9020d01560068b1f0eb2292c50689cf0b1a01fc80981dd0cce1a0c340889f25fe4b140d1805503c63b4c14f842701d20d64480873483bb404c52589cf11460fdc1fa81a3203a127c42684631d79068e5258a0d139e23cc1b880eb1f1906166468d59033e1ae20a8c09d105e000c36188b7083641642c6807f118622fc006803300121ba40b08b1f139e28345258b6d158a2cc457b8d6b20363b4c0c286670bce068c82f815111422c2a0d1cb6d22ba2d643b284ab06ba404c0758370830b20bc00186c3116e106c80d858d00fe1ba497f92c503c604a407180e902a21f4c340849f0bd21c2465a41519da62f04490815082c3221c0194151811604a407580e313be072c23641298c1a3c841b0409d801200cc4df90208067002400186c3117e230c04e812900720f9c520915500061b0c1f381650066053e82c85a90b5a4b44946403380661334013412996e218a45bb8b7116d21fdc3ac800d0e66089c57e8b37164a1cc426e9165142a276452980030d861ba4327814f1596113c82c8c9b25de20dc39083730b46092c0838aaf075219040948a911d521c347a587c51775053e39984dd09be201c08a8f57084e242204ec09d22a904c600186c3116e106c57282fb02472a4479782a8813b0024091809d0072058c0b28a4109f2009a091c0030d86113c0b09058813b002404e88b1105e29040b180030d864b8a04ec00d00062c9459b88c315fa2b2c1c188bf16ee2dc450a8a5300121b0c37488b70836114c80d8a410b1a0d741ad8be301d6089c0638a91218e437404e40c7863608b478c846c813b2c446428b5e80ab1d649178d0d1ae2211c451901d0d06305c7ab842703e50026004911c8073000c361865f03ba3852004d1550072115400480030d86338c18187f51dca22fc7c583e100aa479c00188bf001a002401c86c308aa3b9467187f506063e2c1f0805520de230c4438b1f15ee2d8c5368919155242644368a8b22ba40ba02ac00320de1b0c0068b2516e22ddc5388b690eb21cc426686190c562c446428b5f10da017c5574039a2aa002400188bf00fa1b0c22888c725de375c3fa8027099a00e45b6822516c500e600188bf0d86231c03e800908a24bbc01384cd110e00ce5b88b6916ee1d64695402780061b0c60f871d0c3100268aa80030d86009c671830706061fd422a8009118622fc03e92ef1f16326c1b983df04960f841ba80d9028a45ec88e800d0066396c0068dcd05ce183461a91251ffe182c77a888714962db460d8a8b0eb206647a5890080672c945298b3713b22da457e8b77155e2a443ac87311dea137c26e83c10c1623bc86d4027a23a45549479257001a000c37488bf1186002469f80390d861fd4013886d170e30d417380331ffe221c5258b6d15ee2aa43ac8cb71de634340598daa8067000c361864f0dd222fc461800d001200e43fa8d3f004e0b9c4528a5313b228545b48afd16ee1d6439884df10da2abc1e08cb71dd60452013cb830066495c61a915d004e3f3c1f088a3110e1a0c3408a4b16da2d6457b8d6b16c635c49178c1719da0092013cc3514a62dc45b48afd16ee2d7c0a880ab190a305c1c18ccf0246009a01ac035000500e60018451006b1b0c45b40278b863e344b3400980061b0c46391548007000c4328003006a00340218009104a22f487588b9075a015401b8fa719be009c32f861d007221fc3a24027801a000c1d68055006a010c00490eb104a22f445c80371f4e009c3c187450cbe00e669d91df04521eda01bc2510ab636943c68c8e804f003400180350086002441283ad21d6452401384fb10ea1d0a013c00d075a010c45e8a428013)) (q (ReplayFast.packedGroup 6 0x1dc5c484eb019614f429d857f024b103462f806a81630494058814f011e068c03f81850255068e02583b501621e1c10d814f024a18cc31e86410c8633cc27781a3081a08840f0835484431e1c10d8cf309de21b4641810d002e132429c85cd1199068e05887870096068c0ef421b848e0c9c14b412b824a02c43c383b5009638640958355024633cc07881b100ee121c27581e184e21d220efc4ef03bb172429c41a3824a02c40a7808f0f0e0ed40258e190256190432184b10a2e00ec0458185024633cc3a1881d11990616201927c829f02c43c38125076a06140a78354830b02c43c383b5009638640d1840303ba0c9c138818483bb1e1c14b824703ba11240d9871e83bb425404241a381621e1c1da804b1c3204ac091818504e2121c45884490109061681c8cf301e2366403b40b1825618cc09283b5016206141aa81a3087e0f642438d6d21fe06ac138824a834702c41da8641024a18f4319812b009606141aa80030346121c1418e0b01132c9459b8b53168e19a434e80888347000c3498355042e2f7445988b1088e1124222847519e643fc09481910a62148c03585b10a9e45520c2c0b1000621b4319863d0c8203641f08403118205860b08b3716a63eb45a34161997e34da0a8cb4511122dea0a7c47d145102c61da81250c66190406c80b106aa100c5e78e1f00b102c606c86410c6602c40f8821b02a102c609583b500960ccc3ca8e83145207a4094840d041a086c0f886330c8203640a7803b0962054402587950ba602c429c414f843607c4319863d0c8203641da804b01e605443ca85d30162053a0a8c1c3179e182c02c8dc316661d545b5414f841a086c29c84990826161c2c2814f0666218c14b830704b5053e6d18bcf22ae179c54e8131997e19a45a3412982460a5c243836904b5048e040807d064e0a5c02e848682230ed40258b890a7a14ec0e9857f020f1034871806a81630ed402580b101ea13b427480f9007631ac679409384b6020403e80928163133406c80a58c1a070a050c03b021a027610682410529024e28180170219023e1da804b0f0e386404984ef09d6278c045808f2155024e1da804b0f0e38643a487430492024c4f1808b0c5a209c8ab4093876a012c00b90ef081a0d5410b827100d6074c09c8b89090e18cc0d8810c811f091c636408b81e2073c17440898bce35a437884991b7d01c68238e1f00062b5a02ac8af116206da01bc003225900d60cb819506b900be1028bb4804f3ca431c401b90de461a006cb271f562d82004d1570007000c45d8009001a006c013919e803700345bd91b9001a002413a82da801b002400188bf0036009c95280090036009c00188c3005e347c004801b005e222c00640338b96330a006c0090036009c00186c3117e230c0178033020200d454b838d00120034001801b005e230c040802700fe1b0c5c084590836156c54b83f306860d1485c90db08ce451c0f880a9037229e418683a905320a440258369218642da019c081004e01fc00186c310562e0422c841b006e0bec436888b14f2293c54b402f8006230c040802700fe2e0422c855b117e2bf40178033029e1c0c94640338066000c4618afd0d8620ac72288bf071a2abc43682848067003400188bf11860204013807f0d862e0422c8afd005e2da459b810115ca2c9420d8033155e00d643680030d86391441588bf050900ce3ac83e31ec60d0c797808d14e207c4548830d07520a64148804b044e315c588402f804e20ac04080030d8604c401b40278ab620ac00186c318064b94332932508b5006e00188bf0012006c01392a50012006c0178003004e230c01a8cf4805f000c3618039005e00cc0818070806b000c36180090036009c00680351116003400186c3004e00d401c802f16d22cdc520800321a61fd422b800d164a1d6450a8a530d861ccc3988055044e133420f8313045e42fc11f808d1522276c557839d07f9015600190d30fea115c0c986e9114a193c60b87331dd6089c73e4035807200bc1ab8ad315ca2b5456e8f6f006a434c3fa8055071a0e5c04e40558eb23dbc0c98a2713e226c480d8c1705fa1f4c44e8314807320b467140358eb2289c4f888a5083622dc3fa882d1ede064c60b873305e2098a017d0eb08aa0942013c0030d8609d4050401b8006230c45f80090036009c9528003117e230c00d8e55000622fc461801b19ea193c00680030d8622fc461801b005e00cc06c80351116003400188bf1186006c32786c3005e00cc56e838300061b0c6de855d01b20d741af841b044e08c46eb8a79105a1ecc7b78f0b01fe48cc0a340358706334c572403380061b0c6248c1f0c561c0c7ee84fc805f1ba4452802f171a347c44583830dd222944d889f1144e2b5456e8759182e00cc1ad835d1d7a08dc07584dd1dd61822019cadd0eb22b5451389f1182e1ba4452841b084e1094775860b06b23712017cacb16d22cdc57e8b2514a6276450a8ae50eb210741c1901b1aae0d7411b823501d603a448086091dd635347f1922f022215cc66340278012000c45f88c300364a940048003117e230c00d8027005e2e3400188bf1186006c0178d1f005e222c00680030d862e8c0178091070643ac20d88c315a20d7406c8c490c5e1c0c530865f1fe23e9c54b8e2b10da1efc6488ada805f000c3618ba321d6) (ReplayFast.packedGroup 6 0x834067829706660c9c5c180d513b6263c03d8ca50e29035625880d50025033e04983b5002202a417481cf01e6041c025803d0962033c02e80d589ce0772067c03f0c86190404983b5002202a417481cf003a09c405880f3020e30c405288cd060e174c43187e122ad02c601f86330c82024c62d80a501020c1c18280a1116d024600880a901260ed423f82e8803b024c1da82e906aa11ec514401190da024c02583b5002206e409c80c3007e18f431986410162133404880cf1b462f3c95a85e923a219e43768b5f16fe3fd402c801d18a9033e07983b506661e5474180871452006477d4091807e18f432080031dde02440868b2481233bbc086828b012102c6008803f0c7a18cc32080b100063bbc0868b151ad22c5a058c6330c7a19046d181c3179e17a43768608802300fc319863d0c82004426680b10006368c0e18bcf0bd2182433c913a802321b401f80f5018603cc0788011010218cc31e86410c86024c1da804b019e035414b80a5145207a462d8087119903d607980f10022020401f86330c7a19043218093076a012c43682e9019e03540528477186103ce04983b50196074c17440f190da024c02583b5039e04e403e803f0c6618f43208643019e035451480a5069e110c6ba40d5819e0c3419980b11706000c6d18bcf256a17ac24c85e90a72474433c85b31fea212a052c3b500960c8414b4011807e18cc31e86410c860ed402580110186003c4368107064e0294067c0530161029600780a1052e017451182ff014a174c43185870a710296058813725de45543c687b8802300fc3218011014a000c029910b0126012c1da8139064e048c1a78a28814b00fc319863d0c8202c2043c3b50096021c052806a8023012c1da8011007e18cc31e8641026a21b408380cf01633bbc058810d1cdd033e3208633014218f4321804b0006014c05281371f8212c432e85810a7102961da804b0666174c7418539096200f201fc093076a012c09f8c7301e60e0405480cf018606e40e780a501ea0044080803f024a03c400180d500a60442092c03f01ea024c1c081cf00960ed409f80cf0f0e21b410d80131469044675c853b16a215fc043806a807f024c02583b5027e030c0528381039e03d400881010372033c05480f318e600fc275849501e2000c06a80530cba327c75c41018c4213a496140f5814a024c847810100960ed4049813f019e02a40798c7301ea000c06a805302220cb403585c90a7e126409841118202024c0258c73076a04fc067800301aa014c06180f3052e28a40f4803d042e139c877806a820303cc025878709de14f42e4806b01f7085c1968a2881eb024c1c081b900960ed409f80cf015231cc078c1011dde02c40868b15162e181c6b440a581260e040dc804b076a04fc06780a918e61a6c0528e630f0e1e5c0298eef016304343798cbf164902960498381039e012c1da813f018631cc0508011261a012c0498381039e31cc0524011841a05d400840a58c3e028637080030dcd024e0508111014a03e407a80f101261e5c02980b101e605a407d83b5009604940948327060a0a3c38c820d00d600ec258855325ed04a6679845f09da100c1ee82af056e01ac01d84b11b8d04962238a4919e5044605080930f2e03c40298f9d087e4552079c3b50196074c5c440a1814a03e407a80b1076a012c05080f309d214dc87680b1076a04445c481d3020d04461da80cb023e0492079c03b041a05d467984ed0a6e168452240a1814a03e407a80f101261e5c02980b1076a012c050811f03a603cc6798107096200ec106817481e729247ce40a1814a21bc049878f22821e5c07c879501620ed40258b890196049425891f1041a05d46798a49119a1b1c05040a5876a03cc07b886f022202a4065811f025204ac0528499118604c62f58da28257172c2e88cf308820492052c04b016204a406c8537099a0292094c111015221bc07880930f2e014c06c812a822321bc07880930f2e014c05880d9076a012c0888b8881e721bc07880930f2e014c05880d9076a012c0798ec7022306e40eb81019dde04a4777810120ba2cda080c60d1f5a13345a38cbf2006372437c40538006014a079c09301e202c406c83b5009601fc0e781b3171202a406580f3099a147c281849502620404052c8c3014904067998b1505162c640808110826306c40d990ff0e1a49fc7778ba5021a49ca079c1b1024a02a406c80f323e212c429b85d10b0215dc09840f3836204940d9878f0f2a036400c80a101e614dc64e8581026349fc095ceef021a04a658a81119f5a2c5a086c1310bd103ce00c81b121fe036424c841318ee49fc07983e108060582079c3d90bd649ca050c5d10a6e31dc386409381e202c4025809300fe03e40e7886d04d6028400c8a38814302c41da8093039e2e2407880f700960d4c8e4409381e202c41da804b021a2e24088809319e613b427380a1002a03cc12d8485052d024e058811101e20ed4025832714520a5c1068245012603d42748617028d043607880b1076a012c06780c30196047c09591f1025214ec27384e919e60434193825882570064106886d18d2004405084ed146904a68f884b1081a01ac196812881e302c41da804b0f0e086c0788cf309de044429e80c30b463144626810c81e31e1c1da804b1c3202c407881b1039e))))) (q (q (q (ReplayFast.packedGroup 6 0x14b48548c0281af27440ae82950496000c3ef87e7173a035c3f29063119d0a564e8815d18521f9c1268295009a388c41c4295849a156c332818302ca01ac2a5804c8393051c4138084810f18ac043414f8866200c45641378c12179c37986f113ae07242c7891f12b2138a02dcb77026e3df201fc03f10ce2c8201fc5e300b62de491483a7007d016e001805b168504de0018cfc80a30a6414a805105f20ce40a780690f763cb409b40f381e62d4a161c009057738cc15d8b70857b10a423342bb91262d1a15cc82b105a051a156c243182903f6053804c807703f401d42aba1062b7c44b8b40852f000c14b42a581b20db214bc88515250a3e243828f05a20f5a147c33705ee0f5a142c6cd05090a2e2d780a0850b1b3c0a34283902e20640a3427b8ea21ff413cc2c9108d058603f816084eb0a342508bc084e7209c6d642718f6e1ef42be855e84d71824306869d1425098e1d18c5284bf112c4af425990ce2c9a01fc03f1685095e1ee83d7035a1172128c6dd028d0326064804c849b3f745f3804c84970adc1ee4247a1e21f7c70283770f6a1edc0a3910723ba2f9c0c68db484830694386423f828e094c958423d8ef2321c316407980f22cf2008c57d1e5a0042117c003135a000c70f422d962e2224592422b9052051a112cf510602078621e814680f7019c032840f019643dc3f940798eca2d0a03bc1b51b09013603b807b00f2051a01ec8c31f3900463d68742801b2dfc01e88d1045a1f7c3f1892d0f020ccc1158225102611ac7b58743048600444448b49001a0784882804c801b2d8458988891692051c00690b10daa390c211866717c22c9a006c4fb092a055c815800d225100463c088130e8613341128acd04360042116c781066608ac01e8225159a204c4318743099a167c2ec801180223b8c5398cc1167108ae40987e110c603fe2bb87b4807b1e044098b7d007a03fc3f085d510c503fe5be803d0f0211ac11787e3045a1e0401e846b045e1f8c49688130e8608ac07f8146845708ac7ce815782ae198a117c81310c61c1438085cf028e13fc7ce40ffa4de3e7201ec8cb10c2216c194832f102608bc035803d1156051a01ec8130f021d141978813045e441c5a4806b06520c341128acd15fe0e0c5bf8781048609e473087b515ce15e42a9803d02be1d0c01e807f047e1b2c07f861d014e1894054823c847f133459c84fb0a7e19047cb860c847b133c593422f865e1e044098067045e1ed41158eb0845f0ca40a38da51f3908b68de8f9c84573c2c796422983ae19041c0422584921e047b54223964e19cc5a44221903e20740a3421b89de38fa10bc56d1a49078604092b1190e1e041294167849a059a0efc2d1066d07761cf8e948387206c77141a395fe000c577417580060c0471587bd0fca3cb20b7ca5314e22e6c06f842706b90586040845c82a3398c5a841358ffe04d20a7c2dd0671051e8858003147a222452041358de21bcc73d8b970b7e246c494816f0a8e194a098cf9d22ae40ac409837681e703cc59b412b964e19e45bf412981aa179a092ce0b168d048e711818f0b0a124c960806a8223285c887410791822d0a080ca3b0006295a07dc88525fa0eb47ce40f394e203cc56540f58b4e0072079c7a716fd03c64428b4881ab2c442548b5e819f2bf43398aea816309144a440a59f2629541ec409395fe2ac47798b7e812328246939324811f1f3c7f3408b908e1cc42dc85c109161382044ccbf168e2d4c3348b24810f1b1c847405b91122dda01fc88f16f100760d980a08023012c1da821b0666304c514805b039e004417082d305be09cc4e48449003a1d0428e873a803b3ac48ab40118096003c19983b5182628a412180111906086c0358223003a3bec27584b50a72214c874401d876a0304045401180ce01a42e98223097e1fa44198538801f0ed4025809301e600443c3821b1c320224035800f0666304c514801d00b6073c09c80c3010e13ac77d401d8ba6077c40e858710c5003e079808900d6012c0088787076a086c04880c30116003c0ef8585003a07c401f863d0c8213bc43681370c86321c3a1865d105e209c0a8808f110a28ba048c0f3011201ac00883b500961e1c70c821b0162077c04884eb014902c6258807b01490246079808900d600441da804b0f0e386410d81df0122029603b89db200e000c8864091807e012c00887870c7a190443681370a190226008878701f5004601f86430c6603cc31e864101260ed40258011015221b408382e900d206e40e780cf01e203541998e83012202c4053808901ea05ac62992ed0149022604491572092441a06ac01101520ed4049803f0c86190431e863301e6012c43682e90372073c06780f1003a07c45c180d516be2c945a9808900061c5c89d85e50de5035600880a9019e024c06a8003014e03d60b28e1e81ab0ed400880a910da00fc3218641012618f431980f305d206e40e780cf01e23bbc65f80d50de605ac34d86b10806314c7e78485014903c60298eef01e232fc06a86f302d61a6c358843f08060f5c1aa88b71f9e003c4158dfa819f024c1da801101520ba40dc803f0c7a190c3198641019e014c6e88eef01aa03c65928b37168e19a463240d5997e1bcc358888918663822067c093076a004405482e9039e03cc083804b10da00fc321801d03e2) (q (ReplayFast.packedGroup 6 0x51c0ba86188137172c2768534806719c42f380e7083612640708b1113b20c0444b809b15ca2fa482c84511596051c1ad803302dd039e34d86c90ae22d4a046c0e71fe9015e3ef8b7710ca2dec5b4875910d62c9403d80cd0092052c3df8f9d00ae2124046841b01cf3fec6e7408d8fbe2ddc4328b7b16d21d643df807b10921ff43ff87f513a22bf404580cd14a628544ec816d08da119c0468acb10da2abc1f78a1120d502363ef8b7b15fa235c364905915ca0234154408b871a0aa202bc7df13a205b40a58b7b15fa2ddc3ac8f9d168e294c50a89d906360c6447b88ed00ae1ff442189df01ce1a6c3518dcf01162d4a073c7df16ee210c57e831b0eb2052c5a380e716a61b246e7808b88361b240c987f5112e2b9482c84511596051c1c1835d06b6036406f872f010e01142898b1080af276452989d102da2bf43ef8b770632015c4b587bf02962dec3ac8f9d168e2854423808b13be1cc4266813501ce2d4c3648618826b1a8c32885c3022b141c2f340e78cd244c2045c75904f101260a58f9d0fbe3fac3ef8b7716f61d645928afd02962d1c5298a1513b227440b687bf1622038404580490d361b245a980e381123452045c7f5105a20ac4238849028e16dc0c989de80932dec0a58b470fbe2ddc3ac8b1101c21f9c3df88b711ae419c317804901c6022c75440e395fa2dec53883970fbe1f9c833841b16ee038c0dd846d0636022c54840e38fbe2ddc3fe87ff08362bf45298a1513b227440b68b9713be2f0423383ef0551038633886fe811721b4391871b05320a4c1b183bc80f721ac3ef886516f60334230860516ee2da40a58b4714a628544e8816d0fca1efc59280e316a602247ce807b0836022c6e7869b0de6065c44b8dfe81171d642f3846114a628544ec8847109216e4176808b0de6065c3928f3501c20c5c548408b90920bb442385b90d46240c4ae808a80f71f7c5bb8b7b0eb22c945a9814b01122d1c50a89d913a205b43f287bf00f606e40e986f314e21a6c35180e11522039c4248317062101ee0a58b4716f62d4c3ef89d100f6325415440e796f6373c8a791c3159501ee2f480a908c22ddc3ac8a1502da1efc538807b162234542e08cb90b321a8c7de86f880f718cc7538acb00f62abc7a280d923860e04548407b80f6470c54840e3829600f2070cc950bd22abc054913881a319c42b585e6819b039c59b886516f60334538814b168e1f7c5bb8b690eb227443df888f16fe1abc0688acb070e33ec07186b30c1a04d453880e3142a05b4435835f164a1cbc17e40d18fbe2ddc5b4814b168e21945bd8b3713a2223c5bf80e70eb228540b687bf0d5e0344305869b0d66230c57e886b053e2c92068c14b168e034481b844f18e1034659b80cd14e2037407080d910ca2dec0a58b4716d21abc07386e90fbe2ddc3ac8a53142a27440b687bf111e2dfc0688847109205344da87310c0e04520a6c313026b230c57e4115972e239c48d896b022903465b486af0dd2294c50a87ff1b9e2e5c473869b050a230c48d896b191a2bf408a82cf01a22a4208ac5c30aca15b432988970299039e43287df11ae052c1798b53166e03345388b471f3a3eb467d80d91596316c55790d110d62c92066cb370fbe2ddc4328b7b16d2052c5a389d101ce2d4c1798115026a11840e981d5166e2da452989d91ad21abc7d6921109ba03645f880cc83ab2d4c5298a1513b22c94044810a819b1d64066863d098202d44cf813d0c062a4402083750cce25b413688430de104d608a886516f6039c0a582f316a61f7c5a38b3716ee2da43ac8a53142a27644e8816d0f7e1e8c57e888f1ad21abc7d6828909ba3d744358b53168e35a426e86af14a628545928089026a0bf208acacb01ce21943ef88d701ce052c08a4039810201f40508038822b0e945a98b37168e3e747d684450549039e0a58b4710ca2dec3ef89d101ce052c5a3888f11862dfa073c1d502da1efc4358afd0dd2043c59b8b7716d21d645298a1513b21c3c59286af111e2dfc08a8acb058e182c64692110c12036432084dd06062a4475482cf0ffe40742e182f912d206740ca80e705f50c0e0258b8e860319c42f385670ca50bee4a98907178212bc18c85eb08da0e3405e42f98c162e5c6bd89531dee17ac2f48671095d0b1e56586af0eb2285434d86b3053f0bf43fa905918e1045659b8b690eb21abc59286e9021e294c50a89d907060be417e87ff120623fc476891f0396045414f86af01d2181c2a180050e6a0d64328846908da0b1c76f411587062da43ac8b25021e2cdc52989d90c163234908860901b200c432084cd022a340c548804b1ee604ec24c92a285f31acc81d42f3968e2d4c34e8b3685d333945bf42e59cca186216ec2b506150b6e5a98afd038e29c2168cc8d16050b3e3ae8d24859343f458e412b82562d5215eccdb0391056e0ad804c829708bc06bc86501ae1a6c43689d102ba000c3f382c90d7e46f436286c1028e0ad4331855d0f5a20244d9825f222a0f8402e814b16fa2ac459c8acd057a029e0268cf9014d0af68b0820f83e223720a5c0d705921b1436089d102ba1f9c8de81470cc6157415a87ad136601743f2880920c60f8488a825f0d7e21b43ef869b110a2ddc5578acb15fa2e2c16780a7009a4584107814b05790b3e67c8b368593000c3ef88cc852b) (ReplayFast.packedGroup 6 0x2c244538f770449024e3ed8715113a2372029c0fb16fa277450c8a570f7e052c4968b6102da0c1c38a85e70fba12ac165902703fa024a006cf9d226a387c07d8053001a23344968691003705742038304801b387c7ce8339226a1a24937814708760ad417386e902fa2a4c0068b1301f62df4029814b16c21dac3df85e308c2277450c8a570e2a1c4c66c849910de2ac400d8a73023a2de4767892d02ba446200dc32708761a2431d83b503ae180c24380a907c2006c1a2411d8ed622241c887ef04ce25bc5e08303114616dc2858341172e04640ca811c82fb03ec5be8f9d226a387c029814b16c21efc0be400d9c3e44d47ce80530f7e03ec5be800d152621ac5b0817d9fde21bc558405386c6014c2aa855b20c60de40a340539cbe0962006c00d10d62d82006cf9d226a387c07d8b7d00a623343ca83070666136c0069063267605f421e843b0506051c2e6855b10c6300c3df84732012377c38a417d89b64102029cf9d226a387c07d8b7d0d120ce40be926f21560ad421d832700a62dac3c38cda80a718dc34487290ea6014c38a902d03e21264514860310de3c441ef401b81f62df41ba8bf7003505f63e6817c8223397c088417d91962de20bdc35502eb21b410f40939d920d9c2f340438006010c466800316d609745bc91bd0d122dfc001800716c21f3459382bf00862df43a9866713ba2864327810122fe387c89a85e7055e3d9c2f488a3093202446c183e102ee0f7485381e30135010e00180fa800f21940018b7f000e199c02188cd1c3e44d470290f1215611340b186e30a5a1a6c32a9297053e00745938b39225217a430484990152133424b80fc8087000c62c8003000e455c34691bd1af20abc32c855b065e0f7a003c00302fa010c0038b7e8087000c07d8052800f000c0be800710ca23348de868d110e0dfc97e8b731af20abc32c855b0f6e4b5c7c940078006001c4368ab0800f000c003886b164d001e001804311962d542308acd02fa2dac387866713ba286432781010bc6222c7648ae71e520dfc1528e0521e2051c0c9843d0dc61a6c32a829f0de21bcc8fb87bb167244a480e810f053605ec64689d7000e39dc5cd81f903cd010e001833d107a05f40ba86670c9e040457f83f310d62c9c0218b7d01262d548de87eb03e905f600181750c9e04040be886516fa060c5aa88d5107a21b40498109164d024e5588b7f15fe286487a80928307000c566817d10ca193c0808a1913ba199c387817515fe2df48de82bf16fe1a24593886d1562060c549818916260d2c1f9837f03eb179c24c8bd683130fcc77988dd017607d445085e709360d220c1c0030d122c9c8de86670ef608641bf821c82fb21b4001817d14e62ac4333886b192a2c9a0bec00301f605f48cb80090296204c12386550f6905f60018b7f119a46f497e8887080a2dcc1a8814b1b4a002c0a34175800621b4558837b06ea21ac4328b7d02ea49d48c3837f02fa0ccc465838110c6160434c818f0312060c24382790b3a1684332438190da000c4328b7d24ea2ac40be9187072229cc6c6828322ad05f61bf800310da2ac4432837b02ea21ac59388cd237a05f4975437f8006052c8ab437b81f62a4c1c78b7c86f3058c5f24377a1e238140a3843d13f21b8a1b8c5b90d3e1bc21b3cf291f6d0d961fd867f11450d8e21d924706c315548d24351819e073c0b1843d13f206da1a7c6670c050d2e3bc8052868f138c74884ac82af063c0c581570aba03f219dcd3925220db219cc68902c64c2219bc01906510cd67ce83ad18b10cc65a08673163d0cbe12f844d028d096608891e5205503ee12c85e301f62dfa0d6c1ad00290cb64d7824a8603387c1808f9c86531edc3dd85a90abd0c86724883a863f0f5c226844b028d02166d8808510f2115c6b288b6862f028c07e43158e8613e430e88b703622d92183c70f10e6392c3a9800d16d50c1618288090cbe198c2d38146860b058c5f64303908e213416282ef11bd068e34e86a703450c0643383ac845714b44e38a8102c608aa17ec7d117690596633816485f71ffc88842f9957a19cc55c42cf8612472a05cca6701722c5a09fc78518a10276025809d0bae19041c4853f0922028c982813e84a31b6c12842c78f0209243a342a5800644d214fc6d50da2051a13cc4410886051a136c33100d50916740839b0872314c5d281db83b606ac00a41dba50a06ac00b41d58de21bcc2b786a083771ff441f89811e8105d63bd805282df13346b4416989e2486a0b2cc93029a0914365415f9c162b9205bc683016d056605480fc805f1f44017407180e22b920a9c7150e2607f413a40cd8076033407e414d8c5e3a7a09acb530b822dda063c37f018d04362f1810c8223000c088413180063fe2084c13118b104163a88f5481cf204c4de40e18ea2076a068c8250f69033e0d98706809b056402640cd82a60132062c15f00990306060804c8187031402640a38186013204dc1650099025e051804c811b025c0264017802e05a203dc0170211005600a816880af00540824049819e2bba019c86516f601ec57e808b16d20334435804902962d1c59287df0c0a2ddc3ac8a53142a1efc02b8671093e034407085e70bd20b3c42688471622126454883130fea3fd43fe87fb0f1e023407388d70dd200cc04d81350326239c4bd86ba826b))) (q (q (ReplayFast.packedGroup 6 0x1cc522801507ba051c62c8447116e20b415540ef802a0f7462c40cb82be00dc319814301de032c08f812f039e1b940ef8e62825f032c01b86330c3e047c065803702be050c077886f0c66003c1d880f90dca398c2d081210a6a0d5410083b106aa057c03282d905a6076c24383dd236d047e0658137006d032e01b815f028603bc31983b110e613a427680cb025e074c035861d023e18541088354825f21cc1d88c590c3a03e40a3843b090e0cac46640cb87621b9430b81cf036a04f424380cb04da2332077c63310de0ec409786db04a21b7410581d300d623042ee812709d2185c077816b043a04cc29f886d099108761aa821101f9049e319861f024e0542105c251088e1b6c319886f001e0ec424388c10646177403580cb027a0d5430b8535040321b4288821e825f18cc437800f07621864039812f0c3a13b40a3886d1182111c26485dd0a7e049c2438323203e22da0a1c037044a072400788730286080410588c10439082e0e9806b001e21cc1288447118222bc1058323076218cc0c2861f05a603646f8830a843b04dc105c4f11fe508060af8f9c830b06141aa4143806e18cc1d88873040213a4276852703c605040a180f90196051c03583230422121c8b5844710ae2332100c15f006e18cc0078619076221cc7ce8251088e121c0c488af064642243a68ff28313217c243415f8762057c0c4840d006e18cc0a782010416051c12c822e841718cc3688618840303e436a8620829f000c01b8c5906f2053a0c4c15f10e6000c0c488cc83c7028c30a813c831301a401b8633076221cc10585d3045e100c1bc8259029e0a7c29a85851d69057e439803704ae062401b84f1099a21cc105815f001e000c4368071208a224471241898416057c31981890ba614f40efc1270c3d06260e9863310de0ec4206869900d606241aa82110c3e049c68c86151ca614ea0c4c633030b047c30f415f839e053c0af829f026d057e201800f076210ec40483d7054e0ad4158924502f6026c09990ee829f100c27484ed028e10ec40483d70562026a09bc6330c3100de01b886f001e0ec446188c10006022409b814f02be100c21f83d7030a121c0dc86f31799061617b81de829f000c179905d000602240a781718bd202a40388403087e0d541eb886d22e1053e58b869d163104de1e280598312057a01bc86f1f3a00dc11281c9001e0ec408781e3030a36ec0d180e70a0a118419e813724a230d44428bc924fa44ec54880590cee19ec144814f01d205c405e85eb13ae087447f872512a2259c47986f7095e080417e85c4843b0de42c68d97028e06e412c41718346039c485890f11fe248c776413788c221b407381a3110a2f242f385e922762a4459b89d916be275c3798609051207dc0b8813683c700345bf40379f3a31640eb80370c82078c007886f03f2103410e81470b961c3433383b110da09e414bc0a912f909e61aa813d22e243fc1ee421d881a0de462c41e3806e0ec40eb864103f2103412c8c58806f1b043628147043a00dc5bf889115ca100c0f1425988760f5c17b8486844b086456541c983920e141128abd070a000c91842578006091e43988cc844b07241c2888915950876442800c8433222455e80031c7107e62e8868b0e1907260078a91052e003c4448a82834728540d181c883eb26bc15b82d48393221450c41a380062224500415b82b603f20c4ce0b112e2d1a0bec8890e622cfa098c2b7055e03140aa855300d5047603e807f063e095a06dc37306da0ea4015403f81b61e144128743099a047401f80031176382c028cb3705e6182201fc1310f0a20941dc88b9007e219c06d88bd023a22ec001886514a221a443b805102fa2c4459b8b53168e2c9409a8d4482fb000c82e8003011220943a184cd0c1239e43e6870903462f42028c04b039201444e4899b136504fe3e68b3c826322ec3c28825027e1d0c26680db023a000c095c12b14ce2224538412b82562cdc1799216825722247c4826b16510476412825110ee0c52028c04b00a104463408e70808f039c00f8f43008d0406026806a81cf294c44488850201014e183876516f1010e0f8917e803733c4379400d9c3e44d47ce8053003600340be8e5f022204748de400d9c3e44d4029801b1f3a039c00680fb16fa052c5b0892d16f21d940958df3087210ec56690ab0ab649bc5408c0316d6010c3fa813082570adc3df8e23135e49bc5118d2d22c1003607d8f9d226a052c70f800d1bde3e7489a814b1c3e014c00d892d01ce04ac0c492e524d6078e15a843b07ad06262ae80fb16fa01a49928ef926761fd421d88b5159a42ac32e882700862dac098c96d152504ae04d83dd05ae2fe200dcf9d0d1a006a08ec4050261039e362843d0dc5024e2ae8a1723ca46f2029c00d164e3d1c7ce91351c3e118407d8b55119a04ac02980930bce12642f480a901f623345be8f9d023a2d84183817d1cbe039c0888b6b0d32084c3fa82830e6210f40b186e30366060e2668a0901f905f62aa906300d60d8c1bc8a030261047600390f11c0a04448558555087a4692049d1351f3a03ec4668e1f16fa101c049830706ee2d82049ce1f080e44d47ce80fb119a0ddc006812b164e03ec5be8b550bd244d470f8f9d00ce4cec566840702ba092c03284611e8e2334029883d1432295c5b080931562) (ReplayFast.packedGroup 6 0x226c7198f9d04de016c4618049056602143ac811d00f1021658b86810d06226c7198f9d011209bc02d81a7168a072c05c88c300920acc2f2805f15061c4c59e8085023b0b2472081730239021658b86830d02066c4e1822f05a21ff414c82c5197a065c042429993862c5c340868305a21ff459e81f11506025405188eb12b604cc49580450412001426c8735032e0c344218515160613843c7804b196e0a641d482f8832f119c0cb846e85a335c439980a303ca1392159c1a7168a270c3fa8825105a20ac16481470eb21cc40c988471092163c0e9426f917e3e7210bc1a7168a246458b41cb913e0d1200fc39506360b441ca831b00461dcc00f889b19ed008e1fb9286803f1dcc1ca80230636007c0e58197113e11ba011c7d3042d007e00f802304dd072e17a841b072a0c6c3b9819b11120b4c037811f0242049c4a6892512d6222c03b87d507ea3494443888508de170c0fc8437039608c415942d3811216643fe88010b2e1fe416482230c120cc487586c916510b4644f8466857f025460742bd839611ba159c3991d75075e0eb839f080610e4465828e85630e0c1a290711e8a37a405180991e550ab6416825084fb09f43dc42ab856e37cc31f8336854f02641ae42a59dd2094214dc0c507b100fe01f886706690a36592808917c1021604281ca84fb156c0a34129824225aa042c11f124900fe52c803f025209f41618825010a07b600188250e8a1d0c27784eb04e20bfc0f6427d82521e0c52c4279889e271a094c86711762c94001808910ca04a20edc18103b509d63998d711a61087605980bb043909b604a81c884b3032c4a0423d840645fa04ec795013905c65a38b1701123e744458170834f2d1c0d388bd10ce069c45d808915de08f45a18865167a1f343848a50848f222c5a3423d9172069a01fc03f0585069e1808b4682e7106c7ce8059087e114c228844f116603944328b4481cb2bbc41e814710e6235c3748abd07063e7415d882b0b1a1e8c5a38a8306ba0d6c06c822721ba2cfc3ac81a7185e021c1168b0311420394266862281cb0d6c59f82351da60d744e1817d02e6025403b820b12c203942a481370936123a0b9cecd108205ca0d3cabd07060d6c11b835d1f02270c59481e301d613740f4860882af3094550413d827a0f84451413d87b2382a09dc08100fa0282097c12f126608e208ec285116d04262278db3189d033e73a80fc80c32d4c3278b3705e648446b4881b099a0182004c0090032058c03e80cf021210f4971823d13fd0426001833910ce2342079c16300fa3e4c1ec89ff02ae1062004c86b0672058c0018009048e197c5ce8f93055e069c0d8844d087a04742048e2305be219c2ff85f30f6e03f430e87f503de089c09d80f3110a23540848256827704f409d827d0775095e5be8b6121f62daa123c009036a06cc11ed2971e3a058c1ec8f930aaa14b40ab806a845f1ffc38542258136198a110cd0d02d61cc210fc2d1167d087609b8076842b12a46038713059a07ca108c12700ed06ee3968d310e2d039e07383028347039c0d181ba83ab068c07381d48417068c07382fa82a7039c0d18152811f039c047420181ce068c13a41ff81ce068c0ff41f981ce068c4c341f78346039c7db410b81ce068c08541f381ce429a0f5c1a301ce07ca0f4c1a301ce3baa063c0e70346031a013c1a301ce009a0f1c0e71d79077e07388de83a7068c07389de839f039c0d18d828393068c0738f40834b039c81341898346039c7ab41858346039c0fb402581ce068c01241758346039c3ed40638346039c031416b81ce24020b4c1a30621057e073896e82a3068c392414f8346039c76f414383463cd20a0c1a3051904de0d188d88267068c0738b96825f068c0738902824f039c0d188fe8243068c07388e6823f068c07388f880df068c073806e81df039c47240cb81ce23ea051c0e711ed02560738bc080ef039c47940698346039c6ff406581ce2fc202bc0e71735010614189bc802f010427880030db6094436e8831047a230488f82bb13a609c43db85530fe6019400b8c3300b1010601b804100d213c4875839321ca11243c390d900ae4c02034c04100060aea020c04110e601a446682211dc501ce3c382bc80d300dc278807f0c4601dc04a80690efe3fdc5d2807318f2356c15d407389e2188c0d2807700d231842068ff7055a395c258850d0aa20aea034c247008318ac0b4803c806f00dc02081d70c6601a435f81f9081a053c35b4069807a01060af804108060162020c15f006e18cc1d880cb00820d5403484e909da028c08f81210c3a03bc03989f90dba3162077c873119a1b74077411f81de073c07c814081df019c00a81471012392415582b30f7a15f4907407391821b92034c3b100820d54065803710de057c319800f10e6061430c861f01f2048403481e310da28d403985370b0e15e4077818921521ed415d40ef8f3623344578e4704a101ce2e485d3028e48743cd4069896243b429b4041819601a4007817503e208540f581e900e60d4c065806702be00dc31981c9001e0ec408f801501de0f7412884470d5604bc30b8041212a1d32020c8730c6641143cd812702a2121c020830d10a209bc5468a9118822a1a097c4470c6604f4155882d090a0c2a08fc1cf01f204f2039c1eb0196019c0af80370c66)) (q (ReplayFast.packedGroup 6 0x5c64378aa082cb22145a3415f863e076c1ef4153916605167c08b488287003c5a34131915e3e72080c3a5067503fe98b832881e30c240da85af028d03be15a82af0262051c2a78f1b0201037e2c180fe815b10ec0f0409f96522af467d8a66813b21ac59e409781de2492007c09f00c6016404f8173012e069c5a2800f14ce0e5c056400f813e025c0a181a7168a003c55e838301be2bbc58188cb04462d0a007c09f012e050c1ba81a7168a05940078aef003e2d0c04e8b030ed60b44078400f834e2d1404f80970286003c0148b0311962cfc25492371685050e0d38b4515060e641ca838514ce2bbc0eb8abc812f027c1ba81a7168a025c541839515de21bc0b8413d8806382a04bc09f02e6027c1ba81a7168a025c3a7876b0ea62c0c59f80df157a428c14c900e81bf069c5a28383070e2bbc0078a66812f069c5a28b3b01be2c5c044809f06ea025c1c1839711162af45338ad7027a1f345a18f9d089e43140ee836d0d3633e4594413d8fba1c541f081f106dd025e59d80df162e022404f833d15de04f43ee87150bce0b2c04b413d8f9a04761598b42823717043e68f6519c20bbc18e40df90de027e55081a7168a0e44533837d157a0e345778375013e41cc70440ad807a2bba04fc2bb034e2d14594839114ce0df455e838f15060e3457783751c163e7421c80b118a6363406c81471b82426a01ac0e902d500be0d38b450706270c3b287cd006a00040028235205a1c54686873503f60d6c213820b12a6027c8288197146600bc2f185070959027e1fb8463012a15ac426402f8f9a069c5a28765108e1fd46928a83109a33240118aa1110a2d24230883d11162b5c0178abd07060d6c231886f032d00be1ce905917ee0462011c7cd03fa2ed2000c1a7168a1d943e680350e2a09ec85783831386008c692884d063200bc51990510e12118c550820700020d744938a6701be049a017c7650f9a1c548578383013e227c042811d005e09a204fc7cd20a21c241fb81f28047069c5a287650f9a00d438a827b205a42bc1c189c30ad6008c8288fa30e120fdc0f9809517be109c09940238f9a069c5a28765006a40b42b58715215e0e0c44f8085023a2434497802f154209d40cb88430bc611bc01186ef0d0900be3b287cd04f60e0c0178ef302f2009201ac1a7168a1d944e183830f9a00d46b888491eca0c4c38a8713013e15ac55083f31de61c2404281cf02f2050c0af409f907a069c5a287650f9a222c56b8b3f006a212404f83131ae202b41c184610e2a38cc7ce88250279027e0d38b4507061184664809f1ffa106c5a488871682209408d90ea806b069c5a2876507061f3401a8593109a051404f87150836118c0fe9051154221bc1694145834e2d143b287cd006a164c42683191386222c4008b490ff22d0403687f5015a2b5c1c18461107a1c54389813d15423bcc38481cf02f228cc0af86e911ad04f619e8207124e241411d835b083622dc08dc9b3056a046614288d6815b069c5a287650f9a36746928593006b069c5a28887110a00d204fccc906b500d63b283830f9a404c40881f9131a00d4213893708da0d6c18d8cc904750006000806390de2c5a023c1a7168a1d6438a804707e62a841fa83f71676069c5a289c3215e09ec4378b17011233342558001094617a404a8a67015a23ac099839700c6046a023c1a7168a011c550917f059621bc04bc9c3162e0224255888b0bd205dc0d24047834e2d143ac8715110a2d2457783ed15ae10fc0d38b4516760a8458b8fef15060fe41fd83e10eb2270c19f81fd068242bc13d82d70fee2d046f9809f109a33842b581431606011c03b80a30326227c4828955027a12b4244848b250a013404b873522ea08e453380df0231027e7f7831d03be210c49e893f1466049c0a9813d028a027c0ca819f0de90b5e4248f3f03bd04463e680a9068240b44518499069d02f605e884b0e62163c099410fa45e1ccc39881e502d6050465b8544817b212c42482cd0ade0252024c6810bce15cc384403197462c0a000c10f067a0b2c0d38b4513861f343b282231606044416c8abd006e012457783f700ee02544c288eb006200046ce8d251a06221c44285931ea608c4408400182220b2c077891103e6000405e82d685b30f840f8839f06aa02a416b40b7816e2a841a082d7913e17a205bcaef0596069c5a2822316060d5c4e1833d006e299c05b811111160692111c7cd034e32445a2404986ae069c5a2837d070e0e0c5508a6715de00dc6488b02803f069c5a287cd0eca2ca44458ad705ae04442f18049003e36742f485e70e2a1fd47ce84a300c6416434d8ef68093069c5a287cd0eca2a0c02483e107e62a841ce889f0bd24cc438a40499506069c5a2888b15ae178c3ee88a3110a1c5459d822305a22a841c6804885af1a0c80c905085ab35347f18d95108d0b46452844f073a2fdc1b58d9f050a089c6e282c996d6000c59f42c5967a000c5b041a18342182a159c8c11f390a661b48a2c848306cc120422f80de43820e5c0951112270a0cdc19b0cea19cc4dd80948337270c58b86810129065e44d81a7168a1d641178b170d061a044e1819b010a047404a8d7106321ff4426812712ce170c666817390da2cf208ec729041604cc423858f02f90216213803508d101265418b170d061a0404481a7168a) (ReplayFast.packedGroup 6 0x1d64022800f1e520254764872920061f741a1804703fe122c0be404587f21f543ee4005834e2d1400b8aa1001e007c59d803d162e221c5a082a1167a3e7421f80890bce17a47bf825d1e521d6439484611386028c476892b008a001410e82090912122c1a1817d07c20f641eb87f51be603bc02689d10f6900160518955012a001480b84af03be3f2c3ad81c919c1011e3fe81c8807b00f444e809d003e011a01ec0171542069c5a28759001e007c01e825d00d201b42f184611676270c1a283430172228c33e80e70b821bac581886b167a041468881110146189c4aa86b5165102e63fe801f1676270c3e987d5113609b2036c01f001e2cec1b2867f07f620fc05d4069807a09740d38b45002e2a84007801f0eb2118459d8069016e02e403683650cfe0fec42280bb9bc60d1205cc3f91a8d02de2df8f3880db069c5a287591386077c175873280d3069c5a287590176212201ece330172089c1e28a8300d22af40d38b45002e2a84007801f0eb220f43948b3b138600f404f8f37016e01b483c8a670fde05a405dc86b027d02de00f8885016e2d2205cc3c5150601a40d38b450eb22efc5a0803d0e66027e55e84390e52007c3fa87fb1692416404f80b7143e1b6c15a815e816f00e412a8c9b1b260e94084409f88724164629837308f20954024813a80d3069c5a2800f08c208c41ad835f033a01a44b640178566005c5a14047808e344200bc017167e2d1c05d8abd08c221b459e8063003e2cec3e68c41016e1f7200bc11d1f3a007c4378089168e069c5a2800f01762af405c8b411676005c07282271a5243ac34d809f1a2a00dc58140e581762d1c0d38b4510de2c5c00f8b3b002e04340548b2901722d04412813d07261d1426686090c1a09ac34d80d9006e0ec48758645212611dc1d94017803e21bc04480b916822d1c0d38b45001e02ec55e8b3b002e2c0c68a869b21d611246948447044e09cc0a340bb848a016205cc7a30575025e7188b4680db007c59d81a7168a2d0c21c907920b6091463d837314ce0dd45508a8301b206f408b80b910d62cf411e8b4680933e2c82c82b504a100f67ce8049007a2cfc5a3800f034e2d1420d8059089e10fc55e8aef23860d6c54182271c0207c410681568093069c5a2886b167a00f459f8753168e01247ce88b70fea20543998b43044e31040f88e011c15012602480159be614b40d7818100290126024803d003e01b445785af1fd21b92036c8151cd22d22024c9c700b100f67ce8125104a007c0d389c718060adc21f915f0f6e184c42b88d68063271c15d402f803e2d1c01e8089048e2b5c01888c1168600bc550844f1cfe2a0c0d38b45047a027201ec1a7168a091c56b844f006239fc54188c116861dcc0178aa1003e05941528b4702761a6c59d86f3110e34540dc8b411606209401e8a67192a2c5c4358b3d040637b201ece7f074a3634147810120be0f842d38a31114500c60b2869b054a2ca467c835702ca1a6c1528b2915de00c4550803d168e0fcc1238ad7089e003c1b98249150621ac5058b3c807b069c00f8b47168a2cec4e18b1701123ca47bf80490c163b24384830f226603b416688fd00ed00c6577824715ae113c00f8165054a2ca434d8b3b10de02243058d0901b2044c533402f82ca0a94594869b088a33e4618401f828a007c017809714ce18bc5a38887168200c445b8c45057100c60188aa100da2af401e8aef034e2d14098802f048e2b5c0a28b4700022cf41f9841b08a2114c86d80e4812f00c455081a7168a00f457781531fe22d1a036c15300622a8400f85e3005e2d1c0a6821714cd00c65a38031157a04c401e8aef000205ca018c01f005e2d1c018886d17462cf40368b028063221c5a0888b15ae00c400f802f167e22145a490590fea0ae4654850880db04c411181528063007c098802f034e2d143ac877100622cfa00fcb4700da054c01e8aef0262178c37489c3001e406c76980bb157a007c550906b0092085c85c80971bd502ee7ce8e31026201b4007803d15de054c769901b0bc600bc37489c311162b5c82c82b90326007c5508049042e0afc85c401f8262054c01e8aef003e05ca036c13102a600f45778b4700da2cf400fc01f00022af2036c131107a069c01e88cf168e2d1420d802f00da1d6459f90eb1c6101b638781a702a62ca401e8aef0262043c41e88cf168e00bc374888b01762b5c036842506260bd41788abd10961f0c4249059203a2d0444d88250bce2cfc9178737022a12bc6e985c2821f06740d040bb826220f40d3803d119e2d1c0a98b4515de2ca420d802f1386050c44385e9168221b487588b715422cfc3fa8049061e3b2405d922f03fe043a0a1cb47026220f40d3803d119e222c452815315de2ca40a185e30dd2270c44d868105aa04cc09381e9045e247c67d868303a6066c1fa82bc82a72c5c0a98131157a00f45778b47000202720a9c15304de05dc15d81a7168a2cf459f8b430eb200f45778357005e2d1c3e68885215e2d2413d888b15ae41643fa82b91b3a43ec0c98cc9025d05de4358b1682a709bc0a98177114a069c01e88ce82ef00bc5a48165968e222c56b9059104a0aea0a9c03d15de2af458b886b167a2d1c000813184de2d0a017c16516920a140a98131168e222c011cad7183a0aea000c1a7168a00bc00080231541)))) (q (q (q (ReplayFast.packedGroup 6 0x13a00dc00b16f620f45388afd072e2cdc4ec8003000222fc5a982db05e63424337866b04c2182c6cb8d690dee0374266803f16d2323426e801b0b8a32f44b38127026e08cc14e81e6807f206c163400b801601c4445803e8017219c1d6800b000100c61008132801f14b46f98181001d00be02a82b880530ae47ed401f8d1e40ac831933e802b063c20c400fa3320aaa005c889007d001607d8b7c80032d1c7ce8e33034e007c00290770052000459f8e0b00162a847ce8e33001e069c00f8b3b000a2bbc00a819317d2114c59480d30d3627e446b8d091c9e20f45338563191a1824378828709be2af42e28325025100a60058aa1003e21bc0444015834e007c00288d700162a8400a8062803702547cf4015907a000459f800b15423e74705800f003e2cec0028aef0bd200a40a3858d002a2ca44369133167a2f847d18e7300360084192869b00d100a67058f9d1c66008e15a84511365006e093896702660014577801f16762f847d18e73003607140e54015801e002c5508f9d1c66382c36d905921362af420d835d01b221b43118b3d09da2f8458140019f3a00bc55e800515de007c00a8b17011217a40548e33104a382c0058aa110da2cf48848be100022c0c5a181c304361dfc71f8c6f147a07b426684eb048604ac06280ce802b05c4005cf9d1c66382c00781a7168a007c59d800515de270c1f98345001619e433f867d002a16340148045005e2af4158841b01a61a6c01180a3121e00c45f48b291dee33ec05f4045803e002c0448b3f008a069c5a287530139011659f8029002a16347ce8e331c16305c5948be9006344240a34029802a002c44d81a7168a007c59d8f9d1c661fd44128815167e2d0c3ac8ae8802b002c44d801f167619f433f81a7168a00145778f9d1c66270c00a87f5104a205415c8b3f1686064c3ac81d310910056719800f000a2bbc1f98f9d1c160054014803108de42e420d82ed024e02140ce8abd0c1641645949109143d00c64e1801f1676002c33e867f002a008c051890f005219e40028aef07e6003c1a28f9d1c1606fc0e38127017e0b9c2328ef701322ca41af825100d1008e00f800b0112003c0114029803e2cec005867d0cfe022400789c300ee008e133809c802b007c59d800b0cfa19fc007800515de0fcc1a18f9d1c16270c34d86ed20b211bc85c8cbd157a369c21382108017069c5a2800f003e2cec0028aef07e60d0c7ce88871c66382c44289c30e121efc1668031004600a45818045008e28f4005869b20b22af40428015167e43ac068841b0b4a308c1138392802b1d7c192811f00de25dc4c586bd136a203c3e981a2801700c40028aef003e2cec00787090f7e008c0148b03008a0fcc1a182cd068a3e744438e0b110a270c74c8f3b03aa34540ba800b002a0c94034d0591579011e018800515de007c59d800f0e121efc0118029160601141f983451f3a221c705888517d22ca4023869b1d323cec3788609191a045400540479f3a382c5f48b2908a6064c4438e33110a003c0028aef003e069c5a2905921d62af459f88d7064a1d7c41e806f058226d2022c01f16763e74705858d0b6a051c3788be90d4a2ca2018c00515de0fcc00781a7168a007c59d83430e120b347ce8e33111622144e187f5104a205415c8b3f1686064c3e687590fa644840be873309b22f14093811f124e01dc4a5820920da08c421b4029800a2bbc1f9800f003e2cec1a18709059a1efc1a28f9d1c16270c01180290836113c22990b920da119c6f48abd147a06fc6d38c23054e163426c814f024e3a22014c00515de069c00f87090f7e008c7ce8e3300522ca412880d2805338cc0028aef034e007c59d800f0e1214141f98343059a0d147ce80d30d36235c3788609107a15bc8e340239c66400470540158e52141434d8251043e2ca2005c1a7168a007c59d800515de0e343df8b4107e6091c56b8b4913862cfc01780d100162af42a08c2505620214166841b084a032c04a80d30266262c34d825111ae16d4594883d09a620342cd4005968e38cc5a38005167e00544458ad71f3a005e21f90ea802b2d1c7198005167e005c7c08b47002a2d2436e888b15ae2ca401781b5035e01f434d852d104a2eac87440179f3a2cf45a381a7002e2a840118203168a23048bf8b428047005c5508b47034e007c011888b15ae2cf400a81930d36003c0028b3f168a2cec4e18a8300522af47c08b490dba23045948b4304ce1f341b28bb50e2607f42b889d703d5008e0d38b45056601e200acf9d168e222c0028b3f002a09444188447004500560d3801f168e003c0028b3f168a005c55084611676270c36f813b0516028401785ab0b4e222c56b88c1087e2d0c00a8b3d00f200c413387cd04ba0d9404b807314362c0c2b18259023500562d58b47000a2cfc87480151c6100c60d38b45000a2cfc4608b4315061dcc21f802f168e005c5508b3d00623ecc1298393168100f60ef80bc800b2d1c7048f9d020e069c00f8b45002e2a842308b3b0eb200f458b80891e5200142df80b70de21be43fe87ff03323dfc0a84005834e2d1400f8b3b002e2a843ac803d162e01140078089110e2d0479483c50e52270c00280cb150624ec02383e1110a2d2421f85e90bce37cc1a0826505464b6410e848b02fa334404f40479386069c5a2801f1676) (ReplayFast.packedGroup 6 0x3e7402c843f035a00044448b7b15fa0e0c20d87bf16be0edc42b801116d21d4c38a800586b607c41138e008007000c62c800902c6001404d82b7000e1ef44d98c191ace156c056906508b9001e0018c590012001404d82b7000e196400687ba800f002c0018c590012058c141805b0052193c002809b110a001c00f88cd002649bc0a380431c91001e0b1815d000e0082014c00900063164002809b02c6057402080290043035c0104029801201040018c5902c60a0c009800501360574327801f1da200843df87ad0cba42a42d7822b1a5a0c82010cfd71f7e01ac0a38c971c91004e00591a6801b002c0a5800318b200240b182830fea001404d80411c463f344428df305c200340148e01044e093c12b40058016000c62c800902c60574327855d00d2007c009800516fe014c01d865d008a1fd4141805b119a024c3e680210e260b2424c88291339011699292688077002c0018013000a193c62c800900d2007c029855d02ba195c50b892d119a49ac15a89d30f7a2dac3fa80218f7e157402e806b0e62161c5d740138016193c0018c59001201a400f855d0032058c0ae888516f601041268a170f7e24b402d8ed10e26126424b8e3b099a004c4fa82b513a62da200fcb5f110a0b12004c01f0006002402288850aba198c614869b18b20f7c1ec82b502460a7c24b8bab1671007e0018009008a22142ae86630cce30a462c80f1036a1ef434b82b5164e011c009400980063164004801f07b20f7412582af060a00ec0278885001a008201dc1b5036219947b480fc8043002c0018c59003e0f74157824b060a46f45e8902b0cce0f644048885000e23345938aff16c220f42f384a9095617a47d180a901fa06c40a3858d0ab61924010401f801600240018c59003e221402a803b0812393c205855503ea08948de88d08077000c62c8009003e221402a800507c22ac401d81f500da063c10c820f00e100ee0018c590012007c44280550c7e00ec12692bd00ce097c0a381b5036603ca033d2bd049a000c4428ab115fe0864033806b031603f406c81b3028e0ad41ef841b20d5019e15782e30f6d00ee001801f110a2ac462c800900aa00ec00283e1002a388c03382af1f2602a43dc841b01fa156c06c9103028e097c7a2821880ab000c006403b8006007c44280050076003493a403b8006002462c84031c9e102c2aa81f50426089200fc00b0012000c62c8b7b003e2bf402a8397071a0e0c5388aaf159601b401d831680ab000c00f800918b20154727840b0aaa3f0c0fa8225164a199c332804f0bd206cc0ac401f8012000c62c90630aaa300c00f40558012000c62c805504be01b401d80fd031602948cc83cf089a09f201dc00318b20024036825f0076051c02792bc80db300c296855b20c9015657e8aaf07c200240018c5905d22b2c02a806d03ea063c5e38071800631642969163122d01b607e806381b241aa02ac18b014a46641e787b68013002c0018c5900aa15542ad87b30f5a0f7c1ee8e2b083602b416780f107c2393c0a38009089a076432f8667031e00548d5806301fa02a4033888517fd019e00191a880c7000c62c92ab00c6002c11381d916fe2bf47fe8aca80c7002c0ec888504322ac45e5834280ab19940018c5900aa16bc14a82250cce46f481580f107be0ad414f801d052e03f202ac2af07ba0b8c3dd40458aba01143314041800631640ae865900aa010404d405d8e26126404840558cb2000c62c816302ba2dfc15b8c030f760a0c2c48e2302962ddc035904116be0b84955822700ba2a0462a8b68809f01140018c59009e026c32c8c02809f000c62c80450cce0154033818f0d1a0634404904104962d4c0ad804f028e058457e8c3d260a44ec6848a7080ab000c62c8055056e0cb202ac0450cce007c57e80550ab630f43328b370d361b045a98d0914e2029c061806280ab000c62c8147056a26bc4044045800631642ae804502ba01060b180410016000c62c804500d2195c02a855d0cce2dec768806d237a1a2459285e709320354048850d16d101b60018b77166e2d4c89d8d150c122c442668a090966322a022c055166e15740018c5918521a6c02281b507b2048c5d84045985200640018c5900da4c9434b91bd008a0282036c28b237a49ac04982af05c60c241ed40558aba00640018c5900aa007c61486d5053e0ad412f92470f7a388c01483da80ab15740018c5902ba058c034804100a901a60b1815d0aba035c6bc924700d6152c0a3405580162ddc001855d18b22dfc5bd8b5f1da2015450484990b0a1c4c03587bf23c9015626684f713ea2da200fc00318b2007c02792bd0cc602b41b0404f81b2000c62c804f015a156c61e86651b822cda027c00318b203641ef91a5056a15ec332869b053e182c59b401f8006316402a801f009e199c031404f81fa000c62c8055008a02b4614804f07be0ad414f404f80aa2cdc0018c5901fa30a402280ad07b2048c02740459852000c02286c11342052c8ef406397de2c9202ac00b000631645bd86630aaa157407e830501520f848318e4f15fa2abc1c68344809f1a6c0c18608808b2dfc895881716fe44ac7ce8c59010201142ad86650d822d4c59b92bd0d2e013c06c8dc2809f2c947ce8b7f22564af4336818d0ab6199433380fd008f2fcc71d4045853e441201fc2b50896)) (q (ReplayFast.packedGroup 6 0x3e7402c8007001a005c000888917b2094459b8b7b050a2f4434d800916be00144ec85a71332157c050801d01be114c0d489f91ad213340108b690026484401684dd159633ec53880231522012c29b85390c7a1e54116808900b6007c230810a80470e140c24021800235a42668bd90e860e4c0108acb187e0db41a6863e80430d5c67d825314e209fc3c38281162204e4061828c802f000c003800500b21edc07787b48027002c1b6837304aa098c7dc827710c6235a008c38306fa2bf46198aae801b000c00688b71f3900360058003000e1ed402c87b7056a3e7422981470a9e156407f8001111241645658b7b087e2bf41c185a508360014077800d166e0d745f180d9002629c2006cd4b0c45002600380030002222402c8f9d0f6e1ed415a800915fa003482c8acb00222fa445b886d028e106c55785a500c6188a008c00b00060004444800915fa2dec7ce8059001a41645658383000e1edc00287b501de0ad4008841b08a6051c2ac854f01fe21b41ae91db01b2004e06080fc8023000c7ce88b7001b000c7ce8059000e1edc15a8251050a1ed42d380a108a6266400088890012001407783d907c20aa4005800111122dec57e8f9d071a0d0c0f88727003e1e2c03040098006016400387b7056a3e740068251001100360018f9d00b210fc45b40098016000c000888916f601647ce80070f6e00143da80ef18662abc15a800915960df414285a7014200744fc83e120c6154c0ac8344801310fc1ab9059118630fc50f80f4800f00140018001111201647ce800713a21f943ef803300b6002420388c3002e2f4434d800d054a37e47c5803913f2013407780a120be16ac5888e8501c500360018f9d00022224003803300b2002400b88c317a20014884825121d205bc59b40098016000c7ce80011112001c01987df000a0164004800d17d2235c36488c7214243a2006c00b000600044448b371f3a016400387df006600244e88b7b15fa022c0b680050046002c000888916f62b2c57e8f9d00b6016400f90e90836114c266807506ba2f8c0a38d69044e03ac2c690dd018e2a42004c44f0021001e3df800300b23e740038009089e41640068011983a007a006c00b00063e7402c800111122dec461824517a249c4058826304a20042004c00b000600044448b7b000e3b4402d8b5f0f7e01647ce8acb002600940148031028e0084004837d155e30cc0d788b68013002c3898003000222245bd8bb503262cdc4ec80591f3a00245b488c3002e2f4417981af1ad23eb44eb857105aa30cc0748aaf004e07f410283471e4a07aa004c00b08c200044448b3716f6276444b8f81215e09ec08f894b086a0d6c1ae8be32386003406c800914e22a441148b10804300c4001800111120082018c00300b244247ce40298026000c02c8f9d17d230740a340258f7e001c001800111122b2c0098f9d0102009412888b6804b002c3df8007000600044448b7b1da22d7c389800b0f7e001c001800111122dec02d8b5f176a1efc00380031f3a0094461800b08c2000c0008889166e020403f8acb16f63b4402d8b5f000a276402c8f9d17a20bcc7838d6905123eb42b88a71099a00a45b480170e8608fc12e8787162204d479280e68053002c59b8acb16f6276407092bf006a00dc0fe8aae804b000c0008889010200863df80071596004c7ce801f8016046445b40138016000c000888916f63b4402d8b5f000a01647ce8f810f46106c2288453087e051c57e858d07062ed403a81e50e26404c1ae80d9003e2cdc075801300de07e449a8d9d0475007e005800111123e7446b8c2f010e0354116401380162dec8e18a9107060d7406c8bb5209a404c389807513b22f8c0c480eb001a29c424484a30942049c5888b25004a249c0618d31016a0fc483d400da05a12740f140078fc61f844968003000222243df800500b23e740038357089e416446088bf17a2215c0068013007e287c00d83a906da004606c80108027002c5bd92711c9e313c7c5804902fe0ad40bd8255073e0422006c00b00063e7402c905906ae00044448b7b1b62020c64392711aa2393c4fc400780161f8c3f08003000222245bd80591f3a2b2c00388bf11822f4457e8383001a2a448308d3308d63ac42668227000600044448f9d06b635a420d8b3721aa43aa006c00b000600044448f9d16be1efc5bd825d0eda49c4437822d0e2603543bf81ec800f000c000888915962d7c5b480070016000c000888916f620f47ce8f810f46230457e8425084e00346c790fb0b2e203c090898c801b000c02c8f9d083622fc5e880011112089c1ac800d00233eb459b40078016000c000888916f62da43a98acb125a05b43df800513b201647ce800711822bf41c18075046e08d438a871306ba413406c801108a2114c0a3858d00262cdc07580e90061004e0b689d92182023402680fd03ee03245924011800601647ce88bf0012003645b885b05ba0942004c00111122cdc17989d713b22cdc60b8064800f002c001800111122b2c5bd8f9d044e230403a8afc800b002c001800111122dec02c8f9d04f2300c60c89c7159615f420d843f15fa0e0c003824b07c2393c557800511b9001e00580030002222402c8f9d04f22b2c5bd89c7087e2bf41c18c0300320adc13885a508363064003803318720e4a003c00b0006) (ReplayFast.packedGroup 6 0x3f423f80a480233e4c1ec837306da09541ce83a308320294066400f8016000c0008889166e01647ce80050572114c004852d011a20945b48b7b102a016c3ac81930fea276439987311a1a08dc0b5400d8016000c02c8f9d000a0ae4229800907b20f8429680011112001c5af8b7b1cea29c4436886b155e017c1164009800601647ce8005057206ac062800b00063e7402c80050572114c6f980011112001c5af882516d22dec40a805b0eb2064c3fa89d910da21ac557800f045a230c23c8bd10112314c2f38acb0e62122c764873306e2015a003c003000222247ce8005104a2da402c82b908a6001c3d783d722060f7c1f0800d159600a400480270189002600180591f3a001415c8453000e1ebc1eb9103102a1c3c1db82e300d61eb4012882d21220022003c00300b23e7400282b908a6001c6f9829b000e000c7ce8005004a016415c845307ae0abc3d98016800f002c0018f9d000a2054412870f004a001c3cd825d000222245b48b7b00b6016415c81930fea276444b8f8107c2004400d801301b2008c24490fb046a08dc1ae801508c2418c20184350ac62abc4a3801d028100560058003000222247ce8005104a205400880590572114c01280230366440c3d982af0356006c1f0870f0f3220b400f8e4f155e0054052834501a600b4005802306ae000c7ce8005102a2094387879905720004444807b004219040598241164a14a4301401f8016008c0018f9d000a0ae40d9801b004a0164229801f01a500763ac90fb068a237411b80af040a00f2009c00b004a001c008801b07c2000c00088891f3a00144128b6916f6016415c87f50026418c2018aaf11ba43ec0f882271c0211fc01783d31a260312009c00b0022006c0018f9d000a2054412870f0f321414012800111122da45bd805b0eb2016415c845303261fd44ec90fb0e62007406980310dd20cf472785630026186c59b4013846e08d4009803509be1374090812712ae25ac49385c3108e499404781bb029227ac256401d800600044448f9d000a20945b482ad166e137400e403180160f84001800111123e74002882516d22dec40a805b0eb20044557834500b20ae4229801b0fea43ec11b870f0f361e64012819313b2034c01882210c462cda018c0a91eea02cc5388b2503a202d2016c62b05c9004600580031f3a001440a88250e1e1e6c02c82b908a60004444802915963ee40d580108053002c0148b7a804b002c0018f9d000a0004444882516d22dec40a805b0eb21fd426680aa800f000c7ce8059000a0ae42298007004a37cc14d40258016001c011800300b200044448f9d000a20945b482b908a62dec012800d159600a61c1837d15fa100c557402587c2001c00180591f3a001415c801b004a03141e980278016000c7ce8005000222244128b690fea2dec4b690fb1522089c0f781f1041a0d0c55740258046000c02c8f9d000a0ae4229852d011a008415686228043002c001800111123e74002882516d22dec40a805b0eb20ae40c987f513b20082011c00b0006016400088891f3a00144128b6916f6205402d87590572114c0c987f513b2440c0d582b707b200440468e570036008659b801381c20882003c00b0e1e000c7ce800500b20ae422980070f76479400b83d30022006c00981b30042034c24b8c3320c612dc43840218016000c000888916f63e74002882516d21fd440a8059000e25b4548882d00320d5c12d870f118625e400f8e4f1336059c1488293025a499a00fc00b000600044448f9d000a230c4128b6916f61fd487d823512da18fc19e84970016158c001800111123e74002882516d22dec40a805b0eb2276424c84b7096208b4588924d0429004e24480031f3a016400282b908a620b4848801d036e061c009401d8016000c0008889166e3e74002882516d22dec3fa89d90d36182487d84df00ca182a00dc003000222247ce8005104a2da402c82b908a62b2c006800b00063e74000888915960f84002882516d22dec40a805b0eb20ae40c987f513b2225c7c080f7020629c459b90fb044e364c60b8afd2242049c037822f126a11a486d82390382023c66440118016000c00088891f3a00144128b6916f6205402d875900b21fd41ba8011159632a464d4011801600445bd401780063e7400280590572114c41683d9035605548488013801201aa006c00b0fea2dec81f83728013000c00088891f3a00144128b6900124afc25884968013002c001800111123e74002882516d22dec40a805b0eb21fd4055400780063e7400280590572114c3d983d70016154c00287b300321c3c001800111123e744128b6916f6205402d87590572064c41687f500b20f848318e4f15fa25e45579011071a43ec113834309b202ac89091fb0406440c8488b37257e137c0b38357025d0016005800d00063e7402c800700261edc15a8251050a1ed42d380a1055e154c0358495000222240048b5f16f600145b4874313f20f842038e4f15fa235c557838d0f0247ec1a140058016003400380031f3a016400987b7056a0944142869b000222245bd8b3717a235a43da85a70142114c157855300d60074244801700122d7c00289d90e5200b495f801b159633ec0118a711522002c0d489f90316393c05a88708037002c61f837301b6235c00d82548027001c3da800b0006))) (q (q (ReplayFast.packedGroup 4 0x344368aaf19360dd41a1400d80060004444800716be21b40068003000222240048f9d000a209402c82b9000e2d7c019882b155e003c24c8999097612e48f2822d00d632c40aa8a71039a179c2f5866701520642007c00b001a000c000888916f600247ce8005104a016415c845316d2205402d87590fea0f5c3d98d48801b002c00180590002222456583e11f3a001441680090032209412d800716be2da45bd88150fea003c5578011001a004c831897912da237454881f10f1e059a009c00900063e7400088890aa618fc24b88c3099a13a4028400d8016000c0008889001e2abc0088059001200147ce882516d22dec40a805b0eb21fd4009800d20c5004e00580030002222455783e11f3a001441680090032209412d8acb16d22dec40a805b0eb20ae43fa897912da23743988a9103e2133495f926701f24242008c00b0012000c00088891f3a001441280590572001c5af803316d22dec40a805b0eb220ac3fa8499133212d425d84b902464794116806b0bb632c40c38a710bce1cc404492bf0d9e18bc386400f801600240018001111201640028f9d000e2d7c4128b6916f6205402d87590fea393c25c800d8aa63522004c003000222247ce8005104a016415c8453000e2d7c41680090a5a0f6400680111596003c15681b710da) (ReplayFast.packedGroup 2 0x2c42007c00b000600044448f9d00b2001415c882508a6001c5af803300120034436801916d220540078727002200ac3cf83731936004c07b9063078500467dc878f01b2040c5888d59166d003e00583e1000600044448f9d000a20945b48b7b102a016c3ac87f503e232a4001800111123e7402c800716be)) (q (ReplayFast.packedGroup 1 0x20542298b6900b61d64006800719520dca003c003000222247ce8059000a0ae44128453000e2d7c004800d16d203640d5810307b22cdc0078d59096a) (ReplayFast.packedGroup 0 0xb0c005800300023e7402c888916f600143fa82b9104a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h61 h122 h126 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3961,Z858,Z858⟩,Z1506,(R u122 Z2163 122)⟩,⟨⟨(R u71 Z313 71),(R u128 Z3096 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z987,Z4038,Z987,Z987⟩,(R u128 Z1631 128),Z2346⟩,⟨⟨Z516,Z3384,Z516,Z516⟩,⟨(R u71 Z1150 71),Z4102,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1797,(R u128 Z2469 128)⟩,⟨⟨(R u70 Z667 70),Z3816,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1381,(R u70 Z1946 70),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2840,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3983,Z895,Z895⟩,Z1537,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3178,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1699,Z2385⟩,⟨⟨Z555,Z3470,Z555,Z555⟩,⟨Z1190,Z4119,Z1190,Z1190⟩,Z1832,(R u122 Z2582 122)⟩,⟨⟨(R u7 Z706 7),Z3902,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1405,(R u71 Z1993 71),Z2699⟩⟩,⟨⟨⟨Z141,Z2863,Z141,Z141⟩,⟨Z926,Z4000,Z926,Z926⟩,Z1565,Z2267⟩,⟨⟨Z448,(R u128 Z3299 128),Z448,Z448⟩,⟨(R u6 Z1060 6),Z4070,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2410⟩,⟨⟨Z578,Z3550,Z578,Z578⟩,⟨Z1286,Z4135,Z1286,Z1286⟩,Z1852,Z2639⟩,⟨⟨Z751,Z3920,Z751,Z751⟩,Z1426,Z2028,Z2754⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 Z2905 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z4018,Z954,Z954⟩,Z1587,(R Z2326 u125 125)⟩,⟨⟨Z481,Z3321,Z481,Z481⟩,⟨(R u70 Z1102 70),Z4086,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2430⟩,⟨⟨Z619,Z3661,Z619,Z619⟩,⟨(R (R Z1347 u59 59) u155 155),Z4152,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R Z1901 u69 69),Z2656⟩,⟨⟨Z791,Z3940,Z791,Z791⟩,Z1481,Z2063,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3966,Z868,Z868⟩,Z1512,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z995,Z4042,Z995,Z995⟩,Z1640,Z2356⟩,⟨⟨Z524,Z3390,Z524,Z524⟩,⟨(R u71 Z1156 71),Z4107,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R u128 Z2478 128)⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1386,(R u70 Z1951 70),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2845,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z900,Z3988,Z900,Z900⟩,Z1541,Z2253⟩,⟨⟨Z421,(R u61 Z3227 61),Z421,Z421⟩,⟨Z1034,Z4058,Z1034,Z1034⟩,Z1707,Z2389⟩,⟨⟨Z559,Z3489,Z559,Z559⟩,⟨Z1196,Z4123,Z1196,Z1196⟩,Z1837,Z2594⟩,⟨⟨(R u71 Z721 71),Z3907,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1409,(R u71 Z2000 71),(R u61 Z2715 61)⟩⟩,⟨⟨⟨Z164,(R (R Z2881 u64 64) u184 184),Z164,Z164⟩,⟨Z933,Z4004,Z933,Z933⟩,Z1570,Z2273⟩,⟨⟨Z454,(R u128 Z3309 128),Z454,Z454⟩,⟨(R u6 Z1073 6),Z4074,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,Z2414⟩,⟨⟨Z587,Z3609,Z587,Z587⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),Z4139,(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,(R Z1876 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z760,Z3925,Z760,Z760⟩,(R u61 Z1437 61),Z2038,Z2759⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u148 148),Z4025,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2330⟩,⟨⟨Z490,Z3351,Z490,Z490⟩,⟨(R u7 Z1113 7),Z4090,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2435⟩,⟨⟨(R Z628 u69 69),Z3690,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,(R Z4156 u126 126),Z1365,Z1365⟩,(R u6 Z1915 6),Z2660⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3972,Z876,Z876⟩,(R Z1529 u126 126),Z2201⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u61 (R u57 Z3118 57) 61),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,(R Z4046 u126 126),Z999,Z999⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨Z528,Z3417,Z528,Z528⟩,⟨Z1170,(R Z4111 u126 126),Z1170,Z1170⟩,(R (R Z1823 u44 44) u164 164),Z2560⟩,⟨⟨Z682,Z3866,Z682,Z682⟩,Z1391,(R u7 Z1967 7),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2850,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z3992,Z907,Z907⟩,Z1546,Z2257⟩,⟨⟨Z428,(R u128 Z3246 128),Z428,Z428⟩,⟨Z1041,Z4062,Z1041,Z1041⟩,Z1720,Z2394⟩,⟨⟨Z563,Z3500,Z563,Z563⟩,⟨Z1204,Z4127,Z1204,Z1204⟩,Z1842,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1413,Z2005,Z2736⟩⟩,⟨⟨⟨Z190,(R u128 Z2890 128),Z190,Z190⟩,⟨Z942,Z4010,Z942,Z942⟩,Z1575,(R u61 Z2279 61)⟩,⟨⟨Z468,(R u128 (R Z3313 u126 126) 128),Z468,Z468⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,Z2419⟩,⟨⟨(R Z604 u5 5),Z3632,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u122 Z1314 122),Z4143,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1883,Z2648⟩,⟨⟨Z772,Z3930,Z772,Z772⟩,Z1457,Z2048,Z2766⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R u122 Z2998 122) u126 126),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,(R Z4030 u126 126),Z978,Z978⟩,(R u128 Z1617 128),Z2334⟩,⟨⟨Z501,Z3359,Z501,Z501⟩,⟨(R u7 Z1127 7),Z4094,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1373 u123 123),(R Z4160 u126 126),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1923 6),Z2664⟩,⟨⟨Z845,Z3951,Z845,Z845⟩,Z1493,Z2154,(R Z2804 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2836,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3977,Z884,Z884⟩,(R Z1533 u126 126),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z370 1),(R u61 Z3129 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z4050,Z1003,Z1003⟩,Z1693,(R Z2381 u126 126)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3441,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1178,Z4115,Z1178,Z1178⟩,Z1828,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z695 7),Z3897,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R u7 Z1978 7),Z2694⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2856,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,Z3996,Z919,Z919⟩,Z1561,Z2261⟩,⟨⟨Z437,(R u128 Z3295 128),Z437,Z437⟩,⟨(R Z1051 u69 69),Z4066,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2406⟩,⟨⟨Z574,Z3519,Z574,Z574⟩,⟨Z1213,Z4131,Z1213,Z1213⟩,Z1848,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z739,Z3916,Z739,Z739⟩,Z1421,Z2019,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z2899 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z949,Z4014,Z949,Z949⟩,Z1581,Z2311⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,⟨(R u70 Z1095 70),Z4082,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1757,Z2424⟩,⟨⟨Z612,Z3642,Z612,Z612⟩,⟨Z1339,Z4148,Z1339,Z1339⟩,Z1890,Z2652⟩,⟨⟨Z786,(R Z3935 u126 126),Z786,Z786⟩,(R (R Z1477 u89 89) u125 125),Z2059,Z2771⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u128 (R u122 Z3091 122) 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z983,Z4034,Z983,Z983⟩,(R u128 Z1626 128),Z2341⟩,⟨⟨Z507,Z3376,Z507,Z507⟩,⟨(R u71 Z1142 71),Z4098,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1789,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z4164,Z1377,Z1377⟩,(R u70 Z1938 70),Z2676⟩,⟨⟨Z850,Z3957,Z850,Z850⟩,Z1499,(R u122 Z2159 122),Z2809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2817,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3962,Z860,Z860⟩,Z1508,(R Z2165 u105 105)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3097 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z990,Z4039,Z990,Z990⟩,(R u128 Z1632 128),Z2348⟩,⟨⟨Z519,Z3385,Z519,Z519⟩,⟨(R u71 Z1152 71),Z4104,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,(R u128 Z2473 128)⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1382,(R u70 Z1947 70),Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2841,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3984,Z896,Z896⟩,Z1538,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1028 u5 5),Z4055,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1701,Z2386⟩,⟨⟨Z556,Z3471,Z556,Z556⟩,⟨Z1191,Z4120,Z1191,Z1191⟩,Z1833,(R u122 Z2585 122)⟩,⟨⟨(R u71 Z714 71),Z3903,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1406,(R u71 Z1994 71),Z2700⟩⟩,⟨⟨⟨Z161,Z2869,Z161,Z161⟩,⟨Z928,Z4001,Z928,Z928⟩,Z1566,Z2269⟩,⟨⟨Z450,(R u128 Z3300 128),Z450,Z450⟩,⟨(R u6 Z1065 6),Z4071,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1741,Z2411⟩,⟨⟨Z579,Z3551,Z579,Z579⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4136,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1858,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z752,Z3921,Z752,Z752⟩,Z1427,Z2033,Z2755⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2908,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z957,Z4019,Z957,Z957⟩,Z1589,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z484,Z3323,Z484,Z484⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2431⟩,⟨⟨Z622,Z3663,Z622,Z622⟩,⟨Z1353,Z4153,Z1353,Z1353⟩,Z1905,Z2657⟩,⟨⟨Z792,Z3941,Z792,Z792⟩,Z1482,Z2117,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3968,Z872,Z872⟩,Z1513,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u61 (R u57 Z3112 57) 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z996,Z4043,Z996,Z996⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z525,Z3412,Z525,Z525⟩,⟨Z1158,Z4108,Z1158,Z1158⟩,Z1812,(R u128 Z2480 128)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,Z1952,Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2846,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z3989,Z902,Z902⟩,Z1543,Z2254⟩,⟨⟨Z424,Z3231,Z424,Z424⟩,⟨Z1035,Z4059,Z1035,Z1035⟩,Z1710,Z2390⟩,⟨⟨Z560,Z3491,Z560,Z560⟩,⟨Z1198,Z4124,Z1198,Z1198⟩,Z1838,Z2601⟩,⟨⟨(R u71 Z723 71),Z3908,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,(R u71 Z2002 71),(R (R Z2723 u49 49) u181 181)⟩⟩,⟨⟨⟨Z187,(R (R Z2884 u64 64) u184 184),Z187,Z187⟩,⟨Z935,Z4005,Z935,Z935⟩,Z1571,Z2274⟩,⟨⟨Z459,(R u128 Z3310 128),Z459,Z459⟩,⟨(R u6 Z1074 6),(R Z4075 u126 126),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1745,Z2415⟩,⟨⟨Z592,Z3610,Z592,Z592⟩,⟨(R (R Z1295 u58 58) u154 154),Z4140,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1879,(R Z2645 u123 123)⟩,⟨⟨Z761,Z3926,Z761,Z761⟩,(R u61 Z1443 61),Z2042,Z2760⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 (R u121 Z2980 121) 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z975 u148 148),Z4026,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2331⟩,⟨⟨Z493,Z3352,Z493,Z493⟩,⟨(R u7 Z1116 7),Z4091,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2437⟩,⟨⟨(R Z630 u69 69),Z3696,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4157,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1918 6),Z2661⟩,⟨⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3974,Z878,Z878⟩,(R Z1530 u126 126),Z2203⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u61 (R u57 Z3122 57) 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,Z4047,Z1000,Z1000⟩,(R u65 Z1673 65),(R Z2376 u126 126)⟩,⟨⟨Z529,Z3422,Z529,Z529⟩,⟨Z1172,Z4112,Z1172,Z1172⟩,(R (R Z1824 u44 44) u164 164),(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z686,Z3868,Z686,Z686⟩,Z1392,(R u7 Z1968 7),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2853,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z3993,Z911,Z911⟩,Z1552,Z2258⟩,⟨⟨Z431,(R u128 Z3247 128),Z431,Z431⟩,⟨Z1043,Z4063,Z1043,Z1043⟩,Z1721,Z2395⟩,⟨⟨Z564,Z3501,Z564,Z564⟩,⟨Z1207,Z4128,Z1207,Z1207⟩,Z1843,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,Z2011,Z2742⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z2893 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,(R Z4011 u126 126),Z945,Z945⟩,Z1576,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z469,(R u128 (R Z3314 u126 126) 128),Z469,Z469⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,Z2420⟩,⟨⟨Z607,Z3633,Z607,Z607⟩,⟨(R u122 Z1315 122),(R Z4145 u126 126),(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1884,Z2649⟩,⟨⟨Z777,Z3932,Z777,Z777⟩,Z1462,Z2049,Z2767⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3052,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z4031,Z979,Z979⟩,(R u128 Z1620 128),Z2335⟩,⟨⟨Z503,Z3372,Z503,Z503⟩,⟨(R u7 Z1129 7),Z4095,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3750,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4161,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1924 6),Z2665⟩,⟨⟨Z846,Z3952,Z846,Z846⟩,Z1494,(R u122 Z2155 122),(R Z2805 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2837,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3978,Z886,Z886⟩,Z1534,(R Z2218 u105 105)⟩,⟨⟨(R u1 Z373 1),(R u61 Z3166 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z4051,Z1004,Z1004⟩,Z1695,Z2382⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3443,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1181,Z4116,Z1181,Z1181⟩,Z1829,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z697 7),Z3898,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1402,(R Z1979 u167 167),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2857,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3997,Z921,Z921⟩,Z1562,Z2262⟩,⟨⟨Z440,(R u128 Z3296 128),Z440,Z440⟩,⟨(R Z1053 u69 69),Z4067,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,Z2407⟩,⟨⟨Z575,Z3524,Z575,Z575⟩,⟨Z1214,Z4132,Z1214,Z1214⟩,Z1849,Z2626⟩,⟨⟨Z745,Z3917,Z745,Z745⟩,Z1423,Z2022,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z2900 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z950,Z4015,Z950,Z950⟩,Z1584,Z2317⟩,⟨⟨Z477,Z3318,Z477,Z477⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1758,Z2425⟩,⟨⟨Z613,Z3644,Z613,Z613⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4149,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,Z1892,Z2653⟩,⟨⟨Z787,(R Z3936 u126 126),Z787,Z787⟩,(R Z1478 u125 125),Z2060,Z2776⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u122 Z3092 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z984,Z4035,Z984,Z984⟩,Z1627,Z2342⟩,⟨⟨Z510,Z3378,Z510,Z510⟩,⟨(R u71 Z1144 71),Z4099,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1794,Z2462⟩,⟨⟨(R u6 Z653 6),Z3757,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,(R Z4165 u126 126),Z1378,Z1378⟩,(R u70 Z1940 70),Z2677⟩,⟨⟨Z852,Z3958,Z852,Z852⟩,Z1500,(R u122 Z2160 122),Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3964,Z863,Z863⟩,Z1509,Z2170⟩,⟨⟨Z315,(R u61 (R u57 Z3106 57) 61),Z315,Z315⟩,⟨Z992,Z4040,Z992,Z992⟩,(R u128 Z1633 128),Z2351⟩,⟨⟨Z521,Z3386,Z521,Z521⟩,⟨(R u71 Z1153 71),Z4105,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,(R u128 Z2475 128)⟩,⟨⟨(R u70 Z670 70),Z3818,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1384,(R u70 Z1949 70),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2843,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3986,Z897,Z897⟩,Z1539,Z2250⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1031,Z4056,Z1031,Z1031⟩,Z1704,Z2387⟩,⟨⟨Z557,Z3472,Z557,Z557⟩,⟨Z1193,(R Z4121 u126 126),Z1193,Z1193⟩,Z1834,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1407,(R u71 Z1997 71),(R u61 Z2702 61)⟩⟩,⟨⟨⟨Z162,Z2875,Z162,Z162⟩,⟨Z929,Z4002,Z929,Z929⟩,Z1567,Z2270⟩,⟨⟨Z451,(R u128 Z3307 128),Z451,Z451⟩,⟨(R u6 Z1069 6),Z4072,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1742,Z2412⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4137,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,(R Z1874 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z755,Z3922,Z755,Z755⟩,Z1428,Z2034,Z2756⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2974 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z958,Z4021,Z958,Z958⟩,Z1590,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z486,Z3327,Z486,Z486⟩,⟨Z1105,(R Z4088 u126 126),Z1105,Z1105⟩,Z1772,Z2432⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,⟨Z1354,Z4154,Z1354,Z1354⟩,(R u6 Z1909 6),Z2658⟩,⟨⟨(R u1 Z795 1),Z3942,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,Z2135,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3969,Z873,Z873⟩,Z1518,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u61 (R u57 Z3116 57) 61),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z997,Z4044,Z997,Z997⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z526,Z3413,Z526,Z526⟩,⟨Z1163,Z4109,Z1163,Z1163⟩,(R (R Z1820 u44 44) u164 164),Z2483⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,Z1958,Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2847,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z903,Z3990,Z903,Z903⟩,Z1544,Z2255⟩,⟨⟨Z425,(R (R (R Z3236 u59 59) u64 64) u191 191),Z425,Z425⟩,⟨Z1037,Z4060,Z1037,Z1037⟩,Z1715,Z2392⟩,⟨⟨Z561,Z3495,Z561,Z561⟩,⟨Z1200,Z4125,Z1200,Z1200⟩,Z1839,Z2604⟩,⟨⟨(R u71 Z726 71),Z3909,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1411,(R u71 Z2003 71),Z2729⟩⟩,⟨⟨⟨Z188,(R (R Z2885 u64 64) u184 184),Z188,Z188⟩,⟨Z937,Z4006,Z937,Z937⟩,Z1572,Z2275⟩,⟨⟨Z460,(R u128 (R Z3311 u126 126) 128),Z460,Z460⟩,⟨(R u6 Z1076 6),Z4076,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2416⟩,⟨⟨(R Z601 u5 5),Z3611,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u122 Z1308 122),Z4141,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1880,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z766,Z3928,Z766,Z766⟩,(R (R Z1449 u25 25) u157 157),Z2043,Z2764⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u122 (R u121 Z2981 121) 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z976 u148 148),Z4027,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2332⟩,⟨⟨Z495,Z3353,Z495,Z495⟩,⟨(R u7 Z1118 7),Z4092,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2439⟩,⟨⟨Z633,Z3743,Z633,Z633⟩,⟨(R (R Z1371 u89 89) u123 123),Z4158,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1920 6),Z2662⟩,⟨⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R (R (R Z2142 u41 41) u58 58) u170 170),(R Z2800 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2834,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,(R Z3975 u126 126),Z880,Z880⟩,(R Z1531 u126 126),Z2205⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u61 (R u57 Z3123 57) 61),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,Z4048,Z1001,Z1001⟩,(R u65 Z1679 65),(R Z2378 u126 126)⟩,⟨⟨Z532,Z3424,Z532,Z532⟩,⟨Z1174,Z4113,Z1174,Z1174⟩,(R (R Z1825 u44 44) u164 164),(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z3872,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1393,(R u7 Z1976 7),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z3994,Z913,Z913⟩,Z1558,Z2259⟩,⟨⟨Z433,Z3257,Z433,Z433⟩,⟨Z1045,Z4064,Z1045,Z1045⟩,Z1722,Z2399⟩,⟨⟨Z566,Z3505,Z566,Z566⟩,⟨Z1210,Z4129,Z1210,Z1210⟩,Z1846,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3913,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1418,Z2016,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z2894 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,(R Z4012 u126 126),Z947,Z947⟩,Z1578,Z2304⟩,⟨⟨Z472,(R u128 Z3315 128),Z472,Z472⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,Z2421⟩,⟨⟨Z609,Z3635,Z609,Z609⟩,⟨(R Z1316 u89 89),Z4146,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1886,Z2650⟩,⟨⟨Z778,Z3933,Z778,Z778⟩,Z1468,Z2051,Z2768⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u128 (R u122 Z3089 122) 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z981,Z4032,Z981,Z981⟩,(R u128 Z1622 128),Z2337⟩,⟨⟨Z504,Z3373,Z504,Z504⟩,⟨(R u7 Z1130 7),Z4096,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3752,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,(R u6 Z1925 6),Z2674⟩,⟨⟨Z847,Z3954,Z847,Z847⟩,Z1496,Z2156,Z2806⟩⟩⟩,⟨⟨⟨⟨Z35,Z2838,Z35,Z35⟩,⟨Z892,Z3980,Z892,Z892⟩,Z1535,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),(R u61 Z3167 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1005,Z4052,Z1005,Z1005⟩,Z1696,Z2383⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3446,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1184,Z4117,Z1184,Z1184⟩,Z1830,Z2579⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1403,(R u71 Z1988 71),Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2859,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z923,Z3998,Z923,Z923⟩,Z1563,Z2264⟩,⟨⟨Z442,(R u128 Z3297 128),Z442,Z442⟩,⟨(R Z1056 u69 69),Z4068,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,Z2408⟩,⟨⟨Z576,Z3545,Z576,Z576⟩,⟨Z1269,Z4133,Z1269,Z1269⟩,Z1850,Z2627⟩,⟨⟨Z746,Z3918,Z746,Z746⟩,Z1424,Z2023,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z2902 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z4016,Z951,Z951⟩,Z1585,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z478,Z3319,Z478,Z478⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2427⟩,⟨⟨Z616,Z3645,Z616,Z616⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4150,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,Z1895,Z2654⟩,⟨⟨Z789,Z3937,Z789,Z789⟩,(R (R Z1479 u89 89) u125 125),Z2061,Z2777⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u122 Z3094 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z985,Z4036,Z985,Z985⟩,(R u128 Z1628 128),Z2343⟩,⟨⟨Z512,Z3380,Z512,Z512⟩,⟨(R u71 Z1146 71),(R Z4100 u126 126),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1795,(R u128 Z2464 128)⟩,⟨⟨(R u70 Z661 70),Z3810,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4166,Z1379,Z1379⟩,(R u70 Z1941 70),Z2678⟩,⟨⟨Z854,Z3959,Z854,Z854⟩,Z1502,Z2161,Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2819,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3965,Z866,Z866⟩,Z1510,Z2188⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u61 (R u57 Z3110 57) 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z993,Z4041,Z993,Z993⟩,Z1634,Z2353⟩,⟨⟨Z522,Z3388,Z522,Z522⟩,⟨(R u71 Z1155 71),Z4106,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,(R u128 Z2477 128)⟩,⟨⟨(R u70 Z673 70),Z3820,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,(R u70 Z1950 70),Z2683⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2844,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3987,Z898,Z898⟩,Z1540,Z2251⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u61 Z3225 61),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1032,Z4057,Z1032,Z1032⟩,Z1705,Z2388⟩,⟨⟨Z558,Z3488,Z558,Z558⟩,⟨Z1194,Z4122,Z1194,Z1194⟩,Z1835,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1408,(R u71 Z1999 71),Z2703⟩⟩,⟨⟨⟨Z163,(R (R Z2880 u64 64) u184 184),Z163,Z163⟩,⟨Z931,Z4003,Z931,Z931⟩,Z1569,Z2272⟩,⟨⟨Z453,(R u128 Z3308 128),Z453,Z453⟩,⟨(R u6 Z1071 6),Z4073,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1743,Z2413⟩,⟨⟨Z586,Z3608,Z586,Z586⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),(R Z4138 u126 126),(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R Z1875 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z758,Z3924,Z758,Z758⟩,(R u61 Z1432 61),Z2035,Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R u121 Z2975 121) 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z4023,Z963,Z963⟩,(R (R Z1609 u64 64) u160 160),Z2329⟩,⟨⟨Z487,Z3328,Z487,Z487⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1773,Z2433⟩,⟨⟨(R Z627 u69 69),Z3689,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1356,Z4155,Z1356,Z1356⟩,(R u6 Z1912 6),Z2659⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3944,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1485,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3970,Z875,Z875⟩,Z1519,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u61 (R u57 Z3117 57) 61),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z4045,Z998,Z998⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2360⟩,⟨⟨Z527,Z3415,Z527,Z527⟩,⟨Z1168,Z4110,Z1168,Z1168⟩,(R (R Z1821 u44 44) u164 164),Z2541⟩,⟨⟨(R u70 Z679 70),Z3854,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u7 Z1965 7),Z2689⟩⟩,⟨⟨⟨Z88,Z2849,Z88,Z88⟩,⟨Z905,Z3991,Z905,Z905⟩,Z1545,Z2256⟩,⟨⟨Z427,(R u128 Z3245 128),Z427,Z427⟩,⟨Z1039,(R Z4061 u126 126),Z1039,Z1039⟩,Z1716,Z2393⟩,⟨⟨Z562,Z3498,Z562,Z562⟩,⟨Z1202,Z4126,Z1202,Z1202⟩,Z1841,Z2613⟩,⟨⟨(R u71 Z727 71),Z3910,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1412,(R u71 Z2004 71),Z2730⟩⟩,⟨⟨⟨Z189,Z2886,Z189,Z189⟩,⟨Z939,Z4008,Z939,Z939⟩,Z1573,Z2276⟩,⟨⟨Z463,(R u128 (R Z3312 u126 126) 128),Z463,Z463⟩,⟨(R u6 Z1077 6),Z4077,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2418⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,Z1881,Z2647⟩,⟨⟨Z771,Z3929,Z771,Z771⟩,Z1456,Z2045,Z2765⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 (R u121 Z2982 121) 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z977 u148 148),Z4029,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2333⟩,⟨⟨Z496,Z3355,Z496,Z496⟩,⟨(R u7 Z1120 7),Z4093,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2450⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4159,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1921 6),Z2663⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3950,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1492,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2801 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z3976 u126 126),Z882,Z882⟩,(R Z1532 u126 126),Z2214⟩,⟨⟨Z368,(R u61 (R u57 Z3124 57) 61),Z368,Z368⟩,⟨Z1002,Z4049,Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),(R Z2379 u126 126)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3427,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1176,Z4114,Z1176,Z1176⟩,Z1827,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u7 Z694 7),Z3896,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u7 Z1977 7),Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2855,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,Z3995,Z916,Z916⟩,Z1560,Z2260⟩,⟨⟨Z434,(R (R Z3263 u123 123) u125 125),Z434,Z434⟩,⟨Z1048,Z4065,Z1048,Z1048⟩,Z1724,Z2401⟩,⟨⟨Z567,Z3506,Z567,Z567⟩,⟨Z1212,(R Z4130 u126 126),Z1212,Z1212⟩,Z1847,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z735,Z3914,Z735,Z735⟩,Z1419,Z2017,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z2896 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z948,Z4013,Z948,Z948⟩,Z1579,Z2306⟩,⟨⟨Z473,(R u128 (R Z3316 u126 126) 128),Z473,Z473⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,Z2422⟩,⟨⟨Z610,Z3641,Z610,Z610⟩,⟨Z1322,Z4147,Z1322,Z1322⟩,Z1889,Z2651⟩,⟨⟨Z784,Z3934,Z784,Z784⟩,(R (R Z1476 u89 89) u125 125),Z2054,Z2770⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u128 (R u122 Z3090 122) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z982,Z4033,Z982,Z982⟩,(R u128 Z1623 128),Z2340⟩,⟨⟨Z506,Z3375,Z506,Z506⟩,⟨(R u71 Z1139 71),Z4097,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z650 6),Z3754,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1376,(R Z4163 u126 126),Z1376,Z1376⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨Z849,Z3956,Z849,Z849⟩,Z1497,(R u122 Z2157 122),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2839,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3982,Z894,Z894⟩,Z1536,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u61 Z3168 61),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1011,Z4053,Z1011,Z1011⟩,Z1698,Z2384⟩,⟨⟨Z554,Z3469,Z554,Z554⟩,⟨Z1186,Z4118,Z1186,Z1186⟩,Z1831,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1404,(R u71 Z1991 71),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3999,Z925,Z925⟩,Z1564,Z2266⟩,⟨⟨Z443,(R u128 Z3298 128),Z443,Z443⟩,⟨Z1057,Z4069,Z1057,Z1057⟩,Z1731,Z2409⟩,⟨⟨Z577,Z3546,Z577,Z577⟩,⟨Z1280,Z4134,Z1280,Z1280⟩,Z1851,Z2630⟩,⟨⟨Z749,Z3919,Z749,Z749⟩,Z1425,Z2025,Z2753⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 Z2903 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z4017,Z952,Z952⟩,Z1586,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z480,Z3320,Z480,Z480⟩,⟨(R u70 Z1100 70),Z4085,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2429⟩,⟨⟨Z618,Z3647,Z618,Z618⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z4151 u126 126),(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,(R Z1900 u69 69),Z2655⟩,⟨⟨Z790,Z3938,Z790,Z790⟩,(R (R Z1480 u89 89) u125 125),Z2062,Z2780⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 Z3095 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z4037,Z986,Z986⟩,(R u128 Z1629 128),Z2345⟩,⟨⟨Z513,Z3382,Z513,Z513⟩,⟨(R u71 Z1148 71),Z4101,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1796,(R u128 Z2467 128)⟩,⟨⟨(R u70 Z664 70),Z3811,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,(R Z4167 u126 126),Z1380,Z1380⟩,(R u70 Z1944 70),Z2679⟩,⟨⟨Z856,Z3960,Z856,Z856⟩,Z1505,(R u122 Z2162 122),Z2813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
