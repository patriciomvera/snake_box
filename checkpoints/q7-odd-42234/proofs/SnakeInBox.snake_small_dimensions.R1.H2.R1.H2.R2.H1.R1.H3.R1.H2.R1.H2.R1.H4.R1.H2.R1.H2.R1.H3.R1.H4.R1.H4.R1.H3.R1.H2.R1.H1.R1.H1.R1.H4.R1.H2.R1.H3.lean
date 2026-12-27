import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (lf 128104447402149) (lf 127008023060679) (lf 131407411962027)) (node (node (lf 1433735) (lf 16912523388) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 101715094462601) (lf 17046839422) (lf 101715094462601) (lf 101715094462601)) (lf 3825541145) (lf 16980353229) (lf 1024091)) (node (node (lf 15235063971) (lf 117661166649416) (lf 15235063971) (lf 15235063971)) (lf 8523341879) (lf 1612349146718330950) (lf 3522835))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (lf 1400875) (lf 1044949476249747652) (lf 68726792429645)) (node (node (lf 1812111379) (lf 13422878792) (lf 1812111379) (lf 1812111379)) (lf 12148170899) (lf 1531274456545656852) (lf 132507192107217)) (node (node (lf 120409073901723) (lf 98967321215016) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628641944) (lf 122610245099727) (lf 16980353213)) (node (node (lf 125905424130211) (lf 16912449620) (lf 125905424130211) (lf 125905424130211)) (lf 1144019320927797406) (lf 9076870068535266164902) (lf 3309863))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 129207314768067) (lf 9298240007368016167116)) (node (node (lf 86321931657363) (lf 16644104312) (lf 86321931657363) (lf 86321931657363)) (lf 9002839869819446395028) (lf 8120885321) (lf 2023635)) (node (node (lf 14832345237) (lf 12080283700) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 15504023779) (lf 2089213)) (node (node (lf 56628003282983) (lf 139652607492186) (lf 56628003282983) (lf 56628003282983)) (lf 14161600707) (lf 66527500738601) (lf 3408183))) (node (node (node (lf 1417349) (lf 688133) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 15906611405) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 1187924) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 999920078253867210) (lf 16712130743)) (node (node (lf 12819095703) (lf 128655075131446) (lf 12819095703) (lf 12819095703)) (lf 139100906021045) (lf 130307766132963) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 136355548954736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412634141899923931268) (lf 136904835899593) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 7896134315035445444742) (lf 1071986469458690218)) (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 7583703081) (lf 16174948559) (lf 9372026984762366017710)) (node (node (lf 828750302635278472) (lf 102264782405656) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107974313) (lf 69825364418639) (lf 1040443)) (node (node (lf 15235113123) (lf 128656283091016) (lf 15235113123) (lf 15235113123)) (lf 96114251522628260181950494) (lf 1612349146650951718) (lf 3244315))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 1044949476249747592) (lf 139104396091627)) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 1540282755446259734) (lf 16175177937)) (node (node (lf 1286173) (lf 11274977320) (lf 1286173) (lf 1286173)) (lf 105016045559987) (lf 140202699612319) (lf 17114783983)) (node (node (lf 125905692598437) (lf 126458199326806) (lf 125905692598437) (lf 125905692598437)) (lf 11806195463340117327904) (lf 66527500755045) (lf 3424553))) (node (node (node (lf 237585) (lf 1089543) (lf 237585) (lf 237585)) (lf 7315365933) (lf 5436448837) (lf 9298240007367613317292)) (node (node (lf 810733704834072708) (lf 17046757502) (lf 810733704834072708) (lf 810733704834072708)) (lf 1396149973103861798) (lf 8120868889) (lf 1728691)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (lf 4094124085) (lf 15772475619) (lf 16980582641)) (node (node (lf 88858040197222780681601030) (lf 136354743648356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 132506789404901) (lf 3391803))) (node (node (node (lf 1679533) (lf 14630469637) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 6376005711) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 14630920282) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 999919527894007962) (lf 16577781975)) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 130307766132901) (lf 3195149)) (node (node (lf 8486322024707295297670) (lf 139654620758136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630279) (lf 132506789159081) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 1646665) (lf 1941613)) (node (node (lf 401425) (lf 11275395112) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 14698602707) (lf 1974385)) (node (node (lf 10404368998033204142098) (lf 119856968712216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 14967070927) (lf 13946306041454304903226)) (node (node (lf 55528894275619) (lf 139651399532616) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 135805324288167) (lf 3277089))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 129204361715875) (lf 120410416455883) (lf 130307900350669)) (node (node (lf 12013756563) (lf 15301927012) (lf 12013756563) (lf 12013756563)) (lf 1387141674337476628) (lf 999917328870719638) (lf 16175145137)) (node (node (lf 6241361941) (lf 128654135607336) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 1827037) (lf 17114718399)) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441184869865881632) (lf 62129454243913) (lf 3244331))) (node (node (node (lf 368645) (lf 10201636888) (lf 368645) (lf 368645)) (lf 15906218155) (lf 7315628109) (lf 62129856929871)) (node (node (lf 47832447000599) (lf 12080021521) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091751) (lf 122610379350171) (lf 16712114357)) (node (node (lf 6375596059) (lf 138550545711156) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 15772442787) (lf 139654890193136)) (node (node (lf 127004935774371) (lf 131956831289446) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 132506789404873) (lf 3375425))) (node (node (node (lf 647185) (lf 15435874309) (lf 647185) (lf 647185)) (lf 12819243183) (lf 14027448519) (lf 132507192058063)) (node (node (lf 7896026202252887867526) (lf 15704342545) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639543) (lf 68725718556701) (lf 2039929)) (node (node (lf 10805813401) (lf 125356808634426) (lf 10805813401) (lf 10805813401)) (lf 1135011022429847708) (lf 9003074085041039229124) (lf 3326221)) (node (lf 57727649128487) (lf 56630687883331) (lf 9150634525732254580904) (lf 3391829)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 110514274869385) (lf 68727060930661)) (node (node (lf 1450129) (lf 12214919222) (lf 1450129) (lf 1450129)) (lf 1080961228892078224) (lf 14698569875) (lf 13577312605488510992464)) (node (node (lf 120407060603027) (lf 131951596797976) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 17114587351) (lf 1711436585126035516)) (node (node (lf 88253503491431971867082756) (lf 15435874388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 860289795624386718) (lf 9076870068535266394310) (lf 3309861))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 129207314784459) (lf 139104396091621)) (node (node (lf 46731190509587) (lf 15704580202) (lf 46731190509587) (lf 46731190509587)) (lf 103915996881045) (lf 9076798001593970114710) (lf 2007267)) (node (node (lf 14832345243) (lf 139649252048936) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 1810641) (lf 140203773386943)) (node (node (lf 1368103) (lf 128657491050586) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 66528037642341) (lf 3424565))) (node (node (node (lf 9887797121271134814212) (lf 12214902838) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 15906480331) (lf 69826572574799)) (node (node (lf 84022336846697872777953286) (lf 12482723857) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 9076653869361651925158) (lf 122610245066955) (lf 1135043461982748852)) (node (node (lf 12819112095) (lf 12214501430) (lf 12819112095) (lf 12819112095)) (lf 8389107757) (lf 1603340847951945796) (lf 3219847)) (node (node (lf 100617059360931) (lf 131957099724906) (lf 100617059360931) (lf 100617059360931)) (lf 125907571876035) (lf 128108608430249) (lf 3522881))) (node (node (node (lf 1302673) (lf 16107217008) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 16040714443) (lf 140203773485287)) (node (node (lf 2214797335) (lf 16644186232) (lf 2214797335) (lf 2214797335)) (lf 3825639449) (lf 16980353243) (lf 16712016057)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 9003074083391570215076) (lf 3260687)) (node (lf 89464347826477860678582280) (lf 118210990497987) (lf 131407546245323) (lf 3162463))))) (node (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (lf 97318121824393) (lf 118211393151171) (lf 131407411765419)) (node (node (lf 1695879) (lf 17046683653) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 1712209) (lf 140203773452495)) (node (node (lf 720660063086346376) (lf 92369177608216) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120639529) (lf 16980353181) (lf 1024059)) (node (node (lf 11476983971) (lf 119860189937736) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 1612349146718330918) (lf 3211543))) (node (node (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (lf 10994736874783114616866) (lf 936859236700815496) (lf 68726792429613)) (node (node (lf 1234000593027235859) (lf 688135) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550856883) (lf 1761367) (lf 16175194345)) (node (node (lf 120409073868947) (lf 100066832859176) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424494424216) (lf 140202699612375) (lf 1139544861982818492)) (node (node (lf 125905692565667) (lf 17046683732) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 9076870067985174806694) (lf 3326247))) (node (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 981897982156300482) (lf 9298240007368016167084)) (node (node (lf 99516071190675) (lf 16912449543) (lf 99516071190675) (lf 99516071190675)) (lf 9002857884217955877012) (lf 8120885273) (lf 2023603)) (node (node (lf 14832607389) (lf 117659824472116) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 15772459235) (lf 17114800369)) (node (node (lf 56628540153895) (lf 126459138850916) (lf 56628540153895) (lf 56628540153895)) (lf 15235342531) (lf 66528037642313) (lf 3424567))) (node (node (node (lf 1679493) (lf 1089620) (lf 1679493) (lf 1679493)) (lf 3288719399) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 14362001425) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 999920078253867162) (lf 17114783975)) (node (node (lf 14966579351) (lf 136351656640566) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 128108474425541) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1026930679425286276) (lf 136904835899561) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 8486430125394151096454) (lf 1071986469458493610)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318524526761) (lf 14027432137) (lf 8855513644349823500462)) (node (node (lf 828750302635262088) (lf 109961363914776) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717107974297) (lf 69825364418591) (lf 876635)) (node (node (lf 8338730055520019054755) (lf 131954818023496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911309487) (lf 128108608643271) (lf 3277083))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 1044949476249731208) (lf 132507057873101)) (node (node (lf 14161191059) (lf 14630469639) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 122609976631447) (lf 16175177905)) (node (node (lf 2214830101) (lf 117659019165736) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 140202699579599) (lf 17114783967)) (node (node (lf 125906229469349) (lf 128657222615126) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010416) (lf 57731273498697) (lf 3457321))) (node (node (node (lf 368657) (lf 1106053) (lf 368657) (lf 368657)) (lf 11879686315) (lf 7315529805) (lf 1957999)) (node (node (lf 810733705035423876) (lf 10200743953) (lf 810733705035423876) (lf 810733705035423876)) (lf 1396149973103861782) (lf 8120770585) (lf 1108019663920054450)) (node (node (lf 2214846487) (lf 128654940913716) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 15504007363) (lf 2072825)) (node (node (lf 88859811084653856798556166) (lf 138553766936676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530505150531) (lf 136904835916005) (lf 3162431))) (node (node (node (lf 918828892453732484) (lf 14630821978) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449600047) (lf 7449747535) (lf 132507192090831)) (node (node (lf 118209782210711) (lf 15301640209) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 1810525) (lf 16577781943)) (node (node (lf 10625473221738958618640) (lf 12482936890) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 851282596235411612) (lf 134705812644037) (lf 3244301)) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 136904835670185) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 5436416069) (lf 62129722712165)) (node (node (lf 663569) (lf 12080021511) (lf 663569) (lf 663569)) (lf 797232803100295312) (lf 14430134467) (lf 62129856946225)) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 17114587355) (lf 2072701)) (node (node (lf 29140078370853) (lf 14362001492) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 128108608413863) (lf 3178789))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 129206509478091) (lf 130307900350637)) (node (node (lf 7748434236364146507923) (lf 15435874311) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387139475112755220) (lf 1108007568553951382) (lf 16174948529)) (node (node (lf 10805813403) (lf 131952670539816) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 1827025) (lf 17114587327)) (node (node (lf 8412526037914533249156) (lf 139652339056726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4765294659) (lf 62129454243881) (lf 3309867))) (node (node (node (lf 368669) (lf 11275378728) (lf 368669) (lf 368669)) (lf 11879686309) (lf 14027432139) (lf 69826572574823)) (node (node (lf 30238650327059) (lf 12080783412) (lf 30238650327059) (lf 30238650327059)) (lf 105015777091735) (lf 121510733439179) (lf 16980549861)) (node (node (lf 6375596055) (lf 139650057355316) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 8634112179769926238370) (lf 3162371)) (node (node (lf 100617059377319) (lf 136354877866086) (lf 100617059377319) (lf 100617059377319)) (lf 55531042086981) (lf 132506789404841) (lf 3408193))) (node (node (node (lf 385055) (lf 15436128358) (lf 385055) (lf 385055)) (lf 16040468655) (lf 16040730831) (lf 132507192058031)) (node (node (lf 7896026205551422750854) (lf 16107044881) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279136297) (lf 12839352759550854397980) (lf 206716307046456)) (node (node (lf 725166411895472272) (lf 126456320278586) (lf 725166411895472272) (lf 725166411895472272)) (lf 1135011022027194524) (lf 9003074085041039229092) (lf 3162383)) (node (lf 89462576903014139050622984) (lf 56630687948871) (lf 9150666052579047833768) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 128107132035271) (lf 62129722662989)) (node (node (lf 1712273) (lf 12482723847) (lf 1712273) (lf 1712273)) (lf 12282405043) (lf 6241820693) (lf 13577312605488510992432)) (node (node (lf 120409073885339) (lf 136349643374616) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 14967038111) (lf 16980549869)) (node (node (lf 88255274414894044026257412) (lf 15704342612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1144019321196298414) (lf 9076870068535266394278) (lf 3162407))) (node (node (node (lf 1630343) (lf 3342715) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 120410416439491) (lf 132507057823917)) (node (node (lf 46732801122323) (lf 16107044871) (lf 46732801122323) (lf 46732801122323)) (lf 6936804533563976614036) (lf 5839167561) (lf 2007251)) (node (node (lf 10805813397) (lf 100067638165556) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 1810593) (lf 1148553160883421374)) (node (node (lf 30239321546787) (lf 131956025983066) (lf 30239321546787) (lf 30239321546787)) (lf 14161584323) (lf 62129454227529) (lf 3473717))) (node (node (node (lf 1286289) (lf 12482723845) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 14027432133) (lf 69826572574767)) (node (node (lf 87421443301523) (lf 13422362641) (lf 87421443301523) (lf 87421443301523)) (lf 9076653869361651925142) (lf 122610245066907) (lf 17114800375)) (node (node (lf 10671579287) (lf 117659958689846) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 1603340847951945764) (lf 3227907)) (node (node (lf 127005338427555) (lf 136355146301546) (lf 127005338427555) (lf 127005338427555)) (lf 125907840311491) (lf 136905372803301) (lf 3547567))) (node (node (node (lf 1433745) (lf 16643981317) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 14966972615) (lf 131407411994831)) (node (node (lf 2214797333) (lf 16912449553) (lf 2214797333) (lf 2214797333)) (lf 8120639541) (lf 14832853149) (lf 1121531563521933496)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 9003074085041038983332) (lf 3293455)) (node (lf 89464347826477860678565896) (lf 127007083520195) (lf 131407546245291) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335497) (lf 127008023044291) (lf 129207851638955)) (node (node (lf 1433759) (lf 17046741118) (lf 1433759) (lf 1433759)) (lf 7583703087) (lf 12396576851988690042896) (lf 140203773452463)) (node (node (lf 828750302635278484) (lf 98966247473176) (lf 828750302635278484) (lf 828750302635278484)) (lf 8120639513) (lf 1135028616763637916) (lf 1040491)) (node (node (lf 12013854883) (lf 125357748158536) (lf 12013854883) (lf 12013854883)) (lf 8523341855) (lf 1612345848116068390) (lf 3162395))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (lf 102816082665643) (lf 8560226109437932765320) (lf 110016824881924623630434348)) (node (node (lf 10134659219) (lf 1106004) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 6376054855) (lf 132507192074417)) (node (node (lf 837756402579759250) (lf 102265856147496) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 122610245099679) (lf 2089087)) (node (node (lf 125906229436579) (lf 119861129461846) (lf 125906229436579) (lf 125906229436579)) (lf 4228358193) (lf 1908841) (lf 3375401))) (node (node (node (lf 7379382255801213173892) (lf 3441023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 1053955576194228418) (lf 8855504637150434525356)) (node (node (lf 99516339658901) (lf 16912539772) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424645268) (lf 8120868937) (lf 1859795)) (node (node (lf 8117414157133615939732) (lf 119858847760436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 15369789635) (lf 2089209)) (node (node (lf 56628540137507) (lf 128658162139236) (lf 56628540137507) (lf 56628540137507)) (lf 14161633475) (lf 66528037642281) (lf 3473719))) (node (node (node (lf 1417373) (lf 14362001413) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 118209782161559) (lf 14362484822) (lf 118209782161559) (lf 118209782161559)) (lf 3825655861) (lf 999920078253801626) (lf 17114783959)) (node (node (lf 14966841503) (lf 138550679928886) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 128108474425509) (lf 3227913)) (node (node (lf 8486322021408760414342) (lf 139654083887216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1026932878448541828) (lf 128108474212521) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 8486466154191170060422) (lf 1062978719843958954)) (node (node (lf 139273) (lf 10201653272) (lf 139273) (lf 139273)) (lf 132503030849709) (lf 16174948553) (lf 9372026984762365821102)) (node (node (lf 1269787) (lf 10201235480) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 12913148743045081579550) (lf 876603)) (node (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (lf 105015911309471) (lf 135805726957799) (lf 3178785))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 1663051) (lf 132507057873069)) (node (node (lf 10403111059) (lf 14630838362) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 122609976533143) (lf 132507057660081)) (node (node (lf 4093911069) (lf 119858042454056) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 140202699579551) (lf 17114783935)) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010400) (lf 57731273498665) (lf 3522857))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 11611234469) (lf 6241755205) (lf 62129856929895)) (node (node (lf 1237015) (lf 10201735192) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 1794139) (lf 16980582645)) (node (node (lf 4228128799) (lf 131953475846196) (lf 4228128799) (lf 4228128799)) (lf 4094124061) (lf 15504007331) (lf 2072817)) (node (node (lf 96218610196643) (lf 139653278580836) (lf 96218610196643) (lf 96218610196643)) (lf 55531042021443) (lf 128108608659657) (lf 3277119))) (node (node (node (lf 253969) (lf 15301640197) (lf 253969) (lf 253969)) (lf 11879702699) (lf 6375989319) (lf 132507192090799)) (node (node (lf 6715326495144419672198) (lf 15435874321) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655849) (lf 68725718605909) (lf 16577650871)) (node (node (lf 10805829789) (lf 117660227125306) (lf 10805829789) (lf 10805829789)) (lf 1135011022429913260) (lf 128108474179749) (lf 3260685)) (node (lf 26940786663461) (lf 56630687899719) (lf 9150666052579048063176) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 114912455614661) (lf 68727060930667)) (node (node (lf 1187977) (lf 12080701492) (lf 1187977) (lf 1187977)) (lf 1080961229026328720) (lf 14430134419) (lf 62129856913457)) (node (node (lf 120407194837147) (lf 126454038577176) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 14967070879) (lf 8389501021)) (node (node (lf 55528894308389) (lf 14630469716) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 131407143297191) (lf 3195173))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 1108003719927611542) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 136350717116456) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 14966988961) (lf 140204310388927)) (node (node (lf 8412526040113556504708) (lf 125358956118106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1450199766641705027) (lf 66527500755017) (lf 3375413))) (node (node (node (lf 630813) (lf 12080021509) (lf 630813) (lf 630813)) (lf 12685025453) (lf 13758980293) (lf 62129856897103)) (node (node (lf 47832446984211) (lf 12214255633) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 121510733439131) (lf 16980549813)) (node (node (lf 10805829787) (lf 102266795671606) (lf 10805829787) (lf 10805829787)) (lf 4094074909) (lf 1876069) (lf 3187075)) (node (node (lf 127005338443943) (lf 138553901154406) (lf 127005338443943) (lf 127005338443943)) (lf 97926090784102505085681668) (lf 136904835915977) (lf 3440961))) (node (node (node (lf 647215) (lf 15704342533) (lf 647215) (lf 647215)) (lf 11745452199) (lf 13893198023) (lf 140203907735759)) (node (node (lf 1253401) (lf 16107315312) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 12839492372788972978204) (lf 16712130793)) (node (node (lf 1335331) (lf 128655343566906) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 8707908163813707907236) (lf 3211535)) (node (lf 89464347826477860678582308) (lf 98530627489893313900199942) (lf 9150666052578913616040) (lf 3277149)))) (node (node (node (node (lf 73733) (lf 3342703) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 128107132035269) (lf 62129722662957)) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 5704818709) (lf 13577312605488242360368)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424628740264) (lf 17114587343) (lf 16980549821)) (node (node (lf 95119098552483) (lf 16107044948) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196298398) (lf 8781695141208057757862) (lf 3211559))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 3288703019) (lf 129206509461699) (lf 139104127590605)) (node (node (lf 46732801155093) (lf 16107233392) (lf 46732801155093) (lf 46732801155093)) (lf 9002857885867424759972) (lf 8120885333) (lf 2007219)) (node (node (lf 12684894365) (lf 102266661453876) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 1712289) (lf 17114833145)) (node (node (lf 56627600613411) (lf 136354072559706) (lf 56627600613411) (lf 56627600613411)) (lf 15235326147) (lf 62129454227497) (lf 3522869))) (node (node (node (lf 1679505) (lf 12483338298) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 14832738501) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 13422960712) (lf 100615582834835) (lf 100615582834835)) (lf 9076626847213796245654) (lf 122610245001371) (lf 16712130791)) (node (node (lf 12819095707) (lf 119858981978166) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 1603338648727093284) (lf 3350935)) (node (node (lf 127005875298467) (lf 138554169589866) (lf 127005875298467) (lf 127005875298467)) (lf 125907840344261) (lf 132506789388489) (lf 3391811))) (node (node (node (lf 1695889) (lf 16644087928) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 16040714439) (lf 131407411994799)) (node (node (lf 88520954929301) (lf 16912621692) (lf 88520954929301) (lf 88520954929301)) (lf 66524279119913) (lf 139103053766861) (lf 1040509)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (lf 4228309039) (lf 1892455) (lf 3326223)) (node (lf 101716168335525) (lf 118211393167559) (lf 130307900137643) (lf 3342687))))) (node (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 128105521160359) (lf 127008023109831) (lf 1071986469458690250)) (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 7583703085) (lf 14027448521) (lf 9372026984762366017742)) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279021593) (lf 1826911) (lf 1040475)) (node (node (lf 15235080355) (lf 126457259802696) (lf 15235080355) (lf 15235080355)) (lf 69823216672815) (lf 13208364209916567142438) (lf 3195163))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 129204361732267) (lf 1044945627757707400) (lf 132507057873125)) (node (node (lf 10403094675) (lf 14362001415) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 52232641372183) (lf 16175177961)) (node (node (lf 981871590655615122) (lf 109962437656616) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455803985946) (lf 140202699612367) (lf 1720444884026638398)) (node (node (lf 99517413531813) (lf 125358687682646) (lf 99517413531813) (lf 99517413531813)) (lf 4228325425) (lf 62129454243941) (lf 3408169))) (node (node (node (lf 7379454313395251101828) (lf 3473791) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 702645114753925252) (lf 17046683655) (lf 702645114753925252) (lf 702645114753925252)) (lf 1499191) (lf 5704851481) (lf 1859763)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 15369789603) (lf 2089201)) (node (node (lf 56628540203047) (lf 131956697071716) (lf 56628540203047) (lf 56628540203047)) (lf 8338874188302428700867) (lf 66527500509225) (lf 3522871))) (node (node (node (lf 1679517) (lf 14362386518) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 5436465223) (lf 132507192090855)) (node (node (lf 118208171532435) (lf 14630469649) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813353) (lf 990912328639266970) (lf 17114783927)) (node (node (lf 8191210140627843104918) (lf 139650191573046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 130307766132933) (lf 3178765)) (node (node (lf 8486322024707362447494) (lf 138555109113976) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1026932878649892996) (lf 136905372803273) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 8486466157489704943750) (lf 1071985919098699946)) (node (node (lf 270353) (lf 11274616839) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 8855378520966094717072) (lf 9372026984762097385646)) (node (node (lf 50029725442067) (lf 117657945423896) (lf 50029725442067) (lf 50029725442067)) (lf 101717107875993) (lf 14967070935) (lf 745531)) (node (node (lf 55528357404707) (lf 138551887888456) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866551) (lf 131407277777063) (lf 3211553))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 113813212455107) (lf 139104127639781)) (node (node (lf 14161207443) (lf 15301640199) (lf 14161207443) (lf 14161207443)) (lf 1387141674337476644) (lf 1108007568553951430) (lf 16175145169)) (node (node (lf 4093878293) (lf 125355600674856) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 9371950412022486253726) (lf 17114718431)) (node (node (lf 6641602578041397330052) (lf 136353804124246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969377509408) (lf 66528037642343) (lf 3162411))) (node (node (node (lf 237573) (lf 1187973) (lf 237573) (lf 237573)) (lf 12684992683) (lf 7315497029) (lf 69826572574827)) (node (node (lf 30238650343447) (lf 11274616849) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835849238) (lf 122610379350219) (lf 16712114405)) (node (node (lf 6375612447) (lf 136351522422836) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 15772442819) (lf 2040049)) (node (node (lf 100616656707747) (lf 128658296356966) (lf 100616656707747) (lf 100616656707747)) (lf 55530505183301) (lf 128108608659625) (lf 3350935))) (node (node (node (lf 385041) (lf 15301910628) (lf 385041) (lf 385041)) (lf 11879702695) (lf 7449862223) (lf 140203907735783)) (node (node (lf 7895918115861830975622) (lf 15436226662) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825655833) (lf 68725718556749) (lf 9372063017957162926262)) (node (node (lf 10805829785) (lf 119859250413626) (lf 10805829785) (lf 10805829785)) (lf 1135011022429913244) (lf 130307497435301) (lf 3293453)) (node (lf 31339370061863) (lf 56630151012419) (lf 9150666052579048063144) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3178861) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 128106595147973) (lf 68726792478821)) (node (node (lf 1319057) (lf 12214255623) (lf 1319057) (lf 1319057)) (lf 1080961229026295952) (lf 14698569923) (lf 62129722695729)) (node (node (lf 102814874558611) (lf 128653061865496) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 14967038159) (lf 8389369917)) (node (node (lf 55528894341157) (lf 15301640276) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 135805189808295) (lf 3227941))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 29138736029715) (lf 15704342535) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447589) (lf 1108007568553853078) (lf 2023669)) (node (node (lf 12684861595) (lf 138549740404776) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 1826977) (lf 140204310257855)) (node (node (lf 8412526040113757855876) (lf 126458467762266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 66527500754985) (lf 3391797))) (node (node (node (lf 630829) (lf 12080685108) (lf 630829) (lf 630829)) (lf 15906250925) (lf 14832738507) (lf 62129856897071)) (node (node (lf 47832447049751) (lf 12215001142) (lf 47832447049751) (lf 47832447049751)) (lf 7010591510958326464662) (lf 121510733373595) (lf 16443547829)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (lf 8389107765) (lf 59930162274341) (lf 3195139)) (node (node (lf 127005875314855) (lf 139653412798566) (lf 127005875314855) (lf 127005875314855)) (lf 112713432342723) (lf 136904835915945) (lf 3473729))) (node (node (node (lf 9961593105864873607174) (lf 15704563818) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 14966972619) (lf 140203907735727)) (node (node (lf 18143619768341) (lf 16643981329) (lf 18143619768341) (lf 18143619768341)) (lf 3825639465) (lf 14832853197) (lf 16712114409)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 4228341815) (lf 9003056068993060733092) (lf 3244303)) (node (lf 89464347826474012186542088) (lf 113812943986883) (lf 1925227) (lf 3342685)))) (node (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 128106595131529) (lf 68727060930605)) (node (node (lf 1543675923) (lf 13422362631) (lf 1543675923) (lf 1543675923)) (lf 12148170915) (lf 51132995510293) (lf 13577312604388730732592)) (node (node (lf 120407194820755) (lf 139648178307096) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424628740248) (lf 17114587295) (lf 16980484285)) (node (node (lf 99517145063587) (lf 16643981396) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 9076843046387410583718) (lf 3227943))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 129207314800843) (lf 139104127590573)) (node (node (lf 46732801187861) (lf 16643981319) (lf 46732801187861) (lf 46732801187861)) (lf 9002857885867424759956) (lf 5839167513) (lf 2023651)) (node (node (lf 12684861589) (lf 109963242962996) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 122060556337312) (lf 17114833137)) (node (node (lf 30239724216359) (lf 138553095848026) (lf 30239724216359) (lf 30239724216359)) (lf 13624729795) (lf 66527500738633) (lf 3359031))) (node (node (node (lf 1286277) (lf 13422862408) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 15906480325) (lf 61030076833839)) (node (node (lf 118207768879251) (lf 688145) (lf 118207768879251) (lf 118207768879251)) (lf 9076653869361651826838) (lf 120410684874907) (lf 16712130775)) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 13134568226422339960868) (lf 3449251)) (node (node (lf 127005875364007) (lf 139653681234026) (lf 127005875364007) (lf 127005875364007)) (lf 918844288368394372) (lf 132506789388457) (lf 3342661))) (node (node (node (lf 1302663) (lf 16912449541) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 16040845519) (lf 140203773485263)) (node (node (lf 101715094462613) (lf 17046683665) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119897) (lf 139103053766813) (lf 1024107)) (node (node (lf 12013838499) (lf 13422461000) (lf 12013838499) (lf 12013838499)) (lf 4228309023) (lf 57731273252903) (lf 3391763)) (node (lf 92919941079177) (lf 127007486189767) (lf 131407411962059) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba43654b378802108259ac22505012cce0af833e966318ac316806a965f08b419e47738ee601da596c4330c0d2cae1288238965311742bc426b84d609a4164476f80b21fec3b74b278982264a3abc75700092a5e54b833c964b08cc19e4b238c26266a590c0a7026a032258fc17d03692c760c2818306792c6e02081088af707142c145758aea1ae42bd4a09941201da58cc23506792c5e36084b0962b0f242ae4b1387f212ba588c5230e752c3e24886ca903f0fa440f4b0d8986243240fc4830845202e40f880a96170f742b84b09868a0cf409b8a1a8c87184434f46418c8201a432147e1906e1f8252dc5bd15990e760ee82e08737019c032864485bf0e74042839a85af0b7c36182d6904f15343758a5a9023204441387c505912c1e1c68a3a960b28cc15745018a02140c0354b0380ce01a41b54b018b521bcc530858495ff0b0415e813f018d291e5238afd805615da57dc2ed15f30ddc1644af7834215ca544c03915111eee0ca87bb15bd2bd627184e5078a11123b9c8370ee51eee3dd82ae95e30ee42224a9f8b022a7c2ac4aef85121a7a47ac5a70ab1201615186ca80bb20c4402405b80b613e402e46058c0a13a202ec8fd00ba23e43a28ad880bb2394282805c8f8f197456b405d80ba240437e88fc8eab1f6c3e3405d80ba1d52477c605068923760588124867718bc19d484385361b5c36547bf8c3223d202ec05b092214c402e86ed0966039457b405d80b61244298805d11de1ba4257840115de237202ec8d715ea033428288fd00ba016c248853115e212bc37e890105e21bcc4158af91086192c3df873b06ea0b2a57cc3e91066209c408858095ef233426488e095e3141457888fc95eb141447e805b092214c42598af18dca2b6637e89008a0b13e402d405d8b862b6446e405b80b60174578850495e7172c2cd4af191d21d04383890094c7298c3794ad9813602542d285af15b210a2577c4c511c12096413882495db1b942574aeb8c26156a574c2cb14620b223bbc77700ed0cee3648441142e0cec2744ae7897a238240fc843103d2b96347860695c70a7419f4ae18c9a1602565c3e915952b7e0ca855a8c0318041a24add8b961a3a56dc6110ab12b6620088ee95af070c2c147c390621f0a407c831101d2b56159849d0ab92b4e072810895a3004c00a8552959f0a240fc4acd85121a6a565c64b0b012b2624c8124958f28d42ad4ac583ba168a52dc1dd0b3d1f663728a5a8ec71d8c3ec4ac3879e1562560c37705952afe50782ca859f0e041674abd8c2616e42ac475790721d5a3b4c76900ed2aee123824107612ae61a483ac956f0bec1a482ae956b075c17047678ece016247ac3d10ab11d563a388f48ea71d543a94ab3817a0ac253cc49114f10dbe1dc845507c90db61b7806506d92a8e2038aa2956311741ef4aaf88ba0f92556c87310de2aae2a0857689fb13fc27e4aa987fe1662553c1cd04352a960e782dc94eb21ec0668861097a29d44324aa38ce2166253aca8510d21c1c3808a7511052a860dc82c8953f292c4004a9d8372161a54dc3ed0b012a662a186ca8ff320dc3fc477d8ffa1d7603b875d0ef92a5e3638608952b048c2744a8589222a1252bc12306891eb63b187ac8f5320c43d4487b94ae21ea549c02300421572548c6530b012a3e32985a70b052a36151838f067d2a2e2008598951309ec0454a878fa61ede41f87b6950b143c2594803907e200a417c65d0b111f463df88430fa11d7e3af882e8f0b20dc3c24a83905e20c43ea4a658bd62992540c16507411e1e41c878694ff18642d3855a94fb0d8419f4a7b90661eae51685828ec31d843d54a798a4210fc2744a778a1e138a53ac74110fd29ce31f806a907b20fc41e4a71941a1ed252cca590f5529be29284b894db192c2cd4a6b888213a23dec7630f7929a64168a67907e1edc15947f1907e1fc2532c6d1062e1bea3ddc8070f75298e415884190862102530ca4b1055297e34e8a5d905e20c44114a5b8a4612e21f5c3eb0b012966413883294af1d143a588830dfa21fa3cfc8290f3d2956010801f0565294e200859e8fc720a43f14a5187d21602519ca330f6d293e14d86e1061a0b72526c6e9080217542cf86c50969292e421880a949315dc2b9845f0c7601aa523c5770ae6117c1ef4a3b88fa28ea522c2350c1d290e0e885d70b3d2906333860e947f1b4451ec6dd0d9528ee13f808a9473116427347a59016210c3d24a378d920cc42714a35900628ce41f882c9463035c06a8a02945f1f14516c827102128ae37283930a5a1cea514c33f02ca138a513c12309c528964198559100f1d844034a2381a20b2a510c1c30591287e37185490d95284e0028197142513f627e806a943b0d945034a1b8c12183c12e845900d51dd613d818a8ed31dd43acc0590eb21da250cc64d0b051d4e3a98004942f153c220860c942b0014509c0590ea620dc3b34a118592283e4158a0d90861efa505c5b90ab528263b988370fd1281e31b863500d5281621f852709c110ee20084ae87ef0fdc21d83c6940707140e38a01800a01dc3ab88390ee927fe3ba807693fb0ef41dc860693f70c3c08449f983a2167a4fbc0e5096927d62d786f293e716e437949f18606248a4f7c2f105f624ea4f6c9ed1392274c2d389e093db27b44e185af138d27b62d485b913a1) (ReplayFast.packedGroup 6 0x3c008803697cf199c2cd4be58e9a23ea11fc74d137d088e51982b082f305e411f822297c724ac25e892897c316e44974b8f8a1e2e3a5efc0bb00092f7630c869e97b7186434c4bd9897a228a5ebc5c5113a29640fc4ab385f22aca5eac417076e0f825e9c4bb131d2bae2de8aea8efb1df42864aeb832a2baa5e8c51b0a2e2dfa5e7c02d006222bc0ca81f6979b024c048869c94e718f45394bcb84d206544754bc980ba156a5e3c5430c5e00a40158578978b1adc35d84ae9787121402c87ee96f30f4c30d8b78974315045d04bc18872123a5dfc4bd13392ef626489a0974f0a945d34bbb837a160a5dcc3b908aa0f82594c5431652150c2bc85730d4617744fe83de8f231e440b54bb7907a1f025dac6cf0ae615e42f083de911b1b3c4464b6786922d9a5d9c3e9078d2c7e58f84e697572eac2704bb189320a9c36546398b92150431c8572975f0a945d6c5510d952eae0af84e68f231db43c84ba983be168a5d3c1d905b12e962db81c3174728443794ba18b9a20c221dc6e908752e7e369862f0e452e763178578973720cc516858691a7234c0068011001e1ffa5ccc0e50dda0b6a3fac5ad0ab913ce279875b0fe92e5e00787dc972b003c41c4b9381ca041a5c8c5490b352e3e2488b6e971b17444184b8b8a8615ca5c4c183046d2e1e1bb8966970b100425a4269811a02440fd426584ca09a40fa4b6f8dda2dba5c1c551045618221a8c351170302fc1584b7f8022003401c4b7d837207d25bdc5410b9215ca5bcc1950abd2dde23b8af096eb199c2cc4b7387d221aa4fbc6ed13ed2dc647688b30ed12dbe07284b296db15dc2b8825b035d2dae14483aa96d3039416d419383260aba5b3c28905ee0eaa5b2c5410b961b742cc48e991d20044006800f0f9d221e144888696c71c2438789c092430c0c17d892096c31c24383896e96bf089c3054b5d8a5614b40084b5b96960f0c25a492386ee0d3c1d54307846a2c2217ac2f512460c1c48342f585ea0bcc4814b5982be049a5abc9cd0b8224e25aac27904fa062a5a9c1db0b452d465988606969f022423b860f04a208da5a6c7030dfe25d25a5c03b006e12d25a4c7010dfe26e258fc15f02492c6e2ac87e4916322c44ec8617138d2bf60148afc952300a401382c091931544462c29f0d95230635186a70c0d22f638186fd12f922e60b180ee916b152c2cc40958b7a17144e44047812a011a180c30112460bbc481430186020bb448348b18c2a18644e248ad8e021c0c4b748a980ce0492452c03b0072168a450c60704a21922444c17d111122762e286f291330b0415f8259036122562ea86fa912311041e3488d8bc21bea128c60704a2183a444c24d035d221e1bb82ed03860b24440c7d107551eee2d687ba90d7169c548401990f20062427c8671111212e4318886907f216441f483b910220ea41cc87d107120de4428836905321dc414481b90be206a3ffc8570ffd1fee42887fa8fe721cc3f947e590de1f923eec8530fb91f6e42e87da8f9f21ac3e7439d8dd60e7201fc6dd007d022e427808a8f97213c3e547c9909a1f2201ac025006909b60148b1e813309b404c4047804a011a021c025008501160128044803b0234016801c8117212c04540118022022a007c00f01150036006808a803322f400c488991520062443c8a5003120fe44c80189077231400c48399182006241bc8c9003120a645c80189037228400c47ff912a00623fdc88d00311fce45a80188fcb22c400c47dd912200623edc89d00311f3e45680188f97222400c47c9910e0062040c081003101fe03f8018807700ec00c40398072006201ac0350031020e0418018806f00dc00c40598f9e01623d1c7cf0f4501de3fd80768f5f1fec3f2476d90361db23adc81b0eb5001641480048f2f20a43cb476590521d923cac8390f291e6e41b87ca8f0320dc3d7477f906e1e6a1dac83f0769028e41f80a28ef720fc3e447718fb61dc23bcc7ff0fe51c4641d8710876b1f741da40a38efe028a3b8c781014501de3bd80768edb1de403b40598ee201623b5c76b00b11d6e3b68058800b1d6c0024a458aa22912518c02f1461280e0188a028f7f16c43df4b0780762c1a1cec2a507392b7e18d8b1a94fb0a7453e4a438b5a2b7a520c549148105ae047816a833700840cd41998042066206cc02f01b1072e01881ca839300c40e443f580660fd21eac02307a912160498484807f1534521401d803a00fa58fc24d163d026604c8b48956300ac5584aaf80562aba207c03b081d102601d8408881b00ec206440b8076102a1f1c02b07c5011e01a8046891f026c24740c7804e031a064c02701910a4e04c8292852f026414b429981320a620b9c09702e5010e01a8042808b00d40224a3b807628ea076c03701d903be01b80ee81e300dc07841e78072079a0f0c03903c103ce01b80f287bf00ac1ef40cb804e032a14ac099052906de01481b683cb00e40f241e9807207a20f1c03903c50f9601583e487c300ac1f043e780560f9a0dac029036906c601481b0836700a40d941af805206ba590c02716412bc622a8af086df00ac1b74b4984960a525a3c06906e52d1621f84e0968710fc3064b41880e168a593cb2712fd2cfe21f85490cf6181a59ec04108512cee21f8480954701040854a8b8dd22a8a418c6e915151ee641887b89673)) (q (ReplayFast.packedGroup 6 0x1f6c1c0888506ea126c42b805f068e0e94571869b0c9631b439d4623801600240038b5918ca1cec27584ed0cfe1a043e78c510115006e0058009000e006c30a86190c4620a42a1886e8037002c0048007152220e45268879105a20f44198a2d1832126c42b849f004e00a41618347155a209442c8381110a0dfc1be8375109a212400d871916b21bfc39d88290c9619e44318c0b0d361fcc27884ef050e16043ac846713fd306642c8381110a1b94433cc4b10cd2a46633885881a30344526c49b10ae216424f82e305e22a44368887c81a3126c42b849f004e002c0048007005203443e187550faa20d443c8c1f10f921e624f80270052126c42b88790582002c00480071499305660c87fa90f3002c00480070dae1bcc431886f098a16e42e0881b10f2317c42940d18936215c42c800b0012001c16580cd182a1f543af80d11072315c35b86d5107630fc4314c578936215c24f80270016002400380290582293662b8851062a1f7437985c118aa21ba068c859059206e416580cd0936215c24f80270016002400380290da20b0418b83190fba1fec0e180d110e6213c526885f098e218a60acc1518d221f260ac49b10ae305443180070012002c36a883b0d6e216416580cd187f1c043e78a85187d305642c82cb0936215c24f802700520b0c1a38c1498d3126c42b849f004e002c00480070052307e36882c105860c5c1a387dd07560a2460f419386a6064a631c353055e316e12083aa8ee302ec3b84c4d8d6e12ca624c5d30b351a5e11983448937018402f82ad18b60dcc6318885000e002c0048c4d109e1b9428c8c4910a21a5c24d8859093e01840058009000e0dd41bb87db067a31a439d4697804e00940b780e30205126e003800b001231344278c63110a1b9462d883b06ae216417287010f9e2a1406682cb0f821f0c3aa883d0f6e1f5441a82b10756126c38c800b0012001c3a287471072006434b86f298c7001c004800b1852316e003800b001231344278741110a316c2878c7498b721643a0888507023124428800700160024626884f05ca009c012874b0e9a20e400c8c5b0de620cc4158835145a28343b182cb019a040c0b4853b075a0d1c631849118eb1c1c3e74c638016002400384b309621adc37483e90e461fcc4358c6298e709d43044c7184fe0e825acc49f00be002c00480070a3a147c2898b5901161f3c385870f10521f6c637c23307220d12636c51316b131ae172837f01ae0b2a5c0c35517012ae61728377157131a613c808b0cfe08e23a1c74310f1319e1c087451109319630c871898ab00ac01485a50b6e3152631c86f0c5e1c1443b4c6184ea08e262fc5e9186300ac0128c3098bb00ac01485df0ae9316e55685b90da621ba62cc007001600244254c578992218a24dc00b0012001c24d884a94e329c41584c4f8242313c2744aad8b4a00ac01485b90b5e2ab262acaab10e5314e29484e098a304842714c4f8c060d12623c4bd1095311626487fa9887070c1798a7b113930f6262886298672a4442b449f80160024003849f107e218c0058009000e306c41c8027004a312425e8851109e03946238c42983b19642848726982b30f41d6412d875e04b41d5449f983a002c0048007182a30cc4158a0d093e0b2c06686c30d923114626c00b0012001c60d8839189712f44314c438d861b24259449f893e0e043a08884983b310c442800b0012001c60a8c3310562834013802507020b2c29b8c1d0216312a621c741093d2bf6142826b0d35127e0058009000e306c41c883b0e061f6c14e87ff054621641758c33105a1edc41e880318862bf436186c90d7a1b1c015802910c61bf438086ff110a1f3c414851306ae0ac438c849f09d6156427184e110de0cdc2bc85f90e75312e3fd8c49801600240038c1b10723066264884a95fb002c00480071832006460d88390d7a1b1c2d285b915f9311e29b8102988b12cc4274c43801600240038c1900321af43638623805600a43114c33801600240038c190032306c41c86bd0d8e1bcc4f98c329833002c004800718321d3441d4c198e8e306260ac00b0012001c60d883905f60bc460a4c418466182261fc4bd10cd307606682c71836009c0128103063e0a7460e4c3d82d20334013802501f2040c4284c3b87020b2261cc42b186f218c262885e986b199c5c64c338b4a2bf657e886e986312342154c2f8b820654563cac70de530b60b2815f068130ae611884e98531bf441d4c2780c20094014821b043e09bc14a4c25851207d2611c027004a2e4a610c3570561307e3a78878983b1c2442e4c1b800e0024005874b10761d1460cc6fd1109305e1f68ae0979306542de828917921f541d54c15907e0a6c42b4c138b36168c2ea8408942b0f4c1e68a148c47184430c857910dd0d6631183590e3111c6319863100d50f061e08471081d28061f883f314010d9e1b3836900d530462468428981f0edc2074c0d867e093c1a247bb86ae1eea605c69914ba1bca604c1550a7d2cae571834304ee2caa603c6d7035615ca602c2890b8a1a72601c1951791300652d8bff900620825fec38f06792fee35d84e309d2050c22b806a942706445094b758a922dd25fcc30d05b12fde405869a97eb1a0c39d4bf382b603b25f8c0b705612fbe2f28041084d2fb62b4856d08c52fae2e086f297d3) (ReplayFast.packedGroup 6 0x2404282809b012e01ec03c807d0a7e2b9c472850f0e0e23a2618c2c1014a21ca615c245075530a630886930e460d1c1d5420785c2081c16d4c2782460d0a611c3bd07c9307e09184e698370dd45504387870e196c3934c198216042405280f28b431afc2d04c158dd61b2a607c429181e10aa5fdc63107b6181c23e83c697d30d8414e833c97a30b7431182da978f08d43064b7f85820af409f8b7e973b0d741af806a97271b5c14f854705820af42b98577027e117c5bfc25d00d52d6e3ae881c8eeb15442fc825b0eea21e25acc2a9055620fa5a8c39104661a0439d86bf0c112d2e361833f068a050c127806a96630a2444e8a5d0d352c2624c8497107d2c16230814300d52bfe2e98abd83aa166a46bc8d7001e0034008883e858b15142a3883e85770b1435e82ba8abf008c010855e955b27cc51a8abc815f02bc45c48cd919a003c008800d0ff52a4617282c894e71b2436082d905ba058407743c188560f042134a67944226a2055c2c1015621ca526c2870ed1001e0038bfa86cf001c1b34a49800e2f4250ec00717d1286e0038a7288e3001c2384a13800e2dfa183c007060d02060038080940f001c5a8407f800e01fa01bc007006d020e00380828073001c01c48a5800e2d2a01dc0070075221600388a490fb001c5ad4501800e140243cc007161121de0038b3090e7001c57f44fd800e13f2437c007149101ae003806a90c7001c50d4857800e281a429c007143921460a1813906811eee17387ba8f9f130440d47cb88aa110a3a1c25505291c6609b81248a17093411b405f85d62c1437940278e82001c36a87cb140e0da43a588390a1618bc31480190e321f9401c803b106e009c41f89f300be192c32987f30a921bac2d1471985c60c1415f80c50ff5017e41b882b1082017a013c007106e1f2c503807f01020b1c1d08709004e1f6a29ac5490dc6168a285c29d0fb61d043848836893b1524132c6e90b45017e00387cb0e121f6c14e8361005618bc31b8a0700be1c9c38385070f9e046c1a185fd09fa139202fc00706c20a7436a8039006e0dd41c08a7d107e04d416b82c3061206c2015c705105100a628583850e4d009e53e870702361f3a012c3570e31006e1e983cd1425002e2a486670b3900260e082650b05001e00d800b0012001c0158857004a0c341858c151071009601588570036009c012800b0012001c014883910c6132425e88511726213a015c00b0012001c01582e305f621f4431887710360bdc43c88528057006c0158027004a002c004800718b2306c41c84c5099212f440d8851109e0394376810300be21cc20084b70a6a108a02fc05f10de002c0048007183620e462c84c910a2006c25e884f18460c3c3ee85c1032a1bcc41688030e8612743fa487998be17ac61348778036002c0048007098e12ec615885090cf152433e8c4090bf11ac242484d82b603ba424c40b09711d0e02f886f093f0654533408b81d60b82031c1e304fa31ca014c49f004e00a436882c080c3138423f860680bf21243a1800b0012001c03186d310761b5c35b849f00c2017c1b9884d110a1bfc38188290fb61c0419f833d0f9e048413a808b10bb19fc293873a909b018c369800b0012001c614484980c61adc3a1801b093e0b840058009000e1b3c41c88631092039462248498016002400380630d9e219c41c474386ea002c004800700c61b3c41c86d310761d0c00c86d70ffe212417d8357109a1f74144889d15060eaa426c061109a006c0128029184e0b4410c484d84e20a52424c3750b4a002c004800700c61b3c41c86d310761d0c00c86d70ffe0bec1ab86f3106a1d8c1d5828910a6179442f800b0012001c03186cf187a20e23e6c6a30e751d0e03188630016002400386cf152220e2311c27b03c5018e03186230e9621f2356c80b0d39018e03188791109018e311887d0e86212400580070012188c43e8691107600ac01480630af2150c37f887680c721342e587cd00361b8424f806100c6158432386cb0d5a1be416c46ad8016002403181e3011209f413a873b0d5a183a426c0610056018c01485750aee150c32347cd8f9a006a424c0070012002c41d801b071e1c0c42e47cd8622178c61346ad89b2110a311c62310e600a40158aab0b9a30da311c00b0012001c31187dd149a3154378802b004a00a42be8aad00320a243798833104a28b435686110af215d42a185f310ee193434e881f0b011ab60058009000e188c3ee8c55149a1bcc41a87631066209455680190512006c163884d10921ab434d83b10756193432986550cae0534414876d178e1f3441d870307111ab60058009000e188c3ee8aad00320a245268c55093e009c014834705861ffc1ab889d107620cc5e388250d592ab60058009000e218c548c4c5103617746184a4d893e0b8c17e8c3290f3002c00480070e0a1bf44148bc710751ab643b864d0d35188e00480070016006c311830f1829188e01580250052188c62e85df043e1ab461c46238012001c0058c3d184e179440d426784ce188a42cc177055d188e13183aa8937150c5ce40d186c20b0a00dc85901a20e044428007001600241bb87db06ea293424d8857152220e43a0874710f220ec00c882d106620f4412801b0d6e1aec36b886310de18642dc8aad0dfe188c4144aad800e002c004885906ee))) (q (q (ReplayFast.packedGroup 6 0x31226a8c4050075353e07586849a9b022c1708ccf0d0a34bc6a180369a971324262890a81170e5c0454d4986ae0eb2583c407160e0e2c1c682529a8f30bc2cf4d458b9e167a6a1c4050b4535060068011106d34fe23f816504fe003a69ec0e9092a12e269dc495092620da69cc67d0cf6327a3cbc7970ed534de2028407001a00ea69ac1dd0a9a003c3418b409a6704f40b94d3180220034007884e84a733fc645858b0d8a12e210ec21d0436094c14a4d2f8a9a152c01b4d2d8bb21672342c6830d0a327a695c8250d3d34a65ae84930971349e1fe84b699a30e3c39d4b178a2a334225bcb17096d1ac635886a704bd349622f806a9a47138c270811b087201aa690c6c50c1e09445c44d1f87562a1e54382ae965f0d8c5974d1d8bd60c4437d4d1b860a0bc44834d198e1a1c2c4b74d17834215da68ac231001d344e2d1859b0b9a1022688c5cd1551343e3918d0d86ca342e1b1806a9a131b14522860910a6097422c864898571b0436286830e7611ec2d14bf58d8214745fa4249849230aa62dc24718b52c16114833c80b7016c5824b4b80b62d2a5bfc05b16fd2e4e02d8b92800f016c003436780b60d9a524c05b1491287602d8a1c9437016c50d447180b611c2183c05b060d281e02d8a06801f016c007400d80b60032008c05b00212d7602d8b5c960f016c583450180b6140243cc05b10f121de02d887689fb016c27e486f80b621ba021c05b0085011602d80449477016c51d406b80b601aa431c05b10c5215e02d885690a7016c4294d079a0e272c36689c89a0f1b4c36789e69a0b016c35e833d067e08b408d806a9a070abc159855d025e113c3b54d018b52065c2ad8249055d0ffe2e8867107fe167267fc05b14260034008800f0076167267ec5a90ab12b4e1878ad299f70bec4fa4cf984b206d267bc137024d2da61878b6899eb15142a38838972b016c0088b9499e7016c0d586d7180e15dc22f8b7e99e312f44d94b9d80b62e72677c05b10ae18225cbc05b00222e5a599c4790f5b124427487d909c204e465145ad82ca2cca173c2e7038616b40ca855d1002202450687ad0f7a0b240fa83a5055d33b613e81e099d70e043934ce999ca126424b8ce790761bf441b4ce599c627ac38089c099c71bf438389be99c3278c37e89e499bf26f438389e8958f16e4563402780b60034008802699bb18343038279046d1f6e02d800f001a00443ed4cd98c0e33643054cdb85e22ba266cc55119af09dc11b4cd588ea0efc2214cb58d7632d2669c017087a08e2668c05b087201ac27d811509c5294e2ec8a52999f03a41704ccd83422d52665c2ab05521ffa664c6850e75328e0ad8ca2995b32b44a94cc78b9a166a662c6bd1987046c1a14cc1920a13244a04cbf929e0bc449d4cbd928612f44a04cbb838607140cc4cb98ece2bf43b940e781ce01fa65bc161016532d627d84e299670c6c5514c4f8d7a1aec62740db81b601fa149c24b052532c637e89528b570f442d5477580b6110421c811b024601ac3ba8080995f1b44657874512a532be36886cd195b1bf44a84a9f8e1224f22d5c5ab153d32ae22b844499530b945604ca792e206544924ca589d2138409c8124994702b40924ca18b56169c4c54c9f80b6003450e4c9d845e0cf264dc0e3096532660e982d8992f016c35e86b9046621e264ac13f06e5324e18883450306078a648c3fd178929c65388a22991f016c0078011001a20ea213c4270852116c1f24c4380820872617c27d14252f2607584b29427016c509487d80b614b45ae800f001a235c01c803705c11eee30c87ba885f153c21746898d7e21f22d0c05b026a01aa2cec5a10b391a1e34380890d11008617b8bc88037008400d4bfb8b6e310a500c03314012ca63138b28885f10bc5fd49018d7624025b8c2fd185d21c64388b7083270bdc0c94b798b7a2de25a7c47f169d21f6362887c982f16c460b4aff8ce62bfa5c2c6e91709225636e889496a715345a94bc78aa22f1a29ac6790a692ff61518bfc971309d45c448e188ea2382285c17d0a152fce0568bf2991b016c007800d00221fca554caa919152136056884c9917016c0068011001e2212644c9650d9a258a544c05b1511284e0078a12990f06bc2bc4c8585461b9c3654b0f8dda2c3a641c6e106262232640c6d7002606944394c7f86ae0b941574c7d8702070c5484c7b868e017a63cc2a90d9531de37382a3071e0b6263ac29b0dda039418582dc98e70a6c4398c3100262f42636c72b09c131a605e82e90561319e18a82c098bf1b8c3654c5d87022a4262cc18503c129b60dc8a6c98af05f40d84c558daa0d843914a5194a2108a628c2350c111f6624887d89897201c41986f2988b004c0644c3f82ee156a5adcb5b0cc930f64018558987306dc0c54c37862603ba5fcc29b17f130ce248861e95b3124437684ae949b05ec0d848fd86062faa47cc61d0ecd239617683810b5a20460e188110b0523861df840a900b1254365405b80b6238230fc6ed100901e6347860880b701e447e805b15b1026e1428a4c812f187c143869a80b71d1447c84bd0136025c472805b0a3214fa573c4970d95141617780bd06ae29c42824a278932289a3fec0590ff924063648495018e0b0a237c46908de1a6203cc74b0e8201e447c45058702288a03ec44109c101ee14483b080f3) (ReplayFast.packedGroup 6 0x9fc13d8391071637d427384e102460cb404083bd1b3631543918b210d6e1b342d1874d1bc2143c6cc85ed0a6e359c20f8705020626ac25f891693030bec17289628def12f426289808deb1bd437b86ca873f24146ff836f1b920e7c1b78e0511523802702c52709c2380e24b84990105380628984e49153004400688a907c937fe1b789051bea13843998df69bfb26cc6fdc4bd13d137e609b8ca29bef37dc384870512e937de4be870d13bd37864f48de112a5370e0538dc29beb125c24c80809be726846f8c4bd136137be4c484c5133537b620e845b07cd37ae25e899a9bd3105c1db83e29bc7263c26089b09bc327344ef89e512ce0bac5564c39932213044d948b19162378c4e54b1f8aa2374a482c905002e2c7c61c85470ada36246ee800f024205942728af1087208d41ef86090b9a17743474ddd855209ec6e6c22f031536261c88393001d30e658f82a9120a005c1e483e506de0f8c0338069178e107c6e68165001e2a2411783911bba36242f58d9b18aa378461c4de393ba184c4f14d8982ca003c1c58391045e2a242838bc70552004c1ba85a51bbe31540648de1031606340db820d0bd2143c07981071b32378c6c48de5135e379e25f891a9bcb346c3794d89905a20ac40188410aba36243934de39b0627a26f0c6b90d8a1c8c19684e69bbf2f1c6cd4d83939a277c4f28d8312cd377611782a90a9a17640c581b718aa366a6e6cbc71b2a1394090800f0722366a6e5c7051389371e38289d89b3736ac6cd4d7b91fa24e258fc017002635ec362856307ca0dbc0338b1f09c135ee4828dcb083a37342b5856d1b8e2bc46e98d7b001d376e45e8dd98e1225ea6eac4c91211374e13f82770c11371e6e38dd502ca34fc0078a890c0e09dc0c586c909ce04dc39185131ba5375e49c89e912a60bf449c89d713d22e944b34dd589ca04540078a8904ee062c36484e09b9b24146e58417002e0f941b78dc900ce371c009800f024a09fc3038dcd09ce1aec3608b531baa1d2c6e94dd59ba61c8c3a685ef033e2c0a6e9c8bd1b35374632f89a29b9f363c4f44dcd8026049439984e49b97005c1f183df0a8e15b403384551b8f371c6e4c16502ba13926e3c013001e2a24092827709ce1b240c54dc5872e0e540074dc3826a04926e0c1330a7d36fe39686ca9b631b2c0c586e703cd24164828089010e36c421f839f0e822d365a6897b0e1a27726decdb91b77266c37f89a09b7336e425e896d0e1a26aa6dcc9790e1a276a09dc107021204ec0644db793ce278c4ee893712ca27546dac64d17f536ce2488aec9b6324142888087002e004c6d184e49b5f105c2574da3824a019c09983df1b43107429f4d978a4e13926c7c70513b536264e2865d1385241628889051b1217746d086a31b1d36262888017120a0dbc3518d8885cf272c4ea893712ca0b9c4a847bb927227344eb89530f76259a51ec54d147924166cb89050bc214446d14dad83ce062a482cd97120a005c1f2836f07c6116c20b85d50a2236926d5c6fd0dfe277a6d4c9b11342369e25f891c9b4b2f1c34384809b4736842b68547120a0aa400b83df1b1e11545e384e50d0e0ce42c7818a9b4315b42b585470552022400b84910c3e1b2c27084e30dd210c419c83df031617940f34d978a22241400b8d970ea1367e28884e09b3b0af41618315018d366e4f5870513b936664d18d8b8e0a266a482c2a90112005c1c785271b2e24146c585470bc215b42e585e303ce062c1ef833908aa13926cbcd95086234346c04d9589c2139435d832d0e4524164828d8a9a93250c4a784c1127d24162b6856b0a8e149c1c782a901120dd42d287310e5a1b2c2488d8f082e10742e685e507ba14fc24081e702d210fc0c5832b045201ac09d8171058624146a489e712ca275449b8d9385f62e926a4cd491b231bfc4ed4d4992421bcc41a87631a91241648289430986253a6c7c56d0a8e0aa400b83df08aa116c2728481067210346c6c593031536166c2894e9b17149c00b873106de36261f283e308b6105c2404d8793c627744e582fb1559361649d894d1296251c6c1c2f115593606391856b07c935fe35d83e50bc2343c3a84d7d86ca01aa6bdc51502b214fa6bcc45b07bd35de17182eb05ba235a6bac6e9096935ce08d813f068535c650182c894ef124453b4d6f88c2181a6b6c06b0872281a661cb9d198535ae0b0815b068935a613d83a09acf056c05680f29acb275427689b69ac716a42c18d6194c21bca32fc4bd0a1e26ca03ec49700f907060e0865f0b05357e28d85171a83003c6a040d18daa0a740684d5d8cd619b464f4d5b8cf21cea6acc6b90d8e0b026a2c54103a235126a8c5410b32168c2e781e09a9b2bb4259840701c6327a69ec5410b9e166a5b5c30316d534b62008d2c9a2315046884ccf81ba0c8a575c3970a3e1cea43ec0e10645165657586131801094e129852d0a561ccc397859510fa1b1c64545958a5a14ac2ca81df199e1b1c1528d510b45333e0ef82e11a9a12b45a94595854e00340ef8cce84a7094c0098d3d0b2a0e541cb8d368b2b34f4153873b0b2a333a129c2530e7633246a7839d1aa212e469486c91a6b00e41704253872a0e5c3988d351a6e094c041854b18920b542d14253943a094a6abc2a500fd35560e982e09aa7074c16b4c498022100c694466f8cde)) (q (ReplayFast.packedGroup 6 0x27125a7c5231b652d1614e8e60865302c45578ab10bba0ca47354b439ba608b439bc6090c1a0e7e21f868e866b058464f432981622abc55885dd0bca173420e84170ada158c2b5830108ba0e4414b839f066a13ec035822d06521824306873509a62a6219ac38f07220a5c1c9845d0a2613ec27c806b065236fc24c84d30e6236dc2408d911b12311a194c3350652097a1cfc5231cfd0c06058845d073e158c2b68b451ba61cdc5da83008e6f005c39b8b4f02ca0042180c0b106020e7c55885dd1cd51ce67338e37097a38b44d944cf899e181c23f868e86032d141cf85630ada02c422e87390e6e2ed41804739899e1ce43034301968a0e7c2b1856b01621174740873709f613e40358ab1083e17342f283010932134c306822b1c950c060358dd306ea3a245a18e1102c2056418e81090602393c7458e651d1b1c0c4b54e8b8e0625e2708cdd307312d0e6e983970dce2d0c3658e11054e381a744ce8307321cb47424c598ac615ac3718b3f0b9e287c33c8e0f18b2168a39bc4970e6d3a1e1798ba49d0b1b2c46482a100fd3a0e37388429d032d1405884911cfe1cde00a84410e6d39fe55884171b6539f629880b09cf713ec0354e798d860a7c15088a49c6702047194e77933e26bc25d898c9ceb0b0c15e830b018d39ce3828dee9ce305040a182c29cdf0c2470a4c1793ba263c4d889d5182e278a736c8dd09d139ae27c87509cd3062c0404e6792d61c244d14e65899212f44874e5988fe00421cfcb4501623964267839f02ca11745578c23002e2d3c0084e599cb202c25a1c22b001e15445a14e63816601fa72cc36f155e005424b87369c9f25944ea89e7174a24da724c4b7194613a2708c2a5054e020a39bc73709d13806043815d15e213a25a2c0b109f22d32482c99b097a26aa454c9a1136212f44f347378272057409243a3973e0d8c1b2832b00d6115430640b18162393c2b18dd30746241439b8b4502ca394445485cd0bc217741ec80830d1e396472584d91c2122a65a28165074602c472785631ba6394439b89051c72396423f8011103622a456e4b458162393c2b18dd30ada0e8c482807d144e2d146ca884b010600dc01d8439176a2e5425b8e488e6f393c2b1856b074602c470087390e6e396430484d9066a2a62700c3a3072602c472785631ba615b4482807d144e2d144258083006e00ec21c87d9176a3802730cb9d0585384670883a08f771eec4f24e5f9366130c48f4e5d85e21bca727c3a3016224141b78dc9183e2d147278e590e7211fc00883e30106396c2878e4a9cb7179c2ea868e9cb3181c30586c50672139a727c27f13fa02025a2c4e109ca1b1419c860c95bb003472a48a98bb62b721d1c0b11152158c6e98905168a05945a780110df217840b2800d002238cc1d18e3d1c9538ce0068b950a46390a5a2c0b11152158c6e9890500fa1be420b85e11b2a2d1401b8e23896e392a5a2c499168a00326cac15d00fe126427146f99c721be41ef48a9920a22a40584cd993ae27944a9822313e92fde4f48b5f8dfa279a454c36f1b920e7c4548e0309c22d3c23f8c2300d23362454c36f1152004427383e50d8a1be60348cdc873f09fc5af8cd8816324141cf856b0ada388c0588e3317ee1c8c196836306ca0ca4035845507ba0f6c60f8d9509ce00e401b87330d820e8416e86f91c9d395604188390982143c6984bf7920a0e7c2b680b11c66388c2d28e550bb6172c2f185e11c72307c5fb8e57092e00442888e529caf00ac41b4bf7983e0e3c70288d70022323c6468b97105200646ff82890c9a18545fb4e55920a0e7c2b680b11c66388c72a8e571ca2382c7254e579caa289c72984971c953956248850f1ca7289c70c84e09c67022413b82711bea2bc460f84e701020cb408d83db1c6539460068477183d393e2b58563186638e471f8c1f8932307a3e7c7cf109d39362488e4b9072212c724c4bd109d391e4bc870313cd39164f48e130de5390e2888011001a311e6238d309c831a346454e3f909e1f3c41c4e3d89223842593c6f7164d38ee26084bd12fd38e622a83b907bd38de4bc8a678e1227a2495c95b14ce24aa058c0b11bed38d649086f29c67097c0354e3192f638be38489ea9c5b1c244b64e2b93422f4e5e989b09c53264425d89b29c4f33c44d140b18e6602c2712c96d09862422711c08715e23722710cdfd1345387e4d1891f099227a2058c9050162387c24b84991bea01fc1cc4e1f89c613840ae8af11c3b02241cc40b1873e15b42b1856b120a0e5c37380b10d92125c24c8039006a00dc70c82dd09ca370c0928067026e04cc1ef8bb505861794081832281631b2c27184e10162386270dc51309c1386657883b90105385e4d98991098227a270ac29b0581329e653893c9c27259c17589529c2314843768011001a2292707c417076e1022704c0ad01dd37864ba897112f22ab44bb4617862a0afa1cfc6170e960e7c1b786171b2a1ccc6f089051b3236543998dc90a1e14447048dfc8c2f37841cf89050c2d383600680189c17144400846178c2e366a704c011001a00aa703c84b1c0320e458dc4bd1a61185e1b78dc91bd20f242d2838f1c0a235c008800d193e323c1f1884b10521f943ec86171a622c6c4008a4b097a2e542f385d50bd600645cb8c8d1bff070c50c4de1873e0dbc6f489050792) (ReplayFast.packedGroup 6 0x2d347568b3b052e097c1158063110e2484379882b141a23741798e8d097a148a46ec6e70e76333c30186c91aae39b2443ce3311ba1ca444384991d0a0032443c07f110d2376303873b09ae1b0c16182bd1d960c840b380c311b938ce373829b1086126473a4c5388ba13ec035824f06da314c5a64db78de60c0c5f14c539676183430484d30e5236dc36546f9892225b2194c3291bee39a4180832918a615ac3918ee10ac61be2604c9211d7e1bcc41a87630e123b9449246f9967e38e41ef86f91c66019c22d801318113b964aa838116d539a6180832918a615ac3918ee10ac639a42ef8db89dc725a4260896c9cd315ac3918ee10ac639a42f94ee1882e36bc39c4edf8e123b7625e896c98a7314c5a647cf801a1f3a76dca13193e0b5a76cc4910a1e138276bc9e513d2277c4eb89391b6a259a76ac9e91da7268c26289909da312644ad4ecf815a00da766c51509c92e1e5c3897c94df12445374ec58d822eaa758c1631d613ad64be870313d53ac60ad84e495bb003456e881a98a70c0462985dd0ac639a671c88c080c310fc0304e4d89323932732cd151b4137e617d89529bcf0a6c18482bc9b7338e41ef86f90c0e1834761806700263b14043868e9b5f143c6d74db78d860a7c1508e850102221a6d7c49109c637e425b4da39b3e145475884e29b3f10fc6cf4da18c1230bc734868e98a71d44194c74106512c3627184e70a4e2bc2022c045063e08524adc6c90d820b845098e5f007124ae39d8ea309c9091634e82450d310ca619485291256124424c895b083a14fc0b78a559bce3994586899292b70f7c71c806708b63022495c3290a52138c62981551b4238e246eceb5110f1f6c3818c8e90ab295442a452392da256c1bb892a86530c042b685630162144c19486c10d92126439d87cd140a368c2728e3908f217342f28c2f172e003c64f87db191a323c170834f0032221c58443298a260c042b1856b0a4636bc27084e31c7210742f285dd0a7e04cc46e86cb0dce0ca46db8db91d19397e36486c103b20b82502c6c916aa37d2194c563140a38cc1ee84e30e523a543048e5f00d63ab41944e5f80ca046404082369c6738e437c8ec3001d38962938e329b5f158c2b585cd0dc638e41ef86cb09ce019c46e45238a461b942708daf1c711e5e3cb819886032abc18084991bda0dbc1f2806718123892497c289125d389618083e500d2019c1b784990d8a2abc71286070c1a3b1466e4e2586020dbc557849907ca019c0928ec909c9243e6458b531109088e11186f286030c0455783e507c60dbc033841f09c2139c4878ca30a1e14dc0818e251bcf26bc6f3899e9c4b38943848e5e9d97029401b4ec98a2637da763c70512c1302628a8c089d8b049468a847f09c93b0e30382790c193b0675e86531d7f1c244bb4ebd8e1225ca75dce2d191d3ae611380811d6f07340c54eb3801a3aca75ac6811d2a0202759cc8f191a003c3f280190c3233f2758c0850d1e047a757c0850d1d3ab634082270c11355e1538d569d573aac6adc6e31ab53aae2a48b3f0a521cbc29a86e30c1209d46454a1d943a38260e982d905c20c3c7044ea98e763a8c2704ea789822642752c9811b093a8e23c8af09d431454288800e9d370e044aa4e958aa234543044e938aa208ac3064e6b8bd20f8a08fc115023e39ac0354ccf85c20b6466780368feb28d43fa4e1b8dda386c36580e90aa200da487c4e1121e139a735cb8300fd370e6e182c29cb30b6c16c803703b2327a604c4e518120492727cdd113d1243e0af8dc29217243c260890a943b003450e8a1305c1386e37684b49aab1bb46aa493b85e2260449d4e0193be1bfc4f549d197720f8422e84e086730dec4bd4337832a2542194c00d02490bce4bd89e7126e259417983771c9d0c0655781b386de386a058c0b108ba0c041948e6b092e0ee41de8e591c0206cc2b5856d1d3a0cdc73d83390741197632e86530c9e273a32ec9d10cba276219cce9b06c6366a19bc4971d2a1b6c74941b3860239ac72c84971c020ef41dc8329016211741f385e70bd606cc19b86cd1b350cde24b81b3066e0ce46cd4e9f8a22120219cce9d06c60e8474d8dbf0de90cde27e8d9a8367125c00b83911d2a1b6c14b84e902720ce4196833700d6097c36586d1036539ae058845d065239ac2b1856d17693a7615186e10d9539ae55780b09b7f0a7473547358bb6179c1f04329816213e419487350ad60c0424b8e591c020ef41dc8dbf1b353a6e13b827104bd39f625d89ae9b7f125c74a84e9066e36fa39ac30106521cd472cc3bd0772125c3068dd313fa0ce427481651cb11cd605884f906020ca424b8e01016211746f68e7d077a0edc1dc83c90a6213ec03587350ea13a5e37484ae8e6b125c2748337065a0ce42d28391169e0044240864b0e6a1a0c36585ef0db2069c12f828311623a5c74cc997134e12f44e44e978ab2200c410869b13c61bfc4ec4e958722149c0084e9389d20cdc3654c1585463052747c22d0c1939f673e84f9016139f6180832907720edc6f68e8f092e39f42748339142e366a748c48100213a3e1c883930022149c33a84809d13177c2f483e09c0305947004e81939e24c45d289609cd70aa40d94e618c1a10fc716c6fd1a8138464ed8db38dfe279a59dc5270cfe2cea6c3c8b11b0e1bcc37f882d187a)))) (q (q (q (ReplayFast.packedGroup 6 0x164e382883686531b8c29385930d8e1af419445938b2615346e6858f121d164e41c87ff007200dc0408c2b0fc91646114818a881b17342e7804705e601ec2b58563182a17242b681b307be38e40338c1f09ce2eac27080c90652103436586e90b22366c391853706660c74085818b0ff6212c25f884e881b1b0c1548bf48653317c1548e2480f701ec3a5840d09320ca403d829507c6179c67383e500d206cc2f581b700ce37a41b78ded05e602c470283730b2510363a2807a865301ec24c849105e6178471c8329178e36d2194c07b0e961b1403d856d176a116c034806709220a542f0840d1c72176c17981b301622c243a286870651164e36486c5067e2c7426d8da51b990ca636486c51c0a3a7c6e6837316390a562e585d507c501ee14a874d0d760bcc14a87230b2601ec1b784990d8a0ca4303860d1d621cbc60b43298b2601ec2f782f31bd20dbc6f684990d921b040d980b1079235246bb86871c0a3a7c194800f04da082410082809aef1d0414a4d4990721ffc01c803701021f94041807f185700644148d7715590a5605882f300f60a541f2806903660f8c2f481b700ce37a41b78ded1a92393219bc337126d0a562c9807b07c6107c6f4836f1bda126436281b305e602c42d285ef052a339c75886871c0a3a7c75d8329045e0734495c20905010a56248836f0932381c36083e500d2019c1e4892b161230ac19480890a4e384429f817306e60a5458e821505c60c3c6c38d8498571b24136837306792c2624c8ab19dc220ea2c9c07b07ca01a46f4836f1bda0f8c24c86c90d821aec17981b3016216942e885d9036e164c3918347156238146158b3f178e219c5cb88390ffe00e43f28ccf032a017c5844c2b9c0a126436086c517ea3ba42888c2a95630f9403481b307c617640db85d11bd20dbc24c86c10d8a0bcc0588eab15621ffc3f2888500321f74414864b0b29164e03d83e30ba2164c3a84bf58102020c03f8e408b2701ec1b782f301622fd203dc499092201ec2e68db500f6164c2e68e390ada0bcc0588bc715623baa615cc2b0d921b14272848106663632615c6c90d8a163c23f818b182f0ccc2724ab18d921b04362892b15622c746158dcc8b2712642e684911b6a1aec17987230b9a0f7c22d8e390b9215b424c86c90d8a02c45e38ab11c0a383c28884e50666062c2c9858f1d3d2ac636486c10d8a3b941a2818b09b6163c39d407b8ada1264248807b1562305c6dac84b103612ec4274c1785e638e41ef845b00d2019c248840d036602c460b8d4986e6381436486c5163a37343518e9e982f38e41798bc7036612442d28d491c22305c6bfc2fb0de5305e4198a2d182e1bfc7364ab180f60f7c22d8491081a38e42b684990d8a0bcc3a687411c0a17cc75886871d3e38fc194c6c90d8a0ca203dc6bb05e60f7468784910932392c2ee83dd0bca10740d982f30162169403d8d7f05e501ee24886c90d82144c29f873b02d22ac45e384e5023601ac114833d068e22a46c889210de620d43b186ff13b201ec4984ab18d923a8c26f8a05846a0d120d9c2f3053a02c40d9845d155e2ac45ce856b0ada105c2f0833d15c60b0c15e8e71024613442d080c701fe08a47114329801e07346e641b385e602c41948a05036524ae09085291255281660f8c550e8a377a0d9cdb507c628141798c5501620ca40d98ef58ba21d420d9cbf503653bce00781d91b9928161798c5501620ca460f8ed9140a1d1c7038d9a9d9b276c47e89309c0f2f1c7254a0585e602c41948db507c6107c1f2806900ce31546f48ded183e0f242d285ef140a377e6ef8ce69c0b04847664a059db2307c62a851309c2139429f86c50d82048439d81731c0e28140cf8df51c0a1a2a502c8b1062a192c3628a05052a08540dc8e990ab22004525858313a63bc64cc8eef897a26a24d3c4bd134d381e59d8ec3178e381a6dac2f301620ca42b18db50bb6172c7774ee5866608bc4958d971dc93bbe60f8c550e8a3ac46cd4eed9bea08e2773c7451b3536d62b1856b05e602c41948c55053a36d47738eea9c1f12442b685631c1e3ba2775c56b0ada2dec3a84dcd9b9a003a774c6c1121e28147204ee797ea317a772c529001d2fd63718c1f0a262fd42728d5b199204840078c8f1dc31bfc4144db585e602c41948c551b6a1d1c2b188c11b3536d61798c551b6a1d42758cbc701063ab63038ec30d1d36d617980b10652307c6da83df00ce02c41948c1f0be615b42b5829d1b3a31542b1851309ca0ccc3068e6d0dfe279c742c9a11cff13144c74e6d9bde276a6dac56d0ad60a742f283dd173a2d1419e8ae30236168473a822d045220e43ee88290fe600646da883e86530a7422a836f173a15ac2b6833d15c62d1409185a1045a08a470c42f385e61d2c1944e699d6203ba472c9d51396278c49b89650ca62392719c1df05b138567658bd086530ca46dccddb1d69314e629874b05e5355e329858695cb3b0c0308ae498a70bcc2f085cb0bb6158c1948ab11b722d3257dc29b061a3854365818111310ca63a282f286030b0c15e8319018d0bce19484f906520c0417985cd15610bce194830105e6177455842f385e61d4246ec703110f3b744b5452383862bea179c329060215b42b1856b016216942898ab11cfe105c20e85e50bba391c22e84fb00d6314c27d85130a76) (ReplayFast.packedGroup 6 0x366a139c2251c15073617889f08367125c5d580611d86004203dc1cd00f60bcc1398297036613842718e53185628dc5788333052a0964044836f0ad6158c2f1832e836707343a582f3052e01ec1398b7709ce0cc408d81cd03660f8436d83e3168e0f921f1c56b0ac61b2a1f0c2731b350cbe74e8dac852f09cc0e6807b05e602c419482971ca630ac1548b04852f2ddc60f8bab1b36149c55882a9193a003a139c1cd00f60bcc0588273052e289c27084e31a46305451b812104b20cbc36d873b0bfe1bd2197c4550e6a10fc1798ce70aa217247324297839a1d2c13981cd0e8a02c417988ef13a20dbc17981cd00f6158c2f0892a84e7073403d82f301620b5c1398329052e289c2708d230102020c1168a970e8a1a3c72d85cb17710ca63668722852f07343a280b105e60b5c20689d084e707342ed85e707c507360e6832900f60bcc058827311de0a5c1f0832f0ff6307c273808101060ccc305872f0d1d0f8605882f3039a09cc47783e10d721fec3918c1f0a26339a1f0c329052e0734139807b00c20f84756872f0c0d0f860e6807b00c20ca414b80b105e609cc47784551b021fd214bc2f3039a01ec14b83e11d12115427383330d46182a1f0c29701620bcc0e6827311de0f8403d81b30b4a164a477cbc709ba1a922c9c3470b261afc36387fb183e20e43ff8039006e1f743f282e1032a20fe02f883e8ff71b1c26e88ee8b270dbc3fd429787c2073417980b105ae39ac14b42d785522c6214bc273039a01ec17980b1052e1afc363833d067e16b4119812310722294721429786520f8413981cd05e606cc05885a5052e360422a88c0852f0f242c982d7052d164e1e489d109ba0cfc155829687c309cc0e6832900f60bcc05885630ada01841f085df140a0cbe3fd84551a1a144c3fd84dd0d4a018403c8345045a08cc035813f19ce164c728407985560cbc0408078940b2e7c50287f58a263ab4206c4dd17ea0cfa1f0c56d0ac609cc0e682f301621fd45cf83e10bba1034502c2a9046a2c740c5440d8a26274426e833f06820aac119807f1caa206a1f0c1cd0fea2e7c03d856300c215b42b5827306520bcc058840d1d5a137419f86a50d860f823fac563039a01ec17987f50bba24ae71c87fb89ce0ccc30647f58ada158c13981cd065201ec17980b10be60f746868061081a1d42352c2a91409164e0b180b2881b14a416b8e250552103216bc5290556048c6378e5084e70734194807b05e606cc05883c9144e13842718d23182a115421f8121045a09cc2c98e890fea0cf41548ccb107202043f9801905ae1a923fac22d0242289c51b82590fea36842a88ce68feb04845a8800f172a3234469801905f61a967598a3513e9164e13981b3039a0bcc03d8d23045a138c09084e1087e0ca405883c90b4a17bc2c9833d152e36fc352825e8b27289c51b8259052e1544206c30716aa003a14bc8390ffe1f943f987dd1c6a06543fa427380f613842c982f3039a01ec691822d0ac618242b6840d04be1a941398296881b0734179807b09c210fc27181211a4608b42b18609185e15b42b58c15144e0ca451b8a990b2220ec20685dd0e523682206c0810ac618242f986691cc10736206874d03991cae08d8372881b1fec6cd41cd8e561fec179840d055201ec0d980b1182e2ddc5d58d9b039a1c8c19e8b1d0d7209b462541cd81620bcc194872b081a1fec03d8c1716ee2eac27386870bde0aa41998d490d7e1444287800f0dde07344958ef29a930bcc03d80b103660ca4395840d0ff6305c5bb84e70bda2eac199841f0d0e17bc15480130a22143c0078a1d039a359c14082110276295260bc2a9182e30aa3fdc74705e601ec206872b036602c42d2851305520f247548c2b0dce08a419e83631b0a3a946c38e108e571fec3a6872a909f213c4cd472b865215ac2b1856d081a1fec2ef872b1b3531b64d18c5f8992247a395c2f300f60aa4365872b055213846158af1045202246d847fb85e615ac03d8563081a0aa4365856d06521fec3a8872306c630ac288850f0a2a3bcc3774c4b8a223732615c4e109c6115408d806a961b0e044b047fb85e615ac03d8563081a0aa4365832918da2c3408d856b0ac60aa42b6845515e201ac04482291b62164e2f28e38881b01ec1798e5316ee307c41485130b250b5e01b803905c60bac16b883e87c32fd4365432985e602c41948b3f10ce0f841548235001e04841a243e187c20bcc0d985a50ff60f242068c2a982b01ec17984e11a4611541b18d808ff717641f1440d86de307a1f0c3290a9201ec17980b10ad60f8415483070b1a2a621f0c07b06520bcc43385490ad630542e685cf008e2cfc0d983e1173e0d8c18e8d230a6e143c28a8e511a62306442584bf0ff50f8603d832905e6219c2a4856b182a0f8459f80b1081a274422a84dd18961b0c19f8345049e01ac09f8ebb02c6398a62cc6fd191d312e54c8bf58556339a4e8cc1f19cd103603d85cd1c7213821f0c0b10dc619e45888c58865301ec20682f3065217444e88bb9175616940d985d3183e312c1f08069036e2fd2625c3c9185720e43ff87e50fba065417e8c4b0ab9305e114833d06c61d42194c40d00f60bcc0d983c907ca0f8c1b78de900d2176460f8bab09c206dc1948e5717eb1444584c2a90b91213e26489168b9315346e681db001d)) (q (ReplayFast.packedGroup 6 0x1bde24b86ef89c6138408d843500d5107e20f8cf48bbb048c5138c0d0ad5107e2a385450d8e1afc05880190fe600e43ee82e117f60b12003c6bd181a001a1fbc3f701050f9e1f38750800f1af4003833e881715ac27043e780f6177c6cd8543083a176c1f38d410a2a150c20e85db1a82048420f86d7053a15e40d681a50dde12442718a9909d210e4220806b1696102c41b441f8a8610742ed8d410242107c35281250af21aec35e8c4f09c60cfc60681431ad9107e1ba838d1bad04964448125035d0f9e1f38d9b0bba150c28a841d0bb6107c11a801115b9107e50b860d09ba31640b286a517ea0d121f3cd9b0a86176c20e85dd0bbe01ec1f386b10242107c36b829d0af206b40d286ef09222c5c274440b82c2102a20fc98d04e6150c20e85db0d62048424884e309d210e4220841f11121bdc0d7806b0552050c1a146f784b2068c1a182ab10711ac60068b9487cf366c2a185dd00f60f9c36b8579035a069414e86d70a86176c20e86b10f5a1bbe3778497093201fa377c1211532348c27486ef08720e345a546b189221cd2205c14101650f9e6cd85430bb610742ee85df00f6169420586f70d760f9c3d6812109c615ac11686b08f5b003c00887ce8def150c2bc86f707cd1cd62b58d228def2224358c6090c9620cc51686fd0fe91a0e1518b588817150c2ee85df00f6102c444841f883e15e2205c491083a285c304840b095e12dc3618d6b1ab9176e3368c408b93374c592456b89ee39ea20fc491083a1adc2b1841f024213a44708bc48ac7374c3368c96883f004464f8848883b10fc335860687cf2f8c37986f705fa25021efce711ce90ca64ea893713ce25946c98950851b09641b942259bf6268a09cc49109d2048c11482250076100c125412584b20d02058c5450a8e00da03dc07b08ba08442ed807b09f202c410883290272356c371873b1d461a0c664807b024a2d34557824b892e004409084e8827301ec27c821100f6049422e8ef507cd049610885cd0ac60ca403d845d1c720f7c00a8497076e13a409c824b194604942b586e914dd092e03584971d1e3a5c4548e770dfe37ba108c07b09f2092c3a2828d00f61174108824b0b920f9424b801518460dbc19486b08497084403d845d17aa10745a7824b11522374723424b816201ec22e821107ca125c1948bd5083a2d3c27d806b06de00541f3841f18460f242d28e8f0e8e17bc458806b1152295439a8b9d034e0a7418a8d9d067a1adc125873b042a3a6432581b90ab2200452585830dfe273a39ac6d9190a22a46c88d851d4a361a20ec07b08ba08441f28497065213ec1b784e9002a308c5ea828d024a3924043841d11823ab2146c07b08ba084427d806b06de308c4774211851a1d1403d845d06520844629849707720a342e480150ac61ac62748139024a021c7568df6851b01ec27c828c8ceb0dec5c3456d92ea1c144be428d8422314c1ec83b707720ca414687ad0ad722a446e8e76851b084462983b9092e0ca4274801500f604e40928087076e158c2b58ead051a36f22b5c21118a60ee424b832900f60edc2b6856b165213a4146841d915223746e7428d8272328c25b4211851a1d1410844178d9213546064211842213e403d4211851a158c194807b08ba02c439a8417083a0f645a786b116762d4427d806b1d1e135c1088c0d055619d239ac28d0ac60ca403d845d1c720f7c24b83b709d204e40358e8f169e1ac645486ff0ff626aa146c56d0ac60ca403d845d051a17845da8e39092e13a409c806b1d1e13e46cd46af973a0a7418046778dbe12ba146c07b09f20ca403d845d01620a34035811b028621445a5833f0d920aa415584e91c32110421f8233114a19d603f8676851b02c403d8563051a19d41ec80791b3519de5ca800f188d19d62b18e3911dd0a36194807b08ba02c42ef85dd0d5e38e41ef87cd002e0edc3738b4b0cea079409c8121002201ac33b828d16691abe2b6832900f611742ee8e3907be125c1db84e902720484035890b06c61abc35187350d61242e03d845d0bba38e419483df092e13a409c856300d623be7478d9a8ff737ac4ed47f59362263c54d89d48ceb19d4357848080f33a3c11684d7087e0844606807906811cd61128e908e3300ec01b84b68db713a41088c0d055638622edc5cb0baa0f9a2e4c5db0bce0f9a2c9c24f0c190f864eb893913be259c4be8dff145e148a1dec27904ea0992198c98b098a2672194c53100f508461548229068901ee03d8015092e0ee41de821107c20ca42738bab0dea0cc438c458d8dc22fe2293c5110a2a0042206c29d0d950f8603d83b9077a06cc773821085e71c646e1421180f60ee424b84e100f60ef41dc821103663b2214ac6eb175109ce73e899e8423144c14a80b100f6005c1db83bd077206cc1398069092e139c08d82f307ae0f842f6840d06660cc41e485071b3217d462a801501922eac2d285110a1e00440ea8dfd1b1e084435b8e090b463a94763864b0de6084e415884119d508466c785ed0bea075436585370b1a0a0410882130992042c485440d8e461adc35e833d047209d413c85a284e701ec1dc849709ce046c14a8bab016201ac1b187230d7a09ca1f1cdcf1bde1c1461c43e18e9a0a52179c56b07b6342c39142958a260a5214bced90ded09ce139833c852b01ec1dc83bd0366) (ReplayFast.packedGroup 6 0x1eb200ec01d03f517c614e8b9d0ac90026004874d0c5500263a680088b0b00345cb44ff88ce160220fc565165e35f21f0c6d506ce1c8a004c02b083e1ffc18183e1005617c424685850b4a13fc28785150a22002419cc8df097a238a004c691102e1bcc4198a2d0ac220b44018a930bee376c37e8009191e25441198b9d053a0ce419e8ba50716259227fc02b0b4a1bcc41a876310661d841f085f109fe18922b2c33f067a046c2f944ff8b4a159427f46258c4a205e37e89a08c4b16943798833145a15844168803152612342c285f70d221bf4004895106722e944b286251be118ae37e89d48b0b18ac03d85848fff1bf449b46258dda2a140758d5d0d4e18923e4c54f1121189624886ed15b212cc1fe83f901d23a5438c433986ea0ce414e8b9d067a0b5c682833f045a06c42d082c288a311442ac4621971e132448e4565812202342d281f90386235414d8091011e15941d745f3845a01aa2c2c62b087215a627b84628acb0244047837506f60ec446c8347067a0b5c19f822d024615ac03e87c88ac300cc018858489ff234417e8bca89fb13f469144cb8872118a227c4c91225107e37e89ca842316941e48adb04210f8e1268c5687c31d346cd437987a618842ac417388be0842004c19505fa1bcc41688030aba2dc42278833145a1d8400488350ec61edc0b9866106f20e14124862510322e043b7437985fa1dcc40b8d010c49064e1aa83ac82e7065417e86f3105a200c2ae83cd106628b43db8b711776064c6818bdf056505560aa8133826605ca14cc0e907f200ea107cd4b121a132c4bf41c186060c14481402b841e27a44eb83e30da6107c56e89e50382150c317802b0af225f40c682df12a633ec5198ab68383083c14c820f15ba27944ef89e90b4a13fc2b483e10382158455841c1841e2b744f289d70c9a24e42b4897d0be610444f488c711fe0f8c2d28843068e0d9c2238565106620d44128a2d0ec630140e08ae116d6119c2428379141115a610789e907c61b4c0158a1b0c7a15a45a289a3018a317a27fc20f15ba279449c828913d2275c4ef864d0b4a254c67d8833104a1a6c308802b1bed0b7e5828b18841f13fc54b841f07c624ac31786d30a8615e40c68add0fea13fc2d28b0d0bca06ac0d081a9041e083466e84fd08722e7c035813f027a0b7c51a810b14a90b7e21c806b026e0d1c27e82df0ffe1264271850f0e123b8a586c41f07c624ac31786d30a8615e456e84ff0b4a2c3258cc1ad09fa2e7a586c62f0a861b4c421834704b22c140d78e6718120a945878ede960b09643178543034a0d9c21c8cdc8acb16942b24a778e1225aa2b2c6f305c615946db492b89fe37da421c6d3125515b6384856c89ff0f8c015862f0ac2286c31e8569023613fc1b28a77053a034453e8b2b018a377457883a110862952578c0870a2a2bd253bc3e30da600ac50d84ff02362b7431785610b4a2bc42f28a771866373c482c705120929de6e78a7715371c144e74a778cba1c144c4894b12c20bac3798833145a2a6c53b89aa95e30f8c0158add0c5e18442d28d8f0cba24843798833104a1c144ec8acd12612b763a683e29563210c71348ef8e0625f21f1c8ef07c63ad2258c4910a1e12c254bc70912f129be1cf8608946f037401b49ad977e26b2460c0c505751cde03188c103b21cda41fc83f12d128d628786ed09222b642598a2f91c2281627084e909f6328a4f8c8e1095d242e5c7890890871244376884291df0f8c6ed48c18306018a428c903099224a241fc4c512d5159614d84910dda210c2a285470aca38546ac46ef92ae13144ac441f8ace08421f6cd2309ca1b242fe834287cf2544175896487c71d44353802a84e739445134079931e0fb44d8402b80f60f9c369802b0a8615e43fd82730fea01e427e8b9f06ca01ac21c8c1f1d6101e62a18259168601e45cf42738a86177c35188890c1100ae01582730533179476a427384e6151c0158545106e048c36386bf12160f9c36984f918aa1c8c51383630a22145476b885111dd09ce01589e907ce1b4c03d85a50af206343fd895304e617940d48e1709fa30cc3918c7b12cd09ce01589e907ce1b4c4858ed71866389a015cd8f053209cc1f384f90bca00ac513850f07c500ae2a3854500550a66139890b07ce01ec2d285f30a8e151436386bf0cba1b4c27c8c550e460d941b18e3500d620ac245884108c60a6428384dd11821c9c1ba88ee85331b1451384e3065a107a139c3e70da601ec2bc883f053217940d081a9131a13f4391836500d61bbc41c8a270a1e09ca14cc83f13b6274c1f3807b0da615e448586870b4a17cc49a87fb1112253c36984f90e460d941b1829905ee01ac0d787c7091605ec4b1846308620a044e8c38d0716003a41fc9d10bca39ca3ffc08300fe02043ff8edb107d1bbe24b86ef086a14cc5f649d187ce01ec36985790ff6242c34385a50be622244e881a302f613f4391834706ca248414c806b0de6122c41a84630ec610c414083750e0a27645b5893093a31b4c2bc87fb035e0964495c4f90e45242e3a683e691df0d146308cce918324843828b0d1d0121461c58d408f8f070c3e38a2f18750a0615483450502048400748498556309a3fdcc55035a13f23fac4970f9f11041e3860708fa3ab23e6cbc7046a062c21f860904fa1a3a3d6c3f9078d))) (q (q (ReplayFast.packedGroup 6 0x1c8c35b86bb1536002401585ef0bda009c0b98dc7152a13e402082270c26252c67d882d1066200c516886b04020fa424584870a7a14cc57a84af1642042c081830f1acd05ce54a802b001217b40b9817f0e3e13e403d84cb1a1a2a5a0bfc173152a13e40bf88570c6e2a5c0b8811b07da0514288851501821ac411983430d920aa42738441010105fe54a84f9001200ac2f6807b0e46132c35c86bb0d7a1fd46cf8da30d62172454b4173833a05cc54a817f0c22214c11d417f805600242f6819d02e615b42f78041004e2a542d2807b0996343475e820906d605c409f810b02060b8c18780cd0de620ac5068709127a05fc4aa42098456194c12a8259105a20cc4158803104a28b45068a93179a2a3c43581b907d208546d7830f0e1224f44b689550f5a0fc41c08a3116bd06760b9856d004e2a5401580090bda16944a682fb0de620b440182110e3e132c6868ebe82ff0e045af41738ada009c54a802b001217b42f7820902fe05cc0ce8611041a08ee75e8227805600242f685ef0082009c2d2822704571bcc1158b8f127508ae67d8cbc844f194c2d2882d1066200c4128a2d0d32120c100420d82e2019403380410b4a046c1f6850f0a22145429981b505c61bcc4168833100628b477882018b4a194c1088a50836b042460c8c9f05460e2c2b2419d82e605c403380410b4a01ec39186b90d761af43fa8d9f1b4606740da82e3061e1bcc419882b145a21045068ebd0ca6160438483e912aa108c1c08ceb0a660b2c5e284a712d906d6084810b193e030476582311b4106760338b351a0a327c4fd83a082e7215c03d87230d721aec3fa8d9f15ca10e40358da302e6097c11682270e121f6a0bfc02b001217bc54a80270ada08242f680410b4a06341368201041a0674033806502e206d4085801702fe02d46b983e50456184411d894912e60bec1a482228477194c2ad88011006292c4108581103e1a62115c171021604d42a880650e46182430686b70d7632d423c868f162e143c69f8ba7183106760c688570e46285c35c86b70d761af4572806119de10e4325868f00d617246e9823b033a0b64040893b013a1bcc416883310061edc4128a2d10aa2f34384889b12e624f44b589550ab6340c2ae83cd0af60012104c5a5129a0bec379882d10061edc10882090456019c1458ebf00ca046c1f6850f13590a2e39186b90d761af43fa80610e12368c4bb87cd0b923832115c8570e461ae435d8ae50e1210e44bb806b045a05cc12f4209929a16940c6826d04122adc2ad89770c2221243918a1700323314115890d00d505ce31b8099051633bc30684790d1d009e0b98d8f02e6002454a802b0bda185c0138a9695b3124476c850f08b21a8c32281a7057915b627c8a9483032b4430b4173952a060401580090bda17bc0b98a5486d3367400981231655009e27c806707c20da4032829d0236107c42183ed04ee08d42888515004d05ce2d2831500822b4430b856d06ce05cc1b3848b008213e421184310e3e118a218c431086a103a2b6c4f90daa1c8c308856d034e349456c456d857a0a742b64ad9831a069c2ad806b1002122c5258423135a2dcc778461789f21b5442b807b0c2e1c8a568c315018a05c4551461789f20d9c38f84cb8916132a2a9c6d50e46185c062885683032a5401580090bda17bc2d28180873f12c456c8bf28303124428786a309f2138c76c836f073e2d645bf81811bca2fcc41984b10e0a28b41f4886b139d060636a8b0f06122b6456883c30aa606044394b7f8922143c35184f909c63b6436a862508720d9c1f0863710ae168408c82c3033e1c625accb5913390e7e248850f0d4613e42718ed90daa0c541cf8df706c2315408d82bd08b2069c035439f862a124428786a309f2138c76c86d508720d9c1cf85a10c2d2dde5c78cf0889f113c4cb47f7977a247227ac0590fee13d25afc2eb05952d66264891896a308d40c54b3b8aa2062a54ac0090ea11a8e3618b131cf10e7e0d384910c4a39e44958b7f002615447498b831d720e7a2b1c6b90ac500260048e4f0d4528ce0d8818102fa240a351c74d001200ac4e68a330d462cea448c1b91ac5164615485908d4727a44d188910d4e27ac37f89df00fa289c41b82350aa21a8a448c9eb068e1bfc4ef814310ee22445a88b9d08ae2f1c6748a95106d2d462d289531bf21bcc41687b7098a0abc4c881950bd224e2519ca331677002475a4a3380122cec51980091c0128ce513807d106e08d415482d70686057408d887714652cee4f58e010e0625f427d856b10ee2cec11688910cd619b44248d41106e04845a2c2a906852cee11688911706212441b4b358d7a331408d8b2984ee0cfa564c4e115921392592c013018d2c6656882ab0d952c3626288de80131d340044b05816a088a351c6a30c112b76262898495b70d2417d83aa95631c244b4400980122d7a53cc859039128d637f899a9467154420e800f0cda3a52004c0090dfa17a4742422b833a08ac12f4a098a9e1104128492b8e3239e406180df189a319a486c439178d177615585dd196e0032481c84308721832448c54f088210742ed824a90870a74661806a80131d34004481982460aac2ee8a79068a1494119800c860f154415483068fff0aac2ee47ad8cc20fcc2c0400980122d7a315c38d07161ac2312c54f0882) (ReplayFast.packedGroup 6 0xcba2eec1230bb922061728880966316f459840c78d76031a015c5a700551f1e17b87c687bf0a6c1ef43018da20c02583c6ed160d2efe3748d4c977b08d468447758bfa1dd2595c29d1655107628a841c87ef380c1fb4bbb82ca36525dcc4971da12ed61528ef297530aa46e646a38d921a8a462c6d7118906ce34081b292bf15f44af4ba58dd638ca575c6e715d52e5e3728d28972b1b94624466f8dc619ba562c54d15892e4e2a08cc681171b940454b8b8a8e33325b4c6ed16d12dfe3718cc894a71ba45294675864a19d25b9c5191abd2cd60448cd289570a7466540af895602ba3e5c3b90f95016e12e805a9667023c04883b0960b18bc5824b118cae099c2c14b0f8caa27fa331c3830cc61c9a582c6d317152bee0e385828477189c11d48558e96215257ac6df0965191622c864485331b842598299095d2ba60d58de694e306945c942e9817a0ba45384ad98e12254a564c6fd1365244e761850b0c19215642a8912876f14e41db842a94e71b0427084e306de359c0208adf0a7a10aa1dbc429076e2aba439c6df0df5031e14d8499092e29cc4298872814f029c09a80c6928f251c309894a957f0c346394ab993be184c52d8bff0ab52a5e1448d1e910322045484a95993e003409d420989220822549cebf13c9294613d81e89463278c32989ea945f021c7574a0588c219224fdc9a313e326cc25f891e93871bf46ec48c58a8e23124afc65d0c9a277a4a4c00f1c1924ee263891c922b0a7c64048999d962262489c7451c6123760338069087213dc2278ac890ab1d1445e4227801a089a3fac6e10fe9032627d80c890a705ec01c47f5861a1fd240fc4910ced1fd636888c905362bec3658bd10a9e3b2a3e4c491150a28bc257478f940a2a1200dc0bf00350a2e14588a08e2306ac737437786ee2afa345c2f112c118d60438e1c8c4b2e7c2718259026e01aa30bc037096511461f084390c0d113622684508c0b276460289308adb021c042868a89fb0fa45a744cb8f1e05aa20ec4710bf213ec20e444f8ad62c5c270441d822a139220dc8dd1be5103e23e8b3287db2fec49b439f87fa2d3a1b8c43f04a10da621f88a0849f218c127837085ff05640b08108851710e46b7427380ce1184564426387261ffc03f423b8a861072115c6e51621089e00780110fc908264f884e0836b1b9c66841b387220c1c04041818a9e11040d941338d8a048c302884881eb125c3e4404f81be00da015ca2d104a195c2c182630d35009e116819d142e20da00dc0bb003500260158027139a275c00489e513d2231c47f8a950bda10442f781eb0b4a013c4ef86130c9a03d40c089531bf233ec5638aad1ac6302c419882b032211244128a2d141a1a6c5708285076604ca0c0c9e91bee268c36a839b139a27944ef861309f20d8414e8181123e0c14563818d06d1060618a8ad919e103d64ef864d0c26231c47f84110b4a268c07a89531bf233ec5638aad1ac6302c419882b03220f4c1e68825145a283434d8ae1050a04ce23384850fd21dfc3f08773039231ac1fa40f589f231546fb404f804e00ac4e689d7001227944f488c7110623fc54a87130bda169426685f7009e184442b812901ea254c6fc8cfb158e20b40cb880319fa268c08583d30176016411183490e2103d654a802b001217b401389e90bde0604636404f89f201ec26589a307c2254c6fc804f123e04cc05e897d06923362027c9e513ae13e403d84cb07c2254c67d88350ec620ac506882d0f6e200c6fc89a3139a231c44188ff0b4a03d4113897d06920d446808cd90176042c30d87590f1e12f44d98b8f12ce2ae4654814b02d5009e54a802b001217b42f780271392372c2d2804f128e06d448982ff0de620cc41588251082244c17f84f91386271c32985a50e1225c4099861110ae18dc429869b02360fb428385370e4e05141d28b04826713e403d84cb0266343439182090d721aec3fa8061081d06d64e389c3009e251c27c8653008233ec41588410e1225c4113863510ae18dc429811b02e20fb4283850f0a22145467581b5061e257a113c4f900f6132c686872304121ae435d86bd1a0a1fd40308da30b920e845c7840e809f185c568844e804f009c0278d8e84231adc100c6bb0965042e2ad801b0ab1013e013810b152a080431b8a550922143c27e8a96804f009c085820c804f1694004802b0bda009c08585ef08220844115865d198218440f58dc719f620b4419882b044e200c4128a2d141a012402780550ab633f434d86990ac221ac547819104c6119c24283b30fd21dfc3f0877303920fd4178837f15d108ae004802b0bda2a54013810b0422184442b8129198210442d28b5919f6089e329882d1066200c4128a2d1526156c67e8bcd0d3221ac0cb844908ce2f0a106c20d122908460858201042213246c542118e0a245a106c4c913310806085820114a9082639186bb0d721fd46d180610d7a34142e48b43001e09cc27e80350a66108a100c02b001217b42b6810b026701ec24886250996143c6d184e3026614fc20d839e833b08b4424417f84ea060c0f441738246020a085c10b02e6363a085c173153600ac00485ed021617bc01381731b8e010454a82270c26252c67d882d1066200c51682010e12122c6868974821705cc0858a9b0c2200240b982271b8d042e54a84f902e6)) (q (ReplayFast.packedGroup 6 0x1d2c0aa816791ca1bf43dd41558bd6010418d83b70df608745398ea103d103be64980ef0e96366c078c08501120a8c370823315ce0d14091895b15ea0202077c33305461b84078874b08623aec28884870ffe03bc61382e1023605540f18b1d02f6060c1b9853f030e105c19740f186660a8c37083130e960b6416d843103c62c7406e8c37030e046c63787371b3502c664985e10e96087c0b38043016202240428ba9181e14e42998a2719820b12058c167043e1d2c64985e107ee02c40f380f10a0a14443ff84aa81631d2c21880b10ffe144400640b18e9610c437080b101de309c5dc815509aa136c243853e886314542c643f782ce087c3a58543099e11143238e9d054612646548565186e312408d84710f99059e3a58c9302ce366c11983f71bea10c452b80808863150c22083d90f9e2cf457243f785522e2c183416799260ccc10f874b0bc2191c07885050a221ffc36d81670862068463083f70aee2c741ee859100d51b6e2a28547010510c657b816687ef3184637416787ee0f6404140f18bc2145409087ff01e2059c29d853d15e238141ee84310841191e22285050a22191a222c51518f90cce3708d1c843f1d2c64985e11906087c36d8c7901122ea416280150556048c5948c0d068a0dcc033856b088a0cca162c2c516da0aa4117833d068a312408d8c6f0ae52ea604485430466327413e8ba916da295e1558a5697532ea416b4b6d96da0f640404c9d8466150c43c82ab193933163ff8089189a02045d4c2a918922ea264ec2330a860c1c3078b6d0772020263ccc8303ce17843a586db1d7614443ff84ab0c8f10fc63584fb197a15aa255c2c518f212ac64e83d907ba15bc3238082993b15dc5b68889198912ae2b8857307b22224255833c98f331e42bb857118c20a3263cc3d907ba12ac0418c490ae6191e2c8864698932224624828c8db714540908c7d02de1ffc63c82c50ad6105c36d8c9c843f320c2f080410636087c0428c190a6e1ffc079813a843f08740f481a1163a1d0c10f4333845e0ccc77684e6998b0aa419e432d973a0cb402d845909c90c0614e8ae3067a046c09183e30601330e36186bf046621e2357c25b0d5d24ee4d0893b131d1bde2b586f68bb7189c2a185da8a0b323c6988bed1a82235c466850511a5330637087ff016203bc5dc4cbd8a8608b4238860c997332742b8845900d531ae03e8a270a863ac463584e4989b110403e856b00b63a3a61bc2a3068a08bc0c18c27186e313265bc2a315ce2bd467381230ffe13a421f8c80996b1d2c6cd495b8d9239644ad8cab86262132654c4971c0632a2058cbd505463a742a280b11a6932a601b895a99472d0c116805b068532762bb825b0ae131e60908c791c0932666158121144e37242718bbb18461b245de834299271d2c5e9c81719262f4a5e0c159010e37245e0853e9927324c40b4c17982e259a649c6fd1c5132161558a9898fb30ac09087ff0d4a01fa615c085010e30aa63cc53f08a62bc22c6c121010a0a8c1c68c27068a30343ff833f01c215ac37b8e6900fe308c0c18af10b1a019c1b948738bd621ca43ac06700ca19223b4c875116e23c43b4486d90da22bc475876897ab151c63c4b2996520d0a55fc9d512a224dc63e8964947312cc25780df07f202c463c88a4903f0f0c40f48299472182a292c6df0622149455f882919222eb60758c9e95eb0aa45d64abf8a4a124457a45258dbe0c444148524929b124425784b3190a0ff44a64873863621ca55cc3810595178e76087091d361c9a18bc5e3062e30524a6cbf3128f13a465584e28b2b275c4e689e51272277c4af85a70b2a2ae44a9818d157d14962908525001e2f52414c2a3071632623f9c61314b51f1e4a3894c8d070b9416544ab85560aa441484ab0d0600643ee88370fe616cc3e34c85892212bc25983bf17e613a2640c38b071a3aea63dc2350e6e2f1c3048c4d087e31ce13f868e836f096c0db4c6f84ba0dca405c25d10152a960728aa498cf09642e44ae58a862b9463584e6899f319c2674c6b823611c2267c5430c6210e42678e031d59319e318890c8267048c3628133147213a2131c1b3001e362413148e591ca27aa51cc4391739202e3248a0514710b162a38545058a0064414883b0fba202c3f94c6180ce0194323480b8c9a18544054c598a860a740d28b5098af01940d6886e901716cc5e8880b1599133e2a1863108723b0c7568ae5099e10bc27481231d611fee2a1862f0ff6314e2bc807b0ae5313637082a305b1312e1f885809893046c1a24c018ec60eba521cc0114852f0e1c082e517853106142869a8a530e4c13141b383660aac0918c6e84c7048435280850a52098c615c441049506ce34082330366153c220860e984f1b8415182db19260b82573c54f15cd308e220823500fd305e37e8964902f205c4d14c15835629c4137c21f043609bc0f44c098b4e296c4058ad697ff0c3c6a94bf992fa1d2c4e14ab39566247a5fac7031c5d2fb6006801117d9206e0068011001e206a5f6c00f10952f8e5f1885512f21d045334b3d89f611c2246c48d16792f8e42a8e4697bf18740cb855a865f0aa419742538dd2094a1d1c62f07452cc61818b30818f12440634bd58a4a38f25e8c5b31bfd257e348895e958b1bac5624bc38596035c06a8d708abf157c65c432f947a) (ReplayFast.packedGroup 6 0xb9454b41e18d9e32bc0dc81e115be38ac37e89e512ce273430c8a91176e0092174c2a305d209440b38c6f0ac90ba61c68444858b019c5a342c1887e19ec522429988f211d4562428184520d0a138c49709320872128c0b1151228ec2cd421f84fe1a3210ec0390076167a104c29d147d0626008800f0c2d061e144888082cf1ffc63e88670022003c01d816683030c1c33e800e82cf351c48740b18b3e30bc2cc403f8bae1b74204803f016104ee1fd83d901e9031e2a08409018e291a09cc47908ea166207ec59b08fa167a06ec3dd1a19031e429859e8163102401c859e800f1d143788be30e9e031c058850f01fa324435b86bb0966001c64f81390d9e1b4436686bd0d7203746b48c7104e204ec4a682c50bd60c6c621413b82661cd45a188a100ca31bc09d40dd8a1e0372003c12102c2001a09cc6d10d9a1af435d86b90532149407589d1176a2224624833c81fb1d3c05880c70a1e1aec33b88e109d2048435b82090ad61b3435c80fd147609446cd40fd8d9a143c36880dd8272366a063c74f01621b3406e8d9b0d9e145436685111d761b4435e86bb0d72031c11980fd043e0ba4638816681fb0cf41a2811b09a2137463780fc81bb02c43668d9b01621b3c36886cd0d7a1aec35c80dd026604e419782e904fe059e324825d114204ee3ba8b2882731aec09986bd0d72001c3ff811b0aca3134637828d0f9a339a099c06909ee348a077c041063604ea06ec0dd01621b343678817195e1aec35c843101de04cc64084871b3e10fc27b856b11422d0c3258a3b0c2204e437e89d713ca059c4e641398bd610a402082fe826702c4366843101ba1b4435e86bb0d72001c08d8b21026604e46cf843f09ee15ac2b28c6f1d1d04e635e86b91d7608cc64b833d185e3312077c0b10d9a10c406e86cf0da21aec35c89d5146204e464084871b3e10fc27b856b11422d0c51d861101de17ac21480411b5104e605886cd13aa28c421880dd0d9e1b4435e86b70d72001c590813301de184439b82e119560b62099c6bd0d761adc1888a1d05b6367c29d8cb31099037605886cd17a5031e1c586bd0d6e325c1198c2f14ae0b8416c8313117102c6058850f10aa1b7c24886770e961d3c063829d0d960f0c6cd829d0d9623240998ce6818f02c428788550e961b7c24884b30cee031c40b8cad01ba0ff41fc81390d0e2c6401d82a90d9606240c38d6b193e06041c580ed10e60b120c0c2a905020cf41a282550e5504e6066849115ea32dc6738ecb182e2064155812301be1774172837516520b2c1a387c10f6e31a40aa8ab281bb1d2c6cd80b10a1e2154248867711c213a409186df041215ac09c874b018e205c1f48af519ce207c50b860f0c22192c06e86fd13ae26442d589cc81bb263c4ea85ab1395031e248850f0cee1b7c5ea80c714720fe414c894d190a00ea063c4910dbe143c3a586770412238427d856b197a366a058c8550e9e02c406380dd196a1d2c10e8181043e2e743248065033a1aba10fc4f70872381460f8c710742291413b8ce70a9e183a0c0c29d030215442a78ce7024604cc28885151d7631c413b8829165108762a184cf030218cc2b58843046617f470283a08303374c5a182e912060e842b584991846381206ec0c7043a02c414e80dd06020d845ce8d9b09ee239460b8439183e060430886fd13ae27944e689391812192c183883700fa2b9c6618526830310e460f890d0302339a07ecc1f03023ac206ec0b10e9603746cd40f18b662b3206ec4cf0be1031e10e80b119261d2c370830d0862223406e8c81090e366c288830d0dc20a743fa8ae7087e1b1424c80c71c063ac411a832d057a0d0c15f817b09aa293c07e853e81bb1b84649830d111a1d2c14e82d905b60c045ce835d09ee122c5268c310582037407e853f0a223aec72c80f107ae10d43208568843b324c199874b102e087410f82ff076f369c4d8432f8742021c28a81210d1e3264651844e85d3374c5a183a10ad61454691421d8162324c3a583331b3629943a5881705d21b042f8844509ee367c10e82ff8dfa27c2174c74b1b361d2c4d88a650d8217c422284f71b3e08746d342c585fe0b143dd41e39b5206de37e82e8816306dc05883750e96078c17f86fd13ae27944b3895312720d5c14481c311010bfe4ea89eb13c6259455f893714621f142d981c30f550ba64d189b312ce254c48f835705d1078e05881b70e96324c10f81e285a32ca442482a90101087e020831b05fe0e84044821c836f02c464986e1071a0e2c199832f0e960edc75d8511036e0b142ca41b7871a0e2c75d82a30dc22b9c65b843f043e1b1424c8e0305a23ac411a81b703150ede649832f0e960ccc02180b107160e3437085e1111a0b446cd82a30a862a645738bb107820edc1fb86330ad638b4288843f18d50fde2a185731d62222453743b78a86323c41d843f046a062c2b78bc6865f324c19980b107160e3464183130e963aec288821f1b350b16458865d0dfa03ba10fc6e1196e10fc3628e03148a31ec325861101de1bf44eb89e5139a254c0b3ca43127103be4ea89cb13c625445218936816302c43a5881701de27c20aac6fd123903be058874b0dfa36a2058c155010a022407780b119261d2c0b3821d8bd6010418d8c0f0a7a30620aac1550e96078e6d486fd13f5055607780b11926))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c207874104c608ac4b2870312a908ae3a08263083611ec06683770e061d04131841b08f603341bb8e8d05e225cc4fa882b141a0bc406682cb06ea08ac34087db01c637521bbc2f113aa25ec1bb89f488f71b94542440f92ee1c0c4f1440384e60f7c13184030e06144c248843b107d100e289849108761d0474243df84e61d0420d82638366098c2948bed0022327c006803b0fb22c6a139c27313b61d046d9439790421a7a179c4fb0ad606a4437427385e609cc2898747072e124437284ab07be100c23d84910a2610ec6f744038e8e27644cd84ab0dca12442898123024206242fe840f139e2d3c4b0868b08fa100c1fe803b13ea08ac4c4882d10560dd44018a0d09661efc06689c516be23144a5447b88f606241cfc6e50a260e7c3e4440f8a26136a1efc6ff05e50e5e1cb82f384e6144c3a3874113420bcc6f986e5095611ec64783df0c42103a1efc51309b613f42ca42f38e82268428985bb092217aa14cc6e30a261cec1ba8aeb12f615042bb89370606227441a876316ce2dac4a8834705363a0c36b84991c060a640d283df05e517f62038b4e8b771d046f941bf851206fc3c883ae84e71d041398e1089571b942488513095509ce3a082730b7617f45c786ff109d17f65c787f68b771d042dd8b4c8bd710ec73f45bb84e61d1c289839102ce08ac3258b4f07d216ec4ec8961139e16bc2ebc58114c239722ddc7470e82144c0b38273169e0fa437f859593ba25944ea89e30b5e39745308ae0872f0e5c37f89aa872f12f451a42738e8238443a0827313561bfc4d842738e8212f46dd41e38a92356c2ca8397087e2cfc13981e2881f103c31a822a89b71b9424881b508fa12ba1b8c1d10cdd094e1638252831300340c44237887e1afc36083710c1e136c00982368b57195c57d42f385e6365a2cac6e71ab619e42a483971915093636b87108473093411c458d8f5e1e62205c29b081515de0eb8d3c881703842054505897a229a1e0c09513c214144e34095812a2f8449a4395872a27844e385bf13150e561e08395131912ae27484ab095d0f062dc83c08adf1b5c206434b8f2a066211ec34b075608f4193456d8a82344a00ec289003901ee31786d3160a01ec2bc4569924a329c6124567898a25a2186c5d9061914f602081028a77010410c452591a22f2c46745058b8224ca26ec58113a9136e043843f1949135618f821689a7260465f44cf8bca345a255c475077e251a23dc56d02ba1cea227ca690de511164a8805f12c910d62f78043084910c62a5854d0101105e29486b085a31b9c168411f80fa13842718439022a21dc08f440b86160b6a0d1c547034615ca1fdc5a90b6a26121fbca1b00d61c8c12c857287af0c5467943c3939625445b889368783170c4c243958b7627221b4c9e30b72272a197c54b0a9a01fa196c9e3159a24da03dc56700f50c461ab822283ab075469e430d83aa1672180c3bf11690bfe204859885d3213417042d1872a1cea128c2a1147d082633e8abc83c719ec1b441e18cfa183a0dbc03b0072020410e859d0a921a320cec3191129059e1c88b7e818f1d1400380c70a9232d2099c38112c9031e3a780c6819711ec23f8598818f1d2c0638021000e1b7406586c9092e124426d813302ce02140b283450d4a060c3468c1282cf1b74007822f068a094413f85d508122d4a099cce9019700840658133024205943528d9a8267001c01080c701960aa451e86cf001e059c6cd40cb800e032c2e580c70042366c099816790ce19f4119860f09ba110440582d08267145475d40cb800e031c01086dd0a2a02c412880cb1b3619f4119860f14ae110401d40cb8a2a149c006821c819309d413c859a818f1444010c74b000e00842a48d9a80431d2c00380211b360b0421f867b06e2380c20540218e9e008201fc22d0c5a1822010ccb5000e1b740658013002e00842ea80c70922102401f800f0cfa243a01fc0070196008406384910baa172c2eb874b02ce274411a82a9002e004c0908343177a163c01f818b065a0d7451940c785521bd2010c0070e96032c0b3823505521b7409986bb092209441c6812106860d1c0ce80c700420cb44868b9c8043001c36e825102b205841ba8017002600fc37d82e3019206dc0108cb0836f278c49b895113960cdc54b40c995be078a01fc15902c20dd4003803f008e06dc5e080c9020506de0db893a818f001c36e816704a2056424886bb002e004c063841d178e15cc2b884d302f614fc20a859e833b08d415486dd02ce0944090834302b2124435d8017148a16642cd8bbd09a610240bd8aab0303105429f416798fa0602099c0cb046a0aa43a580070dba1bc439a8209147a32bc367813306ea09441c6812106860d1c12c818b03a20bfa099cc7d02ce096c58440cb800e032c2ea8133092e12642488db48267001c06585cb0e961b74099873503c20ba4513819d001a016c43342e985d219f475d42e9910a110445041e1985601fc15586f481971d2c00386dd04e204cc39a81e1088a058454280ca83c309443ff8167043a18cc22080110cfa2282065c0070dba1d2c138813304121cd403282e90de20214615844500fe2eec2ee837502c20564155819d09d6032c3658347195e1b3c0f0859f08122b7c17fc2ff00431bf44f28939139a186401042ff9a0e278c6448937066e) (ReplayFast.packedGroup 6 0x1ba474b84b502c6032c05686d519c902b61908898814b0a3c52a86e9041e3a5c25a8163002a029414880ad01d20a8406580b1084e1ae42a4804307fe082c0ff82bf1a5a11fc342800d043e09e41a28e37052e0d9c1808154852f38dc68d829687ff00541478a550dd2083c74b84b502c6032c21380430162152435c80a5052202b407482a118620b0c17182051a5a11fc342800d043e09e41a2829706ce05545fb830189923a344d0415582aa247a14bc48b166e0f246f08a670e12360a148c0cb0ba214ac05884270b3a010c10281ff1ab1032e2a085cd0163032c05840ab8d761b24055428f94aa1004107c20f1236267c263898c80cf019c4da40398a92116466a803884e309c44cf8e3b1db2264a138c297131a12ec76c89ae84071adc36182bc827319f4006411f8932125c01d40678b7226ea01cc5f90b31002e4f4874d0016174c2a4803915fe12c40e880670c5a16d42e984b10016152457f81d100ce21dc35486670b32047c5548d371871047e0b681d10a7e292471340678e9a199c2a486b50a7214cc244800d19ca09c408f40398dd23882005c74d0ba6152435986ab05220a3c0058537007201ac0b68171001a247c54584c3136500e6033828f0ba6199c2a484b10b320744101860708aa10dc09c842b001a10240ab8d3b0965002e14782910cce1524005806b00722cb400640398cce15242e980390b36019e3748e268073021c14886670a92002c035828f0ba60744101860708ae115421b80390b3214fc2158a49081100e63748597060226ca005c29113d6174c333854900ce00e404388bd0c12181c11a800b040616c45ba86c10dd22c5c4d987cb06031094753400b8ba6199c2a4800b0b361b042c24039851e0a0c29d896705e227ac2e98549001a2a2c4d9803912fa144c0dc83ff1d4d00e6147800d167e14ec1d080670ba6199c2a483070602181c66a8477087a002c01c8117169614fa2dac56b19c9144e49187d10a2516c62cb854919aa09c42c2cb1719a914ee37581d70ba612c2296c9a309da2702295c6730ce2003226ac9b109862472166c6bb0d6e0b32258c54917cd0cce37e89e88637265c2dc899c863314ec26a431786162e62189c51b001900de1fc8036843b0c5402085e50dae06ac1eb8a71182a2aac36182a107b20872166c165193506de0b981b70c12181c66b806919a906de0b986310c66335466b860e819f033c1bf82ca833b14b4295800c81df00bc01882cd112d020e04483a081031c9c3838653137501fe65085828077020c040807f001900d659189968033215c391400b8ba6002a006c227001e00440068035109606dc69884bb097e206c4668019152a1b440ce83328033003c0068011006a00ec113884b036e34c425d881b062e006425f88cd01de0b8c18983190636235c4698585051212c42f085d50fca32340ca81c303ea1e9c40187b715a912c6113800f0022003442581b71a6212fc4668313063600d401d84bb1036109c2dd8333800e23a438387451a810c5e2f38c1084570dd454841b78022003400782270dbe229438c8491036d089e358800f0022003401d8c9f109612f469884b10e3206de474870716e503be0078011001a00ec01a85a5036e323407786b10b6a16bc11540ef836e32342d2800f0022003401d8035193e1d3c00c85a70b6216cc113881b0fba1b3c2148333062e212c07788cd097e34c42998718836f003c008800d0c8220e43a786dd0b4a0044006800f0e8a06da320c00d1426003c64f80110076169462386890dd2167a115c22b1822206a31ac065045a33ba310c38105961c9c06685070bae0fa425b4617880212da2fec26d0132085201bc041062a038c06f8037007517ae14d8cf2895b1ba42568163016116ee36e854116ca164e676859e8773016c0a1854f08ba0ee42c9806a8863239c0b988fe865f1c044b3817312b90c065ba866719aa181a17fc301065e04e417f432f8a9a0cbc218808319fd16561a1833d02ba31c22bbcb870cea3a6a1e8c98f07a2272a294c38112b9144e33a82c889fb192c39d44ab92f612ac26dc70f137d12ae0b98bf488f7303464a833e8837254c61089ea882f1c1438389b885030aa4140440f81ea2b2c50443b38c3623e2120c3b307e907b62ad869b187e09040f6879688071adc39143df8dda1aec35e8b6f05ba0b6c28d851715110e7e28b8d2687331b1c36483c6843714ac576400982e60022079c48b08462abc29f4037802e067c5388aa7001e00dc1fe8426806f00dc079819f039e086a1bbc01501e50bbe2a085cd0ae10b463a58ce484e71b742a085cb01fa15b20c2c1850d861b2436380fd0b3619f42fc8bab001d084e2a08b38829b05340a582ca836705cc6e84189842639720b9c74504e606240d981730e82391a0d9c1890e82279c0d98e8a85330bbc48d42638a86301a0d9c18904e606cc20b41e3835a15ca0c4c2730a261d1c0c480890cfe10fc0b9823704c626b41398189087e05cc28980890cfe08dc0f182638a2612443c741e384e606240f1870304e606240b9888683c702240b980870a2619fc11b885d07321d043a381e3073e16ea0f1c1730cfe0224289829903c505ce21f867f0a262914701873509d228240b9422b802225220c4c27304560f7c28982630dce124423d80eb0311098e34082d084571d043a3827304c6)) (q (ReplayFast.packedGroup 6 0xbd2093c29b062d045e15281268077045c01d411d823a00ea074c0e90075030e061803a8247048c01d4127854e00ea04ec09d0075005600a81268027004c0934145899225aa076c9f50de616dc49940c1828a01f431984710c6218bc313861113c6279c4ea85af046e26840d086f309921314419882b106a24744c78825141a1d8c0608937065a0a240c0864b1462120c0c5837516d609340768328818305c4568804112a22b4c4b280c119ca09c428c825084e31a0433f822684a31b9439d83750d0603341cf8597096503060b880410a36038c25b810307f2030409f85a104a212aa0c5ca310dca146427e40ed868e192c11b86e50c5e11c403e89bf0a861b5c138856f06020c1c0c581a50a3a03b2126c62f13ce11c40d083af02d2150c28c853f036a25ec56d89510dae3a0c14d8e71034a0c020d0c303060a0bc417d8937123a25944a880c50499055662c830081db0d1c372882b141a18bc03e89bf0c6618c42a18271071e28ac1c8829712ca03b45ca803b055606840ab82350b420554161895084e31c3c4bd425182ae00ea11bc62f028a22a2118c9a10e022652104c70912dd04ce09989ea83b72d7425741458e8a05120c5c543034a31641838ddd03cd06160d2818a830316cc577416d9aca26620a2c62f00fa339209dc2090ba904662b58488822b12f446f407d80fa05cc31786270ea102a60d08eb6801f189c03e86330ad600842388631001e10fc05484910a1e10ec271848f1b81003e08a807d0c6615ac01085431db2046409d860f1712003c0438511046e3444138400f802e003c762856c8277045433d841d001d046611881e0822b01f4319856b022a00ec220813b04e10456319847100fa008408c856b0932138c28780a881fb22a456480fd097a0cca07ec6fd134502a60b9873880fb18cc2b5802108e218bc2a186cf00fa126408c84e3000e1b7412886cb015214dc1b6814480fb18cc2b5854301fa00ec03e84410a4e001c36e85cb0192078207ec16d0d9e18cc2b5802108e2150c08a80070dba172c0c286cb09be177433d8d2101f905b636786330ad611c42a182730d82124400385cb09b2139421f85f905fe2bcc5b281db02f6003c555816d0301136628a851109b217760068d1503c109ce319856b09ce138c6cf8b170bf2143c006800703b7005c0ed82728043031c01081730a1e3884010850f0c5e1bf445445db8d4a34fc522402182e618bc31380210ea10aae15482aa8bab003433d8aa88ba735146a843df81ca0f7a2c5c9e30e0233840b989ba81bf037c697436b86d6162c06f8d7486d7152c2a6803a857304fc12c82b906d517462e88173196917462dd873d0b632d242d889dc8b77105c4ef870b138116d613d81e6892b124424a83010b2e34fc3528cf705ad16c638589be8b2f0c0468a83bc8b2719fc340800c8b0b37142038ac48a770744529453986f625ba059c0b3007514ce68c89750e1e26e2291c8d9113601da28fc5930b31147618a88c08a27240430f44ff860e0c02150c29f054200ea263c0c506160afa0f1c63f03c5105620a8d788987147428f800c85570aac01d44ad82c6003224fc7cb08f2182224dc66b0cda0032244cb17175510f617b849e84270c04109442b8da6126a214c5a70caa13fc34c4083810e020a212c75707961d62204c5e90631101614e834287ff1b1430484790c190f9633d8b40877b1b14249849106cf1824307845908850c0624a849300750bd61c5869683eb0a242de81f483db169c5ef861d03d90b463a282d0852f0aac402429186860cf40ae83a0851f2b844dc422b80fa289c01d421f93ae259c49c852312f907fe24b8a6a82af08d45a241418a8608ec31385db007e181c304800d1ada308c24c8a27028217720aac18b067a06e411540f38a961014057ce970a2e02b66ba84ad1d2d02960ab853e8087295414786e9041e029436286bb0926125401d8155015a17340d289151a8a2e842b982e30086192c308842909061a845ac8c0b0b8a2142056ca55051e083c0528155092a124c24886c50dd20a4405784b7073e146c006890f0cfa02b2057ca55051e083c05286e90d8a124c24a803b06ce176405781dd052d02be05280af14aa0a3c10781550dd21b14249849500760d9c2e88b59052217642d284910d921aec13280f301da34e4325804303fe120c23982f5001a087c1718ba483ff108c0ff875085eb1bcc41988250c0a302c34e8613125d03ce32580430076083c52a8087010a03ac0ab816102b61a3407986a507ca110c211848305ea0c843798c311066244c41286110d322a4a148c20f051e295437480a50d8a124c24a803b06ce176402185d10b4a055436486bb0a32185c1ff853504ca192c3428d4f02ae0bd419080f30e8230c41f288b102fa108c6b584830602302c48c4155892a124c01d84910d8a1ba44de81550c2e0a441de836707fe14d438589da87ff07742c780ed02c21cea1dec6e90b9a24546a2882706410d9e213859f03a2010a14bc17b064202aa148c49119bd07fe1f28aaf08be03cc39181571a650556248851919bd02961078a550dd20a3c25a8e9702c6143c28b8519014a003469780ed01620ef414a85d10cfa087c05689e90e1225e437e8be913cd02b605684c91b3102b648f87071221029610780a50bb22954374828f096a03a400a82a10026) (ReplayFast.packedGroup 6 0x1524048808d0faa1f5c3d4882503f229b45e641198de2149c47985bd0aaa0aec2a481eb01220234049830313e60bcc4198347104a1d8434f8bcd0a4a09a40fc86110c961b540c681b90c0e1824391859b0b3a115c36086c30dd6080c1df8cd508ea0b0c19081190185149e3a488f70b821cfc47f849f86060aec048808d011e1bcc41988350ec21d8c0fc83af03720e0425886eb11a9109e3a588f685770aec063830311ed0aee15d82d1818e23da15dc2bb10661d84168441b81d634e215dc04b009a01b4037807100920aec5f5886c85e727cc5418b3285a31694048808d03f206e415d81eb0a4a0b443788549022a238c1f288df0086131446d8401062e04e42d142d18dba1ba419c88f6859b2c3446d42bb8b9a236c2e58b0d11ed09be38388aa8017002c2dc89e482332e0c08c8d148477152461a42258a1e068a110c31518bd068e4d180c71bf9062e110849e807f0afc15d86d7036100de0b989d7007e26cc4f28027139a031c4f485a90012231c26684310ad613e44f589a30c321324262891f13222e3c01b89531c26391456382d1105a006c3db841a806f01040d38315006e09bc00b8426807f05cc0638224804f031c0138173134627a45bb8e1e804f05cc299803f004e13e44f5403f818e0022013c533000e05cc01385470a8a1afc4f48173134612f426489b3123e013c54240278e2605cc299803f004e1af42b584fb0dfe149c47789df197a08b426b843f0c1231cc606402782e61c4c2b586ff0a4e277c62981a304b2009c477403f82e600fc4a986d718ae15aa01fc1730a660d5c4d1800713d2132448f856b05e618ec0b9870312fa36ac2b1823b007e062c25e800d189e0b344d942f389f605cc29989d712ce0bcc4378939031a16dc02f453382e6268c06385328a4f05cc293453393d212f426289b305ea2642293c07d1b35148e06389e88a3f297434f42d18b7228944f9401d832a171417e82d10ed61d9400e439d8dd60394170839d03be003418084248a3b005c2a884aa8a17096409f806a89db26e4276899a89fb150c582862f111215c424fc49f0c19137e2a18b050c5e244c2b887cb07ba0f64044850b0955136615586ca898f123c2ca415d82ba004a255c6090c1a11e422141838b3e060c28f4499867a1654148827b0b35123e19e838d07160032244c089010a14ba237c0c3016511464dd864f13710dae4af89d6801715543788b570b52002c4eb429385262ca427184e708ee0032149c1211451032606482930d690b4630e8a0a80d301a431e8c8681971ba45c280e301963a5a063c855018e0b42199c27306650cd6362836a844f195c587410784fe0cd201bc3f907fa010401b81070212030c0b7819f154e089a212c6ed0a362f2220ec15314ea1ff428642d5958a1bac07482d50a96168a189c5170625037e3748387096902c637483871aea12bc07180df01610e1e37486c513f20c021b6c36d02b6004a1b6cecf02b6005219dc66107d505164848193028a25e217fc30f07bd02be20086bb0d7202ba17ac4010922143c74b42a7819a12a203dc6530b6601ea0c9c74517f101ee17b83811021003e03d800f012b0bfc299407b92f636e40b988ac801f0a9c5b084f9001e1d2c4bc80950e4601ec49e83e108723b64443407b92d62d841568b03097a1be403d4095801e2d843a5897912d61aec03d809511b9003e007874b12f1003e007874112fa2d844b584bd0992242c4b6400f90ae04a431789710c5218444aa874b12f2064c178874112ee27cc41688030ab220d43b1882b141a21044198825158e255446c889b12fa15dc0078ab918b625ac0a9846f07a6157a153c74112f9064e2dc874d12ed01ee3848b61138613e41f0893d0e9625e44b587251bee1d344bb82fb00f625c42dc89f3105621045068095099220fc25e890912da10ec5c7897312aa052e3298620812b1c2404a8b6080f713e42a1807b0c4a02562878edc801f270c3a683810e4e192c007893d13862d8427c87251bee0bc437e82c712ee178c1c3854906da25c415389f31056283461d81b902961adc04a859b12d624942ec8566829727cc4168803032e20d43b185b90cb20e0442d88d911360cec3ce87a10a4630a4069814b03260bd21b6c07b173e06341a38d1f0d2a017a19dc653070216e44f9882d105620d44018a0d0ec630ec6148c3f16e2072a007c9c316c213e43928df705e20b1c42d88d911361d344bb85770bc633ac2a4864b0cb21144308800f10ae25c409485b913e62b1c4168833105620d44018825141a1d8c2ac8ab91876316c61f896b142a0f4c069855e86670c0463a8b6f03a629220d4c1a90a010cb65b0897c862f146c0718616832f18740cb8a0a85ff05cc6fb41bb81760aca04ac97b0daa24f4366897905fa07ac3698ca712e222744168803141625ec36a893d12d607ac3698ca70d9a25e417e889d105a1edc15980bb012a0bfc0978971100620cc3b0885b11b2226c30e8569037628542ae42ff8da61b54653805f12790bd62ad855903221092153c9ef0e4a15dc3848a9f12ee25c44aa89f3141e2d7a0dfc2ed037d07b602b81ec804f05cc01342a5860224aa14fc1171c35076e24981da852f124c5894273854a2a92138c5a717bd094619d82aa830b0a7c0c2424d8536131a079c49301e508de2d385aa831705cc32f41818546))) (q (q (ReplayFast.packedGroup 6 0x21e37e874b118501c62e685410dd2100441880af0b3e1084555817b08e60c04056406f801e22b426d406d8e0216044db404d846a08b408e8113086e01aa025c085010e123c1484049833a2efa003c04904d2001c213404991fe001c3a288f6800f012c026806d00de01c4024800710da023c2dc88f3033609a4025804d00da01bc0388049000e21b404785b904a1023e04788f303861bcc41a876303f1023e0e1804b009a01b403780710092001c43686f3106a1d8c41988250122024c34f861911f61d0404788fe800f046408a81c300e201bc036804d0092012c07688f30192001c43885af019623c42a189f5106620945e6864b02fe1822065c0ed11e601b4037804b00e20124026800710e216bc08c81b90122024c32686ad1431001e16688df037a001c467811903a2032a064c0ed11e608ec2e188db0232001c467820311da074406488cb01970ce41808401019508ee30880ed11e6070c04880930a3e1bca101c61101da23cc0e18091012616bc28f89f481db237c00388cf0bbe01c4037806d009a012402584bd11c6131426488db1196123420080ed10e1046608c82cc811f045446a81c30122023c1c083ae8233001c46780ed11da080c47981190c9608ec475854114a60ce211dc1c30b7227cc52e8bcc8233001c46780ed11da176408c81c3012201c4037806d009a0124049804b1726166c43685490b7227cc3b488330c2634aa101c04b00e20134037804900da001c46780ed11da176408c84b10ed21d1c38288fe81db03b45f286fd033507e608a88d50386024404783af0702066a076c1c3000e233c048809311e616bc07688fb13ea20cc41a88250ec61a7434f823b0c9a184430c81f911a103b62d7811511aa03b41c082ba83f323c447585e504c503b608a88d5038603b208cc07100de01b402680490096046443881f9040623cc3a682698dfa23ea101c1c30122024c10142518e9a23ca076c0ed1cb9080e32985af14be27d20fcc8ff0dca0ce201dc03b00d5045619c81150dda001c467830f171e09cc473830116de146438388fe833f30c4257819f060107ce184808c83870b8c00388cf060a0bc417d88cb11aa234419c808d8dda0cca003c00711ee0c0c04641158192232a046c08d1196001c47b80c98992237a046c00711ee01b4037804b00e2012402680c910e216dc379808d01db023c0488c0110690236036806f009601c4024804d019221c4048808d000e23dc2db811501da1d3447d86f310661d840fc81c311aa06e441a876304a206341ba837b166608ec46c834711a20a74185820305b106f626488ca81db0454036806f009601c4024804d019221c400388f70b6e07ac4798653179a208c3af80ec822b0454479819b8e8e23fa08ac8ff00da01bc0258071009201340648871000e23dc2db809101260aec47d819b11a20bf40f982690e0604544fa88eb0372070c46c88f11066150c46a838f05462094373869d0d3e0b8432586110c12181c0da823308ee12b20cdc2ad000e23dc15d88fb00da01bc02580710092013406488710b6e0244046808f01260c0c4fa8251106620d441287610ec62bbc0fc8b33075e18640de81c3069e066c1c4879b0f250aee3a088fe800f03243a288ff0e0e001c473423b86ae2cca0f9c06d00de012c0388049009a032443885b30122024c0ca861914fe200c1cb41e3862e14ac5d041158122024c2e2861505a1032606481150ba223da08ac04b00e20134037804900da03243b48b0d11b6045447182f50e16239a08cc6e90671032615d80c90a92031c47b8303023223ac36b81e311e6189c5bd818d04a2171c46d823b0671078e04880930b8a078c44e818d106615cc41286428233031c47b811911f6024404988fd0b8220cc41281f317ba23ca0f9c091018e23dc181808d0b820aec47e88330ec207e40dc84b1093e1b8c47f40c9823223ec048807100de01b402680490126012c06488f303e621b430c85bd0d3e046447d88d1019223cc025804d00da01bc038804903e621b42de8619083d07ce0f980c911e60e8c46882bb0a92024404986b70dba15cc47b861105fa1714168c51f113909a6048808d05fa2f5a0f9c0c911e6234408c88fb0122023c1ab82f707620bcc2e282d081930e8c15d854903d6199c13481f3019223aa0f9c8d103d615540f986dd11ee170417e83a914b214920f9c11911f60aec25881b903e60d5c3b087d705ee2cca064c6270aea2dec35b8b7513fa105406443a985fa2faa134c66711a2046447d82bb0a9201c4037806d009a0124025826910da065422a8431068e0ea40f981b909621b7437588f711aa170402f43a9868e024404787610e061f5c46c887906ea0bdc1d444558576046447d86c316ea29041df82ab0e062362218c2bb0cce046447d85490e0623641a18a410c1221dc218811b0dc63392218c877023600e20f9c1950122023417b81f2883f300c41143a3831a046447d88d10122023c1ab82f7150e0ec2134c5490c4e199c30441e38b8a078c44e42518de6078e52c82688233046447586d30a920aec317825103c60b7c2808c5485bf2c1416f86d30c5e15c448984df1c710b7e36987fb05bd09460f582bb023223ac36985490c5e15c458284fd1112133459f86090c1a10c433e84550e12003446c84f90a2a09441d1841e8233046421342f38576) (ReplayFast.packedGroup 6 0x13244d280af12210f7e5b1874713750de62648910811b031c4de82e306060bc4496808d12b90c2e36b8a98854b02c44c14247868e063406389bd097a13244d28911048e257414d830b07be0af2123c0c7137a16e42648911098a260c72e8833104a20b440188690e0625bc14e835b097a269412386190e2633941bc851901da1fac1528a5b10be2bba152c2ad048e0d1c0c68869125a094418a8175057a0a941fc8bc489b7031c4de86f31cba0b8c17d830512ba2514488808d099704d44ca44b185522d42021c7310085127e4b189590992241a0dbc3010971010e37181d51a22010c1c9809480871b8c2e685410cf2010c69e8599072607440db40a582c602921d8c54908190df6496817312710aee0e3837d059105ae38a80c7137a27d42d78833104a0aec41a8763145a265427884ef10d2123403680ed012e0a1c32a83b102761e34264816a80db15f4016819b0d32119c036448d906a1d8c4158a0d06fe05341d644778e2611a63a38ce488af031c4de84c9132905b64ca87130caa1964328816d0a5a12f42768d5b0a32269222ac0ed09950b461688d58833b1a040ce444f9a1a2e7c0d48b048863021c18043b38766182a213c23505ae0b1428e441f929602f448b41e782de038408441e583ca079c2da827d060d107633c8a1f1ab6161418044158a2e3242150c11d067d073e0e782a0876710fc00643a9825a016624280590fdd0e8e041836687330e3c18342f58a8a124c372856e8497152426c844105ea07841254397826e0db2065c0bb017e032a196cb6306590d5e4e689df155a279217ec2fd06ad0e261878a3705b90d5e2e08195089d09261878aa2844f26944e08381018e26f41818ce50e9a26ec144889d106620ac41a8825141a1d8c1d7814f144226dc37482270cb619640fc422786060a241c0812d0b8a2b3460282cb0492112c234822681870a740728127061631d425b8b0707be0af431181a5018504d625e89a48193154406440c3853a0afc15e83e3080a012c053813500260054061433999ca16c4006867f12ba0bc419c86f313ea170c4db8d1113050ce64ae82f11056283416580cd06720e7c118834f898a260a19cc9a5066712f4118432f8a321cea17fc399055505060a0879f03910ba61c782e915190bd633d860e85e7013c08142d98aa2183216ac94517d225ba168c5450a8e030a167c309097a13244d5808d122d08160828103040a0c72166c9e9139a358c4eb42bb8cae3102049c1b901260274150c235167509ce08f812309cd06f62bd81e30b01032e0de80ca803b15fc65d855c800f001c00e4227800e1072016c02d000e089a0f6c00703d909be00383b284d3001c0168b5a84c700b40038a1484a3001c3cb41bf800e00b40df424f800e2f0a04dc02d000e026a00dc007005a006a11dc00709e9042e003802d0215080e016800719b507e6003802d0ef907de003802d0abd078e0038a008387001c2794005805a00120dec02d0ea5066e016800713fd050601680070eed04ee003802d0ee504e601680070eb9046601680070ed901de016800700ed0456003875a81df001c3b74059800e0162076c0070eb1032e00387668127001c501409188fe14ba047c4ff0819010e2ec8549027500fe37483e5027100c6150803080670db425a4031818600fa017c6fd065d00b606388bf114600bc45180c7117e024c01988b3005a223c45180c7117e02bc282402d9146031c45f8033116600b42e385c10b8a227c45788bb006212f40f188a68063031c0cd88be805f1324445402d9146031c45f8505018e22fc18180c7117e1bcc4518033116600c401688330ec207dc0c6802f112e010c4498bcf011e222c56788bb0122230c3808b8f115502463698638811f031c26488be80870244463808f005e225c41987610122231c06380331166032c0938042819700cc45986e9006200b41c5838d001a2b3c20388bb0a562b1416a830109721484137402f806220ac5068091118e00bc16740b1880217641c3843a815f176420080b08127131444f408f8e12226a043c6ed061e09ca019c087117e03b4461808f010e22fc019889705e203ba019c033111e024c45380870196224c07688c3022a1d043a688c7015e22ea019c033115e032c44980ed11861b540d58de706c2226c3a08709118d04563768115117d00ce04988a70dda032c4498087117e00c40198b01022b0b8c182830311160ccc44740ed822a05cc07641158dfa231a077c087117e1bcc4198a2d0ac1032e06588c7012305cc45587010121032e04388bf022a28b44198d7f022a20543aa80cb010e22fc04988a70b6e223c45184c911160bec17f80ee822b032c04388bf0126229c0188033105e045445b88bb0ac216a445786d311861c0c44d87010b1222ac325850f0281045601880330b5e355a065c087117e0bec065811911761d3408a8705116d066e44584c91145046604388bf006200cc2d78653173627d208ac0330062021c45f82fb160222bc2a18093114e230c381889b186603b638088aa819700cc0188087117e0bec58088af112e03bc3e087c50eaa1edc5168835105e397467d88b70b4a22ec2a186270e9a15cc461818d18fd03264318235049d02be018802d0066194c2d985870f4a2b3a043c745010e231a049cbd9018e22fa048c7411185023e2d7874d1175)) (q (ReplayFast.packedGroup 6 0xec418081dd046a0f94247409f811a24b43a0832d06c2270436a829b018e26f4181812b113a20cc5168825005a194c4358a5b07d21844309816b18aa26e4247840507fe012c2818015053d02360168067011a1b5404f81ab02da0a6c18486ed026230c405584b282db04ac0a589b7011a1d0408c89c0813f02344da816d12de1c2404f416d811a1b540a480c7137a04ac4ca829d06c2136c416880302c60af418a837882d704ac308861318aa26e40b2c22d0a01058e0c681a7141614043088c54811b052c4db80c7137a04ac03389bf011a058c4da801b0e061bf44ae896f13820c240da8c770c9622420b1c149018e26f44ca808d0de620cc516814b136e00b4033813513061794351812507ae0de2092c149005a04ac03386bf0d8a150c09284ae829700b406389bd132a019c058834e829300b40958067018e26f42e285af0b8624b415289b6825726ec23b812a826b031c4de84c5132904c62188b6e825708fc4dd412587d20a3a07bc82b141a1a0c41a8763105a1edc1a38d0d075a0ac4246844701ee04ac22a4119818e26f44ae82f113ea20ac50688410b5e14a432981890bae0b2c07784a7134902de3258b9108a102be119854310f102863a089be80cf031c4de84cb0a322704671874d0a32270410489bb0a32270418980a100ce257437682a3015e0b8405b8233022b1c144dc40af864a031c4de81b903be09d44db82d50ca616bc048ca7b19f5019e19280c7137a14644e0831301420bc41c08091037209d416a8a910eaa105c41a8066812314644e083810a2e0c4c0488507022a02bc415884119d602041198450815f031c72e89bc8143024428380c7137a0dd40b280a1011209ec13b81190e6627042978115015e25741788a63010333ac0408451136e15243748d4306cd046639989c10e9a338a057c38b04110286189802c812311fc08c80c7137a1cbc29889c1065a339420b809105e20c0c17d830512ba24b44a2891105460d842a940918e5e33943a689bb1382105c196847f0c96141c033882d10561edc4208ceb12ba0a8c04880af01421a3c006892d0a92057c0b185ad14fa1a9409282e1068e1c7c38e89450b1e0abc2b981951369024637686eb145e0242033c9bb018e26f4379889d0b4a170c033892d089e260c369862f0a862c2a08cc27f02ca003208ac9bb018e26f42e285c30b5e019c4968983136e150452941118be612aa06ac27f009b059423f800c807708cc116804d001a10cc59a803a812f115c488408d932a025c06389bd060a24440468134812f251406382fb137901b62f281ab05a217ac10e402d818e132c4de402581aa078a00dc0c7137a0bc443485b90c3201b400d802513e6201c4128a2d038a20b44158cfd0ab615ec41e8a0d031e0b241bf802d012e05ac632409786b60e9407684490d3d01b606389bd0b7220cc47e84db1259009606389bd0b72186472e882d1006006c2ad8833104a20f4434811515de1a7c143806d089a31940128111128901b62dc86191cba20b4401855b106600ac5168825107a0bc408c8717091a01b404b834a82331864632802506b6094208ac0c7137a16e430c8e5d105a200c00d855b10662094516842919fa00ac4158a0d107a0bc44348449022a31941ac802506b609440768a2106fe066a08ac0c7137a006c178871702d5025e2dc8e5d1066209430c8a2d085220ac506882d10060bc40cb8311026207da00dc0c7137a16e472e8833104a20b441e880310d20bc430c8115012e2f6c2ad8559023211244a28311004a006c09881c28233031c4de85b90c321c0c4b789b71cba20cc41281150d3604641428097029220ac506882d10060bc4389855b1692339433c81788233031c4de8e5d10562834416880305e230fc08c855b18760dd40c889c10dfe25144dc829d0a9219e40a58d5a822b031c4de85b91cba20ac5068833104a20b441e880305e2186408a846b0d3e062c08c8375074a05b4632418b818e26f42dc8e5d1066209430c811508d61a7c14388690e0619644e08651137201d43258149136e20ac506882d107a200c4b782f10ab615640bc89450622009400d8131089a070a0bcc6e30a920ab414e81990f261dfc0e582c906ea1cec0a5c8790466130a0a4c0c7137a16e472e8833104a186452d8aef08d6045606389bd0dfe1bf408a4119987e0b2208ac5b91cba20d43b1882b141a20cc412882d10060bc430c8afd0cca09a440e814d06fe1e8c1d782c9051230fc0e540cf95fa033c1344111848e2652077c5af029502de19e834506ca0db2057c2a304f209f40c0833d072e0b82050c691054611fc2dd80a10d1e122413c81811aaa0e5c19e40a188fe075c33e84ad05c100161928703137e001429c809f8e822702002c0c7137a02bc41687b7156e063438189bf05f60d2415888350ec620ac5068833145a1dec40183df064a318c1d683ab16ce24b4142870d012a00144da8543160a18bc21585a50b9e17944db8983013e062c193409f8256052405081110f161e1c08c802d07d500160b4812b0692031c4de8869032216e404f8179064e052405081110f121e2c3c28005022a09bc1e58558813f031c4de85b9016a0bec43487b30f621e04077826f0ab20f2c1e780051306027c05b8ac1122209244ae40af87be031c4de82fb19f61bcc44e89b70b8624b44c18995097a) (ReplayFast.packedGroup 6 0x1bf42918df902e601340818db8809f031c02681731b720aac4f3804f060a0bec178891d12a2259406a80fb023e11ba027c173009a36e4027810386ba2e741af8439019205b2027c04d02e636e4155804f0302035408f80fb016604fc23d8c6f06560e341d940fb818e05cc6dc804d01aa279c51b80e909a9035652286a5087e2742027c0c7058a25444f38347009a05cc6dc82ab0266259406a804f0aa2032404f8065028601f432489cb01f2063402f85a90b7e27544c78b8d1be503e60b98db90d4a15446ee8a8101fa138a027c0c701f2279c0b98db90556047c05980cd0d061f0c3ea83ad01f624740278df281f3031c4f381731b720aac11182b10f6a1edc50687d305922d7c1d583ad037203340f8816901f224dc48e81050206082c08a811f0165035606382c512a2279c1a380b5027e142c23d822300d631bc064832b0b4a095430485490a86294419489d506320fea026c0c702e636e4155864b009a10e421f85ff0c0617e41a283431ba60dd408380d5068e2e740068159071a134c07e84e302860494146825502fa02cc05a818b0dfa279c4d08155098a12cc4c786e90d1e07a42048328831705cc291802712a62734005822282fb031c07e84d302e636e462285910372062c37e817d004e0b3436c86e90495062e06389e713421324102891c81fb031c0b9849101f905f637e81a2809b05cc6dc804d09d2139408f823505b2016c0ab404d82e636e4155804d0bb605b62b58272809b08b4606834304fe097430686c5009a13a2008c1731b72110424b81ff09ce15ac504847f0a9e08b4747825d068230b413f8010801305cc6dc811b09ae05b4091854f00420024503828a8013031c0b98db902da048c01089cb0a9e135c09089e709360da400480110cfa09fc76189d50c22118432480f500b615942f881798de60a8c1f340f5905a20cc4018a2d0ab20f242074009818e05cc6dc816d024600844f3812109360da44f1864b1396153c26b811b0cf611f44ea800901ea0f2422e806b1d1e095c12d86110ab220044038803149620cc41085830de61a6c0dc82e303de085c49b416d818e135c0b98db90242046c4f589e7055208d42a88a4505b2192c24d861108c2016c03e89e300d615944e5836904b6164451d81b915120b0423989d500122a3c406880f1006208c2ac86990792104c210898e8043048408d84970882153c0108cbd1d8601ac217800c82d7031c4f38ed91be5055606388a8829705cc002414983b20c4a09bc17d047104d62a4823310ce00e40f041198d4a0b5c09b8118825f0aac30084d8806708b419e83410d8e0aac7478a17077e00ca095c59318e104960a18372823331bc21341158aa212c2067c19312f1030e2e4860d0c120a4423c848e816f06545b882fd055e04bc13740a194162aec131409f8aa2314204bcacd15de11ac067408d8a9a0dc2040c6d3153101ee14b804e80cf0a741854049860200b611a83fe803708d45f44005805a01ec00d825300f60284016801b08ae244403d80c7137a02344a2800512de019c0b3804906021b144ae814905f61bcc4158a0d105a1edc37f8c7f137206346ad8c1b0961006e06389bd025602344a2800512de01ec01686e502920bec3798833145a20b43db8067136e02044ae845712221d044df801b0dfe308463f89b5137202d40c68125012e1cec2c980e302de12cc10284b10601025e04689450102257406389bd025600b4002896f00f61d044df801b136a1b941ba839107260ce2040c07b011a2514002896f005a019c1518741137e030c098809680f701ec04089b680f704d403d895d018e26f44ca802d00ce185c07283788103031c4de8067005a0524095808d128a00144b7899505f61bcc4198a2d00f6257409a89c10ca60de415186ed16de0394180839f096e27441f48a9d05c101ee4e0812b058e01ec496814b023226da03dc0c7137a02344a282fb13820e040a4812b0de620ac50682cb019a00b4033807b136e1ba41008067005a031c4de808d128a0bec4e08381029204ac379882b141a0b2c066807b136e185c08a85490dd231740dc83e503d600144b7884109461a4411381890c9602dc6a180810bea0aac11a8212811b031c4de812b011a24b4181889d1056283404f895d02da05ac4db8155138214a4510415582da05ac046809f018e26f44968303025622744198a2d12ba26dc5e889b903ca0a7401686e50e8226fc00d89b50dae055454c416d92de0cb438180a082d705ac4dc811513821d0437f89be82d700b4374809f12ba023449681490946031c4de854902d626fc36a83610e820ec44e082270602124c0c4823505ae192c1d1416b853a00b404f895d0256019c00d89b50dae084c11a81350c2e2e846b58d38813f023401680670536027c4df86ff1372030c0b586bb087604d609a898282d70a6c20e8ce48187031c4de812b125a0c0c44e86ff13721c0c4b78833145a05240168067136e1bf44e081b50c96164c04581b90b05027e06389bd011a24b4181812b113a20cc5168825005a019c36a874113820cb41b080c3013e26d40b589b70ca603c43088c550a0614040d681250a2505ae3a0802d065a0d844e086d50156045204fc08d125a1d04196836113821b5406389bd060604ac44e8833104a00b4348809f136e02ac4dc84510fe502ae376829b0a92)))) (q (q (q (ReplayFast.packedGroup 6 0x1352017c2370379009e013860d005e01840448097018e0024002870113ce3394005867913aa192c334858b00de009c5fd89370d02005c16381e90aaa1d0c0528b9d04da0c6410b821902020112052c017014a0f1c1808036814b0024672800b0b260ee422d80a4812f0024672800b00b71a0402d4089801200143808ce5001619e44ea806f0b260e4c4b2804f018e002467280050e02259400589e70112164a046c0c7001200143808ce50016279c037859307260b8c03e89650dce0b6c044c0e101d6135203ec0c705e2279a030c00919ca002c037859307261a0419f815b00b72e5c01b404f818e192c4f386e705b60b841718890809b031c00480050e023394005867913aa279c334858b0b5e192c26e8a2d106600e2017c0c7004e0024002870119ca002c33c89d513ce19a42c585af0c9601bc14e82a305fe25444b282eb008600bc023cd6109b9010e00486c919ca002c0ce8aec805f031c2aa800919ca002c33c80050e020f241738681002e07a4136866913aa01e404c8318804f031c00480050e023394005867913aa279c334858b0b5e01bc2c98393028e192c43f8603078a009c19e834117fa30b4361829d021a056c4b284b912a226c417580391ac620cc41a81c5038e28b426e81bd004a1dc44d04027818e10dc1e2800b0c06005c2aa8009000a1c04672867913aa279c334858b0b5e164c0a386810c9601bc1a38b9d0e86254467c82fb19f6358c4168833106a06e43db8a2d0ec60abc42c84dd16220cdc0ca80271ad62e5c4d8807907e60c641638140804f031c10b82190cf2275436182a306320c7c03c8101033a12e2005c00b004300246728519006d002e0638009000a1c04672806f036a259400586bf0e760dd44f382f1004e272c2a489d50b5239744158a0d0596033436284b3066626c2005c0c7001200143808ce500161cec37288a88017031c00480210c0e01bc304823319ca0e4c00680050e0206d44b289e705e211d42328375001610b401389cb10fe00bc4d88039105a20ac50682c9059606e406b853513aa0aec10181c5004a0ed41e682308073031c002870113ce33944f987470b1500be1808aec804f0084005800900de33942a186090c0e08cc01b83011456003423a821a8043002467280050e02008406086e30c4e162c005806f004e00bc01c8a2b0a32059c69b8d50805f031c37189e70b4a170c2e28135131e24dc021802e8073031c00480050e0226c4672806f0042189c06086e3004e259423889e7034215f42c581290a86184467185f70de620cc4158825141a00e40448085072208cc0ea813502ce02bc1b389370a6e173414e8377012e011c18e8109123900e606380050e02279c37988350ec620ac506896519ca1b8c2c5806f005e0dd41c980110596288c00681b901ae119469e81bf126d009e151838f015e00ba010c0c70012001438089e700de339401081b50a3237ca010c0c700120014380861100422594454802700123394372832e806f002400287011362031c00480050e020ccc4f3402f89861cea013c0c70012001438089e706d2162c4e5806f19ca338c2fb837507220e4c006846505e239745638011105a20cc415817710062094506855915fa0b2c066802f1362035c013807704d21e8459881ca805f0014380839f07a208c2013c0c713ce39744158a0d105a200c2ac887f04060f344d04021801211a2008c2f11745002e0638009000a1c044f3806f19ca08d42a88399148a027c18389650c2211641ba82f10016055c1a38863173a254400889cb10ea0f0c04689d50b52397402f882b031a283455081148023002400b806f046a15441b38a4519ca0c1c0058157000a1c0404f8459173a25441a3847507220dd41cc89650c4e03042c586e30ba614d449b81b9030d002e0638009000a1c040378ce5073225944f3830705e2291400b82350aa20d9c23a839106ea027c00586270182162c37185d30a6a24dc0dc8a111139002e063800919ca01bc0ae80050e02279c17883750c22272c43a872d0d4e00e44ea85a91cba20b44158803141a156c164818d03720452004c1731b720044090800b0556048c11a85510012183c43c809f0eea10fc4e883a0801305cc6dc80110016048c11a800909ae009c16c400982e636e400881210012002c15581230dfa03f4017811b006e17e40d984e08013004400481731b72048400581230556046c07e80370bf2008427040378aa22434030806b001a319c5aa402f818e2fda013c0c700fa05cc6dc80110242126c325800b02460aac266800900b6281437e82d704b6148c0958115039e06e40ee837d06060b32005c02f001500860638173004d002e0b98db9002204840268a090936153c2208e8f0c22008424b84e100121bf429189cd0016268c26284bd132226cc21d803713ae03d46bd404d82e636e437b802f818e05cc008844109a2009e5fb81b30dfa05aa008c01102e636e415580270686055c116811f0ad60a4a013c04d02e636e408181731b72013402786fd0a460d1c4a980270192027c06a814300fa00bc07c89cd031a002c02f402782e636e40278027045605cc37e8224804f047c0b9804f0dfa254c6dc804d01f6148c1a382ab024a016c013818b045a30344e680b50c160dd400580b3087e1bcc0668d6b10560034506818116be00ba07dc173009e) (ReplayFast.packedGroup 6 0x394043830116de27dc18981d317fe025c13b827f0d8e045c1df860e812f1bb4072830f05b9024e2a2854701d10246063849e811b031c269408b818e0f02044c0c7059901f6063839480f3031c107406f818e10d2033c0c70c55018e063898080c3031c766405b818e0c82027c0c7064501360638934808f031c4ed4045818e258a021c0c713c100e6063898c806f031c4d7402f818e267a013c0c7129d0096063891a8043031c4e9401d818e272200bc0c713d9002e0638d1b0532258a004c0c714a9000600085b102e6366a000c0c700120014672806f0e02279c005864b0b2619e4334839313aa162c2d7801d0002272c0608021004a0a8c373802712a2005c17081b90121005e0638009000a1c04672806f0016164c1c9801d0002272c010802513ce0a8c0ad80eb067e26c400b84c107b2263a00bc0c7001200143808ce500de002c2c986790726007400089cb0182008401280270dce0a8c00b802f0aea00dc03182e110fa31da01bc0c713ce081c2f280eb1bc500be00480050e023394037800b0b2619e41c9801d0002272c0608021004a009c37382a3002e09640d78231005e07f416d80e101d60eda017c0c7001200143808ce500de002c2c980250546279c0458df2804f1b9c151801707261b5c17a8e8308160eec2bc81ab00c631dc15b82e8804b031c0108009000a1c04672800b0cf201bc2c98393003a00044e580c10cd2162c4ea864b13ce25940128027053a1b5c571833d022608b403583db0af206ac1f64027818e0024002870100423394005806f0b260e4c00e80011396279c01380c7004a00bc00480050e02279c4b2895105d60084672800b0cf201bc4ea86690b1616bc6f9859307260074340864b0de620cc516858107d20f1c5cb860302b60d02017c0c70042005c00480050e0200bc4f34025818e002400287010042005c4f38025005f0c046f94025818e002403780050e0225941a38ce500161a0401080170cf207a42c98393003a00044e589d513ce19a42c585af0c9600944a8802f0e862fec02f8937031a179418c402f801200143808965004a031c00480050e0225441a38ce500161a0401080170cf207a44b289d513ce19a42c585af0b26192c3a18bfb00be175c49b818d07d201e402280e3172d009e1ec898f098a08c2012c0c700420024002870100de002c67285930726007400089cb0cf227544f386690b1616bc3258b9d07b610dc5d985d680430024002870119ca002c03785930726007400089cb055600943528021012e00dc180806708f602ca012c00900de0aac672800b0b26056c08e8729018e0024672800b0cfe01bc00287010cf2164c1c9801d0002272c0608bc70f960b5c1a389d513ce19a42c585af004a1aec2bc818d02f606941708444804b0024672806f0016164c1c980050e02007400089cb00ce046200ec6b90d7e1b142a8854f023a04ba000c0c7008e0024002870119ca002c33c89d513ce19a42c585af00de164c1c981470c9621fc00e86110bf600946b5834502be013c4b2807d004e12dc4d880af009a00041f98039105a20cc4018a2d0ab6160c0c68092804f00240378ce50016164c00e85fb004a35ac023805a804b031c00585f90c22011c00480050e02339433c89d513ce19a42c585af00de027417f882d079230f200ec0c700120014380801d004a011c4f380431be50096004806f19ca002c2c9839305ae00940238060804b0aac150401d81aa00740638009000a1c04672800b0cf227544f386690b1616bc046806f0b26011c04b8d6b0c0602241a38681004a2e744a882230042076c00480050e0203240574025812e011c052401d803a00860048ce50e52002a00ec047004e031c04680890012339400586690cf215542f68411008e001438089d513ce162c2d7806f0b26051c325887f13e6358c2eb882d106620945168021016a0ab45ce8447003a12dc4d8401d9006071c0e2802f004a0fcc1f8813902761f7c3f78793090a1a64122826f003a043c1ea80b9014502d60638347001200143808ce5001619e44ea89e70cd2162c2d7808d12a2088c0378593072604644f98833145a20b43db80890c96358c0e385550bde17b4023814710fe02d40de81b7136102d605a8bf1123a05bc29e40d5811a02241a38009000a1c0403786c3053a0aac04e8951105a20cc3db8a2d0562011c0048ce5001619a42c580050e0219e44ea8593028e1a0432581db018e279c2d7887f136200bc064c0bb1341022600480050e0201bc4b282a301110236004806f000a1c0403e896505460232023c0c7001200143808ce5001619e44ea89e70cd2162c2d7864b07d213745168833013a02340638009000a1c04672800b0cf227544f386690b1616bc32583e9008d02760638009000a1c04672800b0cf227544f386690b1616bc037829d02f1009e0638027012e002403782ab000a1c04672800b0cf227542c9839313ce027402782f112c902760138097001201bc15580050e023394005867913aa19fc2c98089013a057c08e8113178e04443e58453096e01342108078813b025c004806f19ca002c2c983930d4a027405786e5033a06da057c0c7001200143808ce5001619e44ea89e70cd2162c2d78593028e192c43f89b11ac200ba04bc0c7001201bc15580050e02339400589e70b2635ac11a80db01ce)) (q (ReplayFast.packedGroup 6 0x200c4128a2d00a21fcc2c08429033216341204035801e026c030803d002e011c09b80350f8e0bec3798833105628b44208a0d1b8e1c144e289cf10d603bc1f489610546132448b89f701ca0c041cf89d10285011e007809b00c200f42088dc7008e02bc0f5865d002e128c6c58705138a273c4a582fb19f62b1c6b1882d106620ac0c88803104a28b40158841141a1564435842901de0f341fa81c90f461f9a01ec4010156022c0578137006a1f1c71a8921105a20cc40187b7104a1d846e38705138a24c4144819503ea07ec0dc803d0162192c6028483162a108a058c59d04ca0cd420f82b2815f011c38289c512962dc449840ab880202c405a85d90a360c4c07980df061a0aac76780e904f231c41a2406180c21844383813e80c3003c04d804b0cba005c6e3804709461044382899b138a273c030882d1066200c4128a2d0ab21a64435842907a602a612084850fc61fb2030c99b0de6018416780ae80970d8414e86d500960e6c05480d1057a045c07f8317073e2e1458483008153012c1cd8361053a04c412d808500d61914245845f02322cdc00985d90361029614e816c80970d8414e86d518aa04fc298804b060210ea051c3a510b1026e09c808f920a389a040c7e9013501f6383806480730a741b08c5502ca030a007c039001e148c05187070e12033c03e807f81fa038408c80970206044c0ad80f506c608b4084800d02220aac19e827f1d2901f631b8707012d006e37485490daa0a741b0801b081a023c18082350b2900e600780388077152407e81570076041c082863502aa00341b2810f04662ca430780f50555003e0078ed280f303f408c80e707c1006e36a83610155003e007837b003620fa027c6ed01c2046407a808080372c9c05180790a8618bc369800f06ea01f4151861f00920c04054800d060e006c0278a2e80fb0e043774079801e0dec19880a301f60294593807d07020e0c1c2837500fe01e4262898502e6255c41986ed0546021c07281270ec2249c49082e1127e0a240ca8b7c812f140408180e10232044c073810f00d501fe4ac816f054620b44198b2f10061edc5168501012e250417d807f0a92013c43c830704660c04097407f932e065c4bf886100fa266419d807f02d2066c09d80b701da05041aa8858809f1bb433e867b020200341ce804f01d62ad2097c31302f5025e15186d506c204bc1268018807719f433d8097020e0032007c0a3001e00ea0b9c6f31cba0c0c0b9400f8e121c1c032800e8077028c07d817d15ba028c07d817d164e05e441588410e121c9c383800f0a0e03f407081190226056c07380f50076043c0888d0d0556215c263809e80b3016434e417d80fa2c9c0be88450ebe39740b7895882fb29dc39387070a0e03f407081190226056c07380f50076043c08481111a1a0aac19e8857163e00320abc0fd0a92025c31a80b8812f19f433d800d0212025c08980e70bf21aec68740fb8662028c0ab80fb164d023e36a840d011e0c040418235077905ee5b7807882f301f42628e5d11fa01e40b9c927010e255a04dc26f090a026c34f40fb81f6131455840fb8ca6192c26289870a9203ea0b8c709001d05be4cb88fd00f2021c494415590ae05520abcb2714ee194c4cc85490c9603ee31a8707020602e607e80fb01ce03d4686806b0172043c0ab40fb948a04d2032c5430c5e1b4c03280fd02de03ec0738d0c82df03f439140a3814604e208cc10301fa038408c40a382de028a025c7230a02140c025416f8e0a3b4a0b6c127025d057e0af813e822f2c940538b2a8173038c05c4081822e02020b5c35504dd05a630d8ac282cf063458a415f821e286a025c2290502012c009415d860624e20adc0f90231056636b8ae881f73b0c5e3800d01c6041c08c406581f201945e380fa82ab181c073806a818f145c20380c71d2e074418040fb81f6038c07c81050231052e087800482930dac4f2413581fa04d2080c6ed174a04020a1c6ed096a0b8425b8149060104065d682da807300dc01c84bb005d02e60888112808f1c1402340a98d921b04180822f1cbe07645d380e5017202a402740fb81f604040354137826e052c09cc139008d04fe07e8c5482731c1429141378e16011a02dc2bf058606ac02d413581c60462099c54715ed01ee180807b096504c62028b29026d02160428137009504be36a836117d229f405382bf05860c241f14035806a2672092c5710af217944444123839a0114176804c82431a6c225869c823f0c4c00683fd082a067a08ec171020214fa064c3130261014e020842317de122c24385fd1a1a0322028c05300a1031e37480c680cb019465e4013899a004a00ac4cd0029046e2668442800b139c002411989c20012089c4e3000904460918004821f046c002410982420012083c5150009041628880048207143c002410189f6001207ec4f9000903ee27b800481f310fc00240f588820012073c4390009038e08f800481c31244002405180a207b2034c6d300d1032e36983f6803f007c06540db822e0e22011c02304c5035e15481ce81ab150c16f403f8a9200fa064c2a3091d02a62a380a8818f15241f240c18a8e133a036c31500d900ee11a803a8173151c0c240b58a9a14ea059c31b005d02be3458046814b20fc06740a39bde011a04ecdf90a45025e2728004810f) (ReplayFast.packedGroup 6 0x12ba010c70f12f9006600d803500060024003897d0c961c3c37680fd01c2040c08c842502b612cc07a80e9175e1c6c74a40118022008400c4009800e006c4be800f006a000c00b86f3105628344198a2d12ce2b0457c80cd0372002401189d70b020fa425b870f0205008e30b8023004319f41894009801e00d400180170de620ac5068007003625f44b38af903722b040668577139a268c44188350ec620cc412882d0ef61edc40180210822192c135802313ae071432a870f01fa0384081811304220434614823d19fa156c004814d091a034c1a680a08013066c004879506a232ea011c4010939006e00381708033004420d8616802315240124007801e00d400180170de620cc51680210032268c00d89d70022001c0448581003f06e41f48c5f05461bb407289f7073e0b844e88300800f27344d18883002e1bcc4198761105a1edc40184110c96007c4a98b81004624e421e8b79017a001a011c08718bd007e052802707160c4a008c019139a006c4eb80350006268c441800f002e1bcc4158a0d106628b4412882d0f6e200c010841112ce08dc00880890b022b5c2bd81b900a20fa449c802912a62e0400f805900120a0c0a3837f059603dc06680d3073e12dc011810b001a12542ae8611046612d40c6825f0a02100a00fc6f3106628b42c083e90af620ac5068825105a1edc3f8846708520fbc34e86110c36007c15982b1031a155c1a383a5022a1284165830109d6033420184b48053268c40186d5053a0d8401440118032273400780350006005c3798833145a008400d89d712ce08dc4d18883106a1d8c4158a0d104a20b43db88030822192c32a802b00120dfc0a6848d00220b2c1d78243038a034c349802319f900ae4d181291702215c4a9809f007231541b083010d7e140429884b3045a01ec5f984048053058c11082bc803700644e689a3001e00d400180170de620cc3b080210802152400d80ab12a624e40ca81f50372099401f831718bd009e15186ed014a0e341c5800d073e121c1fe80e505a6120408f836f00dd00962008ac5052a0c04189843a8043279400ec01902e1005e2d28017011610042a480c7070e02b200cc003006a002e38380970c6e01fa001c0030345002609d804b00ae0202001c00302e100160058ad10245000e01a800f000621ec021801d006e00ac00c8027000a2114423805d0f86203c4128029002e00842c08a8f18961eb41f481b9049e01140048027003a0b8c17c82f7004a013402080530bfa0f241b7855d0ab2063430881150c1a1afc2a780da801321ec01b880f0042312c01387c30f5a093c0228043151e06e42c083e900ba09c43dc802f08222e0402c828305120134004830f0082014c0b38214805300f401a4005804e00bc00e804310f600d400787070076005c010804705c60be403182f7004a013402081e7000a119428487ad07e6019c006881317fe1de41534005801e00d438382e300c601040f3802d05ee0b9401d801701fa00a42088055101a160454783e903720504029817506de038c09a80050296041408888570a9e3ab202ac0290e0e200c3db8054805b03f41308663001a141c24380f9023a056c09a88570059015613882e505c601dc09d804b0f421fa402a8355017e121415a818d0322035c0e480e3151e203c411869d05060e9c10a872703a6141c0ad800c808f1c1c01d8021005221ec38980470a1230743d683f319d62034409880f10061fc43db8779104612fc13884a900c22e04076823b0f0603640dd80bb056212841d285570d35011e43d87070076008420880470f821f4c40688210b022a3c625824f008a0a8c0358383050a099c096835300b101ae0148707027612943938375165e01ac40487bd170209bc078869b01460502035c13b0fd203f4208827100960154094848510ae01ac34e848b01ce118c14483c9028205dc2ae40478052200c3db82711702012c142866300b2208c407804680c30f4c30d855880b3048402c404b833604ec076826f07a623d2023c4a50b0100ae0018043006a194c01e80208007026c4d380190136011c4d68035001e10442dc804b105a20cc415883510061edc4128a2d1082283425e886512860bec3838b81007626a42c08d63000601d4214846d08ce09bc0c48727180a1a743bf83a514f1000e6b18a2d0b7216043b1802b00e60e14393815102a6053c5af8771075e042c144826f0efe1f840e4800307e900ae6b180610cc600ac28687f904dd01862dc806103f2062204dc047135a00d4007841110c202cc4cb89930032250417d89f3105a20cc4158835100620945168841141a1d8c0cb8707005200ec4cc8d630f5a312c127806107060a1434e8121075101864f9882d0f6e200c09d80b7028230fc0b58858808f26b401a8653008e194c383803b1ddd012e25e89f305f6250a023c999007b1c1c01d4019806a1c1c1b086d501fa04fc01e80190bf6043c202403d86c20a7436a80fd027e006431b810f01722ca42d68105001900d604a800f0822026c25180350a46277c4d189e5139a16e4309803d12a602745b886f306ae24e441983d301562094516836b13ae1a642c08429015100f601a85230136128c0078411055a012c01e815d060a0bc448f81f312cd00f64eb89e506d6277c4e686130a4616e43798ac706ae0224416883302ee))) (q (q (ReplayFast.packedGroup 4 0x7600186d3000e003400c801d0e0e31b200ec2a316d20e2c06440198dda0384081861f012612ca00ac5cd0802209c109400d801e001c001801500320234006812280330054012801d0031009600a80070006003c2f2801d13ca259c4ef89d7029216bc2eb83e90e161b4c07e80e10206046401181130d7e043c65c83dd019500766e38015000e2a6c4fa882b108228340778ec680371b4c39181a90ae5005600780070006173403880f307ba0aac6868014803327944b389d7127205245fd400d853a0d8436985e500da06ac02d80a714fa10145948083150202640bf800d0432058425b841901822cac2ba40158b9a10042a086e90156060c24c401185460b8c369836100220afc15e81c1018a04c40d681a5010a00c400a815e802f150c31786d30bca2c2c227401186c20562003c0070017148c0b88523000601f409c40079c4e05c40038e268013150c31786d30c6a1824280812501ba2e7a003c08f00fa000a002c0030a8618bc01c86d3001e17341778b0507ba0f64686844f055622240614003800600742914003800e000c01a8305000a00240ae8087123d00260058170800b001c17880350006003c4b3808d000a215c3838078800f003c01a8003002e1bcc4198a2d000e006c00486ed0022275c00c858107d20084011c0e10206) (ReplayFast.packedGroup 3 0x342a1862f0da61794099801b160a15c41a38b030e420ae40c683d9019604f4009814516b2024410685af00be2b62009c04105e500460078003000e0014004800d01aa16942f281230de620ac5068171043d00362a1862f1742173420086e900e219ec58280f300460f7408d891280130254002c00700061b4c007800d0c5e150c0028039001228bc008812b1ba6187c024868e8023005c032862f00222e7c16b85010a060c0459786c3006500462a18d0d06ca0f7403480130d490036001800d003a00540088920802b000c3698007001e003400c82a3002a1c1c4d189e513be275c4fa85af106628b4570801f1431)) (q (ReplayFast.packedGroup 1 0x1d043a6800b000e000c002800d0012013c0b88020801b00140038003001e15dc004800d002205c44b389d71d0e24e2008c011000a003c00180070012) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h106 h112 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,Z981,Z1780,Z2739⟩,⟨⟨(R u71 Z309 71),Z3936,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,Z2005,Z2847⟩,⟨⟨Z561,Z4014,Z561,Z561⟩,(R u32 Z1392 32),(R u112 Z2369 112),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u65 Z828 65),Z4103,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1541 32),(R (R Z2615 u49 49) u59 59),Z3410⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3827,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,(R Z1846 u108 108),Z2770⟩,⟨⟨(R u1 Z373 1),Z3956,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1252 121),(R (R Z2142 u41 41) u58 58),Z2888⟩,⟨⟨Z622,Z4032,Z622,Z622⟩,(R Z1426 u96 96),Z2419,(R u128 Z3200 128)⟩,⟨⟨Z875,(R Z4121 u106 106),Z875,Z875⟩,(R Z1585 u96 96),Z2645,Z3505⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,(R u6 Z1069 6),Z1895,Z2800⟩,⟨⟨Z448,Z3974,Z448,Z448⟩,Z1319,(R u44 Z2231 44),(R u121 Z2937 121)⟩,⟨⟨(R u70 Z677 70),(R Z4052 u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R u121 Z2516 121),(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z905,Z4139,Z905,Z905⟩,(R u65 Z1681 65),Z2662,Z3574⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3917 u106 106),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u70 Z1951 70),Z2823⟩,⟨⟨Z506,(R Z3994 u106 106),Z506,Z506⟩,Z1374,(R Z2323 u125 125),(R u121 Z3029 121)⟩,⟨⟨(R u71 Z729 71),Z4072,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1514,Z2568,Z3335⟩,⟨⟨Z945,Z4162,Z945,Z945⟩,Z1742,Z2687,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,Z1794,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1181 32),(R u112 Z2045 112),Z2854⟩,⟨⟨(R Z578 u108 108),Z4018,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1403,Z2399,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u65 Z837 65),Z4108,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1560,(R (R Z2620 u49 49) u59 59),Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,(R Z1850 u108 108),Z2781⟩,⟨⟨(R u65 Z402 65),Z3960,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),(R (R Z2196 u41 41) u59 59),(R u128 Z2899 128)⟩,⟨⟨Z633,(R Z4037 u106 106),Z633,Z633⟩,Z1455,Z2424,(R u128 Z3242 128)⟩,⟨⟨Z884,Z4126,Z884,Z884⟩,(R u32 Z1608 32),Z2649,Z3510⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3897,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1077 6),(R u6 Z1918 6),Z2805⟩,⟨⟨(R Z472 u106 106),Z3978,(R Z472 u106 106),(R Z472 u106 106)⟩,(R (R Z1344 u25 25) u59 59),(R u44 Z2239 44),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z688 7),Z4057,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1482 32),(R u121 Z2525 121),(R u128 Z3301 128)⟩,⟨⟨Z919,Z4150,Z919,Z919⟩,Z1693,Z2674,Z3591⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3921,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),(R u7 Z1967 7),Z2834⟩,⟨⟨Z516,Z3998,Z516,Z516⟩,Z1378,(R Z2328 u125 125),(R u121 Z3039 121)⟩,⟨⟨Z739,Z4078,Z739,Z739⟩,Z1526,Z2580,Z3373⟩,⟨⟨Z950,Z4166,Z950,Z950⟩,Z1746,Z2692,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,Z1799,Z2753⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3946,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u121 Z2102 121),Z2859⟩,⟨⟨(R Z602 u5 5),Z4023,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,(R u112 Z2410 112),(R u61 Z3129 61)⟩,⟨⟨Z854,Z4112,Z854,Z854⟩,Z1575,Z2629,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1043,Z1880,Z2785⟩,⟨⟨(R u65 Z411 65),Z3966,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1292 u25 25) u58 58),(R Z2218 u108 108),(R u128 Z2903 128)⟩,⟨⟨(R u6 Z651 6),Z4043,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,(R u128 (R u112 Z2464 112) 128),(R u128 Z3246 128)⟩,⟨⟨Z894,Z4130,Z894,Z894⟩,(R (R u32 Z1613 32) u64 64),Z2653,Z3521⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3904,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1093 70),(R u6 Z1925 6),Z2809⟩,⟨⟨Z484,Z3983,Z484,Z484⟩,Z1353,Z2306,(R u121 Z2976 121)⟩,⟨⟨(R u7 Z701 7),Z4061,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,(R u121 Z2532 121),(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z928,Z4154,Z928,Z928⟩,Z1707,Z2679,Z3614⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3927,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1144 71),(R u71 Z1991 71),Z2838⟩,⟨⟨Z524,Z4005,Z524,Z524⟩,(R u32 Z1382 32),Z2348,Z3052⟩,⟨⟨(R u112 Z778 112),Z4083,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1531 u96 96),Z2588,Z3380⟩,⟨Z958,Z1760,Z2697,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,Z1829,Z2764⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3950,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1215 u96 96),(R u121 Z2109 121),(R Z2880 u64 64)⟩,⟨⟨Z613,Z4028,Z613,Z613⟩,Z1417,(R u112 Z2414 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z866,(R Z4117 u106 106),Z866,Z866⟩,(R Z1581 u96 96),Z2641,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1053 u69 69),Z1886,Z2790⟩,⟨⟨Z428,Z3970,Z428,Z428⟩,Z1312,Z2222,(R u121 Z2932 121)⟩,⟨⟨(R u70 Z668 70),Z4047,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R u128 (R u112 Z2475 112) 128),Z3257⟩,⟨⟨Z898,Z4135,Z898,Z898⟩,(R u65 Z1673 65),Z2658,Z3566⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3910,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u70 Z1941 70),Z2814⟩,⟨⟨Z495,Z3987,Z495,Z495⟩,Z1370,Z2313,(R Z2998 u106 106)⟩,⟨⟨(R u71 Z720 71),(R Z4066 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1496 32),(R (R Z2562 u49 49) u58 58),Z3320⟩,⟨⟨Z935,Z4158,Z935,Z935⟩,Z1722,Z2683,Z3619⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3932,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u71 Z2000 71),Z2843⟩,⟨⟨(R u44 Z534 44),Z4010,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u32 Z1387 32),(R u112 Z2358 112),(R u128 Z3096 128)⟩,⟨⟨(R u1 Z798 1),Z4087,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1537 32),Z2592,Z3386⟩,⟨Z976,Z1774,Z2729,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,Z983,Z1783,Z2742⟩,⟨⟨(R u71 Z310 71),Z3937,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,Z2011,Z2849⟩,⟨⟨(R Z575 u108 108),Z4015,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u32 Z1393 32),(R u112 Z2371 112),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z830 65),Z4104,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1543 32),(R (R Z2616 u49 49) u59 59),Z3424⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3828,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1027 u5 5),(R Z1847 u108 108),Z2771⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3957 u106 106),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1255 121),Z2170,(R u128 Z2890 128)⟩,⟨⟨Z625,Z4033,Z625,Z625⟩,(R Z1427 u96 96),Z2420,(R Z3209 u125 125)⟩,⟨⟨Z878,(R Z4122 u106 106),Z878,Z878⟩,Z1586,Z2646,Z3506⟩⟩,⟨⟨⟨Z188,Z3881,Z188,Z188⟩,(R u6 Z1071 6),(R Z1900 u69 69),Z2801⟩,⟨⟨Z450,Z3975,Z450,Z450⟩,Z1320,(R u44 Z2233 44),(R u121 Z2938 121)⟩,⟨⟨(R u70 Z679 70),Z4053,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),(R u121 Z2519 121),(R u128 Z3295 128)⟩,⟨⟨Z907,Z4147,Z907,Z907⟩,(R u65 Z1682 65),Z2664,Z3575⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3918 u106 106),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1116 7),Z1952,Z2824⟩,⟨⟨Z507,Z3995,Z507,Z507⟩,Z1375,(R Z2325 u125 125),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z730 71),Z4074,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2570,Z3339⟩,⟨⟨Z947,Z4163,Z947,Z947⟩,(R Z1743 u106 106),Z2688,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,Z991,Z1795,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1190,(R u112 Z2048 112),Z2855⟩,⟨⟨(R Z579 u108 108),Z4020,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1404,Z2401,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z840,Z4109,Z840,Z840⟩,Z1571,Z2623,Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,(R Z1851 u108 108),Z2782⟩,⟨⟨(R u65 Z403 65),Z3961,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),Z2209,(R u128 Z2900 128)⟩,⟨⟨(R u6 Z644 6),Z4038,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,Z2425,(R u128 Z3243 128)⟩,⟨⟨Z886,Z4127,Z886,Z886⟩,(R (R u32 Z1609 32) u64 64),Z2650,Z3512⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3898,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),(R u6 Z1921 6),Z2806⟩,⟨⟨(R Z473 u106 106),Z3979,(R Z473 u106 106),(R Z473 u106 106)⟩,(R (R Z1345 u25 25) u59 59),(R u44 Z2243 44),(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4058,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1483 32),(R u121 Z2528 121),(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨Z921,Z4151,Z921,Z921⟩,Z1699,Z2675,Z3606⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3922,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2835⟩,⟨⟨Z519,Z4001,Z519,Z519⟩,Z1379,Z2329,(R u121 Z3040 121)⟩,⟨⟨(R Z761 u48 48),(R Z4079 u106 106),(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1528 u96 96),Z2581,Z3375⟩,⟨⟨Z951,Z4167,Z951,Z951⟩,Z1752,Z2693,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,(R u44 Z1810 44),Z2754⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3947,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1210 u96 96),(R u121 Z2104 121),Z2863⟩,⟨⟨Z609,Z4025,Z609,Z609⟩,Z1411,(R u112 Z2411 112),Z3158⟩,⟨⟨Z856,(R Z4113 u106 106),Z856,Z856⟩,Z1576,Z2630,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1045,Z1881,Z2786⟩,⟨⟨Z417,Z3967,Z417,Z417⟩,(R (R Z1293 u25 25) u58 58),(R Z2219 u108 108),(R u128 Z2905 128)⟩,⟨⟨(R u70 Z661 70),Z4044,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,(R u128 (R u112 Z2469 112) 128),(R u128 Z3247 128)⟩,⟨⟨Z895,Z4131,Z895,Z895⟩,(R u1 Z1644 1),Z2654,Z3524⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3906,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u70 Z1935 70),Z2811⟩,⟨⟨Z486,Z3984,Z486,Z486⟩,Z1354,Z2307,(R u121 Z2977 121)⟩,⟨⟨(R u7 Z704 7),Z4062,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1492 32),Z2537,Z3317⟩,⟨⟨Z929,Z4155,Z929,Z929⟩,Z1710,Z2680,Z3615⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3928,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),(R u71 Z1994 71),Z2839⟩,⟨⟨Z526,Z4007,Z526,Z526⟩,Z1384,(R Z2351 u48 48),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z786 u96 96),Z4084,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1533 u96 96),Z2589,Z3382⟩,⟨Z972,Z1763,Z2698,Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z1001,Z1831,Z2765⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3951,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1246 121),(R u44 Z2130 44),(R Z2881 u64 64)⟩,⟨⟨Z616,Z4029,Z616,Z616⟩,Z1421,(R u112 Z2415 112),(R u128 Z3195 128)⟩,⟨⟨Z870,(R Z4118 u106 106),Z870,Z870⟩,(R Z1582 u96 96),Z2642,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3872,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1889,Z2792⟩,⟨⟨Z431,Z3971,Z431,Z431⟩,Z1316,(R u44 Z2225 44),(R u121 Z2933 121)⟩,⟨⟨(R u70 Z670 70),Z4048,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,(R u128 (R u112 Z2477 112) 128),(R Z3263 u125 125)⟩,⟨⟨Z900,Z4136,Z900,Z900⟩,(R u65 Z1675 65),Z2659,Z3568⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3911,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),(R u70 Z1944 70),Z2815⟩,⟨⟨Z501,Z3991,Z501,Z501⟩,Z1371,Z2315,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z723 71),Z4067,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1497 32),(R (R Z2563 u49 49) u58 58),Z3321⟩,⟨⟨Z937,Z4159,Z937,Z937⟩,Z1725,Z2684,Z3620⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3933,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u71 Z2002 71),Z2844⟩,⟨⟨(R u44 Z540 44),Z4011,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u32 Z1388 32),(R u112 Z2359 112),(R Z3102 u108 108)⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),Z2593,Z3388⟩,⟨Z977,Z1775,Z2730,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,Z1786,Z2745⟩,⟨⟨(R u71 Z311 71),Z3938,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1172 32),(R Z2033 u48 48),Z2850⟩,⟨⟨(R Z576 u108 108),Z4016,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u32 Z1394 32),(R Z2380 u106 106),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u65 Z832 65),Z4106,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1544 32),(R (R Z2618 u49 49) u59 59),Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1032,Z1848,Z2777⟩,⟨⟨(R u65 Z396 65),(R Z3958 u106 106),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1257 121),(R u44 Z2175 44),Z2892⟩,⟨⟨(R Z627 u69 69),Z4034,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2421,Z3211⟩,⟨⟨Z880,Z4123,Z880,Z880⟩,(R u32 Z1589 32),Z2647,Z3508⟩⟩,⟨⟨⟨Z189,Z3883,Z189,Z189⟩,(R u6 Z1073 6),(R Z1901 u69 69),Z2802⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,Z1321,(R u44 Z2237 44),(R u121 Z2942 121)⟩,⟨⟨Z682,Z4054,Z682,Z682⟩,(R Z1480 u125 125),(R u121 Z2522 121),(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z913,Z4148,Z913,Z913⟩,(R u65 Z1684 65),Z2665,Z3577⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3919,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),Z1958,Z2832⟩,⟨⟨Z510,Z3996,Z510,Z510⟩,(R u32 Z1376 32),(R Z2326 u125 125),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z732 71),Z4075,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2571,Z3353⟩,⟨⟨Z948,Z4164,Z948,Z948⟩,(R Z1744 u106 106),Z2689,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,Z1796,(R Z2751 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3944,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1193,(R u112 Z2054 112),Z2856⟩,⟨⟨Z580,(R Z4021 u106 106),Z580,Z580⟩,Z1405,(R Z2404 u48 48),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z845,Z4110,Z845,Z845⟩,Z1572,Z2625,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,Z1852,Z2783⟩,⟨⟨(R u65 Z405 65),Z3962,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,Z2214,Z2901⟩,⟨⟨(R u6 Z647 6),Z4039,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2427,(R u128 Z3244 128)⟩,⟨⟨Z889,Z4128,Z889,Z889⟩,(R (R u32 Z1610 32) u64 64),Z2651,Z3515⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),(R u6 Z1923 6),Z2807⟩,⟨⟨Z474,Z3980,Z474,Z474⟩,(R (R Z1346 u25 25) u59 59),Z2276,(R u121 Z2973 121)⟩,⟨⟨(R u7 Z694 7),Z4059,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1484 32),(R u121 Z2529 121),(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨Z925,Z4152,Z925,Z925⟩,Z1701,Z2676,Z3610⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3925,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1139 71),(R u7 Z1976 7),Z2836⟩,⟨⟨Z521,Z4003,Z521,Z521⟩,(R u32 Z1380 32),Z2335,(R u121 Z3041 121)⟩,⟨⟨(R u112 Z769 112),Z4080,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1529 u96 96),Z2583,Z3376⟩,⟨Z952,Z1754,Z2694,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1826,Z2755⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3948,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1213 u96 96),(R u121 Z2106 121),Z2866⟩,⟨⟨Z610,Z4026,Z610,Z610⟩,Z1415,(R u112 Z2412 112),(R u61 Z3166 61)⟩,⟨⟨Z860,(R Z4114 u106 106),Z860,Z860⟩,Z1578,Z2639,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1048,Z1883,Z2787⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,(R (R Z1294 u25 25) u58 58),(R Z2220 u108 108),Z2908⟩,⟨⟨(R u70 Z664 70),Z4045,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,(R u112 Z2470 112),Z3255⟩,⟨⟨Z896,Z4133,Z896,Z896⟩,(R (R Z1661 u41 41) u49 49),Z2655,Z3563⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3907,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z2812⟩,⟨⟨Z490,Z3985,Z490,Z490⟩,Z1365,Z2309,(R u121 Z2979 121)⟩,⟨⟨(R u71 Z714 71),Z4063,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1493 32),Z2541,Z3318⟩,⟨⟨Z931,Z4156,Z931,Z931⟩,Z1715,Z2681,Z3616⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3929,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),(R u71 Z1997 71),Z2840⟩,⟨⟨Z527,Z4008,Z527,Z527⟩,Z1385,(R Z2353 u48 48),(R u128 Z3083 128)⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,Z1534,Z2590,Z3384⟩,⟨Z973,Z1768,Z2699,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3825,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,Z1837,Z2766⟩,⟨⟨Z368,Z3952,Z368,Z368⟩,(R u121 Z1249 121),(R u44 Z2132 44),(R Z2884 u64 64)⟩,⟨⟨Z618,Z4030,Z618,Z618⟩,(R Z1423 u96 96),(R u112 Z2416 112),(R u128 Z3197 128)⟩,⟨⟨Z872,(R Z4119 u106 106),Z872,Z872⟩,(R Z1583 u96 96),Z2643,Z3500⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,(R u6 Z1060 6),Z1890,Z2796⟩,⟨⟨Z437,Z3972,Z437,Z437⟩,Z1317,(R u44 Z2226 44),(R u121 Z2934 121)⟩,⟨⟨(R u70 Z673 70),Z4049,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R u128 (R u112 Z2481 112) 128),(R u128 Z3291 128)⟩,⟨⟨Z902,Z4137,Z902,Z902⟩,(R u65 Z1676 65),Z2660,Z3570⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3912,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u70 Z1949 70),Z2817⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1372,Z2317,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z726 71),Z4068,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,(R (R Z2565 u49 49) u58 58),Z3328⟩,⟨⟨Z939,Z4160,Z939,Z939⟩,Z1731,Z2685,Z3623⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3934,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u71 Z2003 71),Z2845⟩,⟨⟨Z554,Z4012,Z554,Z554⟩,Z1390,Z2363,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u65 Z824 65),Z4089,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1539 32),Z2594,Z3390⟩,⟨Z979,Z1777,Z2736,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,Z1789,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1178 32),(R u112 Z2042 112),Z2853⟩,⟨⟨(R Z577 u108 108),Z4017,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1395,Z2382,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u65 Z834 65),Z4107,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1552,(R Z2619 u59 59),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1034,(R Z1849 u108 108),Z2780⟩,⟨⟨(R u65 Z399 65),Z3959,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),Z2188,(R u128 Z2896 128)⟩,⟨⟨(R Z628 u69 69),Z4036,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1449 u25 25),Z2422,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z882,Z4125,Z882,Z882⟩,(R u32 Z1592 32),Z2648,Z3509⟩⟩,⟨⟨⟨Z190,Z3884,Z190,Z190⟩,(R u6 Z1074 6),Z1905,Z2803⟩,⟨⟨(R Z469 u106 106),Z3977,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1322,(R u44 Z2238 44),(R u121 Z2943 121)⟩,⟨⟨Z686,Z4056,Z686,Z686⟩,Z1481,(R u121 Z2523 121),(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨Z916,Z4149,Z916,Z916⟩,Z1687,Z2667,Z3579⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3920,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u7 Z1965 7),Z2833⟩,⟨⟨Z513,Z3997,Z513,Z513⟩,Z1377,(R Z2327 u125 125),(R u121 Z3038 121)⟩,⟨⟨Z735,Z4076,Z735,Z735⟩,Z1525,Z2579,Z3372⟩,⟨⟨Z949,Z4165,Z949,Z949⟩,(R Z1745 u106 106),Z2690,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,Z993,Z1798,(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3945,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,Z2060,Z2857⟩,⟨⟨Z587,Z4022,Z587,Z587⟩,Z1409,(R u112 Z2409 112),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z852,Z4111,Z852,Z852⟩,Z1573,Z2627,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1879,Z2784⟩,⟨⟨(R u65 Z409 65),Z3965,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1291 u25 25) u58 58),(R Z2217 u108 108),(R u128 Z2902 128)⟩,⟨⟨(R u6 Z650 6),Z4041,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,Z2434,(R u128 Z3245 128)⟩,⟨⟨Z892,Z4129,Z892,Z892⟩,(R (R u32 Z1612 32) u64 64),Z2652,Z3517⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3902,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1091 70),(R u6 Z1924 6),Z2808⟩,⟨⟨Z480,Z3981,Z480,Z480⟩,(R Z1347 u59 59),Z2304,(R u121 Z2974 121)⟩,⟨⟨(R u7 Z695 7),Z4060,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1485 32),(R u121 Z2531 121),(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨Z926,Z4153,Z926,Z926⟩,Z1705,Z2677,Z3613⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3926,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1142 71),(R u7 Z1978 7),Z2837⟩,⟨⟨Z522,Z4004,Z522,Z522⟩,(R u32 Z1381 32),Z2346,Z3050⟩,⟨⟨(R u112 Z772 112),Z4081,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1530 u96 96),Z2586,Z3378⟩,⟨Z956,Z1758,Z2695,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3810,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1828,Z2758⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3949,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1214 u96 96),(R u121 Z2107 121),Z2872⟩,⟨⟨Z612,Z4027,Z612,Z612⟩,Z1416,(R u112 Z2413 112),(R u61 Z3168 61)⟩,⟨⟨Z863,(R Z4116 u106 106),Z863,Z863⟩,Z1579,Z2640,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1051 u69 69),Z1884,Z2788⟩,⟨⟨Z424,Z3969,Z424,Z424⟩,Z1306,(R Z2221 u108 108),(R u121 Z2930 121)⟩,⟨⟨(R u70 Z667 70),Z4046,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,(R u128 (R u112 Z2471 112) 128),Z3256⟩,⟨⟨Z897,Z4134,Z897,Z897⟩,(R u65 Z1670 65),Z2656,Z3564⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3908,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),(R u70 Z1940 70),Z2813⟩,⟨⟨Z493,Z3986,Z493,Z493⟩,Z1369,Z2311,(R u121 Z2981 121)⟩,⟨⟨(R u71 Z717 71),Z4065,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1494 32),Z2560,Z3319⟩,⟨⟨Z933,Z4157,Z933,Z933⟩,Z1720,Z2682,Z3617⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3930,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u71 Z1999 71),Z2841⟩,⟨⟨Z528,Z4009,Z528,Z528⟩,(R u32 Z1386 32),(R u112 Z2357 112),(R u128 Z3089 128)⟩,⟨⟨(R u1 Z795 1),Z4086,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1535 32),Z2591,Z3385⟩,⟨Z975,Z1773,Z2700,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3826,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,Z1841,Z2768⟩,⟨⟨(R u1 Z370 1),Z3955,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1251 121),Z2135,(R Z2885 u64 64)⟩,⟨⟨Z619,Z4031,Z619,Z619⟩,(R Z1424 u96 96),(R u112 Z2418 112),(R u128 Z3199 128)⟩,⟨⟨Z873,(R Z4120 u106 106),Z873,Z873⟩,(R Z1584 u96 96),Z2644,Z3501⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,(R u6 Z1063 6),Z1892,Z2797⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,Z1318,(R u44 Z2227 44),(R u121 Z2936 121)⟩,⟨⟨(R u70 Z676 70),Z4051,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),(R u112 (R Z2483 u108 108) 112),(R u128 Z3292 128)⟩,⟨⟨Z903,Z4138,Z903,Z903⟩,(R u65 Z1679 65),Z2661,Z3572⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3916,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u70 Z1950 70),Z2819⟩,⟨⟨Z504,(R Z3993 u106 106),Z504,Z504⟩,Z1373,Z2320,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z727 71),Z4070,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,(R Z2567 u58 58),Z3333⟩,⟨⟨Z942,Z4161,Z942,Z942⟩,(R Z1741 u106 106),Z2686,Z3641⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3935,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z2846⟩,⟨⟨Z556,Z4013,Z556,Z556⟩,Z1391,Z2365,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u65 Z826 65),(R Z4102 u106 106),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1540 32),Z2604,Z3403⟩,⟨Z980,Z1778,Z2738,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
