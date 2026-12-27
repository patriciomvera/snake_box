import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471394 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16711983305) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3391803) (lf 11208532131) (lf 11208532131)) (node (lf 102816351084699) (lf 139650191573046) (lf 102816351084699) (lf 102816351084699)) (lf 14295916739)) (node (node (lf 1695879) (lf 17114718383) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 3506533) (lf 1400875) (lf 1400875)) (node (lf 106115691405487) (lf 138555109113976) (lf 106115691405487) (lf 106115691405487)) (lf 66526426865737)) (node (node (lf 118209782161559) (lf 1153060609606910172) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 15301910628) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 46734412161093) (lf 68725718605909)) (node (node (lf 4093911069) (lf 3178761) (lf 4093911069) (lf 4093911069)) (node (lf 855784546461073558) (lf 15033573472) (lf 855784546461073558) (lf 855784546461073558)) (lf 981897982156300482) (lf 9371954918371161194702))) (node (node (node (lf 303109) (lf 130857723052202) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 3227973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860061) (lf 123158187999296) (lf 68723570860061) (lf 68723570860061)) (lf 12544200349672429617172)) (node (node (lf 1812111379) (lf 16175194321) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 3408249) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751548590) (lf 136903762043033)) (node (node (lf 84628054252200188107210760) (lf 140204578693311) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12148170915) (lf 12080701492) (lf 12148170915) (lf 12148170915)) (lf 8412634141899923931268) (lf 123709890977949)) (node (node (lf 1302559) (lf 3178773) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 109961363914776) (lf 66524279119913) (lf 66524279119913)) (lf 14832771277) (lf 123710025212121))) (node (node (node (lf 40134926082057) (lf 16175177933) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 3539279) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021045) (lf 119860995244116) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740)) (node (node (lf 46732801122323) (lf 8120901689) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 3383707) (lf 15906218149) (lf 15906218149)) (lf 106115691389089) (lf 9150593986187708924056)) (node (node (lf 7969714099905612644488) (lf 141304358772929) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 15033491552) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14430101703) (lf 9298167940976811278492)) (node (node (lf 14966579351) (lf 3211553) (lf 14966579351) (lf 14966579351)) (node (lf 106115288703145) (lf 117659019165736) (lf 106115288703145) (lf 106115288703145)) (lf 100949364644900102929465414) (lf 9445746397716005191840))) (node (node (node (lf 1679493) (lf 69826572574767) (lf 1679493) (lf 1679493)) (node (lf 26940786663461) (lf 3473755) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (lf 999917878962077846)) (node (node (lf 117110136348821) (lf 16846119099) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 12214255621) (lf 11745452199) (lf 11745452199)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 120407060603027) (lf 9482761497348356702400) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 12080783412) (lf 1499191) (lf 1499191)) (lf 14564270277) (lf 123710025195735)) (node (node (lf 123705863954585) (lf 3195179) (lf 123705863954585) (lf 123705863954585)) (node (lf 11584834534455803985946) (lf 125356405981236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62127843418185) (lf 1958055)))) (node (node (node (node (lf 1335429) (lf 16712081577) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3309885) (lf 12013854883) (lf 12013854883)) (node (lf 9224227824150619963546) (lf 117660227125306) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 14430134419)) (node (node (lf 927837191354318982) (lf 62129856946257) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745468587) (lf 3162479) (lf 11745468587) (lf 11745468587)) (lf 106115691372703) (lf 53332287234073)) (node (node (lf 118209782210711) (lf 1153060608667254972) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783081) (lf 16644087928) (lf 106114751783081) (lf 106114751783081)) (lf 97926090784102505085681668) (lf 53332555767885)) (node (node (lf 6241624093) (lf 3195149) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 16107315312) (lf 31339772813337) (lf 31339772813337)) (lf 5436448837) (lf 9371954918370892693662))) (node (node (node (lf 1351813) (lf 1941613) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 3342663) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723839311917) (lf 138551351017536) (lf 68723839311917) (lf 68723839311917)) (lf 121510330785989)) (node (node (lf 10403094675) (lf 9445818464107209818288) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 3506553) (lf 4094009381) (lf 4094009381)) (lf 9371806279240076607646) (lf 136903762026697)) (node (node (lf 101715094462613) (lf 1153061709118423230) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388627) (lf 12483354682) (lf 12282388627) (lf 12282388627)) (lf 1630279) (lf 139103053766861)) (node (node (lf 6375612447) (lf 3211543) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023577) (lf 123155503644696) (lf 66524816023577) (lf 66524816023577)) (lf 15906611405) (lf 123710025179297))) (node (node (node (lf 6198790635083801870468) (lf 15906676909) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10846928735012479320070) (lf 3375445) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557138589) (lf 136353669906516) (lf 106115557138589) (lf 106115557138589)) (lf 119311441748167)) (node (node (lf 46732801187861) (lf 141303956054201) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 3539327) (lf 3288719403) (lf 3288719403)) (lf 106115557171361) (lf 1558297154291458122)) (node (node (lf 7969822190145161560200) (lf 141304224686305) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996995733) (lf 16107233392) (lf 103915996995733) (lf 103915996995733)) (lf 44535120437257) (lf 53332690034775)) (node (node (lf 35736342749209) (lf 3309861) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280873) (lf 131952670539816) (lf 136901614280873) (lf 136901614280873)) (lf 16040730831) (lf 1876069))) (node (node (node (lf 918828892453732484) (lf 17114734831) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724715757726105608) (lf 3318163) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 69823350956091) (lf 125359358771296) (lf 69823350956091) (lf 69823350956091)) (lf 48934106603593)) (node (node (lf 7822230220957683957892) (lf 208915598770236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 12885991488) (lf 16040452263) (lf 16040452263)) (lf 13624713411) (lf 120410684874907)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957927) (lf 12483436602) (lf 101717107957927) (lf 101717107957927)) (lf 50033081294923) (lf 123710025162959)) (node (node (lf 123708011454621) (lf 3178801) (lf 123708011454621) (lf 123708011454621)) (node (lf 1414164371814563866) (lf 139650057355316) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 101553901350691461298487312) (lf 1974501)))) (node (node (node (node (lf 1597575) (lf 16846282989) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3375425) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738222026805) (lf 131953878499386) (lf 35738222026805) (lf 35738222026805)) (lf 1744981)) (node (node (lf 401425) (lf 1657386792662171728) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 3408241) (lf 102816082649251) (lf 102816082649251)) (lf 105015911309487) (lf 119311441764553)) (node (node (lf 7896026205551422750854) (lf 8523604031) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607913) (lf 1187847) (lf 132504104607913) (lf 132504104607913)) (lf 125907571876035) (lf 68725987057693)) (node (node (lf 14832345243) (lf 3326221) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 16912621692) (lf 66524816023607) (lf 66524816023607)) (lf 7315497029) (lf 53332689952801))) (node (node (node (lf 188423) (lf 68727060930637) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 3457353) (lf 125906229469349) (lf 125906229469349)) (node (lf 95509714830349899919622172) (lf 119860189937736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 121510599237781)) (node (node (lf 12013723795) (lf 16778936498) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 3375485) (lf 11879686315) (lf 11879686315)) (lf 96716463925156082222497824) (lf 123709622395033)) (node (node (lf 119307817394327) (lf 141304359002353) (lf 119307817394327) (lf 119307817394327)) (node (lf 1482805) (lf 13422878792) (lf 1482805) (lf 1482805)) (lf 118210990497987) (lf 123709890928797)) (node (node (lf 10805829787) (lf 3424537) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 138548666662936) (lf 101717107974297) (lf 101717107974297)) (lf 5436465223) (lf 141302345474265))) (node (node (node (lf 368657) (lf 132507057823949) (lf 368657) (lf 368657)) (node (lf 11745435815) (lf 3490133) (lf 11745435815) (lf 11745435815)) (node (lf 139100905971885) (lf 123159664394326) (lf 139100905971885) (lf 139100905971885)) (lf 119311441649815)) (node (node (lf 99516071190675) (lf 2072827) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 1187845) (lf 7449468971) (lf 7449468971)) (lf 141300197728417) (lf 1558297154224209946)) (node (node (lf 50031738724379) (lf 141303956250817) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973625493) (lf 16912539772) (lf 101716973625493) (lf 101716973625493)) (lf 12101460469257547055112) (lf 69825498701911)) (node (node (lf 53328528777241) (lf 3309863) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184537) (lf 100067638165556) (lf 136902151184537) (lf 136902151184537)) (lf 14966972615) (lf 195719848296484))) (node (node (node (lf 385055) (lf 16175194319) (lf 385055) (lf 385055)) (node (lf 11879653543) (lf 3440993) (lf 11879653543) (lf 11879653543)) (node (lf 69823350956079) (lf 139653010145376) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769431)) (node (node (lf 47830433718291) (lf 1711436585126035516) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688749) (lf 14228168788) (lf 62125695688749) (lf 62125695688749)) (lf 14161633475) (lf 9224362949183415074970)) (node (node (lf 981886983952629915) (lf 3326211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107859607) (lf 13422960712) (lf 101717107859607) (lf 101717107859607)) (lf 120410416455883) (lf 140202833862815)) (node (node (lf 8265006124671624773776) (lf 3424565) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 138001528627387) (lf 116560447045686) (lf 138001528627387) (lf 138001528627387)) (lf 132506252353737) (lf 2040049)))) (node (node (node (node (lf 873787397950718084) (lf 15906463915) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3506497) (lf 29140078370853) (lf 29140078370853)) (node (lf 33539064504365) (lf 109964048269376) (lf 33539064504365) (lf 33539064504365)) (lf 1531274456747122756)) (node (node (lf 1450129) (lf 1657386792661942320) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 3506545) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866527) (lf 136904298930391)) (node (node (lf 48929945329673) (lf 141304358985919) (lf 48929945329673) (lf 48929945329673)) (node (lf 8855301943827497287824) (lf 10201653272) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 117111747322053) (lf 105181121517887267174711324)) (node (node (lf 12684861589) (lf 3260687) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542185) (lf 98966247473176) (lf 35737953542185) (lf 35737953542185)) (lf 13758980293) (lf 12986944728738600517664))) (node (node (node (lf 1237127) (lf 13429734148748914294828) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 3195211) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187741) (lf 136352864600136) (lf 106115557187741) (lf 106115557187741)) (lf 8117540287063797563540)) (node (node (lf 7748434236364146507923) (lf 1040471) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 3473789) (lf 11879686309) (lf 11879686309)) (lf 11806208975238511067168) (lf 8265118743802991411352)) (node (node (lf 101715631349909) (lf 141304358969569) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387141674337476644) (lf 14362402902) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14430052551) (lf 139103053717661)) (node (node (lf 10671579287) (lf 3162395) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 102265856147496) (lf 136902151184567) (lf 136902151184567)) (lf 7449731147) (lf 141302345441441))) (node (node (node (lf 1417361) (lf 139104127590573) (lf 1417361) (lf 1417361)) (node (lf 12282290339) (lf 3473751) (lf 12282290339) (lf 12282290339)) (node (lf 9298023808194401697948) (lf 138552827412566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122609976533143)) (node (node (lf 117110136283283) (lf 17114816731) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 11274616837) (lf 11879702699) (lf 11879702699)) (lf 9445602264933595480224) (lf 122610379350171)) (node (node (lf 10404368998033204142098) (lf 9482770506747171700928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571348) (lf 10201735192) (lf 846777897163571348) (lf 846777897163571348)) (lf 13490512069) (lf 69825364451415)) (node (node (lf 87046200935750735069642768) (lf 3457321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150418326558640242840) (lf 116560312827956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1712209) (lf 15369543845))) (node (node (node (lf 1433745) (lf 2089199) (lf 1433745) (lf 1433745)) (node (lf 12416524453) (lf 3539297) (lf 12416524453) (lf 12416524453)) (node (lf 69823216705567) (lf 139653278580836) (lf 69823216705567) (lf 69823216705567)) (lf 66526426882073)) (node (node (lf 100615582834835) (lf 141304224653533) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 14630821978) (lf 35737416605737) (lf 35737416605737)) (lf 55530236715075) (lf 53332555817037)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552530086) (lf 14362484822) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410416439491) (lf 140202699612367)) (node (node (lf 2617548835) (lf 3359031) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276715) (lf 125356540198966) (lf 105015911276715) (lf 105015911276715)) (lf 8855446076609906933904) (lf 2039977))))) (node (node (node (node (node (lf 548883) (lf 16711983273) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3440955) (lf 11476967587) (lf 11476967587)) (node (lf 7010609527555859234970) (lf 105565599039546) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14295916691)) (node (node (lf 1433759) (lf 17114718415) (lf 1433759) (lf 1433759)) (node (lf 25841543503907) (lf 3539301) (lf 25841543503907) (lf 25841543503907)) (node (lf 106115691405471) (lf 139654620758136) (lf 106115691405471) (lf 106115691405471)) (lf 48933972287513)) (node (node (lf 100615985488019) (lf 1153060609606910140) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 16107044869) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 55530505183301) (lf 51133398294557)) (node (node (lf 6241394717) (lf 3211529) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 15301640209) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 8265145767599913156766))) (node (node (node (lf 565253) (lf 1126030764565676202) (lf 565253) (lf 565253)) (node (lf 88255274414894044026257412) (lf 3342661) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221977645) (lf 125357211287616) (lf 35738221977645) (lf 35738221977645)) (lf 121510599237843)) (node (node (lf 1812127763) (lf 16175194289) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 3424633) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751548574) (lf 123709622493385)) (node (node (lf 84628054252200188107194376) (lf 140203773386943) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12148170899) (lf 12214255623) (lf 12148170899) (lf 12148170899)) (lf 8412670170696942895236) (lf 121510733455565)) (node (node (lf 2214846491) (lf 3227925) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 116558433779736) (lf 66524279119897) (lf 66524279119897)) (lf 15906513101) (lf 141302345490653))) (node (node (node (lf 79790579942186610048679940) (lf 16175177901) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 3178833) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021037) (lf 123159530176596) (lf 139100906021037) (lf 139100906021037)) (lf 1761367)) (node (node (lf 29139004497941) (lf 206716306915384) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 3408255) (lf 15906349229) (lf 15906349229)) (lf 141300197744825) (lf 1794139)) (node (node (lf 7969822190145161576596) (lf 141304224751857) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447603) (lf 15301640199) (lf 103916265447603) (lf 103916265447603)) (lf 7896134315035445444742) (lf 9298154428528259072156)) (node (node (lf 14966841503) (lf 3277089) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 119858042454056) (lf 106115288703129) (lf 106115288703129)) (lf 14027448523) (lf 9445746397716005126304))) (node (node (node (lf 1417373) (lf 1648379043718479918) (lf 1417373) (lf 1417373)) (node (lf 31339370061861) (lf 3490139) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356244535) (lf 136354072559706) (lf 35738356244535) (lf 35738356244535)) (lf 999917328870719638)) (node (node (lf 6641530511650192507012) (lf 2072701) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 12214902838) (lf 12819226795) (lf 12819226795)) (lf 5033730115) (lf 122610245066955)) (node (node (lf 120409073885339) (lf 3162371) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 12214255633) (lf 34638307581975) (lf 34638307581975)) (lf 13490495625) (lf 123710025195727)) (node (node (lf 123708011454623) (lf 3260715) (lf 123708011454623) (lf 123708011454623)) (node (lf 1414164371881812010) (lf 131953475846196) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62128917192781) (lf 1630375)))) (node (node (node (node (lf 1597573) (lf 16174882985) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 3244351) (lf 12013887651) (lf 12013887651)) (node (lf 9224218816401005428890) (lf 119859250413626) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14698569923)) (node (node (lf 1187857) (lf 62129856946225) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 3211631) (lf 102815948431523) (lf 102815948431523)) (lf 140200686117047) (lf 66526963769369)) (node (node (lf 6715326495144419672198) (lf 2089087) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607919) (lf 16912523388) (lf 132504104607919) (lf 132504104607919)) (lf 97926681079912863791333380) (lf 68725987057749)) (node (node (lf 10805813403) (lf 3244301) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 16643981329) (lf 66524279136309) (lf 66524279136309)) (lf 6241787981) (lf 9371950412022486253726))) (node (node (node (lf 1613957) (lf 68727060930661) (lf 1613957) (lf 1613957)) (node (lf 125905692565667) (lf 3375433) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311901) (lf 139650862661696) (lf 68723839311901) (lf 68723839311901)) (lf 121510330785941)) (node (node (lf 12013707411) (lf 2056403) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 3539321) (lf 7315234853) (lf 7315234853)) (lf 1581121) (lf 119311307448473)) (node (node (lf 119307280507029) (lf 1153061708313116862) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 12885426183) (lf 12550824099) (lf 12550824099)) (lf 12027628456416746422278) (lf 139103053766813)) (node (node (lf 2080595991) (lf 3227927) (lf 2080595991) (lf 2080595991)) (node (lf 66524279021593) (lf 125354526933016) (lf 66524279021593) (lf 66524279021593)) (lf 8707854109071898132676) (lf 141302345490641))) (node (node (node (lf 7379382255801213173892) (lf 16980484301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100616656707747) (lf 3391829) (lf 100616656707747) (lf 100616656707747)) (node (lf 139101174472885) (lf 138552693194836) (lf 139101174472885) (lf 139101174472885)) (lf 119311441748119)) (node (node (lf 83417800140907063963435012) (lf 16711884985) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 1105925) (lf 3288719399) (lf 3288719399)) (lf 141300197728441) (lf 1558297154291458074)) (node (node (lf 1269787) (lf 141304224686273) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 16643981319) (lf 99517816152213) (lf 99517816152213)) (lf 48933166948361) (lf 53332690034767)) (node (node (lf 53328528793625) (lf 3162407) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280857) (lf 136350717116456) (lf 136901614280857) (lf 136901614280857)) (lf 13893198023) (lf 59930162274341))) (node (node (node (lf 253969) (lf 16175194319) (lf 253969) (lf 253969)) (node (lf 10920724719606218145800) (lf 3342687) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 35738356211759) (lf 131956428636256) (lf 35738356211759) (lf 35738356211759)) (lf 66526426882133)) (node (node (lf 7822230220957885309060) (lf 208915598639164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 13422362629) (lf 16040583343) (lf 16040583343)) (lf 14161584323) (lf 9224371956933029675210)) (node (node (lf 120409073868947) (lf 3227907) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957911) (lf 12885426193) (lf 101717107957911) (lf 101717107957911)) (lf 1486230763086635074) (lf 140202833862871)) (node (node (lf 123708011454617) (lf 3211569) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559987) (lf 102266795671606) (lf 105016045559987) (lf 105016045559987)) (lf 123709085573321) (lf 2040037)))) (node (node (node (node (lf 1335443) (lf 16040960203) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 3408193) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738222026797) (lf 136351925076026) (lf 35738222026797) (lf 35738222026797)) (lf 51133264076869)) (node (node (lf 663569) (lf 1657386792662171696) (lf 663569) (lf 663569)) (node (lf 11745452195) (lf 3441009) (lf 11745452195) (lf 11745452195)) (lf 105015911309471) (lf 136903762043093)) (node (node (lf 1253401) (lf 69826438225983) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 1105937) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 117111747289283) (lf 68725718556749)) (node (node (lf 10805813397) (lf 3162383) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 17046683665) (lf 31339772715033) (lf 31339772715033)) (lf 7315628109) (lf 53332555800609))) (node (node (node (lf 319495) (lf 68727060930605) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3490121) (lf 125906229502117) (lf 125906229502117)) (node (lf 95509714816837451367415836) (lf 123158724870216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311307415701)) (node (node (lf 14161207443) (lf 1040505) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 3391869) (lf 11611234469) (lf 11611234469)) (lf 11806208975238779568176) (lf 136904298930329)) (node (node (lf 101715094462601) (lf 141304359002337) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538930286613) (lf 14227767303) (lf 33538930286613) (lf 33538930286613)) (lf 13490512067) (lf 139103322218701)) (node (node (lf 10805829783) (lf 3473689) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 139648178307096) (lf 136901614297269) (lf 136901614297269)) (lf 6376005711) (lf 141302345474209))) (node (node (node (lf 630801) (lf 139104396091597) (lf 630801) (lf 630801)) (node (lf 12282306727) (lf 3539285) (lf 12282306727) (lf 12282306727)) (node (lf 139100905971869) (lf 125358687682646) (lf 139100905971869) (lf 139100905971869)) (lf 122609976631495)) (node (node (lf 117108257235091) (lf 16980599003) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 1089553) (lf 4228243495) (lf 4228243495)) (lf 7121298999747529801888) (lf 122610379350227)) (node (node (lf 50031738740763) (lf 141303956119745) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 17046683655) (lf 103915996881045) (lf 103915996881045)) (lf 12101460473106039095304) (lf 69825498701903)) (node (node (lf 53330676293661) (lf 3375401) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614182553) (lf 102266661453876) (lf 136901614182553) (lf 136901614182553)) (lf 16040714439) (lf 1603340847750348836))) (node (node (node (lf 647199) (lf 16175194287) (lf 647199) (lf 647199)) (node (lf 12416524455) (lf 3473761) (lf 12416524455) (lf 12416524455)) (node (lf 69823350956063) (lf 131956697071716) (lf 69823350956063) (lf 69823350956063)) (lf 53332287348761)) (node (node (lf 47832447000599) (lf 141304224768221) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416622121) (lf 14362001413) (lf 35737416622121) (lf 35737416622121)) (lf 945866985711370435) (lf 9224371956382669815962)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642841239) (lf 14227767313) (lf 105015642841239) (lf 105015642841239)) (lf 13893214411) (lf 122610245099727)) (node (node (lf 8265006124671624741008) (lf 3473717) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399648939) (lf 117659958689846) (lf 103916399648939) (lf 103916399648939)) (lf 8265082710607389065360) (lf 1974473)))) (node (node (node (node (lf 1089541) (lf 16040681643) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 3522881) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504349) (lf 116561118134336) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456747122708)) (node (node (lf 1712273) (lf 1657386792527724592) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 3539313) (lf 1417261) (lf 1417261)) (lf 140200551833775) (lf 123709622509721)) (node (node (lf 31338296188937) (lf 141304358887647) (lf 31338296188937) (lf 31338296188937)) (node (lf 8855301943827363070096) (lf 11274616839) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 125908377215173) (lf 123709890978005)) (node (node (lf 14832345237) (lf 3293455) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 100065759117336) (lf 35737953542169) (lf 35737953542169)) (lf 14832738507) (lf 12986944728738600452128))) (node (node (node (lf 1368199) (lf 13429788191944442740780) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 3260747) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139101174472891) (lf 138551887888456) (lf 139101174472891) (lf 139101174472891)) (lf 990910679573217428)) (node (node (lf 1220629) (lf 1040439) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 3506557) (lf 12685025453) (lf 12685025453)) (lf 11806208974138999439392) (lf 9150593986187843240088)) (node (node (lf 119307817394325) (lf 141304358969537) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387141674337476628) (lf 14630469639) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 118211393151171) (lf 9298167940976811344076)) (node (node (lf 12819095707) (lf 3244315) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 105564391079976) (lf 101717107875993) (lf 101717107875993)) (lf 6375989319) (lf 141302345375905))) (node (node (node (lf 1679505) (lf 9298240007367613317292) (lf 1679505) (lf 1679505)) (node (lf 12282355879) (lf 3359067) (lf 12282355879) (lf 12282355879)) (node (lf 9298023808194401632412) (lf 139652339056726) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 999917878962176198)) (node (node (lf 99516339658901) (lf 17114816699) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 11275378728) (lf 11879702695) (lf 11879702695)) (lf 9445602264933327044768) (lf 121510733439179)) (node (node (lf 102815008792731) (lf 9482770506747171569856) (lf 102815008792731) (lf 102815008792731)) (node (lf 828761849185206420) (lf 11274616849) (lf 828761849185206420) (lf 828761849185206420)) (lf 14564270279) (lf 52232909938719)) (node (node (lf 87046201075363972919820304) (lf 3506473) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9150449853405433495704) (lf 117659824472116) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 53331750412361) (lf 130307497435301))) (node (node (node (lf 1695889) (lf 1958095) (lf 1695889) (lf 1695889)) (node (lf 11342749833) (lf 3391845) (lf 11342749833) (lf 11342749833)) (node (lf 96114251527134608588390430) (lf 136355548954736) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 53332287332425)) (node (node (lf 118207768879251) (lf 141304224653501) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 15033171973) (lf 62125695672361) (lf 62125695672361)) (lf 46734412128323) (lf 68725987057755)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552530070) (lf 14630469649) (lf 855785096552530070) (lf 855785096552530070)) (lf 13893198019) (lf 140202699612319)) (node (node (lf 2885984291) (lf 3408183) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276699) (lf 131953610063926) (lf 105015911276699) (lf 105015911276699)) (lf 8855446076609772716176) (lf 1646761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15369576617) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3522875) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150620029098) (lf 109963645616186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14698602707)) (node (node (lf 1695903) (lf 17114718383) (lf 1695903) (lf 1695903)) (node (lf 1342097980676988962) (lf 3309933) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 140200686117051) (lf 139654889193596) (lf 140200686117051) (lf 140200686117051)) (lf 66526426865689)) (node (node (lf 118208171532435) (lf 1153060609606779068) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 16107217008) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 55531042054213) (lf 68725718605901)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (node (lf 35737953558581) (lf 15302008932) (lf 35737953558581) (lf 35737953558581)) (lf 5436448843) (lf 9371954918371161194654))) (node (node (node (lf 1122437) (lf 137454792818858) (lf 1122437) (lf 1122437)) (node (lf 99517145063587) (lf 3211591) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221977629) (lf 131954281152576) (lf 35738221977629) (lf 35738221977629)) (lf 119311307530437)) (node (node (lf 1234000593027235859) (lf 17248952557) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 4094042157) (lf 3449251) (lf 4094042157) (lf 4094042157)) (lf 9371810785588751483038) (lf 136904298930389)) (node (node (lf 88520954929301) (lf 1153061709118554334) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550856883) (lf 12214919222) (lf 12550856883) (lf 12550856883)) (lf 8412670172895966150788) (lf 139103053766869)) (node (node (lf 2214846487) (lf 3277077) (lf 2214846487) (lf 2214846487)) (node (lf 35737953443865) (lf 117657945423896) (lf 35737953443865) (lf 35737953443865)) (lf 14832738501) (lf 123710025212065))) (node (node (node (lf 79791760533807327459983364) (lf 16980484325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10846892702916925472774) (lf 3211601) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 139100906021021) (lf 125358553464916) (lf 139100906021021) (lf 139100906021021)) (lf 12617996333166656798742)) (node (node (lf 46731190542357) (lf 17249018073) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 3441023) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197744801) (lf 52233044189211)) (node (node (lf 7969822186296669536392) (lf 141304224751841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973740181) (lf 15301927012) (lf 101716973740181) (lf 101716973740181)) (lf 1646665) (lf 9298167940976408625308)) (node (node (lf 8191210140627843104918) (lf 3391779) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 123156577386536) (lf 136902151184565) (lf 136902151184565)) (lf 14027448519) (lf 9445746397715736690848))) (node (node (node (lf 1679517) (lf 1648386740299874350) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 3539291) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244527) (lf 138553095848026) (lf 35738356244527) (lf 35738356244527)) (lf 1777753)) (node (node (lf 7822122132367603810436) (lf 68726792364093) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 12482723845) (lf 16040452267) (lf 16040452267)) (lf 5033746499) (lf 122610245066907)) (node (node (lf 102815008776339) (lf 3187075) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835849238) (lf 12215001142) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7969930299079227113608) (lf 140202833862875)) (node (node (lf 106113677893785) (lf 3309867) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414164371881811994) (lf 136351522422836) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192777) (lf 16040648871)))) (node (node (node (node (lf 1204359) (lf 16711753897) (lf 1204359) (lf 1204359)) (node (lf 801734203301724323) (lf 3309887) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 9224227823600260169882) (lf 123157785346106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14698569875)) (node (node (lf 139273) (lf 62129856716849) (lf 139273) (lf 139273)) (node (lf 11611234467) (lf 3285391) (lf 11611234467) (lf 11611234467)) (lf 140200686117039) (lf 66526426767385)) (node (node (lf 7895918115861830975622) (lf 8523735135) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751766697) (lf 17046683653) (lf 106114751766697) (lf 106114751766697)) (lf 97926681115943859833552900) (lf 53332555767837)) (node (node (lf 10537361557) (lf 3260685) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 16644186232) (lf 35737953558569) (lf 35737953558569)) (lf 7315529805) (lf 1843297))) (node (node (node (lf 1105927) (lf 62129722662989) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 3408201) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810925) (lf 116561655005256) (lf 68723570810925) (lf 68723570810925)) (lf 117112149942421)) (node (node (lf 14161191059) (lf 2056371) (lf 14161191059) (lf 14161191059)) (node (lf 7315365933) (lf 3187075) (lf 7315365933) (lf 7315365933)) (lf 35738356260913) (lf 136903762026649)) (node (node (lf 88520954929289) (lf 1148555359906676926) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824083) (lf 12886007872) (lf 12550824083) (lf 12550824083)) (lf 12027664485213765386246) (lf 123709890928845)) (node (node (lf 6375596055) (lf 3277079) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719541) (lf 131951596797976) (lf 106115288719541) (lf 106115288719541)) (lf 1695823) (lf 123710025113761))) (node (node (node (lf 7379454313395251101828) (lf 16980484269) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11342766243) (lf 3424597) (lf 11342766243) (lf 11342766243)) (node (lf 139101174472877) (lf 139652204838996) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991)) (node (node (lf 83418980732527781374738436) (lf 140754200232120) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 1089543) (lf 7449485359) (lf 7449485359)) (lf 106115557105825) (lf 12765570287955624935450)) (node (node (lf 50029859676187) (lf 141304224555201) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916265447589) (lf 16644104312) (lf 103916265447589) (lf 103916265447589)) (lf 48933703852041) (lf 69825498701915)) (node (node (lf 53330676293663) (lf 3211559) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 138549740404776) (lf 106115288604825) (lf 106115288604825)) (lf 14966972619) (lf 195720318328900))) (node (node (node (lf 385041) (lf 16175194287) (lf 385041) (lf 385041)) (node (lf 10920724719606218129416) (lf 3375457) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 35738356211743) (lf 136354475212896) (lf 35738356211743) (lf 35738356211743)) (lf 48934106603545)) (node (node (lf 1237015) (lf 1711436585126035516) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 13422862408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13624729795) (lf 9224371956933029675162)) (node (node (lf 837756402579759250) (lf 3260675) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 12886089792) (lf 105015777091751) (lf 105015777091751)) (lf 1486237360156401730) (lf 123710025162911)) (node (node (lf 7084274890716363292816) (lf 3375413) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559979) (lf 105565330604086) (lf 105016045559979) (lf 105016045559979)) (lf 132506252353743) (lf 1876169)))) (node (node (node (node (lf 1597587) (lf 16040960171) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 3440961) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738222026781) (lf 138550948364346) (lf 35738222026781) (lf 35738222026781)) (lf 48933972254741)) (node (node (lf 1187977) (lf 13577312605488510795824) (lf 1187977) (lf 1187977)) (node (lf 12550791339) (lf 3457393) (lf 12550791339) (lf 12550791339)) (lf 140200551866551) (lf 119311441764505)) (node (node (lf 18143619768341) (lf 1720444884026638398) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855234388183685070992) (lf 1187975) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 125907840311491) (lf 68725718556701)) (node (node (lf 12684894365) (lf 3211535) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 17046839422) (lf 66524279136297) (lf 66524279136297)) (lf 100344827939109294114947140) (lf 53332555735073))) (node (node (node (lf 581639) (lf 68726792429645) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 3539273) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187765) (lf 125357748158536) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253)) (node (node (lf 12013756563) (lf 991319) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 3416479) (lf 12684992683) (lf 12684992683)) (lf 11806208975238779568160) (lf 136903761928345)) (node (node (lf 119307280507017) (lf 141304359002305) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339638464533) (lf 14228185172) (lf 31339638464533) (lf 31339638464533)) (lf 118211393167559) (lf 139103322218653)) (node (node (lf 12819112095) (lf 3490073) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 98967321215016) (lf 106115288719529) (lf 106115288719529)) (lf 7449747535) (lf 141302345441489))) (node (node (node (lf 9887797121271134814212) (lf 139104396091565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 3359063) (lf 100617059360931) (lf 100617059360931)) (node (lf 7084401006900703232156) (lf 131955757547606) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 122609976631447)) (node (node (lf 99516339626131) (lf 16980598971) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 1187973) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545776) (lf 122610379350219)) (node (node (lf 50031738707987) (lf 141303419248833) (lf 50031738707987) (lf 50031738707987)) (node (lf 6936804533563976614036) (lf 17046757502) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12101460473106039078920) (lf 69825498701855)) (node (node (lf 53330676293657) (lf 3408169) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084382990303170461848) (lf 105565196386356) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040845519) (lf 15906676933))) (node (node (node (lf 9961593105864873607174) (lf 140203907735759) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11342766217) (lf 3490145) (lf 11342766217) (lf 11342766217)) (node (lf 69823216705591) (lf 136354743648356) (lf 69823216705591) (lf 69823216705591)) (lf 66526426882121)) (node (node (lf 84022336846697872777953286) (lf 141304224768189) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 14362386518) (lf 62125695688745) (lf 62125695688745)) (lf 1613893) (lf 1810525)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 100617327796375) (lf 14228267092) (lf 100617327796375) (lf 100617327796375)) (lf 13758980291) (lf 140202699612375)) (node (node (lf 8265006124671490523280) (lf 3506485) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103916399648923) (lf 119858981978166) (lf 103916399648923) (lf 103916399648923)) (lf 8855378520966094717072) (lf 1974441)))) (node (node (node (node (lf 73733) (lf 137454927315146) (lf 73733) (lf 73733)) (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570860085) (lf 117660629778496) (lf 68723570860085) (lf 68723570860085)) (lf 1531272257522401300)) (node (node (lf 1204243) (lf 16175194349) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 3252619) (lf 3288703019) (lf 3288703019)) (lf 140200551833759) (lf 136903762043081)) (node (node (lf 84628054252200188107210772) (lf 141304358887615) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12282405043) (lf 11275395112) (lf 12282405043) (lf 12282405043)) (lf 125908377247941) (lf 123709890977997)) (node (node (lf 14832607389) (lf 3326223) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023605) (lf 102264782405656) (lf 66524816023605) (lf 66524816023605)) (lf 15906480331) (lf 12986944728738332016672))) (node (node (node (lf 1630343) (lf 16175177957) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3342667) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 139651399532616) (lf 103916399665325) (lf 103916399665325)) (lf 972894631594852500)) (node (node (lf 29138736029715) (lf 712759) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 3539325) (lf 15906250925) (lf 15906250925)) (lf 106115691421873) (lf 9150562459341049888920)) (node (node (lf 119309428007061) (lf 141304358904033) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387139475112755220) (lf 14630838362) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13893165251) (lf 8265136760400524181660)) (node (node (lf 14966579355) (lf 3277083) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 109962437656616) (lf 136901614297257) (lf 136901614297257)) (lf 7449731143) (lf 9445746397716005191888))) (node (node (node (lf 1286277) (lf 1957999) (lf 1286277) (lf 1286277)) (node (lf 6715398561535624495238) (lf 3391835) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9298010295745849426076) (lf 123159932829786) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 999917878962176150)) (node (node (lf 117108525703317) (lf 2056411) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 12080021509) (lf 12819243183) (lf 12819243183)) (lf 9445602263833815416992) (lf 121510733439131)) (node (node (lf 120407194837147) (lf 9482770506746634698944) (lf 120407194837147) (lf 120407194837147)) (node (lf 846776247694688404) (lf 11275477032) (lf 846776247694688404) (lf 846776247694688404)) (lf 13490512009) (lf 69825364451407)) (node (node (lf 106113677910173) (lf 3522857) (lf 106113677910173) (lf 106113677910173)) (node (lf 9150449853405299277976) (lf 119858847760436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192783) (lf 129757741613220))) (node (node (node (lf 1302663) (lf 1958063) (lf 1302663) (lf 1302663)) (node (lf 12416589993) (lf 3424613) (lf 12416589993) (lf 12416589993)) (node (lf 96114251522628260181950494) (lf 138554572243056) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 66526963769429)) (node (node (lf 100615985504407) (lf 141304224522429) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 15033475168) (lf 62126769446957) (lf 62126769446957)) (lf 55530505150531) (lf 53332555816989)) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 828762948696850582) (lf 14630920282) (lf 828762948696850582) (lf 828762948696850582)) (lf 14698537163) (lf 140202699579599)) (node (node (lf 2886000675) (lf 3424567) (lf 2886000675) (lf 2886000675)) (node (lf 105015911211163) (lf 136351656640566) (lf 105015911211163) (lf 105015911211163)) (lf 14430150867) (lf 16712081637))))) (node (node (node (node (node (lf 1204357) (lf 16712081609) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3277117) (lf 11476983971) (lf 11476983971)) (node (lf 9224227824150620029082) (lf 116560715481146) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 14430134467)) (node (node (lf 1695919) (lf 1974385) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3342701) (lf 102816082665643) (lf 102816082665643)) (lf 106115691372719) (lf 66526963769417)) (node (node (lf 118209782145171) (lf 1139548160517701820) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783085) (lf 16643981317) (lf 106114751783085) (lf 106114751783085)) (lf 55531042086981) (lf 68725718605853)) (node (node (lf 6241361941) (lf 3178765) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 16107044881) (lf 31339772813353) (lf 31339772813353)) (lf 5167996997) (lf 9371954918371161129118))) (node (node (node (lf 1220741) (lf 137454927036586) (lf 1220741) (lf 1220741)) (node (lf 125905424130211) (lf 3227975) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723839311925) (lf 136352327729216) (lf 68723839311925) (lf 68723839311925)) (lf 119311307530389)) (node (node (lf 10134659219) (lf 17248952529) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 3473785) (lf 7315267629) (lf 7315267629)) (lf 9371810785588483047582) (lf 123709622493337)) (node (node (lf 84122774184073) (lf 1153061709118554302) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388643) (lf 12482723847) (lf 12282388643) (lf 12282388643)) (lf 8412670172896167501956) (lf 121510733455517)) (node (node (lf 4228128799) (lf 3162391) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023593) (lf 119856968712216) (lf 66524816023593) (lf 66524816023593)) (lf 15906480325) (lf 141302345490649))) (node (node (node (lf 110512261243017) (lf 15906676941) (lf 110512261243017) (lf 110512261243017)) (node (lf 10846928735012546469894) (lf 3342673) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 106115557138605) (lf 131955623329876) (lf 106115557138605) (lf 106115557138605)) (lf 122610110882003)) (node (node (lf 46732801155093) (lf 17249018041) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 3506559) (lf 1433647) (lf 1433647)) (lf 106115557171377) (lf 51133398212635)) (node (node (lf 7969822190145161576584) (lf 141304224751809) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996995749) (lf 16107044871) (lf 103915996995749) (lf 103915996995749)) (lf 48933703852101) (lf 1826911)) (node (node (lf 1318945) (lf 3227941) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 125355600674856) (lf 101716973658265) (lf 101716973658265)) (lf 14966989007) (lf 9445746396616225063072))) (node (node (node (lf 1679533) (lf 1974511) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145828) (lf 3277149) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 35738356244511) (lf 139652607492186) (lf 35738356244511) (lf 35738356244511)) (lf 53332287348821)) (node (node (lf 7822230218758660702340) (lf 208915598770268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 12483338298) (lf 12819226791) (lf 12819226791)) (lf 13356277955) (lf 122610245001371)) (node (node (lf 120407194820755) (lf 3195139) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015777091763) (lf 12482723857) (lf 105015777091763) (lf 105015777091763)) (lf 1663051) (lf 123710025195679)) (node (node (lf 123705863938201) (lf 3457325) (lf 123705863938201) (lf 123705863938201)) (node (lf 1414163272302936090) (lf 138550545711156) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553310987325458780586000) (lf 15973531814)))) (node (node (node (node (lf 1335431) (lf 1117024664285675688) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 125356808634426) (lf 1548349) (lf 1548349)) (lf 8043744303020015894674)) (node (node (lf 270353) (lf 62129722499121) (lf 270353) (lf 270353)) (node (lf 12550774955) (lf 3342703) (lf 12550774955) (lf 12550774955)) (lf 140200686117023) (lf 123709622509781)) (node (node (lf 7896026202252887867526) (lf 8523735103) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607917) (lf 17046741118) (lf 132504104607917) (lf 132504104607917)) (lf 117111478853827) (lf 68725987057741)) (node (node (lf 12684861595) (lf 3293453) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 16912449553) (lf 35737953558553) (lf 35737953558553)) (lf 6241755205) (lf 53332690051153))) (node (node (node (lf 73735) (lf 62129722662957) (lf 73735) (lf 73735)) (node (lf 99517413531813) (lf 3424585) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570810909) (lf 117661166649416) (lf 68723570810909) (lf 68723570810909)) (lf 121510599237829)) (node (node (lf 10403111059) (lf 1728691) (lf 10403111059) (lf 10403111059)) (node (lf 90673421238059478307651620) (lf 3219847) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 35738221944865) (lf 136904298930377)) (node (node (lf 101715631349911) (lf 141304359002361) (lf 101715631349911) (lf 101715631349911)) (node (lf 6863008549520194945170) (lf 13422362631) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12027664488512300269574) (lf 139103322218709)) (node (node (lf 6375858207) (lf 3408153) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974313) (lf 136349643374616) (lf 101717107974313) (lf 101717107974313)) (lf 5436465227) (lf 141302345490593))) (node (node (node (lf 237585) (lf 139104396091621) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 3473749) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472861) (lf 119861129461846) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881943)) (node (node (lf 83418980840616371454885892) (lf 17114833147) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 1106053) (lf 4228243499) (lf 4228243499)) (lf 141300197728433) (lf 1558296054712582170)) (node (node (lf 50029725442067) (lf 141303956250849) (lf 50029725442067) (lf 50029725442067)) (node (lf 103916265447573) (lf 16912449543) (lf 103916265447573) (lf 103916265447573)) (lf 12101460473106039095364) (lf 53332690034719)) (node (node (lf 35736342732825) (lf 3227943) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 139649252048936) (lf 136902151184553) (lf 136902151184553)) (lf 16040714443) (lf 195720318328868))) (node (node (node (lf 647185) (lf 17114734831) (lf 647185) (lf 647185)) (node (lf 11342766245) (lf 3408225) (lf 11342766245) (lf 11342766245)) (node (lf 69823350956087) (lf 138553498501216) (lf 69823350956087) (lf 69823350956087)) (lf 53332287348809)) (node (node (lf 30238247673875) (lf 1711436585126035516) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 14227767301) (lf 1450033) (lf 1450033)) (lf 14161600707) (lf 9224371956933029609626)) (node (node (lf 981871590655615122) (lf 3285391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091735) (lf 13422362641) (lf 105015777091735) (lf 105015777091735)) (lf 113813212455107) (lf 140202833862863)) (node (node (lf 8264866511433774596240) (lf 3391797) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105016045559963) (lf 109963377180726) (lf 105016045559963) (lf 105016045559963)) (lf 132506252353741) (lf 1876137)))) (node (node (node (node (lf 1597603) (lf 16846266539) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3473729) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311931) (lf 139650460008506) (lf 68723839311931) (lf 68723839311931)) (lf 51132995510293)) (node (node (lf 1319057) (lf 13577312605488510795824) (lf 1319057) (lf 1319057)) (node (lf 12550758563) (lf 3482023) (lf 12550758563) (lf 12550758563)) (lf 140200551866543) (lf 123709622509769)) (node (node (lf 48930482233365) (lf 141304358985951) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855301943827497320592) (lf 10200743943) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 125908377182403) (lf 105180088500219139439820828)) (node (node (lf 14832378013) (lf 3244303) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 92369177608216) (lf 66524279136281) (lf 66524279136281)) (lf 14027432139) (lf 12986944728738600517712))) (node (node (node (lf 1122439) (lf 68726792429613) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 3162443) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187757) (lf 131954818023496) (lf 106115557187757) (lf 106115557187757)) (lf 990910679573217476)) (node (node (lf 14161240211) (lf 991287) (lf 14161240211) (lf 14161240211)) (node (lf 15906218155) (lf 3441021) (lf 15906218155) (lf 15906218155)) (lf 11806208975238779502624) (lf 9150593986187843240136)) (node (node (lf 119309428007063) (lf 141304358969585) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661720085) (lf 14362001415) (lf 33538661720085) (lf 33538661720085)) (lf 13893181639) (lf 139103053717709)) (node (node (lf 14966595743) (lf 3522841) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 100066832859176) (lf 106115288719513) (lf 106115288719513)) (lf 5302214727) (lf 123709622460577))) (node (node (node (lf 1286289) (lf 139104127590605) (lf 1286289) (lf 1286289)) (node (lf 11745419427) (lf 3424599) (lf 11745419427) (lf 11745419427)) (node (lf 9298023808194401697964) (lf 136353804124246) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 118211661586583)) (node (node (lf 117108525670547) (lf 2089211) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 10201636888) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595545760) (lf 138003676373211)) (node (node (lf 10404224882845128286226) (lf 9482770506747171700960) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571364) (lf 10200743953) (lf 846777897163571364) (lf 846777897163571364)) (lf 114912455614661) (lf 52232909938767)) (node (node (lf 87045020344130017658339344) (lf 3424553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9150449853405433594024) (lf 109963242962996) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8781650092566125297862) (lf 15906676901))) (node (node (node (lf 1302673) (lf 140203907735727) (lf 1302673) (lf 1302673)) (node (lf 11879653541) (lf 3514795) (lf 11879653541) (lf 11879653541)) (node (lf 69823216705583) (lf 138553766936676) (lf 69823216705583) (lf 69823216705583)) (lf 48934106505241)) (node (node (lf 84023517546408279781031942) (lf 139105067180253) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446959) (lf 14630469637) (lf 62126769446959) (lf 62126769446959)) (lf 46734143692867) (lf 53332555817045)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 14362001425) (lf 105015642742935) (lf 105015642742935)) (lf 14698520779) (lf 122610245099679)) (node (node (lf 1335331) (lf 3522869) (lf 1335331) (lf 1335331)) (node (lf 103916399583387) (lf 123157516910646) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 2040009)))) (node (node (node (node (lf 172037) (lf 137454927315114) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 3178821) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860077) (lf 119859653066816) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456545656852)) (node (node (lf 1543675923) (lf 17248952559) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 3375481) (lf 3020251173) (lf 3020251173)) (lf 7084410014100092207262) (lf 119311441666201)) (node (node (lf 84628054252196339615170568) (lf 141304358756543) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550840499) (lf 12080021511) (lf 12550840499) (lf 12550840499)) (lf 7822338331541218279556) (lf 139103322218715)) (node (node (lf 8117414157133615939732) (lf 3391763) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 105563317338136) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 12986944727638820388896))) (node (node (node (lf 1122313) (lf 16980517101) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 3440973) (lf 30239321546787) (lf 30239321546787)) (node (lf 103916399665309) (lf 117661971955796) (lf 103916399665309) (lf 103916399665309)) (lf 990909030104334484)) (node (node (lf 46730922074131) (lf 2039929) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 3359103) (lf 12684992677) (lf 12684992677)) (lf 141300197744829) (lf 9150593986187843141784)) (node (node (lf 6789122479188201341064) (lf 141304358904001) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674136010772) (lf 15033171975) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14430036163) (lf 9298167940976811344028)) (node (node (lf 12819095703) (lf 3178785) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 116559507521576) (lf 136901614297241) (lf 136901614297241)) (lf 7449862223) (lf 8302034753247350751392))) (node (node (node (lf 1417349) (lf 69826572574799) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 3440987) (lf 1384489) (lf 1384489)) (node (lf 9298023808193998979228) (lf 125358956118106) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 972895731106496662)) (node (node (lf 117110136316053) (lf 2056379) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 12080685108) (lf 16040468655) (lf 16040468655)) (lf 1597507) (lf 138003542139083)) (node (node (lf 102814874558611) (lf 9482770504547611443392) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 12080021521) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027399365) (lf 105785658223678075989245982)) (node (node (lf 106113677910169) (lf 3162411) (lf 106113677910169) (lf 106113677910169)) (node (lf 1531963) (lf 123157382692916) (lf 1531963) (lf 1531963)) (lf 53331750395977) (lf 1958087))) (node (node (node (lf 1433735) (lf 17114718415) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 3457381) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691405495) (lf 139654083887216) (lf 106115691405495) (lf 106115691405495)) (lf 53332287332377)) (node (node (lf 118208171548823) (lf 139104127525053) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 15301640197) (lf 62126769446953) (lf 62126769446953)) (lf 55531042021443) (lf 51133398294605)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (node (lf 855785096552431766) (lf 15033171985) (lf 855785096552431766) (lf 855785096552431766)) (lf 14698504387) (lf 140202699579551)) (node (node (lf 1306066984232058915) (lf 3359035) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 138001528610971) (lf 138550679928886) (lf 138001528610971) (lf 138001528610971)) (lf 14698586323) (lf 16175112361))))))
set_option maxRecDepth 524288 in
private def p2471394 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xc741ab4e738bca2242738c5e5113539be45d8b649cdb22dc5b28383074e2d7404c809504a609fa735c261096539a628187cc9ccf234c3c54e658fc20e02731c6f509ea18fa730c05715aa0d5c1af832301c9397e05d835a9a2f345c4d84e5d8d3a1a4c5b8850516e9396e46a84049cb3073c061811c9caf00144e68967955e259a4cac99500e9395615482a30975394e0e6846d097138de04c8097073a0e2c71b8b6c9ca3030c19d4e4f818e1872726c4110969392e1ce84110671392612983809c8f261c02a4e458d22390e45a8b789c83121426c4e3f891638f61298e129c77031c30d4e398a0a1f324b2cd2b0f99258e4b289629c6f38cc5b24e35955234c430d4e338916136a718c42711d538be063833a9c5b1414715c7cd1a5218626b4c8dd0c0a35a2714c8b109e2383c36d89009c4f08747108e259a3a1f3a711c46912293886063821d073e0cf270fcaad146d116627485990a49115e22c806308ad3876100837106b5386e2ff86ec9c332414481873910a9385e058810a9a6b113c69a4e158c0a17f43a14e13876a0de2708ce110e66215c4804e119ac6240448187351a69383e67285809c1b2494494848f19d5382e2d2851e9c1331a434c8c529c0f381c6198699185d381e34e86af18a138162d285249c07025c04d8b7917021a643e24e019c02215c42c8ccb00d2113c4824e019202240c2268cca9bff0e7c02081229bfb181437986eb0cc602bc395816c99971cac6654dfb8916233c4944df988960d626a9c6951aa537de3b487bc9beb25d453787989be7092c1be4a31952e28c26f8c7690a6a19826eecddd118537be12c837c9bdb14a43f34deb9a3e2a826f4c86919d1379e55b88e69bcb29fc4bc89f30679295e5528a5694ab2b0452a4de3879623326f0c2ff04d9377e41f89009bbb2a846edc975149618726b0c023003e35826ecc31f086a0d5a6ebc3c10622134a4cec363097125ce03a89731339375620e83e49ba717943ce4dd18e921b2a6ccc6051b31373e1c188cc9b4f369c3104dcd94962ad45374dcb9b4628ba6e4c8e11161371e46e88b09b8b14e432f4dc3889624126e0caab04d227764be89dc9b7f2a944eb4dbd83860b9c2524dbb9b6a23aa6dccd2b19f5215642988549b6f122c6a54db5994627c26d9cca3149935f623f8d7c9b1b0c9424a8d8c9b631f446cb89d49b5f1df46ba4dad883a344a6d5c2531a6536a617380889b4f29346d2c79f1b4725dc5384da1876623326cfcd9b142536761e288cc9b372ad44f74d998ec219726cbcab514f5215642a80689af32aa44daca77136927664ec8d790971365629c86609b27146431b4d9192ee2a8a4dccaad1371363e18f8d8d91b6101a6c5c3250876101a6c4cd070aa9361e2b784f29b0b15fc3784d83864a236c1bd84cb080d360622583ad09ad35fe22084069afb0c941bd4d7b93b212cc6bcc979142d35de3b78d7590fe24926b9c51d00d135c618e83b306f535be20b88ea9adb27cc1348d6b92f227626b4c7731acf15f43794d658a2618da6b1c85900d135863858620996b237c65a4d5f876a0dfa6aec86f124d356e29f86629ab32a846abcab51565355634988cc9aa717f432f4d5191b6121465a4d4f91a61bb26a6c7470cb9352e18e83ad06f535261da8d4789160dfa6a2c5fd0d1e350e3b5865c9a831ddc3314d3f8d1e197269ec5ff1a6d34ee43489249a7315fc3794d378e361bb24fbc97d13ed34d622680689a670c741d7837c9a6325ec5284d2f928e2332696c945119934ae30e8d2994fe2a5c5274d27867a34965288d2394ee27d2690ca2d1a3f2ad45254d1d99a227ca68dc8cf12052afe5608abe9a332a8c68bcaa5152534563ba866292df25bc0ac4d138df623aa688caa71185343619483270031273e54e89ce93ff343456e497f92fe27fa687c93512013436010801f0679342e1dc88cc9a1314e46814d0793b628ce4bd8a329a0b21144688902944f2a745134d038bfa1a4432f4cdd99ba27ba4f1c44b09b925be4de896f13c60a12680c31d07660df267fc41d067133f62d2806899f714143e84cf9833a1d042cd85a9104933de49c8cf58d662332679c0d90c7533962cd8ce499e317f4349865c99d7174c6754cef910a174c0444ced852e209a675c2eb011133a649b892499cf16743784ce58b3a2402671c8af07ea1bb2670c87519bf24c44924cdd956a2a8266dc0bb0c35336610787dc99af12643bf892c99ab02ec19e4cd382d61bb2668c97914fd333e4ba8a4b0c3533363ee8803046932ee002821f1975332e39480689993111465c4cc786560cb400c4cc5903e209c161859d00d1330e173820c9983083c1064995932a262602a896992d226224b1c963000932fe2bf8824997b001465dc05512c62ab44c349f9958227e265cc84d109601a265bc57d0ef21baa65ac31f086a101a659c82b1963109c4744caf8a72196a656c505186532ae2bc84f29953001403a8967155e2652653c99500e932960a580bb0171328e4bb8ab6994313a440e4c9f8202197a64ec22506b5326e06f863c99330e745f64c9797da32561d38bb69927199464486370a3632466488c510d0e30ba648c6710cea30ca647cc8d17da0e745e84c8d87160e445ea4c899912322c61f86711885322e33e866b18a132266248c570cce31b2643c027015206340b6807700d1) (ReplayFast.packedGroup 6 0x2de437a809b0132016402b8f0f16da3c4c5b288b5171a1ff44048b8516ba3c547888ab712ee29f446b8869124e22a424a882908b639943e78b61041e39d278ac7a11e0e2e44207842716c20ecc6d0831d0c620d62789c54b117a2de2787cf0f1d2d3c4604d80991e1623c2787c099012e016402b848b09b613641d6845d1e1b21a473c4f0b905221a44544f0992ea2acc4734f078a961e8403d80770e4a1cbc3c1478b8a961e8403d80770f121c6c3c54f0580ee2c5409480a702153c0e55e89f706713c0676a8b649dff0c7c2034efd8fee2dc277ac097012a0e0c1c5839716c22d6434a8ee581be05222a5c54b1dca2e445ca87a10e8e1bd445988bb171a2d9434987f716e23bcc5ac8ef50f4636844668b6107060ee41de87f10fd62db45ae8b89170a0bfc0208cb3043a2af44ee826c9deb2e0434487f11de93bee2138ef98f3223ac77bcd5714dd3bd65c88b81171217943cb8a6f12ea2acc473882b1d613bce04b809502023bb61df81469dcb1e8403d80770e4a1cbc3c3454b8f4217f437a8097012a2c5402d805715aa1dac3ba8741119e3b947798b650a962d6434a81010282034c32f853f1d95152e7798b651712233c3b58b810e8e152c5c6868b1dda2dc47548a7112ee2a8c4618383075238cc5b6454b925e1a4c46683bd0a962d72779c8b7171a152c778c7f916b938ce04c8097126a38ca776c6910bfa026c04a8b1515aa14e46848565020e143c765c0191d7b0c9c4584ea98bca1a1c3cb4a7b864a10122a5c92f0d2623341c18b890ed62e042fe874700ae2b543fb87eb16e22e142f2854b16da36741e88b6116b20874344804114f627bc4ba8a2d0aaa154c27a85290c7a197c05380e294f7233c04c809700b62b5419c833d081e02ec26c863d1246148427488b1002e3af24bcc0bb1dc1152e5b885e5125e233446782ff1dda2a445498a9512ea25dc4bc89ef14f6275c539879b0f2e152c0ea8eca8a970bfc5c28b7104be23341c18ea916b2378c5b0821d067209b4207854b120620a43e94ea989562dc42f2811303aa1a241ea879f1d5229cc481897910522a54738497b92f629d2775c4611dd6224a777c0ed0cbd3bb6497889b113220a442e8e289dd721744934ee981b20d72773c097012a0e0c1c883a916ca2d640808695028d3b9602b805b0ed61dd43a08e9592623a52771c1011aa53b8627a863c9d530d0c4584e65843a1f3a3d0c05b00ae39943d0876b0eea1cf23d0cb950f423aa45c44edf8d422d6276ec6a11bc53b5e5b48b65064a101a754c8b30fe22e323d0cb951cca3aa43d08b8100b6015c39e86050daa1b5c37a8ed516ca1d1c5ba8ed716e21fdc76dc8b317193b6603c8059002e209c458832505313b5e33d8ecd14de25d45258ed71d222e1276bc07900b2211441288b1064a0c9c14c4ed591762e52769c8290f993b4633f8ea09d9f031c19e4ecd8cf629fe2f287968f432e547548b750dea1e843d18ec514fe2e32765c3bf16b127f655289fc94ff23343fb8b710fe22e243fc8b5d0fd62e1453f882911a2240c20783831d963a1610e83391a3a33ea53fc3831d0a2db417f8a7f043a3b2e5b08da11cdd29fe28287d314f629fc4ba897913aa2a44527826d0a9b226c2a686189d0b14141e283d116c22d6410e80c70d063a143e94615867a18543e84ec9812e0254763c101076e051a762c8b317293b0e0808b589d8320fc4814ebf8202051a75cc05715aa040408380e49d53399402d80570e8a1d843a14e6596f23acc02d80571cca1d143b287429ccb01dc03d8ea90f061b545bc8eb91cca3a6c5bc8ebf064e3a5a75fc92f10f23af603c8059124e209c1fc829892f739c44bd8a989ccb399475c88b09d77031c1d98b609beb37d45254ea996f21e847544eb980f601dc02d80570dae1d0c467878a9d6f025c04a83830752051c5ac4eb59c862e32754cea91d35368e6d18aa29d5301ec03b805b00ae3aa43d18789125e1d12754cea911993ace45c8b949d532de45ba86f51d522d641df8e969d533aa45b0866d018e186c528897b13ea22f45b283bd16ba3884758c7eb17093abe3fb87eb0fe22dc45c28b891d5b010410e8de09d470bfc1354ea183aa1e6274fc8cf11613a7604b809500ee2c54086811107620522732cb790dea01ec03b8b1500b6015c36987430f161cf449987a11cca02cc0888ea11d3a025c04a8e991d3e0522732cb75012e0254732866b0cda2e345ac81411bc63a62732cea3012e02547328b5902823aa474c4e6596ea3a8c7328eaf0c3539965ba88af1d4622ac7328ead1d5f031c7548b609ccb249c45e8e6516c93ab6528897b13ea0e0c45a88bd1d522e345b28b610772125419d8b6d08222da2755c0bb018e0d645b04ea9916a22f45c683b316c93a9e03b80571d4b02dc0b74ea3919a3a6a750c077162a02cc0864e9f877e3a6a74ecde31d3722d45c64e9980ae2b5405680e89d2f22f45b24e2991ae01ec03c8059124e240c40f83ed0532082c714881c9d2b026c04c8869107e22a2749c2ff11253a4628286189d1f1bd43e14e8d8eca1f0a745c60d02d93a260e5879c9d0f09643f34e859a521882741c8d30e3e2412740c1d51ba539fe4678931120539f64678931120139ee467890092fb25f450d4e7991b6249a651cca314f939de04c8097117a22e45b28b95091624ec26d4e758766)) (q (ReplayFast.packedGroup 6 0x22c44f78209064e0c841028f0516c209fc78f833c9d3b24c44378f469437110424f41198dba152c74e81191e59275e7a28a1682331b7446886dd0e5e2e0474e8aa31c2a1bd408c83418fe22e2208cc11916da23341dc8e6e82332df43a68b851d96103c7378da1119a2d841c183bf077a2d645ae81d505fe087425d8a1514362a9450e89d713e229e4136834102321e62765c90310523b2c23784691dae2d945b48ea71e970c944584ecb919a0e0c3fb87f916e22d7417f8e71152a2a5c50b88b9117612e45bc8b6503aa3bcc5ac4e9d8dba38542a588f3125e2e547658e9d16f13b2e36e892f1d6529fe3378a7e9d3b2b5458a85fd19e2196c45d8b650a7e041c76546dd95462e1470a854b0136025c02b805b0dea2e443a087c50dba3a745c4882b11ce2adc5528a7d1eae2e3449c89531e6e2e545bc85fd19e23d2c32d4f578a96026c70a809700ae016c3a087c50dba3d5c5bc8ee716da25047624f579c2a015c02d87410a96026c04b8f370f893a764aa894f16da2e341ce8ee71d391b762a5809b1c2a025c02b805b0e821f1436e8f489eab32cc3468ccc9ea7364446146dd8bfa152c04d8e15012e015c02d87410f8a2e445518b850dea1b745c6894f1272254c6788b89172a196c41588e7156e2a9453e8f4b8bfa016402b8ad5162a22ec3e787cd16ca083c27a853f0202041c31e801901c60c9c12c88b107660d5c1bc83f108b51b762a5809b1c2a025c02b805b0e821f145c886f5116622dc32d865d172a2d9429c89410dba04045b88b6d16d22d643468d599ade33366ac88c29547385402b805b199a1d043a18aa31e953d461928f4f91be22c2551caa3172a22cc79e4aa38a9617f432e865b0136025c3e28b910dea24e44a086dd171a2db45b488b71dce35bc5b28ab7020214e45528b5916e22a8c7a6c68d11853d2e2a5809b1c2a025c02b805b199a1d043e28f4996f23cde45a88b9171a24e45ca4ed788c211bc2348ed6999b3d244798ccd171a3cdc70a854b0136025c02b805b116622dc45a8b9516ca2de4799892d0e7a17f432e837311613d266668b8d1e6e152c4598f471729333679b8ccc9e8f233c4924f45952e2a527a1c9450f893d062f2854e999b01e402c8ad500f6016c4688845103e20742c0801709d213c414c8ccd1e7f0c7c4584f379e6e3cf63f58b8c9e77331c14c4f379e6e3b1279ccdeb0c313cde70a805b00ae025c04d854b1e661cf43ef8f2b1c853cd63ef865a9d3b3a745b04f3392661f12797c32311613cae2fe865a9c2b152c02b805b1c2a1e343d88f2b16f2380c3478b8d0e861ec42a58f2e9e632a844614d238c3629465288d2306753cbe4598f2d9e522e52795ce150f62152c02b805b116a2e3435287431d663ca64678f1893c7026404b83c513c53c9e00980170c1d265e4cb8074930f01544c38a37955a28dc2b54e1596fa015c02d873d0e82385434a86ad1d6938562a58e15171a1a4c5bc8eb31e4b233c4978f1990f22492722c84f1cfd38564598b9516b22e042a586f51e4a2e247228665154638545528b7914e21a445b885e50f3e075478c4f2591662e54467854b126234ea70acaa3154a29c43a488bd0f322d940ea8e149c8b391445f86650d7e3bd44614f2391722de26d2c1d51b493c665b68dfb1d5d368e0ea87991b46230a77acef51dce2d9470acb6d1bf724d46fd4a7594ee29d236ec6dd092a2d9402d80571c2a3c643a04f1b8bfa32ba70ac6dd092a2d9470a8f1992721e2a70ac6dd11b6152c58a805b00ae2b543a285ff1162331c1fd8d3892ef284c25a46dd91b6152c02d80571c2a1b744978937127624e44968b6d0e821d142ff8b910a961bd458a805b00b22b5478c8405064a331c18f8b651e262d841c2882910b6109c28b88f1156e25dc4f8833b0176231431e4f19962a2b5440a88b11e26331a78bc9f106751b7670a88db1e2e101c36e8ea711611b7636e88b09e2f3c3c5c64f13915e15fc65f84010de53c3e1928eaf916e2d9270ac8db0a962c5402d805900ae2b5447e8e15115e331c18f83f508be250469c87409c2b23f4757893911b6385275bc297081938565c6805b00ae22c470a8e429d5f23f446d805b00ae1d143a089758bfe22c23d0cb650f1722dc5c6462390d225822a5c6f500ee2c543a387a10a962de43c58f0f17123adc5c68f1916da3c4c5b28eaf07660c7478e8b590c461e8c48f8b811ae219cc78d810d14de03644ba835915663c5a311cf1316ca3abc18e8eb7171a1e2c3d0854b00f601dc6d086a50c461e0c783c8d911613abe7898b651e321e2c783805900ae2d8422f8eaf16d2363419286d91d4e3c8646d88b09d5f3c1c5c88f1916da109c7898b651d6e2e343d08f0f1712152c5bc87470dea35bc5598ab712ea25dc4ea8a6f13e23c845c086a50f4623341c183bf077a2d647578b5c9e43025c04a8f230f2e1e642f281d516e22d643548f209e47025c04a86650ce619bc5ac8b711e430efc0a4880d01762d741cc833a9e3f08745ae4f1d812e02541e586ad1dc93c6e04b80950f2e1e642f281d516e22d6435483cb1dc93c662a58b790f163adc5c68f151d2d3c5e2078f0717221bd44754f159276026404b848b0772136a788c41d11d53ade2a58e429d3b0e441d48eb716ca2d6407c80df1d393c3e3c5854b16f23c3c49b8e9a9e1f3c1c5c8878b0a96) (ReplayFast.packedGroup 6 0xa3c2024993932601d27f6c76b12513fae0e3879e9fd3154c2aa84e10a193f9e388842f11d53f96061842f0675263e02a8a69131d3f8e41487dc9fc31bec6204a95952a2a5c5394fdf917a30fa4b3c967000925a6180805512d227aa510ca9d14413f7614a84049fb702ec19d4fd98876240a7ebc879124d3f56054818d01d13f4e10182389fa31bec4734fcf917a2fc24f7c8df13dd2ace55a8ab311d13f3643c892c9f9722ac32e4fc99b321974304816e9f8f0a5c2024fc58b4615924f7c32d13dd3f0e298865a9f831dd44964fbf8362062c0f74fbd905623a27ddc82b1f693ee61928fa89f6f15ec2794fb5912623a47d9cd5715213ec62068405031e33127d7c8d7103d3eb6414881e9f57237440f4fa984a60de27d3c47507c93e967d288bb117a316a7d2cbf31f4722e46004fa197d63e7e45e8c089f3b22d47cdc8b717e53e6612c83809f2f17fc39289051c363e5637582c3031e339403444a3837e070c67844a18946020c2504f93956e29c438888eb03021e627c8c2ff08d212ca752c3251162101420584931d493e3e2498cea9f1b1ce439b80689f171ccc39a80689f13132c25f83789f0f019403384549f0b070c2524f838cce18627c0c35b06ae06640724f7f891203f41bd4f7d91b2238460b4f7b98ce236c6054a1b8896286a715c67b1c553de669085509b5300ec6d44f7790ee125c4934f75804e00ac31e4f738cf63a427b8c5fd0d2618ea7b7c49d0efe24a27b6cb4d01113dae0df86629ed3063c3784993955a264a7b3cd1d06713d9663186a918613d8e013819910a93d76013802b0c7d3c264968925090a2582544caad15113c1e4bb8a4b1d3526b603a80f513322a344d64f018c3234a43e84ef5892a0e02773cd210c313b2e4978f469d730bfc44d4e5d90561414716c8e71bfb36cc30c4a4d954a2932525c11912ee1bd43f587f10fee2e145c48b7114962e444158dfd17021c6c5ba86691c5937f63f58b850fe22e245258b911056016402d885b0fee2dc408c88dd00f2015c56a8b150dea1e342f287450bfe3b9c42e8da5912234ee7848a9094971fdc5b887eb170a1fc44bb81190a961bd438f872517022dd433785050c32292c55a8a6f1e4a2e245ca87511d99331e4738a7d99461f3a517caa514f925de08c854b00ee2b5458a8b790c0a34ec5c6897711a63ae43508a2f0cc622c46fe8e16945f25dc08c88d316f218142a58ad5162a22c451786f31e0e3bd2517c54b02322de4302897711a634ec5c688b11ec62d942948eb90d3a2dc43508b590cca1c7c5c08099012e01e403b805915aa2c5437a84ed198e3b2c5c485e51e023b9c47f88f9108a3c645c284a91cba13642a78b6d1b4a28ba780c8791da93ae669d8b8d12ee04644698b790c0a152c03c807715aa2c5432e865b1e0224bc49488cd1d720dbc24f88b107f63d746634f0182322de4302854b0cb625dc4698f011ec622c24d8caa513613d8e7828d0d1ebb13b43794eb986de234c1e88e17116125de4bb8d3b171a2de402b805b0d261a643a2497792ee34ec5c681190a9601e403b88dd1d723d747378b951e3221e449d849f12593d8649d88cc9ebb04642a58b790c0a196c56a8b151e0f14fc6634eb9823225dc5bc8b651daa18147834e0392a236724bbcb791a762e3408c86050a961bd44bb878d0e361a647018b750cba3bcc4a98eb916b22db45c8805900ae3d745b083b3063a0d646e4845a9ebb109c063839b1e3f38c478bcab7154a3c5a4bbcb9116f234ec5c681190c0a152c02b8ad500b61bd45c087450d2633c432d8ef3020e3d744bb8b9511b23d84071863d09ce3c7a7b0c11911b22de47afc6050db925de5c886931de62d645c08b6d03aa242c5b6860500f201dc56a8b150a7e343400c88b104b223845b484a51ade105c234837915660e0c55a89769ebb1a4c7798b590a520ee4466895117121fdc7ae868916e13d763fb87eb0ff22dc45c28b5d0bca20ac02088e71eb7154c55b8f59954a28ba69dcb791a763b1278dc6911e353cee5c0871b16e93b9e458881d103e15fc1058f3a9d970464469860500f2016456a8b150a7e22c4663883f10ce207c10582989a773b2c5c48e951dce046446c8ecb1712152c49e8d3a9dcf3b2c5c488690a9604647658b8911b22e445c0805700b61d147738aa1156a2acc37a892d124a24fc5b68d6f16d212547574ee7916e2d94437892d09162db477388c30cca1a1c78d8b709eaf04045b24ecb9d8a046446e8ecb0e4a1c6c44388bf0a9621e478c892d12c23cb62458eae9d973b2c7574ef580ee015c05ac0b502d93b2e08c8ef511a618142a58ecb0202198c29f8f1f9162343656a8b151a193c1603b8057064a0ca40b64ecb82323bd4469871f1d9622fc302854b00ee2b5458a86c10a7222c46fec6050cc6041c4698325064e37f42bf80189deb3b2c08c854b00ae016c3a287b111ba3c647624e359c6a230a76bc0150a7e042c3314ecb9d5e152c08c86050cba041c32d8ad5162a14fc00c83271b8d385642e88909547141431049ef815e101a36ec31d116104662a5809b012e015c02d8e1502321cf43a18f331e86081676d8b94823304645c68e430dba152c70a8aa3170a1cbc5c08119171a22cc5ca88cf0132025456a8b1500b617f477a865b0cba3c6c29f8b710a421a1c31e88c30176029c5508019156a))) (q (q (ReplayFast.packedGroup 6 0x2e5a836c1bd02dd41ae1d5804104d941a663886fb18cd419e0db81eea0cb14743ee506385ca0ba4106506184ae1f9a82fc2971fe2207a82ec0870b9a416e4138b21053141662e885cd09e5415e030805d0e823d7282ac07d01021e0a829c03d0072197a828c5c70bf1413e0ea879aa09b11a423a8beca09706f40b6504991762faa643c00b11ba2cf464350478f0217543c381c10fbe197a822c029004e0d6a3c2c32111611e063c280850f01410e040807d0f11410644f88a5103940fe30088b0a07b0704086503ba07640f4343868d175140f6619868b174140ee6368baf0d1230e281cc50f0ac93b5e8108ed6a06f0704088503586b20d7c1908236809b02540265033a0662edc1c78b96a0670e941c68b9a990f17fc28b857f0c7e207459086f1108e321a818c00700120cba811d011204620ac63486fb18bd40be5fc8b4517a140868108c510cf22ea2816c01704161604413502ba0521d0431b50298c7a066c31b50278646180c4584b3d8a961c8c59e5025820e0dea811d01111d210745ef86fb17b94086338868b1749407e54686711569407651c86fb1519406e274851316992ce600983231671404678888e710562f827e9c7e70ab6203a76bcc6d18ae19cc5d74e11883a20ac5a28d8b9b6a23a26bfc32f007200ec1bf4b558052009c1af4b51807a00ec3f34b4d903a2c8442d4b4997fa29dc10383789633080c58c4b45843a33fa5a0c81d1642216c2d385a90c812cf636a8727164201a259cc0d9166b0d6c1ac82bf046d2cc62908636965b0e6410e83389653118c1c684b2964b15fc2794b21903a0adc4134b1d83aa0e9425d4b19856608d258ac21b0f9d2c2e4a68e1095f3181c76b4019960a006255acaf515692abe5788aae955b2ba45564a9d95c62a7254bcb0b152d2a3657e8a8c94ef2c2453b4a69961e29a2531caed14c5297656f8a5c94b72b5c52d4a419602290251fcadb147d28ee5738a3a94732be451c4b1391aa35fa567c47f1b15022656a8088943b2b5450e4a0f95a6283a01bc025006d00b6566802c940b006c5024acb80523f4a560c2d920210136012804c80930094024404b804a012a022c08d0089010e0468042808b00bc0224043805e010a044cacf011100460088088801f003c044400d801a022200ccb4900312ad659c8018955f2cd400c4aad965a006254ecb2500312a5e5a88018951b2d0400c4a77969a0062534cb550031298e598801894bb2c8400c4a5b96320062520cb45003128fe58e801894772ca400c4a39967a006250ecb150031283e589801880ff01fc00c407d80fa006201ec03d003100ee01d8018806f00dc00c402d805a0062502cacb003102060408018807300e400c4055941e0152002ca0f000901d65348074931b2a344c64971951a25c24b6ca8d12d928065468a3a92d72a744b549c7953a271a4d5ca9d1355268e54e89a2930b2a744c249e7955e28e24f0caaf13c1277e55689de93972ab44e549a7955a269a0ffcab503fd029655a80a4938b2ad452e49b7956a28024cfcac114b5266e50e8a04933328744db499194ee298a157ca97055d170652085c08b2b28fc2ca42af93ce0aba0ffc9c503fd02964cf80a480eb266c03a498d933201d202ac99100a9262e4c5805492e3263402a400592e200124b6c96d000925ae4b5800499db237c6764fb191be3ec2663c82b198d3b5e0088ed69c1b00f47064c93917e324a80cc8df103d3c4e46e8f129cb30e6c72c4e1d864e3872714c92f1c51360e24a8d829f1f00f47c74f99864e3e627bfc3b71efd35fe18f8d7ea02f235c78c4e37870638da6c5c8d51b1533be01e8cee860b0244182430381220c0a0ebc08f03ad076e04781da83b3023c0ec40cd803e0332067c01f019d0c0604883008447008411142218042088207bc03101ed03d601880f4848b00cc12242438066090a123c033048d092601982488a5f00d4297452d806a14b2295c0350a55142e011850a8a13008c284450d804614322f3c0930bcd33864678ce0996f237465b4045803a0112021c01d008517a604985e88197007c0654ce3915a338a80ac8d711613f4e1598fd29fb3251c7ec5013878a3762808c0992021278e4a389e29de71a847794fd591ae37a2705c02b1c1538160158e049c2f00e470b45f9813617e22a1c03d0a85148e0158522809b00dc0264cd791b6335a2fdc09b0bf517ce04d85f28bef026c2fb45f5813617d2071c02701c5039e01380e681cb009c07240e9804e03a218ac09906290c4e04c83128633026418c431b81320c6a0f6c09703d907ce04b81f2809300dc02441f5812e07d2025c037009507be04b81ee99d700f4675410b8072042a086c0390219043e01c810e84bb00ec12e41118072044228fc02b0a3d03ae01380ea862f026418b423b805208ea0f8c09703e132fe46e8cbe8a4b00ac292452180561482293c02b0a4d08e60148238846f00a411b4235805208d27dfc0971f7d3df60138fd49ef73df47bd445980561162808c2b1062d403e0ea839b096940360ce87452017019c22f50098afa1baa803c57d104940162a087e6a00715f440e4fd991aa3f62800c8b9187d3ffe2be887b10393ff62be85d69ff7011c0a44aa590321bc24f8caa513e13fe60c584d69fef22ec5f84ab395662a827fac191080d3fce0de84069fe3210442180689fdf) (ReplayFast.packedGroup 6 0x3e5c2268f8aa3f700a401590fca3f3025c04d87c49c032bd45bc8e01189d3e5e4688f969c03234c700430584da09a41658304a3ef015452346ff8da21b240aa81510dfe32f28fac507105a44028f9c6ff0c3147c61d08399184d47be20890d4a3db41fc62f51eb9052241a8a8c6a30e3617fc8a84caf8d2e32ba8cdc711084223aa8bfc32722fd435e2f2868921d6435c3ce8711233514362868a21131547a65388f9321ae391a20fc41f23cf20cc47451e58f2e478e77b88e6a3c30b3416a826aa3bf0a4c17651dd874a075425c51db8c6e476627491d78b32148258acb15131145be234916ea3ab3bdc3cf51d3a2c23c428e8c82f239f26144c551cd92fa29e28e5c5dd0bc607342328994a393178c2c88890a257083c89551c783a6061c3cc51c58bfa1a4431b51c3931628847f451c18d2a18ea8dfc5ff0e4a18ea8dec8d122f126364c681d8a37720c444851b98fba200428f51b79b6a3c428dac39f1c5d46ce2fe85ff20f946c628d863ca35f1bec8d6cf1123573bdc3cb51a9812641ca41cca85107145061cd9140a34f05140a3819303e1469602091a49ddb04043508eeca34b44142a984f70a5d468e19483271559468634e8caea33f267c536519d88d242fe20890bea337072c4ca51999ee245f48a95187a30e1baa8cbc7dd1632209227dd14b09f5465630683291161464e2f29104a31b1bf48c6519188d2463e208900ea31b0544365518b808215428c4c1bd0171461e0de86f0a30b075c4c6c98d1385460e3ce858b0f31460612d87e6a2ff09541bc517d831a02a4071517b936e284a854c035005e42a45975179908a241a8bbc2110679394620d8e508543107c47482a107c542de43090b6a2eb11a48b845f38b2e17ca8b9c605227545c620b916f83aa12d28b6cb61001a00440078a5c9fc31c2c7f0516b859e0a1238bc71712e2299a8b4c011001a459e0078a3ea2cb02840665163801e29da8abcbfd22ae2eba8b0cabb22bf29d43cc50d78e1e435a8aec1fb053e0a128acc69522b1456e65188e8a2b304041bd8d5306fe0c9c194863709ce00ea8abc7470ea2438c62b5155820205128a9c8dd1c35454628d8636a29f084465e514d8a2e18da8a5c0c10c3513ee4c984fb194d45260628122a28f1bd42078904a28b07545cc44fb9c8e13ec4b340a3814603da3cac9f5136a34c44f98a31018e19fc02085051d2237fc3ca855492d7264c653899712d6391c87d84faa287081c14c4d4d81da35328a0c411222944fe6158463180144f6193832914d144ee0808dc4a273181489b82590cc61dcc8844dc58d3e371289bc2590a82442289ac5050c3944ce046809104d944c61408faaa25f0b3416a8266a25b264c6538e4721f6141c31044fb89f61862895c4f50fb944a65378ecca24f2d945ac8ef316f142d65718ad715da1ad485a51258cce186a891c5050fa5447e46989031202447c22686f513ea332c69880070012002c57a8ae30772233433286a10d3a2b5c53180c7154544863508ad6a23f234c4818901081e1134525833b1996031c88ecaf515ae43fe1e890fea23721145805119908a240288bc89311220bd48395115818e403c889cd9f067544461468faaa147234c851510f8822073425a510d8836442e064833aa2130044006803aa20f21243ee510580821552881c82d0bc62242880c21d0fa53e56469890512023e5437650a3a1221ca439590a29f2f32e44814f6991a61c94480884511a61c944828901058617fc7ae8f971ed206640348ce50de202a48254f69858617fc3928f5d11a618ec31f86a90b4e148403484e91ed143fe35088cca1fb21143ee49878b5e261a87dc70d0e12262287cc3a1083143de51889b2a1eb293430c50f3818e349c87450f18e12435a877cecd175943b63f58c22a1d717943448796a1d319fc71d50e782023422872cd971b361f444bc833ca1c717f434a90e18202197286fc1cb1326287a86ec6950c6d436e1078e4aa1b31be486bc5df0f2d435617f84b2a1a722b4868c3b7219f04041bd44198832433610c8338a19709b413581f90491432617f8b1c9c1f23444228e0f1f1a2402654c1a31951431e60c83b917dd383e42c88d112060afc15a87dd103e209428b85cf1c1d43166e68618a187067439e50c1a182310c3348c32a183199c3378c2ca17f0bfc1cc84b29377268c4dd50bd917a2fea85dc2ff1ce142e6300851709e542de17a889888ef11e423b8994a16b23341dc83bf173d42ce35690b1877e2332857c155197942b6356909aa1572c3c5ca90a5185542a62f28552a14f024c047879ca14b234484887390e6e428e65c90a19a6a240a84fcc6918a61d2462f4b7d96fa0044006800f147142762858a37946e287a84dc3d11199426645c8bdaa12f4004626509598f2424e45c8c52a12323444808905089e32e2847c23d04d542364148900a117075c4b889c29403075c2b58a011385422638485070c31421e5ee874917b5421637b861a93cf279c2b55083a1060e9c1ce8bb4a1072eec1d08bd4a10342041ca83a117a142065da838b176d41fe2088b2ca0fb41f483f8c5d0eb2314283fc74d0ea2313a83ecc7118b61d2463348238512208a83dcc6d0df6318a83cc77d0efe004283bc463082e12ca83ac2971f6141ce2f185dd132941c6070844906b141be8378bb707562e6a837c397072a)) (q (ReplayFast.packedGroup 6 0x2c0428292d30016002400392af003220ac3fc8a3f1ecf08747b39100a5774b4c88d929515e2002c00480070cca1a74350869915da296c57e80c70e164b7495d52ed949a186a971c9270efe1df42468088a5bb14143108a5313ee0cf410e92c4a5a74b741c1911b25a62b5c96f8ae3070e4b1296fc027004a455296ed11b0016002400386a125b74b4c52d511b8fd62c0488d929f8fe22c128f1c7c3118a1efa88dc009000e002c96e8a5d23c64b7c57892e314b6031c88d8a9725b620ac94f92eb9b160cea974cab711d14b9e6689100a53f2bd4003800b0012446c54b92dd14ba107494f8a3aa5cb1ff49578b00a5c72bd497183bf25154b8e8f18af519ee4a9296ed2dd15e94b8617f8b28a5bf22bc3528f74a5b72bd496d8adf25bb0c7494552db8706478c013802525a62b5c359814903d64b66574839925894b4e1cf92c58ff22b6a88dd1e315ea22b4457800b0012001c4a292c51eba24044828af11052103c96988cd0cca1acc3578a5b15da22f454e831d14ba031c88d839f15b6200c58092d78a0a259288dd2770a0a446a969c8ad23c62514962890515ea4b4c94552d5843a0bfc9338a1509654b4e1a1805f00ba0c941dc8454a5a322ec58752c58016002400392c5259f1fdc53152c5a59e1bd457a91e30e5e2bc43348945000e002c00492c5160214143fc8a3f1e0318645278cd1115a1f347808829043a240c1a18adea59f2bd48f1872f15e2001c00580090dea25140308029119a1acc3578a5b15da4b0c46686650a0a18645278a311ad633440058009000e22f454e87f90fe20c7451f801914ba0104882839f043a4404447826ca59b05240a281b303e1478e57a91e325494b2e33392c983aa37d471d52c7953a0c7456f52c58016018401487c9223646e2961cb01108a46e2960c505257f087478051e395ea4a7c00380090016478c54b892f115a3f5c57a80070012002c8f18a971e4a070c95f808909364a2a95fc923115a002482e52bd8fee150a95cc87f01114a7677b88f0a3c72bd457e929d0dea017403088e3115e1d147ba86a923c54a7e192928aa3c72bb43f58b010016002400388c50fe20064415929f23c629fa94fc8ad0e8e1d4478c8b0ea53b2bf457a88af001600240038f5d15e24a7c54b929d25724aee3f58b00a5730024003800b063a29743858667256628fc10e87f715da4ade2828f00a56b20ac00c52b38e16002c00480071012203400c8e5d15d94ac656d880d14c54abe0058009000e20244038a3f1d0a2bb2956c50709fe32f2955c82910561f7458052a991020222953c8b915e94a7e57a929f254b22e458752a38b9a1bc2950c027004a077c07e813ea53f22bc7ae88ad00be01744978901120a4a7418e832508aa37ec1dc848b1a16249c44e85d5253e4a8407e813101120b7c26d52a1804e00941bf813f05d2077c044529f8772017c02e8007207a419c35c837f09b620341748314a53b2bd4945c8bd15c540de94c805d001600240039031068640dc9458a5aa53706ec24f52998012001c225843b065d4a5e4408926a52b22bc3498f74a51724bc8188ae715c6002c004800716aa2334207844b15d2118c1c7928b117a2ad43b58afd03aa1d1c0058009000e1dd4349869d0fe228e45788aed00321bdc87591cda39a12d2945cae320622d54225892f115e233c0058009000e3b2c49482eb093e06fc45e8ab50fbe198a81bc92f119a233c0138025000e33dc94586a1206e4a4e09f9291836e07c2947c8bd15e94a360f8813ea5173b2c49482eb093e06fc0da813ea5131a3c8ff52879092211c034528587964a0e06f8358a5031144229806899fb240c480845108a633f293fc443088a3e3403485a712013da67b48725120a240422184450b4e01a293ec461080d49ee37b90e8a4f3058c37852778cda031c93aca510c3949ce3368e3aa4e3101c15a840ca4df18f4626526d85fe2262935c21d24cd2c562f38b15148949a621581cf0975499e51787cea4471cbc48089050586488c03485a30f7a1f1c2649265836e07b2911c1950332488a931c3b307623b5a930c8db092a1012284c5870a11497e5c0800f001a2a3292ed2471977085c65d525b885a20dc474525987660de2925c0351312492a92bc41d0e02348a692cd250c3537661e18dd8a4ab1df4929c8831259494649d90fea49f25047f6524d8372042a925c5bb249306bc6535247817a0cea6b9c63b0c7a06746b952458fae1f642d5505b915a416a921c00f002200e2920c1eb029148fe013802b0c8137de2f68df6a47b1a3433b8c56a4771a946855239812602342aa8b6ea46f07ac1db8148a46b029c071523399ba0cea918c953215948be415889aa45b254c685522b9056224241cc98f107148a6558899f0d91266e4cd8abca44f0bdc259522583d61f02717c39b1c5d488e4a2872f0c821f1c3e085c70b3e157c2fa52219ee218f4396921f8ab248762738520a43717fc38d863aa1ef43dc8825219903a485e27692158b96150a8fed0910e6a47f2909c76d0ed24422908c0bb0c39483e7a28890a41b00bc0198b43043a09a2905c093012222626b1c097013625dc3e1485790ae358a904d133043a2e0a903c1a503b5480e0c987c6a3f3480c8fc5205804e00ac578872f0c81480e04b809b0a961f1a900c72f23ff17f431d4ec783d61a6c76351fda122) (ReplayFast.packedGroup 6 0x6408d8a77159a006c574928d077628fc17f91ef21f2226c232846723514a3678088ad00ba009c012928d027e4a44496528d9e02001c005800926162a7402e8027004a12741b9928ca5ff22bc7ae8af11e022bf4981931b1542366c0058009000e046c53b930b153a0c7452e832515ce369c1d180c70676104498a8aac9e03002c004800726162a7418e83251b4e22b402f805d25fe3c04482931508a94bfe003800b00124c2c54e92ff15ae002c0048007023629dc45988b5161e2ad4080876b26193c066d389331e022c3a98dc00b0012001c08d931b14ed4bfe98f8af100160024003811b14ee4c2c54e831d14ba0e8c97f80c7118637ae6f5931ca63f369c457802b004e1cbc31f531d8dea186a0c0c4b9030212ca98cc9331e8d4c36457930ca61f4c0c6d388af0056009c0058009000e3dd431f87250dea28e43cf879703aa1d2498744ad80160024003912100322b4c566801b05fa12b48859072a60f0fcc14c52fb926a240a6d3c00b0012001c08d8a77152e369c51d832516a9369e0058009000e046c53b88af25f62bf498c8da7156e364446188b30cca4bfc45b88b5161e2b5c54e8ab50ed643826d3d30711d210746d38adea6330024005800726164c6297dd30700160024003811b14ee4c0c97d88e7156e364498dc8c3116e4c669898a9ca62f1d2453f5315863a002c0048007023629dc45688b3116a2c3c55a89351bf640c43bf877d2552249a97fc00b0012001c08d8a77115e00ac01386650d0a4bfa989c009000e002c18e8a5d023629dc1d08adb07462b5c9638aad070622cc45a8b0f156a40c4129810106fd4c46127848706fd4c3e56b869515694c3634d865ca617002c004800702364c2645b8a76a60f002c004800722420064955c02b00524aaa982ca9d08d20c9451d52c780160024003811b14ee0e741c892c6a607002c0048007023629dc457802b004e199433e92fea60315f404452ff8c7a2aba97ec295103d4bee45792f98016002400386f50e163d745575121a242002c0048007023629dc45688b3116e22d45878a9d156a24f4498893f063a21bc3f98afd152e2ba452e8aed073a1a1c97c892d0eea40746668e30a5f3001c0058009023629dc45a8ab5116e2a744598b0f115e247c24d849d06e6198c2a08088a243002c0048007023629dc890929991662c3a890cda7115a4be48909299000e002c004811b14ee22b443a89250efa446a97cc8ad1ab940c6242848b20614b0e0e181bd08114a660448f77093640c294ac76f19c147563b88088a243126424e9030a23f22d453b511b916a2bd281bd2df15693c060058009000e046c706c8b314ed369e0058009000e046c53b831d16ab22dc571434390ee21d4044411b8fe2046c56f834316aa103c18e911b252a2bc445688af15aa002c00480070032369c556844b152e3b4c57e870b11d62aec53a8f01161e494449d88cd0d3a2bb476687471c1a24a4331848f1c2d3c0608d8adf063a2592769c6991d83254c6ce4da782362b7c18e8ae306862d5418f805d00be12ac22d903725a10d0e463811b15be0c74571831f15ce0f14574800b0012001c1e48a3f0796296c1a1838322364a5457888ad0fe200643f587f716022bb434185051b4e2a5c48286f51e01369e20b82ff20ee284c3f58d571f7a2c022a6c93925a1046e88d800b0012001c8ea8a970236251c4a2854d15ae1a844638d4d80ba009c0128149028a294607f81f092cb22ec571454d800e002400592cf0a9a001c004800b23aa2a5c88d929515e2018401485052585153600380090016475454b911b252a018401492c3023623142a64795843a1e5419e454da2364a5457880070012002c8ea8a970236251457e867f018e251c57481d5128600641cd87f715da17946d386f5115a153454089f50676103c76989068a9b22bc4da8a75023a35343ce411b800e002400591d5152e446c94a806100524b0c3fb8aed000e002400591d5152e446c94a8af10c8622b4282854d223a031c3418a5107060e7c4668adb0d32202457e801902361bd4480882912c9046e2f286830c42293c68f8a3114de155408d879e94a31fdc576911b252a2bc4321854d223a1a0c0638505000e002400591d5152e22b456a805d00c24be467d821d15b60f3c46686990f9a20a448089030e7a4a641b0911e8a9b446c94a8af1000e002400591d5152e22b45748a510a9a2c14972840f1d81294688d838307364484466454d8fee2bb488d929515e2141400380090016475454b88ad0a9a4b7452d80c70d064be43e688291202240c37a840f14a2188297cc8ad15022a0c69889f70676451c31052f78dea241296ec6a125a70f4c466454d95d21fdc576911b252a2bc428280070012002c8ea8a97115a28fc10e82ff25762a045418d971a6227744fb8a9104da0ce4207890512061bd4414854ca577087467d52af85fe099a8eac00b0012001c96792bb25a6446c94a8af100ba009c012800b0012001c3f58b01255e231c97a8afd0e1619ec96e80c715ae05240a281c7036607c44a88019105617948ea88e6a5eb002c004800712a6253c574801925e720ac6588ab725e31fe4977d26b147d4abe88d929515e21fac580850525764b4c321800b0012001c46692af084e2ab488e83cf018e1a0c51f92dd043a23946f287d2a55f446c94a8af10fd6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c23084631476236c20292b912593f262a68ad7000e002c004928b156a4ccc4b28b0f0ed6017c02e8331159a3d0c22f8a970d362ba4571838502363f2c7e4933108c2118c99653338d36009c01281e101fe0502998c4270d36009c012800b0012001c0a08d451b32071c5788a39096a1c04997ca131aae38c27a1cae31e864b42996c40714754cae17584a69e87153456b8007001600249458ab50ed63d0c5aacb5514ed4c3e5668ae915c6046c02e800b0012001c23084631252249c51d876f0ee21d949875329852a125c2064f438d6624e446780611e8e24a417587f111061fdc04485f503c23d0a993c8d111614c9621384b2a29f08648a7510b884a442a991c8d5120d39361c284631c994ae617292b8a64306cc088454d95c6002c00480070a9a4c2288ac1f919792b5614a840c8a9b2b8c5668ae9070a002c00480070a9a2bf456a8a97263e4454557531f884e4c76063870b0cfe348a88ad11515c540c657e800b0012001c818901ca22b3c7c9474ad58a9a2bf40898ae3159a2ba41c28ad500ba002c0048061000e4a2c55a8f1f15e24c744b28b0f125e233c88a9141081e28ec482873d0c0a1dd44928929093233ac0858662a63b2b345748ae3023601740058009000e1184231846f14762c3c46a892f124e24a43ba877d0efe4c3e836808905ca103278fc69325191536571928f0d324a345788f1f0dea031c0898ae3159a2ba41c28331263a0cec9878b010a9a233440183d4a63b002c0048007081e109c2088a971476251498dc8d512094c3e34c928d15e2031c0898331159a2ba40058009000e27c455b931b152e4c3c4a78cb300314c6e4fa8d3102262b344a288cd07aa2034576930b8d0644d278fcacd15d2001c004800b26162a5c2138ae3070a031c78f5315956e38c2989c82b11e12a8e3418aa2a61f2b34198930d919a1fe41ea530b8d32044c5718acd15d20e14198800b0012001c4a29205119a031c1ea8803101a2c0457685050d0618845278a5319a227dc3e6833b1052103c208890311aa28ea566cae3159a4b423cac0c70f294c0e02e802b004e018431e923f0bfe1d02920c6b32481479e12e87e6885b10b48f3458b8a06162c2a752ff879a447297cc02b004e4b8e39292c78bfe18fa503c971140d4a362fe8f74a4830f4488e5205801600240038aaf0d4a48128e5c71311cd447601380252481443e3599240a063002c00480070e164be42ff8aae959b2b8c8878acd091a123c044877d251d2b36003800900164b1c887903115c62b349845057852a0222566c0070012002c54b874700be017449d8acd1cf2249c52e8ae708ba22ac46c91cb20ae1dac9475057800e002c0048a39159a297454b8afd20ae4074578911d1fc62b5c1e884d7038e474a8e5d28d23962bf2963cae32062443c9478935119e4b8a887d031221e2b8a959c8d90dd94a361c5838916122b5c1e88cf6a3d722ac49251cb87060e2c1c4838716122b5c56d88cd215a200c3328af125662c02887d10f2243235c492511d8cce19fc88e510f8012001c005893b261140c6571800b0012001c78088d720624c22839c771125140c6247893b12521dfc9474fe3818e495a566c11b004e00a45664f0191024ae26d3d04515bd2b361e2835a895b10d420243678016002400386f50dd6407208dc00b0012001c8908019005600a47808afd26064c6c5538f4506ce3f8c56d811b16021f7440288291ce62bb208dc00b0012001c08d8a771e022bf4981931b1542366c9858a9d064a2b9c18e8a5d1b4e2ba47258411258e0d9c555897d154e3d148908019115e2b3400d821f221e0bdc81888910bca298c83984b508ce12b48d48aaf1ca23dd43558ad6a0e72b4c566801b03a6073483950318012001c005930b153a0c7452e811b14ee3c0457e930326362a846cd832515ce369c5748e4b043e443c890801920621bd45548a751a3e1f2c447930f0c322bc2887c009000e002c9858a9d063a29741928ae71b4e2ba420892c706ce3c0457e930326362aac4be8aa71e8a448400c8ad3159a006c25d88990966074c8e54fe39b4e2ba41b38f0115fa4c0c98d8aa71e8a2a846cd800b0012001c9858a9d063a29741928ae722420064015802905fe41fc4498fe31601369e0058009000e4c2c54e93151b4d0b7e16f831486cf001c005800926162a74989885d20621bd47808afd26064c6c555897d000e002c004930b153a0c94573831d14ba369c08d8a77115a22cc98a8b0f15d210441b38a5b201e368c230910e86cf001c0058009023629dc45a8ab511662c3c9858a9d1b4e4c5481886f51e022bf4981931b155229d48908019115a22bc080913b251a2bb41b38ea9221f1d1c4965031800e002c004930b153a369c08d8a7725fe2b5c45988b526264c545878ab5221e040442e9030a21f3c0457e930326362a846cd8007001600249858a9d064a2b9c18e8a5d115e3d74578910d155625f45538f451b4e448400c88ad159a017c02e801b15d2115448388291122224c17b82fd235243e6233910ea0633c0457e930326362a846cd8007001600249858a9d064a2b9c18e8a5d115e3d74578910d25fe2b5c6d388ad00be0174818845523d643e2818cda7115a24d48188926a1f33c0457e930326362aac4be8aa71e8a2a846cd8007001600249858a9d064a2b9c18e8a5d2242) (ReplayFast.packedGroup 6 0x2c004800715422aac6ab897d201e237496d8a3b080a0a54044857d0ee60d9c71852db80ba001c1ef84691ade05b458786f50eea386a950d2a10d2a446a098c54d0236017409881f1036a0dea950c54d25be446a18bc00b0012001c1c18317155e4a8453b8da714ba4b6c1ce8ae8a5b7002c0048007062e2abc9508a770706369c9ae52a18706002c00480071b4e297481192daa16b153468589472605408e2a6805d004e009485986ad0292051491f81b30f664c0c4a381f0862f408c55b8a2f062e2c249b092a1216a4b12950c38325b22bd42a692a1254b122c95252d9a5b215329b0c009000e002c1c183171612369c96d8a5ca0470e0c0058009000e0c5c5848da714ba4b6c8118b0f062e2c241c1934b8a9a002c004800711722ad496cc6a125bd4a86004800700160e0c6d38a5d0a9a0174013802515d20e6456d93632541408e004800700160e0c18b8b091b4e297481192d8a543017c012802904fe20249a5502387060c5c5848da70a9a475408d800b0012001c245893b06f24d8492092a104b63c040448e79124e24ac3f8877915ce233c00c9023152d4d862a6838309160024003800b1b4e297452d839f26c22b6a9b3c5d501114d96282870b0c314d8e1bb813f028a06d435981f0a6c3046c1c18fa90a9942d61c1811b0a9a0dec00480070016369c52e91d516020d841cc839f043a2ab456b810115ea22e4587893b19f642d29afc00b0012001c3a387491252236451c4da78236411218bc3830a9a017c012802926be369c56d825304fe0b743fa935b062d4d7e2a683830236002c00480071f520dec51f83ab15ae22d40808ab4a0af4d4482b535d94ba0e8456d935b8a9a046c4598b0f09163ea2571c40f15c54d662a6935789164a629aac2531f524d2c13f53538dd6175440e535190fe1de4496534f90f21f9a9a6c3770cc54d2e16e8316a6930edc9a3c1011af94d16080869b1b3147568ea87eb16114cf617f84271f6947ee1d9835aa3ab1534015800b0012001c01487ef147e369c3f487dd003220a499e91d508c247ec54b88b3161e122c574934385fe12cc99fc8e9253b355c50951d5a53a47544598879161d4a7608d88b3202a2c3a8eac7ed00be002c00480611156475494e82991166209c587892d20ba1b8c2c0533b8a9a046c3f383810cae446a94ec54d0236002c043825b0fce0e0432b8542a3ab4cec08d840d267a00ac01487dd10521fb4576800b0012001c3f4801923f60a5454b88b3161e24b43a391d515fa40c494e8ea8a677046c99f933b11614d0614c8826a67f017400388df11ba05ca99ec0290056002c00480070fba153408d8027081e0d7452e91fb152e109c20e8aad147611fc46f8f4f080a101c40a933ba67624b494c533b80ba001c372906ca52b103c574854d00be017423084950936127425a845b0112075494a8afc9cd70cc4555897d1542366c574800b0012001c51f88bf0a9a08f499d84611cd54cee2a6811b06f20e0408083dc9cd7125457384111cd6392a987c93f261d4ce620783389b4f046c1c183a11b4d4cde81888e6a61f122c49352ff8cca002c004800715ea407c33c92ff15ad4ae616992b8a61307e419c52b9859612ca955c5b10bd14aa64158e38a51713dc65e4b5591b6046c02e80610e821b643bd877926520222571c70b11d515360058009000e15345aa4acda55623c22a6d2b90cca4c242a68adf159a2ba4571811b004e002c004800700520d6c1ae83c9079623242078a3f14b61fc400c82ff25161184231846f261e28ec5878afd2666236c0ea8a97125212ec818874722bf457c50c528b8016002400387f10032153456f811b004e00a41ad83cb14b60f2451f835d081e4ae43329309159a2ba49458ab51e3e1a6434e8af115fa2bb40ea80410bca12d450a8a1913623d6453a81232552155295ccae3116e2c2494f854d15be046c013802915c622dc584835d081e002c004800706b60f2451f83cb14b62b3457488bd156a22ec587933715fa0bfc58e928d15e24c243fb92b915d94cde49c93358ed6405a999c11b004e00a4998c44106b94c3e003800b00122b8c5668ae908c628ec2378b0f11b624e498751d58ede4752984c54d15be046c1c19044a5a31c0447552b980821a0c50c8a75142a3d644d8800b0012001c57e81d502461fc400c85e5220a4aa630b879ea51f1c0430d454d95c6153494750cd85fe179444c4f4391b639e449485d52552236c08d805d00c21dec0de873d081a20544804d4d884643324b2c2a30965191e3858f108a9b153456b8ae30016002400393090c8e153456b80ff004a009c0a081b500ba2b347a192911f9625947e68b0e8c8f2b8c968811b0a9a2b5c5668f4300ba07c46a69015004e00943238655028135366a692b915c54cb68e78042a57322dc5848f011d9535365668f4300ba07c42a68ad715c60cc402f800b0012001c54b845f25723534984c6a126113f264c489a89a9b2b347a1854d15ae2b8c0138025001600240038d4d028203b49848acd15d2109c7a18afd0a9a2b5c571800b0012001c78f83d315e228fc3858e31070a2adc55e89f113fa25f419c8e6b06c93d0e02e8f4312ca2c3c003800b00124a2c55a876b0a9a2b5c999869b15c601847e488b716123c7c49c8f01124a236467b8743025e1f0295ccacd15d22b8c08d800b0012)) (q (ReplayFast.packedGroup 6 0x2b8e3d886ec9547104456f811b004e00a4369c40f06b90d568ea8b01001600240038b4511be28ea138c10907010226044831723aa2c042a6811b00160024003827106aa1b4c587848b06f62a8c51f87f714ee0d9c5508d571b362b8c6d388db208a2b9c5a28a5c9b4f249c49481c11e012b8e8ea8b0100160024003893f128200644159336954709c4551880d16112a8e9ad80888da709c445986d286ab002c0048007152e09c41aa86d38fee2c221aac0892532153408d848b1bf60d540e0837a86ab153408d848b1bf624d44678379124e0ba49b342718016002400386d314ee446c576827115e20c5c0058009000e1b4c53b88c3154202242a68da725be4a6400580070012296c2a6811b09160dec0848f5d15fa0d5454b8935119e3c0449343559aae347c8ea8b010236009c0058009000e00a43858ae315460d540638a5c9ebb15342458f5c9b4f09c40058009000e1b4c53b80890a9a046c6d3837b02021b044598b0f1ebb235c9274da7801600240038a7726b20222138c3170016002400386d314ee230c5508d9b011215347ae9357251a1a3c00580070012451c6d38a770a9a046c02e837b0212193c0f792990a9a046c1bc8009000e002c52e91d51602017c02e92a51bf609c45735147a28e15327aec00b0012001c3698f5ca54b236c920c7e1125909c654b845d168a134c1388ada8da72bb404483170a9a046c0058009000e49043698aaf1e3e408c85a8af5118a1fe496292e5254a0dea972c54d00be001c0868377010606cc26d87f106294b162a6811b000e0de41be848902191b4e57e91d516020024003800b1b4e297428287f9147e08743698a81150634c44fb86190dea1bdc3858a39152e234c4a39339120949068ea8b010012001c0058da714ba2bb42a6924112a6296c91d8af10a0a031c695800b000e00246d38a5d0a9a254c91d8af123aa2c0495d92c4a5b71c2c72e52a79b4e2b7a8a3c69525bd423627c87d08687075408e40898052046c013808906b62b7a098c76b127a405a044c31700160024003813114ee230c5508d9701122bc41a18b05211a1fd456d508d8016002400386d31e871fcc53146d3a3aa4aec5804343862e002c0048007026229dc4618aa71ad62a846cd91d516022ba42a6811b068628fc10e82ff20fe099c51d823d06f2125494c4343910e153408d805f004a00a49aa4131a3aa2c040448af115d20c5c0058009000e369c52e813115fa0d0c54b8945119a1acc3578a5b15da031c282861d149e35ac96d4343862e2ba40448af10012001c0058da714ba109c1a192e516090d0e8ea8b010016002400392f282630024003800b1b4e29742a691d5160202245788ae9004e00943c6908d161e451c56b92d926be1ad40988af515da04fc28280fd0da62a5c213870b1f06293455b93131e222c1451d893706864d72369cda70236017c02e8061125e233c7a18455120a1cf480a8f010da624927a1c92f0a9a12547a15147a11a2c3c3c68009000e002c6d38a5d0a9a02245788ae9062e046c089914706f64c7c54b892f119e4a9c46689290c9e1ae2953c8cf119a1a7481e8928a28f1534230849522822b9a846c009000e002c6d38a5d0a9a02245788ae902364bd454b92a7119a4d2c52d908d06f611849678007001600248ea8b01228228ec46a81d5018e451c6ff92c4a28f031c4d789b11a3e28545519147201d42360ea80c723aa2c0418b800b0012001c076811d135e26c46cb8d1f142a22e48c88ab514761a7446a8aed0a0a2a8c37a908d0f994d7e02e8027004a4b32953d2a70016002400392f5152e250c00c8da714ba15340448af115d20c5c08d92d914b6031c0ea935f14e229e44d8897d023a03b41bd846109720bfc962535f95d2002c003800925b2296c0ea92f5152e250c00c935f0236001c004800b25ea2a5c0448af10dee28e49b0c60511a622c29afc00b0012001c3cf85e5259d4bd600480070016369c52e808915e22ba418b88b9156a4b6498f8a5a959b0024003800b1b4e297430891d51602481444ed2f5152d0226044889d161e3c7c953489d8016001c00480892046296c78f8af51b4e2974574831700be017480e8afd03aa2b3454b892f25f2233c4668a390d521d24576935f142a29c43cc879d0dea17944808905160a115494a889d1cf14d7e8ea8b01001600240038dbf25b71fe43f88a3f1d5a0062566cafd1e3e2bd42a6800b0012001c471842720624c0c3548aed25b62b347888b05147624dc434935d892a39e296dc1d515762af453a897d201e1e643cf84610bca4d7c49b8b04a03b1a9449c88cc811300ac0138089203a17f4950c68f0c794076005800700123d7688d8a768113002c003800914ee4a8452d8ae915fa022488d8009000e002c6d38a5d062e153408d8f5d06f5022657e800b000e00249508a5b1b4e29745748317116a2ad40448f5d88c23d7454b8427201e3dd67a98a149ebb11842fe83170a9a002c004800725f23d7451c86f51186368c555874d12fa2c3c8c78495147502262a68007001600246d392a115fa22d455a81090bfa296c57481d506ce2aa453a8089152e4be47ba8f5d14721a4432786f515da1e643cf874d0bca2c3c58288cf126224a2044caa11aae0024003800b14ba2ba402f805d11c6117c044901d1c610d9e18b88c28113109c2fe8afd0236) (ReplayFast.packedGroup 6 0x940058009000e017402f8a770d021a1433e866b14c62b5c57e8ab50202050429c86610f5a159202fc05d0036018402f8afc80c315340058009000e19fc3338ad7156a0efc96c405f8036199402f8060811319942a6800b0012001c3418669206e2b5a030d1d51602002c0048007119a251444e405f80ba006c2a6800b0012001c1df8a5b0d064b3a02ed1d51602006c332854d001600240038aaf247e1bd402e8a9700c2017c4738ab701122c2418b83bd25dd0c5e56688cc8113001c004800b00362abc030854d11662c3c45a8ab50ed6438c78d8a5b0d1a2bb202fc01b000e002c0048aaf00ba2a5c8ea8b010a9a20ac582805f043a2b6c4058aed101229dc33a868d156a2b5c1dd914680bf001c004800b00362abc02e8a970cca48fc044805f161d018602e866526050176332923f00160024003872f251a407c57a806100ba2c22044c8d70dea475458088e310562c140448ae7023746dc67f408990d2153424a8e79125a24f45aa40618cca002c0048007203e42d4584405f8016002400388b311722c2478f8ab480bb19942a68afd0ce62b5c1df935e8053237c43e92fc8037001c00580090a9a022400d8ad7077e29dc94c8007001600248ea8b010a9a022400d8ad7076229741dd8a3f043a0edc57483bf14ee0c5c4618aa11b36392c51d811b00be017424a88db00522c144378f0d125a24c422f92611b1a41b40de88db0a9a125482b4029800e002c00491d516021534044801b15ae0ec452e83bb147e08741db8ae9077e29dc18b88c3154e35ac17f82671cd6446a00dc54d01120c5c0058009000e018456f83b3075a0ebc53b8ae9147e230c555897d00364ccc5738aa30b62075457e86d3161e235c014893300320bfc25984611fad1b4e044854d00c22b7c0058009000e0ecc70645b1811215340308adf075a2ba400d933315ce2a8c18b800b0012001c1d98a77075e28fc4618aab12fa12d425d846905fe2c3c58280298036233c0308adf0236009c014835d062e002c0048007011215341d98a7711862aac4be83ad10de4a541b3c931124d0d565508d971c71006e0308adf0236009c01486d3000e00240058a9706aa0c5c044854d00c22b7c1d98a7723aa2c041d78a3f11862aac4be8aa714622a846ab83ad15d22b4c00d83670b6249a458e88e9105620d43e58da713122bb4756ca450082441495585509b4f4754580882b0fe62c122d8c00b0012001c54b80890a9a018456f83ad15d20c5c1d98a77075e28fc4618aa11aae0bfc58288e91e86002c0048007152e02242a6806115be0eb45748317076629dc8ea8b01075e28fc46182ff06ce09945538a310236017c02e802700521f2c88285510b62369c557835d08b6237c7564da7a3aa2c0441a8355062e002c0048007011215340308adf076629dc4618aa11aae2b4c00d88eb1b4e1c548fb85e89d5b002c0048007011215340308adf076629dc08d88b10bfa446a1b3c00b0012001c54b80890a9a018456f83ad062e0ecc53b91d516020ebc51f88c31542355c5538d6b0236017c02e8027005223a4414882b160a219c3f98aed008209a411e835d08b6237c458881f07da4cea1aac3170016002400380890a9a018456f83b314ee475458088c31542355c1d68ae906aa2a5c41b842911d10d560058009000e1534044806115be0ebc51f83ad15d20be418b83b314ee230c555897d26662b9c5518b1d09662bf4230846911a22c3c43c8933124d0186003800b00120c5c1aa80611b7e364496f8007001600248ea8b010ff228fc3f880191d5a4b3a030c355142a001c005800906ce2abc0899031152e153408d88d1116217f457a92e500c24a7c1c08461201e2bf4902911ea53f001c004800b02260d9c8188a9709560cc4044854d04a60f74962929e80c3001c005800906ce2abc08d811320622a5c46888b10bfa2bd497c8061021a02142c088b516124b14582883f10ce2072972c007001600241b38aaf0236044c8188a9711a222c42fe8af514e2103c972911ea5e306e408652e5800e002c0048aaf0236234445885fd15ea4be451c8089240a2bf43a481d50f321bd491f88c912094b160058009000e1fe49028a3f21922bf2818c4ab0662022481892c5156e32c2962c089066212ac81892c4a5bf230c53b52c59b220c5c8ea8b010016002400388c325e22c22818d1d5160220ac58286cf8fea1fc41ee4355800e002c00491d5160215340448317155a0ee41da8a77147e08744618aa11b360ce420783170016002400380890a9a2ab41dc8a77076a28fc4618aa11b2e0d5454b86cf253220a446b92fa8d9f47547328b0086ab0c5c0058009000e02242a683b914ee475458083b5147e230c55089c51b36365c10e8b45147611fc3e78007001600248ea8b01168a28ec207811b105223944158355160a101c202886702960a5440e85670d9e28e40b4930086cf47545808089062e15340058009000e0d9c55683b9076a29dc51f8d2791862a846cd8e2086cf031c8ea8b01062e0d9c10e8d27018e40c430e52a58a0a34ac95d504590521f3a818d1d516020d9c25580890662044c12f83dd0016001c0048505259d0d9e56d836720622a821b3c00b0012001c2a68089077a0d9c53b503195b6031c8ea8b01001600240038ddb0a0a1fec5314f5d8eee1972780c2f90436099a6d3c78d2061))) (q (q (ReplayFast.packedGroup 6 0x4b668bd83e2a59f237c14b8824a54f0d6c1ab8199254d4b1618f8357256310f421f8068a54f0b0c03452a392e62a3a661c8130582330c665529f86560cb454e5299910224b2210c8e711d620c42108e46a0db10340c7906ca51b17f494652958c1a1ddc0b386eca51b1a4c31b528791ae021c17082e7104e24b42ce87750b014a062d4819d00d149fe18f9282a49f062c0b752498886240a42ac8d5120a24042228854a48723445828453120948fe51787d0a47720d47345223919e24d46d7920523aa484e3bf920f891e24a2902c935119e47f6442848d124d47de8cd870f083e25a28eacb65001e00340088a9ca36f0c8c1908b51063a0c7c82d859d09da1f9c12e91598fde1fd442d515586460c84468881d103e2d442ba8e0d00f2414a8a3c5f112aa1f1a89cc02300421f4a89bc0d901c205ba88fc5ff2546386a88ec667019244246e6861aa23702cc81e4a5b96b2003c008800d14b544260e9870d0f3142d6457837906fa06fc08650a598aa302485f8c1ca14724a481e8380a1431584705509180b2015c245849508a941d61ad80ad1989417e4998a8ca0af12d4207890699fb0bf44ca4007800e33f27b4c0071ed14156003927ea0a7001c9405043800e484a81bc0072485215e0038856a063001c9434f97800e3e5a811c007214935ce0038d72a03f001c9114f95800e3e527f8c00722b13ec600390a29f1b001c89b4f8b800e44227c0c00722713d8e00390909c1f001c7074f43800e417a78fc00720e901fe003807e9d2f001c82a4e8d800e410a59ec007167901f6003807c8073001c01c4d7f800e35fa040c007010100ee003803a9c33001c829403d800e00f25a8c00716a138560038f8c9a6b001c7c54ccb800e3ec2664c0071fe133160038f809977001c70c4855800e2152585c007161532e60038d3496ab001c6654069800e01a2587c00719892c160038cb895db001c6644a8d8136025c746454b915a22bc378854b0de523c6276878d0a9601dc03d88ad115e14fc3c18b790de23c1474b4631833a0644204454d960a2d54318854d115a22bc54686a90d5a23146d388f112092a360038b050c62153445688af143a2c3c4828a8d0ac218fc0cc8cb8951b22b43188b0f120a2c143328b550a9a20a44578a1d19762bb454686a71b4e23c631f819911e1369e2d38520997722bc4298f630a4218fa576c00714c629dc01d803d003217943f38aed10ba483c5534b0f800e29dc58286650a9a20a401d8039007a22945768019154e2c3c7a287a7151a447c55a8d0314c6179470a87e6960b001c2a68a1d1972001c2a688af0c6218dc2d38b550a4213d48298ab50c76290441488ad01ba066452d8905114a00643e68a8319a225f45538cbb14ee251c4978945101a2ab45348a8d147e0bfc58291dc997719e45764b55908a1532587c007007222bc01e8663161d2bd627a87cc91e30d240714631800e153450e88f911fe1ce47cb454d800e22bc01c803d15ea006447886f50e5e2a343188a770a9a2bb45548a7516aa2ad43318d030e8e3aa45314b55a23e18c657e863115692bf600388af16a918c600388f10e7201f43978a1d0e6e32ec0f88aad151a020457a85f70e4a28e437a8019115a00e401e80370e922bf453186310d52203451f82ff0282296c0ea8673074a1e6453c897d097647742078b05120624bc5344cbb800e22b44a390a095fb001c478872514721cbc54687490dea2bd400c803b007a28742f28a7f14e63d143f387f910ba226451f82ff155a251c85248f1800e2bd445688af007200f4480890715fa23c4497894514d232ec33188b9156923c6003807f115a241c70688f1115e020453b8da70c7e2094735c5990b01383615a93069b4f001c01c803d03320d240718d53161f22d455a48f1915a24045878089128a23c2587c00700fa22b44838b0f12022bf457a8cbb12362d4265dc007115e01f4040895f0f122d56349905295fb001c22584bf099610ec6bf4af5915a2bf44808e7d15e92c3e45688af0dda338c584c18f02d92c16237930495fb001c50e88ad15fa001c04087370e4a160450e8f8d115a2c0615a882495fb386473f8af5928623c2578c85d0fcd2bb64618383000e22bc01d8039007a22dc45988b5153a29a455a837f0fce248c331454d800e1532574c82b0f9d18c60cd873d0c6a18c42b24ae785660a6244ec00711392b7e22584c1032e064c48288ad06b12b6e73f890311aa12a256bc19703dd2b4e0c8816e959b16cc9244aa3800e00ec01e934e91e329dc4598a68913b21745a846d390f2416a2d8c35906ba0f2411b454d8cca407c45790528057001c01543178ea21e5a044c9331cf5018621388f080bb141c27f8cba805725348fe40278436084c65e4025876a11fc7dc401b818e4a92005c10906f50026245924e800f15340058009000e006c332802515be009c1d983b114ee296c3428679155e4a3455a4027a54e009600d866500160024003802b07060094584805d15ae408c578808900c2298c57e911d15d20e64013405d80ba2bd40128b090a9a002c0048007073619b43398aad155e2bf402fc953247501760128b090706002c00480071e3e4b645788a5b01120e7c9584027901a2b6a012c3830cca1534013802500160024003839d07420e8c5568adb15ae455497f402b803619942a6802b004e) (ReplayFast.packedGroup 6 0x2cc29d8ca4b00ae016c7b88693251a43fc6ce8521275f005407153ad840a2e049d68b9106821c2c4738ab7149a3bf41028f7317014eb67378b6d128e1fe45ae807b00f201dc4f1916d1216026404b93ad09b61374207843b0fee12a45b8836111723a141cf9126a75b08145c0838307a22d643ca8efca7571c2c47353a991a225729d2c041074a075417f85e50f3a29c45398dbf1eb23d1413691050f9639c29c3c2a7055a12ea8b7c205170219f4345868716ea2d648738b709e6f041c05c4ef383122622737ce6f06c208145c084ab121601e403b807b116622e45c68f0716f2449c3fc87f703aa2d745b883a50d123bcc8b784a5270e2d849d28b751ea23cdc3028a7116fa29349d3c6f71d214e9610285fd0d263d246d0939f8fe225729c3c20517021a24020821d0f2a2dd42fe8f710d26439405d89af02453bce7798205170201e403b805700f60c94194831d16d245b4071846922823dc45ba516f840a2e047378361224e2de43fb8b710d121fe45ae8041074a07543e48059273e03b409089b1142a29c479b8f5116d24e1c8c8916f06e209645b0840f046e0d5a9cfc041040a2e0403c807700f635c41c0916d047a08743ca826916ea27542fe869321c94e6e11d820c9e6f08145c08b79224e075479b531f87364c7a9c8c5ff16f94e1e1028b810956242c03c807716d212948c88b6124b30c7492c4f4991aa3d2a79bc205170201e403b807b0c0a17f45be8b750e9a19fc37b8798868320ac1a04eb5840208da546c82f1c8d2786306860b143908161028b7113c2286e3fb8b8c840b08145c689e1916a22cc9c88b9485ab02ec19d80df16c1081675a8939172a39bc79b8f4916d2081475a8939172a11a404b939b01362a345ba86a50f7e1d1c4a78b8914362e4420b83610ff2449c5ae938700820bfc2598a15142628446df89b7157e09ac136891505aa432c1f189cd13c2457279bcf371d693d2675a8f49273d4e863538ee49e933ad49d08f48a7470c7c7a753a1951a2dd42fe88bb1ea22d929cfcb951e6e4e465468b7516f21a3c9c8539d80f6016c2ff86030c0216046768a1c840b3ad45b6894112a6081280dc517203547e6009816c9d6b2a345ba91f90d4a1a3c75a539b951a2dd438d8118a7331fa45c2539788561c544754d638e26140430c4a8d9ac62e5476d8d63172a2a3408986b323f222ec79b9126a727025c04a80570292051c05380e89ac72a346b18f37272533f617b8cfca72b20cc17e8892a7272de434d93918136025c5bc89770ed61efa6b1ca8d23f2358c3598e9aa7171b24473856726b720a440e4e61891624a2546ce6116b2286c5c8809b012e01e403b807b271647e49c88b95116a22f45c68b6514961abc78a87c3151a2dc45b6874726b62df49c98a49149a267c55b86cb25a235bc0a5840f1b1a2da29c9c66d0c3214147585391917239829c7c4a7040e10329c6cd01094d4e2e79b8e60a713182c4585387874a3bc29c2c60d02d623843765383845a0d72919c041074a3782730cb5914362e4404d809700f201dc03d8b7912ee39845c686990f7e1d845be870124663ac29c0ce31267736cc947523394362e4499d894f17121fdc5b886831cb939865ac8e61170a48cc1d48b6d1d8a25046b1537f90564d5a919cb79270a1a149bf897716f2026c04b87bf0d2e2dc44618aa11b2e3b1450d8b91127a4aa45c44e6196b218449c18e6100ee01e403d937f16f24e149c08b7d0c0a1a1450d8b9100f201dc03d88b711662d945ca894111b22db436e916d1186031c2139232a7031a1450d8b910e0222dc4598b65172a25045b688c31542355c6b7938116d14e163b58ec4a7074dfc5bc8a1b00b2015c45b88b316ca2e543b5894108b64e0646d84951f994dfe6b18ec4a6f7105c4745379915e1824072835c9cc32d641c183a307562d845ae82311cc14dd621484b2a0bf16cc2df88909437286c4a2893304093bae2bf86ea9437286c5c68ec514364de45c64ebb85fe399e77584b29437399c9ba91f90cca1a6435286af0d662d649bd905f119e24145b8937f1d62233c5ba8b79105201e403b87c90a0a1f349798a811d76286c69887f9063a187445880bb1e4e2cd29bfcb7516e220a403c807700f645b406387eb25ae2e129becf2711614dee8fc86991d662de275dca811a6222f430e8ebb16c9399e04d809726ea1f0c8fc807700f64dec5c6869912020224733537b9d8a4de645a8d62a6ef04fc139c7e704e6203a9bac71f02314dce080813ea6e30d6c0538cc4a6df072c3cc536d854e12ca9b5c8291116241c20784b2a6d3072425a536782d6102a79dc11912ee19c43358f3aa6c720ac5c4535f884e0cea9adc07900ee01ec385870117021d945be535990564d2c3e653578e02239a9aac16b0de13c2e04d80991e154d2e6688ab911cd390604c80971c814cee34c91f89ac72de43b58d62a673136c242845ca66f02cc05888b0a667025c04a807900ee01ec0a38141078e02ec8b69313884e4baa983c32511be40fc458860314394c160a48147014e0442981c84517214c0606f863a8a2b211c28a881d0ba613ca97fc47f25fa063465a52fd875a0d6297dc31f063a2fb420b8beaa5f3113c5824e25843a389483f52f588820c7c20252f391ae3f5a8ebcca123ad4bbe4be84b2a5cb066c70592df802a0392594c4631652)) (q (ReplayFast.packedGroup 6 0x7542f2868901162b441d2804105fe4e9413589db1ad636fc4da8a33142e2a4c09191050aa62c748ee889b1132061428182ad05ae492a077c58b171a098c5ca89f9090a03bc5b4834113c62e424fcc263172a152649d92f281df162c5c687f916ba098c5ca8f1516ca379449d84ab04c22e241218f070132025c230848516d2278c5c880ef0a922d841e284dd081e23a455b8f5910f22da44f187c900b2098402d885b04c62e541028b811712179434480790082154c29487e722863eba077c20517021794588808b15a227cc4f689f119a23d144fc8ab71ce222441b288e723360b34077870f23ee1f3c3e684f9004d278e1318b950b162e3478a8b651bca090c783807900ee01ec4f187f922da2d74020821d1ada15222c5ce290b16273c5b649ef9e5a249a2c5c263172a38a44678205170209845c485e50d123c1c0ea83a91e9a2aa45558a7512fa1e743a3858b105221e4496846120ad162e7578205170209845c485e503aa1a241d48f4d155229d41318aa71e8a224442e889b05ee3ae45ae879f155625f451882530fce14a42c589ee9c5308145c08261171222fc2f2868904c62e5403c807700f62e444158e2916da25840ea83a91e9a2a9c5548f4514ea22443cf879d10ba1bec3a38b7d1c8323644924e298f9222fc2a28261101e044c1318b951d5e21e446b807704a6122c6a487e71c7a24b4058865902190986130878b8fea2d72130c26104c62e543f88b8d127e2db41d48f4d155226d45538d6b1542355c68f8205170207544988b9110de1a2412180411e0204840918269013e08745b0878b16ea38a46b78b69063e4e7480a4e29840a2e040458ad10e1e1c44688c971134a033a3c5c20517021a249b2426184c62e543f88b8d10de08145c086890136026445487f516ba0eac3c587e71a223abc04c809b04c62e5443787f516ba22a4414820504b21f3c71c821d16ea2d8418e82610bfa17fc30186011d2e47aa688ccd11a211e2e0208829040a2e043448529116e2d943c58551166328b46cb87cc8f1714145ba88b516f217f429f8d0d04c3098c80a8b948487090c5b282610fe21e2a130c24316ca09843c54a8b83f21f3a505d2a310c927be44d8b9511ae08145c0808b15a2075417e879d0f3e1d1c82f892d10ca11845458ef30969273e1318b95126a3cb497942619712273c549820517024eb45b885e5047a16ec3f385290d121fe45ae80410aa628b46cb826111e3098c5ca8829068238a45c8426184c62e5446b823d0ff22d741028b8116e217943f387c900f6226c75c826116da448c49d8b75276224942a188f1207d273e1028b81275a2dc42f2823d0b761f9c294824316ca37943448f591b22154c7378041166116ee1318879172911f673d8b908487098c5ca8879275a2dc41218b8d0ff22d740208263172a3c545b6820517021a2411e87e70a521fc45c485e5274a154c3a38f591d962a4c5c8882b1d71090e9d68b71047a3c1c1318b95022608145c0807900ee015c03d93b3048611f4457831d1a1a0ca48b680e30f2a2dd431f887909ce1f9a23ec263172a4eb45b893b3040a2e043448f31048601ec03c807708fa2db411e8263172a122c1bc83ad22da087412f93b3275a22fc7838d971b3615245b485bb099610ec7868b9126c61f3a2ddc263172a1f24720893f101d152610e8263172a2d1419c8b91081e24d4467890488fb4eb45b882430082098c5ca93b3040a2e04344823d1e0e07547a68aa115522aac6cd89b512fa048407682470702118424a84b509722da4207841705fe2e445c488cf12622412123c07900ee01ec18e832522da41fc5b4424384c62e549d98361047a1f241028b811622026404a807900ee0164568807b16ba091c18e8d0d064a0c9c8b684df16d208e413f83b516da10447378aa11556366c4be924726124ae472b8242848f2d7411e8263172a091c5b683038916384a123c07b00f201dc5ae93b722da098c5ca93b3275a2dc41b0820517021a2411e8b1101162b440ea8f4d15422a9c5548aab1b2e366c7a28a31136a29d44be93b9070203b40908e5913de0b4c12389cd13a2272c4e789e9141615240d7847d00ea104472585bf0b7616cc25d8e550a9e0c0c8e489888a9308145c0808b15a21e748c185491316087c3e849ef84c62e549dc820517020754089807700ae463c25a8b69081e236c20389ef02de04343028f50a77308145c08461092a463c5b453b784c62e549d9820517024eb45b88689047a34cc1d780ed06f211842458b6d1cde07545548aab136a25f408e84b5276b02ec2078358a7670e0c1d583a907462d745b68b6109160c747d453ad847a3c8e3fb8b8d1db6098c9a78b949db714e47214e6f8d16230a6f2c393072e2cc65ae87f91719286e45b8a1a84c73b6c3fb93ad16ea292c7378b6d0f92015c02d8f2316624ed49d9894704c62e441a088b91bc94ed6320863b0c0214826f2c07b00f201dc8b6805b0f92292c598805716f23dc494680bb01c613d408991270ff22d7410e9101070e3792131c7f716e239bc5b68951171208145c085e5128e2e441a0805b0f92292c9d68b751e463c745ac87f90d122d7402088b916f217f47b8928d017613d429091050a7e28b451a8f590cbe365c4cc8a9301da1f4c7388263023d3c8e9d68b750d263c8a9d9d0ad1b3a038a598c0150c06) (q (ReplayFast.packedGroup 6 0x2d6404b809500ae051c09f86ad01d103be04d8b5904c62e543e48097012a015c5c680ef09d624c445b88b516ca2de40808ab3115e343418e8329227614fc6a9866301d2246c9bb4ab381362d645c688b716ca22d45bc810122de098c5ca80ef09d624d45b68931171201e403b807b15660e0c1d883bb118645b45ae8aa1154e087417f8d9b1ad6392c1338b69047a3bd2559c09b16b22e3445b8b65116a2de408080ef04c62e5427589310f92025c04a814706fa1a7c129880e8a973434782857f0a95189e3138e98940f080c11b480b8882241a219ca07086519c604b809500ee18ec6f2814089d703bc5c6809b16b20814338888712c213ac07782050ce2221c4b08b8d01362d6440588b7116a2d949a38b789017202c07782050ce2221c4b08b8d04c62e5404c809700b2015c22e8f2d09a5202e07782050ce2221c4b08b8d01362d641318b95116e22d45b2878b96f204046db467181de2e341318b95171224fc5b6878b0ce20e0c1d383911c522d72338c09b16b22e343c5867117122e444618aa110162e34077809b16b219c44618aa104c62e5446b9041113e22943e48205170238cc71b86f50e1616ec5598b7523ae1aac31d4e3781de098c5ca893f16da235c04d8b59171a19c44618aa11c66355c44f88a5103e1f2402c88eb1ade103c5b48297046e0d7c1d88eae9c67347c04d8b59040a2e0405d80df16ea1c2c30d480b9aae347c6cb809b16b22e343c5867101de098c5ca8b911712235c820889f114a24fc5b687c910160f1c5b891d7156623ac6b7840f16d249fc5ba8cfb0a0a083c31080bb06bd2ace1028b810dea1c2c2dd8b7513df037c31f478b81de2e245c88263172a24fc5b68b8d00f201dc03d916d073a109c4f78ab3043a1e2a559cb8d11862a846cd833893df2e245c6820517021a1c3f98b70939f0a5c40f40ef971a026c5ac8263172a026404b80ef1722273c4f783c31e5a136a4f7c09b16b219c435d8b6d13de2d741d388c3154222dc6ab88e916ca4bec1d88ab28ce308145c086650cfa19c479d8b7516f2037c8ff4d158c0a34524f7c09b16b20f1c4f783911c532d9418e809b16b222d45bc825302020df24f7c09b16b227bc71488c293df08145c0868713de2dc2714c09b16b20f1c35d8aa11aae4dec5b4831f1567026c5ac8205170223a4473840f0e164a0c5ba49cf97221aec1318b9500f201dc03d916d1c6e273c5b684271566278c5ae809b16b2230c45a8665116e2de47ab933293c7109c93592e8939f098c5ca809b16b20b54275c3b71d5d0b5604c809700b2015c99c84dc81df2e340778b7109d6278c5ae82d516ea273c03d807900ee45b41028b8104c62e5471b867d11862a846cd8b6d116e41fc5b28b69092a4bca16ac07b00f201dc275916d13c62d741318b95040a2e044678f0701362d6402c80570d562404482882905aa22dc3388b6516f217f47a88ec908a9278e04d8b5913c60eec7574de58c0617f40884d199a3e18624f1c4eb13c63abc68c8263172a38cc4678f0700b2015c482909108aa0c949838d6d84960de268cc09b16b2015c9c980e9025602ac50dc25306f927e600980e893c7026c5ac809713f113ae2758b8904c62e544678f07048624044828b6d1052103c4f187fb16b927e604a81490d3e390a4f7c3c7040a2e0404b86650cfa3fec06f8b7493c708145c0809b16b2098c5ca83a713c6230c45a867d116e2de45ba90e716c9278e17f8aa715563d144be8e6681df08145c08b8d09d62e241318b95119e3c1c2f28687120220a40778b5d05aa2d841218b6d074e3ae41aacd1911850b561318b951c6e08744618aa11b2e1f3a077c263172a233c7838b8d120a103c02c84eb120220a41028b810d0e2e242f2809b16b201e403b805700f60d545ba89e322da38dc4618aa1154e365c6cd8f45112221743e684f501de11549ce82d50c7d278e1aa8b7501362d6404b8095078e037c0a486951c850d562758263172a233c7838901105208145c0868717121794282835516c2090c5b689e3150233446cb8a33154e2a442a788c3112214a4736885d04de1f9a4f1c263172a233c7838901105238e21aac20517021a1c1318b951c6e0d5446146bb84c62e544158f0b171116ee1028b8100f201dc03d870b0df64e445ba458b890a249a275c2631d2a2e5216bc01313f1090e46789351b8503be1318b95119e24d44f7409b822603bc5b8824305ae2d842c587fb0b76286c5c886bb0fce13ac04d46bb8b162e340778edb16e1026e102809b012a1f9c2b289e30d75286e1028b810b162e340778b710ff62d741d587f3171239bc5508d5704862dd4385882b11cd278e5c68263172a01e44e789e307b60974009820913f3080466249e384b20c7480a88f18c12181c50e44eb84c62e543e4807900b6149422c801709d6097446b8ed88b1703bc77e42d785ae2e347788263172a21e416b8b8d11e2090c7138b7485af090c5ba8205170203bc5b883a30ff62d7410e8e6f1542366c7674261938a1b22121c263172a21e446b80ef16e23c1c089807900ae090c00a80170c02143c299903f0c7e1f9c07187fb063a0972121c263172a21e446b80ef16e201ec02d8243202a17fc3018581143a209c1038f228487343450d8b6481df090c1308b890b162e340778b6d05ae3bc21a0c5050e164d6216bc2051702) (ReplayFast.packedGroup 6 0x2acc55b8d9101962e344ddc67d1185032e5598abd12fa2aec53a8ab1133e2adc4d88a4d192608145c08b6d14960cc4077811916ea1c2c4718043170a01e403b805900ae01ec566822d16d22d941d98e3716f2199c30d80bb06b2116c1ef8e57116227845be874922121e6436581d5039a028406589bb02ad395e46d8eb29c6f2d941d9867116ba2db40218b85040a2e0402c80570c8623c4400912711622dc433f81d50082048c0908eab01da116c1f88d7096d3010c5c28a4b023208145c08b750e1603bc5b68c9315662adc5268abb14ea2af44be8acd045a19c45ae88bd16f223c44588ed500862e1446d8b690d761ff45c44acd8ce22d745b68b75040a2e04588808b15a238dc2078e5706b60f2c5ac867f03aa2c7430d86190f3e1e6425a82f305f203142c489891599395e5ba8043170a08145c080bb0c3619ec4008b709c6f2dd41028b8106ae0d741e580bb16b219fc30d4c93840a2e0452580ef02322dd438588e311ce2db40218b8519262e341d38de796ba08c47364c93957629d455b8a4d07062db40218b85040a2e0403c807700b2015c03d867116ba0e941c691270cce186c05d880106b60d645b8822d08b622e45ca88db116227845be87f10e923b345c44a4b949601ec03c807722da010c5c28c93171a37961d08d3b8fde2d72649c07b00f201dc8b6811916ea08145c0870b1a762d6464990e89a7701ec03c807722da34ec5b683991de1292e0218b8514963cf269dc3d1272639dc3508b78992704645ba820517021c2c5268de6956704645ba820527562e02525c11916ea08145c0867d0e16333447340ef81de2e34525807b00f201dc0778b8d192645b45598b5902322dd41028b810cfa238c02c805707be0b5422e8ab71b22230c03d807900ee45b404c8097012a015c1c1838b073a2d945b6832909a603a41b9813e95672acc5b08c93863a3aba559c11916ea0e8c06387a114973c3c5b447a1883a4baa3c5c0c707120cea35dc41725c119c602188031709152e06f83c706b513ae2138f0285ab107447441198232010c3f78b8484c723745be411981de2e345ae826309d604642a582d489d717f472142d5971a2d7445888dd023308145c0807900ee01ec5be81190df6239c55b8d9105aa230c1d583a1074e22cc45a8b5916c22db43c58b9485ab010c5c2820522de324a131c0ef0f41091e104825c847302ec4da812281df010c758409b927642b2021c07900ee01ec04d8b5901de0b542758f1d22da010c55b82470471010e03d807900ee026c5ac80ef09d63c748b68263172a010c49d8ab316d913ae0778ef101de098c5ca8043125e2e441028b8116ea1c2c16a8d3b01de098c5ca804312762db449b8b8905fe0b541028b811ce23bf211cd26b16b9010e07787f100f601e403b823922da010c5c882d501de292c04d8b59171213ac35d90b3215a23343388b6d070602ec98946bb80862e445c480ef09d601ec03c8077047245b416a809b16b208145c08b7527261c2c1e883d316da2d740308627843a29f2275c0ef01362d641028b810cca1ab435a8b7525b62dc211cc04317220b54077809b16b208145c08f1d1bc62dd433286b50e162dc42828d190c321fc43fc8a2d1522293c5c48b5d19a239c42f2912304ca1552021c263172a3a540778263172a233c5258905081e08e445882d501362d64102807900ee01ec5c4804322da13ac74c86270bfe17f485688cd0f062db41c183d312522d7423092d489d701ec03c80771712010c8b680ef04c62e544678a4b120a103c16a809b16b2091c5ae821d09d60e0c1e8926716da28545498eba89d72e240218263172a233c0778a4b047222c4482809b16b2025c04a8077119a04fc35080b30222424497940438472098c5ca80ef05aa292c04d8b59040a2e040458ad107963c746f1824316ea199435a8b6d16e214142f284eb06b6083c8918a811b2e34c45198a910c32155475c8e710e121c3402182fd239d13ae1028b8101de026c5ac8263172a378c35a8b710bca3c745ba85051496090c5b6866505aa02ec30e87f9149e2d7423ecf451d710b560778a4b04c62e5441482d50d7611f216ac0ef04c62e54497893726c62e4211cc0ef1496098c5ca88ad05aa13ac1a482391052241c5c8882b0d7624dc5c4423984720b541238b5d063e2da45b28263172a03bc04d8b591bca378c497893712762e445c48b6d1c67105c9bd8e29a53a4b826f2c2d509d602ec04d8b5901de3c745ba86650d6a4b5c5b84d8b89da416a275c09b16b203bc16a83cb064608e404b809500ee04fc0a486a102210b5611c8b65115a098c5ca80ef1496026c5ac807900ee01ec8b682d5125e24044828829081e13ac5b690ad07a22dd49c986b516e214147788d0d870e3d9a275c8ad05aa03bc5258263172a24bc482805900ae12ac22a83eb25e50b560778263172a2e4416a893712762e245b6882b09d50b565c880ef01362d641318b950d7613ac5b683d105a913ae03d807900ee45b411c8b65070a109c1238b5d043a362c19c42478ff203ba11cc8ad01de292c04d8b5904c62e543e482051702026404a807900ee016402b807b1e2a0efc18e8325064e0ca45b6916d16d2115411c84eb06ea09fc5ae824713e22adc68690b3120a2dd43238b909a1b03bc1318b95156724bc49b8b9119662e22275c0ef0136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c3918068a73317f49c9c6950c794e4645786010c060d6c1128038a6f3037c0ca8197250622bc31d4249916e09229bbc04304fe1fec0255373831e05ba9b1c3bb219d4d46021905312060b041ae5163808600448b1534791ba20727b6c0430ef21dec7b653398e8e24a2999cc93131116863e087c50b4217d2958c04325614ca615f931b833a116a989c2c305820d7a988d17526134a749bd530781b60f0c81a51698086249c4928daf0386126c8b4530380862c1440f52f580862354222844307de01a45aa85770ddd459e021801122cd4bc67d98890a5af18143798d150dd6064475d52d5814e042a964c8db092e1014172892c9fe7070c7f950df9fd2437c3ce4d438d32350a951c0430e5a1cc403452618652004c68083b3014e2cd2926c7230de1480629c934ea3ff209440e82e5053147de021800f001a004451d51cf85c60a628d2c0430e521cac8298f96a30b010c9218900a2f3172c2768580a2df041c1c051438106021c2a19127802a043275dc1b91d7543c61fe8824a1cf064c0f6509185d60b8c40f50578386415a82ec6810a0a153a82bc1bb1a9d40be0b1840aa05b0a3c40f50258a6a196a7ffc25901013fc606980fb02853f861cb8bd09f17127424d916c9ef310a417e84b29eef1784281854e9ecf07ac3e24f5790ea249279ec529269d3cee2e6881c9e6306fc05c45f38b8617ca796c6691cb93c8e2fa87bc9e3b22ec5f4431385620c4a78ac8bb17a13c3e1278e129e1b141433d90c51d993c2e0e691a89e0f01047bc4f058d32196a781c5d113753bf62bf85429de7199c3a487969de3303c10e8bb89dbf40bc5db4edb870a0e645db4ed9837e127a76ac6f30dd606440b64ec980c61d12762cc111056303a761c0c70f413aee057816c9caf010c4948e5712493ace5ea8bd117322f4c1c7846322e13ac64158be11c62308a757c5050cf63d02755c043001a40da753c21d00b53a6e7f08c430e02317274cc5c30b2e17da74bc4590de61bac0c885a50e893a5633f92c88687031c1cd83429cf707c40f98193008e051273bc19908bd390e0e08e429cdb41fc6cf91ee9cbf126c94b4e598086003c008800d152d395e0df8cea9c870ba44bb4e37821219724bbc04312ed3836021877f20f2003c00691d5007600e41c04de79fc2239a3cac39f0f2937962fe93789b5322b48164d0f8d16343a6d1c32920491cfe021818d00d11cee39d80650e7d2c560498b149a9b1a0c8d240278042009a02ec02100b914562b785149a77023c8c24d0f8752368a649c3991a992e562fe8ff0972319ec8784b8d8baa417259ec6d716792e2646e9350970b237c9944b8191b63dda5bcc8d525e92dd646e8ffe96e30ed49884b6d8d1e4802284c4e30a1106ae1929260814706ac0514b6985c2450a5b2c20b1c192b9e1018ae696c302bc9264b5d8b9a209a5acc3991d092c4672e8bee95a3010c007800d00222ab2566c879103d2ace05792f09497010c0068011001e2d4250ec253179527861df83bb178222d45e549bb808636a24bbc00f1f1523c679c88c28ce3321402bc8b918b1010e0218b8500ae1fb45b845bb85fe366c5098b1c84c72664529420588764c6a03dc31d06b20de42078461096501e6009822d198901de213805b870a0ce202cc32b1161015e0218b851e7a3b1403b88d700ae151403c805900f6016c43c8205103a207c28f85810bfe40541058a1d065a0a62102c4e9002e01e402c8ca11042237c14c41198bfa22c2077c74d0df61e5a04cc041074a09b202bc043170a3cf402b8e4280ef010c03b8b84812f0c9424a837880af015c5c480432731025618e810107620df2045c01301c5015e0218b8500ae3cf203bc82901164c0a02bc043170a08145c0807900ee01ec34380571b22230c04a8de522d902561028b810d0e02545b688c3116622dc5ca8b6527663b0c6db40959186010c5c2839d074e379c5b040579d8a025404b80991052190c4bb8043170a016402b80ef120e1f7408c88af0c0a23c4753822d0406115445b840d21222d9208cc05900ae22c41a38455116e3d245b240ef840a2e042f28687012e2db453888bf110e190c4bb8b9112c203bc754879d0e1616ec0ea8b7521ba2d62077c747202d025e04b809991ae3b1204bc0951052010c5c28099012e01e402c87dd11662e5443c881f04060a6424288f11e9e0fcc18f84d304f22c62065c8cf1a1d025654982051702179432189770116224444d8b9110ba02540218b8500f201644688845103e45e43ee820308760a6204ac043170a2db417f8d3a8117022c5bc8e9b01162de40658a4b078a39da045c0cb149603bc1028b8102322dd43858043170a2c4404b8095011626ec5c68671078a2d744008b710cf6098c1ad822d11e22acc55b8ab915763d647a28a750ffa2e242f28e711d9a1e7c44882fb059a1d1c82f81a9194e27840208b590d4205224f0c205170219ec0458ad10aa6155429485011312196c0e88ede84c704645ba82051702010c5c289bb171a292c06583c510022dc433d80ef0e1601e403b807b01762acc55b8a4d13c24a3c13188b09377292c077811916ea08145c0870b0cfa2acc55b8a4d1b2226ec66d838300862e1404b809506b608c45ae83ab072a2d649b98b6493c3010c5c288f10c3608b472f49bb840a26ec5c040cb82322dd41028b811926) (ReplayFast.packedGroup 6 0x41b462886fb1a263c442078bdb075a08b41ab506d9156250431489291cbe17549f04f9b8bfa3e747cd8ab713e236448514f9b8bfa180c3008ab504b23e6c836893d18aa01ec62c8c1d0356302420b88ab11d220a4415887918a620743f387ed2429428e2fe807b18b2307485188c30cca180c3008ab51f3a09647cd906d127a31543c681ab1812105c2ff8c4f16ee2cdc5588abd12fe25f443c87e7278630bc2a18f4d0b5a4f1c23084b509660f940d182f702a226329e1c5fd0c06180455a82591f3641b449e8c5500f6316460e81ab1812105c45793c31f3222bc1bc85fd0c0622ac3f3892d0ab21e8c81e81290c814f0e12c891d093a1f9c29b93c2a0db3e6c2fe8c1d214601ec62c81ab1812105c45f85ff189e31444b08d13156e36447ebc8c30fe632427cdc5fd0356180c3008ab50bfe22ac7cd8f191fae1e0c04388830ba2249c3f38259093d3f5e0e18fd69f3717f460e807b18b206ac60484170c06180455a88af115641b441488e9156e2af44f8897d27a231547cd876f25e61dc49e153d18bfa180c3008ab527a23e72851c5fd0c06180455a839d074e2f6c5e0822521454f4643782590fce47ac3f9876f0a8541b62fe86030c0241b455a53c3801e26ec24d82e317e6083497093ed17813e6e494892505d63e6c441800ea0db22ac836888110fe003c3b889291f3712747cd506d915647ac40f876f0ee24116149800e8c5322ac8f5892703861dbc246800e80f717f403d8c1d1166316c1a7c9352045090e140820c80f717f49e7807b0bfa18a462993d118aa06ac60488bf0c06180455a824317b6428c7ce825920da230c9e180df0c5642d41a79044a78719942fe88af27e20d741ad8e1520a6498c32085a7011141b65508aab136e25f483650a38bfa22bc9f7506d8bfa302445788ab20da103c9ee835d0c564eea836c5fd0c06180455a88af041a0a0445583e308c2118c5f98379075e0ec45e08ba521460bfc4998b1d18a1090e55a88af27ca090c1064ffb8ff6150a121c281073a10449f288bf115e22ac7ce8243043a2f049f3833b01764f0c5088a9f11861994836846105c6127425a800f038e045c4418ba50fce27847fd85d10b8a3ccc64853c392fe0f8c23083791f3227849e153e79f3a22fc4f68d9b12fe2a841f188c308c241b61bc89e1214624cc76b42439f3a0a0420888ab1c9627b44bf83e308c221e48368f99052624b40e08a4a80f717f43148c53035630243018601156a22ac107820300f62f6c1218c1d1c9627cc66888b318b61f3c4148acc848717f445582431c2a113416093e71205090e2fe807b0c06180455a82010c5222bc4558243120a4f9e49a93ce84870afc45b823b17e6384c24593ce80f717f43018601156a08a470a807b183a090c9e7407b8bfa180c3008ab5044a2f041148e15040218a462993d118aa06ac60488bf11560e9c4598c5b00f6230c7ce8665208a414c1a986410a32203a822c5fd115e22ac48289331dae498c941407b841e2a845558d9712fa01ec822890680f70bfc207834d06a64b8403d8bf2a7a320fc2fe86030c022ad445793d11c2a22cc62d8e7f056a0afc9f353f1915e08a4228835ca7a317f49e853ef87060ea41ad80df17494fb610782251c962f6a9e8ce7d279d18a62fe86030c022ad4314822d17b6089c5e083a1041e22ac1158e15108a241c20783391b362a8445988c318b61fb40448c908c534f4442288ab120e18a43ee53eb8fce4fa63f68542a7a321142fe93e317b64f440ce87e918aa113c60e839d0c06180455a87dd09ea146c61793e51166316c0448c51192217944618aa714623cf679e854ea7a317f43018601156a22bc9e882b527cf08349f2c2591f394f8e9f1845108a64f429f1c8af11560d749ee862b10ae241a9f0c771001d229e45387c0a7bf102c0dd816ea7bb22bc070835ca7b710e421b8068a7b311149ebc44300d14f564828901088a215a9e9d0bb185d4f46034906590ae41929e7c8b318b54f364558ced103e2bb416193cb8b3a216a9e4c4431c2921564988854a78b0a5c10641ab8bfa180c3008ab50bfe22bc45588b31f3a316c24a8f9904b206ac8368eab01fa4f12836c8ab110624b42e887e683571254148929920da06aa9e3c8ab0ede494a9e2c495278740f47e653c1876e3b5c4a090a2a77f11fc1bc536d855a4db24b2c2a912c94ef60b780690376110c1458404a7772c144834f418a0a3d0297cc3fd239d010e02192f89987010c661528180864a02953c043254d4b1602192c4a487010c921485580862152015c0430055001e02180069ed3010c7b4505580864152829c04320a5410e0219042a06f010c81b48578086215a818c04320613e5e0218f96a047010c8114d73808635ca80fc043203d3e560218f949f63010c7d84f8d80863e327c0c0431f013d8e0218f629c1f010c7074f4380863d0a78fc0431e3d003e021800e801b010c00640118086004283cc04320f138560218e149f1f010c7c74d35808634d2665c043199533260218cc89977010c65d4b0b80862c2a65cc04319712d560218b5499df010c677404980860122025c043009533ae0218cea80d3010c0344b0f80862c3a582c04316092bb60218aeca773102c20293b783762b4a9d9c339067a1f440c2859113153afe1dd8ebea7630bdc1688896a75b14fc7d2539d8086)) (q (ReplayFast.packedGroup 6 0x31446448c4f0dee186c5248d1f133e29bc365918d0d921e5c3cc81530b0a28024ecc25b09360de20f3d3f9027603f43dc87e704a6079a3dcc883110a3aaa0f3c0170276040407e8e4127f223c41d8831d0fce0ddc12d903703ce1ee449688ab06b60d6459a93e70fb2361a3dcc31d076223c49fc813b01fa04043f3837704b6390481b81e7002e17343dc90b916691ee63bc876f0b9a171c18e8df9002e1cec1ad8359166a49149f341e7916a2f0400b8c1d13b20e9c61f81e7002e22d449688cf11b20d6459a8c59189e103c3f6870111d630bc55b86811ea5079e45a8c3f074e22fc3b785cd0ef231446448c4f0dee230c5508d1f0c3213d49e79058827739049fc88f107620c7445a88bf1b6e0df41bd8a1b047a096c12c8461093a00ec4dd853d11064fec09d89d903ce1dbc3dc49d980f64a0c458835b166a0afc46787d908b6067431f41e7917e079c3dcd3fd0f711eee4b089248f73013435b814483cf2f0460e88bf0f761ee40268f47027e079c1ad8359057e116a3ddc3a70fe61ac462a814502860bfc01f81c713b209aa09dd3f91b6e22d41d8831d06fa096c720825900760dec24e89bb0a7a4fec60e8a1b17820e9c44180bb01be04ec278860b189e15bc3b791eb0bae1eec2f587b5009a051a2b7c8b5187e22fc6288c890dee38d209dd3f907620c741be825906f612744dd88f1027624845c6413b916a037c9fc83b1063a0df412d8e4104b200ec1bd849d137614f49fd8c3f01b602ec6db8c1d14362f041d393ff0cca04ec2b786b10ac2314427988c30af22a846278d1f210915be33288b5187e2f041d388bf0d6e37742e1857909d215bc0349405101e338449e87430f85377627984f51bb94ffe9fc831d0762286c1be837b093a390412c803b137614f46db80df27fe036c44188bf028e07c4a0094030bae1eec89054038b8615e4274856f00d2500c407940584664a9c3ee540399c224f43a187bca8031fb42f585d708b215929ffc53d009a158c7db53fba0f2181c3314e4187620c7407c837d06f64fe424e89bb0936034400988f1116a22fc129888327f6390403d8b350fda01343dc8145027e47ac3d486b68f7301340a2813f0f721ada720c3b1063a03e41bd8e4112421b72720c0d101f20c7405c8db707620df41bd849d1376220c12980131c8201349fec7ed166939060a2813f031607c40b887b91c814fee3048f8d0efa198a9fcc8f107620c7445988b518b6305c86780950202096c12982590b0600ec30480d1227602e402681bb027e3e04252929383ca05c22c1c8b304a62f3c12d88b518b604045a98b9309be14fc3038d532276197c3318c4d187a199434d8747038631c44dd8f8120b2319c27a86f70c3229245278d1f133e334453786cb231a3aa40aa8c7f0fd231e429387d10b06009a478c3b1063a22cc45a88bf27f6316c86780950202096c1298259092626ec7c08f8d27f2319c6a98c4d252629a4303865f0cc6199434d905918e213d437b88f0a52702541d8831d219e124c12d8f8d08fe094c080860901a244ec32f86630172013434d815f25254fee1d8831d092a236c04b837b01fa03e412d8fa904b225dc44193f51cf21de43b785cd27f610d4220904112c14fee46d83b11b1a05bc03180db06be20743eb8236a7f30e0c62d8bcf219e0e9c23f8c2aa7ef2fdc3478f9ca7eb125446d892ca7e70b6c18a48f78b5223dc4a393f309b213540cb83d100d20adc20484051f7e06c4196871f02dd4fce2d488f7057a01a431882d9107e0c529f8c3b71af94fbe24789269be31ac418e80950202433c7bf8df113754f9e224844700d14f967b8928d0332169c03453dda7ba1bb29f0c5ff1c364f7637581630aee01a29e8c44311aa22bc48182b7277202dc20553cf9156209c5908b68a78f12cc6cf8338a7871a4c7954fef91be110c7f753c1919e24cc7f64397872e2e7c1c88b9a872f0ea41cb8beca4cb1f1c93287bc90a732ec42992159206240439b9052a0e71bdc28290c51de504d646a88b0825b235c1c1907321460df475587e70a7a2ad40868537185e17142e583790916307404b8c09124a04b4628813518ae24dc3fc8ecb18aa2f0462c82ff26b63ece7388fb326f504d660e8383073a0e9c5ed8bc10fea08941068ac106b6049c13f412d983a0e0c49c893d1266315c1ce83a717b62f04112820d158209fc09a812d024e1efc1af82b52635428e194832714961f9c29e8ab4a0e7126c12d9299115a0de2836c1e1093a03f40e2503d8502207a7cdcd571a253cee17f91dc9c3b08941ab485390a6414a451c947204518a63528953119906ae11687dc80f717f49e785fd0c06180455a88af11563e6c03d8ab71b2218a41c181ab17e6122c1bc837b04962f041d083ab17b62e9406f8e1c8c5322fc4618f9d091609649e0837883570e0c2fe86030c022ad4457838b072e0e545ed8ba51782037c64e407b9f3617f403d8c590bfe313c3018601156a22ac0d58c55127e18a46288d131fa2103c41488a3091a123c00788751e7647aa451c93f1252249c2ea8877001e06dc45184d88c5324fc455862910ee21d4007848f20e506ae7cd85fd0356122c7ce41ab8bfa3e747cd85fd00f631642ff8c4f035630243018601156a22bc455906d1fa223a416a8c51081e2f6c4a08db7075a24a4941903ca0db3024457882b18a6) (ReplayFast.packedGroup 6 0xdf2a0ec56f1166271c2448bcf04a6501c6d5541b8d2e31c2a0cc489283134fe03d8d3ea83326ec18e83ad090e3aac1be5413801e45a26c7cd8f0cc60df4304860725df09645344d8f86ee3d4c3f349c7916615bc45a8c5b063a271c6c792ef1162041c084860714d2503e12c9407a4821f9a977cf990cc63786304860714d1363e29f8d8f1f3229a430486dc9b1f0c7432b88b0938f22cc096856f176634cc5e783ab116a316c18e88ab138e363c97785410a7e14e43f28c3d070245bc1bc80411e9a3d4c7558a69075a2a9c63f9063185635ac1078de0a5df198c920c87d10f63aaa7a9c87110e63aaa6c7c8b30ade04b45d988b518b634cc5e7831d1b1e0e041bc87e701da0eb429486510a7230f4020868d185622ac1d588bf118635e45538aa9017628c44da85530aa204842ec84f5038e075431e8c71189a1efc3e2850511e625643f48c789b1f2ecc4e388ab1a662f3c18e823d280e0dc412d8259020e3e3432d86651b1e2cd41ad87ed041e370461e4d8f8cca03b45e78bb3017635e461e86910fda3d4c9b849c791560c7408483810fc6198a2b7c31d0ade12746c7810907021dfc46b92408447088c4e3898aa48324b476bc77f021212740418f990fca4fec331860900f9363e2b7849d034204b418e88b5117e2e945798b371a662f046c78c59119e4bbc60e9413070208f49208747037a1dc43bd8b131dae31446278c09281e31544378366a81f07541d582ff2556343c4618465281d49064679240a8274bbc60e88cf174a12746998bc107562cdc57981a1063a22fc07681c103723a74494892d16263154499885d181222c417f8ed718a201ec46181d5255630fc5538aa9155611947a289b512fa49b4449811d270e03148d452ef893a352c0e08dfa9b1f15bc24e88b51a6604b418e8d8f183a352c1d681c1020606cc1bc825900724bbc2078447086a504c437893f1255504e45a8ba517820eac45f93f309b6250476b8c5111862a846ab88e91a2620a462788d7281315fc8ff52ef89ae134c49f93f305720d5a6c7c8b50ade12740968ba5117e21e49778747037a1dc43bd8ed718a2313c0ea86fb0f3229bc6ab8d6f11d630242078d8ea5df15bc24e8d869c6b4bbc55e4d33863a0ebc7d4456f825a0c7445a856f1b6e50242308495093634cca098ba515e62ddc59b8c1d181250341d485ad11061dbc98c8c59282a38d2a0bc537282d38d646186851c69505e7a68c2ea82b105c5508aab1aae26dc4be8d6f26f60a841f184b3096a060c2c982c903922652a09cd332812126c2b7876b1ffe45a49fd86630c122a8a8b8c2ff1f6945a629f8541001a00f27ffc259001e220c8024d33a812126c24a84610ade36dc09688b5117e34cc5d28c1d1dae31441d48dab17824aac62a916910de45c43a389211ffe31644298c3f281a1de462794118dee343aa06c011001a003c55a4fff87523ffc604517198123d1c4928c5911b23e6c6275169875222d46048461123e3a7462c8fff9eea45c2699d409093615bc699891d123e292c2a093fb0cc618247ff87e69a6715bc6db940909361184096831d281a0df4699838322d25044675888310de4fec92f800d15a2459c0078a5b255600628b4c56f063a5024a06837d070634cc6db849b092a11840968747124624843be877520f245a492f800d23ee2b440078a5b16fa4aac7cd8d0f00322a5c37b8853155d50468f586630a82292aa06c9bb11061df48f59406a8130c742b783812812096c4bb876f11e1502618e856f06f60ebc1c183811b6e04b419888b5281a5022a07caa715522aac37e8d6b14ea25f4133879d1caa46a2a06c747047a22fc12d89770b5a220c3be8779174a2bcc5bb8b37183a2f0476b8c51189e0754a078927281a238c4988c5525560bfc4618d0f154e2aac37e86f91ad625f413384bb1caa10cc4c4846708ca329aa06cc51281a3072a07c8cf281b3164a05c6fb1a1d502618e856f06f60e0c1c08db7025a22d445f825b12ee220c9fa892d1156233c46c94071812313c62c8ed7118636446288ab71a26105c60e540784b63e343315405813e03da9fcc41523513f0646c8fc0a5571a2c7ba8f3a9f37105c8b88f9b1425494e2a892ab0aa923c646b92528adf15bc3dc93f90fce150432c88f0a80701a428e8636a7fb01940c993fca7ff116c0328195033a4ff62fa87bea7f315bc083837704b640dc46b9254a10b33147a9c0e51e67018c11b4e419aae3f426bcc3ab0082230c6bc811e9b830eac0208dc11185356615c831491e33aac24d88d7253115be096810d0166079e18e901482771c046b7412d863a22d41d888f127f2390409d80fd02021ee44ec903703ce020412c83790fce122c29b85c50ba2172c60e8c2f025a15bc5008c531ab238d661f8deb80f640526eec6a7254618ea6acc68111862a846cb8cfb041e0d6a500c22d06b515be45a8c090176036c06f812b024a05b461f86810ade3ccc3df8c590dea35622b7c8b5187e15bc62788c311b237ac37741e7827603f4720831d07624fe44ec90370f7222d447881011812044c26f853d03ce1f9c05d80db01be04ac093837704a62f045008c1d074e37743b787790ade313a6eec8b517820e9c61f853d117e24b445588d9189e15bca008c2f28061a046ee4a01895628046c3c8d71259280645a8c3f0b5a22fc3a3876f0ef2))) (q (q (ReplayFast.packedGroup 6 0x44ec1db8ec7143601321f4d13d06fa041c53442f5a40e047a124c109248108e678d86910b8e40e20e7c4f50a2e31e410e8db104d104b62c192ee81ef0b7445440a3916622d418e812d0ade2ecc62d80a30e8e09246f082f50a52150432686590a7e14e470c8dab187a2f3c02083ab047211840e1941922d230ac24883e918e21d844598c6707560104346809d16a62e4c58688b7116a3d345508aa715522aac4e28d6b146226d44be85510aa612bc2c48617017202ec06c8d79024631340e784f701ed185e2c4814b02e21b440ba84e3130d0fa634681d51a1e3d3437a8aa7155228c44da8551024613d405d86170c72313211cc6591b562f3c1d58539187a0104346853f1bc2193470c831d0702352c12d904318563e3463881d5037a3d3405c823915510bd6459856f116a316c1248de101461d1c0968bb3063a0cc417a8d33179e2284534810722de197c6a5823d04b6410c3328c2b18e207541f48d09189a269c00681bd0eee02e463380bb0dee37d430d49a78e8e1dcca088c66914315bc45988b518b609246f082f51a662f3c051812d063a228407681c1138e30f44d38eab0b9a175482c87e706e2272c59a8bb30d1a02ec6bc49cba1721f649b849c7814622840e088b30ade22d462d89cb0ed2271a4e8c56709e5272e05188b5116615bc62d88a10c9e07040968bb30492378417a8d33179e0eac0248c7112ca271e00889a784b6501a4b2c68b116622d462d85c70ee6416481c8c6709ea313437b8f391cdd2286459856f116a316c1248de105ea34cc5e780a3025a0c7419883810cbe352c12d8c2b208622821f4cbb318e2075433283ab187a01047a68dc115522aac4da897d0246048472a83e891432ecc63881d50cca08f41d587470fc2343c4618aa7155235ac4da88a1187a01046e0826b0246048415183e9813e0fa2450cd090ac2313482c86f714961ddc63342f5916604b42b788b518b6028c0e188a113760ddc12d8f8118ce094c1b68249063a197c4598bb3116a316c3b48c710d162f3c1d585ad047a1d1c45f896511862a845538aa91a3e27146b58a3114ea0bd46848561189a416437b8a690c36329436542f598fe31c45e78b5317262c345d98c3d101e1b0402085e521b21f24308826b05ea437a4b2c7e90fe61b0459c8b3514d218cc82c48a1916615bc051824907ff0ea43f343e9987a2ecc7a68aa914ea26d43328b93161a22fc63886c103aa343c30881232306061c68843a98386175417582cb801a00445344249814622cc2b788b518b609641248dab1a66196406787e6849322cc2b78259014622d462d812d17660c7445f8bcf049230f43468041059614a42a0864d0cb2194c1c0837d0386003c171820d041e08b41a88c7907522a04519855109ea141493743a98fa233ec27a926e8597096418e87e70baa033c7cc81c11d563d4c831822d101d0926459856f116a316c12c80a30a721f9c0678f990343070492040cf8baa070c175800e814715bc45988b518b6228429c8c3d025a2ecc4e3854107fe25945e7804104b207dca0c8c2b07521a34294846117262c3418e88b711862a845538aab1b2e26dc6b58a3112fa033c2a88553095e03b42c485d906fa269c0d08493182e0924106828107d20f8c051817b1f91092634688c3154e35ac02081f711662d4c5c988b518b6083c1168dc104da31e416582490a0a274462680751a7e176c63849a789ea22cc45a8c5b0a7230f42a088bf19d6003c16e82e3041a083c116822906a231e440785050f9e3134414807b1a7e18fc4548e1512b5259612c83af1b5608940df8eab05ba4dda067c3a90d1a230c555897d155226d45538a311ad62d4c5c98b0d18b60cc40208d790aa2154c09080bb09ea16240e781d518e212bc7238971134a033c05f8c4d00f64a82067c96309ee033a257c96505f209b21ffc8b3025a15bc5d989c7116a316c4508541283230ac1d48539187a1a3429f852908c22d4c5c98b0d063a22dc45f8a69013a041c3048dab0cba2f3c02088c315422a9c5548aab136e35ac51889b514ea25f42a8855309ea16246c78c4d0d8213dc3c686dd0bd203dc6bc8121017602e40a581bb07fe45a460b82c707ca104c2578e471396432a2f4c1cf229103de02080f7096609ac04c82a9222903de17f82f91c8e01544d38a4701ee01cc2f44d8f808218245a98b93161a1a3c06c8c710c7e07548ee85db0dea04840918799096a0be417981ad030a2652450c9c7116615bc45a8c5b2846228453486070cc606fc1bb9406914322cc096856f1766363c61583a9138e11845c98b0d116a316c19881f704b21f9c42e941d1b56198c3308bcf0bfa19944618aa715563d146b5897d11421f243f687e9187a31fc02082ff24da09b444981810b1a0aac11148a191662ecc1d4866511862a8468f8c4d05d6118445a8c5b117e31e4a0d8c7f113e1fcc43888a1187a1b040078505036a3a3c30c541b979e0ea445f88872556506c407541d84b21f9c4e381bf2481363e45a88b30ade316ca1189c7025a2ecc18e83ad09125064a0e8d8f0fda30f4a12942114d15096346831d0c0e198c07683771af21f9c05d85cf06b61f642794d8f8ade22cc18e88b518b6271c1d684891b1e507412f9419284622fc40794210102181c331865b06ee3f4c2b085cf09e5508e08386090cc5508612c941fa80e) (ReplayFast.packedGroup 6 0x22cc5f480a518560e7445a8c5b055231e41ff8c3d0d3e34245d98c4d0ff6349c5e7456f99ba230a1ffc8b3055231e445a8c5b0cc619940518be9014a30ac1ce8b5317262c344618aa1154e366c7a2856f179e094c3fa8c7f134e0c9c192913d0fce0ffc60b84df10ba0dfc2088e4b07760cec10b821f1766030c06380bd12c63134723868f220631c24d3c8b30cca0aa463c856f179e22d462d866304a60e041d4c7e7019f033c1d4456f814622cc5f480a518560e744618aa11b36365c45a8c5b117e097c10e907f134e33ec60b823d189a0c946a983dd06f90aa645a88b318b6198c3a3866501462fa40528c2b073a2e4c58687c90fde2f3c154913b1aa61a6c61e8c4d18e2230c5508aa71552366c7a28a751926442c5c8898f150a15bc30bc7e918fd15be5c882ff1d5239c4385883a855322cc3f788b518b6198c33280a317d20294615839d117e1fa463f88c3154e35ac2b78bb318562f3c1ee82ff008209ac11e837d0fce0dfc19383a8814b22cc30b8253179e08f405282a9116a316c3f987e9187a31e44d386650d1a197c0808bb2934f028c4598be9043a0e8445a8c5b118637045508bb31b2e04046a98cfb1899185e05282a910ce1f9a1f4c10909120e02154c8b3116a316c2a0853f227a0a943f1838122de042481b8a691ea60c2c8ef42a58a8212242439412814b22cc45a8c5b014a0a9400981070652269c30b82a922d212243f183808553028c4598be9179e0e8463f88b518b6041c6848c3d0c222e4c58694231aa6197c3a38bb30cca1a3c7a6804118e22a845538aa90bca366c5188a750aaa1e743cb84f503a21bd42c789cb067a02ec31f42a5814a18444598c7f1726028c5f48b0d116a316c1548bb307460a94192913d182e14fc4e38a271a12197c33183e9187a1994347874704a63d346388bcf15422a9c55485e5008237046cd8a3114ea155472887970b1e272a513c8b51166316c89e853f02120dd4a0349c7916a22cc62d82a5227a14fc11e87e704920fa2270c0411fd10fa645a88b318b60a9489e853f0fce21741928c17064e028c5f480a505522ecc1d1861118fe2e4c58688bf1a12197c3318c3d0cca1a3c1d48f4d18e2357c5508aa70bca2f3c4078d9b1e8a28c488280410f92394420c91c923850a9605188b317d222d462d80a505522ecc1d1861118fe2d4c5c98b0d07d2271c684865f0cc6185c61e86650d1e1d1c5e78f4d008231c45508aa7155217946cd8d6b146229d488285530f3a1e5c27081d10b1e272c6e08339067a41ac11e82a5017a0e0472383ff03ee258a4e5c219043a470a4e3c3e9014622cc5f488b518b602941548bb3074631fc5a98b93161a03b408489c714d2137c0ed823d04b6094c4bb8bcf009216b411c8c3d0d1a35e47a680411b82030c05e8aa7042208644b189671462391c51285e10a5e154a4e3c8b3116a316c08483e9281d25e6513898a87d3028c4598be9116a316c05282a917660e8c29485410a7e14e45348c3d04b21a344618aa714620fa47098381179e03b432880411af225e42a843e98912121c6758a4a855304046a983b7139502964598c7f01462fa445a8c5b189a02941f480e7227a14fc1548bb3020244ec1db865f0cc630f4332869b0e8e271c6388bcf009a17941d0813f1186071c554850b94ea1e72154c8b51166316c89e853f09be0c9460b88ad189a2e4c0518be9161a22fc08983a3018e1a141548bcf11862a8468f8d9b0c3618748da8e21221a106437a858f081e107463c898b190a28843f689050a1625346bc86c11ddd0aa634280a311662fa406383a30ff630f43f78f4d025b31e455085051bb5039e25588b3116a316c096810102122ecc0738bcf04a638f424390370a82076e12487e6825b12ac45988b518b6185c5e780e717660edc9f8837d219e04b460b40e7814622cc5f483a117262c3445a8c5b018e1a144618aa11552347c6cd89b50c3618748da8e211d9e163c0c482a91312270469f8c3d1af237fc0d280e703b534fe3f68c7887d322cc5a98b9301462fa458688b518b6027408383290c2e2f3c1d083e91766031c34288c31542347c6cd861b0c3a46d47108ecf22ee163c0c482a918f2391c4b184f70adf1fb461e43e9820e0ca430b89a701720054009913b076e4fc47bf804d07d204fc7c09292814b22cc6268c7f01462fa445a8c5b017615bc638867d014a041c1948617179e0e844618aa11a3e344630d80e78e161bdc642936118cd029605d88b3189a22d462d80a301ce03a4080913b076e05d461e85e5014a198c4e5c53f227a37bc53440a5916622d462d810127e2305c089867d09562d4c5c980a317d22c343a389c7179e0e844618aa11552347c6cd8a750c3618748bb841917221e7487d84f71c8e27044b181d7034a068c05249c7876e04041298a1b1abe0c9c89e83a9130f14fc3f3456f916622d462d80a3130e2534642856f01ce040489d869b1d8e197432f804d0ed21db45b894128adf3df405d8c4d17d2041c194856f0c2e2ecc0758bcf07461a140cd88c31542347c6cd928f236a319c20e87611ef61bb24c3c9870026041c194856f0c2e03ac03181930332269c18a84d9091200348b487692845269e194825b090e45ba4c3c0e701d2040489d869b03d601940cd865d11431f1c3b485f48c2f0ed450d458388fe101a2b7c329020e)) (q (ReplayFast.packedGroup 6 0x4c041849b13b23e644f0810c839f094c26080cf04f2094c26080cf025a126c8b487e7093645a40e7888304e2248c00886630bfa2aba260c25306520c9c15487e7110a0c9c19488af04a61f9c44182711a9234549fd86630cbe2ab451c807d155e1d1c3b5869514b6153492f940b1cb10ffe12980a5014622d45ed83ff06520c9c52e853f0fce221413893fa87ff028c05288b503b637ac5ec41db814a22d405183ff17b6130412980cf03b63ffc24d88851f321f9c32b90148983028c1ff80a5116a2f6c194832714ba14fc13e43ff814a028c45a83ff070623041ce83a304a61bfc60e8ba50916352470986c7115a1ee43fd84c1185d1bfe12986ff173e04041be827d0a7e468a37fc253012e122c7098da3064e09f429f8d7e8c9f004429d93fa8c2f1bdc74a43ff8ff6094c05288b507fe30bc3408617183a193c37f849d070206e407e8ba5018e223a37fc3ff116a30bc3278617183a1a04129825f014a1bfc1c0837913c22e9408680c7015e223e4618aa11b360cec20784111b1a302237fc8b50c2e307412980a508c2125424d8c09281a10444418681116a1fd43f38c550a521fbc4618c5315422a9c55585051b2e28c44be87cd0a9e223c259464f916a185c60e868104a602944568329064e0c9455a8c090822193c4618c5915422a9c6cd8a310676031c5d283bb0d8e1bfc24d90a31106004237fc2530fea31541bf87b90fce249c29487ef1266314c7a08c508d8f127407e837e8c9f1a0445a88c31542355c9688cb1189e21e4414857f268d185e34080a5116a122c71e88ad10f2130649387f50fde24d44a08c5518a6316496d8c5087ff02940ed8253064e033c13ccfff13b209e4149820c8753031c60192571851076e05281db065209f4154c53f007909f6129934e84e304243dc41db84a60294067812d093645a49a741cfa8461df4006412d819e0e048b787b9130e00e2073c6850d022e82067c49d04e1029605188b3116a316c5868be917262d4c05288af0bfa18146f08c4d18ce07dc12c81cf06fa0e041c18461019e14e41528343187a30ac60b86810822039c5e783bb1766031c19d89ed13ea366c4bf899f1a62284c1f183e50c361874259829d0d8a1b1c27b86fe81cf028c4598be9116a316c0528de104b222bc0e78381019e0a946158343182e104429c8c3d08c20df41c185fd189a3a1463c8c4d187a1a044618aab12fa47bc30b40cf916622d462d80a51bc2096445781cf06fa0e0c1c081f70c0a319c2fe8c4d16a62e4c0518be9161a1f9c06786610cca039c5d9869f076e0eec34d8c3d18562f3c63886f711862a8468f8d9b0c32452c649910b0a024a2a073c8b51166316c0e780a51bc2096445783810fce033c330866506fa0e0c2fe8c4d01462fa408980c701ce30f40ed87ef025a230a0edc8bf022622d44598c5b039e02946f08259115e0e043f380cf0cc217f407386c1187a028c5f48c4d018e1994175837d0706181463388ab179e0f7495283e908fe13042618c79001e305c2e48fe30f86321439a8b0a81cf22d44598c5b039e02946f08259115e0df42fe8c4d0c12028c45f87fb01ce0f720e7c8b3116a316c0528de104b2042432b9406814b028c4598be9116a316c0528c2b073a0aa41ff81010212041c5d981db047a096c12982591f1a25dc5e7804914d2196c3b9876920b21d1c6338c711a1e259437b8c3d189a01040e741db916622d462d827d187a14e40ed427d87fe22cc45a8c5b020e04045d981090552028c5f480a5185622fc34683a903b6150429f8eab227a29a41bc83dd0fbe09f48ef41db916622d462d81db07fd0ea60838109073a0dcc4618aa11b36193c1d4865a8c9f150429f89a714d10ffe15480a311662fa40528c2b073a2d4c58688b518b6197c32e85410a7e14e489e8c3d07fe0df41c084610386193c4f989ed1b3633444bf8a131542230c7a686810d0e2ecc6268c7107764d145e78c67144e034c53481f7001e12441718c17041a10448f7820f07ca12d463f8151034605543f481d918f226fc8468962944f271c5b681c7190a272e21384b48c9f22d44598c5b0552197432f853f227a0ffc1c081c308c20df429c8c3d0a82028c5f480a518560e744d3916914d212443278c17140626dc2088d9114260cec25a80bb038e271c7a68bb2938f0eec0268140934f003c24882e3182e436c106464f88c200342488c1708220cec65283e487ff22cc45a8c5b0552197c29c8c3d0a7e44f432e80a317d20294615839d117e096c12982591f1a410c53481c3037a31c41bd80b90d0e230c1ee80bb1542034c68f8d1118990aa605188b3014a22d462d82a907fe1f8c3328be918560e745e788c3155625f45508d9b0a7e44f4328838108c20d0c60b907f217e185c63c43ff916622d462d82a90a7e44f4328866501462fa40528c2b073a094c50d8381077611845d98343182e10441ff918f18e21a3c62680c70ade0cea1ffc411073a22cc50a8a1313e226dc725833b07ca0f8c10780bb02960a0405c820d14d10d0e2a08f8f0922124c52542a9814622cc5f480a5185622d462d82a901da0404084864f17660d0c5e78253280d0d0e332839d116a22cc62d8343187a01044618d791552031c4da8c4d02421a3c0ea8c70868719941ce88b3116a316c78d8697189a31c41a189b51552230a154c6650146) (ReplayFast.packedGroup 6 0xbfc0c28267047a1f9c1c084ed06522d420c2ca5d116a09f462a80cb18a632a46528829103a159c41780a317b6073c5e0821d0e8e045c62883a116ee2bcc4ea8d6b1b2e366c4e28aa70fa20cf419c93b30d921b444618e6f0c2606144d19164819709f44148747116a297408b8c51195231540528ca501462f6c45f80cb18b220742b385cd1a22096c4bb849d0ef607040de8927189e258437d8d830d9230244c88abb1e21032e3e487ed11c609f44148747116a297408b8c51039e2f0462a80a501462f6c1d08b7715e630bc64885e511862a845548d9b14ea3aa43ce86f50306164c0658c1d19260154543883a84fb1d1c45a8a5d022e31440e78bc118aa02940518bdb074233bc549854718b215a44618aa11b2e3994629827d240a30743f693d284fb297445a80a317b6073c5e08c55074202943a3854718b215a44618aa11b2e39946298cef152629c408b8c5104fa01ec4d0427d94ba22d40518bdb039e2f0462a83a1014a1d1c2a38c590ad2230c5508d971cca314c6778a9314e2045c628827d134330fc3f68c2f0bca3b3475c86f7183a24d4700427d916a073c52e8bc101462f6c1d080a5194a1d1c2a38c590ad2230c5508d9b1b2e045c65488bf134209f43e78c531d3e0ca419383250a9a302428b8e4b20b23074a06893527dd09f65e08bdb041e08746298e9f06520c9c2a6851720b21f74a06827d0fda216442b81bd036e249c35f8e151917037447d819e934322d40e78a5d1782028c5ed83a1014a31542b488c31542366c6cb8cef14e2045c62889a1043a314c3f68e9f185e0ca41938ea90a9a1bd48a649a18f9e0cf462980bb0c7a3a7c28b898d86520c9c2a6454799de2adc45a8a5d022e31440528ca501462f6c2a3898c8ad322d40518a5d17b6073c5e08665022e22fc6448c9100f61fb4629821d074231543e78a8313ee0ce4207833d030a02ec4ee8c510d16322c6778a9314be029459b8b7715e646fc31d8c4f0dea385436486cb0536052c0508d8d019a30244d089a502a625c488b8569225e264a677c117116a073c52e8bc101462f6c1d08a2f1b22230c64887ed1cca314a4c6c2d511d23f44604840f189e0c947f987792819151e4718117195222d40e78a5d1782029465280a317b60e8445f80870106096c24d8783124e25842a388c31542355c16a88e91812103c19280971b1a0e041db816b0219151e24d825b117e408464483b700f627648bf83290a8e2d4208bcca9116a073c52e8bc118aa029465280a317b60e8459b8b770f1a3374677876f281a0b1c12d849b124e24cc4a08c59183a109c17f8d1119624cf49758ab715722af46c88f4512fa230c75c84b3097616d40bf8117034e2632688c8291056314c9a7881d09da4fa2677c925125a4fd498c894108c2302462c8c1d217e10745098d57136e32c41f188292079337624e8771125932a643c80a4994b235c0524b0ba53a42fa52ec0a50146073c46b8a5d0efe1df4585891f1236292c096c77f0efa329412d812d064e0aa43f3412d84b60e04096865920c13296194800d04b645ba585ca5d0efa1dfc43c89270936292a2b7c56f20fd29766528b0b124a21bc52e4ca58026508c652849b093a45a2652d423065224b43f2916e96172c2c496929904e23e64154866327f622bc01d83809617126c24e891d1ffe45a452580810c9e2a161bb87e694bb36bc7308929124a09f48418461092a126c24e8f8b04e233ac8fb8fff001a2b443308a3f003247bc3328f749473266c1f24a279c8e26e40ab49e1829636324b2c10111830edc1bf43ff8742230c5508aa91b36271453a8c930d961e643cb8177034646a21b3c8cf10ee0d9a181c691204909f624d849d0021090e31e902901c5076e127837e839f076c05288b504a60ffc0e78c3f00f6090c4568329064e0c943fa8ab51812315426f87fb185e09f4294853d09ce2304a068cef09364a642a389270e8e1fbc6298965174a0eec1bf830318a21e0c2f289a70dea1c948d68c58934f18fc095863686071e9c1814965966e2ddc579811307463d340868aa1154e35246cd8a31183a39447bb841124ba392a460c243064e02940ed83ff039e22d41948ab504fa139c12987f518aa1fec61788ad187e01ec45f849d0dfe2e941d18f4d155229d443c892d0e8e1dc462886bf21d6223e37a863684fb09f405246ff87761b1a2a3c6650936221494c87e7124e14cc2738c9106071e8c31b4243916a076c05281cf04a60c0c1218c1c89831dbc98c4279916a01ec46187cd0cca3b82121c0a503b60ffc0e788b5187e01ec74f8c590fea3154121825f04f23ea44f08ba5073a1fbc3fd8c531eaa30ba13cc3ff084e0e7405281db039e22d412987f518aa2cdc5bb8af308c2125424d849d181250342d688830fce14f429b87ef16a230bc629809d105632cc55b8ab915622af45178d9124ce3d144bf897d0f9a230c10b83e307ca12d42a384f9276232a2121c8b503b602940e78c3f00f62cdc5bb8af304a6097c13c8e9f18b2090c1be8d4907020e0c4f08c1d08c2125424e8ba5181250342d68883282a505c3f34243814a076c1ff81cf116a30fc03d8e9f18b2094c3fa8c550982118424a848b1812307420887ef18a632cc55b8ab113e225fc9f6824307c513060528253269e004c05281db039e097c7d489e1021a021400b8ffa84f3)))) (q (q (q (ReplayFast.packedGroup 6 0xbfc0988bef0a7241849558b9b0d3e01ec13c8a9d0fce143c17090292605268645988b7014630047ce811717f62edc1d382ff13220d544998bf706ce233c309813117de4aac5cd83df13412bce06f9398950f3c2c25c49a19266233c44285390d3e1f9c83082e1103e209c94388fb109a3a6400a860709d240546e28565065e04cc09390348c272214414881f05c21f9c29c861286ab028c45b899106ce2fe408b8bfb17fe20ac1aa4991916e028c14f88b325e630021b3c8b701463e744598c01110a1fb45f7811717f60bfc1d3829f06ce0d54499813117ed0d5645b80a3022e2fec255829f116630044428f9d117e25845ff876b125a236c5f5841706aa4dea1b3c4ab17f622fc1b389610b231dac6c34367874e233c499892d17ee1d1c2f2868711862a9c5548aab1e8a29d44be926d1d521bd49b5429f916622dc0518c01110a0b1c08b8bfb16462d8c5708f9d08c20b9c246849705c62fb45f58367123e246414f8bb7074e0bfc9008bef0fce14a44c88bff26322fdc2f2868711862a9c5548aab1e8a28c453a897d1d7249b42a784b903024db42c8936b039a391c37a89930b7e3aa24c8c8b70146045c5fd84170ad2284c6ab8fad26f5184e45f880e86ab4a742b4429f916e028c1aa80a3116e22cc600888506ce247c23082e7091a125c5f589190fde2fe414f8bff26322fdc08b8bfb17da0b8c1638b2316c62b847ce88b50bca1a1c4d085050a06214c4c888c3082a10442098aa91c8e25c45e88a7514ce184c5cd81d50f3e1e7438c874f0e96264a4d0c9a1150228cc52ecded0a9d26867d687cc93231a1c45b80a317da3e7445a84f50a0a2fc442988c315422aac6cd897d096a07545cd861327323f6c5e8485397da0e741cb861317a10a7e45b80a3022e2fec5f688bf11c6105c4b0882b26f62adc5588a2f0f9a1fec4bf8bef07c60f9445b80a3022e2fec0a58b2316c62b8445a882b0a0a140c27c937b17e22adc03d8a2f0f9e0a7c0fd883b1a6e2fd241dc151215d0d9e45b80a311663004246849717d60b8c1738461110a3e743f38367266a2fda2b4c3a721a90d9e45b80a31f3a14e45f7852917da045c5fd88b3180222d42f2868706ce0e741d3839717a22edc3f78bf90c26153c5168d970ad21f32309c4f50a0a2fc403d80df27250d9e45b80a31f3a14e45f78687022e2fec2f28529116630044618aa1154e2aa45558d571e8a28c453a897d0a9e13d41b38bf90fde2edc17f8eb9096620a420784171a362ffa1b3c8b70146045c5fd8f9d0a722fbc2f285291166300445a905d17e201ec1b38bff0ad24dea1b3cf470e8e19344478ea886ab1fec5f74279874e0bfc9558b9b01f637145f781318d0e0d547384117916e028c4598c01022e2fb449f9017116e028c7ce88b31802045c5f6893f0efe1df48ea848d25e5045e45988b7014630044378f9d022e04c413c876b0efe1df43ba80cb17ee26ec5fa82e106ce2ffc3f9856917de184c7e846d185ce097213cc7f5116e028c4598c011d3a2ffc098811710de1fcc5f7827904ba0b9c170892d125615a446d893d17d62fdc9bd86138d0e333213cc8b701463e744598c0110de1fcc5f782791d3a2ffc09881170fd22fe412b8209040e003c2b485410c262adc9bd88e717d6236c492893d17ee1c2c08c8bf08c27028c7ce88b7145e364471c88c317e219947954279814622dc3fa8bb71166300474e8bff0262045c3f48bf91f3a21bc0418cd704ba2fac10387f317de15a44f1937b17a22adc5178d911c723d345f88b9b01be09e22b4c8291f5d032e3bf80ca830b3c6c684877f0efa3aaa098c8b7014606145e881170fd22fe47ce88b3180221bc45a87f30fea1f9c5f78bb70a7e08740988bf70d0e230c5508d971b3633ec19c907f17e22fac03d929f084e3a7c5ff4185916622dc0518c0110de3e740c286130dea15a45fb876b127a3a74492892b17fe23645fa870117e24fdc6a292890f8206fc09292d48c27028c7ce8185116622dc600886f022e1fa42b7813117ed15be3f380a3116e2fe44598c011f3a22d429c82a917de0c8434388c31542347c7488deb17e115a6437856917ea23643ba8e9d17fe1c2c5f887e705520c8408c45698dee1bec5f88bff0a8f233c498885284fb0c8c0518f9d0c1222dc68786cb1736052c06881cf81f602e20c2c32301463e7430488b7116640546004117916e028c1d387f5176d032e3be8976814b14146fe40a3916a297406580a30fd2314a051c8b5014629745ed80a5194a032c437930f183a073c5e08117030a249c4988c59084e24f41d08b2d1b362a847eb41858742125424d849d181250343b787f30fd232442b78c52822f22d452e80a5019621bc652892d09361274a068925127a314449f8c1d27ea302474e8c59039e2f040518bdb0742045c629821d13c6046c41486fb16ea313a08bc7e9019722d40528a5d194a073c5e080a317b60e8462a8ca9022e032c49693f508c2122c60490a5183a104450a82ff278e364410e88c318a61fb464840cb822e32a452e88b518aa32940e780a5014622fc13e88290196314c4158c59103e20742e681850f0650342bf825b09364814149807f06520e041bc80f907b9061652e88b504fa31540658c5319523294414881d105631640518bdb039e2f0410e83a1014a12743bd81c1124e313c7cc8935183a) (ReplayFast.packedGroup 6 0x2a846ab8d1f05fe03ec01f8bf7019622cc6008f9d00ea2d8c57090370f72130492a87e717fe118411e87011ac64e5c7bc82671c62088a07dc8b7014600fc0988bf10d02032c7ce88b318022fdc3b58bed0a0a03ec5408cd11a622a9c30e88c301760e0c1ce83a7072e2f445db869b0cb622bc303835b044a2a72098c0a31f3a22cc45b8c0117ee1dac9fb8f2a81f7028c7ce88b3116e30043b5811717f638e4415887926322ffa065c0a31f3a22cc45b8c01007e2fdc3b5811717f601d400986090196198c32d91d50f7203ec34b93f709822e6c1cb8bef17e22ffc7a68aa11b2e1f9c12e87ef25522fe201fc8b7014604c45f787fb007d032e30481050cc500fe45b80a31f3a22cc600807502622fbc29c811717f61fb45fc829f04ba081c01f882910562ffc4678acc807f22dc051811717f62edc5f68f9d1166300403a813117de06145f8867d074e230c5538d6b05fe14e47a287ed17f20a7c11e826b007e032c5508d970f1a22fc75c88930f9a176442e84f504f21594230869f25562e6a14fc8b7014622cc9a78c0082631e3445b80a3022e2fec5f68b2316c62b844598c011f3a22fc2f28687053e2fe423d85fd0c1218143038bf1153a2fd40fb86f70fde2edc1d38131118620a45508aa715522aac68f8f451ad629d44be86190c3649b43cf8ea909ea05fc42e81cd0e8e16fc3ee8279041e08b4230912f17a24db427d447b814622dc14f8bf90d0e045c3c68075116630047ce88bf08f615048ea877f0c26258480b4131874e0bfc09846138a8247543bf853f17f62fb445f88cf11624a7c5f587df04f2118430988c3155625f43f78bb7217e2f443afc32306420aa2309cbed074e15e63f78bb688f71e3445f847b23aa1dfc33181bf10f209e223dc8830efa09e43f386631db21fbc46d824711610a7e05188b717da01d408b8bfb116630047ce88b5053e0e0c1ce83a7072e214c5e88bb70c261bd423d8bf106821bdc5ff8bf5119e18143ba86ed0dd61d7c33180ff1d5602bc3dc85790fce093454e475f8c0a150429f91d5252a1e1454e4613814622dc5db8687022e2fec7ce88b526b22ffc3098e9117e201ec2c846138d0e22dc051811717f617945b18ae1149e347c6688a3114de1f342aa879f105a20bc0d745918d2a2bcc06f863b0b4a38548298355845e0d7a14fc687116e028c08b8bfb0bca2fb403a88b31f3a22d44618aa715523d144da8a75053e13d4282850317e201ec1aa8ea90f3e1d1c0ea8b9b0d2a15be32d865d0a8203fc75543558bca300437a83551ce20bf417b86f516462d8c57086370c7e1a5405d8b9b03aa04743ce81ad20be264c4b98e4714d61bf43af4355905220ac5ff88cf10f2207c4838b6520290a7e45b80a3022e2fec5f6868711862aac4be8aa914ea2a9c5188aa11b2e1f242f2854500ea2d8c57088b318023e7445f87cd0a9e1554414882b105a20bc2948bff11ae21e49a780cb101e24b412f8461035e12d43cf840f0dea241a0d7c1d303aa4cb203ac8b70146045c5fd88b318023e7445a88bf110a0a7c7e08bf500ea09443f78bf90ff62fbc0d78bed0ade2fdc2f2868704f21d1c1aa88c3154e2aa45188a750f2e1e7437a86f703aa2fc45cd807b0d2a18dc27a8a5c86ab1a1c2f28bed073a0e5c4298bd106aa29c43cb86f50dee2fc423dc07b07ff1a5498043559eb23cf213cc92b125a233c4b041af853e22cc45b80a3180222147ce81af0c262fda0d7c0a300ea094445988b7180222143f38529022e2fec3f78bf91f3a488c5ff882b06121fec5f7829f1f822fd437d8fd10bca1a1c1aa8cc7156e230c1078f590706154c01f827e80eb22cc45b80a31802045c5fd8f9d0ade2fdc2c88bed24462ffc03a882b07fe2fe203ac0a3116e22cc6008f9d110a0a7c7e08bf50ade2fdc2c88bed24462ffc37d811717f609e41638b2316c63f4455c8ab115763d144cf8a7500ea1b24754856717de14e446b934f05c2209a03ac1af20be01d4506847a8b2322dc051829f1166300497988b70146045c5fd8bb705fe0e9c255856f17ee22cc6008f9d110a0a7c7e08bf5117e2584467892d0e8e164441488f902622fbc29c934f05c24a1c41384e90ace47145f8867d0dee230c364899f153d16464678885103e207401482e10fce14e43299179101e166c8de901522aa3e1a2b7c8b701460a7c4598c01110a16447ce4279853e22cc45b80a3180222147ce827917da15bc309c76b128224aa2b7c8b701463e744598c0104f22fb49118bff110a0a7c7e08bf517ee09f41ffc7ed17de235c05188b7116630047ce8885053e3f045fa86fb022e2fec49687471d5229bc1b3cd57138a4e2a1aac0a3116e22cc6008f9d110a0a7c7e08bf50df6045c5fd8aa914ea3aa43a38d8684fb22dc0518f9d116630049118bff0df6045c5fd8bb717f220ac9ac8fd109ea2adc5178d910f9e399410d821317a209f45f88af3173641bc737427d814622dc5fc811717f63e744598c0124462ffc4158fd1156e28bc3e7820f156225fc6c886fb26b22c8c5b18ae10cfa141c27f92ed118602ec1c1835f081e10d45f5883b07c909e645b80a3022e2fec5db88b318023e74442829f1f822fd41638b2315c222d41d3899106ce0d544678933125a2fdc3a3861313422fac13c8bf10cfa1bdc46183ff15422f444e28b7904fa0b842b74279874e)) (q (ReplayFast.packedGroup 6 0x17347d7c8e10c1a4d52774d3e706463ba27d6c6630cb61a845b04f9d807e35fc6414f8f8bf6175a2ccc59909d2147a7c5cebb19993e0601f8c809efb4f9c1ae4f7b87ca304a7bbc31d26e20df27bac41107c93d56043849e9ea70aa432f4f4d863a0d6a778cef117a53d0e1d68b349e8325446854f3d8ee600440068e189e7319747958eab020e14ec01e4f0b8ab23b82777c3bd11993bae60887a117c53b8627385429d530f1c1ac4e8f8ff2479a64cc67b18a132366468bfd070a309a646cc8d193139be18e8df89cab1de43758e4b8c1618340404e1d807e384c6414d1181523442709c8b918ad3806305860d00fd37ae032806708b5376e2ac84e70a453716611842717c1349e5ba8d271b22363c0074dc197f622f462a464d8c9a150a6c8c1c30376454a6c7c8dd2121361e17f8c229aff00fc6a2c8bb17f9349e5ba80171a4e35143ec8d7f001e05a40e18ccd0aee1fb428f4d7f86560b9c6bcc2910419352624b8499001d349e5ba8d270fda35165ba84591a7e003c17593469a4f005c291851f0fb201942cc8d271a7f070c0dd8ccc9a4f003c4dd8d2705c634de456820c9a4f004c00789bb02da0b8c37888af0419346e24e849b001d34460c6816c995317346544c91992230e462b866f18d9343620e8d0c9a1f1f9c10488b099df05140a3819301d11eee24587ba99a7181432d4ccd91ba1bba654c5d5268d32969f38ae1875a0d5a555c8d90ef21bba554c3c325052a9e01f8c8295430f2470e4a9f87920d5a506ca0d18a529ae63f8c550ea231aa52ecc570ea231b2506c75118d126864d08a0d174619cc6214a0d8cce19b45d449a198a230fc33f8ba49323005c28f8599259d230e01f8bfd117a315a429c44500d11a1e03f807d0102194601f91628c274ac48174579837e06e4206456980ca019c22e44fb8292200c02644cb91be3d0a23dc21d073209a21cec9551ecd0b2e46e860b1dd50a7e3068cd2830b072c3cc81ad0241049e3b6876901f7003c16540cb8b3e16943e340a3890e136a03dc31f266101d63929118807f028c45b807511663e7460080fb00f6032c01f848f0261032e03a8f9d1166300407d80cb17e201ec5fb8d45022f06fc098407b9f3a22cc600807501f6032c5f891d50a8222d403d86631e561a5470b901481f71df43bf91d4819722cc600811717f63e7403a80cb0a7215045f791d50d0206142308499091e06d45f58bed007e2fdc07d86050c922fd42d0893317fe105c38092d11cba2af45fc897d0fde15a45db40fb80ea3e74065854123aa22cc6008185091e00fc5fb8bed09322fac0dd80fb0a722fbc340865d0d360e5c4618aa11aae049c5ff87df263109f64588321064600f2093c1271add06164598c010263235c7e640fb80ea3e74065854123aa22cc60081bf01f62ffc9e09223007e2fda07dc0751f3a032c2a091d501fe2e6c082853f0ca2195c70c81b9037e03b429c8bef0d02045c5fd88b3180222fc0938e5d17f203ec6bc857881f72e6c05d80c717a20c8411687ef14020d743ef83db099624aa065c8b318023e74065922317fe03ec32d8661115622bc30386090c0a00e45fa813101fe1ee48f587e7125a250426184c5049a08042308485097e2fdc13e8beb06ae19f43f68bd12102013492b80bb029104c67ce88b31802032c07d865b0c1219844558185021503ee08b8bfb1f3a22cc60080cb24462ffc308866501f62fe4415829f173604c468a866317ea22bc304870111ce2adc5178d9125da1f3c46180c7041e0e0c6628bd0853f1a6c34f8bf706822fba098cf9d0c96045c5fd88b31802032c9118bff01f62fe4415866516c2049c72e88e717de2adc6c888c30ff641ba093c6f50e024acc5fa40fb9f3a22cc60080cb24462ffc3088075117e049c098829f091e21e43f680fb12550a7e08587b9002609e63f387ef04b904c6332811717f622cc6008f9d00ea2c8c5b18ae1026e03fc095869b0d3e1ee45fb8bef0fce1c2c3f7825d048e07dc5008bd12102230c5508d1f1aae18646b1914b1fce10b494541278cca3e744598c01019601d445f86631156049c34d869f0fde013409891d5030b123c7e641319f3a198c30488b3180201d49fd8a9d115e22ac68a8bf50196488c5ff8117117e220c6d792550fce3c2426184bf098a08045f58357027e2f4484080bb24ad049e33188ab0c223f3424791d51b5e1fb407dc9410d81032e30888b31802045c5fd8f9d00ea22fc5f6803f01962fdc09386970d362fbc5cd839701f63d345fc8aa1154e366c6b581310cc64fec4578a9d0fde2edc1ed82ff008201e41358bd1047a46d43f38411084e220c5f58bff23aa12649e04131807e2fdc7ce869717de1a6c1cb8b9b1e9a2a846ab88b31802192c0858b61037e4f045ff813117ea2364571892882632fb44598c010e024b447188bd125f64052093c0cb007e2fdc08b8bfb17da18444598c011f3a01d432d8661115622bc303860500722fd409887ed17f2061407f90370f72500426087e7024e04cc0238bff04020d6c111cbb71056278c5e84185807e2fdc08b8bfb116630047ce8b9b072e042c34288c3037e2a849e08d5726fe2ffa098c0cb007207dc07686111f3a22fc5f7868101f62fe43f78bb7026203fc5cd83db1af201e40638bd08263045c5fd8bef17da1a045db83a711862aac4be8aa71ad6) (ReplayFast.packedGroup 6 0x429e8538b7ea6d731443858c3ea6ab16647eb92b3001d4cd646c87ed0b32147c45886f100ca02d2998cc2508c62fea955d2ab17e1361e6c38bc6a65b292c8308b50a643029c01c52ab88c6306a2b0c8dd0ac217fc22c92ab10394bbe1e0835aa557181495552ed8ec23872959c81d05ca20921d1c38b07462e6a954c8bb17f1208e44088229c0b49b403f45619c0a1582926cc111e222f8a82ec82b05a9381646e87fb16ea38148ec852123464d1c926806510fa06f482e51efa5da04c22b0d1ef101e15842ac8e0525520c649598e1d25db2dd4979877b12364d3c7d582e114954ace8f7880f0ac2156470292a9063204c470e52ab90f23872954cb750cb634243bb8eab24823eac3f3828916d138165ba88dd1c0a149422c8067104a461c82291fea54b221412887e6a54308bc1ab5295915a08a410682b506b90f864db83e0a527300c2378beaa50f10741f3526f8cbe029c70c526da08a3eaa92ec28d104947be3f991ee82cf06e40b38381040e01f2903c8bb23a9480637591d70de147be8ec8867268d479e688835ca3bf22bc1c083790762446a8ebc1bd1a2119d65d28675174147266368baf0cfe312259cc14916724c840a251c38d1e36628dfcc0f08d2308a8d1d1d90a421694375517f982a11a46145177843a2f9a82ec00d02d93ace38d8e048abf3acc5ef43198abe417418c4651878a0d6218cc3190fd619442d283190fee14828a9c5ff2786454c32f43198abe0c6482ec4e90c162384412909119420ff437981c320b94436305910d0cb545965fc838b17c10fae147882486330c642af83eb08fe3e728a9c7731d5544f6458832d065638621f5c55f227a0c641f585ff11c200a425388b1065a0cac03e43eb8bfe0c946e4431987d61fbc89e83eb0fb2157c24284970ca24e742ff83190ca244f42af91532739455662c9149917a2ffa1f5c6510abe42842d2921f092a4524461431986320fac7905153851e21a47d551498eea334a551c31f154544f632891191c0922d60df8eaa87d70fe41f582c48abf19442af88dd2122248c3f588b49247237400b8d27171a070c00848b5916a248c851c6051c39428631790a0924722d42af8651223218d47ce88dd21222dd48519024916b157c32889230fd622d2897c93b1b39248e36a8923268d401e6098f1117c922d63288d27200e44bc2ff88b51185359e6b3800c916b2374848849d11623f6c194940d116a458a693c60b1a4d44be2af865122331fb4705511791621e14191807ca00f237484886510c0a22c469391170c5e4e7432e81bf0162401c01c4d2791ba00542bf8d26a22f382c850855919a544563908068a21b070c3b989bb00220bac3f3510b86420c8c70c50f1833606741ae50af875e3d32852cc0901e62e727e6c2eb1249329618e8ca48cd71a143358ba49ecf25047b348b387623d322afc65111ba157c0e186d51f9a22cc650905d8baa0042459c8dd0ca2157c36a8fcd038622cc9ce90070e3641742d284f50a421fcc8528b750f11429639281c30dea1de485748b39c0a005c5c680108abf417446e86511166157c3fb8e1ca147237475e8ffca00f23741469007001d3d0e18e8f429ffb06fc0dd807d065202e22afc65111ba22cc852850f0abe41742d2921f09ea428c9ce87251ffa1fdc46150df8f0a01f286dc41d082e2f527fec6f5093a126c7fe887f1a3642ba7fecffd222242be72c800d00324d6452050a588b2381400a860b1a4d428e32888dd0fe622ca841d0832066309a837cc0f1ade308a459c5a50a4e476429085ff0e4e1bcc00a88b2a0bb237432885a5243e41740e186d50ee63f340088eab0a4a340c290505d8c0a19442d2921f20ba158432d505d8c0a1694293862f0cb503de17580f6a07b25746d04fdb864e0ca40404d279a4e1bca7d7c9471a15363e4a390fe9a4f0644459c1bb02d9194669388dd116619448488d8f0a2e36447d78fc9010240f27d7c5ff11ba386c1fd8f4e9b1f19443f68d8f0386237432890910b324d1c2ea903c9b1f19444598d8f0fda1662551d2b106b9194682e86511b2222cc5518fdb1f9217fc693906f0ac2143c8518ab59f5e2ad2851cfc91c3141be2ff88dd23b243c4378505d8ca2364455187750ef23c2c8044fdb805222ca551c6510bfe22cc46e8d2705960a7c3758039007a47642b08661156a2a8c7d7c8b914d12a8e69388dd11660a7c1658aa28ca322cc46e8d2708b234fc7d78d8f1fb64d1c2ea80110a4602043fb86509fb70bac650807e9b1f23748788ccc9167363c7ed85171a4e364446e909111662e3481ec7eb204940264dd934e916723748489009207a29a445987eb14ed40f68048aa29fb723746c790911a4e3f6c0e18b8d00223f5c40081c320493cf63028f3ca04b00343284fdb91ba363c8488d2705963f5c4008fdb0d0e402646e860d201200327edc1bb00fa18343764fd78b323f5c28f4d8f9b1e349c7ed8d910bfe2374810903d001a447c2ea8d111ffe409281ecd8f1a4e3f6c6c8903d0bfe41742b0850f1e7a0204534906b9172503282ec8dd23b21bc40b6806323fd40f66c78d271fb636442ff8cb71376004481bc00d205f00f49a75025a3ae2072810c5ff0dd61bb48ec8d111fff158431d4fdb91ba116469f8fcd1fb6392c5c686ea9fb7116446e80110a4a3f5e03391fe9f9b0bac40e4fc9801a))) (q (q (ReplayFast.packedGroup 6 0x17fc07091e6835b06b4a225449883a0f8aa23c3a107562e62a22c1a90241510e9ed8582a87f10dc15b84048b070c942c1541da83a320aa19d39d1c35504e2218b54a6cf124c248800ea53f0cb49b351e7a73a18fa14fc16b053e49c420386f3273a26440ce859b0e89458e0069162a22b182c306807c9d930c9494f49918e3a4452435c57d10d64d1a460c47f11811a1e31b863f01be1afa317d27127390c660338ec882cf237434383190262059c3fb87f91322169465487270bfe1fac8ec86870de6479c3178521002a05b40d8921f27861c6c392939d0fe21bd418c84f5197e0ad4158943d12ba23341c18fa50dba50fa8f3c1671322169465485ff0fd61fdc8ec868723cd059e34383190262059a6a0c60b002205a437941679322504ca19816709ce1cac469860b0d0e13a43798ebb002a3502a19c99128261c945aa88d328862644a098b550e4a234c3f69432a827237434389910b4a504c90f944502ce005430584e90de60644a23544593221694a09921f0d0e51142ff862f0cb63872a22d41313221694a2254139322504c2ff862f0a2e059c89e8e1ca8271fb434389910b4a166428f80150c16139c37981912826511e75d8d4182da350470e54458a4a182c3438e970e4201a4a21c45907d55106613842717c950ee6218751187d4136826913ea873310c2f28c2ca86716641f5541387d601a28f3d4130de53ace01e80390cc132a63f58eb28d0f1a1c3fb8ca90d0e26442d287eb0a4d32a64c8868719521b542d2943b243e479ca195437979231f46398c1117c62eb410e839f02354dae9ed8408995332a43bd877913221b542d2936b287250dc2925439932216943438ca926d61dec3bc86d50fb246e4a1bd1e700214dae6548991273a1dec3bc86d50dae0fac9b58823002132a634389910b4a32a4392943b1d6532a634389910b4a50ec6548eb38fee149a654ceb313224e74a1b86870ff218bca1d94390dea0c6427a8cbf19520a3c15a82b10f1206dca1e895d119a0e0ca1f8da11f4950fea1f8c7f190a31e45f48bcf1c22305aa1fd095117231549ac8c58a87b136446384d2a86f264436c86d7063250da759d43b13221b5475991e7286150ee3f58686a86f059ca1b9271065a3a32a1cc7f10d0d0b9617282e10fcd1a1e34389910daa479ca1a8ca900221dec70e543786560a2c206542fa85e2f9aa1ac7730eee0042a19c77722a71a4c8a954318ec61d9c008542f9876312c5e68c7718de1e545d8542d8fee0132a15cbf70e162fc2a14c40505b21352a13c8dd283519b63368c2f0d062e92336c6690cda2e82a12cc35188a1a0c5d551e791ba4aca584cb0923cd229e45387be932323744c884e92835508e5ec821d177d4f5e483851327ad5086952880ea83b2ff42378c26992f325c1c883951775506e30591871fae4acc0085401926e2e029fdd15b0f9926460b388e10d0e26449fd94010de2504e4128401116150063fb91d8a7f71fac3434fc786563f1a75bc32b1d6d1a1e0b388e106322dd4014868706560a5c007816908191a1e0b3899111c21a1c9fbc32d116147be2e885d50fcd232e19588cb04ae003a4c8c5ff132245de3f593fa9bb745dc5e649918c0a38744c885ff1bb5264630689910d0d2c2e5858c469323059c2ff87ed13212aa618f84351551376e6ed831923dd35e60b487671999232e6bc800e87ef1bbc1fb882482cf4fdc9b5816728021fdc8ec85210b4a504c34988cb1f4a476403285a5016a019c18c83790fc22da47d55417873e3842a0acf0b0219504e2ff94070c7502d645680b4a82322ec5ff540f84b60de2a05d1d9280f23749005401a7ee059c9fdc7f70a454fde3f581669f173e2c32e53938d663b029b5c16711b21fac3fb91d90a42148c03285a50bfe02d44584d0d905634328abc21d0235446665187cc9c6720ac71950a185fe3eea64cd0c1185e326461f4e13a6d63162585cc7d0e1631aa2b0c35d06ae0f2c07240b5915e1bc48c380b482cf15840b38b0b0e4a4462585c1672142169437a85610fb20c6427a87e90fda1fbc70585ff0c6a1c6c9fd803f182632046418c7b18722f2c63685e516164fdc8038be51afe387445d8ab71eb2384c81d83b72725384e8d6910522ad2c2e63d8c8318262f2c64086f5184e11a47099401200e2c2c5f25401a216371a9fdc56102ce1fb47058319026221e459e53f79dd23df41908a76a7e3442c7be53ef915e442a9c9c9651b464e4a9f6c8eb21b62f4c7188c02a7d3436c99a8bd2a7a703f4755498d931a22c233cc37902520e0233ac675247a19e461753b3980a11a460c53b192ee3aac1bf537fa1ce1f02057c0af007144fe89f8c169a8318146a05377982a30343858c069e1707047854a5d94ba320a785c1b91999059e78581671f394d560c580b49faf23747eb535381ba18ea7ebc57d26a5059e9bf88dd06324ddc5ba88dd0b323f5c9aa8825064e3e640b381c10ddd4e4e12c803aa7170c741d78356a6ff1fb42b053778bfe22c419383290d0d4db6457838112ee4db401d42a791320a9c448516b97462efc8648c1a9e170c64785877b026119ae3358c57189219b45d7466b8cd630fc33c8ba287cf0f9c8b583e4a66b109c6014f0ba66a17fc65b831902621dd47854ff9831e3fe299ac319266a18145c48f0b9e1647ba9b6c8af04aa0e0299ad3350ac1) (ReplayFast.packedGroup 6 0x238414f50738cce41ca0b9c01302e542d634493a4a03f251480f4fd98c0a42d279ec7771e7906be04781ae825b126c09648f791ee3f62983c449260d330e1958cc2a84f2384a34510d8a7e44322c8c3c70b214b5e46c92d6a7cb15fca1353ada5024f9272fc8d71cbd46164689184a2df0ca48b74e0f86c24eb256fc43f15bd01d603a8e0ea77b21e4a4a88d725e636bc492877f2779532e43c88d7127224943b2876f124e070c9dec9bb0fce292c1718827212216748bc4b15a2722c52552caa500d10a7e0b5829e9f1718147c54173a77a05ca784c8db1e11407e352901e9d532344754542991a2532a9ebc8d527ad4ff624094289e7317f479c41af803a06ba096c88502594f3614b93cc91ff066c9fe44fb900213ea47bc8ff11ed4d4603393509c1b1df4706530780c64c1a661c29719854476386911ca56b004495a544b8ef2512a317c6d70c5d35064708d4080371a0c00d42398a6a08e29eec8df27b937c61d88df0938f271c0a145918bfa1642779c6f71de54b5e3ba92d69ed3234c7b44fc3915e3f0aa5cc8dd297152664409498a97f1dc4a5f548b91be522aa6bc8d129ad531e46894c6a8eb0c34a3a43eb91be0faa309c8e10c25395646c8e549f933f249c24d279a4e0b2a411c8d710452a861908aa0a0db1dc483653e585864f926efc8d11bbd0c0e2fe8302a607235c6d752ff91a24c0a7f8c6951fe12b7e18e92fe898b131456f505591aa41527c6c25b1f1941361ef904caa1f12aca8a54738ec2543a9aac76526314b963929472a53f238494f4fc791be3f1a75bc8df1d6d32361988c8c9cdf0eb47374675917e19d2326c5d10c9901d64698074824f1dac0934a0186422802405c8d51015493e31a92e4836306c49aa511b8362493a32ac655223539ae2748e6aa5030b0c940551b839a1e62435c83d10d5546605083e6a7674ecc6198c1917ae45045d054ff88d253faa8bcc7317c62eb461b8795179153f6a7e8c78a9ff53fc5ed51759ade4a748ba538b84624e2aa8ad509071e2e62a89c8bd17d954069599500aa2325bc4964fcf9f9e30faa87c6050d32197478288d91272395aa86d11926f5542e0d981ecaa130e141c48b9eaa0f31145ec8c471c222efaa82c2bf00d142d618e860d0c1642d4a708cc4aa0702a40c680e4aa032b9c41254ff981230fc6288c1d22822e92a7ecbe9187a2f3c3ca8bb29f63251c7d8545991a65164a3154fba092305aa7cc2ff278d53de1c3839f173553d61c38e10a9e716a442d54f18466441aa77c4d312b953b62ff871b0d4a18da03cc32100f153ae01c8d00a9d34c8459a54e78a0a30f2a4ec00d2939539610780bb1e992ce606f83cb0d5a2ce2a71c6b32161484668f92109b7314141ac83570176083c6dc54e1840200eaa6fc8b9178153762088e84a9b700540854f958bfe1c947ca54d9870e2f92a6bcb550db6213492e54938192524aa66c8d929995356246848f22c528e620b937b08c628e2a69c2330fb953466088bb91d26300a7aac231215d25be0428f54859312cc25a82c9034625baa67cbf717e22f448748b9aa99b24d449254cba8c653262bb881ca8bf163ca2f54c796aa1b6c59054c595a2118c8ea54c3845e4e2aa60cc2508222f8aa5fc941241d400e46c887f200552f61598cbea9771c9c9ce9031220e0acc7d554b98afa2c82a5bc7bb125952d62be8b4ca9672c3c15a845aa96306d40df8146a95f41bca56c8e711d63b14415841718494ad6006800f256a2902a55c3c1044a0d7a810c48d091e3962688d021293d18e66888638a95301942d486eea94f236424c807d28d31834a3454a5836a127a70dce1b258e06ec688549fa93e386aa51d091103e2b9c3ee544b91b215f4a50944b196d520e2be9482a94333244355131882e355c4db937b07c620a4898549f9a224b1aa4ec00f00222902317c6d90c5d526e24d8926a933125c78f807ea92f436c474541b8afe506a8f3c06323cd525646c877512492c963058b249c2731647098c1d1ade302297cc8d9123e4be4379549381820172a48d201258d523e582872b11a6523657689048d1739444c446858d161a14621548b851e4a7aa44c16b0101521e3558636a90b15fc03f4aa582c62a943094ea9920e3aa406d8b04a34b234c8d29184a9072c8479841cf8bfe05ac19681cea9034c4c9ce510b832606541ac4fc39f86442aa3fc6ab260151f6195840aa8f70b644544e8b85c6101a377c6eb1d161bba92fc01124bd51e69ed848109b151de00980e4a8eb0f04117827ea8e717fc31b547196e6141491c546f91a62d5436a83eaa8db30bc3a88c329adb0c9c6b65461a7b651820e7c0d3039d502646e801728110f361e681eb09b94f862bf8b209e6323749f0429f865a0a7c798800ca8d7237430985771049184e18f861300d13c7e1958f1ea8d30cb414f5467892612448b153e1a73a4f82a32c04504d9459e006916690a751847f78852a8c7414c483546191ba101c202816328b9517e2c987cca8bb0a3c034545b91ba2d549ee54598aee16aa9bac2f926e9281e1598a068d1b141c41a87cc81cf039c5d1868d1859515ea0c837aa8ab4d145e2545381b24b1aa28c8bb17f5513e38a87131c8d45c620b917081f303e401c544d8fae211c9534c9b8bfe326aa25c1910de533666cd8d5705aa33fc4148cd8a88b2f641c58bf0a3cf)) (q (ReplayFast.packedGroup 6 0x290414f938f0dcf00a443e8295104e1b9c2bf8ce7253d4e3e3b39431001a39de568916d149639648b3801910ba4ad499e4d798382070c73b4a41853e47bc5208087010a23844578e4b0dca09649c74a419a9e238414f85d10baa021c7a58e8e853f0a7c6bc8a40a5b754c4629500d98e62eb45e4801b186d3eb62a08f049b9354ac6224d7991c2353c2be887b2972392c4c886ea94831fc45204ab5851e210c40f4aad90fa4cb2520c29f14822ad43028d79155a4d9c7d24ab5865637222abc5570f7d2ab6a09951694833eb4305860d0c0a2ad251fc60b0c1a01f451f8a411c021814457804d2ae6403455694612a66019caa3823720254036415933d05fe45b47dd840f2b053eb63fb87eb0ff20a7c6bc88e127ba55d479f80631f5a4b6c074900b201a21f492095772a8d4b6e9c2948b001a4a04014500da016217443e916d1cb22b440089167256a4cf400c500b96a215fc5a64fad91c23a0c9fb807c87df0194805429f8fe20a7c1f78d4f8afa21ec67648cb8b9e172c743428b8516102a1f7cfad053e392c470857d2b0d0a7e7d6829f07de120c240800e87df1fdc3f587f9053e0cac00b80131a9e3eb447082971196181496d816908164f343f0820d057e08ec1f7946a91970cac4708f3f201a003c4659555005140364708f3f20190a7e6a7829f0c161834302807d284d0a7e3fb87eb1a9e3eb414f816902d60ff4ac482cb2a6e32fa14fc7f70fd6353c7d688e10de61bb42cd857f2a6e1d14848819b053e01f4ac4d56525b54bd6745829e9a9f3eb44708d4f065622c419588e125ea535c14b89070816058c5824d4faabe353c457860b1c0200e401d807d1f62523c25388c706f9353eaaf88e1026a3d2c1fd8d4f0e560fe47d8958925fe01f4995555f8c1a0cb409a4fad8fe23eb2655c53d195523de3fc88f6a84f182c3fb87eb25b508164a382049f5b1facaaf8fad2b1654dc5ba955f2b161fac7d69537284e1814a0980292b1f00440079564ab17557c4298fad91c218149c286ed11623d2c19582a91f59557eaaf87eb2b162dd44299536ab17562caaf558d989a30f45f48bcf1766006c63c558ba70a21ec1658f1f0101557e3fb87eb07ee557ca9b94270fd6504c014801125b5557e1fb94270fd6504c16587f725b5545e78f887d001d4b6e64c8543265a21f4007952514c6497c72c949d25b6006277ad51718d5338eaaf8c2087ef0fdc429c72927b22d5439588e1160a0a3c77a43f791c2338c4578853109615dc1fb890699c72384458945b19c621344835589960a3c4aac3c6f307f622c29eec0670e3a4f72ac2d50308154a7e4708e8b253e0cac03f43efa5620fbc940859d1999560e18f88e11dfe10140b1816b140e1582ac0c295199555fe559840caafb312c63b8c3b17ce2f3400d8bb0aa8f296c8b3949d14c6549400d916ca8f30c1ca3c553387a207aca9942db92a648b423f83b90f52136caa382db276155ee1479031104955e64a2948eaaef0f440f586b3028555d64c893dcaae7182c725803926d955c61c2954ea8273a0c0b494271d6e01f2741c083010a54f26bcc8e1128a1c7c7419413040a11149ec85a319ca1f0c3de8d790d6607b2ab7c485125155b6808924caad7031c19f556994c6497ca92916714b645b43ca949caacf0194031885a932b2bfc5a18b831329559601e80390cc5558e1c48ece91ef251c47b8204aaa704041df9553219d558625293b09d173a2c205555f98322e7c5dd8c230f2a2f52aaec1091d554ece9d98c2d0cfe2e829d9c67b0d122e8a884d3b318092e46208867b142a29c487c84b31722442467e5559aab23402aadcc05219a2ee2aacc9bb1ae153f662694fd18e13cf63b98777001e3cf2aabc385071a2ed2aaac2c10475117e161845e99cf0b0c6734df3820237ca293c5a70a4d554e4dd837ca8df00e401d837ca4f32384302832b065a38642bf946f160a23e493c546fa7ca51bc78955518cb2050277acef507d5553e78b88eaaa9b22f48ea4a9f84622a7a694cd290c35529e94e8b1ca71b2e140078d49294d2a9618f8441154a522c7f7803b00fe01f401c938c954b2d54405884b1549339e42d94f319cd53ae8ca9389007653aaaa5c31f045a4f12309c8470c2555260b387dc9deb1b842044ec992ee004475591d51d923bd297cc8271c964be217bc46b05ee12e2aa2c5e52a89551e1928378aa8b33f444c49819302391c022821904d9550e24c892893af224c4eb84baaa8307443cc553f839a1e72a47d48f2827238448094131205526624c94a6970b5264196816b1709529e0b48eb701061deca53953d8afe3502a4cc8e111020a54a4c953b8afe209aa9cc8e10ef22e242be887f19da392c72a86f3063253cc1fe8820aa6f0c64a7955359e3a2f4273bc32d1fe649c473b80b8a01b238404181690dda1bcc2cd900d0e8a102c0cd829f0afe0a5c03e55338d664c12411c94523091b5636a8b5511f2208aa98c8bd17f154be24d9526aa5b08f492c41db8776076aa95cc231c5e2eaaa94c8bd1801549600680112a49549e49b8877124d298e0068011001e298a649c899192646a2a92c00f155d548e6cf907eaa431044717907f172d547e15d88a8aa3b005400b832eaa2b1ac40f087c08b6716fc2d98896a92b119c7ba546981921c3430d53a58192186a210c41f08412a9646e8aa4853f) (q (ReplayFast.packedGroup 6 0x4b1c80a87ed240202ac2bf807f0ff608247e9455b8ab61dec3bc8b85271a50c44bb90368ab71dec3bc855f0bfe236439292e525c63f24900857f202a21e4055855aa09717fca43904a916f22dc764511198fa2f8c20e8c108b1f163c2c487968ab7156c99645338a6613ca841cf87120d4186246888112554156a4c9162a09717fc376917d258d40268ec8da710413fc61d8837a9f931c943bd85ff11b22e147e480592862153474f4e1b8d4e4892643c04d027d18e682a89048abf18e43f4855f277a18e449f85ff28961dd474e8131190e349c43c806111b2468c70d86f50e4e4e746649111212255945259027093a06d43fa83d71fe2420c01f8c7519022f2c609915717c9386e09888d91c3518e62af8c870eea18e4830871b1f2918e62af87750262321c69385ff11b2468c825871b238634f434781bf0c71321e43c877511b2214ca418cd71495157e2ff88d90abe1c6c3b28d3d196e0b2c09881bb0a8640222afc8790abe321c3ea94ba990f509c6439061826223643ea8e1a990f17fc80a8879284e1de43bd8b3d190e150c99687d501564b1a2afc879284e17fc46c855f0262249469391a32096512c2a1934f13760b9c3fa88a5037612747d59433051a0972825c13111b2386c7cac8d910f224940988061273a1c94a5c8f9512c2123c525455f90f21de43bd83730abe402e43c88d9201615fc2a1934f13760b8497988a5103d402e6b3904105c64bca2afc7790ef6361443c8b3d06e6509c03085ff11b250842a1855f002a15fc80586f100ca412a2afc54309ce157c97247d58faa059a7cac8851dd74a64492848d12c134464998f9495fb24fc8fe464d98322fbc9708bbc8abf17fc32684e709da480497143738ef21dec52540618fee0182164d2b526be49345588abd222a25fc4be855f084e403c1648b9c80c341842ff88d9290a51cc3ba869319e24f0c2a0853f1cae24bc49b942710f2405409893ef01622bf423084a306e649b4a09810b0ff21fac4638d11105201340a486f50176018463e8c2917fe555c736406180c230945fd95571dd501860308c0317da43b45dd94f517a901869fb955700c254bca928bd3176a17948988caaa90b41842ff88d929d621e4a1395310ef21deca428a4b1dc20b943f59278aa6321e446c81312a22349c2a1934f1a1e0b9c7475485a84e17fc80a887911b21de43bd8b3d1b0a292c31f920101565212a13c5ff202a21e446c8059170a0cb4a138b51286254f2a97c06117bd54960308bd6aa23220ca88551798d230d48758baa80c3109c03054eb8bfe236475e8879202a46547a58b510afe416c5908e5f2a5e4e74497901b292139b66148bcd18ee30547368be6a98b0874a5ac411278d523e7088bbaa9172acc1c05481893624b2a30c399172d50c63bc877b00213c5e213957080c33c5c030542791b21de443f9482a82707c40c981970c754fde5fb8bef17a22fe45db85e5105649ac5498eb8a7bb20ac5fc42c9884e272ca248dd503a607ec05082c8a79b53148fb432f802a005c197903ea6c317fc9b0538f81a618f264dc6ad0bfe4c0406f83cb29021ab40b38c9aa6c3480431d4af595ea18f29afcc51253f22f45fb524da0de4934415929ea22b2adc55e89f112fa44542af52b5a56a300c3d08bd4a56b4a7c55b8abd13e225f49af855ea53f525c0308bd2a4f34764413520f8d5a4b4a7b4cf6925c944562138338a0c3236449d906123fa4214673502f801a25dc007902ea10b23643bc8d74a0c324ec46c877b241d3a5e46e887b296932a665481669d1b421459a4d6790fa209a372c2910dca1dec24c8130947f24ec24292f28dcb0a4437287750ef21fdc6c28a3f1acd39de6148bcd187631bc85a8bb09b0b005c0078543110a41826b3c2910dca1de45c28d669af3306c5df8c2d188a42d45d14d67802225dc8174a3f970a0032372c29111c2214c51f86e499572a4475c4a41a21607c2372c7eb0dca2904470829110a632ac673c879149532ae14888e11106392c0408cab1d963a5a520c8e10522214c306816b1acd214e24b92988dcf310c8b58c468dcb532c14842db86822fe2148c7f1053e0a440b481c31d6e445414f82910eee23847a58fa48523214c14f86e70c16183430282911d1a353c3c442918dca1814306860b115e23843b182db05221fe43f587f71c0200dca999547202610d4460ca0708151b9e4298fb1053e1fac37388c1147f353c00748c1853e214c7d888c10fd61b9c3fb8a3f24be292ca928e5900220034531885d0e164ad400c85e51b4928fe7d887eb0dce1fe447091ef1e960972460c8e11e7e3ec43b087630ff21fac3fb86e7009a25dc7559547118254ca429c7f1053e23845208a3f10a6005c19588b126c21b946bc4853947e557c14f88530c161814abc8e8c90a728fcaaf8a41053e339c0b481c300fa23844298d8499cf04d414f9579291e1e2446292789953169c6544a3f94820a7c4708ce7115e182c30286e5147e35e66bc8291801e0a4420682eb0fee150c8304a3f99ce1814306860b115e290414f88e11c023a345a88a9700fa00643fc87eb0fee21749c78a3f29d6129a673c8e100b2339a6bcc1c31d6d339e4708f3f14820a7c3fc87eb19ce1b9c73b81691af201f42bf91872a6e20740b387df16491b9e47086e69cef00340088e7699cf1fac3fc88e11e7e) (ReplayFast.packedGroup 6 0x1c2c81982c890d7312c6038bf1188e2efc3eac4170d764a7447647bb80c21b9446c9085127654423a2c259118e0de22b0d0f10ac10fde276854287c3045c0d28f24822f0f840d287bb0eea00fc1fb874522c61f5408b8d148e8b181403088d9010a21fc2be8d69196e3f240b08745295220723eac03f18da018462487bb19021c2c1fb8c1307c2069446c813110f24ef42a0853908c2535461c8c2712c219ec6b78417156e2ac4526897f07c60a0440f883d1d2231d23ddc3f707c21eec2be854125ad1eee1fb803f18da0f843ba81a522c63a7463d80611892181446c813110f206fc82b87d51a2a197437a87c90a5214e43328a2b18723b9c75746859dae033a1fbc03f0eea06941fb86850f764152342c3f7007e0f843ba806120aa21fc2be8d69171254e4676816302d60ff43428a7687ef00fc3ba81a507ed1eee43f886b1e111a166648cbe8cfb1a145d1867d17510c6618c94f328111086006958e87c31dd40d288d9195a00fc636813110f2249469e857d16ea52e4210882718f62da43f385290a6e30e41f087bb11850f8646c857d104e0a042308c1300c23124a6687d5138e23e46138eaf17ca2aac516841102960f8269ec1a50eea337c46147d58faa31d2210c57d2081107e20f944f0841188e496862312512d56103825c938f21fca6689c712de349c7ed857d10fe021446c94b9104e3f845aa8ae716132c245554cdf8262292e43c849d14951f5642287d529450fde66f916309320fda66fc8d910fe337c4924cad834a1dd46564cdf8afa33b47258e5528b623e41478820995b2364098887909322494525857d1a9e52e497c4a8783022a1a64ac31d01fa3fc259ec1d517412cc60d78554945730e42828c748ef7310c6568c688eeb069403088d90ef61b9494c888505c633a476589250eea181484888270fd62314a9b859d10b6197437680631d751dd646c81a5010601843bd88850dca4a641738775010e4af49a7477b834a23643bd848d25311dee3bd88d9034a28ac1758eeb167a2492515c929125a21dc4b0477b8ef600fc62b88d911023f045158845212128ae0d28a2b007e31b43bd8c5718f631d403088811f820b9c46c8c49269e42442948539105230e42828b311d5d2cf6452909095fb30345fb846318410e461c88c949457236443b8cde938f236449649ad910252023bdc643034a236494c849b11851de620989888eeb00543f3860b09da3b5235bc5430fcd0dce17f9464834b1de43bd8f6d034a0dcc35b46d58fee32621b9c37325e624bc46c952711022e143bd87790eea46043f587f7118e150c7f089d90afe4f8470292b329e602d235bc1a500c21fe41b992f3125e24ec46c9527170a1dd44d68fa10d6e30747098bf318aa2f0420b8e288d6f26b43a38775170a069446c83732a4e4bcc49d86d51f42544c85e84170ff2220435b870b1ade2aec55e8a7512fa29fc3fb864c8d6f2fdc5e284630d6e1aea4d6c1a506e64bcc497877522a91b560d280610ff20dcc979892f12762364a938b85180e311c60d8c4b177e1b546888bd90fd60e647088c448dab01840d2837325e624ec60d88d92a4e311c3fc8bbf170a301c4978c4b082e22045f892ab25c21ade8988a1286e722043bc877511b20b9c171934f104e1fdc77e41a580c20dcc35b848d0eea32244408b85058e1d1c46c8afd007e2d2c5c58c6d18ae312463d8c810e16412c1b0825b230214a436a8ab71576293452b8a750c3619143cb8799013e069408a85dd13591b56803831d23be405235bc8d9126a47f21b9c7750ef61de41b987f320150dce3ba86b712c20dca35bc061007e31243ba8c5718f62e146098c2718da2e2c58388810ef21d1c46c904b1cbe096c24d87e70daa34f463a86b71796203c17f85451f2a2f9488e841123e241fc10e89f31b3633446b58a1323ea09b458e804523a22cf235bc25b11021f9c294849b170a304c0308c490eea315c6368c890ef61de43a388d91a6640dc3fd8be5145a28ac51886b71b0a30e42a184111b3629545398e010bca15fc71786450f3a48045d780ed038e271a825c775118540de3f787fb18ea3abc61c4f95a3be1b726c8cbb91de24aba69ec8450fda506c2a1445d89aa136c9ed93e70586065422e4d1187660c744ec4b3d9cca1fec5e5455fa872311a2acc61b1885018603087f30abd146e0df892c86e7397c461416d96be48245ad406191b20dcc3b2855f1a7a1a8c03080a92435018646c83730eca34f42af91511a2217fc38d8cb702da018481281bb026105b646c8083110238140b6437386e615642af85190a3617fc7ca813110f232dc6c889bb243e1f9a2acc559167a0dca817c82b17c53ffe5e6882b17912cf63bc877b001a22042af85ff202a2cf40558ffe916f31cc6348bab178e361c58e8c228ab30dcc2ac855f0a32143c28d85ff1f2a04c443c8cb71b22487c99645598abe0dcc287877b0ef221e42ac932c86e70dcc7ca88b69fc323648ca4fc9810a15f476a48b786e617fc46c8cb705961bb47e491e728a605b445b90df293d22de0308169116e458a0b6c083170a05b27e4c55f11b20dcc8254f6da86240ba1b9c06106e63f247b64c8f991a323c5f24fc991022cf2702c06500c62d3442d857f1c093db601f8f6c8ab722f45e843a387463f845cc437390f20dcc2ad88790abe01842ff88d90c6e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4212528c693079637a406f92b5028a05244a38a5094830f2c18e8eed219e06d4520532f8bca42d48828a351eb225f45498f3b12264332984cc4118ba0d046325077a61241da97cc5a506ba43c431a873ca5d3065c0f64b01a50206742d284e9160201a23a1d281033a1f742d284e902ce01a43a182b511a22092971c6010a2e18fc94087dca5af2dec0308b92a58b1d443a48c0100c22fd295ec8db2add4ad62fe86ad1bd2326c57993010b4a1d02651c8e719464402950d0590f0d4a7693392e8a5374ef4627529391ae2072936c0630e811de64858fa4882b10543bc5253990a1d3463250c583aa43143cc5069a0d23212926cc5118b21bec6275225966a029c746521b8b9a3aea904c7470595480645e8c50a3a322e462851cb9eb24412523c055148e494a8e1c8bb17e9468e621877b1e1218628c4c8bb17e544fe205840503764caa826d13f209a4a4a8b1d28f0c3a455e61d850518ed3a865d28c511d4230728a8cc290e02306a898c41711d944563b686990cb9437e45d8c708c4b18943198ffc820b182408291890cb9287e50f8a23132601542de82a6a1b71e8499a92ea8c7323543978638a17b2fdc3a68bf4a15750446425091821642160e0865aa0af22ec5f64ae98bfa197c32d81c115d1415620891131c99412e37a928c85170cac1455041a54201a281bcc0d180a43ac6084ae9a5aa042c31d801514d31cdc29043d997660e241b0833113e228bc5e783d507b208742558ecf06720cf4626840f01761fc463f8ae9128e130c6428b451056305c8808fc709ea29a431e4ae9843a42ac5748c8494ff3bdc53f500b8d5a180c9c75007920624144268e14954f401c5534a8d905a2a32803cc79145e313467d821d0ff22f3a753c94529c643fc9698c0118563a9c5e75003920a213469a4ff1820233ba7f0c2ff13e635ac04c4fdb846601a27e7c21d1056499a7e6c6fd2a813f266228c5f0dee31a27e0c8af0c0e53841ab4f959d36319463786f718953c269d98c330d062ea230bcbe118be185c634455d8aba01325a0c8d516813bf646a89451683240c48084431a69199e94092148c1f1fe43078c7d0df61f2418e83bf0e921e343338013002e3bf494290b301be1ab4207835b11d6538455883791f12267c4ae86c911ae24742b38b409dfb0c7432186c31e4e22c446b8f088ccf1f243078c7d0df60c741df8749166a02ec06f8c470cce186c5248d1f133e29bc3648567117231fc43c88d726b63bf2307c60f1bc624bc7844f6da50a037c47e90531e4b1464320460f8ff2234418e83bf0c861b0c3e486ad11623c9c59a80d101b6183c58284f1103a21e4784c8b918fd3bf63fb83bf009a1fdc61b866f0df61d247e88799156e071c5268e911dce3b946234eeb81da286a773c6650d6a1ab461b93a7188d3b662828d971a3e448c76ad4e50c393aee0e087828f1322bc27947838f0601843c44e9d8b521cf272ad3e706aa01a2714c0610f0624aa179c2f308ca4772709c9010b461f1a3e2c5c90baa1f12534c6010c0629a2702c3c520e137a607083cb0d5a4de40a44de18896251c4814681989a127c3408de91bc2319a6f4cc7f179e313463c849f187a1a043c68b750bf237a470086f527ca148ca2c4e01949e18646264de996ea3d1451890cd1d5e217429494291f564d1c3f394c705ca15fc88b89769bc323445e78c3d18f231fc6f486f70bca186401f9073149e347c6418c5b1e8a28c453790cd1d5e4414766885d0a522ecc3a386a10cb6378440f82070fcd37a66388aa7128a240c4808d2d8e66414a340cc3d189a199434086830cf6320c5d98c71079634b2210c65d01fe10826d4c6431f49361618f8359258a038416080689a9f1a5464f4d3d841622b46d4881f0b3a209a68ac03f1825338e21382ff265e12ca66fc4ab06624fb2662c8b9181132de4568693251a47649b04cad98160b545ee4aab97d60b545e848d998261e845f240b18cb6197c3be877f016200e475588811b511eee81887dd046608b48ff859b00d11d96a5e9408893f3134a738c78822f28ac6244061822e532c01f8061195a304c08b887f26aa320446c8765010e24944a08c27196e2af44be892d010a127c49e8c7b08c21eec3f794b91796264485f8aab17c9018603088d9022e1d9478c4061822e1d945c48060970b0e3c5d74ae3833252ca030c061022e24cc5c289410eca2364098929b1db2230c3028ae31b31018601f8bfd007e045c4998b85182625046138c81127a31ec0308463110244c450986bb17961d9446c892d082e31243f790910ff631d4515882927f52e1601f8b8520a932de9bd8829200532b62be887f022e1d9446c8ced1c9655d437993e129112e26098849b19bd2c2624a89289557021408b876511b2544436e831d1fc2392c11688cb161129de41891ca8eeb08b4aa443e19f9a3fb2164c8851249069686d8bd2822f045c3f5811711b206940308879124a24ec0988de907c21b943ba87bb1db20b2430288c50cb90b2603081170dca1dd40d288d907c237a43dd87f70591271ea838c068f7704c446c8cdf093a15f45ba94a91d2d0b261f08061022e23640d28879124a24ec37281311a4e11846f487750d861eec76c849f0a8606d49a787f9118a231c7478247009a54c40a38013040e08049e78fcf103e33142bb8829285e216c14d8ce326be) (ReplayFast.packedGroup 6 0x36c068827b056601a413789030b522412137c31f08820f2c1ac80d106ae49fc37280db04f6080c46a8945125e09bc2ac8fa491831fe454f4559863e0f2c1ac80d124fe1b943508559010201f43c38eb28ab30c7c30388b084f70c7c22088d515a509be4a1892f128e251418f844107960d6406880db24fe1b941ab827b0ab209bc62d8c4d18e2319c63f88c1153f1fac50348c1953e203463c8c3d0bca41ca137c31f08820f2c1ac80db06ae49fc37280d10ab20acc034820328de2514497894704f641f446a826f0fd6281c5828ea90aea207442e88c11dfe118448a48c1a76e32540b74559863e110446a8b790816124c0b7426f8fd625141e5844124fe1b944978947063e0d5c1ac80d104f641f406d80bb11aa09bc5be8c510dca317456189c5158a29342ac86cb2182052c40688c084df2b1452683cb088249fc3728945128e0c7c1ab835901a209ec497907d0176324c1378c41224a313a649c31f08820f2c1ac80db16fb1bd42aecb05101509ee35083cb14820254080827b0aba3f0432f426f958e29d456189c5158a293418f844107960d6405d8357128624bc4a3894511aa1b2c0a5840b1d163bfc503826f0f2e203430d855e84df0f2c332880d193209bc13d80952962129a569d3df16f12b464258d84955f03845824a9d940e0d5a54bc6f721d6298e6e68f7294b711046824a3b8e9a1e5a513c93b23fa4c0c909800c941f23446f04a0590563f424bbc0992256441244ec1d50d121e7a13ac6a11482025408082750aba19821f0c76b07c1049e228890281f721148cb401980322d02074c8d11096532201ec85d104100de37b90f2805b0034812401995da400a008c85d2241003667380fb20d6003c0068011007a25dc00c91d5269e4e3a00cceab12ee340400c86990d421a740078011001a4e9c3f587f92ad100660078011001a4e9c557803d1d5625dc70c8661115e22743b5925f14c62b440168019153a38347648d012aa6118451d916d2282296a016c00f0022003401e8eab0cc222743b5925f14c62b4470c860516fa4e9c55786f70e8e22bc0938037119a24bc72c802d0f32071c0ea814714b500b637b812714e229bc5268d57251e4b4471880bb081e0d648b64019918e003c008800d007a3aac330889d0ed6497c5318ad11c3218145be93a7155e1bdc3a3801925a60f2452d8e9522d900661c18361001e0044006803d1d56198444e876b24be1fc400c8a6315a238643028b7d274e2abc37b8747115e22ac093803722ce0bfc0168a97140a45b41ea80e90282071c8af8a0e81d322ac074819b03322412507c1c703e2446c72684b9032a49f451d4a0594c62b44007800d00221fc400c82ff007a3aac330889d0ed6497c70c860516fa4e9c55786f70e8e22ac0938edd14b607543cc8a7912fa3cec25d8461279a103c5898ad3120900b65318ad1001e003400887f100320bfc70c803d1d56198444e876b24be18145be93a7155e1bdc3a388ab024e283c502802d192645b476e8a5b03aa1e645388a6f14f229346ab89c512fa4a3c7e88a77272e35bc3658e53017e4e1c5134c9385fe338c718842708c211b42358ab71572553c49389f11e8a032442e8c9294c70044006800f1c3218145be93a7155e00f47558661113a1dac92f86f70e8e1fc400c893b21fe36747b08a5b22da0e0c1e7927b21e6459c68f821d14de52744008ecd14c52276008800d001e3864302803d1d56198407d8787113a2b444a98d0b240d2276008800d001e386407d87f10032227401e8eab0cc21d1c45788ab274e2abc0938977271e2a74680936d06fa554c8b6846107060ef452d891522ce031c5628ac905fe29344be88c709664c9430d840f25ee2a5a9d3c693279d4de64a4872f1bbd049e006800f002219948128127279e50349bc8a63274e4fbc337925f203a254c07d92070022003c006946f064a55829d3d3a727df049c812937914c6003400780110cca4f3ca06867714b619bc92f94e32a994f3e2fe8e18a74f231c812538f917603ea093c00f001a00448128aaf024e5034334938e8c2b365c6cd8614824f4094093925f0cf64e3e3fb8a62824f0044332800d001e409470c8eb3024e22bc9bc8a630d06296caa99206a6f31fdc81253358e5e18ea73ec84f1cf940b6424902ca2534904a9d4d958c7a33ce2d28f708d2f0704086865519e5102634b8d9488071024456840295832b2c560827ea21331343858c84a113455c30c4d29987a2f5c60c86110f1a2e84884829118621bdc3a68e9493cf1bdc76e87f727661fe43218d29186a31e45d58bc70bca1d3402090eb14e229bc7ac89c5220a154c364850109ee16dc29789e7144934a637b8edd0fee4ecc6948505266a18645d98d1f0e9a44a2694c7f70dee3b749d98ba1187a2bac5978bbd0e9a42243cc87971f9a072c0ea8c19078a22ec5f7938d08c20a946948ac5158629346ab861b01764de2694c31d122a217443088891d0e46a459a821b017634a43e7538d863a0f1492c8d4b268f09649125089965e2dbc37b8a7114de29e45268dbf1aae25f430c861b211213fc05d80c5017e009c9a38c19078a4de445d8beea6f30c74737835918764d5620792d0a68f0bfc1d288bb1e76099c5f784612a594cd633f86f70a0a179430c8a4f1a3e28c45379105179e42163a68ecc9ddb0c741908e170552)) (q (ReplayFast.packedGroup 6 0x7ba774c683251e18646b180c5017e4a2a69cc60b1a71351646f829728f919d637d92291fa119ae7d5917910410bb6247848d0059077e0168257208a21f41764105814e19ac5d781050bfa48f43f68c38820b19ac5d787ed187248f433280a703be22b43f6903b0a362d44119806711ba237c88387ef020919ae05386650fda1fbc81d86750bfa077c28d88ad16a2019c11988dd11be441c082c5170cd60364774810506b60f6c0b88f368cd701f4146866a96a34a8ca0147ad8eda3f2c0d987be8cd7083412c87e32122197a28dc0e10e6218ea0efc8b1204e077a053c0a70cd62d44073834d007e1824303807d11561eb42048d45269e09643f0851b0215351664186090c0e01f47768e871a893bb63d68409248204247ce4e559a6a46123d6c6090c0e1da43b6867d955a00b2053c34d0cd62d44332865f0cb607043b08769014e00b4085852590fa46021a6c67d2391029e07387fb0cd619945a8865f020e00540538e550646004c1a685248f5700b412e91ee8a4b197c08380490cb6070400a80a70fe60c8c00987ed29d20d741ed8a07046e019c15c85250aca171c2fb87ab0f5a00b42c084d905d620821a6c0490cb6197c0e087ed29d20f6c1a693f1086a111c92087e704ba2da404388210b2e39ac2b24e5581ce1fb4776866b0cca2d4432f80131caa041c191801307b64892776c0130cd619945a8865f01ce3bb402487ed1ea63dac2d38fc49ed7029c1918f7c9ea70b0411b4eed80263956335866516a2197c32d81c124821f9c3fd8251208640ea0efceed03bd381e45c8ba49bf322bc83a4dc390f2381c9a74b518cd614e4073c0e7175e31243418c38955f514463f4a95810e21ec9a0494d9172313a44bca95112d205e3a68c42902330cc3a68c3c8d6f31e4634874d18bd15362af8796899f120c20244bd90f612a643e802c8783120c016434b85521f9c03f89ba83bf22bc1908f5283bb1834305807c81032fd437b8bf680ff070c7b5403b8076010c2d385a903ba0f04040807f049a08942a5820d102e1fe445885fd0ff6012c13f84cf097a4bcc70e41dd81b2180c31f407f8076010c2d3859d00fd062ea0c8d32810300ec02185a70b3a0f041ac835701b2089403fc07d0c0213cc15487f9010101f603e807e8103405470e4043878241c49f39040807722b401d8081155e010a040c7fb0fde169c29087f522b2406c02187e101be012ca3a403b8ff21fec1918321115a22bc01d80670b3a16a431f80df0696012c0c581dd0f12445c03fc08100fe00b20eec3c10fc61f7c13f8309236d062e1918321115a22bc2a68dc309e62534154868680774f9c3fc87fb06460c8445683c10086038406f806900960c34a3a82510fc600ec3c4857b005a062c2478131297e419c269418b863a3e72021c3c1262607740c581df069e2c14021884b1c2a39bc1af819f1b0a09dc26981bb0951077e0ee87ef0fea0f0498994f310b6077c2d3887b102218fc0169027115e1804977822500f907763f787fb0fea0f04989808710fa09440ee94f310b6169c31f86010bfa1ada0eed313109638546fc88af0fce487c31f418b8fea1fec3fc87ef03ba0f04016887b03be23445828043098a37e40c594ab1dfe0c8c2a6857b20b5077e3f787f507824c4ca79885b236e169c977863f044a180c3008b5083bb0f0498981e303ba077c5828e5529e6169c801c6410c7e17f435f415d91ba05743784fd7a7b6120c26c4d1d843a0e1c7678d1d25753cbe3808c669df731243808c6290e721cc438802c8d7b1f0c3e085f10d793b2682186629ad335a42be88dd0ee61814375819110f62dd459094a1160a53ca75fcba5178230bc61f801b18a53ace3fa825c9d57318462a8be3175a31ac63e86730e92075437d8efa9d5325048fe42b185620c5274bc8dd23b21bac8c387831fae169c74b4ea18762433a73dc93d0ed624aa72cd20324c9393e97487bc9c3330ac0308c1e9c0f2da44134de1933e2ac26e4c04721c2040475f81b71cf535de3bf877d0059339e45c8c1c99274e74a484b7d8e5e24125a0c5e50df63692569cd7700592036a5285a08f1723545a088570e6a111448246af8d5e00ac4a28aa5081e1e2c4fa8d31018e0cc43c6880c8f1738bc3c58bec95a31a0c2828e4e901b044c9858bef117a381c98646af928a1abc015880d02260cc41ea88cc954b234448287351f2d2a7e198841106723724a9094229287307c8f68bc28ac325bc49385d512510a461e28d2e84f7169c31b426f810e129a101c505174104d6101831f04f6182409a4203852209ec101892f128e2514137831f088223542b09027189e314483e89a1187e1bdc7508a71149a186c05d8fa50e7f0ecc1ac456191aa110418f8203125e09ec45c8f2f015a0d641d99528852309ec00a8013040624bc4a382910bfe2a922acc359140e561213dc26f063e110446a827b0ab20d5c1ac95031182102a2acc8c7040509ee101827b101611044638ad0856718dc31d85a70e7d09ee101892f04de0c7c22088d505664ee413d82b7851e385213dc2b7033609ea15bc0e504f7231c1ac420388822354482827b04060184159c725052109ee22088d5120a296c18f80131f2e018c0cd85b08407110446a8903120a16a452d831f27720adc70a80690ac2066c10185b084df0c7c22088d5079649fc1ab83590dca) (ReplayFast.packedGroup 6 0x2f8c0d28bb521422f82667c5e90e06333c4d753f1a7e22e7ca308b98a7e34fc41cf839b17754fc65ea83a5176907b62d08f2303d90ea660d8b9f18321a0c1d44d2598422ea46068411018e34947174f578efa3d5a77bcef725a14fbe63e8c29176231bc8218c3a8753306c5cf8bd50752307a9dad167115641148e4532d90fe2204016507591564ed483a92550262182430386530efe246c99653b5a2ce4ef448e93df0ff24ed29efcd1b0a823a1a9dad3bd118a24e430285fd125e3e5448f893727be18248b387eb285e4ed46a48499277715040858660a76b3d1c9f68ab7157629344f88a75299e468c82d93cf27664eec4e38fe327694f7e49d88ab27be1dfc3be91fd00594f7e49d88ab1252123c2469303005944868908c4c832b1fc44a28d35120a0654450c8a10f8134a66948c2ca7ab373482153cfaa1e54245ea53cd91aa4f529e0c8d5125e43029ddcc0b180e2e7493d8bd2a773237c89e43f785c646041fb8d668ac34bcc43c8f1903861e0c2b08b8d0ba23a1a80fc7f10d4a407c46653b7973a1a2460653b597562e5c5cf907f17312b465688b96a74f240c7c390c2a6a31acc6f1520799ce30aa40bc81718812ba632d865f15d207048f5d2d50c7946fe37a8f62a0df2f445db8bf11736006c5f74f4797ea317c6188bc317ba2e9c68e8c409b3f41fc6cf91909b333afc5ed4ce9843a00da643cb9f17aa006c60d4877983e11a460540b9817201f235bc92703863d1a30bc02d0f0621dc67441038d6e185c6224039820600e2345cc870d71162e46d893b0b1503964078d4318f20394330865f0ed21db445791670c0e18240168257265a0bac1c092a881cb203c61a8d430d1631dc4a288cd18f231cc3f1854101ca44546cc8b6d0e5e439c31b8e558196487a6cccbab18460e949548da11e922f84607919d142a27c454f40e5915622bc30485fd0ca6168479181ed01ca481c1ea93511ca9350e6a189390ed647ac3ef86608d172eac61183a518e60bfc6cc8c5f18f21a2c622870120de46fc230846f17f20c947cc838122ce1f8c32f51bf8e022eac1d282ff19c62f842678e35881e38d4968506f9846303c8df906f082e38d2345cc23074a010417f8b8315fe17f467891150cbe17443f1802d058e4e9c4148833106200a460791bf082e12cc50a8dbf13e222ec95490cb1a0227343458be0a74f308c1d2804105fe4aa46808be1267a32c442f8ab715722af46df8f4512fa09b444d9269264a08642f0847313293c8e2d08065032e3c8a9cbc1eb12aa13726e3c6051b8d360618e837b1b0206cc7764fc58b524a047e2538fa612249a051c30b01454d0673094bf2681080e1018ba288271194233841327f14e1646893baa39b25ec821438f83aa0e3c8e6537da2ce3d229b6c85d161d3a764828e9d12054d063b7802ca677103c5524f6fa606397c7b7802ca10f2f6c843875100c22fa2974d2e90e850826104937ca63321eca0c53139b7e3d647a28976a61b3c7c8b34b3d967a3062985cf270f09430e48090c312054be68b38f4a901b0c84191807c83fb07f441d4089901a1144229885701113fb669a91bc901b233c499880c94b7036c52d40899a6a022252dc3b106b11eee97c89068e7b0184499873c800f296c4688845230a3414003819d0f752036481890510b234d206ac0d500f91dc63b7877087c3233c3fb93c10d321dac1f090c11b5e3fb440653098baa1e0a7f6c8cf12723fb434c876b093a233498c836f19d6198297bcfdb06ad35ee1d282ff082e11a46bd9232a5df064c8dcc4d709ba0b7418a474391a221146828901033a01a415f874323714ba6468884b1202339407dc5a501f547368e69042a52f005c27891fe8ee31dc401651cba39629c2196c32d00f94a2e2e881c1005949fe6428c7118ce41a493ecfd11dee4c5a6dec94f12a631fc9198c2a84eb0c741df90cf012a36f413a525f928a538a91ec8d101f548a68b388b0a42725144805207836a06cc1c05203a452239a137c08504dd13f64b384fd131147b618f840aa3ab22ac802c81f0b9e2092464c87b2009133e26788df063e475445885fd22ce351414b950306b20ecc46451d591be0c7c0438295080a0bac45891c98c0e18148cbc81f104e16742c048c991be10142058df503762d84016877d10fe4c0c46486611ad3172c41344cf91be0c7c8098435078a281c1ac8405099e102c240802d015206346b4816ea2db006c62151678c12181c03e4ad591be124456a515f81ba067431d512b8d5a0f2c06f8144a24b4334615427d8a7e09f2700c085010e1292340c6810fee30f2340cbe90c22221c61585450bca19ec3fc87eb179e127c7008f451d7220a4468868092ef0bfc75c882912ed448637b8c668a9b15346214d2da30a34b4552511b94e229bc5268d5722c64ed4968511798c24c2462f5107986e3dcc6394df5881610140dd84a68c43185c3108d288c2f2eac30b8c228c4337d43108be3152e2f72310c5051bea188460f8a97184937d67868bac8c43031c0ea8df50c4143066d790752123126424b802ca0eb36bc49492970efe00b2835c8811aed419e43f802ca0b72f8c5cc8bdf17aa2f5c821c5e51139410653a90ea9f8b101ca1f819100d1035e06b807c9cb710ec72d4fab85964e1403e4f6b989a310c620855f01dd3cde99d9356944f235c5134eeda216))) (q (q (ReplayFast.packedGroup 6 0x96c92c8be3043a17f423d8d4f175a0e7c349824309ea1f4454189f7067a02ec7b883391162503c36b83b90f0e30945b6842718f911ee15486591f310be62fe8693038626ec01682eb05c61f9c1a5853f0cb23af419395591a6e554c8b6824283fb00fc63d87eb18e61fe45e488b918aa17f434988bb17f643a461b8b87168e2c0c083832919e2197c2e887e324c245bc1be8be308c20a940e18383077e08748728c25005a2eb44ea8a1309220104136847b18220be48c894c120fe31ac4f989ed0ec233444bf8c610fa242347ba83e30a0607f28b6c52100ce08ea8adc6fb1b6b109c7188db5165943a601f87f718f538ae37b85051c55437e06f92cca177074c3ce5075a2b61f4a837d3cf17362f441cd8beca0a32fdc9628bf29ebb181435080ff1eb92b5e26e84d5036a2b5a7f8cc2b18e22f3c85d8c3c9f9f22ec8378bf89f93293430e45f98bf2414404286ee993b0f2464e4f4783320afc1a984549c4324a46ba82c91a8712640164859a79a385442c924899ef087433d92b6958319ec95f42db91762fbc5fd82db17fd2abe63f8c85187a31e433d8e5c92e703fc3b686608cfb040c8b388af077e33dc6f9804c87c31fc4635925f17f504be3fc8103009a19f44b98cf7025e1fc41f08aaf07c2040c3508945119a0e0c0268cf711562b045f68bd1176e0bfc3f58bf9043a0064552904d081e4f1a560c3e11c422b041f081030d42251446683830bfa350c60d8c1921da2a942078e8487c325143f883e09a872b0408186a1128a23341c1804d19ee18144a287eb05fe22ac45d8c79043a350c9e380192099350e455840f0822241460b93d11a692b064a287f107c23c72097c103009a33dc4b9867d0d4222ac56087f1025e54d2560c103009a33dc6a18bb71582388645d8bce9a87040c0268cf70fe2350c7108bed17fe39b640b8e4f8fd62fe2710c103009a33dc3f88d4311763882310c5050c4138865608c2b190a205c2804d4d8ed624926a1cbfb158234a645d8c7e99ef1a842fe8609077e3fc2560c7f10d4222ac097c76b127233dc6a18daf025e16824b9c67d17be2f14610897318de2b04692c7f118d52b0640b81d092e7040c0268bc512e60efc5ef87eb18421fc463582ff17ee0e64634821d1582328c6388cc1925e4ef2651c46f278d2b0661091671156103c2088c0d278235147e3829703764cac514c26f239125ce5ef8c2102061a842fe86090fe233bc46687eb18d604046348bf7102e31bc49790de902f32cc7e78ab68cfb040c2fe860521fe363c4a889531f2a31bc6358bdf178a1fac3bd8c690c4320ac65141038bfa06940818ba9188630cc5ef854d8ff22f1400d81d18fd631a2081c10303a114063f58c7883a341d42fe87eb0ff25632081d1670c0a17f483a87f10c424ecc08181a5115e074433e885d0a02310440b88ab0a9a29c45378a2f138a1b242b3881d10521fac3fc8c451cca2efa33ec817276614042a68a6d157e245445d846117e20ee412c837883a3459c30285fd20ea1fc431093b30206069433e8ba703a2140637a8f95054f251c7b141d18c0a30c4630864303a21fe45e141d18bca43a468f8a6f0f3e07443cb87530eaa293c5188f4516f62cec57b91050a020a9c5148d4c854f01544b98861054d19f68b386050bfa41d43f88621034a1fe437b874d0fd6194c5298d1f13ee29bc8068ecd2a2e2e847108bbc8c434ecc0fb8b5f163e2b745f18b9917ba2f645eb8be90bca1bdc3a690eb14e229bc5398a4d138a3d1430c861b0d9213dc28080c5017e00144b18a3d1c8e0a9c42f856a82071fc40d290750bfa18140818bd517c62e645ee8bdf17b22f5c5f485e50cfe1bdc3109043100629c453993131769040e3f881a520ea17f4302867d0fd61fe469493b32b1a040c5608c1b1746205c5df90b5188d2b063108ba700362f0a310c6f70e9a188233ec1a520ea17f43028ba9188630cc33e8bc500361fac081467d8cfa069430285fd0fe241d46218c711752031c784804b22ce22bc4018fc90ef6187452788bb19a22fdc3e883bd0496083c560820c8cfb069430285fd20ea310c6388ba9018e3c248b388af0c3634945278cd10cfa22ec4018bf702061dec12587d1052e330233ec5fd034a1fac33e4b619d364e02556cc07173a30145dc801b181d19f65d48c33178a45b46344653a76643a430c85c984062eaa0d2c7f10d3206944a989ff245a182430385c90ca61da433e45c98c12042c33085c90fbe4ed24ffc08503c61db42d041ed881a4dcc20241a5834a1da43b6802d0ca618243038aac834b182434c81ed0b9241d42fe916703ee181445587f10fd61fe47a383d527e223344a281a50fbe195c8e48297209a0ea43e289c70e024fb4a1b8ab7157a29346df89f112fa05b44ff8f7916c22c6c5cb8ee917792d8630285fd1e8e4fc44e3870101ca338c17f906f105641dc5e941a58ff241d42fe87eb2b1a1fc430485c90c0a459c455866102162d840df81a50fce081c8e441a5a7e23d1c42e8eb7209a0ea40d287c59cda31f20d2d3f1138e0694380943719c622ec5db45c9810a4eea0f6d07522ce09640f693f911924d9a0f6c7f122ce096434c88af1f320de432b8109118e3a1c0f687c50b92393a9fcc7f122ce096434c88af1c024fe4463837d0cae042474382eb00594fe60f681b50b414fde509919c834b) (ReplayFast.packedGroup 6 0x40c40b18d39065a21244228fab0a2a01f4940819b0c1a4bd2309d03102c6237442488472562184c6a2881916161bcc69c860d00f92c2e8188163108e4ac46a288dd063e3a2c7f98b0b0059184e309946a96170c7c7258f4e8a2b3eac4708e4b0afa1bcc0c8816b00d2145403e432d86560cb2535c5a909ae13540cb82bd00d10c8e321878d0e920c8c5354ac19642370a528c2dd1ab1291e06e87270c7525e630088ab0e6e3854426925d051a47542c0432380c23182088c0df07961ab40268de91dca44ac0d9897906de044459c83230a3a4a0ca82835a86df17f41b78edc92f344ac1e586ad1dca06cc8058af30221218e06f88b28c1f476480d8da71039140e1c6850282f31b2c364817909c632f2275c8d5200e110c5768e15120111ee229903480e701c4039886287c30dec0a38145296203740f841b7814a06dc23d84eb18fa233c1f083d1240a370424589270fc2220c36393b087c306dc23d84eb18fa1fe44bc88290f5e11ec2758c7d119e240c0db87eb18e601846308c5506c20efc859925f07c2430c3078f87012e12543f0892692f311ec2758c7d0fee1fe40db87eb18e630dc5e4806118c231544bc8361216642c41f08c471dce183c2828a4f25ce2f8a4bcc1b708f613ac63e87f90f5f233c43c92f329963c642b086b7092e1eac3c185cd19d914be46b887923fa4d3c41382071d1d13aea65847b0a5e309427586d789164bca297cc6b09d6018463086fb08f606dc62a90b3188e14bc35a87eb18e6441c3078a4d262a2f8a297c47b2166311c0308c610df6378c3f58be30fee38c46d9910688f7018463081b718aa24ec4978939184a31f463586fb08f6236c27583bf012e0c9424a87eb0fc2094c1bd8c73125a2f243078ebb17c61734718935b0c4d13ae0db8dc088f711ec3f58c7288f70184630892f18fa24ec612893918d61bec608847b1c622adc4f8907f0ff22f2223dc1b718aa2f8c3f58c730c1e37020dbc0e317f606dc3fb80a500c231843f587f918e62f24026847b18fa13ac49d8939184a31ac1c686fb0a5e3044a568ab7149a27c4883907f188e29445f1452f91b63cfc5f18503843a0daa275d3bd014912be46d90c088f73304052436f87961a849808a5105531ecc77241cf8d423d740e788e100b244f4154865f22a60b94894434b9b760ce200cc8d5003106de3fc81b707961fac1a5436b89d638c21a5cc730fee0d2a0dbc7f922ce182445788ab0fee1fac63981b701fe195c92087e70402081c1a58fc106b60664587434b986e17f4623850517921814630812f17c61bdc56041b78fee17f435087f9009a233430488ab01c62fec6778145028e036c1a581b70cc215043ef93b5296224b469441b78c0a1ebc0db929123de49443c3434b8c121f8c7e0866109a21ebc94840a5807e31ec63f88b9117631545fd80a501c70efc08080e3115e090e6f7916681c70efc35090e1193e038c0fecda308f5038e3508c9f0a8243840e1955319d60c9c194834a814b00fc63d81fd048600fc63d80e3188e43a461b8bad0d061fac01f8c7b18fe22e462a8ed311762fec18e83b301c6311c8748c3718e636e4207844b18fa2c2c052850284872eb48748c3718fe22ec5fd803f18f61fe45e480410766038c6238683184a0e941218c6b06d60754043808304b655647bb80ed041e04844d787eb1b2e0dba121cc7f11762fec45c8c55007e31ec3fc8bc9063a0ecc121846101c6311c8748c37175a1a0c3c686991b421fac4a28c7318fa36e4207850321d230dc28283a500821a0c5c38b03156e2af451789b11b7e3d644be923b0bd212bc523450398fe22ec5fd831d01c6311c45c8c5525a2371c630436b98fe22ec5fd88b918aa00fc63d8bad184a43a461b824301c6311c3418c6b03aa0dac25281091a0209648b387e300fd0dbe8748c3719f631ca1b5cc6b18fe22ec5fd831d007e31ec1d980e3188e43a4372813518c231f4585874d0f321fac88d424381c631fc45d8bfb1172315401f8c7b04860ecc18e87f924b2368c12c87eb1d190be63f19258848700fc63d81fd8fd600fc63d90e917c6038c62387f92019038e63f88bb17f622e462a803f18f61a4c2fe87eb03fa0be487193c30fc60dac92c8243243e01942d280e30c750dae63f88b918aa00fc63d82f92786150445d8bfb19e2042401685fd03fa0aa475e87e321c61a4c1b782a505c6233469b836b251a090c4798229254625721b5cc7f007e31ec45c8c5505f24f0c45d8bfb0a8233c4084802d05c614fc3ef87eb21d2402217ccc7f03fa00fc63d87eb18e61fe45e488b918aa17f434988bb17f643a461b8b8716061d1c17c8085010e16b42ea91ef0a821da42e687731d0e08f432f8d4f18d6318403e80ed06ee0dc41ba8bad0d12137c2798513008213d41b58be3166a3bb405d80e100d20a6c281811f074a30949f38ca51ab250f2281c689136626c45188a710aa23f3486c89790a5d0dae10e839f21ca275413442f998fe07f401f8c7b0fd61fe445c8c550bfa1a4c45d8bfb21d20be423d865f021231fc45d8bfb117231542fe81fd007e31ec87487f90fd60be423d8d4f175a1a4c32f8c73179200b412d925917c60874121839f09ea1f4454189f70672140c192836b1822444446689472981140e01f8c7b18fe22e462a87eb18e61fe45e488bb17f643a40fe82f9005a)) (q (ReplayFast.packedGroup 6 0x492460440f19946303407886990dea208c60a8701181618143b0865b0a7e20346e340f18ff203c226fc80d116103c660287eb1812300c60680f104c724e48e440f384d6154411e8dec81e3303c2828c0d19461fc46088bb905fe30243349351173a01041d280f101da03cc5f583b3063a340411e825904d62cd490889d481e3328c7918c090cd214146069351173a01041d280f10fe2304413180bb030e137c6d8923289bf2d9c593820f004e137c40691fb1f413c8e37a8713230a3052078c0f1017e098e30e8263023d328e606861117a61fc43f587f90fee30446078ef117723c8c5568f8b1806205c17f8c15128a497c5f587af154a305c2078ca29f171acc4a9909a9e471fdc3f58c0f0fe230443fc8bd3181a1bd434c812f032a254c92b8c150e02302c3b08fad0f7a3c8c2fa85971f15495e3088d8f1559065634c8bb917a6300c40b8c15128a2a944688f8724260b0c0ca8b04a4931c0460580612391481645d8c16a39322e460b4cf587a233d27cfc6931f3d199e8038667230943a646790e8a32b25148b9c8d1203d45be6628c168b8f17d404285c726fd45b60f583b709b538e62a0865a85fb19ec282882f05fa34645488e709a2b345401f916d1825345637a8c0b182a23443088887234a38e4414941b0a4617e44a28d149c73301471c8c0ea2db301460785050fa21fe477845f991a2518ca2c80650aee17e28acc80d06b9454e417821b224545469f1822d02dd45365698928a2533b1447351118e8e1d448718c08a2131d549b750f18a0a3462877c207103d37261dd869f1b9143a64998ad31cbe1dc449450d98f9e1f3410b84fc9ca70bfc7298181150e264c5468eb893370b544cd94488b8b17d42e287691e551e9639692a30f461e94a3c50558d364382812d01d20131a4c3c14fd9925e233c4934f1384b23b260b788b0999f31bc2f28c7c82f3007c0bc49e78c22279a062c0c5199d02c603080b0953f12ac54f4ca3870a328a750d1671d91338e1cc8ce29be70e1482a4745864e1d1264ec80d29d132263039008958321e456046d58daa32225a4c3271be52b568b3926e948f17fc5234979865225e2190c3211939296e18e8a5a8f8317fc7ec46619e260cb232ac32515a9192e18e8ea08c1321e494946038c024532194d4d703b905be300832881b30c9c0b7407d81b201f20afc15f00f905960b2807c820f041c03e40d381a601f2068c0d100f905ae0b5807c815702ac03e40b7816e01f2056c0ad00f90ca6301807c815302a403e416f865201f2059c0b300f9027604e807c802b00540b74013802605ba085c01302150436009810c801300240f3453598fa2f3461492331875090e5e18701177d089e8a88c1e83db0ad4410411d8a6a1a7c3304009915e090c01f864b22ce17f4080807921b2195c32a810901da181c30488af11562ebc6248be503da031c609811d01ce0d340048c270736104419d89ed12fe1f0423083771a360f8c2f58281041a089c02487d90ac91f06812892c823b031c0308c63023a309c6fd848b190235b492b839f179507b60308361092a2d240f6411d8736031c0308c6308223f8c19d8c8113ea34c44da927b0c36047463686f5038e24cc3e050d9900219f2860cbad173e2e5c85f8b9ca163198432f877f0efa4ed2812c88110fe4092851c6f72a3522863989289032622824d6c8d7010e020c3c189aca0f3235c4a090359cbe4d02819cc6518de1d2462c5027836e3aaa528ca511765402e0db8bac94a32e845d48a5121dd3c269d98f091885402683c865a9f8335dcaa1800c9f57235c49d91fd124a24a443f848f00193d7e0e384ba9ebb24ec6854ee79ce63a4c60c4eab9d563092087d337021d2b4e46b8e5f093a2b4a435c86b18353b0e8198b9f17760e4c5f64e8d98fa31ac6088bad184a4cc47cd8c608c9b19346024e4b9252249c44087709b7b312c6208c071746306c7cd8c42997b409c81f807c94a32ea43a68ba68c2736f45d9460d89ba294426b429f8fd60a7a305c19b027d0a7e309829f11ba01848188847197a3d7c18e86dd0c1a182c03e822d04b2329487892a7041a0ec440c8815282a4fac70083809673442463846138fd6184c2ff8849053e2ce465e8dc391ba465475e807c8c27211414f8849108e20a401f86130fd632046098be518922ebc20e80c725d60e7c8ac8bca9b470b549d58bd89a9f305c6268bb3179e2fa41cf8ec28c2700fc03086131b46353c6388c6d1b7722ec45c8bf701c631426d1c7f700c238748b98f9c9a9f00fc0308845107a0a7c41487eb190231ec6418c1317ca312461c870b0cf617946d2890d235934a646e857d152933be45c8c2e99274edc6024b0b9b4635b403e416182c201f2309c0610fd6237458586130c0a3af47ce461380c23872007c613001d2ce62ff88dd0afe145c6494b0b80c21fac4248991161601f497682ca961721244c8860d11ba40c40b086ed0fd62ce2309d0451acd0a7e14f8b0b0dc90a7e14f8613167301849764613907a018414f87470c2640c40b188dd108e20a459c8b0b007e31ec6368be518924eac3858abb14ea3b3461c8cbd2886309c98f8baf22e6387265ec0611f392c2e818816311ba21245854b39908a3e02585c5ff273a1bc42bf8515865a3d3a14fd03102c62374030884928660a7c28a8d45033a428c376451591ba) (ReplayFast.packedGroup 6 0x2fac0788c030a06090460a45038ff2412460b892f277a1eba120c5031a2900f601e824108db1fe41e4c7f702210906120862d0e5e208a120c62d0fe218ac1e283c9070600f460a87eb1772300c60882ff0f1a2e745f580f115ca2d9c5938c0f1d8a52bc55b8ab9157a28bc6df8f4512fa534475c92690b6a11b4384937511da2c544c48041194e090475148ed81e216262c493588e1316d46018beb16ce2c9c237846b141511b623681c9097118b631583c518060f241c1803d17d61be45ce8c0d03aa2ee407882ff0fee30146498041208629c453c89b11b7e25f4090899d1d4518ae01e8beb0c563e7c466462b8c561fe45dc462b8fee18ac6068c050fe230445ce80f10c5a24bc49d8c1518060bfc8e687eb1d8918b601e94fa8c5700f45f5901d240900f6078831d07661fc43fb8c110c5613d433b89b30c6618b407086dd0ff236843f58bb923b21c2473a840f11ea305476288ed15723d1446b88dd182e302c50f805f1bd6116ca6892a7056a00f2384c62b136618cc3f58da10fee1fc43fc8bb90c5a19dc5ce84f518220c74078820f0e120b040b38c0b151a287c4794a8d8fee301460880f100be25146018c15246627546ab91288e1318ac4d986331b420ecc3fb87f10ff22ee43f586350c5a1b74070867709ea304418e80f100d23ad411b85a70a260de40ca81671232302c60b8709143f2e746028c0d192617943a691051b9643aa4d9c6770c5624e61d98f4d063a0d6415f87f70ff21fac11b8017032a33cc290467787661fdc18e87f90d5a42cc06f8863250a01340a282bf1bd23b9407e806909a207c44a28dea8c570ecc33b86ad2166037c320862b0c7919de18e86770d2630240ca816f117223ce80a8c168f5b0ecc18e83791a0206fc893419587660c7412c81948cef2e741d987f7180a1fc4608831d01e236843f582630c5618f436e88f3182a3b144738ab915763d1453a867700fa09641bc8919182e1b7c6069037121a39ca36fd2a304520a3469b467787661fac6d082630c561b744798c1501e21fc476288e7156e36fc8148b9d0fee30143fc8bb90082304433b823d0fc613cc36f859b0e82017c6018793874a3a8a33bcda107660c741bc8d01123206fc893853f221a4f0c3f387a3208d18ae18e88ab02de18ac78983591e9a3e2447e82292635098e1d9831d251a18dc455816f1e2606561bc8d01031306fc08640f18f2630240c480f1180e1a940ca867704c636823c9c18901e2301c35281950cee1bd42fe928d0e12139c9e1865f0ed21db4920918123ed1c2618e85fd11621a943f587f7251a47649448da112720ecc02f807d0a42369c12c859f06f234043d684a505c64904410467781e2301c0c481950ff22ee402f8c030fe230445e9867717a61c240788c07232a0622384c0f1180e06240ca805f18061fc460887f924be2ee433bc7eb182a205c607419583122fac0ca8939240911f63c2807c832b2fac0788c0703121a943f88c110dea1fdc3f588cd180a1fe41c18bb9032a04447608b9d1806010437e8c09214a19dc38486370c8222ac05d80e1203e047c9328c1513661764762847c8e1313d438486010a4201942cf92648e13010428d863b24ca02ec2ec90f7023d1bf63528ec10bfa4a3428d9265067b167c2e2419581e2301c0c486a50ff22ee446683830fd6303c3fb87f118221bd45e98ef11f424a2494680bb09ea0cf40ca89f319a244044158db08313062437cc7f118210cde2ff80b509d24b1c31b86ad275d062660680f1180e1bd43848c1703120cdc38786f9182a302c2ff88d30dfa21343c98beb1d7a263469482cb0afe4d848c390088f271c2490246fd81e2301c6068709182e062419b870f182a1be460588d30bfe22c437a941b01b241220c4c0f1180e1bd40ba87110dfa060c0c48187182a302c2ff8fb111a6300c58288b1283603644068beb209a2f4c1c2911309691c260788c07181a018460586fb182a24bc37a88cf120224149d6834f0ac10cde19b8c030e1230544a391be8e131fdc82480f1180e303437d8c0b0bfe1bd43848f71251a1faca05470981e2301c60686fb181617fc37a88dd1b863af4165857f171a461c3c14337866e10ce3fb8c04866f30342f28ded0e120cdc2198793194619bc60480e320911e4e5728b67164e2a3468a4433981a221c0788c07066e1fe438485e517723ae441482ff1bda12ac48586f515ca2d9c5938a7912fa412485987eb12ba303c4688a8d120e11cc0e6840f096d0cde38480f11bda30342a28b9d19261fe42f2854515ca2d9c5938bb92ab63ae40208861066e29e451a8ca30aa62a3450f8fe8866f0e9402082ff03aa26644ee897d024648cc58e9387066e2394219470981e2301c60685e50dea2a4c54c8a9b1eb229d44be87930e122e740ea879d0e8e1d44604928d278613d4294854e8f2715142558c0d121603c46038c930f2619bc3fc8c0917720134071836f05fe2fac8269557097137b660687f9198a34563f58c0e998b2ee43a990b5173a1c2645d8beb01c63312078cae516ce2c9c30880f10f1a1bdc384870d0e164ddc60587f100c23ec46088c1718061fdc602867b0bca1fac6078d151502365c53a8a9119462a3442f87f92ab5328e3aa953e951b179467e9545113621844c98a8c81e31fdc60680f1194636c60158c14994730340788ca31da6)))) (q (q (q (ReplayFast.packedGroup 6 0xe042308491007a039472a928c81cb1bd439787c501ca50dc415833c899317f434c922081971a644668383063617f409c94cb01761e9427a84e7249e487c6d380650196167c3fc9265099224249dc803d21561bf468687c7179d343660388bb27b91f1e6428c7918022fa46868c7e8f4b02ec34c88cd07060c6c2fe8139299653b431b90290ff215043ef853f0e5a4a8c397808b07aa160499089ff19e200b43d2803d0512208441486fda1560cf63d083df17d10c6e2fe81390d320c6c37e8da10e5a1b7c90f853f0fc60cf431e46df8bfa1a64782865f0eda13ee96a94db0a4218f218dc6990bfa04e418d8f050cbe1da43b687a3005a4a2496a83b3063a096ca0788b50fcd12863e38c7e86371a642fe831b0c7a18dc2fe853f0fc60cf6406807d0dbe22c218dc6991d8217f409c94cb243e139c033872d0b3e4a2403e833d0ed21db432c95590ff20c6c9d184a081cb03945e344a18942077a19ec6990bfa146c7608cf12a16478a09cc6990272378c1e5833d0bfa4c0457980df0f661e8c39684fb243e4f0a19ec7eb0272364419e897381c61a64a658a2910fa21ec3ef8973005928a646f8f3f22ce0a5c5148f1e9b63321463c849f18ce350e3809358867b00f434c81391bc625146c881b729961fe4071833d0f8f32146158c79180238cc5e7433d8272038c34c8de31b22415c0718945007a06dc45d8bf917de2ffc5f88cf31056141488c41399b221a643f58d43128a497c46692dd070604e419e80191e2a00f482b841111762edc5fc8bf11d0a2fba00cc94500310cf634c8945119a0e0c96e8d91299631e461e8be9179e0874626833d22462a0c4fb933b1d4d0cf6a658c2b10523bf4a6e803c8273251434c8b6d0e5e04e43e3833d2519350e6c887f91a8536464a990fe9a87532c3f580e3036e42ac6a188bb1b21368e0c681b89b232fe41118bec9a87532c3f580e3215606dc6158c7917d234de40b8bce9a53066420147bd80d24a8c3de859f0c6d22d617588b49a2b22f45e04cf390564dea66fc92529361dc2662c1391c2532de4588b351bf202b479992de99470e9486a4c93800e4ba260bd4f717320e4c5e84c11976a2f0c5df8fe3172d303e6188bd7185a3f8c5d04c0d83c6135c26d844706292b763808ee887bf2f845f1882b07be2b746078c0d11762aaa56ecbe1156e293456e8665007e2f94349869d0d322f645eb936517bd2b7656e8c0f807e2f9256ecf15157a25f41ef8be3176a038c5cc8add245a4fa45ea93f11f212b7655d8a7515723d1455b8a2f17c22f8c5da882b16be2c7c56e8bdf0fee2f5c3e78e730436218442f890d21ad30360718be1105600f4a4b901107721bd46058bdf0df6368c5ee87f723321a4c65b87731e7a23b4a074c0b8d3248b2604cc07007a242c3389093213220ac16a88b9156e49ac5e04c0792160292602d2591cea0ad45b44c03864a3d4446f802902de4b3c14b88cb26ce00b42bc8f9897a7350c4944bb98e8e4f0a5cecd971aae1f3447384f520952e3661a8bbd1832278c5eb4b27816602b40a24ae58eda38da556c3b125052a3649b940111b63d5c7e04a7f8d26380a50fc1c70f3526ce9518e1a933b1dc449248f58e5a3dc2479c53f01b123b624384890059208e18e94568e1325549f384d709aa07a418780688df31dc449541b98df206e400946f9815e06e400a46d78d1e38e2219c5a50a410c5e34d8c9e8483109c96840f185da35dc494403d8fee1fac60287f11822303c01e8c070a0a09045f586f9062e1a643fc80f126b230544a28da108650c5e3fc8c050fd6303c36b8c17181a0c5c5dc46f9a2de1b5ea658c050fe2304401e8c07181a1b5c60a83411a291b5e1208beb125e233c281d3bd25e6122c2b0443384822fac3f8803d17a62ab435980e329c648b428143178fe230441208beb007a301c07885050bca19ec30c8a4f1a3e28c45379105062e2e740718c0884831fdc60287f11822090460685e50fd6303c01e8c070866305c0308c0b20e638ac6048ec519823052219c43318061fdc602803d180e1fc460887eb181e03c41208c0d05fa1fe45dc8ae516ce2c9c66286d708de0e3450a8a93219a218472946d784821fdc01e8c07180a1fac6078505181a19ec07890f4886710cc3fb8c05007a301c36b86830cd22e7487f8c088daf00f460387f7180a1fac60785050fe2304407886190dae303472e8db08daf1fac3f88c110fee00f46038a4f149a2adc68f8a6f1462301460785050ff22ee407885e51d9a44143a38b9d1f56305c8948751182a363c6044433807a301c3fb8c050fd6303c28287f1182203c44a3935918290906a659204807b1fac3fc803d1de22ee412086d7157a29e437c88d1086618b64a2901e88671fc4608862d180609045ce80f1181a410c21946f98c5a300c01e8bd301e2337c60a46d793ba09045ce862d18061fc46089233086518b645187eb0df21fe46078bb9007a2f4c60a882b01e2189c473462b92761b5a120c03d01e21fe43568241077e42cc07187f10fee1fac6048c11180a140c04d805f1a5e305c6068c15222229fc894450397a6303c6028c1118122ee40788c0307320bfc2818945125e303460b85e50cde1d443cb88d114e229cc6df8f451b22556c738823d10ba20a490c87e68a07205c60a424197d6090404d920484831fe45dc803d17a6) (ReplayFast.packedGroup 6 0xc7483a885d041e19dc49c835701c237ac22d82b5254e20820f6d4ed0d4a07bc01e87f7110e30f45e7882b11c61f241ec8c2b067a12849bd917117d20ecc18e8da1156e2ae442e8dbf1e8a19dc3098eb91766098c10783a500824a8c3968357254e1f1c8bc81ec87b31a940f7803d179e3b04916923117d253dc70841ef8fee221c61e882b0b4e07bc62d85a107b221f424143d991be238c3e494ed07b20c7c5be8cbd207e0194031829710b6173a1ecc6a511c61f245f4833d12a648b491888cd18020f6455b88e911ce103c37a86410c6e45f46a2816e89071fdc61e887b005a07bc62d84830b4331343728f2f1e59120e42e85a7110e237c5e7882b0d4a120c5f4831f1d8232f4615829705fe3eec20784c5227d120e35288e30f921fdc19e8953245a48c424181e3119a30042d083d9037a2adc75b88e702de223a0f7c7c9110e30f40658699105631343728c670e02239c72e8ab70d0607bc5d98ec112e5169e3fb88e30f92169c62686e51b61169e44387f711c61f2466285a7052e05bc15887f711be183c79f88b110f62fa41fc83f3005a0cf40f1943c8b4f1fdc3e48cc523b2237c93c887b104a00b46d385a710b60af43008f3f17d20cf44a981e31fad331646f87c9052a21f493c4b7d863e32f478f8aeb163b06ec0094aeb863e32f414b8b0f1a89173e40f88250b9e160253bc32511be3d4481f816f259e0a5c8ea858107de13162028493092200b20f7cbe90fd62a9a0dac947078a112c26a84dd036a13140f749cb8e762a624dac8db010e020c3c18852902330bc62c8c3f1cba314a39dc3a50082075434485e5136a28cc53a8123220a410c05d8e628d3b0cb442c46399a0e3a8a0e4c4730392272a17dc2fb106639c22dbc6a5128a233439788d50c722df480f8641198a4f622d5cd971a3e3b543e8458f8dee441a0a0c0d30281143618e8d811002122477642ad8df6239c3a69041157509963528ec084070f2c3568de921bd05ee13283b317c5055e34c86071e0a197c3b694da8007372c6c88d370d261a64350869d0cca000c6f6815704061fac5d54157814a1994349869d0d421a6469b8d91000637b40ab87eb093d055e2f2874d01de29c45378a4d1eb2355c4e288eb11ce28141568831081e008c36586c902f6138c0ab8b730a19055e2f2927b251e02ec39f8b5f176a01540208a3d0aa616dc2b5400391c61cec61b8811187a30b45d0800302ae29c45378a4d1aae49ec94788eb17ae02ec58e415786c21e640ab81d5218d055e3cc81d518321e5c2ec84f502ae293493d928f17ae02ec18e873f06b6103c9f3820f25a22ac44cf86c90ace16ac4148157145e1f3c2c7415794be2adc502858e800737b45978c3710222bac5b78c3d185a2e8430c8a491a3e293455f899f14de2adc7c986cb0d921e5c88488eb11ce29dc2d78889055a391c48a89b91c3e11dc2b5800302ad37b66f68ba30abe2efc8e58f6a9bdb18645278d1f146229bc5288ded179e464c63f4ded8e9a43ac0524dcb8d321a7461888e30d261fac88b458f8e9a1b2407790eb0b1e138c2d7909c9b231a646358d910c8620ac3f58e089b231a643498d370d421a744738ab7149a35ce3f591a29a6f238c34c86931d362ce469b86050d2632a66548dc30a7e2c9269bc8bb285533ae6e3880d0afe14fc6548788963b103c39f4ad590ce207a4b4c8af0c6d0aee24583b703d645b426b82bb27e60c5416f8379115a526a400c44b0c1a0d5a3e2c06101490996805803d184a0294a658c6b263e311c0ea84270662238c5c38b03036e0e0c6308eab1d1a344c37d8f9b077a2adc55d8abd0236553c2328bc9286e17f43498f5914ea25f410c80bb01862c74400863d04ca30dc27a8689113a15448e985df249508ce3e282331ae618f41ac851710191f161ad87c506bd2246448889b05460b344b449758e921d4470c4001819a0004a8c48f5a20a22362a984f50a5240a4072863c90b323844ba86e4909f0cb4790473f863a1cfa3e3c85d111a423c3f347c5a5c620323d2ce1508a21ce470a885704661e941ae880d0f77145c3ee47a59c2a08cc39c88570c6a1f723d0c8d510b20c7c3d08e150e4a23e411987bb0fb91e8618f88d510b24544405884f1d3e257a398c8e108191bf646d913c8dbf249449384971aed156e11e934e8a4b0f545e88bd52aae2ed42ad8bdb1e3a2e645ea87f717ae010403094cb0fe22f745ef8be303aa1a2417f85250d262f6437b905b14e229e44d88dbf12fa048475183631e7514963f88be329962f7c0308bdd0fd623345f0892f17ce20ac37d91cc89933184805927b17c5032e2fe81390d320c6c06584c90f461cb43988cf1278648d490e863c89931fe494684c909ce4a2409c831b0a42019404593210bfa44548b480cb128a532c0558da723b2254c292833d17d114964a2852517ce0f7c014803c8a4b254c9f885fd222a4a34273928901762514a6585250dfa1b7c85546fd8bfa1a649dc46df807a34343d045259f1a0e0467582e31041132609c92890bfa1a64782865f0ed21db4016852525a90cf66428c2b18f234dc63f40cb8bfa04e434c80cb1e0a197c3b6833d0dbe4b5447a433d8bfa032c782876d0ed2149401640e5a75e022c56a40cb8d3223341c1831b0bfa04e4a6584c90176032c60583bd15ca439c2a0853f0fc6168401680d90cb2)) (q (ReplayFast.packedGroup 6 0x1a763a790a28d1b2724110443191be52344804373931e262c504898506e610c20aec1dd033a06640ae857f0171184e08083811f32096c309802c8d03503c9e9837a8c271a6c8b38ae48bd31a644a288d1119a22c42918369130d169e00b85ce8a470364458450180c23e9222dc8bd17e90cde41a934b0d190b4e14f8775054f23740ee88b081e711fc47b409f8fee116c5f480f3013e0b4c3f587f1054e1fc46388c3d18fe179463c8c5b11463214415927f0bfe237445893a3101a15fc19b8e9723ce02d219bc8dd0dea1c8c6d2885d16990b4e3f580f30a0232146158337176630f46388bcf18f20b4c3f88c7f216a20ac8d9852285a731c46268b3905a51406615845b17d20cdc5d980f318e230f404f8c5b179e1fc409a8c7f11a21fac63c90b520fa140419e8da88a0330f45e78c7118fe30ac63c90b50e8e23448d987250a461bac41491d90bf1116e19b833108b61fac61e8bcf066e2ecc04f8c5b01e631e410e85010fe232141cf804118e219bc63f85e51056384493f803d0b4a28cc2aa855309ea14a4592869c8b4b20ac10e8a810f9d148e61e8c71179e30ac4e58ff08a0331c43f888a318fe30ac91990b50943276c24fd1b30e750cde04f83371f490f86300863b0c6e037458293d6866f027c079833707c21fc4153cc4d18b630f46388c7f0bca127c59c82a6893f1fac7d88c7920e6319a1f0c0f318e230f419b8c2b0fe231fc2f2809f077e316c3378bcf07c2321446887eb18f2127c37a91210dca1404414941b0a461282280cc79189a3ae45498a91154e3b645f444a191a2313461e8bcf120e17e42078b5917d1127e19b8c2b0fe22f3c0798c71187a027c62d866f077e0f8464288d118fe17946268c79093e41cc7c18c67149e294c3728f45146227dc01e8ff1219a3abc83f882910ba14a45f4881f1d0e4604a14831d140e301459a892301a10f866388c3d18fe17946158c4d0e161fac63c849f1056346465543378fe203cc859833712ba234463f804d040630ac35683bf013e30f425088af02de180478983e106f203f49208e870a86232c6768e0089432f3c5f48501043a23441cc80f318e23d4401e907f13e638946688f451ad620a43e890cd255e13d442e823d0c6e4b9440e87e70e6e45e219bd0b30d5a027c62d8c3d01e62f3c4a88faf18fe32143f58c79105649fc2ff8c9b148e370c46e8f5117d240fc19b821d0dea331a08fc0df0465027e04f80e3009a027c08f8c4d094232145e78d8f18561fc463f82ff06de2fa4600838701e6140410e84fb007a168682694b489f723446c785fd0d4213ac9dc80590a7e4f0c6a981c1118e504c3d581490052037458244a1809a027c08f8c4d06de2fa45e78c01070e17f43508c3d01e631c447187f10fd631fc63c882b1c2200f40e788df2772319c29f8b412786354c42e81c120364a8208fc7eb0c2203cc08f8b3918e20b4e3f88aae823f184404f8c3d01e631c45e78d8f1856038c600838d023e44843728ceb007a1fac5f484111d0a31e208fc7eb0fe231fc0798c71013e363c61e8c790c22127c5e7867b257e1a0204fcc3d01e631c45e78bb30d12047c626809f05a61fc47d8894718fe448464985e518f2127c7b98d212209116e07987eb29f90b4e3f8811f01e62ce46268c71054f1fac55741ad883a553a04fc11f01e62f3c3f88bb318560e9463881d5189a30f4020868917262c345a98c7f0bca1fac63c849f216a44145168a351eb2365c68f899913ba25f454991530bd20f6409181ad1d4648cc79d9125013e0b4c10985bf12d5047e5e78c3d176601040798c710d121a4c2fe811f054e197c9e180ed0e8e116c61581d507b226c453887f118e2374c63f445ba7861d1c2fe86930cbe04240798c71187a1a246858f41128e31fc64285e524821fac743918118f2041ca1a882b20d247921ecc1d5074a0482153c529023e17f45e78c3d176601040798c710d1214fc06c87f118fe370c4588c6711a232142508500823f1fac2fe869308b6047c9e1865f03824b546ca411f88b62f3c63c8bb318020e4c61e804101e631c43448529054e047c94687370e46321463383d9094317947ad8a04823f14a42fe869318e230f45d9868909ea16942a88f71146a28c405d899914e6047c076865d0e8e1fc48758c7e854f14a42fe869318e230f45d986890dea4a347b884f523b2139c05d8551146a266409181d518564ee4a0382a720d1116e241845b0dea487494644838bfa1a4c9e1865f038213ea22dcbcf176630041c985fd0d2630f402080f318e21a2429487f118fe17942a98a3514622664539853f0a4218f405d811f01da19743a390ea81e703cc1ecc7f118fd098e28b851481e7140444387f7187a2f3c0798c85128a00640158d2d007a30ac5f4821d20fe27cc6b59233176607be92f81ed82723e92079c7f7187a20ac3e481ef03da31340798c5b1e5a1c0463388dd04c6353c7d2833d87660c740ca8cb684c7221c3e488e30fee30f45e7882b03de07b40798c4d18b63cb43808c6711ba127c01e8f8b18560cf4250841722e22fa483a885d041e39d457188b281e7221c3fb81390fee127c626803d187a2f3c5d98d4f00821a0c7698c2b05fe4dec8b883a5156e21746df8f5901e507b60f7803d0fee221c5e7882b11c61f240f684f523b20f64615833d0942105c8b88be90766) (ReplayFast.packedGroup 6 0xc044f48e1f132615ac0a6874f0d99061e27a8640800300fc05081fb18f6000418a821d02b31fa463a40019b36107419f801f03f62abc6ab82d511d6164c0c380010f9220e46cd841d1aae23ac0ac80a1136e0a8416786110e1655ac01f8c831df631b45d7847517fa4d1470e42cf807e366c20e89b71aae0a8423088eb0dea0ce41c181590142320c624847517fa0b3c5d78b951c390b3e16780a11b36107419c839f062b1fd45e542df820e02e2000cd5705aa366c20e833f11d6061c2c982cf003e0ce40508aaf136e365c01f8c750fea1fcc92d8bcb187225c44c7839f134a279467d8000859f07ec0ac80a483f70b3c36181fb1aae1074050815911d61bd416a882b1b3600fc70e8f9d18ea41ec2fe868f0fda18ec05d87ef06762f2c026839f23e23b1c5d742cf9aae1074050815911d61bd416a8829007e38747ce8c630c0a2d120fdcd57083a02840ac88eb0dea2abc4db8d9b059e00fc5838c8318c6312432388dd083e31b44ef8e1d1afe18143b093450dda2ebc0a581fb2ad50b3e6ab841d014223ac361803f1df5056601f815883f710741f29287059e45720acc3151aae107416f80a103f623ac16a8593160e01846318707155e31ec2168989184e05642338b4b08ca329c2d6882b18ea20a466c8e6b0c110c5605081fb1aae0b7c16a8c7b105631d48f887ef179505666ab82df014207ec03082d518f620ac63a88d7184e20a40ac89b728923754140814b103e209443f88811cd600b466c839b191a41b45d741fb82b225040fd876b20c20c520fdc1591282235c81a81fa88f3235c1f3c94110f226721e7d4bf20cd0c5646b8941260652fc01642df82b224f446b886919be35340fd428589aa15a422e4243988a1c0462f422191ae35d20fdc0a11185059e01f8c6282b301840508d57083a23ac01f907a814305f43f58d5705aa0564a6589b702ce20a420e88eb0dea07ec050882b18d236b462f41fb91ae532c49b88071faa21a4493846103865124140882124f21734946861682fb1fac0388d5718f2027c16a882b101231fa0b3c15900e2355c20e816718ce4b44626416782b2355c47194cb02f905660388a80814331ac6d68c60813b136418a82df010e020c71440718fd60274038822112a607ec02f86a51b360cc446683cf11763b7a04ec0710442254c0fd86a51b9d01c60fd80a11b36107412180711842254404e8c6902ce0ce40ac839f070e2ea48598bf682cf08740acc809178902763fe824280e3090c3fe8d57083a23ac37a82d50b2620a47f38d130486221c0fd8aaf1b3601c462f8aff10720aac19f80bb02ce4b1a038cd5705aa107447585931fce344c12181fb155e496c0388af7131e25c44f289a502b2087404e41598c2226dc6cd841d06720cfc000839f013b20245e140719aae0b5420e88eb0dea20a412181fb1b3617fc038833f0176059c31f407191ba355c16a8829083a23ac37a93e503f617fc92d85931fce344c55789b70042087410b898f12e227944de83e711761f1475e809d02b201c423c828528911f164048bb68487355c20e824320ba31ac68987c518c1090e6ab841d11d61bd416a882903f6074468987eb18be17fc9f28dc3255107ee6ab81fb1346090c32381d0848710746cd89a31aae417412149a39aae268c4e441fb83f626e44e4c7eb188926e60fd8d5713474174346c7f1188d07ee6ab81fb20ba366c20e82438fe21fe480591b5179107ee0fd8d9b0fd6355c20e87f10ff22f1c8da82d521262eac9a28d0c844302846ab90ed20ba1fc461241fb9aae07ec20e87eb044241743f88c068443355c9688c4483f7355c3f587f118be4174630417d9f2a3c42050c7f10141033646e8ad48143355c71889b708d237540be8cb10b26512415084ab155e366c20e83310d1a007c050898f1316391c4e489e5134626e459c8b7d196607ec19c83990736033432388b90ff2090c76d93f128aa2f020fdc1fb142208825becc471c5e402a508ce3102fa11a460390bf22ba28440388861157e05643628e229673355c6588e310b2626dc2348dd502fa0a84557841d1b365124346801f1316268c4c789c9014202ec37a890b0c223dc4066839b19fe07ec59c907f0fd6424a59cc22115c720ac052468d86760cfc1cc839b004207ec805898f19661a32557cd9b1aae10745718b73007e2e2c5578b6b172638c45be86f5170e32cc5c18b3901760cec1cc880316b52e4e5c992d7299636b45bf4b7d955e2dac01f8b8b1b362df44048b5a96733dc459c4b7da0fe1ff45c14aaf955e02ec01f8b8b15c62dcc6ab8b7d16c62b8c5b9803f1716355c20e88eb0dea3dc445e8b76955f2b8c5b9803f1716366c6ab841d06762df45b18387155d2df620e805f16fe344c16a88eb16f620a437a85ff168b23749f28522967322e45bb499da3fa2672586c75116ed2b8e6ab8f111b361c2c5bf803f17162b8c05d80c716ae2c343f58b82961b366c3fc8b5b168a41fc1c18b6b285a443a571c06f00da01ac029804f00a2107419f87eb132a0874557c7f916b503de185895503d64e5c26d928101ed2a9e8b3913a950301844b94a09a07e01f24f7c16b0815272e01f8985990625ce3fc809e92d700a401649398bba1d2c3cb4923915e4e0c8b348f7863a0eb43e088b091670c74570488f853e55223e3d1510f4a27ba3bac8d10ccd))) (q (q (ReplayFast.packedGroup 6 0x2ccc42e928d11ba183a366c7eb16862d3c415888706362cfc25582ff12ba018459d8fd115723d1473886398fee2cba18dc7eb168600cc0178035129e25144a98b47169e2cac3fc8b1b102e2c7c3fb831b02722cbc5998b170d0614141d286390aa1185e45d8b528bf322ec59142ed90d24c0c17689268b2f236c21a831f257a4ff46bb456f8ed241522a5c3bb1691135601f8b4a898f2c3c14b94b289631d643a4897329962cfa227c69b1ecd107e61f86f718a10fde70084a505d60fda1d5d08717bd0e9e46f84991fe604c21d0c297051e05940ad857500d10e560418085098a37d207dc83f11a2252c48187f310ce20fc468881d0fea01343f88bcb103e30e407d894b072a2f948118c49087632e4226844f16d215d42b9859711521f9c18584c7099a006c2a18299005a2ebc4fc80ff027d03ee468883f12960e543f88c751202341465c87ff0b3603ea1cac44b12050e4e63087f118c50d8e8bc8b4c860320ac156424386022ffa113c363044e32cc12143639d62239a194ca0518690c5645e8bf106032c445fc426b80ce2da20b6cd770add013e0278b5b007e1fe45c540ed8f4a18fc28e851720a64562050c15f00d1024e6c580d88123152c112816e811f0c949df408d863a112c570406f809a1ab41018111128e3682036c0c70d0637fa035c50f0c6d014e18f885880a33fe40dc404f84be023404780511716013c015894502562dac9f894e31db62d7a028c08f011a0e0c18a825f074e0eac1ca83a116d62d5c5b18b5f089639bc983831d06ae2c147bf8a07083e507c3ef92fe809f023c468808d07060144029806b00da01bc0278315132a097c3f887f716de01340488b5f026a02845b1831d1162024c9c487c10bfe0ca48d291770bf22c1447d8a5a81272dfc0498b7b01da2dac1d28b570406038c5b9907316ed03b6468844b1146283c4a38e6f1d3a066c92140a184be0e4c1c68b5716d64c1c5828a0e81231fdc5b78b7f011e0234028805300d601b4037804f062a26540498387073e0e645b18b5716d6038c4518fb116ee2dcc8398b7a811f0234028805300d601b4037804f062a265412f8091171e023c5bf803f17161fc43fb8b8716de01344158e7115222a646ab8a75140a2dec46e93ab11ce2dcc37a85ff116203b45af838701422d8c1928b6681db09ac4069209214d023e5c7830100a2014c035806d00de013c18a8995011a0e0c04880930fe21fdc5c3882b11362a4c5488f591aae03b4466808f12a62d7c1cc8b6a81db2dbc33286a528e1023e474840f1d822dac1d2838d26f62d5c5b192fb16ce39d452d885911be2304752408d80a2014c035806d00de013c18a899504be02440478093007e2e2c3f887f7170e2dbc026808d0cca03b40b68b8f105609ac76094cb16d625cc44d8a9315222a6c6df8d5712fa44cc47484b9041e103c2378e7516c509ae5bf867b0d1219bc5b98b57256a2dda0b6c665052204ac5bf867b0d122dcc1018b568257251469640ed811a097c01f8b8b0fee01345b787f1170e0144029806b00da01bc0278315132a2d7c0b689d51b7e366c54984b1171e03b430b88d10122024c905889b10ba20a440f921302430ad469a40ed84be2dfc33d86890cde2dcc5ab8b771146038c5b584fb20fe2d9a046c03f17161fdc5b787f1170e0144029806b00da01bc0278315132a097c048808f011a2d7c0b689d513b635ac6df8d9b146629d450b8a93247214145b984b1171e228c5b5907f16ce13ac00c892f0241023601f8b8b0fee2dbc3f88b8700a2014c035806d00de013c18a89950122023404980ed047a09ac4ed8d6b1b7e28cc53a8a17152648e42828b73025648bc5c7412b8122023c451877516d624bc4a281218972482c853891312e503b601f8b8b0fee2dbc3f88b87011a024c07689db1b7e28cc54985530a521352076c03f17161fdc5b787f1170e0144029806b00da01bc0278315132a097c048808d04d644cc10780ed16c604841b1820f02560d721b1c7f716de1fc45c388af115a20341b18a2d14623d645398a9309622e3c30b8b7f0d9a24bc46290a712e6068458646cd8eea24145b986f521e1185e4a28aa489630244049922e86c72dbc04680930aa614a49a78349917625ca090c7f716de083c0768b630fe22e1c0468093081e048445788ad063e20341a48b6706c648e42a984f50a0a14a45928b730fce13cc31f863d0d4a204c40d88c5242a33e21b1c40f145a28d46ab897d06c62dac2258fbd171d0d8e048808f08c612c2090c7f716de083c0768b630fe22e1c048808d011e04ac1ad83c50796231c5b58b570c2e28d44cc897d02420d8c258461796de024404680932472154c282852916e61f9c3ba885d1f762e3a095cb6f041e03b4048808d011e024c05d812b2472154c28287cb0a522dcc3f3811110ba2d5c44a8d17024504ae05d808d011e28b451a8d1f1332048c5ab80df226a2dca076c091011a023c049831d1cea49641d98d01081e11840df835b01da507c2948553146a26644be812109622d5c5b5812b1f12342a2c9c50f0c79068629f87e70cb6068432f44d595e2482a23ac2990ae6208220fc7e104b2096c068802d0af6207441088df16d22b9c0338ca4862b1fac180c03f17150b3e458916709de150c2e58b2115290a8e18e92fc85430f0c9cb41fb851e102a0a6c2a31122) (ReplayFast.packedGroup 6 0x1f2a24fc689008217945168a6f1522154c73982fb216e14a42de8bb9122501be13a8c4111461fac3fc827518821e3460f834917ea01bc24f84a1864a04d446a8c031d92213412c82972735026617f878d216a128404c406f8ff22f0c1d28399174e2f7435690b3162e01ba24fc34917ea25cc43b803d0ff22f0c60f82ff0fd6317c24f94c517b9127e13a8c410f1a1fe45e187eb18be19dc5d387f71e7630c450c849f216903de46887f1128e0f1422580f7230a065c74e4b5393023ae213ac97323861e3430882750fe21fac88b8b48969f1fc45a1c003207909d65a1878d12e62d3c09a8b531b1e09d25a9c8bf07261e345a981b5183d2d4e5d387f917861fac62f8b490cff19fc282932e969f2d0c5ee8b490ff22f0c3f58c5f0f2a038c5d34b4d925e0d225a5c5fd0d264a34814874096931fdc6184b479e3e05ba5a2c16f1e9d2d0e6278943917225ca2ddcc1f08222f0c2dd8942967f2404481819d1f0e115486182b5065e173a59dc789065912b618f84ac9673021c04187829667235c599409d891629ac1da809c966f24d44678b339e324bcc24294d50f6f17342e88ac08f6b1ed43db860c8a1b2da43f0882087b346348cf8fcc824707541d283d9280a048a154cba70e922ea213bc2a9260106d63f883b3011a251c0da82770a1914d629a8bb0944701545114b2f91563f2c6808d710cbe070c7814189864e0622595d57f1ae12c8e18f82971d912c7e507891d123e175a58dc6ad0796047a58bc0351ed92c46961878686ab037c70a88fd06a91df67a9835c86071df41814b0d8bfa470257fc5fd0db92bc6033926c95c34f644834add844a42ba56ac31d15590d561e3835495a71254a458d8c940301f431d411f81be047c500816e955f1b740ca816e953b29745fb4a9590f6209a543c8f926a62c12162c907058a3852191c32318a92a065d28c1d1d0230ba52ecbf917da2fec5cd8bb720a242d45f74a5982de137a525c69502d90b263c182c90059225e44b879c828b00f423491912181011e06f83c70d56011ca3f9391028902464578090946b14fc85c48ff8cba23fc91a437181b20dc405c42338bfa037c1d88695046528467ed8ca4941f126c5254a0b81c2534c03449f9835605ba4f4cf470fb927960e08e1693bf07344b649dd8a324712317d2b11d1505760ae85ff11c23a0c2bf9187273a0a3c1f582c3258504de09b81290c7905760b4815d11c250cc030832d24e2124c7ce816902ba2384a198061065a49c424984a31f49057619685ff11c2070c0e0862f230e23840b4840724e215dc75b815d00d126f647081dd02d61bc24dccc6d18ae29743a4806118c526968408bcb29b22ff24d1c22d1bb1053654e881e809f1be431c402f805e013c0a64997809e422a1b9c04f06e52656027802f21b105e6017804f02f110560278414882700bc20944fd809e00bc27e4993809e00bc8a7498f805e013c56e498b809e00bc5054989805e013c9564981805e2a1a4bac02f009e2e424b8c04f130125b6017804f19f9259e027802f292520ee017804f1075258e0279332804f00bc027802680bb00bc027805c9297013c8f44913805e013c86b4895809e43ea448c04f005e44b223bc04f005e11da38bc04f0e2d20e60178d3a903700bc8d44005805e0012400c02f12d91ffe01789668fbf00bc4b147cb805e013c65347c5805e013c4cb46f9809e00bc4c946cd809e25c202ac04f00a91a7e027898a8cd7013c4c44639809e391a30bcc2112ea30722fcc8210b3619aa2f8c8df259e166c2d3418986fa06241bc459390d2397c56986f88aa34a8c94444dd9a024964a718188837b06f4984449d9a02496424e810c89ab346c1bc44b1904e17348cb42e589620b945aa44b1904e17343c391970106005c12e44a9a61a4e8a1cec8c9095100ce0f5869f0066451a16cc4810805049e0dc865e81ef112c40091b901ee22b409342b185b20ac218dcc410e92310a01ac80d115e1aac01a40f789ba0af48dc409f901a22bc01ac0df0b2500ce2f8839d01ee00c63b4876d005900be26a8639005e2cdc01987c50a8a00bc59b8031006a0184a658b3b167e12c4337864514b228c4854407794de1e5a019c8b916a500be019802f006a1fac5a187f7165e01dc58b809f16561fe458d83a506362ccc34185050aa228d44ee8ea30f890c6e04f8b2b00ee2c5c3fc8b1b074a1fdc59787eb006600bc2fe87f1168e032c7518b3f0e76276a04fc7f900ee2c5c18d87f7165e1fac5a18b1b013e1a643498b3f16661e5458f87f1168e4ef467589e71675027e18d87f7165e1fac5a18077162e367458f8103073e48344ea8d97013e2c8c1dc8d5525762cca04fc7eb0fee2cbc5a18077162e0e7c90689d5043a34748728b3280ef0c6c3fb8b2f0fd62d0c07186a11dba2c8c58f92d3163601dc1c3920d043a2cac4ea90ad1b2e33ec599407786363b7458f80e316460e143f58b431636483410e89d51b3622ec03b907f013e2d3c9e0803c8637185c4978b530bf2185c3f88b470fee2cbc4a38b2b06362cfc0178031162e1a248548a3513320f6436645f981c617e230bc6170f8b1fc45a346178c2e1b363fc8b1a8c2f1b34595893b16a61fdc3e28b1701c62c8c49d86168f8b2cbc5a787eb168620ac443831b167e0ab43448b3b215228b47ac8d571526239c9d58e730dea)) (q (ReplayFast.packedGroup 6 0x18400888e3273d165e46d8b088a772f140918bc088b722f482841238ea21d244b9806100a1014e22d86e48023014c00889730fe20c8c091882b0fd6283222dc5ff0cc23d3a091c32312e61d4430b8123007a1fe43fb8bc1185e0bfc7d9412392e61d4483e86e50bfe23847a5918880231d1c7ea8010813f0104179809f0245004630b80530a7600f403080510df61d243a383230fee30bc2f2801108b620ac2acc7eb213d116e978913080a7185c3a3845b00a6201c2ac88db1252249424c8875059115663a3907d0dca05742ff88e11e6201644398843051e4f84330882113de17cca8f405380a631aa29dc74711b624a4492849910fe0b22029c7470ff21fac5e28c69102e2f7c029907d11b6388222dcc511286185c01e841700c21d1c3f887f90fd631ac5e2909f05fe00447dd44579dce39cc5de43958a463e721a7c5fd069e228c46886951f3a148c1b9cf9d0a7e327a1b7c53b1f6d066e05d818682e71cdc70a872511aa4f640b9828a82cf1cdc70a872511a20a342d3409f93561f1204ec16700a31fc463087f91786027460f82ff00a2532c62e809f18ca233c49787eb18be066c33384eb200e2f7401e840f043a0e642dd93c7174e118c8598bf483370144a65809f18ca233c497836f120a3a740cd837317ba1cfc5fa88bd25350dce04f8c6500a2233c497836f120a532c74e819102ea240c4148c410fe231843fc8bc3013a307c17f87eb18be2bdc10e839907261044211803d1b1a2fd41ca8a2f1b7e27c48fa91232ac60dca1cac09f18ca0144467892f06de2414a658e9d0322027460f87eb18be1fc463087f917860bfc4818829043a0e641c98411007a36345498e9310ba1b7c3d7436f8fe231843fc8bc3013a307c17f8051013e3194467892f0fd6317c207836f1052212c8298bdd043a0e641c9d267142a2a4c733436f80a2532c04f8c65119e0d6e497835b21850276028809f18ca233c4978f63013a4a0465c835b99ca182204ec051144e313c04f8c65125e3d8c1a787f1119e532c4818e9d109a065c04e845a813f1fc4630805129961fac62f88e3013e289c627835b18823e547968b4886b7014404f893b0fe231843fc8bc30fd6317c8568ba700de2f741cf8e11147e00f2037cfab1276235c1e2912f00de4bcc24787b7204906f62e68ac0813f0144a658c5d0fe231843f58c5f013e31041a08b48813f1fe45e187eb18be307c3f88c61102e2f7402888d711c6532c0de820301be0f2c356804d013e158c942835b0c82281c67c41bd8ff22f0c3f58c5f0fe2318440b8bdd05fe014446b882b2996317445f8ba7037a21741b78e711eca0e542078417007a133c1c98c4f150633444be8ab923ba239c23086f5125a22f434b8d7117e90e56a5388e887270c7c81f840f0f9e083c1ae80e100fa2bac58e8fc686df0bfc5488a9b1aae25f467991dd007a118418f8f1f197906f617f91711d263ed401e8a9b081e0c7c4be903f23ba118420384051f8e02a414785b080df0f1449d94cb1aa24af42cb81bd0b1501461b78051007a01bc62e8973117222ec6278bf50d320e545ee855918ca3ebc1c98411183d0e564b988b9189e22ec5fa80e3174e01bc62e8699072a014401e87f917863b4c6d08e750fee307c4a2820f186235ec632439580de31744b9839508ae3b4c4a6445788ae31945ee836f0ab3014401e87f917861fac62f84dd9056189c82e4457872a01bc0158c5c872b156420780510ff21fac1c9845709ba0e5492c82bf1d690e4e028897310ee307c01e806f18ba1fe45e187eb18be22fc1c9894524be0bfc5d383a5096628544f8907f1a5a2f7226ec0511c02103c0378c5d0ff21fac22b8deb063a0ecc1ca8a071e8e0afc59a8eb5002e34042c088b5162e253c6d0869909b92c5e3f5885b10410e561d98c1f12e6319402888770ff22f0c3f58c5f1e9a02ec3f88c6116960e945d380df16ad0146028840f0ff22f0c3f58c5f072a2f7410e8b1718ca1fc4630882b253901463f8839517ba237c58b8c6500de31743fc8bc30fd6317c6308817183e254c2ac83b91afa11fc0288582872b25cc1ca83b323852d2e41593428ab3470c4b943958fd61fe40378c5d11be156460f831f18be2c5c6328bc316961a94466894f18c220ac17f8b2316b60d648f68395226d2d6e46f840f087e4db47da4b4b8fd61fe40378c5d11be156460f831f162e31945e18c5f1696103c21f8b5b166a1e1414b8f27161e1a6442e88cd129e42846304b5b8fd61fe446f806f18ba15645a5843f081e2c5c05d835316ae4b7c6fc851496af31043f58c5f18ca01bc62e9351129e31843fb8139105630c462788e90a0a19a47e48ab696970c7c1ac8357140e47b41ca9503031a004c00a80d08ab30c7c1e2843520264e4c1328558962f01bc00c8c5c80df01bc1b7c7f118c101be3f58c5f00de319441587f917860dbc5ee8b170c4e32b258bc7f70ff22f0c3f58c5f06de2f744b9806f18ca09d4620878d1862179446f8b1702de3b247a5851516ae2e9c2d280410d1228cc2a991050a5213d459d8575169625325abc9730ff209d4620878d0d5a22e4627853f03424f0c172c7e105c92c5e4b982751882237c02c85fd12990dbe3fb8c310ff201344b9806f18ca09d4620836f1299127e33b811086df1fac62f882b0ff22f0c57b836f174e2e7424f45bd90be) (q (ReplayFast.packedGroup 6 0x1fac14f87f905963214a1780e300ad0b2e04c8053190a33ac02b427798fa312c6378f9514c60b2a0d8c7ad193902663f887f904d2014c0d887f7215630a463e87eb179a1a4c13b8bb118ee014c61d80cb18de257404c8da11bb506c6134829f077206c429f82a50fc603641bc41b18fd609dc134829f05721a4c6858bb10fee30ec0658c6f0d12333c2fe8c771e56197c0e083230e8a041c0d8802d04b606820d8cbcd008247bc82c823d09ea36240d84323950a21ec47642b987721fdc06585fd0d261b7418e8b2f02123bb419182b926322a1215cc69302120c8c795831d1c0a0ee468585fd281e1d14016810720b2144c65293e700d20ae4a1e4323854a3e3492c410b8bfa3cac32f81c1021509de3fc8276863717441be82d3838626ea13bc2d3053e42cc1df86ad0fd6014c3fb87f101c601344ae831b19360c7424f80df10c644ac6f48ee504ee2cd450381b90f6622ac300840d0c824d9c6d391d486371fac0298c8518120c9460188df2ace117c7648859052e3a92169c29f077e1ab43f58053190a3d043fb80e305a6302418cc325011e237c78942d39552127a168c26f232d0b2e6378c4b1f2a494c76642a98d063c1c30e429f80a642aa134c0530ce106f61708b5480a71fdc0294181892a3c7a029c7f100a5042e08594db1939014e13481bd0dea060402987eb18ee31f4a6580610ff221e446b8e770c1e4a348194269927621e446b91fd124e24942458d7722a906f60c080530fd62ec461d94cb10f2235c0de8a7327de24ec513858b18b2140c8a441bd8ff22f340208c7d18ee532c6378689199e35ac51885530a524d3c11e81b100de1e4c61441b1979a2f9c6ed839f04d1060661d80530fd6532c6378bb10d12333c0308f95189642248ab8a4f146244140c0405398fa30eca658c6f00c2014c614893b01363e54625867b0fd631dc8448a4f14623abc2948fab10f2235c979858b037a4082029d4cb18fa12ac61d8ccf00c2014c3fc87eb0d5a2f340268c7704062f9c6ed887911ae183c0d88eb91052182440f82a9251a0a7a154c8d710f2532c030859b0e820d8c81487e7040e05ba14fc6370c8205bc30080dd040e0a3403487e70ae6150a0d8cc7d18de0e646678a93153236fc4f88a75255e41fc11e8c15036240cc62c866f0f2e1bd466a8640836317f44c3913c80a7014c0c0c7f91799014e61d94cb18de312c33d80611f2a31f4667805104be014c98b879718b21d1c07187eb2112455c5278f4514623ae4866854f10522174294934f0262235c87786d080a729c452687eb2111004600887471f5641f44b988dd030217fc154829f111e014c3b285231f4906063f887eb00221d1c7d5897320fa1b9416583230e8e00447d5907d0dca00f44b988dd11c60f140c0880d05a6283441581b1081e11249f388e90aee2ac44bf82d10dde33340428f0b0296208c7d3905085a31d1c0088fab20fa238c0c0880d05a60c8c4b98a0d105606c49f38577054e237445883c50dca54dc5ba9501104a37e482288bb1efe41420c0c6e50fd60602154c90b20fa23742ff88b105520c747d242a985521fc4165c8e30ff23022154c90b20fa1d1c3728f310bfe0a3c46e85150afe2a546b38d40836301844b98a0d00220f1447187470dca060440687f70ca20d5ca368c990176083ca1d85051a56448a0c0c319059505de46e880d1a4e34e40d884d68023238c30b80110b6241f449b87f90a760c8c0bb8ab703024934154909f102e20ac16883aa85530aa42d8805103021bec57d88e3249a1d5c3ad8e9b0e0e1c140bb8ab7142a185c3fc853b002241f449b832305fe0eac2138399085a32c4259863910521be4235846520a229dc01e42a98b620604471924d02ee2adc30b907d05520b4622d88e885531fe429d86170b62238c0c0924d1d362c6c15483a500a21bec57d87570eb61c1c3828177142a004483e893706460bfc41988e50c7212cc46b86f908c211ac2329051007a0c745918b2a830305dc55b80110b6241f449b832300a206045028558830316c483e8177156e185c71883ab18a2116c47541778fd616c483e88d70c2e1fe429d8011126e0c8c17f8747213e205c41583ab0d2e239c55c8abd1e8a25f47498eb910ba24b4230817718a21e4425b84b90cce0e3482841778b6241f446b87470ff214ec00889370646427c41586170d2e239c55c8f451d262174496846105fe2af44be8ab112fe0c6c168842b030212dc1c6817720a24fd41f2803c86371fe429d80110b6241f449b8323213e20ac30b869711ce2ae47a285891d710b462d880510eb61d2430b801120fa24dc191909f10561fe429d869711ce2ae47a28eb905fe16cc7498a2f22721d4418d8f2d0bce290c52286f90cd60b44214821b055d1d462d880510e9241f446b87470ff214ec00889370646427c41586170d2e239c55c8f451d26217449684611d720bfc2d98817075628bc3a88b15169615141d2804d04060aa234bc7f90a7616c4008907d126e0c8c30b909f102e0eac46b88e30e8e3a6c926869710ba24b4230875116960e341d2905105524fd433b45638ac619023a8c5b120fa116c30b46978b62238c92687f90a76004483e89370646185c40b83ab05fe3eec22dc66708b50c8e1918c6a8cc3198439f4667881e105c39f803d0cc312546c68da31ae116ee23083e28b63) (ReplayFast.packedGroup 6 0x2adc55d8a4d14ea186c3cc80bb038e0522216c1790fee03e400183a9127624dc0718011077e018402883230e1610b402686111932245c59c8ab715622aec526899f14ea186c36487990176159c0e3814915824a2c34543a9a5e6000a110c0e3077e4c243f086c681f3000c43c800301f2283c110800301f2122c9fa817901c60044030805106461c2c49b87f9085a2adc5588abb149a267c53a86c90ace05e40018937036e0c8c07180110e163b3448c8a0f091611841df80610c221fdc64c804d18322ef430d87990f2e338c05d81c70bb22f5c09f8b1f063a22c4985853d016503e600193f502f2038c00883bf00c20144191870b0c2224ac4968937127622ac456842d0fee1a041bd8379156e2ac464c8259149a267c30c80f90d9213d429e89d082f3000c1d4812d019e05e425f893b125504b60968d7682f3184400183a900121fe4321836100c2014419180cf27ea00f43fb93b302f1033e441888504e2283c0168f991dae459c06788f30cc500266888d770012283c44184be80130ecc18e87f91ae249640049346897f283c24fd3df0a82459c542866288d721e480a813127be459a216c7eb295d0ea6001806100a20c8c38583a925a2239c2078829085a344473a866115ce235c566442d8646000c308842d07521fc4030805125a2238c8138a050fd637121d4c61100060ea4216cf5d08571fdc35c43a986461c2c0088abb14ea0ea43f882da87530c8c3858abb14ea18444d080110f2e1e642f283a903aa1fdc60c43a98fee2e82013c0270f9d0ca63858ef71d990b6e8058ed1184908667e888eb1c6240bc6e24211984a308c1a08c1882f34fc43088c11181e238c1d493e90e164fb455b8abb157a29344d88a7512fa05e46b086191ac61a743a584f7013e2e6408d914b28d2264a0bcc70b02f2451477c41798e16184412084271d2a2d8455b8ab106962e5c5d080c1149a267c10c82111ac605e430c40038fe2000a13ac39f19d1000e00186110fee326419180a512e6238c308870b11721fac408400385b610ac1d9831d064625cc47186110e161fe407187f71e1209d4216805100061fac6d08329223625743cb938d08c212fc48a873f014a222405d8f36885b184467542758c2210ac19189730e9a33ac13a442b85b60c8c4b9870b0c221fe42168ab71576293453a80e30fee10ac372803d08d61fac1ef446b85b6038c30887f706461c2c3f5865288b72f5c0638ba0885710ac4b9442d85b60c8c38587f70cfa1fac7a8956d007910ae02884c914a21d3493d8ecd17ad0b6e3f582da877b2fbc7b98bf886531c2c5628ac3158e29346ab8a750b1e3b3419442db8fee0c8c4b988e30fe20b6a1cecf1512e50da63f88bfa86471fdc3f8839d18d60c8c1b4805086470c8c1de842918a10ef603083bd12e510a6030894286471844191805108522f7c1ce88dd11ee2fdc675920086471fc41918c6a811f162c49d83b90b2e023c6be85d51c8510a65d4854d18650e763f5839d17be308421387f918d22f7c6108bc507323a1461943bd9176038c5fb43ab9b7625ca1cec3ab00c201441ce8d24875718444b987f118d60e740288ceb23a10e7638086110fd631a43bd935886d31c043088369156e29346b987eb073a0da455b8a4d145e0f143808c330c2231a43bd8e5d1056187c33287d301761fe46ce820f009a0d7c2688148873b1c046198bdf0fd631a431087f917890c8e3808c330c223c2419143698e02239c41581d0864739740e842a9a25e289c35c429fa9b6193a0fad2df00c64bba0f7cbdf17c62e645eb8bd917c21bdc9ea8f72819b064c0fa401980a61fdc0f78019019904ae72c859f0b8d0336a6589730256033484c400f83ba1d8c3b386e3001d03363fc89450d32233406681030956149457288d1116217a41b4839c84ef42644b940198fd607bc00c80530fee03344a2829f22e6532c4b9803d082212ac06689450f1a0aa4622952b1b36284c8ce8bc704ee4aa2154d4cb12e600f406682a90ff222e475f42cba9963e92154d4cb12e610441988469128a1a64466838305523fdc1de942329f22efa154c9450d3223341c180cd05521fe454f42a9928a1a6446680cd299625cc4fa8d9b1a62284c45d919d05520ef43578b9a85532b445de429f83de006401e841100a61fdc06689450fe231cc8058c37073623443168c4716fa141435789f324ee334462a92bb0d323bbc5e440198032014a13bc3bd119a22e470441ef80a6006402987f7005607ba134d4cb12e622ec84b8c0b17e107be4a28d2d019a30645ea8b9f128a2a944688f870c5a1d0c60d8c2300361fe45dd40cda9961fc40f740538fee014a04cc165080d015e28391f280a70a7c02980e304d1014e04c87eb00a61fe4abe4053987602646258bb10d06014c02b829f0fd6455c63b83b30fe21fe413b80cd041e0aa460585350b562752154c0cd053e0c743fc87eb076630ec04c8c4b17621a0c63b8195166a0d4c6dc40cd853e0c743fc8bcd0fd61fc40298c77013230ec02b82770766312c5d891571cea3d347bb937101760664a3b825b055214a4750867080af1fac63b805301321fe45e682cb1bb61b9401e8be71896455c6428057185245fc208907f247e27cc5018a1519a20f8c8ce9101050231f441480cc80af015c4a987eb01320a7c3fc82cb29c655f202bc09900a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x645fb87f717de179433d83d1010242f43cb8dcd07790f465f880030fee2fbc5ff894717da24bc3f58bf90dca2fac7d287f919d62edc5e88edb29b90e7645c8bf287272fc40018bff07a60e74497839319262fe21c9cbf100062ffc1ce88cf125e0fb41e88bed0fe22fec1e98bb705fe00641e58bd1070608742168beb08220e4c41493a6885b2fc40018bff073a0fb45fa80190fe22fec5fb87f717de179483993c117e50e765f8800317fe0f4c00c83d107060f2c1f68c01217a0e7420ac7f717dd0fbe5f68bd10b422faa1f6c3d117da1fc45fd83d3176e0bfc1e58bd1070601841f6439d97da1fc45fd8bb705fe2f4447180190c220e7404083ed8dca1fac5f5904d298a2fe21cec5450fe22fec471801917ee3b345388a4d0fd60ef2111cbef10562fb40018bf107da01442ff822317360e742f2873b15323ae2111c00317e21fe4088822287db17944158bed140a2ae47a28eb9073b1fe45db433d8a3a1f1a191d38f1cc10c5670a82b50e7221a497f4313a7922152153c499092e00b443a8495107e33842e6882107da2b6a121cbc300c22f3a0d3c4b3034e12ea113cab3080507e65ec864b187d007600e802104d907d62ef8791082a12d20bbc8ad1339051e6e4812f8a96459a05ac3ad0bde17b44768708803f237c14b8fc707de169a007c8df2af5000e3f5801f001e04bc0018ed3062a314a007c003025e007c3fb8ed3272619b43f894cb12e6003c0288701016a2adc52686190a0a33ba05acae326ad003e00f87f1025e000c30889530ff21b947609393078a003c0a3860d03d21ea40bb865128ee0a9a007c8dd088e4f9c22489910aee02d4458800f0dde020c69f8c0c828f0d7c1ab81f51019007e0978611028e007c6758050803f1fdc3f88003028e04e43f588e30c22532c4b9870106262adc55c8abd149a36fc7a2897d044e30d4a128bab0c32458c27b80bf0ff231cc6118c350e02007c5e38d87074a01049198ea303f2263c3ff93951ef22734430846f2195089e38087f10fee090c60c8c25044e3972121c7f70fe2000ca6589730e021fe400f878d04862e8461b8bbd10560bfc1d28e931d7249a4430885f1a86141c2f38a43148a1be433584731ef1090e38087f10a0a090c30c868317590c4e380812f0fee1fc4001814702721fac96894af081e4e8c2678aa122cd090e2828d42828f1fac3f8812f0fee115c1d9832318aa314c61781471056141402893570e022adc5178a4d2246539430f414788ae1fac09787f70006184437287f9009a0ecca65824311ba0cf4359814684870c7446e83f7054e096492c4227973e1a0c60c41ed89da209a0f0c81f062622a20a3c1e101fa051a097c7f103da1fac3fb8003299625cc3c6861111c61fe411386e518121a64097876119a614fc6e142278fd61fdc3fc824303da000c0288227186e116c61a882b171a3cdc4a986651a15089e02887010ff2090c3f587f70c22089ca12868317322e5c310900a844f014438087f9048607b43f587f70006532c1ce900d044e39746059094873b1c045f08e5d17c5089e30888e3201a089c72e8ab71756293471d42438ff21fdc00181ed29c6253c09c81b70d6648b43f5842c83db000c0f6895319ea1fe400187eb0fee1844a658fcf12e507b63f8839d0fd61fdc00194cb03da000ca658611014a25cc83782430dca22ec5fc8b9b1056031c86d42438fee238c00194cb12e6014438088bb17de2e6c341824289af532c1a4439d8006532c1ce44d1a99609da264d4cb0149131e604897288af0b2c001442d8006532c4b988b907532f6c6298bc1102e3072191c003062b532c4a1401f8046007c30f428baa06351210ccfc7052e2c7420542118b5e16e46d2417980c610f458e828a829b267c36540f997023d5c6bb8bd28007000c3f587f902f218440a689a101f20c8c38587f10fee370418a8d98800705340bc80030c220844215912e84231fac3fc81790c2205344d080f906461c2c47187f10fee29742168dc0829b1fe40018a270432000c07c81790fee1fc4030805112160c8c46b8879118e1fac10883a9029a36cc2c743a991c63b0c30893b30e160844121814d156e2ae455d8abd149a3d1453a897d0c32115c49c869d13160bdc0ea85c884334ef400141798fee05e43f881b682f3000c46b8323110e05e407c800300c2014438588e3043224ec3f587f9118e2314108804d10f204c40a68747156e2ac455d8a4d133e29d41de86c91d9a159c5de860926b61f54ab38b8d007a4a442548f1f136a051c9458e8e843305e41d44209926e35720bcc7f702f107c610486d082f3000c0bc8937036e247c48e8919127603e4030805106461c2c47187eb0ff2231c4628211009a52c40a68ab7157a29344be83bd03e200f420b86bb0c9a3dcc5e341f180c2214c01682192ace07c4982814702da459c0dc84c71a890866304881f0af60a5c5938514829b1c2c96888e7295e08642078829063e053222bc457105630d48668bc682f3000c80b87f1000624840e180f902f2494416485d10b9a14ba0bcc323036e1fdc07c80030e1618444718179095e1fac36a8243085b22f44084179838625bc9de878281f3000c07c8179092a247c490850282f31fe40bc80e30c221fdc64c8003075203e448b822100220efc03083230e16013421683250d0217349ad88c51bce) (ReplayFast.packedGroup 6 0x1b94079805329963e54001808f183615342a7c0031c6223ac3338bd88a9b03cc02994cb000630fc37288df0412311c6218f95013a11ce55d8a75262e1fdc6164209892a08221dfcbdf18862f14619801b175104d662a8c5118a630fc20f8f0d185d03ce3f586e508e6238c00c88d5026a1fc43fc832511621fdc793804d01e610c42a683bf0b12124c2488495005a25cc3c0887b0a9e156474e81970c151626218832506f216243f085588a9b11cc3f5832511aa22c407987f7026a1fe46cc854d25e6250a2c4c8d51fea3a722acc8d527b22bb4672881c8aa713bc3f180b30701153624a894281e71fe43fb804d0dca3c9c471801901e604d43f88325125e231c46289730f02153c1bd8493234e15322a7c8d5064a02cc27784f10a9a03f4a0f924106ee2074340884b1f1d153645c8d9888e71fdc09a867d1e9107360e68473096912863fc84a085ef24bc218404f92da0e1425d82f70846013a1b8c03d18250d0e2318e4d22f63dd2035ce1500d505963cb90bb28be18e2076c63f01da14743ed9462827b040409e91671f320d0c743413d82020c9487086630a7e0d0c86783811f3204f41b881651f1915261d8831d20a6296c97b453584b22cd48b38d5b01a114be34891b08a4b0c7c1d8849514b636340dc837a82fb24c40be42b789d623e415b9018854f21a449882a7124d141e242813082ff05fc19d4501926a3ca227dc253119223b471e8d5f01b204249208986899f166c40e40f191a224d498191fd01e113162f191ba85db24fc17644af875a0c741bc448fa2ce0a5c8ea41738e7205ca0b3c84502ce08b4a31851d21f911be43c88d7202a343c1058d691a790c8e467848b126a351c0e0832288b7110446a8457863a4e8c8b38259052e2324262418d8ebe196a03dc18d00f504be0979054888f235c8a6411f8212198a06bc6a70762047a035c16f00d6035a216c0d300fa0f7220ac16f00d6088a1f7c93d0b250fb60b78601049a1f9c8f78ffa87a7087495743a185d6070c2ea802c81430a5414783a1005a15cc2bd80a0878312041e043d1906a19aa1e7c47f07890f267438a851d4105de4a088ad02ee3aa41e743c59a962b7c0dc8cb483670eb418e88ed09a63bb40d98822877b05bc6b282228727013476343698ee22582122ca8b048903be8e380ee8557226444982ab0b1a19aa195c80113850c86030809c86270cac9e242e5a2ce198a165c0650d1e228206bc16f0c6e18ec28c80d700d1088e0b78a00839f454407686330fb905f61898cba81df206c3ce408180a200fc5fe40518ff22edc0e78b9b059601445f687f717de1fc45fd87eb17f202045f8800317fe00641728bf681031fac5fc87f717de1fe45db87f117f601445f682cb0102073c5cd86930bfa128c0658bf704461cec85a8bff14321d1c5748f3b11a204c429f913d209901463fb808105960c845fb87f9176e073c5cd8bef00821a241b48947127625445ff8c0117f6000c2f28bf10d2617f41c98bd100a222342aa4051945a28c40be8a73007a03bc0ae805086d31fc472782cb01020c845fd8bef0ff20da41c98bf100062ffc7d880f686d30204165832117ee2fbc3fc8bb7039e2e6c5e8879517e2305c5fd85e50d120ef470885a5007a29d40ae84af17ea03bc60043218d32254c3fb87f113fd0b2e16587f906d2221c7d2832104462ffc1cec92f0f5d0c867d28081091e1522040c7f117f6073c5cd8321073a2fc40018bff00323ec45fb8bf501021fdc9118bef180242f454b8e4e81030e745f8800300322ffc19081cf01022f443fb86b9052102065f9839d17e2000c00c9051039e2e6c5fb832117fe3ec404087f117f649cc68f8a6f1d9a10521cec7f70fe21fac1ce8bf701960b2c5fb439d8fe20c845f7839d077a1fe45db81cf182e2f445fd87eb17f2384401e8b9b00821e3434485e50b4a28cc53a91050aa613d429483c520a243ac37d80510bfe2c9428a43c58d2617f48f5865e877b228c5ff439d8fe22fec190839317e601bc7d1439384ca2fdc1e287f9039e2e6c34987eb1ec234bc0858bf918022ffc29f882b055a20346e3805086431fc4190801900062fc43fb82cb0fd6032a190c7f706422fc43f88bfb0ff22edc3f58bf904462ffc5fb8bed039e2e6c5f78a9d216a1a4c2fe87470cba385c99343218fd62fe43f8822317fe2fdc5f68bfb0ff22edc0e78b9b0fee2fbc54e82e58cfe330460042238fd62fdc5fd8bf90fee088a0e7c7f9077a0c845e883d117da25445fd8393118e1ab46978bff176e1fac5fc882b039e189c55541cf86422f441e88bed0726026c600839d11be48c404d86ad0bfa44f40e7853f03420b9432d432187260f241c98b1b17f2037c1de86ad10120c845fd816f260218f437a835509ea4d645ff43d18ff21fac5db8bf907a22ffc40b836887a32edc1de87f117f20cc476d84ab17f60bfc497821d07de30044a283930fee013427d839c877b0f441c990ad0d5a378c5e8920f176e23341c18bed077a2ffc3f88f6917f60bfc3f58bf9043a13ac4689007167e0fbc9d68560877b0e4c3568de317a2483c5db90ad077a2fb21e8c3930d5a378c5e8920f176e42b45f68019077b1fc473681b687270e4c3f58bf9077a233435a86a117de2fc400187f117f600645fb85e517e641cc2808050877b2fc40018bff125e30043f587f117f6)) (q (ReplayFast.packedGroup 6 0x63e0ab8b05015a10c40c88aed102a100c1e2815d90fe0daa0abc0ad11be007c0cb8e791d960fe45ae836a826f06f4368840282532d340284127915e14fc8d085270f11049632d86630d42385a07fc05f0dca237c00f8017052e03fc5768b051f8e35140c8815b08620814497818f05a103fe02f86e5052e17c446f8901015b24bc079405f815a21e402f40cd803e135c028405f80be0f12054cc53262e30d202fc0ad11be007c2fe80cd00be14542fe86932052018c032850f0a2e13a427384832566197c32d8a4701ba377464480ff0baa1e1a02fc5fd0a2a237c2fe80cd00be01a411d80ad003e014481f85130aea0c7c59d836f25664ebc01680ff19e241ac707405f819a237c2fe80590d26017c14781250c6e3dc4054832d09d20faa092c05f0bfa1a4c06680e508860a3c03388df003e0494938832d07d632fc58084ed0e82197c32d8157026e1e8c466412580be17f434980cd01ca237c1fa903f2771039614788df080a100c19683eb197e13b409340cd91be17f402c8693015a017c087881510264eb476493a30a2a100c0668069160a332481882bd01ca049429f8b3a824b1a4c2fe850f09ce032c32d86d915e1039634985fd0c6e3dc428784e722fa032c32f865b0252049483594ef119903360318631056502b602f88df003e3c7c0b780ad051e0a540ae832d019a1a4c072810f00d240a42738c89032f023c4b9410f8b5209ea072c81d194215d48148068819b02b40ae8401065a017c78f80e5052a0a3c0b788df003e033440e8ca10aea15ec034800d20521a94356810f04de1e040e28197032618fa066c0ad02ba1004196805f1e3e039414a816f11be007c10c800d0376139c06685b71fb20adc58287810c7e098c0c9810f038903360ae832d0376139c0568295043200340dc840100be3c7c072816f11be007c189863f0c6e1a94356810f019a0bda189c15d065a06ec27380ad052a0864006840100be3c7c072828f02de237c00f92a30b5205cc03486ad032e043c17bc1c50f0209be4628e78837702b440c815d065a237c85c87890a1e06ec3f8860e8377017c00f81ba84c71ab41f0421980be237c00f8051043217444968348843302b440c815d065a017c78f80e511be007c85c87890a1e144c10c88e30c1e3e9449b8e788433014c00c87f11fb21e047c741bb9fb23e920dcc01f0b163e920b9c637205616a4267415d80be3c7c5a240e5852a0a3c46f815d1e624e7401685cd223e26f42009388815b017c78f88df015a0394a9d832c81cb237c81f816b0e6102b602f8f1f11be02b407280a9a07e02a420640e581ca02b402f8f1f02de237c18f832d104e13a431b86ad275e45f469440e5815a02ec02f88df003e014437a863102e601a480c82c3160a332481884050806014c3a0831f037245f4a65882706c648c46a983cf12e502b607280ad02e716a42cd8820815b017c46f80e50c6202b2072c05f1e3e05bc46f863b0c7e1aa41319278815b017c78f816f11be01a428a92ff156a406c31f863d0d4a1d0202fc8df015a0fec76488df00b217f400f805f090a3e9202fc0ad07fa237c02c85ff07f640fc58e80650b9e06ec00f818f232e12c41378fd500be0862056c8df003e039402c82970bfa02b48ea8d491f4902b600f805105ee03946a28aed11be01642fe8297002e02b40b9845f078a352443f84b11faa08663f5956681cb02b40b988df003e05bc1898319207e0fe410c86930946063c41384e909da15ec94690290c7a4f0c32f80e506d61e1c3d181291199086646f8319207e0fe4189801f087e0864413443f863215ec1b583c4879f027484c85671e2e1fc43f58c23184a3074415875924050f1600f8fa486d7126424b800c863305bc28a4313803e014417bc485069108ee3498d94815b237c18f903f047610d43288d45015a11f211dc8df003e4e8c0b785fd1a8a10fc5758219831e12647d2418fa65a4caa0b9c06101e725cc00f808f9176014200fc32501e6007c47085ff207e370a02fc92f09d5007e0798219003e017c46d8495299603cc19281731f8e0a5c67c401f80be125404788db064a0bdc11d81811f8e3adc14b932d031e15e46b8845f003d08ee079821980be236c1928ec883f32f0461790cd18a9017e3f580f300be128402941a591aa0a5c4128313109a08ea0c3d2b11b09017e3f580f300be0ee418c405f8fe203cc02f81038bfa3d4202fc18711c6017c0819026830f017c47180f307661fc41e7895d2166355446f8aae80bf25cc079805f0fe21fac3fb80cb2125040e46f81a480bf237c02f87f10149017e081882b0f9203cc02f86a5064a06945578aad10c6037c207843d041e41d49518186834b221c47180f3064a300c458956702de117c10c410381e617f47a540f381e6014c00181f9212e03cc02980030dca069460d847f26921fdc1e281031ea106961b580f300a61fc4192800311be06943fb8139188e1fe45df83b305fe22c422b87eb1bf23114503882b16b5069607187f7034a22c21b5c4ab01e6014c3fc8003177e1b947ca854d17b20e647188abd12fa0dac2ac9423188e1ff4622454d81e6014c0fc87f90dca2d3a104cb4300a507e646f80f300a6000c37287f92996023c24a8f9518360824623854f157a25f42a686430ab22f640fc86670dcd15660018c1b1886109c071916a8a9b) (ReplayFast.packedGroup 6 0x4c5c0548c1917ae205c5de412580be007c09288ab115e05bc7898189118e049a092c7eb00c2017c00f88d7135a21e480a846f0a061b4c49788c523b205ca089c113024a2e92089c66f022504963448c2e822719cc5d0410b91ae23347b786b881d320347e1853113ca340a04fc1d313bd002600480e90376027a056c06301b611ea04fc00901d21fe446887eb024a027c0dc892f001203a4085885d0fee1fac46881250ff2027c0dc88c719d6027403893b312e61d346bc86f7015a29c45378a4d138a186c36488bb0176159c0288f4d1182209a085c7eb01d20024089810a824b17f434987f70f0a1b740668ae90a7e01f2089c5fd11a21dd436e81288217042c3fc809f8fe231cc07487f7186e311c2828071184a044c0928bc919d6027437b858f2016010403886891606309400f803d149e294c68f8a31133225f45379105030a0bcc16d85db0f96027c23181f4821703a4004810b03773b74071812882171fe407480090fee042c03893b3003e00f4675809d037224bc4b9874d1af21bdc0568a6d157e388c5cf8c19152e308a0dcc0e919d602743fb8071277a25cc4f3874d1af106c632d89e50cbd042e0748009003e1a4c2fe80ff0fee06c446886dd0fc62ba2074c00900be007c45f81c502261fe45e08c1d00e200243f88c5500be007c01e890b08d21de41d9831d01d22e940ca81b91e76027483e8a1914ea23447648c3f083e3b42074c7eb00e2044c0048c1d0ff21de40748a910fee017c00f80ff193230fc61783b318a614142d540e98fe22f043fb8c2f003e03fc62a82ff03f239c442e882911a21fac40f86dd140e06ec73a930b01d2414a004c11300e2017c00f803d00a6000c3fb8009185e30fc60e801101fe1fc420b8ba518aa1a245408a7912fa43243fc8bc080131fdc02f87f9009a042c1d98a4103a2002409686930bfa355436e865b12320be20e8c7f10ff2017c08583b3041225746aa8cea8217065c3fb87f9009a1fac3f88053000601c402f801f00c2027437d810b040606dc622882b10d5042e08588c72779042e03087f91d8607442fe86930fd6042c46b827c83a3014c001805f003e00f49558dbc822701c402f801f007a044c214809d03a2014c7ca80030fe2306c62384731add074602f801f117e22e40e2c139130906ee3fc88ab063a0f2c00f87eb166a036c0688b0509e24a5ca8084511ce906e63e088d30db9044e089818f917a0142089c01f01fe190c18e819502de40544a140ff8cee11b2038c18f00e20ecc02f80ff26bd01c602f80ff18a2250c02f8c210ff201c43f88c6b178a0e943f5801f007a2f7c20882ff18d2087440b93c700a6118449792f281ff1fe407f805f17be2f1461087f118d6007c01e811312e6467450a89f120fe0742089c18f0ff201c408980ff07aa04b406784bf026103fe45f80ff130a063c038811303721fdc3f585fd076603341a290148373017c45f80ff130a007c62180030272014a07fc0ff031d06c62fe86930342234426f418f80be063c4b991d10fd6017c634801f007a30840c7897308d201c43fc8bc5074a06c45ef8411043a4f1c17f8d248363063c4b9808f00be01c408987f9063a06c4621800300a623446e386dd22ce181c6fc82d7140e232492c8d01116a465a0d8c05f0fe2063c6aa85fd27521b720c7c07100be30843fc8bc5074a007c01e81b1031e35542fe8937125e31ac02984170fd631a440b8b4b17be079c57e418f836201c402f8c210ff22f141d2811318a21fc43fb8c6b186601040c7823d1d4627546ab8d9b253e1fac5e2801f007a31a4679907f00a62f7c4678aae831f017c3fb8c330fe231ac62887f9178a01c40898c21003e00f445e80510fd631a40c78bdf20fe08747f041b180be01c40898c430006014c49788cd0856017c621800303233304029418f9a0212740d8415d91ae2612038c07102ba05e649788cf00be007c093415d80be0eac5d44139919e24bc093d3bd0ac101c602f8ba91842007c01e80530006310c3fc8bc500e22f7c1cc87f10fd6402c088ce1118d101c63fb81110d5a017c00f820301be218c026873f2652158a02fc7f90032000c093801f007a306c5df805f17b2532c4b9807114264674346405f824e00640018bbf003e00f460d8417299625cc234805f0fee04e45d183a50fe2311c5a589c8827304e44a7935080bf017c093c7f10ff21fac3fb94cb0196481c26481270fee032c00f803d0032532c4b98469082e22e45e08b4b18a5055e46e809c824f1fdc06594cb240e1fdc06594cb12e6537c00f8019299625cc06588e3071a0e940288c090cee381a092d00b074a2f2207fc3b3011d03ce5da8bd517c211a45a540cd8d2617f411d863d0a42139c24140ad8f2e1e642f28b3c80bf532c4b980190006400200fc0cd00be007c0288a3f0691017e056805f0dca237c07980ff151a04949d188790952459c4e78ced02f21fac9e5412580be02b4029800318361b947ca801f00a22f64213838506961fe4a1189c881ff02b4029800300be007c7ef8050815b02b49e080f2815b02b402f86e511be0d6c1e240ad815a10c43fc80ff15da2c1400f8191024a237c4589167081620541e2858b0f5d049658280ad086206444228aed003e22bc0ab8815080605740c78127010a17542e98124824f2054409832d00be1b9446f8b11024d))) (q (q (ReplayFast.packedGroup 6 0x460068ceb200100360068011003300640018269001100463f8800d01521514004801112e6017c7d889470ff2027404d8d8f1e12301c45d805107721fac05285e50e9a032c5ec8bbf188a2e8ca11839f0082033453891bf0f2d03365178dbf13e23994136833910520bbc207810a81971d342a286f71d9a29c45268f730ca62f82052c3bf18d1026e004805f001a02a42a287eb1f62004483e809d0fe2250c09a405f8ff21fc400680530006311c5ec801f007a2efc26e89c880231fc400687f900be0144008805300062f645df83870fd603ca008c8cf00121404078805f0ff224ec030800d10f24bcc35b81f123de0b22006c7f90fe21fac004800d114622fc00f8c07130a532c6358061013a06dc02986fb286d003600480a5070618a4052800d001200445ef8c51178a0e7c4a1809b1751004605480090bca228c00687eb01521514004801f007a22fc0298c0900222614030809d01361bec0898124814b00343f580a9003e00f445f80a50cca1a9406580cd00a63024008898500c2027408885e50df604968d5956c822304445ef412394463fa2085cad71211032e3528665015200340048bb5178a14ec2f288a3001a1fac00f803d00a6131c8d680610df60272052c00d0fd6002400f80a50196532c01584c681971fac0068bc1176a02a4004801f178a14ec2f280cb013a090c7d88c08819702a4337801f007a033409240a58012228c052800d0fd602a400f803d117e014c708882b17b6032c6048bdf130a018404e8e410df6042a065c00d09a1029600687eb0012007c45184c71eba4b6a006c009001a002451387eb015215143f880cb003e00f44b987f9014a0f7c45d805101c6048c5d48c69282e2f12091c9730fd6007c01e80a90fe21fe445d805101c60f7c0008a2d014a179409184dd17561a242fe86930152010447a41238152179400f803d00022a4453788e315b22e5c5e3922b1ffe2184486890f10be266c44d829d1225042e537931681531fdc0918bd7015230b400180191866014c085897300123ec404e89470ff22ef445c8c2f0fd643fc61a82751741048e00480a90fee30b400180531f6200643fc80f68217002451387f7185e22f405487f7185a000c0298009003201442458dfb1fb2088400480a90fee30b4001805300a212ac86389470032042a079c01f00a6000c4e340a98fee02a2066c8a3001102a600480a9185e289c0548c2f001225cc06680cf94fe22ec02887eb01c60ae2066c0a9185e002400f803d17ae03344a3895100a630dc45d80510fd6038c3fc8c351742505c5de40cd815230bc34980091a16023a054c18f00e3250c02fc62b00110036451805280131fe402f87eb003e00f43f8800900e200346e08051019a2f545dd8c23070e384405440cd8fe20024038800d1b820144aab80cf17c22ed406680a8819f1fc4038801f007a00346e080510822033c9708d14819f007c01e8071001a284c00080a9873a014a038c05f0ff201c4030809d277a24bc02980030152306a038c7f900e21fc4612800917aa0034028801f007a2eec1c380cf00a6384487640718fd601c43fc800917c21fc45f1800d00a2555c5da80cd00a6033e0068051117e033a066c00d00a2007c01e846300124fa45a54071803e0034028803d08220e1407980710ff22f1c091833b01760332091c00d00a2007c01e88bf13e22adc45d8cf303222612066c5fd0d261fdc00680510012007c45f823b0c7a148400b951d1d9222ec0ae40718fee003402887f100e2007c066803c81e71fdc00680510fe201c400f803d01e603360db900b019a075405d8df281e70034028801f007a118c45f90bf1426000402980cf917633044c240a9801a014400f803d08c61fc4004807100061bec6238bd919c62efa02fc197001b02a400686110fee1fe407187f1001201c402f88bf0fd63bd40678bd517ae2ed45f08b9903de19fc04e80611309033e00f803d0012003405480e30ff21fdc3f593f1019e2e7c5d58b9729ba2e82067c01f007a02a4004800d0c221fdc33e80e30ff24fc403893b3018e32a404e86f71a4610448768c19190e2eea006c0a90fe20024038805f003e00f400680cf17b2306c20880e30ff21fdc5d193b327e245ac5df8c2d0abe285450b8dbf13e23d647a28977153d033e05480f3025a033c9e18cf1097e24b449585410a7e042408388ad1f1a231c26a40f3801a017c4b980a90fe20024038801f007a1fe407193f10246014c9f487eb01e6000450988b7028a523a091c0a90bfa1a4c46888b10a4614fc0d083750cbd00363f88c47014a02a43f8801f00c204b406793c319e23b2c2a0853f0212014c00680d902f62762054c071015204a461f81230fee1fc402f855f1932061400f813902e605e646b8502827302a484b81298fe204e40db81790ff225cc004801f007a22e43f5812882f3000c0bc8052827302a402f800300a6007c09c800900be007c01e897319ce22e4a7f41858152002402f801f17b2000c0298139001209da054c7f9015105ce00f803d00c202744978125a35e014a054c7eb003e00f405489730fe2002409281b7117204a65ed8c1d1782314ca91919c824b007c004897300e200f44a18bdb174a30745e08d9f18a502a63fb801f007a018404e87f1001201c43f58125216606dc49780530df655b41d48abb14ea) (ReplayFast.packedGroup 6 0x86010889a87df237c57540e98d2203a2029c2db00a503b68a880ec85230a440f842f78ed20bda007c063001d0fb6361874087c31b0c3c340138d86004a00ac6c300290f7e3618f2687bb1b0c2c041718d8605c204ec6f101390f6e375809c87af1bb404e416b82d602720b0c16101390f56391809c879f1c9c04e43cb8e5602721e2c6e10139058e0b1809c82d305a404e43bf8dd202721ddc6db01390ee6392809c87671ca404e43ab8eee02721d4c76701390e863b1809c873b1d8404e43978e4202721cac71f01390e1e38e809c870b1c6c04e43758afa02721b9c77301390dae2b8809c86d315fc04e43638aee02720eec1dd01390d6e302809c869b17fc04e434991a60272017c8e101390086010802e81971c3c065401d803a25c2155c02105550d1689c8994816322bc05840e9806a03a2193c32515a507261cd81c8863317142fd422391ae088a029c8df00a503b63d280ec80c301842924317825a11aa0d0c60703410aee4a082ba84d311041344023804613f2189c02313110c062438f0e81f30c9c07c42f98bfa0fb2148c60705210bde2fe86d685e70eb441142eda50229aa175c8d715810b8637b8f7280b3237c02c424f8776093a16dc8df139d0b5e2fe852e82fb236c0be40a1852e0282169c73713b90b4646d86de859325e40b742bd807e064215cc8db10a50ade8b280fe855b511408942a9807e065a127c1010a96459c127429da6c60b4c14e42a7999a0272127c25314360dfc06c853f130e0e8433141ed8de602720edc1010a96459c82a83170062093c0ed829d05c60bac45681ed01b10a7608083bb06f9000e001842c8523000c1b9427d8006323a13dc003134909e6001839484ef000c4dc427580062cda139c003200509be0018b3284d3000c3d0426580061af2053c003014d039e00180e6820b000c082426380060d32121c00311b1045e00181168477000c51542238006188a110c00328cd086600194b68413000ca6a420780065072102c0032881080e001868683f3000c6bf41f580063e720f8c0031c3907be0018f7a83cf000c64841d3800628720e8c00304e5071600191f08387000c81d41bb80063f4a0dcc00307b506de00183dc836b000c4ac419780062f2a0cac00318d906460018b06831f000c61341858006257a0bdc00307ad05ce0018bfc82bb000c63d41598006255a0a2c00312b504e60018c80826b000c4b0412b800630e2094c0030d7d049e0018c56824b000c360411380063122088c00317c9042e0018bae81ff000c63a40f78006203a067c00318da3124067867b0fe630e2067c003019e31b407b8c8081f304246f740f78006312438587f3187203dc4758ab7149a3a440ac40f7800601c47ce84ab081e510420b837111be115a067c00300e23872065c8351c8219d453785850f2d02a60b7807d044610cc31e4071819e21a446b80cb139e00a40388cd71aee45a49fa8eb3269d01c600188d7019e21a406589cf00a600a43048567015201c403087f3242e1fd49a7825d1b1a103c01f8c8120f601bc6f088ea8197033c304856710d2235c40f80a900e2032c03080f716d20b84103806722f21fd412e80f9007e000c0308c81182641ec0378de11add03e66bb9167269a24b207bc003019e1824054807101961fa446b80610fe64d3c3fa84ed0b96150c01f8c6d190231d4609907b18722f2c6b78ab7149a27c47b9907f18922f944068118819f032c2558071019e229405240f38c7618fc3488da681c7000c6368c8118263e6c5d740cf807e000c0548c8100c202743f4882900e2032c6368fd11562267c55b89f120f631d442080e3019e1fd420792b117962cb45f240e391ae229407c40cf8006018404e89b91186278436540cd91ae35dc48f8fdc8197000c43488d7007e309c98782ed118502a643488d7126220fc6ef8e7f0152133c65c40a99262377c05488d7054e21a40ce8455056a4bfa054c83f1262235c4348903230a133c82940a591ae049a038c00300e1026e46b80611e32070c3b889bb05c64d3c6b384ed232d0266001839717fa2e14613408f8006230a038c93d10d2235c6a683ef118501be0018061013a26e4640907b0d91017e196809880a7207c050881c80a312141b0832527ea4d7483c8d831c1a486a01ed16904f1007e0018e7906d224b200cc00325e60da4098400d80063e02004c00312b204aa001c8bf00120034001801900de261200cc08f0012000c4518053007a0274006801f01fe00643f880a9063a065476487eb11ae25cc028807118aa2e941808c5280a3000c006801f01fe00640ca831d1d92235c4b9800904ca474201ec03d00c2065a01ec00d0006007c07f800911ba23da00cc009001a000c349912f019e25ca008d1db1041000e3f887f9001200340018fb1003203da001c7eb002206dc00c80a9117e014c0018c43188a20ac01e8c3f00a22614030809d1f2a49f2028c0530006400401ec01100a6000c004925112e6038c7fb4011803202a42a28009001a0044001805305221ae4513800d00320024008800300a606d40cb40118fe2006400680a90a8a002445f801105522612008c019001a00240088053036a3fda008c019121602a42a2855f188e2e8c6218aef1e12007c01e8011013a3dac1568a7114de20ac41988311eb2355c622919b0d3e200c51084e1177d)) (q (ReplayFast.packedGroup 6 0x1a41698282808f134c70a831d04960b74070806905a60c742698e1504960b7446780470312282216ec3590c7e146482940b981320c741c180b905ba065c74f824b8bfa05bc04881898496062216ec54704be03da05cc099063a132c09385fd01720d2445840b98132063c05c80e101be042c02583a5032e134c70a855d05b9134e22894c285bb063c04c80b901c24e140c780990172037c08583a5032e0c741c18f4704fe01f4468903e84ff092c6b6837d04fe06fc16e84a4817317f418e83831e9a0d6415f844120a6114c70a8b0d0c7618fc0858513074a065c56e8b0b020e18940b880b8899722e44c2409981320e342c8808e871b0e3464b818e897f09640c4445d8ade0884309444f8a1e14ca210c7190d9a299a1f5c4ad086a100c009802e878b055c1b1882485ab00bc21a833500520f0401681691dfd0ade0b182ad099605aa040c30901010ab60ab8369103909ee1ad84de810309ec3fd8080850722e4093427d851e0fac1e083c526d502060fa82ad03ea00fc09c815d050609f4040848505aa0adc415847911b60c8409c812b02ba06541618b4110ba24b46bb82f191b60a54440881e810300fc04082d501fd0bb609c811106e210741908d1305e10b563f7827a810300fc09c815d105604ac0fa832104fa02045a082f0810300fc0fa8283010209ec13e838310ba04441b8813902ba20ac16a8ab7149a04ac0008a9114de0c8446b84790c12207c0ca82c30502179437d82e11ce2266c08982ef08c21a542fe82ed24aa05b42b492a509da0f721e6c28113350e8e46f92b3259e00b40ee83a907b50e2e46f8375001e4b3c280438990c216f219ac87b0a150cce40e836300d10c460188420861b37f49d5428381020a0c184c07103e9020604083a3097e0442142c7690a82232432d824d22cd0a0e0fa803f050a20a413e832105060ab423c82c3827204ac0ae819504ee079c2f280778df6390403b42ad84fa00fc13a428385060a1401f812b056e09f41c182c3055a03c40ae813908f20d040ca42c385860bc623c8194858717f434a827511ae04e4190815d1052179450286fb16822ae455d885d1e8a29d473882ef05860bb4246816c85db24b42698747143d0b0e2fe82c3021e216a142c7fb04f50a0e01f81f504fa09d413e8283041209ec1c182850622214449f845c850b04e413e828304120c8404081110712042c414827b0706057417681950df63f4455d8a75011e0a1417887471aee1dfc48d8309061a1794766879b0f2e044c0e3866520624ed48af84d285e309f4141820902610a16414815d070609f413d8283010204441c4810b04120bb40ca808f02720ccc17892bd05de0a12199c13910520c847e88abb14ea1bec10487471aee0c2426d81c70f361794186c80502550bc61908fd115723d140ae892b10ba224a176c1eb1282136c1768309005a1dc4a8a87c3055f168c2fa42839052020413d827d107a07d4190839107160e24085827502720a0c3b78941055e26cc156870110fe24ac230848506e210744778ab112fe0f8c14082f1089e023a178c5c311ae209a157c30d05860f32141c08107220e2c09c8389021605740c8827d064216b404384ab032a3f4455d8a750fda1bec0959317024e0a0c08985fd14950a0e2f286fb1fa22aec53a8ab7149a2ae433d8ecd28d24a3c30c914b1ac61e7c3a78335066613dc41c81d7132e26fc17887df05060aba28fc8bd024d142e1ba881c8a0701a40b183d68a03133c0ee84fd86ea0e841ed44e996a203742a84439886e10e45a844e1a4b6087c53e44df86c60f6a247c163013905463818151091e1862172cf9905c90deea07955d06f5135e017816b07ad13563b686490f7d134601688732301133e1c3839700d10ba618582e91151132600a80ae898f17b41d087c2898300bc0b483a9080e22bc1eb44bf8712042a1f2c79d0d8a0f92258c1951da2063a18ace7d062a3912200c40d08010d0e0ea918f071e0d0c50c86c50a1512a628f8e0b2105128e08984a1832a19ec24fc7ed02550a9601793cd12060ecc9ec41fd83ea07c41db8ee321c60a940fe449d8bfa4372213c40f084e4c8c09c433d867a152224dc35b1161123e0a68a488907199487086d488f711045bc8b132a060d641ae83af140d11b623681f488e70eac1b9802c88df0c741d8864b05ce02540808f850a6911b6127819719ee11ae3f9812a88bf06540c7914120fe115e085824f032d115667b812a883f087420f4447873e042a21fc3db23ae0272219c6ab1b2510b645d817288570444214c1c5083f1fd40cb440d941e220c096849e880304b492a892d25321a14016429390520e4418e88d710f2207c200849b23020a4c2a988b0880320a4304887900e2235c200826b26ba12540298b13081909ae46b8879103e1824038831d064205e420688b1062e13c420f8a0f17120f7413591de883f235c43c881f0c120c742e688f10ae6232c8e79463197a018c39e440d826a08646db8d772435100641488d710f2207c3048071063a0f9c04d8cdd0ee2006401693f50b96232c8e78ae70fce0ad41b6835687fb00fc0ae42b98ed60bdc66b82b90059026e43c89330982026c97943fba2ce123c8488fc687f3111c72f877086cf1c041b34391807e04421c6c39102e60e340cb42e7812a0b9c325412f806204ba1fac37507b5) (ReplayFast.packedGroup 6 0x14a40498a570c8a22bc775407f81d201c4023803f006a03a41c8818f00b20dc403f8a1314de275420880ff119e0574079814702ca27b44bf8879135a06040be8197217e4abc230823d02624d3c8f78ebb012622bc1c0417d90f2051c129817d269e1fec5659217104d06061b8820f043a06040cb4165831e0dc4208815d0376051c13b819521f203fc0c8907f0672065c0e9820f043e067c43c817d135a4d3c50180930ff628bc27781e70a8605942d686f883771194913419f82ba17940ccc7fb025503ce023803f032a00d40748391031e01641b8807f14261044467817308c64b84726900f038e042c0528879065e03cc4f6897f03de0f8c0a58281103e4bfc47c8c8a81e7042c0cb833b0176023c3fd80f280ff00d40748391007e063c02c8371082203fc46780471b3626dc83f8339032e083c03f818183a605f60a38879135a4d3c04988af02de0be41068131050216ea03fc035072200fc02c8371031e10446cd833b017626dc01a80e9072200fc0c7805906e210440b9846307c60a0402388cf011e029443c832f103e23e403f41478bfa0392079d39914d22c32072c401025a103406c892d0a7e09c4331405981d201642fe816f10f20604047406ba42e33b202cc0e901e6051c169869106064f64848805900d6018c42680e4828f03a4079817d119e04a480a8879065a335c4c380f704a20a7c34a816d110a09444c386fc82530c94200409787220e0c040839903a6025a079cf51011d03b64168e6881d3272c07680f301d2011c01a803f031e044407f8371032a11a40f881290e9a06645628ac913e225f483f9191032e042c0a381f4833307e448a885d030d04a6074812903f1061e6848f1b0a7244ec0848e870ff60f840838049047104a699380d906d2113a079c0e9008e13ac3f9818481d303a4076c5fd03e103a64e580f303e203a401f80ff006a011c0ca81f506e204440c780ed158a2b244f8897d20fe464422b40ed806a011c0c78371032a07d43a684690222245442e837111a203b40c3819704b6367c0498ee3021503b64688253030d024e75e8093116103a607981f1006a011c30888e306920ee407487470252070c01f810b0322063c08880ff06e206541cd81d50822464450a8a1913e229d47288339043e03b20c3c987131904a61dc8349161a12748ec843e81e73d440fa40ed8f32460c21040e981d20f5c1ed869522fa476413940dd8aea2072069c363013a022e15b816910e5011e07990e926f203cc39781f10bfa2db43478ae50c6e011c64f856f09ce00b406c80d304aa19e4171808b09d208ac106408b81e607c4023872f0d1e17f431b8c9f09ce03642b790e1053a037407b404783e21cbc34785fd01e6011c30180d9264d011e0f88b6d01e61a3c2fe8ae521ce00d4397863709ea02ec045804701da155c32d4047806a03cc0f88b6d0d1e17f457290e701161cbc31b84f50176011c3df80ed8e8e00fc0c7898502ba044407f810b06e20e6c2088469067627cc4f68d9b19a22afc50989150966222c3e6408b96da45f4397868f0bfa18dc04580470f7e1954018408b8e5e1a8c99a80ed011503ce0fa88cf1266023c2fe868f0ed6073a06ec72f161a471428780d301ba0b4c03488d1160a0a34412900507ba0e7478d40ed89d623442198a8715c103a61a691db07b5022e8be80e90332110c045806a81d34e146a2806300d5037e80283dc8173232c54a4035807e00d2023c59f063100d601a8775008e110447d80b921d2037c4d6826a81bf0c7418b40b983e2234457f4047806a03b4023872f21d21a8c9c289850a3617f41414047806a0c740c7804701d202e409480ff11a20c7481f854702ba2b54085819503aa0644483938510522134070835d06b201fc10783af24c609dc0cb8eb5046e0bfc193878506e2037c79d8a15142e28bc7a287d31d2613d442e81bb0c8103a601a88d10eea03a40c240ed806a0c7407680f30e5e4e148de80e106b20ebc07b40f395aa23443ba831d030a02e481f80f302530b2480a40f391a2241c9c28da701c209ca076c8d101d320fc48382c90db9037e23091df125a21744eb8413112d01fe2fe80f2806b1dd401a893303e900d6118877501da061403f80df05920d5407b80352029037e06f8b0d011d01fe1188775030a06544688173031e011c09486f51c2a0b2447e88f9117a049c03f80e9023101fe0b9810b02ba22f409393a306e2118c0ea88d10256410c53c897d1e7612e40cb82ef045e0b141448d77030e20340988af90a7e01fa0c3d03f08fa0d72094c2310eea061446880ed02e6063c0238129030e147c2fe86910f0a10520c3c32106e205cc2318195021607540ae812b038617940c3840f096a0e3c5098a19136e29d41f2418791a24e1448380e104e6369c8ec84e705d504a64688441063e202c1d39385109a212c0c381f301c206e40cf8aa3044a05bc0af82b30c7e046428781288463151c0fa41cf8cba395c32d41678bfa0ffa076c7a511a246f442280ed02ce11048298f47039e0ef205cc7a5119e0224076826901c2215ca3189070a3a27a204cc31d044a09fa023c03f0132063c023833d02160e940cb8f5504624e2c070906520a5011e0c780990172011c0cb83a50216218c06f8ad50d560afc8298e151e49011e1c180990172011c4c284d31c2a0c7412582dd01c2)))) (q (q (q (ReplayFast.packedGroup 6 0x459c100807b1a89018618e8007006a110424a806108f502ae0038075926634b2003c03500ea001c055815b007e063c08981850fd203fa0c2c111130a06543a686f71d2a042c23681f082b7001c03a8035007e0654089815b0cf611aa0adc0070fd202ac01f81f502b607c20afd167264d02ae00380ab03ea057c0f8835b264d057e41f88d101b20ab41b4886d104a2d9444f8d048157001c01a803f031e044c07f81f501560444214815f06e2104423587f51d0a065a055c00703ea20fc46888670dba20741dd88d128c60194055415f907e2344045815f07660d8c06992cf03b9057e32a832511a24f646a2840708160774249828f005a01a41ba83cb091d056e03a8195130a1d34003803502b6042c127809508de09649be415b832a044c37b818f218a1fcc08b4125824a196a090c8d10766137a003c19d007e057403a8195031e06144e5803502b6001c25181110fda1fbc09581970bca433454c8a9b14ea25f4090919d06e1056e0ad81cf1586271456289f11b7e293401f815f022203fc01a811302ba01d40ca818f1396076c37b82e124f61b240f8812b0216159c06f87fb032e0bfc45d821d20fe05cc1338371154e08f40d241db839e2b144f8803f02be03fc01a811300ea06140f881db0222063c4e5837108d2117c0fa419d80ea061442e819d0415073e01f815f0222082c07f818f00ea06144e5803502b624547118461040e0dc4089819503e2076c37b8e950216093c08081971f3233dc553812a82b7057c01f80ff00ea063c0c289cb006a056c03a803f032a272c3a6818f030a11a40ed837082b706543a6827706b6044c0fc81db02220dc48a0810b049e44ec0ad812a82bf082c01f80ff006a044c03a8195030a272c8c281cf0dea1d341068ac5158e293453a82e1096204ac08581f102be1fec23781f8841b01d401f8195139606140e7874d031e22e4711812702be0dc2105c03f01fe082c10681110463063c04081c50736065c085824f03e108364e5803f0222243401f815d1396217c42e890f007e063c03a89cb117605cc01a8113032a07c410686f71d2a042c127819708aa08be29c8e87154d083601a803f0226057403a8195031e06440c281db06b60dc48a0845f021627c489d89750255082e01f89cb10ba234445d81730dba07c40f9d16704b23a1c0be86571b5603da0cec8d1108a2404682819d103e207415a8ce500d1076e21883cb07664f647cb41d1908a234440f881d1632166487e41cfa30a0f2c1d990531f2d04869e681210dea28ea090d3cd054a0f2c42b4075824201d20dbc32508b9064e38193a4831b01048f0412191a220fc433881f1292377c0908aa482ff1fd40f0416182d20ea41eb407580ea07c40fa815382a6058443e803082fb14e43f3416182a6092420441538a723a1c8c09167006232ba075c1b706f502ae4688b050156019ca3140df838a03763fd819681270d6c657407581ba211401a803f022605744c2818f11a207c404983710fde11a40cb82ff00ea0444208919d073228549e389f1041e46d487e810b09521a6c14840758fde065c422800701be166407591bd0f6201d2075c8d12566207443d802d104a0a041b88469081e114459491ff02e603e41c192d90965037e42288d121fa06aca7881531fd9024e468803502be037c2cc809308c2081c192805881bf21144688825001e4b3c69a922907e646f2049c0930f16211446890fd0fde48f458c9005103e1f8406f87330f6206841ee40df908a43f43f78111031e065c1cc82ff041e109c9e340dd83e200fc07f8035022608ec095818f01ba0dc407581110822037c0adc371022210445ac819681bf037c07381db03e9037e08881f503b6042c063839b24e901d603a88d11206241c69a87330f4604f44589167002e497414680de827b22bc0c640eb83e200d446880eb03ea1b748b38259012a04f4229947715ba03da09ed167120e34d439a82291bc903ae0f888d1109a2c144258d3508a607d418e80f71162459c1268225119208341ae92a7055e2054822819309aa074203ac8d1072a0d6c03a839d02fe1e141eb836902c22c1206ec1f1007e057c0fa88d1006a0c940cf815b02fa00a416d80530062459c203813d27b2111407580dd05bd067e248822110f615041e488c882bf234418f844108b64e8c5149167052e44fa0adc32511a22c145768fc7080e10140ad815f102a0a54016853d03a23ee407b4181901a06ac914417f91a20e5403a836328c505f643e887b06f600b430981b7021239220b2c3a90059054e91487ef068e08d20a3cd331b5606fc1fb40ab91a22c141994093908a0e2c1ca809307460d8c9ec409386920e544834059a4521fbc12c80591f3101d61ce839506b60f6a02cc379020206da023c1dd09ad00d602c87ed007e011c02c8075062a05740c78035028e0c841b88845119e044443c80e9103e17f407288b1041605cc197809301561a54586816d051238520a3c845119e00f6178887901d2335c16d85fd01ca00f2049c4630822065409585e50216070c1a14075808e016403a8093030903ce20d817e81d321e440f8609242e1fbc9a78b19037a1eec06c8f1281271fa402c407f82a6525202cc03501d20e4401f818f00b20dc42088047119e01fc1c180810732051c0cb81d3024e09dc3fd81e710f226b40be934f1406) (ReplayFast.packedGroup 6 0x250413740f9800e00fc07f8139003605744158111031e037c6598117223103c6003803f01fe04e400d815d1056044c05c83210e02239c55b8a2f02224d643e7896704864bac46d83e7040902e6003803f01fe0444089801b02ba02e455b8a2f027220ac07f8e650f9a065c3fd81168173001c09c882b26ae07d40038139105641744748371081e00bc7a881dd1f8e0a5c05c93668037006c01f81130fe6045c07f8007032a04ac33d81390e1604443fa92bf032d03364aa81eb1d8e028c097804c81931c4c19b409f885e1c54064954e811704045b8812e80c3058c664808a803701c401f8113022203fc00d81f10fe601840fa4093847a2322030c0070d3604e41278101032e01340308ec70e0236d40c7408d82ae0cd4156854301b23a1c0ee88b080c30e741ad865c803700fc089810b0fe604ac08880ff0fea006c0cb404987b60da40234035873a024a00ec8bd02e5001e003803500c207d40f8831d011a0074116815e803b0074066803500c207d40248007011a112c468809e806b018401a40e58dee421201ac0cd03e2007401a40d582a607c2066c03f01f6001a055c9eb060901ee33282630906327c08083b706364342024c0070092023c0f888cf07ce0392030c03f04ea001a024c00701e203d201bc1e30912136a01ac03f032a001c07c803703ea012401a83b700c2074443d87e111da259201ac03703ea00fc07c81950092044c42288d1130a042c03d835b04f214fc1b4803525661444239812480f700fc088815d0e9a1bdc3f6927b0256347c53790ea809300fc4c280cd108a23440ae80070bfa0d3c05580d51d7a4c9c08582352a021d3406c8063089a159c9d7938505ae1bd409590eb04c229ba01bc0f9007e04440fa8049007e065c07f8643000e00dc1db80f700c32a9c03d822e806f00fc089821d130a06540ae81910216098c71380c7073e1e5401b8ecf21e620b4417806113e627b44fa89f70e1a225431c837119a23d1455f8d3114ea289470f87d109fe14b42b6811d0eaa1d4c3c790b71121047608e891508ee17742e0411d91123a241c4404983ea03e446880070bfa0d3c024898d01ee14fc34882d3047217dc81c40f9800e03d627d81f481cb001c1da8dfb01e2094c19140dd8786079406d8148813f0eb418e809b013d03561dc80070fde46f465c851d06c648f2066c8d1000e10ec23f8fc725f102b6476837a8157211400390fd0f76147406c8cb9264e0b248de409b813602864768680813f0eb418e809b11da06cca078d588137281c80280b91ea502268b381f300f703e425e40758fca0b92030c007087611fc56783251f8e3fbc72d8295014223440b4816303ba00b45828069103a1754090404f86b611cc027405786d207b2027c3f507ae05a4016403586b60da429f84f280574ee4458853f036100760158006802f0bdc34785fd1e3623fa003c01d002e001c01a88790fda1fbc0e8401d800e005c01a8061007e0074038819502261b541c8815d0cf604ac07f818f01be1fec29c8197043a0bfc02789d50ab6099a027c21d0c2900760038035007e044c0308195031e005c1c8801d012e071406682a8803b001c030803f006a005c1c888cf00e20c840ca811301fe063c02b89d5142628b45378a91009e01140938277223a0072022c0e5115e100200ec19502ba1bdc49c818f0d3a06440938277262e4b2c77987990256178c04f87fb032e0874136801d04ce011437c92b91306108c335404f8642065408986f7031e013c06484251a45013e0b9819502ba0c8408986f712721a7407f890b011e21e402785e3105a440c44d805d859a262a027c191009e0174095817d0ff608f41e9819680bb141496085e505fa2cc202bc15d0642065437b80ff031e064468f8d9b0326015c93d82e122961864095805d09fe01d41b087fb032e41fc17f896306e2260c4d48a2502520114093827704da274c4ed8a5514ea1a7449c80f50a56191203ac0ff00ba366c6cb817300b60c4c3e7882910f2207c14081ff047e0372030c09b000d016e10f842300b5005e0038035007e044c00b806101121282030c017006a00fc089800700c202ac13186d5032a040432582e70cf6283c6bb811d0255018601f8017006a044c0038075032a19ec09586d504c601c4332807b10f214e43fd817d05d642c40de8e9908b24bfc2b281330159005e00388cf00c2035400b8007119e00d442280b2802f018400388cf002e035618e8400802f00fc0b98007064200d408980ab032a1bdc07f8061031e0644467807100f621e40ae837108c603541c6819705fe03dc29c817d05d608f40de856725fe207c0328829002e04c43a38d770d920b1c52f8a6114ca36fc7a2897d1e022d4a00bc96f0da2005c1ee40d584be03363fd807102ba0c8437b80ff025608ec17085e505fa293c68f8a4d146229bc75785550f3e14a40d782eb105a159c2ca4061800e01c40038331011e0a4c01f80350226049c0558321032a1bdc03087ef032e063c0ae82ff0fda03340954061811e02ac03040cd92f64c5a059c8790c121fbc40f81bd269e1fb427685990302485a030c061000e029400389ad00c20c744678321006a21e436e826b07be23ec4268b050532209c27880b301aa36ac3be407b88820c7c1d3932d05a20334964802d202a01ec58283fa80f70c7c22090151192)) (q (ReplayFast.packedGroup 6 0xc08880170226027c00780210642065437d815d032212ac1b881b10002107408d81ad156e29bc98e80c1149a127c37d85e50cf63b346b1879f0c321d3c4cb81d709ee08541954017801e235c43c8321007e04cc0ca86fb00421fb400b84850a0e3c7c0a0803d0e8e05bc0478829109e480c2b38a34802f00fc0ca800302ba00843f6812b0bca003c46b832102661bec0888371000206b44fd8a6f01764c5c093804502e60cbc00b810b038643ac3cf8747022a04c4230820901260d9200bc8d7023217f43f683210d2a4e64586816d0a3a1fbc2469299035e02c402681e52aa1003e01f8111015607c40fa8025002e11fc19287ef001e054c01584bd02121db403a4017807e02ac0f881f5004a06cc08587ef032e1e34001815d0222064409984ab06e200044d780170226027c06381ad04861c043898833006a19ac09580e71382010417a806c802f02ac0f881f5004a06cc17b85fd0d1e2b94016825b11da000c25e81a1230203641c081070cb2077c00b83070aa100960fa81f10156000c01f815d022204cc00d80ff03fa1a3c2fe82f710562b94476802d024a0dc40128197043a399494e8cd1081e2ae447386f5052a05fa092c0ff02ba04cc26e80f989f6065a041c8df205901d603a83e8805704cc01581130e0206cc23f810b01ce3c7c0638f370c3620a45268053156e4d5402f402b91be040c34785fd010600aa007c39d0246019c007884906d20dd41e080f88247237c1ad839d099e09ec28140ab800600fc0ae811102660654055813903e207d43f7812306e24d240858103026e044a091c1f103ea1fbc0ca813300021074537812302261c2c98e81ad021602ec1db81010fda04ac02685e50cf63fac09f4123826600045488a6f145a1fbc0cb87c9032a26140c8861103fa1fb408581c3025604942f2804105f642dc0cd84c50245066e486885f1225017e02f829505b104de98e840f11be04da0a0c8df08fe2d1c7a540af8536087c951833f03361f4a041c69b03d61fb417b85fd09d210e402683c10622018c14380830806004c00a80af028106ce3f787ed072506667e888e70e02310a0c2c48b21a601120c1c28f099d03e6017843704fa3f1c02340ef81f203bc016414d8e02239c0a68ab0819b511c22381108007000c066803f0855033603887e9007e000c3fa82a902220e7c08581fd003500ce01980cc8017124c00540038fd201c401f80ff0222064409980210f1a006c30881f103ea26142fe868f05ee1fcc572812b10e600b412d898701b206140c7820503320dc40008469142612d40e387f5032e087483f8e2526ea0d2c4f989ed106a1bd40c18cd112fe1f9c45387170fa242347ba865909ea20ec1be864103ee000a0c2c1f1007e06144c24199864a17f417b81b704421b3c1bd41858036008417b868f0bfa00fc2168ae511da1344016853f1f1a0c2c06c838103be041a0bfc40322fa4a2207ac47f14f503be0ab84fc804300fc0ca813301560c8408880ff0042063c8ad8197064204cc038815d025e20ac9de87fb000d008601f8195015603fc255813306420444038815d1056281455b8ab9145e3d14732819701da06644158a05156e28bc3e78ab1133e2ae47a286fb26b239cc73882cd004103b637d905f042219d2069c58709c628dc28440c3a6060b44848906b030900862f280ed09f20082055c03f032a044407f81330322006c4c280ab031e0814069815d105632cc40b8ab715762af40cb89f114ea25f40e681f503e24bac19c824f0bfa02ec10f810b03aa403c061891108e2206c077904f0cca1bd431d40bd90521fcc05e40d3815604d401f81110fea063c0ca80ff0266065c8ad80f113c502f646f8867005220742f9817e815707c401f80ff0156044400d80f5026605744158197032a02f41b885fd0c4e034a09bc47f064a4d242c184051f7e0ac426c40d391be3f4406982951ace0da428a40f581fe02f41b8802503e9034e46f88e71fa21bd402740bd8266057470880f5032d02ae01f801b01fe065408881330156034c05e8fd1156e28bc20f87ce817b065409986fb10ce03fc41487f505b600a40298197043a017c207834a80bf237c2c181370fce23244c391690782017a055c03f01fe1fcc088813306e21074055841f253902ae01f813302220dc400089d50256006c07f88870956065441b87f5032e08740fe810b017a02aa003c007058506c600382ec835f001c1f640cf800e033a071c00701c501be003806e803f001c00f4019800e0062004c007001106960039566833b001c9944193800e183a0c2c00704450606003953682d3001ca794161800e08620afc00729650036003800c82b7001c9ff4159800e46da0a2c007036904e60038158826b001c0a24133800e04e2097c00702690486003885a81a717f40ab80d300c20f041b98120817b001c09c811106e210740c88125025223a4121929d156e02f410f8a2f068904a641b83d0824b107438880c32a9d034e46f80d300c24f6c9b58407051e0cb40348369079e0272069c02f07aa2104069412186ea07b208ec7a3125902ae02080aa81f700bc19a896a81f300bc0b040f19052055c433881f103a1fcc2f9947b03c102e61b488268037001c01f80b9032a044c07f813900360574415870b11ce2adc088834102561fec9358196817303c401f80f90172) (ReplayFast.packedGroup 6 0x1f744fc94f1254618fc31b807d14160d441a985750f6a4912040c60910f2235c40f8081037a485c9a740858002199406e8104810721bc2068e7a80b700041d6831d06fa352c33184891f19010e00083af04961b72004c0010bfa1a3c0b39289001218da008c0010bfa219c34782f70a362b9466484d10a7e02a482285f9002100ee000803b063a062c180804310f6019c2b9882115ce0a64431805a810300042fe87850dba207c52c81bd130d01fe0a3800080db0004325809504b226ec0688ffc80af00041d6831d007201b40504021869a008201cc001075a0c740ab806d11da0bcc257940f06f62acc12c802d03ba00e40e0805680eb17f46848153021212f40c3406d82ae0cd2032c95503c60ea4132405b80020ebc0c4405988ce4da2028c35b0041011e04283a123f20a9a00dc0010a3a145c3ec801a807b00044aa83ad00ca07a41cb8709098e23b2018c0011be2022c1c9402580020eb418e80630892442c9c591b88043055c00fc6dd0001006e406807d1ef9005e1ba85d6801f255400085fd0d1e146c572800f11da121c3b48df71e721ef439682291949003e00080b5075a17f4347851b095e1c24033810f0f7a0ba4018400386620006007803f0222063c0008081038a0e6c0cb810b049e000c04b81f0800700fc0078111000207140cb8081031e0e6c085824f03a6000c06f812b07060574099820503220dc400b83210dfe1fbc00d80ff105632cc0038ab715621a9c51789f112fe02bc3e787cd2476085c27a84f9107607bc2308fa906fe22b44b487b9023a392a00bc03f0222003c1188001803e023c000803f004a044c0888003001e007c0b98133031e005c4c283210e023c5c063810b017608149688abd12fa00840ae87ed0d361fbc0cb817b009a0bfc7af81488003007c047803f032a003c001812f004a044c0998017130a0c8400088db0042057410287ed1b5e04ac848933906510096000803f003e005c4c28025032a00f40474025807e00843f6812b002e261400088db003e05cc190800302ba003c0c7811102661bec2f28e311e2e2aec05d8a75113a4c5c08581270bfa1a549cc85172279000601f8371001e063c08881330002284c001815d003e05cc23190bf032e1fbc010c01f011e00fc01283710042006c00b8985007b17f4347876b1e6a0ae2012c03f002e261419081330006057407f882b001e063c00f8173147205540888cb3156e27c455e897d1c9a03cc10281bb156225fc03f846300b627f451792eb102e00843c68345138227340ec8245022a0d9200fc03f002e261400f8025007e005c4c2832100060574099800f040a063c088819106e200045098a91037600f408992d10e02027c55b8ab1035a046c4f8897f018e01fc3f7819705fe106425d80470f1a07644df89c10df20aac33585b90b7e20c4901403d807e00941b88017130a011c02880250fda00fc099800f040a063c001815d0222000450981bb1522005c4c2803d0fde20a40cb82ff267a3ae40d385b5131501460078045025a103417b88ad21c61fbc0754047807e005c4c2800f000604bc0524025807e04cc0078205022203fc0c7800302ba32cc55b89f1067602ec517882b0042006c00b89850f9a13d40128495008d0096007803f031e000c0ae8111026603fc6598ab7145e20ac3e684f5002e2614010820513e20cec05d8025102e074c0cb801b06e221e446b934f008e1fec90b8461079a209a023c3f902621e9c3d18640804b003c01f818f00060574088813301fe32cc55b8a2f1056006c2fe868f15e9005e485801703e1008e0ee80ee802f07e4001803f02ba04cc007818f0222008c3f7819705fe011c1b8801714264c942308024808f000c01f815d001e063c088813300024fda012c00f064a237c02c4017864a003c01f818f022204cc6ab80251c62044c00b870b0329008e001803f02ba04cc0078205031e044400d802101fe17f434782f71056205c659929d09c22b949758197156e2af410b802d0176093c51789f112fa0b1c08587cd03923f9492384f5004619043e586f5070a1d741089202803f0c9424a8879003d00f646b80e8805704bc061401f91ae003c0019581003d005e0898133001e063c0888e3104821bd4017839d06b6005c1b483da804b0444099800102060dc200bc8df073a048c0278047010608ac831400f800600fc0078081004a005c0bb8e3f032e0aec066401783e200940078081007e00ac0d987ef002d00ae001803f001e020401283830222006c17b88ed06f60c940928370804b003c040803f0222000c01e802b004a09dc0ca813306421bec0ae812b03ce001c2f28829235a182443c89ad06e2014c02840258fda009201ec1f1007e261401281950006003c040815d022204cc25587ef032e03341cf87ed269207f409583710226179433d80010c8e1c2c5378a91156e46b43cf90b7149a1d543a994691071009601f81950006057409980ff1056009419086fb140a2adc5588abb145e267c53a802b024e001c03793170ff604cc001815d01fe20ac00d86110222065c880821101a500ae0078081007e061402280cd115a38fc0cb402583e200fc00d800f010207f406680f8802f03340cb400f801e11e4010800f064200fc09981950df6000c0ae887911ae005c08980250a0e1d1c1b38a6f1d9a127a012c03f0266))) (q (q (ReplayFast.packedGroup 6 0xdc0fa803f04a600e44648282806f00fc006803701fe00ec089870103ea003c006803f02261fec0958f2d1cba049c12780a6807707d407987fb025a048c12980cd037e507c0d984bd00763804252804b1dc202cc8a1403b80161fec04c803a807300fc1108122806f00dc03581dd035d00de0fa800f001a00fc3fd812b02ae03fc010812d0246044c0df8341097a065401b804b00fd00de005804702c900ce007800d007e20ac3f780fe805f00fc0078ca3031d0046083809f22ce0dba007c3fd00171fa4184800d007e002c089800f0e0200bc3f9812b022e004409386691c590046006803f001603fc0078011005e1fcc0958033022e044c380808311ce2adc5268619003a029a019c03f001a044c0ca81991b660b82017c03f0022063c00580030fea033c0cb87f30256045c017801d03e100be01f800d057a03fc00580cf0f1a20d4089800f0e02221c08580a7074a010430c80c5149e04a45188eac803b00fc0638177033e01b2008c00d007e00440058113001e1c044738ab7149a003401f800b0226003c38080ff0fea1fcc026812b022e0b8430c861f032a199405380bb246d004600181f1007e003415e800b0fe6045c09587f5032e000c4c2886701fe20d441b8829020212ac089800f0e02221c0e280a500a606542d6837105c21d3433d8a49149e347c526815112962afc4cf8a3114de04a423b8e1f151224543648799138201cc2b581d709ca462a007c03f0022049c00e803f001e063c0178011001603fc03087f306e2045c019882901e900ce433808c80230144008402f807e003c0c7800b019d004619081f4801f0c840fa800b020200444aa803d001e02d403280370145004601f800d0016044c0ca870b0fe604ac08b867b002200e4414830c8023040407987f500ae055c664809b01b603e4074400b8fd201c40fa803f130a0a0c3f9801103ea00fc00681950066042c02f800b031e075409a89850fe602f40e180891fa21bec3a69160801700cc3fa80dd020203bc23f8d7d030e00bc503800b044d017e01f898503f207c402f87f30021017e01f800d06e22614019810b032a1fd40cb805f031e04d423483a52622038c078405f83ea1fd40f8810101e6043c05285fd10e21504743814100fa33241b7857b0a2620845038132806701c401f8985085a00cc0ae87f310e6017a019c1f5020a00cc0d881f0806700cc04881f48067041401f89851172049c01981f8820b01c40fe40f5aa1a0032077c14701ba11fc2c1810501e9036643c807101ce0272069c0e71e4205bc06c8185108e034c81840e191be007c0ee825902b1037e08f88df01ce0424202816328b902b62fe868f02da02b2069c0e1027d0276ac0801880c3027406f8060815f067446f80e701a606d40778fc5099e02bc1e0406191be039c03081fb013905fe46d832101ce061443c8ec9034a3c7c0bf84990025034e06e88df03ba0a5c6a28fc7077e2a541e0406b81ce034c12693c48017039c06e81150202061c23f8d7d0016281c20181c10991017e07388df02323b240358e8680a7037402982db00bd0716080800e81eb037407a8a07030d067646f8481052a0672015c071005504167df8104830b236c073887905b63b220aec49302b902460c2812301220fc47a5408981ce00bc1a688b0809300bc0244001811200020e0c3eb000106ae0d58000836f27e400041b585aa000209ec13d000106ce1258000836311bc000400380060a4a0d7d3a3000106b62578000816b02d400040d781ae00020d4c9a30001069ea78800083472844000419d895a00020cdc2a30001064657f8000831708cc0004189924600020c3c8b3000102460488000830b2b54000417f87de00020bdcd51000101f603e800081a3034400041778c9600020b6c51b000105a66fc8000814f029c0004167a3da00020b2c18b0001057664a800082b3552c0004155a89a00020a4c2030001051e554800082833d0c000413f9546000209bd295000104ce6528000825b36ac000412595e60002091cd33000101e603c8000823f4ac4000411d82b2000208dd3710001045656f800082234a9c000410fa0e20002084ceff000104166eb80008207352c0004101875a000207cc44900010386070800081b7036c00040f3863a0002075c357000103a61af800081cf0c7c00040df887a000206ec43500010366116800081a7089400040cd875e0002063c3b10001030e1e38000818307640d481a30d9502762678001005e0c7c03080c103ba027407783630c5d03060008061052e35149588841078901b6000831d00d902ce000886315aa06744d340b1908e015a023c05702ae0dd405781a502d2011c28040af90f6055c1ba8b20815b17f43478b5081570bdc05240a9810e21ec23a4095800207ac9d0406da19e0b9c04a8e011f0a09648b381011ab601b2019c0010fe634cc6d5804b1c0222d2007c001063a00cc00787f5014a21c42a087690fd23a1c8b3922500b50296000831d0159028e4398cc91151019600080a3007a0c744aa830b061e0284267806904ca0194266802d06d60a9ca8183588147000405a895503d6028c05087c3070e133c9f3830f054102861d08164813f0004aae82f2813313ec07b404b80020ebc1298dab049e261c0258099020d025e29c835b0756047a049c00111ae02ca045c0010356) (ReplayFast.packedGroup 6 0x45423f85831afa3f1c05b801501fa2aca002c00301ba237c0738001245222c408c818903520a2a001c013011e002c00880130012000400287ed10f2235c19080f3003e000c1ef82cf269e460400c836d02a9000e005803f001a0014001832100021fb4009800710f2235c66e80f306e200240c784170066065c06b8ec9021604347cc8461267e00ba008c013000200143f6887911ae182440f8011242e03cc3f38f1316d216640d34013801e00fc0068033032e00240c782ff0006001446b8371008a05cc1c69076801300fc0058003000200143f6832108f2004c0034003800200143f680331052000c0044013801e00fc00080050fda04ac23c81950bca09bc019804d10f2235c1908045002220a4423903110921f5c04280130e8e04c424684c3023a0442009c0770019004600080050fda00cc004c081012500160fa800d007e26141b88033032e0014008818f08d2105c0098009022604ec55e897d117200bc093801d02150026006800f007e002c002837101aa00440a28985031e11a420b80130066065c09580f30002035c0858041074a00bc50a8dbf1d4622e411e8127015a0644004868f0bfa0b2c0d3863503422b940b8813705bd004e02881f0802300cc00280d5009a004c0f8810101e6000401880a500f2021c3b4916700b600443ec811a8027002c08080f3000200cc04a80ab097e055400d808a800b002c01f800d001e26141b88195027200140958013031e105c00b811303e201443a68328802f00fc4c281f1007e00340ca80210df6000401981970316042c1d291748027002c01f800d001e04ac0ca8001004a068c05886fb0e9a004c08984a301ca0ca4538840f149a336c0cd40138002068c0339031020214740d581b7002602944768149035a166c286401380ce02a2002c7ed0003002c0198001000a008c8488013269e14dc07b4013801a003c01f800b01fe000400b8479031e00cc0cb802308c2001424a838d1696103c24c849710f2235c19081bd04ba207c0b381a50025008e0058001002e11e400280e710f2027200bc00b007e003c00680ff10560004190800502fe044c38088e71562267c43c88d7002e008c015808e80470014073800111ae00cc06e819d090a141c7f98fc70f55005e01f800b032a0c84022935d024e04bc6e8814b02f50016005803301ee003401f800f06e2000448580ff105600cc0cb800508f2063c679841722e22ae455e8f4512fa3ae435d85d90b6a05cc00b810b074a01640dd898a802f003c01f800b10f2235c66e80f30066065c23c818f05fe1ac406389d900321dc401684610a6e175c2bd84b7269e3a1c0e3837701a2050a002c00f007e0034000832101fe06545028ab1133e0014047800f001a002c01f800101fe20ac19081950df60dc40198197140a2ac44cf800502e61f540c7826f10f2235c29c817d05d606f42b3881f0cea06942ce874700d22c3c09882c1091a130c12380ea800b00fc005887911ae01140b08179135a01bc48f812f0ace040c94582ea8003002c01980f7007e261400b8001032a07c40a9842c800300fc007800d057a00044c280ff105600cc0cb8a050df61d347208ab7152228bc0118113029a19d4076935901921f3c27f856b0426086c51e8005029e0152011c8df01ce04640f84017807e003c006800111be039c07f8033032e009c01a818f006e008c2308017071a2d2c2078029014237d401c8a07051e0a5c0dc8169099e0122014c87d005100e600b88df01ce37d40c180388053002c46f80e700520a5474580b9104e05ac1b18cc3024100e60058145014254542534017807e124411080a10a6e21ec2f58016804700fc007800d0066065c17f80ff01be0e1c011885d097a3eec20784c08047037c1c380e719963c7c14a8022806f003401f82bd001e00cc0cb8027006a063c17f81130002261407f882b032a4eac55b8ab9157a36fc7a2897d1d263ae40f8885d10c205f411e8037040e0e347808980806f002c29c88df012e460407d8181009d00d6005800111be02bc0ce81b50302013c0f8402781120006000800b006603da000c1f1007e261401b8039006a0dc40fa800b007e003c006811301fe20ac9ab8ab7149a28bc3808033032e03cc0808153000244ec0ca807b02161d3479b861901960f6405f84ff004d00e6007803f001a0dc44c280ff105600cc0cb818f08d2105c8b88b4b10ba0e341d2810b045e07c201ac03f006e26140f8803f006a10b4005835b02ae040402b80a503020dcc1fa4037801a003c01f8371130a03fc4158033032e00dc0958039031e11a4679841705fe2ae45a58f45071a0e9473888b90216065400e8126807307c40058037013207d201bc03703ea01d40f84037804207d2019c7ef00160034007803f006e0c8407f803302fe044c38087fb02560d0472e8f2d032a199409382850ed642440984033801a003c01f800b01fe00dc43c88d7064200cc01c81130e02239c55b8a2f149a1fec09581170682397479691230c3e065433280a7024e083c05d8479050a030c3b580e902be018c0ad4039807e00dc46b804302e600e445e81270ed60464347813c8073002c01f800d001e00dc43c88d70ff6064c09580ff0642242c0198195000e28142f28b410df6049455c8abb0216070c7a28a750f3e39c449c81cb00b900de3f7803f130a)) (q (ReplayFast.packedGroup 2 0x424425c93750b5a1fb40958eb91ce23a4c2f080550cd62a3c4e08865031a0302003c0090006125400380d8801307c4007803f001a00cc0cb8005031e0bfc00188df01ce000424d92290232056414b811304b2095c6fa8207071a38d2002c03f000e05cc002851e800f001400180dd11be00040708f4b0202) (q (ReplayFast.packedGroup 1 0x3c15e8033032e0004001800912160c8406981130e02001c04988292062239c0ba8ab715722ac455e8dbf1e8a267c4be8005031e03641c682ff08c2) (ReplayFast.packedGroup 0 0xd007e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471394 : (runProg 6 (evenMask 217) (s2471394,get4 s2471394 0) p2471394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h59 h64 h115 h116 h117 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u115 Z2525 115) 117) 121)
  have good : Claims4 f s2471394 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u116 Z2687 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3591,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1471,Z4076,Z1471,Z1471⟩,(R u121 Z2098 121)⟩,⟨⟨(R u71 Z310 71),(R u117 Z2847 117),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3782,Z1004,Z1004⟩,⟨Z1562,Z4165,Z1562,Z1562⟩,Z2237⟩,⟨⟨Z510,(R Z3205 u122 122),Z510,Z510⟩,⟨Z1184,Z3926,Z1184,Z1184⟩,Z1704,Z2335⟩,⟨⟨(R u6 Z647 6),Z3351,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1374 u123 123),Z4000,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1900 u69 69),Z2429⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 (R Z2749 u113 113) 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3635,Z868,Z868⟩,⟨Z1491,Z4094,Z1491,Z1491⟩,(R Z2143 u58 58)⟩,⟨⟨(R u1 Z373 1),(R u116 Z2891 116),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z3859,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1582,Z2259⟩,⟨⟨Z552,Z3253,Z552,Z552⟩,⟨(R u121 Z1251 121),Z3948,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1742,Z2359⟩,⟨⟨Z686,Z3412,Z686,Z686⟩,⟨Z1390,Z4020,Z1390,Z1390⟩,(R u70 Z1946 70),Z2462⟩⟩,⟨⟨⟨Z161,(R u117 Z2782 117),Z161,Z161⟩,⟨Z903,Z3688,Z903,Z903⟩,⟨Z1514,Z4114,Z1514,Z1514⟩,(R Z2169 u122 122)⟩,⟨⟨Z431,(R u59 Z3062 59),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3881,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1619,Z2275⟩,⟨⟨Z575,Z3300,Z575,Z575⟩,⟨(R Z1295 u58 58),Z3964,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u115 Z1789 115),Z2379⟩,⟨⟨(R u71 Z730 71),Z3470,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1412,Z4038,Z1412,Z1412⟩,Z1979,Z2484⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2815,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z952,Z3738,Z952,Z952⟩,⟨Z1534,Z4136,Z1534,Z1534⟩,(R Z2221 u123 123)⟩,⟨⟨Z466,(R u121 Z3150 121),Z466,Z466⟩,⟨(R u71 Z1148 71),Z3909,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨Z613,Z3316,Z613,Z613⟩,⟨Z1322,Z3984,Z1322,Z1322⟩,(R u116 Z1839 116),Z2409⟩,⟨⟨Z772,Z3519,Z772,Z772⟩,⟨(R Z1449 u25 25),Z4056,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2023,(R u116 (R u115 Z2627 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u116 Z2691 116),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3603,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1478,Z4080,Z1478,Z1478⟩,(R u121 Z2106 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2862,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u117 Z1034 117),Z3818,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1566,Z2241⟩,⟨⟨Z519,(R Z3210 u122 122),Z519,Z519⟩,⟨Z1194,Z3934,Z1194,Z1194⟩,Z1715,Z2340⟩,⟨⟨(R u6 Z653 6),Z3373,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,Z4008,Z1378,Z1378⟩,(R u6 Z1918 6),Z2433⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2753,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3651,Z876,Z876⟩,⟨Z1496,Z4100,Z1496,Z1496⟩,Z2148⟩,⟨⟨(R u65 Z399 65),Z2909,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3863,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1586,Z2263⟩,⟨⟨Z556,(R Z3260 u123 123),Z556,Z556⟩,⟨(R u121 Z1258 121),Z3952,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1746,Z2363⟩,⟨⟨(R u7 Z695 7),Z3424,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1394,Z4024,Z1394,Z1394⟩,(R u70 Z1951 70),Z2468⟩⟩,⟨⟨⟨Z188,(R u117 Z2786 117),Z188,Z188⟩,⟨(R Z924 u51 51),Z3707,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1519,Z4120,Z1519,Z1519⟩,Z2198⟩,⟨⟨Z440,Z3097,Z440,Z440⟩,⟨(R u7 Z1113 7),Z3886,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1625,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z579,Z3304,Z579,Z579⟩,⟨Z1301,Z3972,Z1301,Z1301⟩,Z1812,Z2383⟩,⟨⟨Z745,Z3495,Z745,Z745⟩,⟨Z1416,Z4044,Z1416,Z1416⟩,(R u71 Z1994 71),Z2541⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u117 Z2834 117),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z975 u52 52),Z3756,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1538,Z4140,Z1538,Z1538⟩,Z2225⟩,⟨⟨Z472,(R (R (R Z3180 u58 58) u61 61) u64 64),Z472,Z472⟩,⟨(R u71 Z1155 71),Z3914,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1673 65),Z2320⟩,⟨⟨Z622,Z3320,Z622,Z622⟩,⟨Z1350,Z3988,Z1350,Z1350⟩,Z1854,Z2413⟩,⟨⟨Z781,Z3545,Z781,Z781⟩,⟨(R (R Z1454 u25 25) u61 61),Z4062,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2035,(R u116 (R u115 Z2674 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2728 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3614,Z847,Z847⟩,⟨Z1482,Z4086,Z1482,Z1482⟩,Z2117⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z2880 u52 52) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3827,Z1041,Z1041⟩,Z1571,Z2251⟩,⟨⟨Z526,(R u59 Z3230 59),Z526,Z526⟩,⟨Z1207,Z3940,Z1207,Z1207⟩,Z1722,Z2345⟩,⟨⟨(R u70 Z668 70),Z3380,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4012,Z1382,Z1382⟩,(R u6 Z1924 6),Z2444⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2767,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3656,Z886,Z886⟩,⟨Z1505,Z4104,Z1505,Z1505⟩,Z2156⟩,⟨⟨(R u65 Z408 65),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),Z3873,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1608,Z2267⟩,⟨⟨Z560,Z3292,Z560,Z560⟩,⟨Z1269,Z3956,Z1269,Z1269⟩,Z1774,Z2368⟩,⟨⟨(R u71 Z714 71),Z3434,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1404,Z4030,Z1404,Z1404⟩,(R u7 Z1965 7),Z2473⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2791,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u115 Z931 115),Z3713,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1525,Z4124,Z1525,Z1525⟩,Z2205⟩,⟨⟨Z450,(R u121 (R u117 Z3136 117) 121),Z450,Z450⟩,⟨(R u7 Z1126 7),Z3900,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1629,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z590,Z3308,Z590,Z590⟩,⟨Z1309,Z3976,Z1309,Z1309⟩,(R Z1823 u52 52),Z2388⟩,⟨⟨Z752,Z3505,Z752,Z752⟩,⟨Z1420,Z4048,Z1420,Z1420⟩,(R u71 Z2002 71),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u115 Z2838 115),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u116 Z984 116),Z3760,(R u116 Z984 116),(R u116 Z984 116)⟩,⟨Z1543,Z4146,Z1543,Z1543⟩,Z2229⟩,⟨⟨Z478,(R (R Z3184 u58 58) u64 64),Z478,Z478⟩,⟨Z1167,Z3918,Z1167,Z1167⟩,(R u65 Z1684 65),Z2327⟩,⟨⟨(R Z630 u69 69),Z3327,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1356,Z3992,Z1356,Z1356⟩,Z1880,Z2418⟩,⟨⟨Z789,Z3566,Z789,Z789⟩,⟨Z1458,Z4066,Z1458,Z1458⟩,Z2054,(R u116 (R u115 Z2678 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u117 Z2736 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3618,Z856,Z856⟩,⟨Z1486,Z4090,Z1486,Z1486⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z2884 u52 52) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3831,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1576,Z2255⟩,⟨⟨Z542,Z3241,Z542,Z542⟩,⟨Z1214,Z3944,Z1214,Z1214⟩,Z1730,Z2354⟩,⟨⟨(R u70 Z676 70),Z3386,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1386,Z4016,Z1386,Z1386⟩,(R u70 Z1938 70),(R Z2458 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2776 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3663,Z896,Z896⟩,⟨Z1510,Z4110,Z1510,Z1510⟩,Z2165⟩,⟨⟨Z417,(R u59 (R u57 Z3011 57) 59),Z417,Z417⟩,⟨(R u70 Z1095 70),Z3877,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1612 u64 64),Z2271⟩,⟨⟨Z565,Z3296,Z565,Z565⟩,⟨(R (R Z1291 u25 25) u58 58),Z3960,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u115 Z1780 115),Z2374⟩,⟨⟨(R u71 Z723 71),Z3441,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,Z4034,Z1408,Z1408⟩,(R u7 Z1974 7),Z2480⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2797,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u115 Z939 115),Z3721,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1530,Z4130,Z1530,Z1530⟩,Z2214⟩,⟨⟨Z457,(R u121 Z3143 121),Z457,Z457⟩,⟨(R u71 Z1139 71),Z3905,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1637,Z2306⟩,⟨⟨(R Z602 u5 5),Z3312,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1318 u122 122),Z3980,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u116 Z1828 116),Z2394⟩,⟨⟨Z761,Z3512,Z761,Z761⟩,⟨Z1425,Z4052,Z1425,Z1425⟩,Z2011,(R u116 Z2583 116)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u117 (R u115 Z2843 115) 117),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u116 Z992 116),Z3764,(R u116 Z992 116),(R u116 Z992 116)⟩,⟨Z1550,Z4152,Z1550,Z1550⟩,Z2233⟩,⟨⟨Z503,Z3198,Z503,Z503⟩,⟨Z1174,Z3922,Z1174,Z1174⟩,Z1696,Z2331⟩,⟨⟨(R u6 Z638 6),Z3335,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1370 u123 123),Z3996,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1889,Z2422⟩,⟨⟨(R u1 Z795 1),Z3572,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1465,Z4070,Z1465,Z1465⟩,Z2062,(R u116 (R u115 Z2682 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u116 Z2688 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3593,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1475,Z4077,Z1475,Z1475⟩,(R u121 Z2100 121)⟩,⟨⟨(R u71 Z311 71),(R u115 Z2849 115),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1005,Z3783,Z1005,Z1005⟩,⟨Z1563,Z4166,Z1563,Z1563⟩,Z2238⟩,⟨⟨Z512,(R Z3206 u122 122),Z512,Z512⟩,⟨Z1186,Z3931,Z1186,Z1186⟩,Z1705,Z2336⟩,⟨⟨(R u6 Z648 6),Z3352,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4001,Z1375,Z1375⟩,Z1905,Z2430⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2750 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z870,Z3641,Z870,Z870⟩,⟨Z1492,Z4095,Z1492,Z1492⟩,Z2144⟩,⟨⟨(R u1 Z379 1),(R u116 Z2892 116),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3860,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1583,Z2260⟩,⟨⟨Z553,Z3257,Z553,Z553⟩,⟨(R u121 Z1252 121),Z3949,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1743,Z2360⟩,⟨⟨(R u7 Z688 7),Z3415,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,Z4021,Z1391,Z1391⟩,(R u70 Z1947 70),Z2464⟩⟩,⟨⟨⟨Z162,(R u117 Z2783 117),Z162,Z162⟩,⟨Z919,Z3689,Z919,Z919⟩,⟨Z1516,Z4115,Z1516,Z1516⟩,Z2170⟩,⟨⟨Z433,(R (R (R Z3078 u52 52) u58 58) u64 64),Z433,Z433⟩,⟨(R u70 Z1103 70),Z3882,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1620,Z2276⟩,⟨⟨Z576,Z3301,Z576,Z576⟩,⟨Z1296,Z3965,Z1296,Z1296⟩,Z1794,Z2380⟩,⟨⟨(R u71 Z732 71),Z3472,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1413,Z4039,Z1413,Z1413⟩,(R u71 Z1988 71),Z2485⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z2829 u51 51) u53 53),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z962,Z3739,Z962,Z962⟩,⟨Z1535,Z4137,Z1535,Z1535⟩,(R Z2222 u123 123)⟩,⟨⟨Z468,Z3158,Z468,Z468⟩,⟨(R u71 Z1150 71),Z3910,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1647 1),Z2313⟩,⟨⟨Z616,Z3317,Z616,Z616⟩,⟨Z1339,Z3985,Z1339,Z1339⟩,(R u116 Z1841 116),Z2410⟩,⟨⟨Z775,Z3522,Z775,Z775⟩,⟨(R (R Z1450 u25 25) u61 61),Z4059,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2025,(R u116 (R u115 Z2630 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u116 Z2692 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z3609,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1479,Z4081,Z1479,Z1479⟩,(R u121 Z2107 121)⟩,⟨⟨Z315,Z2863,Z315,Z315⟩,⟨Z1035,Z3820,Z1035,Z1035⟩,Z1567,Z2242⟩,⟨⟨Z521,Z3211,Z521,Z521⟩,⟨Z1198,Z3936,Z1198,Z1198⟩,Z1716,Z2341⟩,⟨⟨(R u70 Z661 70),Z3375,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4009,Z1379,Z1379⟩,(R u6 Z1920 6),Z2434⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2764,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z878,Z3652,Z878,Z878⟩,⟨Z1497,Z4101,Z1497,Z1497⟩,Z2150⟩,⟨⟨(R u65 Z402 65),(R u121 Z2940 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),Z3864,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1587,Z2264⟩,⟨⟨Z557,(R Z3262 u123 123),Z557,Z557⟩,⟨(R u121 Z1260 121),Z3953,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1769 u51 51),Z2365⟩,⟨⟨(R u7 Z697 7),Z3425,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1395,Z4025,Z1395,Z1395⟩,Z1952,Z2469⟩⟩,⟨⟨⟨Z189,(R u117 Z2787 117),Z189,Z189⟩,⟨Z926,Z3708,Z926,Z926⟩,⟨Z1520,Z4121,Z1520,Z1520⟩,Z2200⟩,⟨⟨Z442,(R u116 Z3098 116),Z442,Z442⟩,⟨(R u7 Z1116 7),Z3896,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1626,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z580,Z3305,Z580,Z580⟩,⟨Z1303,Z3973,Z1303,Z1303⟩,Z1814,Z2384⟩,⟨⟨Z746,Z3498,Z746,Z746⟩,⟨Z1417,Z4045,Z1417,Z1417⟩,(R u71 Z1997 71),Z2560⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u117 Z2835 117),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z976 u52 52),Z3757,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1539,Z4143,Z1539,Z1539⟩,Z2226⟩,⟨⟨Z473,(R (R (R Z3181 u58 58) u61 61) u64 64),Z473,Z473⟩,⟨(R u71 Z1156 71),Z3915,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1675 65),Z2323⟩,⟨⟨Z625,Z3321,Z625,Z625⟩,⟨Z1351,Z3989,Z1351,Z1351⟩,(R (R Z1875 u5 5) u53 53),Z2414⟩,⟨⟨Z784,Z3546,Z784,Z784⟩,⟨Z1455,Z4063,Z1455,Z1455⟩,Z2042,(R u116 (R u115 Z2675 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2729 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3615,Z849,Z849⟩,⟨Z1483,Z4087,Z1483,Z1483⟩,Z2128⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z2881 u52 52) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1043 117),Z3828,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1572,Z2252⟩,⟨⟨Z527,Z3231,Z527,Z527⟩,⟨Z1210,Z3941,Z1210,Z1210⟩,Z1724,Z2346⟩,⟨⟨(R u70 Z670 70),Z3382,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4013,Z1383,Z1383⟩,(R u6 Z1925 6),Z2448⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2768,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3658,Z889,Z889⟩,⟨Z1506,Z4105,Z1506,Z1506⟩,Z2158⟩,⟨⟨(R u65 Z409 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),Z3874,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1609 u64 64),Z2268⟩,⟨⟨Z561,Z3293,Z561,Z561⟩,⟨Z1281,Z3957,Z1281,Z1281⟩,(R u115 Z1775 115),Z2369⟩,⟨⟨(R u71 Z717 71),Z3436,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1405,Z4031,Z1405,Z1405⟩,(R u7 Z1967 7),Z2477⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2793,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z933 115),Z3715,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1526,Z4125,Z1526,Z1526⟩,Z2207⟩,⟨⟨Z451,(R u121 Z3137 121),Z451,Z451⟩,⟨(R u7 Z1127 7),Z3901,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1634,Z2303⟩,⟨⟨Z596,Z3309,Z596,Z596⟩,⟨Z1312,Z3977,Z1312,Z1312⟩,(R Z1824 u52 52),Z2390⟩,⟨⟨Z755,Z3508,Z755,Z755⟩,⟨Z1421,Z4049,Z1421,Z1421⟩,(R u71 Z2003 71),(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u115 Z2839 115),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u116 Z986 116),Z3761,(R u116 Z986 116),(R u116 Z986 116)⟩,⟨Z1544,Z4149,Z1544,Z1544⟩,Z2230⟩,⟨⟨Z484,Z3187,Z484,Z484⟩,⟨Z1168,Z3919,Z1168,Z1168⟩,(R Z1687 u113 113),Z2328⟩,⟨⟨(R Z631 u69 69),Z3328,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1360,Z3993,Z1360,Z1360⟩,(R u117 Z1881 117),Z2419⟩,⟨⟨Z790,Z3568,Z790,Z790⟩,⟨Z1459,Z4067,Z1459,Z1459⟩,Z2059,(R u116 (R u115 Z2679 115) 116)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u117 Z2742 117),Z35,Z35⟩,⟨Z858,Z3619,Z858,Z858⟩,⟨Z1487,Z4091,Z1487,Z1487⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2885 u52 52) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3832,Z1057,Z1057⟩,Z1578,Z2256⟩,⟨⟨Z544,Z3245,Z544,Z544⟩,⟨Z1215,Z3945,Z1215,Z1215⟩,Z1733,Z2356⟩,⟨⟨(R u70 Z677 70),Z3388,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,Z4017,Z1387,Z1387⟩,(R u70 Z1940 70),(R Z2459 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2778 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3666,Z897,Z897⟩,⟨Z1511,Z4111,Z1511,Z1511⟩,(R Z2166 u122 122)⟩,⟨⟨Z421,(R u59 (R u57 Z3012 57) 59),Z421,Z421⟩,⟨(R u70 Z1097 70),Z3878,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1613 u64 64),Z2272⟩,⟨⟨Z566,Z3297,Z566,Z566⟩,⟨(R (R Z1292 u25 25) u58 58),Z3961,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1783,Z2376⟩,⟨⟨(R u71 Z726 71),Z3445,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4035,Z1409,Z1409⟩,(R u7 Z1976 7),Z2481⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2805,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u115 Z942 115),Z3733,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1531,Z4131,Z1531,Z1531⟩,(R Z2217 u123 123)⟩,⟨⟨Z459,(R u121 Z3144 121),Z459,Z459⟩,⟨(R u71 Z1142 71),Z3906,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1638,Z2307⟩,⟨⟨Z609,Z3313,Z609,Z609⟩,⟨(R Z1319 u122 122),Z3981,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u116 Z1833 116),Z2395⟩,⟨⟨Z763,Z3514,Z763,Z763⟩,⟨Z1426,Z4053,Z1426,Z1426⟩,Z2016,Z2586⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u117 (R u115 Z2844 115) 117),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u116 Z993 116),Z3776,(R u116 Z993 116),(R u116 Z993 116)⟩,⟨Z1559,Z4162,Z1559,Z1559⟩,Z2234⟩,⟨⟨Z504,Z3199,Z504,Z504⟩,⟨Z1176,Z3923,Z1176,Z1176⟩,Z1698,Z2332⟩,⟨⟨(R u6 Z641 6),Z3337,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1371 u123 123),Z3997,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u117 Z1890 117),Z2424⟩,⟨⟨(R u1 Z798 1),Z3574,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1466,Z4073,Z1466,Z1466⟩,Z2063,(R u116 (R u115 Z2683 115) 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u116 Z2689 116),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3596,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1476,Z4078,Z1476,Z1476⟩,(R u121 Z2102 121)⟩,⟨⟨(R u71 Z312 71),(R u115 Z2850 115),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3816,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1564,Z4167,Z1564,Z1564⟩,Z2239⟩,⟨⟨Z513,(R Z3207 u122 122),Z513,Z513⟩,⟨Z1187,Z3932,Z1187,Z1187⟩,Z1707,Z2337⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1376,Z4002,Z1376,Z1376⟩,(R u6 Z1909 6),Z2431⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 (R Z2751 u113 113) 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z873,Z3644,Z873,Z873⟩,⟨Z1493,Z4098,Z1493,Z1493⟩,Z2145⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u116 Z2896 116),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1071 6),Z3861,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1584,Z2261⟩,⟨⟨Z554,(R Z3258 u123 123),Z554,Z554⟩,⟨(R u121 Z1255 121),Z3950,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1744,Z2361⟩,⟨⟨(R u7 Z691 7),Z3417,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1392,Z4022,Z1392,Z1392⟩,(R u70 Z1949 70),Z2465⟩⟩,⟨⟨⟨Z163,(R u117 Z2784 117),Z163,Z163⟩,⟨(R Z921 u51 51),Z3690,(R Z921 u51 51),(R Z921 u51 51)⟩,⟨Z1517,Z4116,Z1517,Z1517⟩,(R Z2192 u41 41)⟩,⟨⟨Z434,(R u116 Z3095 116),Z434,Z434⟩,⟨Z1105,Z3883,Z1105,Z1105⟩,Z1623,Z2280⟩,⟨⟨Z577,Z3302,Z577,Z577⟩,⟨Z1298,Z3966,Z1298,Z1298⟩,Z1799,Z2381⟩,⟨⟨Z735,Z3479,Z735,Z735⟩,⟨Z1414,Z4040,Z1414,Z1414⟩,(R u71 Z1991 71),Z2486⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2832 u51 51) u53 53),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z3741,Z963,Z963⟩,⟨Z1536,Z4138,Z1536,Z1536⟩,Z2223⟩,⟨⟨Z469,Z3178,Z469,Z469⟩,⟨(R u71 Z1152 71),Z3911,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1653 1),Z2315⟩,⟨⟨Z618,Z3318,Z618,Z618⟩,⟨(R Z1343 u25 25),Z3986,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1847,Z2411⟩,⟨⟨Z777,Z3524,Z777,Z777⟩,⟨(R (R Z1451 u25 25) u61 61),Z4060,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2028,(R u115 Z2639 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u116 Z2693 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z840 u113 113),Z3611,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1480,Z4082,Z1480,Z1480⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2869,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1037 117),Z3823,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1569,Z2243⟩,⟨⟨Z522,(R u59 Z3228 59),Z522,Z522⟩,⟨Z1200,Z3937,Z1200,Z1200⟩,Z1718,Z2342⟩,⟨⟨(R u70 Z664 70),Z3376,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4010,Z1380,Z1380⟩,(R u6 Z1921 6),Z2435⟩⟩,⟨⟨⟨Z88,Z2765,Z88,Z88⟩,⟨Z880,Z3653,Z880,Z880⟩,⟨Z1499,Z4102,Z1499,Z1499⟩,Z2152⟩,⟨⟨(R u65 Z403 65),(R u121 Z2941 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1077 6),Z3866,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1589,Z2265⟩,⟨⟨Z558,(R Z3263 u123 123),Z558,Z558⟩,⟨(R u121 Z1261 121),Z3954,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1770 u51 51),Z2366⟩,⟨⟨(R u7 Z704 7),Z3427,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1402,Z4028,Z1402,Z1402⟩,Z1958,Z2470⟩⟩,⟨⟨⟨Z190,(R u117 Z2788 117),Z190,Z190⟩,⟨(R u115 Z928 115),Z3710,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1522,Z4122,Z1522,Z1522⟩,Z2201⟩,⟨⟨Z443,(R (R Z3101 u122 122) u123 123),Z443,Z443⟩,⟨(R u7 Z1120 7),Z3897,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1627,(R Z2300 u61 61)⟩,⟨⟨Z584,Z3306,Z584,Z584⟩,⟨Z1306,Z3974,Z1306,Z1306⟩,Z1817,Z2385⟩,⟨⟨Z749,Z3500,Z749,Z749⟩,⟨Z1418,Z4046,Z1418,Z1418⟩,(R u71 Z1999 71),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u117 Z2836 117),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z977 u52 52),Z3758,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1540,Z4144,Z1540,Z1540⟩,Z2227⟩,⟨⟨Z474,(R (R Z3182 u61 61) u64 64),Z474,Z474⟩,⟨Z1158,Z3916,Z1158,Z1158⟩,(R u65 Z1679 65),Z2325⟩,⟨⟨(R Z627 u69 69),Z3323,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1353,Z3990,Z1353,Z1353⟩,(R (R Z1877 u5 5) u53 53),Z2415⟩,⟨⟨Z786,Z3563,Z786,Z786⟩,⟨Z1456,Z4064,Z1456,Z1456⟩,Z2045,(R u116 (R u115 Z2676 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2730 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z850,Z3616,Z850,Z850⟩,⟨Z1484,Z4088,Z1484,Z1484⟩,Z2132⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z2882 u52 52),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1045 117),Z3829,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1573,Z2253⟩,⟨⟨Z528,(R (R Z3235 u61 61) u64 64),Z528,Z528⟩,⟨Z1212,Z3942,Z1212,Z1212⟩,Z1725,Z2348⟩,⟨⟨(R u70 Z673 70),Z3384,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4014,Z1384,Z1384⟩,Z1926,Z2450⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2770,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3660,Z892,Z892⟩,⟨Z1508,Z4106,Z1508,Z1508⟩,Z2161⟩,⟨⟨(R u65 Z411 65),(R u59 (R u57 Z3002 57) 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),Z3875,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1610 u64 64),Z2269⟩,⟨⟨Z562,Z3294,Z562,Z562⟩,⟨Z1283,Z3958,Z1283,Z1283⟩,Z1777,Z2371⟩,⟨⟨(R u71 Z720 71),Z3437,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,Z4032,Z1406,Z1406⟩,(R u7 Z1968 7),Z2478⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2794,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3716,Z935,Z935⟩,⟨Z1528,Z4128,Z1528,Z1528⟩,Z2209⟩,⟨⟨Z453,(R u121 Z3138 121),Z453,Z453⟩,⟨(R u7 Z1129 7),Z3902,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1635,Z2304⟩,⟨⟨Z599,Z3310,Z599,Z599⟩,⟨Z1316,Z3978,Z1316,Z1316⟩,(R Z1825 u52 52),Z2392⟩,⟨⟨Z758,Z3509,Z758,Z758⟩,⟨Z1422,Z4050,Z1422,Z1422⟩,(R u71 Z2004 71),(R u116 Z2579 116)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2840,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u116 Z987 116),Z3762,(R u116 Z987 116),(R u116 Z987 116)⟩,⟨Z1547,Z4150,Z1547,Z1547⟩,Z2231⟩,⟨⟨Z495,Z3188,Z495,Z495⟩,⟨Z1170,Z3920,Z1170,Z1170⟩,Z1693,Z2329⟩,⟨⟨Z633,Z3331,Z633,Z633⟩,⟨Z1362,Z3994,Z1362,Z1362⟩,(R u117 Z1884 117),Z2420⟩,⟨⟨Z791,Z3569,Z791,Z791⟩,⟨Z1460,Z4068,Z1460,Z1460⟩,Z2060,(R u116 (R u115 Z2680 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 (R Z2747 u113 113) 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z860,Z3620,Z860,Z860⟩,⟨Z1488,Z4092,Z1488,Z1488⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z368,(R u116 Z2886 116),Z368,Z368⟩,⟨(R u6 Z1060 6),Z3854,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1579,Z2257⟩,⟨⟨Z550,Z3246,Z550,Z550⟩,⟨(R u121 Z1246 121),Z3946,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1736,Z2357⟩,⟨⟨(R u70 Z679 70),Z3390,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1388,Z4018,Z1388,Z1388⟩,(R u70 Z1941 70),(R Z2460 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u117 Z2780 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3670,Z898,Z898⟩,⟨Z1512,Z4112,Z1512,Z1512⟩,(R Z2167 u122 122)⟩,⟨⟨Z424,(R u59 (R u57 Z3015 57) 59),Z424,Z424⟩,⟨(R u70 Z1099 70),Z3879,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1615,Z2273⟩,⟨⟨Z569,Z3298,Z569,Z569⟩,⟨(R (R Z1293 u25 25) u58 58),Z3962,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u115 Z1784 115),Z2377⟩,⟨⟨(R u71 Z727 71),Z3446,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4036,Z1410,Z1410⟩,(R u7 Z1977 7),Z2482⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2806,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z945,Z3735,Z945,Z945⟩,⟨Z1532,Z4132,Z1532,Z1532⟩,(R Z2219 u123 123)⟩,⟨⟨Z460,(R u121 (R u117 Z3148 117) 121),Z460,Z460⟩,⟨(R u71 Z1144 71),Z3907,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1639,Z2309⟩,⟨⟨Z610,Z3314,Z610,Z610⟩,⟨(R Z1320 u122 122),Z3982,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u116 Z1835 116),Z2396⟩,⟨⟨Z768,Z3515,Z768,Z768⟩,⟨Z1427,Z4054,Z1427,Z1427⟩,Z2019,(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u117 (R u115 Z2845 115) 117),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u116 Z995 116),Z3778,(R u116 Z995 116),(R u116 Z995 116)⟩,⟨Z1560,Z4163,Z1560,Z1560⟩,Z2235⟩,⟨⟨Z506,Z3200,Z506,Z506⟩,⟨Z1178,Z3924,Z1178,Z1178⟩,Z1699,Z2333⟩,⟨⟨(R u6 Z642 6),Z3339,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1372 u123 123),Z3998,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u117 Z1892 117),Z2425⟩,⟨⟨(R u1 Z804 1),Z3575,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1468,Z4074,Z1468,Z1468⟩,(R u121 Z2093 121),(R u116 Z2684 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u116 Z2690 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3602,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1477,Z4079,Z1477,Z1477⟩,(R u121 Z2104 121)⟩,⟨⟨(R u71 Z313 71),Z2859,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3817,Z1032,Z1032⟩,Z1565,Z2240⟩,⟨⟨Z516,(R Z3209 u122 122),Z516,Z516⟩,⟨Z1191,Z3933,Z1191,Z1191⟩,Z1710,Z2339⟩,⟨⟨(R u6 Z651 6),Z3372,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z4007,Z1377,Z1377⟩,(R u6 Z1912 6),Z2432⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u117 (R Z2752 u113 113) 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z875,Z3645,Z875,Z875⟩,⟨Z1494,Z4099,Z1494,Z1494⟩,Z2147⟩,⟨⟨(R u65 Z396 65),(R u116 Z2902 116),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3862,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1585,Z2262⟩,⟨⟨Z555,(R Z3259 u123 123),Z555,Z555⟩,⟨(R u121 Z1257 121),Z3951,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1745,Z2362⟩,⟨⟨(R u7 Z694 7),Z3422,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1393,Z4023,Z1393,Z1393⟩,(R u70 Z1950 70),Z2467⟩⟩,⟨⟨⟨Z187,(R u117 Z2785 117),Z187,Z187⟩,⟨(R Z923 u51 51),Z3696,(R Z923 u51 51),(R Z923 u51 51)⟩,⟨Z1518,Z4119,Z1518,Z1518⟩,Z2197⟩,⟨⟨Z437,(R u116 Z3096 116),Z437,Z437⟩,⟨Z1110,Z3885,Z1110,Z1110⟩,Z1624,Z2285⟩,⟨⟨Z578,Z3303,Z578,Z578⟩,⟨Z1300,Z3971,Z1300,Z1300⟩,Z1810,Z2382⟩,⟨⟨Z739,Z3491,Z739,Z739⟩,⟨Z1415,Z4041,Z1415,Z1415⟩,(R u71 Z1993 71),Z2487⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u117 (R u115 Z2833 115) 117),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u52 52),Z3746,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1537,Z4139,Z1537,Z1537⟩,Z2224⟩,⟨⟨Z471,(R (R (R Z3179 u58 58) u61 61) u64 64),Z471,Z471⟩,⟨(R u71 Z1153 71),Z3912,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1670 65),Z2317⟩,⟨⟨Z619,Z3319,Z619,Z619⟩,⟨Z1349,Z3987,Z1349,Z1349⟩,Z1852,Z2412⟩,⟨⟨Z778,Z3531,Z778,Z778⟩,⟨(R (R Z1453 u25 25) u61 61),Z4061,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2033,(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u116 Z2699 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3613,Z845,Z845⟩,⟨Z1481,Z4083,Z1481,Z1481⟩,Z2112⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2875,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1039 117),Z3825,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1570,Z2250⟩,⟨⟨Z524,(R u59 Z3229 59),Z524,Z524⟩,⟨Z1204,Z3938,Z1204,Z1204⟩,Z1721,Z2343⟩,⟨⟨(R u70 Z667 70),Z3378,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4011,Z1381,Z1381⟩,(R u6 Z1923 6),Z2437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2766,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z3654,Z882,Z882⟩,⟨Z1500,Z4103,Z1500,Z1500⟩,Z2154⟩,⟨⟨(R u65 Z405 65),(R u121 Z2944 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1079,Z3868,Z1079,Z1079⟩,Z1601,Z2266⟩,⟨⟨Z559,Z3291,Z559,Z559⟩,⟨Z1263,Z3955,Z1263,Z1263⟩,(R Z1772 u51 51),Z2367⟩,⟨⟨(R u7 Z706 7),Z3433,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1403,Z4029,Z1403,Z1403⟩,(R u7 Z1962 7),Z2471⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2790,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3712,Z929,Z929⟩,⟨Z1523,Z4123,Z1523,Z1523⟩,Z2203⟩,⟨⟨Z446,(R u121 Z3132 121),Z446,Z446⟩,⟨(R u7 Z1124 7),Z3898,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1628,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z587,Z3307,Z587,Z587⟩,⟨Z1307,Z3975,Z1307,Z1307⟩,(R Z1820 u52 52),Z2386⟩,⟨⟨Z751,Z3501,Z751,Z751⟩,⟨Z1419,Z4047,Z1419,Z1419⟩,(R u71 Z2000 71),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u115 Z2837 115),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u116 Z981 116),Z3759,(R u116 Z981 116),(R u116 Z981 116)⟩,⟨Z1541,Z4145,Z1541,Z1541⟩,Z2228⟩,⟨⟨Z477,(R (R Z3183 u58 58) u61 61),Z477,Z477⟩,⟨Z1163,Z3917,Z1163,Z1163⟩,(R u65 Z1681 65),Z2326⟩,⟨⟨(R Z628 u69 69),Z3324,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1354,Z3991,Z1354,Z1354⟩,Z1879,Z2416⟩,⟨⟨Z787,Z3564,Z787,Z787⟩,⟨Z1457,Z4065,Z1457,Z1457⟩,Z2051,(R u116 (R u115 Z2677 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2735 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3617,Z854,Z854⟩,⟨Z1485,Z4089,Z1485,Z1485⟩,Z2135⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2883 u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1048 117),Z3830,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1575,Z2254⟩,⟨⟨Z540,Z3240,Z540,Z540⟩,⟨Z1213,Z3943,Z1213,Z1213⟩,Z1727,Z2351⟩,⟨⟨(R u70 Z674 70),Z3385,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4015,Z1385,Z1385⟩,(R u70 Z1935 70),(R Z2456 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2771,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3661,Z894,Z894⟩,⟨Z1509,Z4109,Z1509,Z1509⟩,(R Z2164 u122 122)⟩,⟨⟨(R u65 Z412 65),(R u59 (R u57 Z3003 57) 59),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1093 70),Z3876,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1611 u64 64),Z2270⟩,⟨⟨Z563,Z3295,Z563,Z563⟩,⟨Z1286,Z3959,Z1286,Z1286⟩,(R u115 Z1778 115),Z2372⟩,⟨⟨(R u71 Z721 71),Z3439,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1407,Z4033,Z1407,Z1407⟩,(R u7 Z1971 7),Z2479⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2796,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u115 Z937 115),Z3719,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1529,Z4129,Z1529,Z1529⟩,Z2211⟩,⟨⟨Z454,(R u121 (R u117 Z3142 117) 121),Z454,Z454⟩,⟨(R u7 Z1130 7),Z3904,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1636,Z2305⟩,⟨⟨(R Z601 u5 5),Z3311,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1317 u122 122),Z3979,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1826,Z2393⟩,⟨⟨Z760,Z3510,Z760,Z760⟩,⟨Z1423,Z4051,Z1423,Z1423⟩,Z2005,(R u116 Z2580 116)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2841,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u116 Z990 116),Z3763,(R u116 Z990 116),(R u116 Z990 116)⟩,⟨Z1549,Z4151,Z1549,Z1549⟩,Z2232⟩,⟨⟨Z500,Z3192,Z500,Z500⟩,⟨Z1172,Z3921,Z1172,Z1172⟩,Z1695,Z2330⟩,⟨⟨(R u6 Z635 6),Z3333,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1365,Z3995,Z1365,Z1365⟩,(R u117 Z1886 117),Z2421⟩,⟨⟨Z792,Z3570,Z792,Z792⟩,⟨Z1462,Z4069,Z1462,Z1462⟩,Z2061,(R u116 (R u115 Z2681 115) 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 (R Z2748 u113 113) 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z863,Z3632,Z863,Z863⟩,⟨Z1490,Z4093,Z1490,Z1490⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u1 Z370 1),(R u116 Z2890 116),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3858,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1581,Z2258⟩,⟨⟨Z551,Z3247,Z551,Z551⟩,⟨(R u121 Z1249 121),Z3947,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1741,Z2358⟩,⟨⟨Z682,Z3403,Z682,Z682⟩,⟨Z1389,Z4019,Z1389,Z1389⟩,(R u70 Z1944 70),(R Z2461 u64 64)⟩⟩,⟨⟨⟨Z141,(R u117 Z2781 117),Z141,Z141⟩,⟨Z900,Z3674,Z900,Z900⟩,⟨Z1513,Z4113,Z1513,Z1513⟩,(R Z2168 u122 122)⟩,⟨⟨Z425,Z3052,Z425,Z425⟩,⟨(R u70 Z1100 70),Z3880,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1617,Z2274⟩,⟨⟨Z574,Z3299,Z574,Z574⟩,⟨(R (R Z1294 u25 25) u58 58),Z3963,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u115 Z1786 115),Z2378⟩,⟨⟨(R u71 Z729 71),Z3469,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4037,Z1411,Z1411⟩,(R u7 Z1978 7),Z2483⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2814,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3737,Z951,Z951⟩,⟨Z1533,Z4133,Z1533,Z1533⟩,(R Z2220 u123 123)⟩,⟨⟨Z463,(R u121 (R u117 Z3149 117) 121),Z463,Z463⟩,⟨(R u71 Z1146 71),Z3908,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1640,Z2310⟩,⟨⟨Z612,Z3315,Z612,Z612⟩,⟨(R Z1321 u122 122),Z3983,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u116 Z1837 116),Z2408⟩,⟨⟨Z771,Z3517,Z771,Z771⟩,⟨Z1428,Z4055,Z1428,Z1428⟩,Z2022,(R u116 (R u115 Z2626 115) 116)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u117 Z2846 117),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3780,Z998,Z998⟩,⟨Z1561,Z4164,Z1561,Z1561⟩,Z2236⟩,⟨⟨Z507,Z3204,Z507,Z507⟩,⟨Z1181,Z3925,Z1181,Z1181⟩,Z1701,Z2334⟩,⟨⟨(R u6 Z644 6),Z3341,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1373 u123 123),Z3999,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u117 Z1895 117),Z2427⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3589,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1470,Z4075,Z1470,Z1470⟩,(R u121 Z2096 121),(R u116 Z2686 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471394 ok2471394)
