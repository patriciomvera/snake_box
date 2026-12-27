import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2304544 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153061708313116862) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 13422362631) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 122060556427418)) (node (node (lf 385031) (lf 3391779) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 126454038577176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 12986944728738332016672)) (node (node (lf 118209782210711) (lf 3490127) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494582086001678942224) (lf 12885721152) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436448843) (lf 66527500738633)) (node (node (lf 10537361557) (lf 3506557) (lf 10537361557) (lf 10537361557)) (lf 94300641436780481776779288) (lf 1777813) (lf 140203773485263))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 983047) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 15101304989)) (node (node (lf 270353) (lf 3195179) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 128654135607336) (lf 129204361715875) (lf 129204361715875)) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 84628054252200188107210760) (lf 3178845) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3959873587) (lf 139651399532616) (lf 3959873587) (lf 3959873587)) (lf 5436465223) (lf 7449960547)) (node (node (lf 6375596059) (lf 1187973) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 12617969311018801217558) (lf 141303419363505))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 12886089792) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744801) (lf 105784551419033653416149022)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 368677) (lf 983092) (lf 368677) (lf 368677)) (lf 128106595147973) (lf 13134550210374361710628)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 14630748250) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714439) (lf 8389484589)) (node (node (lf 53328528793629) (lf 14362386518) (lf 53328528793629) (lf 53328528793629)) (lf 35738221977629) (lf 66526963769417) (lf 1666398938913718322))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 16107315312) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 140202699579551)) (node (node (lf 47830836387863) (lf 3408193) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 3457393) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 131956831289446) (lf 66524279136309) (lf 66524279136309)) (lf 123709085556937) (lf 69826438324271)) (node (node (lf 123705863938201) (lf 1089660) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 1008925627905540248) (lf 8255135803)))) (node (node (node (node (lf 548871) (lf 141304358904001) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 68725987057755)) (node (node (lf 9961593105864873607174) (lf 3195173) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 10201563160) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 141302345490641)) (node (node (lf 7896026205551422750854) (lf 3162451) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 12885884992) (lf 132503030849705) (lf 132503030849705)) (lf 663629) (lf 66528037642281)) (node (node (lf 12684894365) (lf 3408255) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 1613973) (lf 8855513644349823500462))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 17046683655) (lf 56628540137507) (lf 56628540137507)) (lf 35738356228129) (lf 69825498701915)) (node (node (lf 1319057) (lf 3178801) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 139649252048936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 88520954929289) (lf 3375457) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661834789) (lf 126458199326806) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 61030076801067)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 122060287959238) (lf 1153054011731804368))) (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 14362484822) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 141300197728433) (lf 123710025195679)) (node (node (lf 1220629) (lf 3211577) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 105565330604086) (lf 12684992683) (lf 12684992683)) (lf 128106595147913) (lf 61029942616103)) (node (node (lf 50031738707987) (lf 3457383) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 128657893703776) (lf 105015777091751) (lf 105015777091751)) (lf 53331750412365) (lf 8389533741)) (node (node (lf 35736342732825) (lf 15033475168) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 12691792317210438467608) (lf 8120893496))) (node (node (node (lf 1679505) (lf 3424537) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 1187964) (lf 101716168335497) (lf 101716168335497)) (lf 13624729795) (lf 9371954918371161129118)) (node (node (lf 84022336846697872777953286) (lf 3490115) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 12175328513094859710530) (lf 1908841)) (node (node (lf 2214830107) (lf 3424627) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136297) (lf 131957099724906) (lf 66524279136297) (lf 66524279136297)) (lf 8265082710607389065360) (lf 132507192090855)) (node (node (lf 8264866511433774596240) (lf 10200743943) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956063) (lf 52232909905947) (lf 1720444884832075870)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304291786944) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 819207) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 1302663) (lf 3211559) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 102265856147496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 98530627489893313900199942) (lf 123709890896033)) (node (node (lf 18143619768329) (lf 3408215) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 119860189937736) (lf 132504104607917) (lf 132504104607917)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 8117414157133615939732) (lf 3539327) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 48934106587207) (lf 1974385))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952419553286) (lf 11274616849) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 11806208975238779568160) (lf 69825498701903)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 13422362676) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 7181459523)) (node (node (lf 88520954912905) (lf 3490145) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782356) (lf 14362312790) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14027448523) (lf 15973834922)) (node (node (lf 10671579287) (lf 12214902838) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 122060220711062) (lf 9445818464106941382832))) (node (node (node (lf 110512261243017) (lf 3293455) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 15033573472) (lf 1384489) (lf 1384489)) (lf 9445602264933595545760) (lf 140202833862863)) (node (node (lf 10182728842672787832836) (lf 3440955) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846773498580123812) (lf 123157516910646) (lf 846773498580123812) (lf 846773498580123812)) (lf 128106595131529) (lf 13208337187768711561254)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168982) (lf 139653010145376) (lf 104465954168982) (lf 104465954168982)) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 87045020344130017658339344) (lf 15436128358) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 14564384921) (lf 8389615723))) (node (node (node (lf 1417373) (lf 3244315) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 100065759117336) (lf 128105521160357) (lf 128105521160357)) (lf 11953832472922519257092) (lf 53332690051161)) (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023605) (lf 16107110512) (lf 66524816023605) (lf 66524816023605)) (lf 5839151171) (lf 140203907735783)) (node (node (lf 2617548835) (lf 425991) (lf 2617548835) (lf 2617548835)) (lf 69823216672815) (lf 104576584816600607743361050) (lf 14093884496544365527102)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 15704342535) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751548590) (lf 123709890977949)) (node (node (lf 1695903) (lf 3408169) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 119858042454056) (lf 102815948431523) (lf 102815948431523)) (lf 118210990497987) (lf 8302034753247350751392)) (node (node (lf 31338296188949) (lf 3178841) (lf 31338296188949) (lf 31338296188949)) (node (lf 3691421747) (lf 128656283091016) (lf 3691421747) (lf 3691421747)) (lf 14832738501) (lf 131957033582760)) (node (node (lf 4228128799) (lf 1106053) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665754) (lf 52232641470535) (lf 13577312605488242360368))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 12214255633) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421873) (lf 69825364451407)) (node (node (lf 1812127763) (lf 3506485) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 819252) (lf 3288703013) (lf 3288703013)) (lf 99135164195684672269221896) (lf 57731139264549)) (node (node (lf 7969822190145161576596) (lf 3375461) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 13893198023) (lf 7584178277)) (node (node (lf 14966579351) (lf 12885991488) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 53332287348761) (lf 1007667))) (node (node (node (lf 237585) (lf 3227925) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 15436226662) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1597507) (lf 122610245099679)) (node (node (lf 702645114753925252) (lf 3277119) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 983140) (lf 1515577) (lf 1515577)) (lf 132505178595533) (lf 69826572574799)) (node (node (lf 106113677910169) (lf 16107217008) (lf 106113677910169) (lf 106113677910169)) (lf 105565801250972) (lf 15101272265) (lf 8523833435))) (node (node (node (lf 253969) (lf 3178785) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 117657945423896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13490495683) (lf 53332555800609)) (node (node (lf 118209782161559) (lf 3408201) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 6241361941) (lf 3375485) (lf 6241361941) (lf 6241361941)) (node (lf 35737953443865) (lf 17046683768) (lf 35737953443865) (lf 35737953443865)) (lf 12470404365078690807826) (lf 140203907735727)) (node (node (lf 3422871587) (lf 12482723847) (lf 3422871587) (lf 3422871587)) (lf 106115691405487) (lf 121510733373595) (lf 140203773386943))))) (node (node (node (node (node (lf 286725) (lf 1153061708313116862) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 13422878792) (lf 11476967587) (lf 11476967587)) (lf 140200686117047) (lf 120960977551514)) (node (node (lf 385055) (lf 3424547) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 128653061865496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 141302345490653)) (node (node (lf 6715326495144419672198) (lf 3178833) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494649641645491191824) (lf 126456722931776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5167996997) (lf 66527500738601)) (node (node (lf 12684861595) (lf 3539325) (lf 12684861595) (lf 12684861595)) (lf 106115288719529) (lf 1810629) (lf 140203773485231))) (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 1106040) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 1008927827197264028)) (node (node (lf 401425) (lf 3244331) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 84628054252200188107194376) (lf 3277149) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3691405347) (lf 119861129461846) (lf 3691405347) (lf 3691405347)) (lf 6376005711) (lf 7449960491)) (node (node (lf 4228112407) (lf 10200743941) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 12617996333166656798742) (lf 141303419314385))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 13422362641) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171377) (lf 123710025195735)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 499757) (lf 1015860) (lf 499757) (lf 499757)) (lf 110514274869385) (lf 1892455)) (node (node (lf 50029859676187) (lf 3359079) (lf 50029859676187) (lf 50029859676187)) (node (lf 11437233557518980268054) (lf 139652607492186) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040845519) (lf 8389533797)) (node (node (lf 35736342749209) (lf 14630469637) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311925) (lf 53332287234073) (lf 66527500640313))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 983057) (lf 128104447402149) (lf 128104447402149)) (lf 97322144410151951708749891) (lf 9371954918371161194702)) (node (node (lf 47832447000599) (lf 3440961) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (lf 50032947060803) (lf 127558852591782)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558569) (lf 15436021862) (lf 35737953558569) (lf 35737953558569)) (lf 132505178579145) (lf 69826438291535)) (node (node (lf 123708011454621) (lf 17046683653) (lf 123708011454621) (lf 123708011454621)) (lf 35738356211743) (lf 1794139) (lf 8389369917)))) (node (node (node (node (lf 286739) (lf 141304358772929) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309471) (lf 68725718605901)) (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 139648178307096) (lf 58827831861283) (lf 58827831861283)) (lf 56630151012419) (lf 123710025113761)) (node (node (lf 1253401) (lf 3227987) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 12885917760) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 66527500509225)) (node (node (lf 14832378013) (lf 3441023) (lf 14832378013) (lf 14832378013)) (lf 105565532897448) (lf 120960776175764) (lf 9372026984762365821102))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 17046757502) (lf 56628540203047) (lf 56628540203047)) (lf 35738222010401) (lf 53332690001999)) (node (node (lf 1450129) (lf 3211569) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 12214255668) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 101715631349911) (lf 3408225) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661834773) (lf 128657222615126) (lf 33538661834773) (lf 33538661834773)) (lf 7449731143) (lf 109412288176132714901618730)) (node (node (lf 10805829783) (lf 425989) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 122060287959190) (lf 1153054011731804336))) (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486285992611741450374) (lf 14630469649) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197695649) (lf 123710025162959)) (node (node (lf 29138736029715) (lf 3277113) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 109963377180726) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 3506535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (lf 53331750412361) (lf 8389435469)) (node (node (lf 53328528777241) (lf 819205) (lf 53328528777241) (lf 53328528777241)) (lf 95507501207548606221221916) (lf 12691900403601495359512) (lf 66527433523256))) (node (node (node (lf 1286277) (lf 3490073) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 17046683665) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 9371954918370892693662)) (node (node (lf 84023517438318590189256710) (lf 3539267) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 12483067962) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 1946378261) (lf 3473779) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136281) (lf 15704457322) (lf 66524279136281) (lf 66524279136281)) (lf 8855378520966094717072) (lf 140203907735787)) (node (node (lf 8265006124671624773776) (lf 10201653272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705591) (lf 104576584825608357357961290) (lf 1720444884832075838)))) (node (node (node (node (lf 1204357) (lf 141304291655872) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1106020) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 12839366271999406604316)) (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 105564391079976) (lf 96218878664867) (lf 96218878664867)) (lf 98531217785703672605851654) (lf 123709622460577)) (node (node (lf 31338296188951) (lf 3424599) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607913) (lf 123158724870216) (lf 132504104607913) (lf 132504104607913)) (lf 14832738507) (lf 128108608430249)) (node (node (lf 1302559) (lf 57349) (lf 1302559) (lf 1302559)) (lf 33539064487963) (lf 52232775721031) (lf 7584211049))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 11275477032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806208975238779502624) (lf 69825498701855)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 14362001460) (lf 3288703019) (lf 3288703019)) (lf 57729796874311) (lf 7181459491)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363446580124630417428) (lf 139652339056726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448519) (lf 130857655943338)) (node (node (lf 12819095707) (lf 12482723845) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 1777753) (lf 1153054011328954544))) (node (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 819217) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595480224) (lf 140202833862815)) (node (node (lf 10268876947) (lf 3522875) (lf 10268876947) (lf 10268876947)) (node (lf 1433647) (lf 12214632502) (lf 1433647) (lf 1433647)) (lf 119311039013001) (lf 13208364209916567142438)) (node (node (lf 120407194837147) (lf 3457387) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167352037526) (lf 15435874404) (lf 101167352037526) (lf 101167352037526)) (lf 101553901283135817486237712) (lf 69826572574827)) (node (node (lf 87046200935750735069642768) (lf 15704342533) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105565801365676) (lf 123709622509769) (lf 8389615707))) (node (node (node (lf 1679517) (lf 3277083) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 102264782405656) (lf 128104447385737) (lf 128104447385737)) (lf 11953940561512599404548) (lf 53332690051105)) (node (node (lf 118207768879251) (lf 3211591) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452267) (lf 12483231802) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (node (lf 31339638497305) (lf 16107143280) (lf 31339638497305) (lf 31339638497305)) (lf 5839151123) (lf 132507192058063)) (node (node (lf 2885984291) (lf 1105972) (lf 2885984291) (lf 2885984291)) (lf 69823216672799) (lf 104576584825607806998102042) (lf 141304358887647)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 92370051022980) (lf 15704580202) (lf 92370051022980) (lf 92370051022980)) (lf 9371810785588751548574) (lf 14832853197)) (node (node (lf 1695919) (lf 3457321) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 123156577386536) (lf 129204227498147) (lf 129204227498147)) (lf 127007083520195) (lf 9445746397716005191840)) (node (node (lf 48930482233365) (lf 3359067) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (lf 990906280989769924) (lf 128108541313192)) (node (node (lf 6375612447) (lf 139269) (lf 6375612447) (lf 6375612447)) (lf 94905178115550791936065562) (lf 52232641470487) (lf 141303419363561))) (node (node (node (lf 188423) (lf 3293449) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 12215001142) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 69825364451359)) (node (node (lf 5570224147) (lf 3522869) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 15435874356) (lf 4094042157) (lf 4094042157)) (lf 99135754527523827993837576) (lf 6778806309)) (node (node (lf 7969822186296669536392) (lf 3391845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638441930775) (lf 128657491050586) (lf 34638441930775) (lf 34638441930775)) (lf 14966972619) (lf 8389533803)) (node (node (lf 14966841503) (lf 13422362629) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 66526426882121) (lf 811091))) (node (node (node (lf 368657) (lf 3277077) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 15704342545) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 140202699612367)) (node (node (lf 1237015) (lf 3309887) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 12214796342) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558581) (lf 1015908) (lf 35737953558581) (lf 35737953558581)) (lf 123709085573321) (lf 69826572574767)) (node (node (lf 123705863954585) (lf 983045) (lf 123705863954585) (lf 123705863954585)) (lf 1564735) (lf 15101272217) (lf 8523833403))) (node (node (node (lf 385041) (lf 3211553) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 119856968712216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13758931139) (lf 12986944728738600517712)) (node (node (lf 100615985488019) (lf 3424585) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 117660629778496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314768067) (lf 66528037642341)) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023593) (lf 17046683772) (lf 66524816023593) (lf 66524816023593)) (lf 14832836805) (lf 140203773485287)) (node (node (lf 6644097059) (lf 12483354682) (lf 6644097059) (lf 6644097059)) (lf 106115691405471) (lf 122610245001371) (lf 140754603065566))))) (node (node (node (node (node (lf 155655) (lf 140203706269886) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 122060489179290)) (node (node (lf 647199) (lf 3506467) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 123710025179345)) (node (node (lf 7895918115861830975622) (lf 3211601) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 128655746220096) (lf 132503030849709) (lf 132503030849709)) (lf 630859) (lf 57731139051561)) (node (node (lf 14832345243) (lf 3359103) (lf 14832345243) (lf 14832345243)) (lf 106115288719513) (lf 14832672917) (lf 140203773452495))) (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 1015815) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260921) (lf 1826911)) (node (node (lf 663569) (lf 3260715) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 11275272232) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 84122774184073) (lf 3318163) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538930286643) (lf 123159664394326) (lf 33538930286643) (lf 33538930286643)) (lf 7449747535) (lf 7181459531)) (node (node (lf 6375596055) (lf 10201636888) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 12617996332616565440534) (lf 141303419314353))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 13422960712) (lf 127005875298467) (lf 127005875298467)) (lf 141300197728441) (lf 123710025195727)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 17046683700) (lf 11879686315) (lf 11879686315)) (lf 114912455614601) (lf 61029942616163)) (node (node (lf 50031738724379) (lf 3408231) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579666835849238) (lf 15033204832) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8781650092566125297862) (lf 7584129101)) (node (node (lf 53328528793625) (lf 14630821978) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311901) (lf 66526963769369) (lf 8121024600))) (node (node (node (lf 1286289) (lf 3293463) (lf 1286289) (lf 1286289)) (node (lf 97318121824393) (lf 1187960) (lf 97318121824393) (lf 97318121824393)) (lf 13356277955) (lf 8265145767599913156766)) (node (node (lf 47832446984211) (lf 3522881) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 117660227125306) (lf 7449600047) (lf 7449600047)) (lf 58829174300739) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558553) (lf 15436054630) (lf 35737953558553) (lf 35737953558553)) (lf 132506252353741) (lf 69826438291503)) (node (node (lf 123708011454617) (lf 17046741118) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956087) (lf 52233044189267) (lf 1711436586065559612)))) (node (node (node (node (lf 548883) (lf 141303419248833) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 15033171975) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866551) (lf 68725718605853)) (node (node (lf 1433745) (lf 3309861) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 11274715176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 141302345490593)) (node (node (lf 18143619768341) (lf 3277139) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 139650862661696) (lf 106114751766697) (lf 106114751766697)) (lf 761933) (lf 108807456308923179341512744)) (node (node (lf 12684861589) (lf 3473791) (lf 12684861589) (lf 12684861589)) (lf 105565532897432) (lf 1761367) (lf 9372026984762097385646))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 10200743953) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96716463925156082222497824) (lf 69825498701911)) (node (node (lf 1712273) (lf 3244337) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 12482723892) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8486430125394151096454) (lf 6913024067)) (node (node (lf 119307817394327) (lf 3440993) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538930286629) (lf 131955757547606) (lf 33538930286629) (lf 33538930286629)) (lf 7449862223) (lf 131407411765419)) (node (node (lf 12819112095) (lf 1089588) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 118761685827734) (lf 1085498367650955440))) (node (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707362447494) (lf 14630920282) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7121298999747529801888) (lf 140202833862871)) (node (node (lf 29139004465171) (lf 3359035) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685025453) (lf 117659958689846) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 13208364209916567371846)) (node (node (lf 10404368998033204142098) (lf 3539303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642742935) (lf 15033368672) (lf 105015642742935) (lf 105015642742935)) (lf 53331750395977) (lf 8389435437)) (node (node (lf 53330676293661) (lf 1089636) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 15101272279) (lf 66527433523256))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 92369177608216) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 9371950412022486253726)) (node (node (lf 84023517546408279781031942) (lf 3227973) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 4093878299) (lf 3506547) (lf 4093878299) (lf 4093878299)) (node (lf 35737953542185) (lf 15704490090) (lf 35737953542185) (lf 35737953542185)) (lf 8855446076609906966672) (lf 132507192090831)) (node (node (lf 8265006124671624741008) (lf 11274616839) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216705583) (lf 104576584825608357357961242) (lf 1720444884831944766)))) (node (node (node (node (lf 1335429) (lf 141303352131776) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 15101305051)) (node (node (lf 1695879) (lf 3326247) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 109962437656616) (lf 102816082665643) (lf 102816082665643)) (lf 98531217821732469624815622) (lf 141302345441441)) (node (node (lf 48930482233367) (lf 3473751) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084346957107568115856) (lf 13422592072) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432133) (lf 132506789159081)) (node (node (lf 2214846491) (lf 1105925) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 52232775720983) (lf 62129856913489))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 426001) (lf 96218610196643) (lf 96218610196643)) (lf 11806208975238511067168) (lf 52232909938767)) (node (node (lf 3422724115) (lf 3424565) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 14630469684) (lf 3020251173) (lf 3020251173)) (lf 57730333745161) (lf 106993846205060452603936802)) (node (node (lf 6789122479188201341064) (lf 3309923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 123159932829786) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 15772237994)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 53332287348809) (lf 1007715))) (node (node (node (lf 7379382255801213173892) (lf 3178773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 1187940) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933327044768) (lf 122610245099727)) (node (node (lf 10537312403) (lf 3178813) (lf 10537312403) (lf 10537312403)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769540) (lf 13208364209366475784230)) (node (node (lf 102814874558611) (lf 3506539) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 15704342628) (lf 855785096552431766) (lf 855785096552431766)) (lf 101553901350691461298487312) (lf 69826572574823)) (node (node (lf 88521357631641) (lf 15704563818) (lf 88521357631641) (lf 88521357631641)) (lf 105565801365660) (lf 123709622509721) (lf 8389615675))) (node (node (node (lf 1679533) (lf 3490077) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 105563317338136) (lf 101716705222793) (lf 101716705222793)) (lf 11953940561512800755716) (lf 53332690018337)) (node (node (lf 100615985504407) (lf 3227975) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226791) (lf 12483264570) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119913) (lf 139654083887216) (lf 66524279119913) (lf 66524279119913)) (lf 6107586627) (lf 132507192058031)) (node (node (lf 6644080675) (lf 12214255623) (lf 6644080675) (lf 6644080675)) (lf 96111964126363120197550110) (lf 122610379350219) (lf 141304358887615)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 16107044871) (lf 94569074278532) (lf 94569074278532)) (lf 9371810785588751483038) (lf 14832853149)) (node (node (lf 927837191354318982) (lf 3522857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 11275108392) (lf 129205167038635) (lf 129205167038635)) (lf 118211393167559) (lf 9445746397716005126304)) (node (node (lf 48932092846101) (lf 3391835) (lf 48932092846101) (lf 48932092846101)) (node (lf 3557187619) (lf 13422755912) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 131957033337000)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 12617996333166656897094) (lf 132507192074449))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 12482723857) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744825) (lf 69825364418639)) (node (node (lf 3422773267) (lf 3359031) (lf 3422773267) (lf 3422773267)) (node (lf 401453) (lf 15704342580) (lf 401453) (lf 401453)) (lf 99135754527527676485877768) (lf 7047258149)) (node (node (lf 7969822190145161576584) (lf 3424613) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772698647) (lf 131956025983066) (lf 31339772698647) (lf 31339772698647)) (lf 16040714443) (lf 8389484645)) (node (node (lf 8191210140627843104918) (lf 13422862408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 48934106505241) (lf 811059))) (node (node (node (lf 630801) (lf 3162391) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 15704662122) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5570601027) (lf 140202699612319)) (node (node (lf 47830433718291) (lf 3350935) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243499) (lf 12214829110) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769480) (lf 130857454854342)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 17046683748) (lf 31339772813353) (lf 31339772813353)) (lf 132505178595529) (lf 69826438324327)) (node (node (lf 123708011454623) (lf 1089656) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 14564270233) (lf 8255266907))) (node (node (node (lf 647185) (lf 3277089) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758963909) (lf 12986944728738600517664)) (node (node (lf 118208171532435) (lf 3457353) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (lf 981897982156300482) (lf 62129454227529)) (node (node (lf 85837127663781805736280084) (lf 3416479) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023577) (lf 1810649) (lf 131407411994831)) (node (node (lf 6644129827) (lf 12885426183) (lf 6644129827) (lf 6644129827)) (lf 140200686117051) (lf 122060556427466) (lf 140754603065534))))) (node (node (node (node (node (lf 286727) (lf 141304358904033) (lf 286727) (lf 286727)) (node (lf 93469629776035) (lf 14362402902) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117023) (lf 1810525)) (node (node (lf 647215) (lf 3178789) (lf 647215) (lf 647215)) (node (lf 58827026554915) (lf 10201530392) (lf 58827026554915) (lf 58827026554915)) (lf 56630151028807) (lf 141302345490649)) (node (node (lf 7896026205551489900678) (lf 3342673) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783081) (lf 131954281152576) (lf 106114751783081) (lf 106114751783081)) (lf 5436448837) (lf 66528037642313)) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 1810581) (lf 140203773452463))) (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 1106044) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 53332690034775)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 11275305000) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3342687) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579237) (lf 14362116182) (lf 31339638579237) (lf 31339638579237)) (lf 7449731147) (lf 7181459499)) (node (node (lf 6375858207) (lf 11274616837) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 122609976533143) (lf 141303419117745))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 14362001425) (lf 127005875364007) (lf 127005875364007)) (lf 106115557105825) (lf 140202833862875)) (node (node (lf 84672462880915) (lf 3178809) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 128107668906183) (lf 61029942616135)) (node (node (lf 50031738740763) (lf 3424615) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579116744491030) (lf 126458870415456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1712209) (lf 8389533773)) (node (node (lf 53330676293663) (lf 15033171973) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810925) (lf 66526426767385) (lf 8121024568))) (node (node (node (lf 1417361) (lf 3408153) (lf 1417361) (lf 1417361)) (node (lf 128104984289447) (lf 1015825) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 9371954918371161194654)) (node (node (lf 47832447049751) (lf 3547567) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 12175256455500821782594) (lf 130857387475110)) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 139653412798566) (lf 66524816023607) (lf 66524816023607)) (lf 132506252353737) (lf 110620845065368920025317422)) (node (node (lf 7084274890716363292816) (lf 139271) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956079) (lf 51133398278171) (lf 2089087)))) (node (node (node (node (lf 548899) (lf 141304291786976) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 15033491552) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 68725987057741)) (node (node (lf 1695889) (lf 3162407) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 100066832859176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687948871) (lf 141302345474257)) (node (node (lf 31337759301653) (lf 3359063) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030833321) (lf 117661166649416) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 132506789404873)) (node (node (lf 14832607389) (lf 3506559) (lf 14832607389) (lf 14832607389)) (lf 105565532782744) (lf 52232775721043) (lf 9372022478413690945710))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 10201735192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568176) (lf 53332690001951)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 12885426228) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8486466157489704943750) (lf 6913024035)) (node (node (lf 119307280507017) (lf 3473761) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782372) (lf 14362280022) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 100949364644900102929465414) (lf 15973834954)) (node (node (lf 14966595743) (lf 12214255621) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 999917878962077846) (lf 1153054011731607728))) (node (node (node (lf 79791760605864921497911300) (lf 3260687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 15033171985) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602264933595545776) (lf 123710025162911)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 119858981978166) (lf 12684992677) (lf 12684992677)) (lf 128107668906181) (lf 13208364209916567371814)) (node (node (lf 87421711769747) (lf 3211625) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954168998) (lf 15033401440) (lf 104465954168998) (lf 104465954168998)) (lf 62128917192777) (lf 13429734147099646853164)) (node (node (lf 53330676293657) (lf 15435874309) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 14564384969) (lf 8523849851))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 101716168319113) (lf 10200973336) (lf 101716168319113) (lf 101716168319113)) (lf 55530236715075) (lf 1843297)) (node (node (lf 87421443301523) (lf 3293509) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (node (lf 35737953542169) (lf 139653681234026) (lf 35737953542169) (lf 35737953542169)) (lf 6107619411) (lf 132507192090799)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 104576584825608357357895706) (lf 1720444884026638398)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7084410014100092207262) (lf 123709890977997)) (node (node (lf 1433759) (lf 3375401) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 117659019165736) (lf 129204361732267) (lf 129204361732267)) (lf 113812943986883) (lf 9445746397716005191888)) (node (node (lf 48932092846103) (lf 3490135) (lf 48932092846103) (lf 48932092846103)) (node (lf 8855301943827497320592) (lf 126457259802696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832771277) (lf 131957033582792)) (node (node (lf 2214846487) (lf 1089543) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665770) (lf 48934106488855) (lf 7584161841))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 1187892) (lf 100616656707747) (lf 100616656707747)) (lf 11806208974138999439392) (lf 69825364451415)) (node (node (lf 5570207763) (lf 3473717) (lf 5570207763) (lf 5570207763)) (node (lf 368683) (lf 15033172020) (lf 368683) (lf 368683)) (lf 99135754527527676485877828) (lf 7047258211)) (node (node (lf 7969714099905612644488) (lf 3342691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 14630551642) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040730831) (lf 130857655943338)) (node (node (lf 12819095703) (lf 12885426181) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 66526963769431) (lf 1007699))) (node (node (node (lf 7379454313395251101828) (lf 3195157) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 15435874321) (lf 57727649128485) (lf 57727649128485)) (lf 9445602263833815416992) (lf 140202699612375)) (node (node (lf 10537345173) (lf 3277117) (lf 10537345173) (lf 10537345173)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 16107044964) (lf 104465886920854) (lf 104465886920854)) (lf 114912858317001) (lf 62129856897103)) (node (node (lf 123705863954589) (lf 16107044869) (lf 123705863954589) (lf 123705863954589)) (lf 103916332482716) (lf 119311441666201) (lf 8523833451))) (node (node (node (lf 918828892453732484) (lf 3522845) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 109961363914776) (lf 128105521225897) (lf 128105521225897)) (lf 112713432342723) (lf 53332555800657)) (node (node (lf 118208171548823) (lf 3375433) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 66527500755017)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 1015928) (lf 66524279119897) (lf 66524279119897)) (lf 6107586579) (lf 140203907735759)) (node (node (lf 2886000675) (lf 12214919222) (lf 2886000675) (lf 2886000675)) (lf 106115691405495) (lf 122610379350171) (lf 141304358756543)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 94569275629700) (lf 16107233392) (lf 94569275629700) (lf 94569275629700)) (lf 9371810785588483047582) (lf 15101305037)) (node (node (lf 139273) (lf 3162411) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 126455112319016) (lf 102816082649251) (lf 102816082649251)) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 84628054252196339615170568) (lf 3490139) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3557187603) (lf 13422788680) (lf 3557187603) (lf 3557187603)) (lf 5436465227) (lf 1925227)) (node (node (lf 4228112411) (lf 1089553) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 12617996333166656897046) (lf 141303419363537))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 12885426193) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744817) (lf 69825364418591)) (node (node (lf 5570256915) (lf 3408183) (lf 5570256915) (lf 5570256915)) (node (lf 4094009381) (lf 16107044916) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 6778560549)) (node (node (lf 7969822190145161560200) (lf 3457381) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835947558) (lf 14630715482) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972615) (lf 8389484621)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 66526426882073) (lf 679987))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 16107044881) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5570617411) (lf 140202699579599)) (node (node (lf 30238650343447) (lf 3375425) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 139650191573046) (lf 7449468971) (lf 7449468971)) (lf 8560262142083443753096) (lf 130857454854310)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 128658296356966) (lf 31339772813337) (lf 31339772813337)) (lf 132506252353743) (lf 69826438324303)) (node (node (lf 106113677893785) (lf 1015813) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244527) (lf 123709622395033) (lf 8255266875))) (node (node (node (lf 253959) (lf 3359011) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 10201366552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 918844288368394372) (lf 12986944728738600452128)) (node (node (lf 118209782145171) (lf 3342667) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446953) (lf 123158187999296) (lf 62126769446953) (lf 62126769446953)) (lf 1053955576194228418) (lf 62129454227497)) (node (node (lf 10805813403) (lf 3441021) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 1777861) (lf 131407411994799)) (node (node (lf 87650737709102135901454371) (lf 12886007872) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691372719) (lf 999920078253801626) (lf 140754602934462))))))
set_option maxRecDepth 524288 in
private def p2304544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32f63fc87ae903725dc40d4bc39786022215fc2bf057210da65dc3190681139e395850509cd31263eb875d189132e60678330996f0ec42184cb586e20c6c1d8832e996708fc1ab483d907a018a658c0ad01561eca653ca5d194e29a240cc3610f91205e40c8816995f16cc3e24cad89121672655c40308a932a61e187e4994f1cf452a495d81121d9c428892512b90f5605f814c87a70f5403883d2994b1a8c3528b630ed22daa4c2c7cf0fca25e441989851765328e1c18ca1847e0a0264fc775193b090c36f4c9b87060d3a637c4a918dd32663ba87b0992f1014401c779100532563bb855d0f61324e20187fe9923079409e4c8f8bbe1a7a646c49f0db9322e2e885ac99131dc43d44c878e1e1b7a642c5bb0f89320e2dd87c899031f643f64c7f8b821f2263ec3590f9131ee1b887c898f316dc3e24c778b6e1f2263ac49d0b5931ce11b835291fb258c47e4c718dee1f12637c7730db931b637487c698d71bdc3e34c698b661f22633c70b0f95314e62989d298cb1bb43e34c4987ca1faa61dc2210dbd30b638487c698532fec4bc4bff87ca1fb25fecbed0b39244e4b98912921f261c48748d981120fd4427895b11b126ae24486cc800300044ed89ab124f0ddc3e448d590ba25d443c45238a462352429c92710530224414885293c70ee41cc499d8ade189c2f6411788ca12b2000cc4901b626fc00089db0b8a2ff2000c9bf13b6000408b89b6932b0c4c5ff48218df21f1a08bc82101b617144e385c71376045c2d9899d132a16ac5f2853f0c9e027461689d70ace0c2c3e386e90f65208606d85c5138e171c4dd8117187500064ed80db137e30a44f185c5138e171c4dd81170b6600044ef80db1852278c08b81150b6616ac31287ed130a20cc46f8431078626aa000c9bf01b626744ca899b005a00a4000899307b6068c1f283e701da26bc430882117ca16ac1ab884d0a7e1284312864f044202244e7809d0ec608ec3f489a713221be412e889d90622272631c7630fd131865d187e498bf12842d64bfd97fa271a62ec37d0f912e8e5d188b498b71d5462cc6a30d99315e35186d098ab1a8c3aa86eb0d9d314e39e89ca98a30fdc1a84c4f847e1b7a626c40d074d312e31687ec989316fc4ed4c4791c210da622c65f0f0a1fea621c4a10db9219e5fd8928824700b4015802902460cdc459886698830bd404e4c3f9166238261ec6310d02235629287e8879b23541e64c3b901a30b44eb48b392fa22ca616cc2d17c930e632185aa986f159c61ac7150f6524ee4be893a98672eec44b486b926621aa618c4a10b5d30be1d783a6917b22f44c388de985b12845cd89ce985722a4436c97510d930a62e28c09138d309e3f6852d0fd5309632687fe984702240a6884b10df25dc4374c218b3a14ac3f44c1f8eb21fa260ec31308a9226e1d987e4905f20bc44d4c1b8f8222c44c3896498331dc43d54c178caa13e43024c158ee21ff2609c6f30f9525ee4be897a905720ac4bd87e498232fec4584c0f847e0d4a606cbbb1161302e31285aa9813173432685aa980f1bb43e54c0589f61812601c6150c0122ee41888ba98030c4c1404bff8ace20343d94bfd8b9a16ac326864313c61f644e14bfb930e26125fcc6570b612fde30487e497eb121c366489392e2224a5f9c397119b20cc4664bf1805a00ac1994bef89422f925f6c91312e6262a5f5c64f0d3d2fa625086e291eb25c447a4be78d561f0231ac56f0c6a123c2ce4be58b9e16b2452c95b1149250e18d83b9065d20b64c38942821b0c644c2898b106620b445888df11820cc4218810d06812f862a08be097c70a9439b4be185f202725e2cbc516921f445a74bdf8a7a17f25eec0e701ca2eaa4a4c96312912f5e1d18604978b2f145a74bcf882219844024bc5978a2f3c15182a5053a294450789c90f9e1f4c5a88b3509f613e42798025013a01dc5eb81610822063c1d34bdb874e06ec3004bd7978a2f3c15182a514a2283c4e487cf0fa62d4459a84fb17ae00945ecc1610c0124fe417893e97a7038c1a04bc7844e0cfa5e2cbd3178e29445078b4f0fa62cd40af8bc4978f283c5288bc717b2181459a87d916a20e9c2088bc5978a1cba5eccbc7179e0a8c5ec8b350fb22d4439787f9074d2f665288a0f17ae2f4a5e3cbcf0546294450783a1178e2d445a787d3166a18145ebc65d0cb602725eac3710f8d2f3e5078a51178e2d445e78bc50e612f3e5e38b51179e10441d64bcf94a2283c5e7815f0e622f145e9cbc716a12f4629e8734979f2cd45e6c7d3169d2f2e1b88b9a97931e0c3984bc78f9e2d3a5e2c7830f0202725e1c84b103b018c40e883e97831ce45a44817902e00425dfc4fb0e692ef60088063102e25d441e4bbb930e22f25dcc84912ea240a5dbc4f9176b196c2fe4bb387d61faa5d8c4a10b512ebe24b8bad89ea11aa5d5c22904562ea60088089103625dc4254ba7909602225d2c74316952e8e416897e9743119c3974b9f870e04f25cec0f90b592e6e37987c6973308fc3714b978df61f1a5cac3670f912e4e37987c497232aec3798abe971f0dc45644b8d95922e2e1bd8a8e97132e2459285c1161d2e262db85bb16252e1e56585bb15992e165c18ac906e22aaa5c1c36106ce2aba5c0cb7f16b22d8c3758b7096ff2dfc5a986f316ad2dfe37686fb16c12df659385b71689) (ReplayFast.packedGroup 6 0x1f6c5d94217805a085a076c03b01d903a601d80e8845f00f4117422d807a08b2118c03d046108ce01e8232892300fc2484493807e1252238c03f092500be017847088e700bc2394551814a1542026c0290099012e014804a8aab02942aa4553814a154a027c029009d11d601784749ba31f3c3f54d91858e364208bc047022d12be02384ae8957011c25544ad808e12b202bc04100ad15a605685688adb02b42b6456b815a15aa06cc03301b10c56055831483cf02a40f341ed815207b2029c04100a50156020805483d302a40f44be1808e2f82081c043020504160218104820f010c083424d808a0932124c045049104260218108862f02ac18b421f806a087a0f5c0a903d5093e022824e84970114125447f806e11fa10ec0350439086e01a821a9aff02a46bf4d4d8a2235326e7c1cf06de10c26e6c07507b1372e028813c9b9313e42fe4be789521b9a4b3c97d12ce2f9a6e3c4f90e5d37162a185350f61370e3d585370f65370638087c49b7f13e43be872e9b7b014426e4dbb89f215124b1c35f17a5219e66588670d01254e4b189529b73014409f4db782be0e9a4a8c32f116b25cc45a484b92fa254241fc7cf1b5a1d7c044884b12ee20fc3a0873f00c536d62e287c89b670a5417d4db1836a0e9a424c849011136be276872e9b5b18446d5c3c90fc936a617282e3067d369e1f98da58c661fb26d1c0cf07920cc26d0c1790661367e29c872e908b018c49288449b3b17043e24d9b92f624426ccc4690e5d365e32185a89037206c00848ef924a23ba6cac3590f8d23b64b888ec9b270a8c1d24cdd8f7e33726c8c2030439363e10283a49b1b08a435786ce9b17158434c4d898eba1fa25dcc553177202226c3c2a5074936162e281209b070d843e34d818cae20126bfc1a902fe07a26bec3130f5535ee27b872e9af313dc2354d77901a159c3d84d7585de1cc26b9c23f069d35c619083eb073135be1f08ac8883709141ab44198836025c20c4d6d92fe24b430887e502e619f26b5c3f31ad318fc3f6462b8c561a04290859c9acf100407a83509acb2bbc1d98b049ac70d8c19083dd067d35864b387c0988301146204d5f8ef2357620787fc9ab70c243bc87b09ab310543ff4d5785d61eba6aac31b06322b1a6a9ca23013935460db85b09a9f1a8c3528b5e909325d44244d4d88ce13fa672c7c119ca16726a5c8050ff60ff440a4863811203a4427895b10c5352618d832e9a8f10341ab4ccb8f9e332a6a2c2a50e69350e3b487ac9a8313ec397493d92e624f2434c97310d134e669c898c9a7f0f9469dc31919520d6c69d4cfd8d461bc467e48fb92e623ea69ec5cf176133662408cd899ef1aac3ae8cf69a7725fc4608340918b239c4624d3992921b32653c769194d34de01080c519a534d651780f9147534ce3eb87ea9a631dec3fd4cd999b21cba697c389089934b63dc87ea9a571224693c59d0d9a24564a489149a3b33c43f4406594aa15f434180ad015201940348a690c461a7c6938d1d1a5320345208a6506e228da693ca651a4e1ba45348a550e861bb45308a5914bb02b4055873d0f5a1da452e4d278f8e2992692c2390dbd348e024825c9a2f1d443974ceb9a2e33ac51d4cff8b8e1f32673c4e10e5d25864b1896099bf0f843f54cdb81c60d9466e83e519ce0d02426c84d011132f637487c4926324cc4984cb1804205846694c7d997a19f2526c3af0fc9226e3ea83b90fc91a0e53486831a4120ce3ea889a8d07337c4198a65101229043418a51196229246808a2f0b6e02a40538c7d0afa161c09f483399be32c452486071066290453280ad01561ecc37487c50f8e16ec1bd8a4c997b243c4944a4d948a1c545194833815a02ac65e8d23147629a405580a908aa114c1d78a4d10662992526c0ad01561f943e88cdb14b920ce1ac8979106633fc52687c90c8e16dc5284d23815602a4201845506b20e145328a2f1a0b16fc3e44cff8fa615bc67f89650f820c6451b4cff99fe1dc43b58a590d56297266fccb1011e022c33586150cd932c65328d0519be28ec5348d17196234866898a60996331b46584d1f8ea21eba68ec74314c1346e41689789a331f9410989831a1b22ec1974d0594ca34143418a5119be28ec4098d171a1a1f243e385c5145e0e24519870314a9343666f8a3b1a2e1f242e285c1145e34345224d1786c228da68acc290fc9337e532857d0b06295451b8ceb0f8e02b405386e90e02337a689c74314a9344633e87e51a1f25ec4954d0d8b9e02b405480a7027a04fc2d3858509ad342e2e087070f89342618c832e9a0f02a4053835906ce0df451d8a2f01f2174409e4d0580ca01a432686570c45340e07c8c8a9a03171462e4cff815a02ac3d74cfd84261b0267dc79b0e5d33e637d87c499ef089c3674cf5867e33ce4c588c192e62302678c98b128f25cc4a34cef81f20e1409e4ceb8152029c1ac837719d533b63978a5c99d728bc674c0f90279339e48b893311853396488897d12cd338e05480a706b20df409e8a2e99c3084c19b4cdf89be291266ec0e30b3d336e3b587ae99b31d443664cd7848a1b9a66ac2450dc5334e27f860499a302ac05386e90e060a0c5194ccf93222396218883190622392666c75d0d99332e31687e899930c841a04cc78dda1f12662c75d0d9d330e2b888169983038c65fc3dd0681)) (q (ReplayFast.packedGroup 6 0x38ea605c8bf13120d043f680db18153a6e58683dd15bd317e2eb8c5e9d3313e439b4e978c02050415b839a9d2b0b6c171825a9c730d046d48e3901d53a4e291867a9d2325d471a867c9d1f0a6c3984e8d803a00640224e8b866205ac1cc4e8990de2284147839b01660532611c2df18453a1e29d8d4c9d0b12843878e838ed21b721dac31b07693036606897c9d0339dc5614e7f8aee207a73ec37b0f8d39ee1ba8e798e061f1a73bce71154d39d607c8bee9ce738943e34e7196b639c43818b769ce32ddc737c3750f8d39b652b8a15178539ae3858b149cd31744733c0f90b5539963588e638aea245a111c22504462ea22a6c54d0cf5398669e8bef1886150c0dc86689cbf0e1472ec0f906a10ed61da8211065d396e48687250bd539665f687e89caf20c44c84e559182387a729c3eb06813946355875d1c9f245c726c9890fd1392e2b487b29c9314cc2b44e4787de0fb45e1482381a2208c42d4e4581b60d42721c1491779390642c884092eb0294050868085ff0bfc4ba4e3f8636245a71ec73916e538b6716814a88e31abc2384e3b87da218a71cc861109938de48b898891ab065c0a2814903a223540744e3583a2209c43e4e33956a189c5594e3190f60742715c6a71c5538be43c81d098230f844be8c110fd938b64378ba69c571aa45d44e298f92389e713837b06e22a32713ca9306ea2aba712ce2506d20dd45554e25951a0d845474e2386ea1f224bec3b112f938867108e23166a18dc5924e238c5218b45914e2196a22ccc3138b429c3f0c8419f4e1d852e1cca70dcb4d0c122cfa70cc65f0cc2007270bc5350a7e137270ac3dd076610ba709c5b7152d38465778b0507ba0e624adc91f0e7a256a707cad70e7a2b4a706ca9b0b822a52705cb510c122d0a704cb5d0e062aa2703c1af03d1381617982f7040d380e12186e69c032d646ffc73d16d537f615287309bf714ec3974df98e1e1b726fbc7d50fa22bba6fac53f0a7611aa6f9c047008616b2083c1b9020d37c65398de314e137be0e7867e9bdb14fc2574de58fa61f4459d4cc58d5633126b7cd6f1bc937ae1f083eb159135be3f68de31add37a60da81629bcf2dbc39e8b5c9bcb2b845ff8ac69447288c5b4873d16ad378e1f587ec9bc3150c3c68667812e19aa331c6670132198a6efc095012219aa6eec7d50f9e2bda6edc1b90209375e6eb8dd99bb217042e38a7c9bb32c4c2e28a769baf2d3454385c31639364623e84d69ac311e426b49eb93fe27aa62dc1b902111bfe37f870916b128ae0538054944f289c547836514d9289e1bc836314e1288e39d874316a9287e4ee8a6500ed286e3a18b58942f2d142e28a7e94272d143048b36941f007c17782a700ce00624ffc9ff164a16fc53e4a0b81fe0d42503c7d30faa2b9a501c2c50e6127fe2db85c514f127ee4b585b712e527de44d89f38e862ae24f7c6df0dce131c38e49eb969a2cbc2dc8a8693c300cc01b858a93ab2adc55985b71581274602380450dcd271656d8969040a0d3a4dac213128526662fa872e930f065c424497d86360db4109832e92ef13ec235497586420f741b18227067e22f421746eb8dd6316a012c9d9004925ce4e0897292e326e44b8496f936225ba4b6c9e112d925ae4e4896a92d327744b4496593ca25924adc9d512b524de4de8936926b26b449a4933934a24ca492c9d11249247e4e6891e923b26a448e491b936a246a46ec9c511b902764d0809c808300c40204057806a364202ac03100ad014e0188052809f00c402a4039813e00e2025c09f0095013604f804e807300e4026404b8072012a027c039009d02764cc809c803b007404e401b8036027200cc0190139009650f802492e7281c012497193fe00924b7c9f7004925b6513802492d7283c0124969944600924b2ca2b0049256e50d8024926f280c012493593e60092499c9eb0049249650b8024923f284c012491d93de009248dc9fb0049237650580248127024c012409181220092023c047004901160228024808301040124095812a0092021c0430049018e46e806280232374008489591ba2252044c92501112096492882490cb2494432483b924a20ea421c95b1085209e4ad88269047256c411487f92e221fa40fc971103d222e4b8888a90c325c4430485992e2216241cc971107122864bb88a0911325dc444485792ee215a440c9751101227e4ba889e911f25d4447485d92ea2172475c97311d521464b98850922f25f46b0487592fa21d2486c97d1239233e4be88ce91d3261c474484f930e213a473c987123505f6473817c91a7239c469452f926614ba43bc93310ed211e4998846921724cc48f49099266245a3e0c96f0f8124064b687c091d725a43e048e992ca1f02442c96b0f811ad649b86b4910724d435a4579921a15e2440c9090af121fe48585788a5f2404297446391d6118a43bc8e908c507fe44281fe90eb22040ff4851910607fa427c87f03fd05f643b817c908f21d40be408990a20222421c84f0111018e42380629083210403148279086018a008c8270021209641280109047208c008481f903e00426eac36b1a0904361af810c9ba716ec6384bdd80762f725d5c03d1755359e1c28d66992f202464b4bb38b6e31ea075c03b01d50c0e05183028603028c18041d1814207420e9c0a103a5034601580d0892b) (q (ReplayFast.packedGroup 6 0x84c19a80c90b1611e46b38351069e03c44e289690482380474c801a9173124c5318a2114ca27744ed861b0c3a397403b8b2f056216d440e8b1d0eb22e9a41dc37507d62b6c1b98a8709260f845848a6314420d641f683ef07b60e4472e8b2f0b6a2c743ac884310fa0744284867e8eb31fa43af875916d620ec5b843d590860f5442d800b01a1225618887b291071d745b1486b87d62b6c543849307c22c245318a2113b60fb41f783db06360ee41c8889b1b5a183c72e8b2f0b6a2c745ac8e0104261cf43a68743103a209c41e8b71174e216c44f883b1316262445a88cf066a034400580b31d4520ee3f48c630ea22d8c38787ab0dbe1cc41748311048a0a9a392ce8107223774006837507d62b6c1b98a8709260f845848a6314420d641f683ef07b60c6c1dc8549116a244c33b897913022fec49885250c1e184435a4677872237741ac837506e6152448988b507d62b6c543849307c20fb41f783db06360ee444d8dad0c1e1ad44948bfb0cee1fa22a5c54b0d011ad61ba8373150e298c51089db06b2397459786b504261d3419a881d104e21ec5d3885b03a203442b9862a8d6b0dd45ac4677872237741dc889b0c1e36b42a48913116a0fac56d8a870926298c51089db07da0fbc1ed831b1cba2cbc5ac82130e9a0cd440e8827174e216c29580d10162168a2a4c3eb15b62a1c2498a63144229944ed83e107da0fbc1ed85e306360ee4468897f131635b4756889b0fd23abc303860f0ea220fc40e8b6b056e0e6c0a0814d1a82180430180af0e6214ec4b4820505420d5407a801a892718943168e69165d00e63188e930a46183c71a8680801b0fac0068a6314721f243e385b70b8a170437c8a47145a290c73a8a56801b0ee418d800d12fe22d419889b5130224c44bc8bfb07da0fac1f785e304b22d643e385b70b8a170401c86f90e1201843088171092617042a4867f0a462ee22a4c5c50b6e18945698b271cd2376469e8a808a5f03e409d403987d61f1c2db85c50b821be401c849393d227d45028a011cea285201cc3b912fe22d46a4820b06360cc41da8bf1130224c44bc8bfb119a0fb41f780390c1e19c4759881d107a1fa41cd8ba7113e1d7c14740398b8a0f841f683ef0072207443d8ba703a218c4291867e807317141f083ed07de0c6c1dc80390fd20f542a4875f0cfe3a2471843d590862e9c42d8e8901a202dc05988eb0e520e6a01cc3ed07de0c6c1dc8631174e1cfc744400d87da0fbc18d83b9113636b430781fd007222d45f88d49076a0cc44da820b103a211441388f310b60964338867716b21714068800d016e23ac0028ba70f8e16dc2e086f90926220c41f87250fd214bc4c74259936a1f245ac41fd94c639e45294039863600e40fe802b0052276c0008bf10b8a047e45c886b023d07f601c81fd1b6a28820fec0391316226c6d683ed07de07f4085860f0b8a19c44f58dd70fd21d445ac8a1b0e9a2dc440e8ba718c63a7c5b141fd8bc607f445b882f1162262c46883b91136183c3038dad07da0fbc3e482590fd220fc5b583d50e9a2d621eac98b0fd21d4446883e107da0fac1f785e30636209c4398731050a0e6c0a68eb7017e23a212cc3ed07de0c6c1dc86250c622e9c74b881c83fb262c468889b0c1e36b41f683ef06360ee46a483b51d66082c40e884507362e9c4538631051e20fc3f44039807207f45438e7914fd00e612c803918ee276a12ccc77144100e64c58ccb0ea218b444d860f077236b41f083ed07de178c1ea85b70b6a2d6450d8213136a1d3445b881d105e20dc4558ba700720c0c631825f04b22d8c3748c3a896b082c5de43d58c5a23441f083ed07de0c6c7578ead103a0ed415b88b10736243c0a685730172167a0fec1fd165e08ce73c8b2683fb0f841f583db046607f44fe8e5f13e908ce4db8e5f135d07f64c588d11136183c1dc8dad07da0fbc2f1831b07aa3ac433887e9107e08cc1cd82b7103a21145d388a712ae1d64147874f03fa306c4da42338fd20f841f683eb07de0c6c1dc8eb3116e22c441788e91d6e08443a682bd1d720534005800d1d76318c44186b51076225411984b49d770224426888310721b2c25a4eb990e221cc41c88931086318c25a81fb04653ade40e8845104e22444558ba712ae21cc6318759029a0c0c3a7800b04261adc119825a9d670c6c1da8331104e02cc439814c9d630fac75b83ef07da0f846d68eaf131623441dc889b0c1e0f6c2f1831b01f23ac43f48ead0ea220fc40e82b7073605343e480af13ba2c245b585d1070a1cc46a08df3040a0d521eac89b0c1e0ee46d683eb1d660f5475bcadb1cf22b4a759c98b11a2226c30783b91b5a0fb41f7831b0ce21fa441f8eb307360adc4228827114e0a3c75ac00b001e15e2759c3ed07d60fbc05f814d10e221cc41c889310fe210c413800f18c608441da82bd046622dc41784b584b6096425a803887ab23441f083ed07de0c6c7578eb11d5a207415b83d507353ab64c5892d10f63ab45d34eb18c4a39a2757c98b125a21cc436884310f218c4756c52303a21a025f9c3b5056e2fcc4584eab83e6085a754c9491109308631e8c209d4f18f45fe8c629d4b397454b4ea3851e0e6a292c67d0fd219ec0df852508a2115442482cd10f20f5c0b381d09d2718c47494ea195623a7e3878c429d3b08141534e3b87de) (ReplayFast.packedGroup 6 0x39a407c8be507fe100461ec53f0a49308e55b8ab50c521fb41f083db1bc62aac560852718460dfc3e34c23955e2b0453787c5070a21a21ddc3bb056e0e5a60dc3ef07da2e9a5dcc3211ca528de0768ab7151a2b045dc8a3714dd2ee65608a8d0a4e39f43e287c7155e27541ac8bb91c492fce1ff8524977321a473483ff080219542924a3786fe36d2452c0d5032121a672e89d48a4f1c0c55c439592fe25e447385ed0bd605241ca85271c5623aa41dc50f0ad119ce1d981cf0861149651b8019003a006c49a446190fa065c0e840ed9d0203b42308aa910d22aa4705889b12fe22d44da8b5c88e316dc599446181da0e447408ddd0ce6118454d8a990c12217c44d83db07de0fac1f683e112f226045478bfb12622a945498a9b153218a44f68a3106b20ddc53687590a49118633980ed1d020dd42308b4d0722377442f8b3e88c319cc1ba8b4d0ce60d641b6835d06ea0dcc74080ed02460fb41f783db06360e446ee8b3f1c36276c5108a6315b62c24543889b12fe25e44c0891311ce2fec49887e90a4a3974597856f0b6a23ac2f585ed0a4e11840a48ba7109a38ec40d88f508e21692339c0ed1d020e446ee867315362a6442f83db07d60f845478aa510762a6a339c67301da0e447408ddd114a217c59f89af8f921f1c2db85c10dd21be45918b111cc22ce245cc9751d2619f442481711c5d22961f588710c12226c4bf88b5136a2d6443fc7c90f8e16dc2e285c10df229fc5698b27162a39d45a94871967e39e459b485f8c1218a444d8c290fd903b60768aa910be21a61ba8b788173067405c814c90bf03b45548b7910bb39e45ae40ed81da2a6c3398375169919ce1da8b4c8c57184c4138922876b39e45a240ed8bc60c6c74083b90722377431580ed1462269c1da86730fda262c4c488b512f6233c44d8dad07320e5c30782b7108221644458aa50e530d645198e271c4a0ddc53687290f8a16dc54b8e691cba196432a83ff003a00643adc01b12391ca615b875b01a20cd40f987288eb7002c05983350e531af410b4673954a124e7128377117229b21dac9a714620c6c1dc809f076a1fb44c58989116a25ec4678d490662226c1cc8397056a07cc059860f10822114413888b114e21cc10b814d0e7a020c14743b5813e27b4518831b077218cc31883b512fe25e445a88cd17f60cc41cc83970fd602cc61143b5913619c43e48aa481db0c6c1dc83911bba03b41ae837506e6048c3f6898b131222d44678399072e25ec18d83b90722377444d8dad0c1e0adc16fc9db14c6210442c8b5904260cd405980d0841729947348e5d0cb219541ff8d5283fb006c4b4412395b6124c54340ed8012027e18d83b9177100262f1831b0772027c076897f12f222d44668bfb17e235241da833107320e5c62587eb0fda082c05982df0c660534438887310b22294068828f0e5223ac43f800910be298c090c5c5124d03b62f1831b0772226c307885d03fa03b43f6898b1312263c43488b51182233c4988bf11a920cc41cc8397103a2104422820b01663acc4828859114e020c042819d032a034414783410e762b6c2e2812081db226c3ad867113b620644d7409f8bc60c6c1dc8339024625fc4bc8869116a23345fd8bf11a920ed41988399072e312c3f587ed041602cc16f8633029a21c4439885910c2229406880ed051e1ca4475887f0012217c050809f1b0a298a091c5e306360ee444d860f10ba07f409187ed131626244c78869116a233c4988bf11a920cc44da8399072e207441e8827041602cc7598905113e216c0418085033a0654068828f0e7604842e28b5882431a0409080490aa5048e44d83b90c4a18b433886730eb6048c4df8e6913451d6e44d86710eb61f245104bb99b5a25fc4bc88b5119a3a2a42fc6310c660c6c1dc875b12fe25e445a88cd17f60cc41cc83970fd6032c611475b8c6218cc18d83b91136183c42e881d108a2e9c4ab875b0fd6262c4c488b5119e3acc1cc475b86360ee43b082df0eb60e5c3a788d1116a26d242ec31b17e51c9672080d08c570e447408ddd0e4a18ac5524795930224c433e454d8c1e1532315c3eb151e0f6c435835906ee29b43ac83eb151e29b445c83e1152627b451883ed07de0f6c1c8852112fe25e44c0891317f624c43e287e90a4a183c3088e5d152e03a63158c3d0a5607442d1859d10f215cc42e80e88c570f841f683eb07de210c414887d120e074434087950aa612cc2d1859d017638ea290ca8f14da22e44f689a714620c6c1dc889b1b5a183c5dc87e91316263c45a89131262397454b852110ae2074160862a8a43217c43d8ba703a214825dccdad151e29b445c89ed134e28c472e8a97177220743a68a9c9773217c7568ba7122614ac4e2c5a30b3a02ec07448b98c4a18b47348a9690d70fac54783e107b620ee6da8a9314da0e143e487598b6e3a92315c33501a202c42b9859e8073207401c8ba68a431a0431585210ae603a42d147259d020e446ee800d06e60dd41ac83e107da0fac1f783db06360ee45108a6315b62c2454384930e4a21ac4bf8979130222d45fd89310fd21d4447986071cba20ec59780610b6a2c743ac8829120e2d64109833502e219fc3a185529077181c1b98375150e0f8458483eb15b60d641f683ef07b60e4441d88b891e716cc56d8a651cba2cbc2da8b1d16b2)))) (q (q (ReplayFast.packedGroup 6 0x1a0c12f8e7b00aa2b6a12fc86b01da0e4441783d3101a1a0c1f583db15a601565f9805504bd2fce1c88e71105e0f4c4358bf301d93ae60f2813e8c7318e4631482f9ce221ac3c880ed105e096472ac5db04bf2a1c73d8a7e84b316cc1f083ed06e6176412f82589a1f1da436f482f87c220bc1b68b091cf22c02417ce7107c20fac1ed886b01da20344178bf3901a1a0c1f083ed0f22042c1b9805317e6097c4da8ec516b12fce085880d0d061f6c2b38ec312fe262c44d86070d2e1a844f0862503c607743f487510f5e0c2c188807708fa36442c5853f00320362417ceb91d8239e472a425f86e60ee43ed831b116e22c445d882f119a260c44d850d1d8a276c5318b1d16b20124109873d0e0a1d3412e825f17e622a4455889f103a05bc687839a9d8b39e47068b149d870dcc45a89b516b21f1c3e486e90df216fc26e8b5309422c9a72acadb1caa2a1a760c35906ea11440f28a869d7f171c2de8b2e80ab07941c28455059a0f5c0c7818d0d4204fc2b380549d7b15943504ebb83ca0e1409f4eb996022b4c72a8a7e9d6f030406c4c0b86221eba435cc0b1d5a21aa759c1f3056a0a3a758c6fb153907d60fa821690d721ac5514eaf8bb62a1a756cc0b1d5a3abc1ba8a1a9d5f30b450d4ead96e20dd473c8b569d57234c4c14c2382de308a429c1e50d35190642986409d4711a429c84aa9817302c5534e998b8e1f1274bc70719093a2e327864b1d1939560f2838508a11a0e72a80a9015a1a0c3504e8986ea383273ec1e50baa33ba72ac0a9015a1a7a71dc3af08a1384e2ea8e669c1b1c2c3e34d399cae1fb21b6c37506da2c22687c1f7051d30f62e98bb098172ddc5b98375185921a62da848910bb1b343dd859c8e8f1d241de874710790ef630883bd0fc9149e23988ed108103b642e80ed1026149c5608a8d0f8e1f141ac8e2506fe21a25f9c2bd0605149e560852715192e8e2008bf2951f175c7334a1f88ce26be288847e90d329bc4ea88691cd203e420083ff187a322a42ec009155221745bc49a78e862d72479cd0f0cfd1e563ca889a90bb0dd442e48b99072210233bc1cf01a1120e241867690ff22d419848718e862d12435c74315391d665d1889a8e532e8c19846b58ec6121c69c8c628cef15c42ce454992f6302a290c74314fd124e7348a4687ab39a456c43b59136343c33d43958e862c5216fc74316a5082e3a5802e82d30f843f640618a6615b2006ce3b0bf900260068aa51cee00241ae8adb06e62a1c1ac8a631442276c5a687db0246018459f8e1b10be226c1ed83ef07da25e472e8bfb165e1fa42b7839516b101860068aa51cee00245a6837307721f6c18d80611316262445a897b119e226c6d6860f02d20eec16f839882d300340768e7710262a94004835d06e62a1c1ac8061131225ec44d8607169a183c3ed83b91b5a262c45a8a6313b6203c18d83db0cee23cc5ac8213194a1d3419a8917108202dc04fc85901a101862f1800d154a39dc076881300120d745a6837302462b6c543835914c62884407879108460ee43ed831b0fda1fa41ed83ef07da1d4404f889b12fe25e44c088b5119a24c40b488f30c36187472e8a1f165e0ac42da8b5904260cd4105884907aa240c03081710aa619fa105c3110fd21d443f683db0a461d7c33f8b6b037e1134164873082d31f6c3f683ed07de288418d88b9066a03a61098b58813f00345528e7701da204c004835d169a0dcc09187db0fd21d443f68adb150e0d64407860f0c22082c597809f0b6a2c745ac8a63144229944ee89db0fb638043a6881d183614746318b630e1e1b7c3988205048e359c746409f801a03b473b8813154a00241ae8adb06e60d645a686110c1e1f6c09187ed07da0fbc1ed842307720c6c33b8549130222d448989310d6900265a68aa50012386c44d897f116a26d45ac400d801a2a6c1ba83b4801b00341bb837514da27b45188e2506b203b473b880f0f22204c21183b90fb6124c04f8a990c12217c44d83db12fe25e44c08e5d116a23345fd8931152e16dc074409f86ea269c518836106ee38941ac83b90fb60c6c04f898b131222d44bd88cf113636b4307816907760e641cb884110b2222c394416994da1f6c1ed83ef07da39747098520813f0dd4249837714da27b451883611c4a0d643c883b90fb61fb41ed809f113625fc4bc8981116a2334498875901d31f6c3f683ed07de0c6c749867b0f8a19f445c8c1b10920cd444488791206074402f806102d2154c1cd87011d55027e3ed87ed07da0fbc1ed87e914da27b4518860f0c22397454b85b70a4225fc4c08913126203a43e2400d9cee00344c588b512861f1c35e8a9d1cee00344c4897b1136182400489ae801b39dc00687db10d6312c3f587ed152e18943e481210f8e16cc706867114da399c69e889b151e2a7c4bf86c91ca9003673b887f0c5221c4004c7db001a027c3ed800d001121fe73c87db1bc621fa352cb6b0d4a2d6272fc73916d5394e1d88dce9c7706d43014e3583a2210c43e4e31848e1b9a717c241069d38ae0c080c301b1382e46788e09b430c6c6d04dd98ea228da6d0c3b71b413616286881c99730c6c1db8cb898470e6c51bc2850e6103b61c88e811bba03b45628a37156e2ad43048a8d1582308c4c4897b10662abc29387c50f8e27542e285c106b238945378ab110d2) (q (ReplayFast.packedGroup 6 0x5c00a89cd1cf225a27a2c77f1dd53d0e3bd87fc9e831da43974f3f8362041279ec711189d3cee244856f0c4e167279cc6591e6f12b42d84f3582020d5a799c3c9019e0cda797cf2f04953cc60b186009e5f0bdc6ba4f2d8afa1802795c451089a1e944074edf9dbe009a794c2f70e613c962b78f249e4f1d746994edf8ba23b7a353c46f0d4e1b02792c6370b3d3c8e2af87a8806b005c0098015006920d641a804a9e4310343fe4f1f8fb218dc3f64035806a25a278dc56f0c4e167a01ac7c9002e00540098969139a00d46638924806b0d6400b8015002625a449a83751352009c01880351e353c7627c876d0e5d3c6e11f8cbd04fd3c662fe85430e5d066e0cc819b0fd93c5e1a685b0862f0bac18b4f0b900a1e6c3ff4f09870a3c1e07c8c509df703e42ea8c389d73103440249e585ea092a4e0c97b11c126e61c281e5089926c6125835692cf202420187fc91af16cc00b8015002627044fd85bf1d72269216bc2e105ad0efe0fc81f1065d0b5e16b842e857302c45de410d8fa2259a013c0271359027606d8f0680d70efc19782b9085d00de11e86e4804f004c00b8015006e270401389c912d216dc785403791ae26e44d8835b002e005400980370b66027201bc8d7021a2694013803701ee01ac019803100d92786035803300621744036c1371dae16aa01bc027021a269446b89b9136201ac01b80330062005c00a801303d601b44f283e50ba2162c09b896d0c0e036c3e78d3a80df1c4436f406d821a2694013806d0cae01ac01b803300de1744311858a93430a8c1d6499f9172012a4cbc84111bb222c10b47978a521b3204ec7c912d101b646b802700d607ac4d889b900da005c00a801312da0f6404e87970b663c223cbc8d713720f0c08689a513620c641ad80330062005c00a8013026e036c4b48341117e22cc19787c70d7a2732013c06d00d6235c1ec802713ca004c00b801513c225cc326810d134a23743cb809d91ae26e44d8806d002e005400983db07ba246c1d2809d100923762ea80330062076c07b81368f2f004c00b801513c225cc01389e50c9a235c4dc896d078604344d285d513620c641ad89a1132e1f4c46e8c390b52036c07b83411182238c21787970ff62f846124797802e0054009880712d200943cb87c6932f26c446b89b90026005400b896d021a26944f089730baa009c4f28c0901b63bec69d402791ae26e40098015002e25b41e1810d134a27844b985d513620c641ad899f132e00cc01883e50f9e009c1a080db026e06fc21888e311be22d45fd83310fd6309c77f80b11c71009e3e783c3133e265c01388bf118225ec45988e313163b9c19784b508621fb43f58c27058214340ba82db03362f0a78ac5d50b553c4e17c841e9e230a8c20783ac896b0f0c2174211842212d2787c6511e1b201c3fd4f0b9362235c4dc835b0f913c1e0df8136996f0d6c1ee8cb6813b0bcc04e878105513b8e01b80310e2a3b8a4f0c9b1021a269418c88d713720d6c00b80150026176c4b683c313c2181c30a88dd0fa615bc4b489cd195225fc45a88eb065e1ae43e3410d802e005400989691e0e272408686071e1a27042df8f0a9e1b00dc01985cd0b1519063f68c270c81043678389c9002e00540098969006e00cc08688dd0c2a162c2d98926821b3c1c4e48017002a004c4b4810d1e16235c4dc89b107ca27940098017002a0f7448d83db021601b403585bf12e6302472a83d9074d3c2e46b89b91362004c00b80151e132e544b4410d9e16043478489e4821b005c00a80131362235c4dc87d917fe04341e1896c9e173c1c4e489b1002e0054009831911ae26e41ad8f0913ca1f6431b89730b9a25b42a48ee69e133c1c4e489b1002e005400988d7137225b43e98d3b01b6038c60489729e0f005c00a8013024225a246bc9dd11ae26b2781c2490dcd235e4d88017002a004c46b891d1e062732782c75f10913c0e3818d829dff0fcc1a081a50fd93b860af860081bf0fcc06f83409d730e2475c48d79dfe26c401b8031002e0054009803511ae0c4c77089c91e0624dc38a856704fa35dc26c82f70db6093a770c8d7002e005400988190b82171449b89a50e2a3b8246bc017002a004c46b4f03939a0d84780c7010f8d3bfe00b8015002625b2770c3891dc13bf63518ce49df700dc01986070b153ae601980311d71293652683a69df310ec34d4ef581ce167a46bcef500490f2e41388d707953bde32e85fc9deb1d0c4e64ef38fb60fbc6d24ef1886a05cc2174eef8bae16aa776c23b07fe0d526d4c3f11b521faa775c2a30e613ba61f2833e99bf1f6c66f4ee78f9e32a2772c1e508a93b8601880351dc13b8e2b384de9dc30c4c1414edf806600c429746a98e9a1a9c3548bbc823f047c1994edd827e04ec0d581ea80c3136c03084de84471b4407082229db71d0c0124ed98a76180a76bc1af03d53b561bf87c8922b24543684ed3918a1f02768c56709b93b3e23284ae9d9b0eb416483d89d970e9c16483ac85ff0ecc17f4ec983521a62763c7bd065d3b160d781e68a07140c0174ec38faa2f145744ec194a2006c00c896a9ce31804302818f0a2601da72ac1b102052fce1a082e1068520be065831f0661096602884da80ab39c443580ed00aa39543c8825884bf006c00e804280ab21ac0768391105e0f4c40683eb07b6) (ReplayFast.packedGroup 6 0x2f40a54fd181fa05740634fcf83761b7c36e8fcd8a7e29527e5cc4f15553f2639e8731157930a661481689f8f1cf43a18abd0ed22afa7e2c73d15793f0e556832115553f0628984fe997f0d6c65f4fbf8e862c027dec1b7082d3eee30285fd030a058a7dcc4d508d212ba7dbcaf10e862baa7dac0c502c53ece03287ff1f1e1fea7d8caaf155629bc556836507ba19ca7d7c743157d3eb6032801904bd3eae298850f0ad93ea607b85aa9f4f08ec1a7418783d607b40c3805102753e9614e8fa3831a0f627d0c2f10e613e7e2098f9a9f3b1e043fd4f9b8f061ff27ccc2f90f113e5e24e85a89f2b019400d801d003225b27c9c72f14453e4617582809f1f06dc5f04f8d8e862cb27c5c05105053e2602882809f0f0bdc4ec4f81820216aa4ecc06513b13d8e6838b5a8e8f1f543a34ead84a23ab25e9c36517a53d76032818100ed00e63e7803880ab094402a4c118fb630421ddc7d50775217e3ea885e80131f9c0044e518fae394271ac0a11c6939b64e78e6c82d31f6c0b443bd8faa0ef2732c7dd1cc93d4e2a18dfa999b1aac6664f3f8eea3d4a31cc7d90c71378e3ed8de29ae31f6c6b84eed8ef61b9a74ec3831dd9140e22d85029cab0bbc74e46838a721a0a297c2030a5d38f60628e549ac31cec5b04d3589b614cc26f4d2d8e862d82690c0650036006400e89249a2727cc55f4d0980ca006c00c801d12e1341e71e8b6c99db32346714ceb818a3cfa671c0650032007400d89c899a32a9411f8b629883034c0634a5580ca31024ecc01b13b101960328a5499930fac70f4ca78786321e1ad8d08986718a4304867a94cb35342fe4a61881a0d3a06cc01f01b129463188c62949308dc1a74a4187ba3322519c5c50f8928be2fd83a685b3171466340ad886210dc16c8300814f1dac40483fd0ff9023e18c8342811b100c64d408b8ee2321a033c7651ba20b845344065811e0234045852514ca01945288121145e019c3e287c70b6616dc6758a4880cf29940568a4100ce1ba43818a330712029c668425d868630cc12e49638632258a52ec02101b1296668a87ea8a9718c42a540ad815a29743748a650e061bb437d8a3314b229846538c4e814f029c10e4a698d461b3a52eca6500ca29443e387c50b6616dc6714a4586f639e24a6c36307ca1a8c37882270d9e25344a488c5131a34b477440ab90261eba053c0ab014e0a0c100828094770a0c140820104391a0e23484ac815b28ec0328a51015a029c53283670f8e1f2437486ed0e0216cc2db8a59148a13742508a48815317442d540698e26310a032ca65015201940568a5d148a176434c86830116023c6908d350cda29540348d071eba2902034ca5d148a176403280a9015a1a64690808f011634d43368a5500d212846328a5880d31a0c6898a6114ba29142ec8065015a023c69a8a5514d2029c0348d6109ba13f43cd873d19d9348634188071f0129765328d2114ba29246838f630f8d317618c833094bb348452e85bb0bb631745174f858ade18dc6564d139a2629a2690c683148229a44068d209f03348453446838d0616cc2ec8a651f022912032c61500c93e0e3f681a30b3d3e067b187c49eff0d9c1a24f7d99ce17aa7bdc0e10c7e167a7bcc3831ae530864878bfb18412f4e1f28bd29eef13ec2fe4d35815a02a434c864314ba2922671c36719c60df469a8a489eeb0af42174f7382c20eaa7b8c9050aa53dbe4a386cc9edb25244c68cca9ed727042184f6982c2180a7b3ccf10fd534a648b88bf17a5328e2b78e371e3d29766948a5914aa328c37486fb14c229745344f65827e04f406081089ec71c0452a4d299a5229527b0c6c10f7a0cca651c58d015602a4053808d0116023c3e387c506b216fc2dd8a2f148a04fc09e80d30a4a04241b88375148228cc3898ca29ebf137476784de9b3336642574f5d901a3d72694c6ed0f8e1f142db8a510d0634a47aeca610e8629a24d7cba1135d3d6e418842e93cb0d4c4f283509eb3103c3c18804844720b4487885d0b3a168c3b187bb0ae215cc111485d905a243c42e4d2b8b7a34aa73fc65902ba1802716c5751cfd1b9637282e90f5917ce2f985eb033e05bc7164f57927a22d476386c09eab159c2ec86969ea71c447a8c23d0dbd3d3e20387fe9e9b1e1c7a5c4050ff93d2651d801b003200744b74f4786261eca33ac6750fca3bf633887c88ceb260c41887c90cea10c2771c7eb184e066c16d8ba69dbf159c40686a09db3018c4ac874e9d1b1aec7634e8b9db21802738ca2f0036007400c89329be70c6477e4ddf86320d6c19f49e1831a0362009c0131ce127760098e8a84bf004c12f49d980263a32049c013012527460098dde8123004c04840438026010a04ac013012901160098044939b004c6f940478026011a4e4c01313a101de0098076937b1f6431b87e8935b177409b49a98a2213f24d2c18302c5235e15782d08a5f0b1c15340358c5a19ea019c2251d2a1b3a018c38307ee35ca013c20f063a0cca00bc38306a900560808350802726b401a89bd13ba0d642d98027006600c400b801500260dc41ba837712e226a44d2852f11ad26f60098017002a25a40098017002a00d42d9896d139a1d0c4ec89c91e8e26a477187c70e0226f24e4c027002e005400989c912d227ec2e289a51dbe03e41c289e08eb31d644a14f478026))) (q (ReplayFast.packedGroup 6 0x20b45dd889d117629a4368833f068600cc12d832f066614ac0d182bb084e05dc42483cca02f019430f862100ed40562da8caca0271fbc808ccf114d1336e30d86028f6f1ee43db862d19b5403e8078b7b0fa62d0a807c7cf0fb22d02800cb730f9e2dd2153c7350e5e0bcc153491b80ca006c00c801d12353fee29c846909f93f3e01184f705513f2603284f300ee18640a9860097d31c4c5f44fc781fe0d5a7dac787100937d60d88fb4974706ec807443f853a1cc21c9cac1087e16cc1c987c70dd22e8c53785c50b7e171c7e48ab715662ac47e782f91572310c3768aba97472b0421f83930f8e16cc5d18df51562170438386f70e1616ec55b8abf15762a345598f3f1f9d37d65d18ac1087e0e4c3e386e90b6637d47e38ff69fd30bac3d64fcf8a4a3fa40db85aa9f8f01946218bb118be0be40dd8fc69beb2e8c560843f07261f1c37485b313aa2ae45cb8e790dda2afc5468abb0ace014479f84df0a4a16240db81ad026d2e8e560843f07261f1c37485b317462ac46fa8f9713aa156c55c8e790dda2a3455d8051093e13726facac1087e0e4c3e38ba315621ba42d985431c2e3f3c0288abb0df22a325d1c6e90e0e1bdc2dd8abf157631bc55943939ff62b045d1809901363f245378393083e37d40328ba30132026c7fd8393083e2b047138fc914de0d642d98c7500a227542ad8ab915861d0c55f871509be162423e813f027607841a68077061e0a021c9cac117463f24537809906b216cc1c98e251fea40045588051093a16a470b900b8e2a3fe2800cac11f9229bc2d985c1156e079432585a915722b0c299869f0e86203455f439395822e8c7e48a6f072637d655885c10b762adc55989f78c9639a21c9c3f7155a2b045d18fc914de0d642d98ffb158a0f6c63a8ab313aa07942ad8ab9158627dc29f8393069a37d24fbc69f0d3220343038615157e402c4fb43939ff62b143ed83db0c4a19142a187ed156a1b9c4c4856f157625ec48686a30e86328c55f8edf0c0e1f941c985ec9beb156c0f28139027a0d4c06985890b0e014426a86991dbe1c646fa8245012931d607c8c749f9316cc2e285bf0b8e2adc5598ab10c963e5a5d1cac117460d642d98ac11f9206ec0db81ad0b5604f455985bb156201447138d671c493f2629282f105f22b0c7e48ab89f131c547c44ff58b662b0455989d50b76079455880511ec93f2e06980f3027110fe56087c5087e40027e3c0f304bd10fe21f82f91f8e2acc56087c50dd21f247e5852518de401a7e5cac1037606dc2d58fcb14de175c7f14fcb86fa0dac5578401155510fe7e58fc715662b043e286e90f923fd455d8b910dee1be45588a8d087e15748088ba394de0df41b58aaf17462aaa808c3590bae01448088b831556399c07c81bb030e04f2808cd7d06261104140813d036e29527facfc715662b043e286e918863f8e558870115713f2e7e38ab315821f1437487c91fc62afc808901315763f2c6378fcf0dbe3fd452a8aab036e0dac2d585d514dd404e56087c50f923f1c55990111fc62afc37b8ab10ace10fa808c0651fc62afc56082f91fd2404455d86f71562174c2d48f8f0b55404617c8fe906b22b043b98525036e16ac2d885d50db629bc1a9900d86d62aaa7f1c6e915821e443838b911562310c2e982f91fd22ec27e3cfe3201a2aec5618fc71571403e0d98600a01b4014560500b956a25e45fd8f1e9feb1ba436f84011fea29527e5cb831f96389a7f1cac10f8a1f2480186e9087e402c55b90070a8e2b047e786df0dba0bd429985251fc610046278e269fc706cc7fd8ac50c5a2b045558b8307f62ab45618de3131e24c401a8c330c0e3f8a805c6e90ace2ac437b870b15762a346278aab170640264068d7c887f2b043e487c50dd21ea43d6843f1706389c5558c4f200f2aec802ccc71571400e5609001957e1bec55c4ffb95821fd43fc87f71ff6194432f853513aa1f143748fcf0f522e427fdcffb15562b047f68b830f8e400455f87f50376149417587f70ff21ba43d550018fea3fec5558ac11fda2e0c3fc8b9b0f8e2aec3748fce9fff223c4434ffb882a104c29247398e722ae23fac7f51ff32afc4f9c9f315853fce0f2869e8feb2b047f982f90ee21ddc3fa8abb0a4a101c0d68415155e2aac5c18ff9156e2e543e385b30dee1a7c2b38ab09ff32b043378ffb0f913fce5618ac10ff6201c4048ff91ff63fcc20a8aab1ffb2e0c3e44ff395861fec40388091ff23fcc2924ffb956e2b042d985c513aa17042d58a6f0b522ac407b849d0a493fe65578ab707b62b04209840f15562ab45c183211ff222fc1a087c901b616cc2d589d49ff30ecc3ea897b119e20cc1cc86070c1205047f14ff38ff620245578807156e2b047f98ff915563fec7fe8ab10b822e527fecac1093a27545ca4ffb95821ba436e8ff69ff32b047fa8ff795761bb455c4ff58dd22b0436e8c4f093e2a343858ab09fe71fec4048aaf100e3fcc5558ac10f8e1f141be85b313aa399c5374ff38ff620245608ff197061f1a7f7c7770ff53fb620384050a493fae71287ca9fd3192c32785249fcf03f40484fe5836e031a13ac06504ea014a7f1c60115693f863d48fdf8a6220ea7eec98909293f6e1f58321068d03be07780909f5f1dbc7d74fd9837206ec1a84fd7858a0c527eac68b0f5d3f4e11d8c9a817b) (q (ReplayFast.packedGroup 6 0x19ce3398b5ca22743fc5bd46738e862dd2155c80d0f5d093612682ab0ce6133c26084cb222613e439790710bf9444e04c809b0842107400f8e8b02c644140bf8393222a19543229112a22b007c2d48699222743a48888237070636e40828352a2230024887caf5221b2bac39e8aee8feb1fd40768fb6a2171d0c57851058302058a876cb89163a2cbc2da8b4c8feb03b457a467381320934011801f08fe01cc0b18e8a8557093404d8099003e11b432d8bb70bfa3a2c27585390a7a14c40a0816300e206040bf9105099e13442d486990fea1fec88390cd05560f6c37487151012087c20b8207069a26b44f590e5221623848768aa515e62d345438b0906da19ca885cdf71276233c8688aeb22130c6c4f151078e1e4332882c02308fd440e201904aa203133c26085a8a1f324f44a386c1199943466a790d0999b2d545938b53162a122466650d18d821cf455e82131541093686886e921f2195429d86451a8a093438a90f7a1e243ce5c487c4849b3a2c87c853b1a8a1ba4868824d0caa191429a854302b20e8c87b90f2a1ff1f3c3eb8b6ca1e7026c01186e921be01d423f84d10b1243ca87cd0d11d1609340ac83a300461ba42fe84eb0a7213e429e853108fe133c268871521f21a5c40690fda1e243ee71387c6a1f301dc011847f0b52162487990f787ee43d673990f0a1e7026c04c841f102607ac3d782cb040e0d344d689eb21da43c65b590ef96b21cf45bb488391062daa867cb550eba2d4a126ce8b02b2026c04c80230dd2103432d8bb5176e13ac29c853108fe133c268870f0e2a16a46a7824d219e438e4038696a19f007c2068109004611fc1fe83a307b611b40f585890fea081c4d6820913d6433c871893b0d822d6454e8e25104143b671387cca1d71f145ac50e99bce2dea873d0e121cb1f145bb50e38f8a2d8a870c7c51c01437e18a80aa80672d6c5128a6716ca2a9c56e8ac3063200ca86ecb7b166218b45a750d7a1ae2c9a821c7d72085353e6a78b550d562d4a5b7c7cf0fa22dba868d0d109f2433286dcb2f0c5a2d3286ccb7d16b111c65a8847116f1435e3168b44a1ab374c55850d386e22082868cd452199433e45f87c515b62a1c4b18b2ea19b288c7b14739957e1ce455e50cb96b243265b8874316ed431e1ac836106a63d22862cbab067d430e76d891ea18301dc279872ea17f0bd420f50bd8362031408450bb80e601d41eb50b9901a3fca839c01b20e53af64068ebca16f0c1c85ac3ff08a942ce1898711050142c67458d4d0c0542be3b6876f1f5926be4d7872ea15b0a6c39a4c8f8ace323a855c56f0c4e16dc2ce50a98ef62012853c0fd0b6142963bd8c42a14716a42d584a901ee3eb24cfc1cd039e267a850cad9213f1d0c56e4e43828a390a827c4a1209d427617a8248a137383c56e509990121ff281fd03f1655425e078838e9f8f091c1ab8fc70b4e380a84ac34d0dcd424e07c838506a9424639d8b649f2f173c7cb508f84760d5a846c23b06a9409e3c29026a11708fc5f4508981ea0d52037c77100dd41365969037164d3f1e79a83571f8e413483f80429e6b105479a5087878610c2842c387145604da841c10108020d5a840cb5d0e862dea83fc4a70dcd41f61c18c0ea0f70fdc1d35079847e0e0c38890778a563de283ac6870d0a1eba839c019003a2592838c54303760be400d506f81fe16c2836c4a900364172835c7730eea3eb2834c2fd0f5d419e4458840a0cb198408086db0b61418e39e8b52a0c31dc44048800a0bf13ec1534f5b9eb6260a82ec4a709520064023505b803a006400d8972a0b31ddc7c35041876619cc82088e0a0af1d0c5b250558e7a2c62829c73b1635414636f824719d9413e38986e0a09b1e143c38faca09720543fd5049945604f27e4c6491f91411e3b783090f593c163b08f049fff0e146284ee3880e1ff26c2c7a505a11b2e30085fd02b213cc03b425387860b5c217832f00d6094c1178fff042d0ae63e783e50d961ab415c42bd87861f3c471897f131612d42188ca9057a3b8c0ba8d84987f10bc61f832ea08b411453a836714e141161be836b15913b163508ec50d2d0ae61e1835b06321fac4c58989132222d4460897b10620cfc1a08ca900d60cc41df81790a1a0ae2821c75d1a3a3312820c97b17ed40fe39e8b26a07b1d0c59342a18542006a81dc7a30d3540e61e883cf00ed40de3a18b30a06b1cf4595503387ee0d3a4aec7eb184e25727bac2c31ee940c63b6876f003140be397873505e61db43ad4bf78bc6281c5fb502da05a2a7437c8b52a05b1bb43818a9e80cb2d6c3818aa68027019400949dd80ca277212fc06504bd006e032801a8033019400c401d80ca0072029c06500a5013e032804e97c301945f0407780ca01da815c065074a0e9c14e815900ed40a63878773204f127c370502580ca276400c801d0036011c37050238ee2022c36e849f14a933a61c38ce8a043019430e861b00ed407e1a7812b06ad4076167821ca0370e1c72e501986de20ba0fec065003a07f26a9c0650cb619746a94e1980ca3864330865f0031386603286610cbe006c70c89689f1f1ff47c383569b630d9c3e3489d8d361a7c28b856a8eb7019400e875a8a5701941a986e31f1e1b7a213c60517f217f41e6c1851be90aee0dd8db080670d7411386f10d46084c36089391282) (ReplayFast.packedGroup 6 0x454c56b8d651c21454e8a9873d1c1e462e1ee8b00a31332443f2873d1ac9461e51387df2312238c8c38af5169e2c2c5618e53151146264608feb15e6387c56d518791a2238c7d8910922a53ec67d88ab68ea7461c3aa875316bd461e5b0875d16d102ae2c180aaa30b0bc417582d0a307103c32d801ca30324f4360917f8f8e45f65698361157145ee14e8734a2f3310402051778e2a11fa1d1c1bb074545d632b917117c21fea8b9c65b0f0236ea69dc7d101c634ea8b8c6570b5145be0db8faca2231f547a99111113545b6579889b158120861b48820830b008427d8184a2d7186403b516992f22fec3e287eb16f1108604c8420a2cf081c0494ff390163fca8b1cfb715e945865a78c79166145763e290ca9db7006c76d51119d560e5a7a9c3b907662aba76dcf950032430a513ce27144e2c226abcb6516ee20845534c9195d620cc58049d185f2355a438c871169d108604d842092b73e54220c01d003600644ad441d969e16dc59843a3813206cc6a68604830b0614302424d8e7a2a820c2c1850366058a055c9d117461074220915d077e02ac12686e90746133c2688479012a32444b9866b1267010c04a81fd0f8a1f1c2df8359126604f429281e506e23422648c3bf13990e8e50f83a293a32e8c20e844122ba0efc055824d0ff2195c32d8647174245844b4444197461074055824d1eee2f6436585fd123e0a7450f84cf099627443988047008616bc04980950dd207f48ac86990d2e11043cd881093a30934055841d17b23ddc049809517463e54365829d1eee1cc43b58eda87471cd41d18602887b0064888443b9b92006220ed15d01562e8c8b1857f0726107421d8f5300311076210841d0bfa13e452a891b1f5a41cc1a98383087a002221dd15d049a02ac5d19163083a1ba48b284cf09a2132c23c9157012a010c4e8905b087607f43e285bf192224ca8b2ca1f0c06058c03882a6a2c7457412680ab17461ba45db8a55003a00647d6804717f215fc1c981fd218e458c3239158a2c71ba47dd8601143e058c265817f0d3227ec3e55161803a00643749158a2bb4464055514195a60dac53f5111812a25a43e285bb0b82416c3218ec094cb2f6453285fc877f006429d8f6884a70efc1294ef996f2456c3e3443d887a3be287ccaf315820c6c1cc50bf8e762dc2789c31b07620e621a5c137069604fa1cfc09b082d02ae12686e9174602ac858816114ca17f41cf83f907fa3c4c8a090e69e27195489a439f81560934858816114ca17f41cf815907462e8c1ed846d0dd244448ae841f1e2642fc04d82eb0126119423c847b00ee0b448b082090c4a1ba487c91630e722e3c89b51638e22086a87cd11321f243c28b0c6430dce450c8afc8130f5e1c5a8aec40f176a44d28acc9fb0f894446204840d222245063229135803a4412888d11121cf439c4e8847921d9444632a8a551f5a45541a94a659a9a119c04a40ab81564332345c5cd22a102ae5d19141226a108417c8a6522220bac055880d0f5e132c28a847f00421a2c3749158a2b72b7c1b08ac4a2b32e8c21082eb2162058c0c1845722ab0d6489b5135a22202ac5d1824d07fe45543229134a2ab02ac888880d1eaa287c2fe5111a2221ba4878913707260d8484d5111815645045d1824d07fe45542bf91570dd243a487887c517121c5488889d4a2af195400e80191399455687483930bfa444438a8a1ea2a71f1457951518b5616a47d680ff0946011a055c0ab219945262609148a29b130423c8be501fe024a055cba32282107417c82eb14ca026c055864305ea453437490f1226e0e4c87e83710e2a2bec57c914f9ba62c0a8a6c70f22921b9a055d1430155452e8318b5e94cb026c532514988ca12aa8a3c0c50209450612690b10366450432d87f90fee191c8a1913505d645163d790cca287132c28a8568a28342c412685fd1a9a144429e8467013611fc04a82af02ae01dc3fd90cd227f1e9438a880904360f4c168513d84360b4289dc019004925b6861896c971f2e3c56d835b16112e3e5c18b8ea27323043e38cbb15b544de3e390f0a26b0074899c019220b256c7ca443b887a10ea4f1c0c32209234e4f188d30f811f7e6fb8af50fbe2db2898d0e901da44445565127818a0414882813e887710ec35051258e862dc27c9caf515862c2c4be8aa699ef14543d7424d849a2e8c00d911919ed3d8e58083c3157133de89390b1073e09346a685fd02b22e8c00d8409081e0fe417582f105f2008c1ed86e91ec63e4c67b871708fa01dc10c82d09f271ba487891251f262c2c6d88adca24b1ba4891c71521f93e4e878847f0a2a1ebc409864321c23fc45c34f63a24e09345d1801b08121ba47c9870f0e263d8c700ce731c013e4e893824d1746006c8918d4d05f2008c23f8075224a3e4c7b15127849a2e8c893801aa25f2c7c5b28dd31661449e88c809705ea0bc48938207003e42c40b18071043e1c54866512d83c601da893c0970046007c23f8073224d44ae39e8b5ea1f3353c89587ed21f2262a895cb2122533214599512782c642c2892c711043d448e17a9121853e081a683c40f0822006a67bd0e919ee288c683511fa08a1f1a72fcb711cbe2d6267bca9d16a62d545698f2719e233da889cb6f2225447654b8a4515f5446e6ee87db15e9446617c8fa0a22f233c4f1511596f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec4407d19900ed1fce8a3826b0dd21fcc3fa871709a2304c4078659037206bc8658589135a24ce4f587c4901f09ac8a387f30fea304c8b9880f1bc2371c335480f84d6451c3f987f50e2e133c2608c1322e611f4865880f01561ba432a8edb0b5a38bc03b82970e620bdc8ce87c70126453407989329c5f09ac8a387f30fea1c5c26084cf182645cc40790cb0b5a195476d80ab0dd238bc07f80f30f8e447c1ac8307089e062422a4e2f84d6451c3f987f50e2e13042678c13219616b42c486551db602ac3748093129a38141388e2f020636e40ef91a9970a1f1a8d3c21904f1468e14b91a301253ebe5618faf157145ce609826b228e1fcc3fa87170996130426884cf015645cc8b8865d0b123b6c8cc865d0f06253439787310ffa024c10e85fb1caa0b9c40a80c704f2326c1c48106a34b1e0c70e51a3846a081a8cfcad3233e2ae28d0cad9157e467e1b08330a31f1e0c875c94d0125304e13591470fe61fd438b84c109a2133c05586e908fa463c86585830b1216a42fe860109f243ac6098df5197a45944f5519d8432081a8b2c9ad02760e240f550eb812e1e3480f4c13901e054c0c1815702fe25048b28109012626b44a689eb05da114c8758b7716e62d948228c12a1d743ac3e29124a31f160c8c7519b8fca1f547db51998f06465e14b8730a3270574048518fa28e1fcc3fa826b0e2e133c2609171099645cc26880ab0dd218042c488050f0645940d481b1135a27ac8ae51658876430e7ca8cdb8036430a3fac7131b7e287c23f84410e5e336c039877f036a3ec23f9d14704d61c7438c84c1015645943fa8dbf1e8619743f98eed0e620bbc6715165a28e09ac38c80ab21521fd28a3c26b219925064a0912d84760d3c1ab8387228d42663c3823d0dcd381e40288bb0bf924ce1ac8e07208a0c1c22a491b974a2d1245dc53d1a990a9e57083e5158d09ae2c182a7117609ac374891b001a13cc50f9177099e24cc839c1dd1dbd24ce0769098923722ec13586e920e61dbc818876d215e006c48d8047008245942bf871517ca03b4499905aa0e70a9c45d826b0dd21cbc2798a1f22ee15fc265909920e603b284ccaf3152239bc556509787720e6a839c80d1dbe3f0e605912c929b0a8439842a78b0609ac4a691770e2a01cc03a85110882180c6f4801f054d253645d826b01561ba47a084cb0e1e25342c48d650f3641cc3248fc2a0e71ba48a98fc29acb00342798097203e18040dc8649018e359486f501f82a605746b28076929b407c3a8876f20621db47c390af20e6006c3ad8d211a12247c1ab894d1e91407e397873109f213cc150858907a6384404982e7052e1ebc03b881302ae180434681909feb0d5c1a7909700853f0e07690fb15e52e0e2fe8b830c053d0650f8f410e3522ee2c188ba9c2300643ad81fd0a4a26be73d891e917709ac3b580ab213222ec055826b135e133c26091710996384438a84d10ed61ba43978f0b0cba17ec2c483d307163fd47b28191020e43040638e8f1f8624d27fac38b037e07b409d80db1ce62bcc5528adb16122b041ee8363196e44e44714d659d1e024245dc0ab04d635944d784cf0996384438a8bb70ed6259c78587fd0cba33ec39885fb0b120f4c7fa90c11d1e0a5c79788ba9feb01c40c88e55203e07b27e1c91d123e39ec4b449af84d61dac4d74d559aaa3f0a6b2c70f1e86287c67d4b83836a278a135c0ab0dd235941358b83099e132c38a90f521e21854324864508fa3fd44068edf03c601dc6058f870f8e0d641aa8df521613fd671391369707359413586430c92185405586e908fe01cc8c7919321e244dc3e28359170e0d841b591951fea2e0a8caca790b7629da8c9c6e921e946463ba830b0555463e3228d4d0c92463c38d86031bea423c7d8518f8c0637d47d8824706ad09ae6b2826b231e1c548984e2f8caa19642d68a0b1f5a38bc4e6518f8dd2287c23f807319b637d4898871121ee195425690f10f8a322c6eb518d8e7a2d928c3cae30b822ba26b2c26b1aca110438a9131101a18548a9c4cf09961a5a6b2cd650c2a17f430084411a9a144429884cf0e2a026404d8f550d3205fc1e9807702c6007c10d82af1b0930e62e68c38a27f2bac1f08b00a1c3057400c4d6588821c5413591308883287c23f85190bf909ae13584cf0996384422084c122e21c5426880ab1aca20247858feb0ef2434618587ae9fd7196c32e895a9f6300640b14e118c8e201c30a86969acb35943748f0b0cba355c2c190b113c642f41c5813b13d643826abcb77154e2b741b48d569283276445dcfad06ad11060558f0b0c8e09ac26784c122e21ba470880ab1e16196c32e844101563594374826b0e2a133c260917108da3c2c3238583216211f43bc87fd1176024c062815706ae01dc177913e917738bc1ac90e113aa4364868873d12822bbc55088bb136938468b08b7684d702ac6b286e9143e11fc38d807300ea145428c8cdb176a3bdc2fe89e302c637d43238657003e006487682ad0ef20c2417d87af04d609b411d88091dae04d48708b5b16ca2ddc8228c649acb1ba438787110ee2287c23f8a2b0ffa3604402807300ea336c3d28807101243b432e8ed70cb605040b187df003e006415682fb0442091c1c5857f1eca461c8728a271aca22d47f58af316b22a944da8ac09acb23444718fb11aaa) (ReplayFast.packedGroup 6 0x564055812f08ee00743ba84cb00ea145486883d8899704a40198467001a1ba4301815907a21c3c38880ab025e11dc00e8775074228ac03b9039059a1ebc17d91430d0a091c32190bd0716162409d84ca84bb097456d44cb944e44da23bc5ff059a3802097c0230436380409783050f1a0b42097c01d0bfe0b141d241298066119c301800d07a205643748129099611dc38a8077025e008c10d8cf7003a0a5418282d099ef150c60590fc825304a401984670c0600341e88159004602ac374871b19ee40748788fc5003a450c33583090f5e3e1c3e3835904f2013c23d90391cba28ba7e2c5ff08f60c3c03b4cf78e3605640558cf71c0311ec03b4cf7861e17fc00e8295074917fe29a85430f5d04a601984670c0600341e8815900461ba43228643003a04a423b871500ee086c14a830505a204be81c90fc825300cc23383d10c060564011802101561ba438d83090f1a0e9480e90f10252431c517412986121ba411d82fb0f3a1f1c1ac835504f217fc094812f0d4128be8d490f08f1b0a541798cf700ed0f460068f1904d7378400e421f9f8a2ae2019c03304d602ac374878d043e424c2888fea843f087c055826b00661e346b283d11ed225b21e8c0ab04d628bc3c6421f84d600cc817821f22ee1444849421fa05e02ac13580330f1a359410f86e90e36132c1e84d659a8a17ec8eb43d1a12614446b2876b1eb21cc4700829d07a201da6b2d0930bf60eb414e82a30e5a01dc1e8818d1c0235941df502f806609ac05586e91b0e40bc8bb851123c540be019826b01561ba4817851120553fae84985fb23ae0eb414e82a300ee06348ef8feb077d40be7b4800d205e25a47378934a127180c1d087349fd706e40634f598cba058478883be8f1b00cc10f826b015617f430086cb0a2213e414e8feb22ee0e9414e815f17b20b3c3c6815f1eb23b6a7f5c03304d61b2c14e860102be17f427c80ab0dd20e945ec83cf059e38046fe8e050035380687d896894cb1dac40241e9846a0bea019c26b1c023a1c00690cd14ca02ac3748feb0e2a00cc1d2829f23c2006a019d0cd1fd645dc28a80750e2a00cc889826b1c023a1c3018159001a189410f8a651a9e02ac23686e907420f6418990e921e246b48e28655003608d417d87510f361fa43e3898b06b211540f49093230208248e951ada1e6431e40687c706b211543e281e523293fae1358e011d0e180c0ac821f14ca02ac374871b218e0e9414c8feaa18f43f4743860302b20f3c7f5c47d00ed3806866826b14ca02ac3748441218e1c5414c83a5079e43f256bc73d15ad2ed63a987e88067299413580ab235a057c86680330e2a287c5da801b0ef20a7c11a830905f500ce866826b14ca087c05586e90e36132c8f291ad02b20e442368feb0ef20a7c1d291e707b20c1417d82411c0200ca8f4cbbb011d479e3bc880921a147960558e0694cb09ac05586e914ca3a1c8f1cf6923bf25a449a8f410f8d431e2fe86010a22056403b4f41808601141ac836106aa25ba10fc26b0156087c6df8f451e82431c152801b2243057c1d64f418e1e1c447a050c7843e09ac7a28dbf0dd244843898a1f1ed200344b48935008a010c86387c6a243087c1358f450dd244848ef8161077e06e42c480c6a2432f644b6421f84d643343878441143e003437487111ed2477c23f8075043e44848f0c6550c8a43da56bcb6b157a360c56b425d965e2b045528b1d16b22a1c18c821306ba0124071825ca3bf25a449a91dd9cde24728edc53f0a861b9a890d1210486006a848d09116c1098e13182faa3b32c0c1f28ad4a3af0a941d64e0f9c1e0f948eacb010e7a2c128e9c01b2242381417487aea243448400d51d1962e16ec59450e38c8e438a860c76b218117fe2ff81048ccf026c33351cf848e0d3a8e6cb832162353404c89e2a397084c3ac487190e22d2a614cc2910653d4e6ee87e51ea62bdc5568ee715c1358e1138d62a3931f947a98aad19522b827d7cf531f5e2ab28e3c0f51f59471632185fca387189434d51c1869e049c1ab5195a32a3afc2df8b0ea37f2b8c1f08af8a37b21ac55f51bb818a010a74dce9b15ed46e657683e1160517fe0dc85fea1b7436c5bc45ff836217fa8dbc6490c02407c0d4879b0f3a1a7278cc4f91e3146d61508206a367010c0228016a3632b141b88b0ca35f0b341eb516789f219142fe478d8e623e1c8b3878ca35b1804301865b1a9946ae1cb9173833e05328a9c04f071a09e28a6c39b07320b74147514982a601da84bc7d5212d451e00c8157101d3ebe1e18ae09d930e2c09a4e2f84820d5a4bac32119c91fd60ef81368fe725d452742ff95e62a945b18b7116120bfc56d44cf86422b6a225cce31c062722060c0c1008509ae3f9861504d619242208601099e132c764426b84d6451c3f980ab0dd2112c32287f50e2e1c642688edb219638bc39882f70f8e0d641a78faf06c242868508ad29c5f0bbc17380571b2a09e26f0c72f05e61cd23fad1470fe6112c3218645229209ac3fa8de10032006c43589349bc31dfc3988c1385de1b9a225c26b228e1fcc609861501561ba422091530bfa180426784cb102213e4279869902fe079422580771bea3ec41a882970e62432c3e38faf14e30d841bb8a70892b2bac24a8ad2982718543238bb7088217f430084cf099613cc34c81a902fe)) (q (ReplayFast.packedGroup 6 0x304449a830f053a00cc4d886e9101a0f3c81b827108ae113c0f283f714e21f1a6cccf2b1fca00626b2c4fb1e3a4604873473589e61cd267ec237170a3192608d181003526c62b2922488bb066433f4131920a48da092c12516b22ddc6ff812516ee1f3c0198aa516b21c6c56082131b7626c40988af301da0ee418d85d90c2a48c42c5898b019222d419a413193621c6c0928aa516b22b041098dbb246a2ddc3e78b630d46298c4ed84b1026240e45a68d991316262449e897b19fa1d346d6874b00c623c4017845d11d60c6481583f715b526c638d8125154a2d6456082131b762ddc58490d106da304491f8af3026242bc5eb866721be19ac0dd81b91aca26c286fc81309f21db42ae85ff0e660b1486f4bd797ae3cac922876d0ede4784923c15f002549166fe8d4112d12f5e205840923c213e43b68bd70e6542be2e790af0cb2195492241318c2a04c48b38649248b46048f04dbba46a2b045bb8033154a189409880ed21b62bcc2e78dbb215e2b6c1ae9247207248ec6c39244a48f2b04868923ea15f42bc9055245a3ba25a4921c1611e56305c1d6865905460062918c7ed2462015457952318ace489c81c92310fd949066a28d8709e640e291fcb0914c628844ed8adb19ee321c45a82bca47b1d8c24786cca4770fe41fd91e09b771db42ae849d1b7548e6205840923c148de5d38553038e19fa8f1d0210d95477627d91e2824b1ba438d91f9246a049487d91dd01da2a4481c8e7307ee40aa6ccc7ed07b636628eec6e923f2049487d80ed0f8a1f1c739837506fe27548bccf091559366691a871da07240aa092c0330e361ba42b385d90c2a04c48b3858b0c861924092876f0e3a4772092cd99129a1cbc26b84fb0bf6014c0929178a46b13cc2b1847d0c36146a919c0a1014610d2918c3db205504c62ec861518063d5426591671eee1e6c406817f035200cc09881e7129a162c0698046a45f00643ad522d877a391a481c9030aa5364e81c8d92a4571dbc18583f91faa114a914c751087d489e0199224a15f040485785a90b56127424c80ff129a40ea112c2250eca29a2912c4f30c2e146a911cd871e3a46041d581b300354886279851a89230a6420491ea88bf117c248521f901a48760f28c8ea42f06a40bf81e6a42b159c2e98696a3f31ba48fc86e9242e485290dc8f1005d486630a8f54a42f1cf454e8e6f1571485655e8e6f154104c660185670bb2185426581a902fe00cc0f384d70262162a909cb61198a2da230cc61921d94846324860092a7254c4c6520f8b762e4a519ca33151148360788042a41716c426385aaa413190c30cc5b30b52399c2d586831bae17f430286191be9481e55b836115a1481655883611595480e41489070975480688c91e0a3ff0ee418d839686ff0dd41bf8a6e897712ec25e85070aa9439659885bb21c947f60a090f8a3f739bc56251f9954e39bc56151f7a07241ea67bccf716f147d68108600a3e705641ec4d9b9b3632a21dfc3bf17b147c632d8feea3df1ddc3d751ed8816102400d51eb875a0bec0af801aa3cb44640dd91e0a3c712642354f2b82c23cac5ec40139d96004c1d34baf975e02528eec01b0032477429251e1803207f28efc01b003a006482d85bb126d474e88c8d92a2d7185c8b551ad8baa42e28c5c6830b6146063b78eea9e6f00747d68f36a2ef0f1c3f251558eca2122181c84911520c0a693c75d1a4d450e27a801ca26f207c45151278baa448e0f284caa1ef302c03b50f58dd243ea869cb65154e2ddc58590d3158524962af8c0a904325bc492896910422472873c01d02be181267ecb63154a2d6467e8ac0a1af2ca46328b26a1a32c241e18ac084bb09741254deb9bd63a6a764ca2b1d91431e3488452a1331a8c4d549a5934a2d12849cb190b822d2281dc047008616ba81bc31120720b42817d03716590976177825c8067160c0194feb97aa2c2a7e2c5f71e573b2c8104e0185320eb2517d0d7134b1cf45a4471d8c8a192400e40aba0aa2c52019c03308ce02ac2fe468786260e0c22644cba0761a6223bc38f06a102ae05586470066119c32b83d108ed04be8768cbc8253462c57540ab8066119c1e890cd015600cc094846707a2180c0108de902fe00344d286e90d0e448c05580330252119c00683d10c0600844d28de902fe1a1c038846500461ba438e8711145e204c097809b0eea450c2654a2f8c8a00743ba8e3121e91c76374871b21e244dc1ac87c50b662e141a8834f04da08ec8ab91268d0f1a1c79586e922a91a1e406864508a60c2c00e46858dd246a223dd0990e3904a6019846707a204a432b864708ef1ba423c90f684bb0ba41684129825200cc23383d1219904a6019846707a2003430180ab02521a1451787110e1e1e943cd847b08ce180c1d08a2b001a1ba481c88130c8a190c343868d003a0bec1108247071611dc2c4813f04b928be34287110f4a05643748a2e99ef2b6c1f28b08971b2c045ff8ad2945f11ec011821b004201dc1688295003a195432290e68d0b056434283a10dd21e943cd80ab145e11ec81c4a2fa1e2204c87d8a2f0c8a00743c6c23b05f51a163d2879b01561a1438a878d003a380414a826305a11e3637491e08d0b11e438d44cb8f5e0ba43734477a26e0da65c6836706d22a4a097c01d062a17fa094c1290e2200cc2338603001a) (q (ReplayFast.packedGroup 6 0x10f49218a7712d110f6092827116ee1f3c0fe898912f61ba45b18b590d46262c4a3803319b209dc21e876d0ede47840dd8ee0887b04941388b770f9e07f44c4897b0dd22d8c5ac86a31316251c0198cd904ee044438a8b1d1bfa25a40b08bd91cfe3da460b843d09e615a491d830922bd09de30390210fca0c3c1d7903683fb04441388b770f9e02a409287150fd21fb43a883db248a058479592431d96199c81083bf00663da40dc84f3188217844c241118dd2049438a8271163a02a45bb87cf16c62d643518fc3165e044457981fd131626244a3897b119e1d2c4d5875115e619bc53189db0bc62b041dc831b22da1d34611862a83fb1fa43f681691bc61d441ed8b09108e2b6a088c1250e2a09c458e8b631f862cbc244861522ce166c37480a916ee1f3c5ac86a30d6a298c4ed80330222262c489894718ae26ac66c82210ea207f424185a301b62f7456d92391bfa26141aa896904ee41d479541fd8b663afc2c58a8701a637f4048809303f9044656084890c2a19bc5bb87cf0d461ad45318a2104a21e443f487ed0ea21d941ed89850b66176c3498a871612434467b836f07d2210c41480891246241c457897311c223e448884bb0b4604443a680ac92e719bc5bb87cf0bc625ec3a58ca90c26059c5eb8df100ed09c609287150dd209c458a8971162a2d4c7e18dd3164d09c609287150dd227441388d6f131626244a3897b0f8a16cc2dd85c112e643b46eb8b4f168e1a8c019861918221964303858b01a633646cc89cc92e71ba43e285b30c2a3f0c8ca803320be162c3248b8301a6366427d89729bb3315c06d8221002d35be6b78271223602a43f683db13a2049438a86e90f8a17048c38dd702d2378c57f8ad1071237626b7c271223602a44e881250dd218546b787c49f4b2ab40b48aae9be30c3c83a4d6f8fda0f6c3f487510e2a16ec2e38d6f15ca05a46f18afb108e2e1a6b7d2090c8637c48938d6e84e3274409287150dd209c43e287c70b8243b46eb8359156e0dc41b08aff1e0e2b4253bd1d702be3662138c9d10152049438a86e90c2a166c0198fc314ee262c4a387c50f8e16cc2dd91d1232a162c55986a301a6035c1b8807719b22bec8db827094ef1c543748a771f4a1f127e1c6150c8617348184fa58c2a16cc2dd8b31238a1a0c6cb4a778c2a00cc2cd86e90f9e1fa43f6875107b632bc4c249d18152049438a86e9163e27445588a770f8a1f1c30c85b321da375c1b892050cb203e457c8d991d3a455a53bc71515621f3c58b86a30dd218548b38fa51316251c01987c50f8e417c2d983770c8619242c58a7723be36640698cd901253e9638a8ae30fd21fb46f1875107b646fc4238aca93a3049438a86e913a22ac43e287c721da375c1ac8371240a03e46288af89bb343b472e8dd693a31c54374859b0f8e2ac41b8920515f20fdc38e46938626203481c84530d263f0a4c2c58b20561cc481c8fa4908f0e0c18987150b36203422a844f03c607740f2807721ee013c167855f04f208ec4ec46cb841e4532338c74d2459166e2b2922681531b2c5ac8b771bfe1b2c5bb8b5916c61a8c31281250152166c81091f51eee17f4279807702a6055c6cc89688b372bcc56087cf16b22d8c35181250e2a298c51089db0c4a1ba4158830f13a200cc5a686310c66166c4bf89470e96336442386110ce2437a423c979119a25fc45a8981169a18cc31890db05620c6c1dc871f0f9e2d8c5318a2113b618946ec90df130a2b6c0918e691b46033c0e5804f06b20cd44238209028209e43028c17047608dc4ec8683214e25a24c2c31b07721f3c1f589851ae247fc3b2816b01120cd44538eb29bb32d341dc87cf163a170c09183eb130a37648ff459b8c622b04579831b0f9e298c51089db0c4a45b4303860f0c0248b48578141222e2622054cac116ee1f3c5318a2113b6189438a86e923c60c3c5eb8d65206e2b6c1e782cf06322c2467b8b8f057a44e446088eb01b6166c6ef8b2f044202a48a950df907a391c424876522d10b8653482e10fd542be3e786310c660ef4916883d22aa1faa81bc29d1ee626c44b446cb8c4a049438a86e90d962c543e287c70b7617042e38b27168a40dc53f46cb8c4a049438a86e90d962c7c3e287c70b7617042e38b31169e2a2481bc615224e39a45c246cb8d96049438a86e90f8a1f1c3129036a0bf1ba43e285b30b16186430084cb1c56076c4f150378e7a2c6455e90930b76171c1b8861516562a0c8938b04a063471434185a89fcb025427f46cb8d9600cc31286e9204247d42fe84f31eba32bc2c54d999e3a366400d4dbb8046417a6ccc76f129933f658f8d9d169d336627d8cd908d51b2e31286cb13a2049438a86e90c313046574889b156d18663e287c70c3248142e0920693a301c403a861518063ddc8db81632062465c21d49b184320a6c168496b8712079422b46cb8c4a049438a86e90d962c544b589719b3a2d124b5d1e300ea359430a91b717b2459c608891e926b13cc6a246cb824a1c5437486cb126a2c5c6ce8b46926b18948f1829d00ea24d410c919d206e33f249ac62523c60c3c14e80751aca24d40b08f2b1ee618141e782cf09f2204c2b487af13a240c46cc840b01a6093c8a9493592d6367449b46cb8c4a359437486151806459c5ec86cb02be304449a827117aa25c2138c61522ce) (ReplayFast.packedGroup 6 0x1ba41318d6f1b0a43d438a8e1107a21fec32e86471eb236648ac4e118ed61854810861b1c3a0c3c3d74d858152098c6c28e7f07a219746cc86470cb61dac6b78033025e1c547088d9904360f4c1e880931d7e3b848604ebf87a61dac8c287fc9cff1dac4cc4d858152379c131c0a90dd2201c7608e7f1d7d04b6049826300ee055c06a858b0322178409680c684c71e946c2829704c53afe3748ebf1d8202a440386189857053461583009e4f48d40498d8500ee3b860ab80d50b1606442ee81ec9b0b0a5c6c24ec18e2a43d275fc0a9100e1ba487a87151c9a39fe32b90f29c9b1dac71fc43f23c538766f3865b0ad137c603980752181379e3b587fa87a313ec1e84dd9814e02a26c4c019104135be32b87fa9acb101c32e88009a3b03cc0214cfd832e074a667cccf1e4d33660908ae8999b2adc2e28a6e98ab2ab41bb8a7298472a140908b4a982f0bbc102824e96fb1f6c5198e4c94d3015c3994a338fb638fa4b9cb0517962af21eac2cf059a09e212fcb0306e22aea061c56d09ad02a605491150152432c37480c304be0f54248cb7d0f890f56061825f12e602a486587170e321ba43e287c70b66285c8be805119de03e473381d90b5a3a7432a801d00320f5212fc0c30152432c374825f09221f143a1902f0b6e2d3a3a9cb470b6e2ca2248cb4b18f22cb212fc0a9018625cc86587170e321ba4248875304bd282e5a785c5151125b65a385c515011d4e05487190e2e432c4b980c309221ba42eb874315861f1c1b08add1cce03e432a86591d3a3e52248cb4b157e12440908a8489231ba42eb80510f8e0d8456c8e6701f233bc0d786550b5a3a7400c849907ab006c023425f8e8628cc5a740c392e602a486587170e321ba40618b5716b6097c59387c706b21f142d985bf0e7629fc30a8b5503ca01448b3917d027e04f406b80f51f5a0c1c1ff823b089a09e480e82cf24820f5a12fc6e91572097c53f83bf86ee1f1a12fcefb22fd030e0548a0b12e602a486587170e321ba40618b730eaa0efc3e287c70b660d6412f902f0b7e2a240f28051158604fc09e836115ba03d41ea898b128e00cc3758c550902088426b8c9b0ab60ffc7d643d581ea18543f487ef21fe0f6c8b38fad0476470212fc25f15120ddc56143bf8152030c4b990cb0e2e1c6437486250c2a17643e3835915860ddc1b08a8915ba07940288efb027a1a6407a855b1f5a300c1ff912c84bf3bec56e818186c22b0a061c9730152432c38b87190dd21d0c3e786150bb2030c3e287c706b206043f4898b128e00cc534858b04421cf45b48abf22ce0ddc1b08a8515b2034c6b3835319360ffc12f418186b2176430a87510ea606048b386430c9240bc2df8a8503ca014409e8f651f5a0ffc11d830705f6015c13c418186b2176430a87510ea6459c7bb8c030bfa13cc1df902f0b7e2a140f28051027e04f40c08f5d03623eb40608df5217a0c3411a8490877f2afc1bb836107aa2a12061c6250bb218543a1873d16d200cc8b38f770b16300c2fe8181018638ac279896d071207940288077027a08640d883be98230d8465d4bd7854a081a53bc3711571282e82b8b6092e702a486586e90d2625cc5ab8b0117962ae24b9c97316162b0c4e8c37118c9261616791d292e71d0c5838bd5157d25c61b88a6e8d272d8482b8b52877f3ddc8d18eda815302a45bc86e90d261c5459083bf1b3a2d42434c38307ee0d52423c0b701a10efe05486e916f20efc34987151642190c894469381522aa45bc86e923f50efe0548b790dd20efc5a886930e2a3674590469381520efc42380ed15ed0efe054869316f2203430a921916422b1443483bf151521a6374837719fd211e0548b7b0d2621a46f38bd9108e3ddc81c893512c921a60548b7b0d2640846f383cf053a35941d585f902c242b44b2484797b23ddc4b282a524451a4e0548b790dd246c43e34667853a0eaa2cdc2e70f5d12ee17883a6887b0c2c3b78fd4877f176c8914277803a3b02138c76f1c3907f63eb8d88833b0e0c5248a0b236504961d88371085d0446572831b156502a608890f10dd2049438a80a902220674889827103fa433c68e8ccc83fb07f48954271a1ca2c7a0fed0551ba640d20cec111024a1c543748fc3033a25c458a419d8dd23f0c67e87c50e7a424a088c0a9024a1c54374827113b628845318b6316b22c745bb86a30f9e1ad40888b4d03fa2bcc1df8b2f21da122421e898b1312244c4a3897b119e09dc3a588690b461d341de8765103a2b045d3819d221110f624487cf0d461ad45318a2113b61fb40b48de307b609dc5848adb122225146ec85a2877f09c40fe8af302222d3437481250e2a2c740548b770f9e2d8c5ac86a30d6a298c51089db0e3e178c2c683bf131626244bd88cf04ee1d2c3a683bd108a209c4538ac110e60c6c88491ff11d602fc0a685790106003c14743bf969a1ba438a8b1d0f9e2d8c35186b514c628844ed87ed02d2378c1ed8b0915b60e0c5058277128a29244b4803319b109de4bd874b0ce107f61388111169a1ba40928715163a02a45bb87cf16c62d6435186b514c628844ed81fd13162624489894712f600cc3a58cd904ee10f459790ed10d240542418ac10eca15cc6d6874d108220f440f884903de064c4b483bf0cce2f6221ec6e904e22d8c5ac86a303fa262c4a3803319b2)))) (q (q (ReplayFast.packedGroup 6 0x1563f380549d4f123c753430381460c0a880c01d1db5267e014899e9f8f1e1c7e340678dda019a21ec68d087908963788224a1ff16148e65085a10a04e2213c657084d408e38790228f6f16e43db4d658f06359273fc6531cfd3d667ac8bd8a12f0c6c84b4d978b9a365a0c2c1851eed43d63ea9108a16f06ec8c14fcf870642da79dc5b51e7531d62eb8c749f9717447e54deb872237aa4d4c09b1f9d119e23389a89f170e247c550e597262afa3f7c3e70eca1fba86fccc71601432631681fca15f02cc8a650a78a721372679c7b31b8615a25dcccf31771424e2568bf8998715cc6614f6f873e2012660c32106ca33026b1c3211da6358a798c019003a3eec7b780730a263cc2793c8eb057921fe43f82bc981b2a8c5788b6116ae2afc5838c0d1e4d41d60108f6f0c09418e0768aec92c70f6c4b14ea99d5226aa82fc2f5049d415e5b9875516f5415604880950126334a061c047012a030a81bc01b2275186600c8618a06b16ac2d48683079940c68678b5ca03f46345af501596be418c5b24fd586ba2b021e6c5fd079a18127e1c4051009099e1338b59025a43227cac405080e47827b7c53d09fd3c9e5838ad91ac62a8a1cfc099073d3bde20988048f13026404b87889d7f202c6494e7f90163d3a012cbcb004938468b58fc90bf936260f086989a6f031469b86050a26180266dc94d228e024a133ccdb025a099c05486e91c22362473f8add03021f1a73fc7ff05f23afa708c2670ff602a26f8c7811b8d336e054812d04ce1ffc3fd82f90dd2362466d8407082a46a26c4c78121991c5e5808db115a50b260d681b70279099e09690cd025a1c5c38c80a90592202c6018d890c2a17f47bb8c030e5a00cc6f88fc902ba02441e98219040e099c4d84d899b1237660d988049b1300cc6f842c99b1204b438b871901521ba440a8dd922c202a409687190e2e362440a8e11059127fe186844c8593376437488050f06336c1648f770c023bdc257815d02a63eac279872d012201dc019919d04da32bc26b42c9900a1e0c66d90210c360c342b68cbd0b6627fc1c4805103b204fc22685850592135c5df84ae9c3b13cc80f4e11902a10142038cdb803a006466d4dd98dd2173c905910122e2477424084c91bb236043a887831f5a03dc07e8101036240ec30091f505360864303830d05a20ebc22283d5044238444bf919b16ca2d6c5448add06d63192708c9470da625b43e24dd9880a37647d64d89825a36248664df18c2a300c2ec8dbb93c6162a6c4c4f901521e04397449189222d8a65fc4111e5602425a4c1a902fe3ec248fc5130c0904be3ea91fe825b04bc054812d123e354c8c090f09657354c3bc840f248a3f147ac491f8152247c78549699ede25fa48fc0a9025e04b4207841123c22ddc5ac8f1d1bfd0a3e2038405051d04b609780a9025a2d645bb880912d2247c6a980a9101229963bc87fc92d304bc09680a9080e10148f0880923e1247e400876b1bfd04b6054812d100e191c0978b7716b2379c6ff412d825e2ddc5ac873d025912466b18ada852f1054209828fa3e24782096c12f01522dac3b5812d1bce1ff409780a90cb64792096c0a9025e2dac3b58b6316b212444a2828f0cba195c3fb8d531b3204b438d865d1b3200cc3b583d3043626641e88f26825b2cbc3d286e90e2a2c742448c5704420bec14b90211b7604b2147c0a9025e2dac532812f16ee2c245a68b6b01522d64248891f128a22fc01987a30ed62bcc5b18969051e2a9478e8d6315b6105420991e0851f2cbc35186e90e2a2c74244909918ae0b8c147496987a248845db8601203e4802147caf315820c6c1ed8b6b0faa28844ed8607204206148b6911105623a3c4b4897f03ee02bc475828f0ae244da48fc0a90ed604bc5798d8107b62b0447088bf1ca60c6c54385d11cd216ac56d80db197d12463b58af316ee2c241d987d512f622cc46788330c0e0f44248891f0cba1fdc6a98d99025a2a9458cc97d158104b63d1803324421c541e9812c923f18040a08d8921f1124632b8d810c020f6c8fe42638ef23eb2097c0a9025e202473f86e904c62c9c24886472432321458a44918dd21242342c3db1001098e13180a9025e202434286470c2a300c90c85fd143e417c1fe815f10021de43bb873d1f291a16054812f101239fc37491610e7a098e054812f101239fc13186e916561a143239219190a2c623cdc37513691a16054812f1012098c3748e7f165631e45a446198036007448f412f8dd237c40548619025e185432386e90f8a1f1c2d98b8521c61e7475c412f81521a1473f812e8d0b02a470e879b0c3202a475c868499a73ec400e8cd28c3302a470886470c32185490c85fd143e417a770c7791d83104c3fe4ebf882a3e52708c0a90c32384473fc6571ade47c478587791bb245d42e78f369bb3195c0db81b31bb2181230cc0a90c32387632b88071c231ba43e290ed1be31c5487d46198152201c30c4dd9a416462a6c4c3db1e15186637490fb0e2a18626c2c38908a935966fe809284c7098c6ec80a90ed6098c4048d651b3237c46c283d1176e1fec3238d890e2a1d6c4d7c8091e951d6e00c8525135e1d6a6c4c0a910121dac38d8e1d06261eba6c2c0a9101237c43b58d651b32185430e90f71c3a1c542ae89991aca324c4008405030a3622131c0a90ed6) (q (ReplayFast.packedGroup 6 0x61422084650c2a30e460185cd036e36ea3fbc77b0cae488c6e38bcf19c511ee14a8657219a1dc46c0847b012e3e4c3888df688f70a5423d90cd0ee21fdc30d8d6f10122eb432b809b09523dbc8378cb0975b360452a86570dce129c92a857d0b551fde866847b052a1dc46b788091b02195c2fe8601143e06cc4f18f4d0b161c442d98c4e88f7433414a87710cae488c6ae8bcf19c612a42d885a90ba20bd671e8f2c85e305747e042958fee0a5430a864718062edc7bb90a9036612ac52a8eec852b1fdc3bd829505e242a40c284651e3a12ac77686dd14aa0bd438881b3082a1cc48fa829b049111963bd87fb2152371c6d98815080e338a178c7f70ef60a5432d865d0f4a266423d8c151e7e11943bd82f109f612ac6ba8eec85e3489c67d82f11e8511ee32d865d1c061fdc3bd87a508f612ac0108dcc88f711ec8e247f79e162eb43fb86151e9a1ffc40390cc9f6b41143e447f7a4a61fda72fc70716291fde8768bad0ff6397c40487f7189f38a487847f7975a3c2c7c982950fee313a7c9c099249d1fde40287f7082608fc81285390dc1313e5d688051e160a5430281b3189e1fde3fb84169cbf20148818e5f0f8a3e4c3e44f4d8bfa46fc7a646fd8dfa2d627c9d2050e0245f27a8cb730df62d6a168c30d089a09841684f4d8c0206cc8f54f0b8dd22eb486687710e221fec40490fc9bef02640d984151f82181401184691e0536ce3c38fb50ff6101440a4bada19a1dc4323865d0cb62eb4812925b219a197432d8771175a409460a86470fee0a54232d2371456008491886dd0dbe2e0c3018465048e162c0b190bd071617840bf8134982b20247a64c13916625ec6fb8f9316b52eb687886e90c8e43ca3fbc7871ea10a5614a877b1aca1e946e390a90822338a3d2c65b0cba338a14ad0cd052a1fdc78583fd0e221ba487e47a3975a007214ac7f7219a196c32e8e030f4640842fa829522661b662078fc4852b1dc485b924d052a0c1417d80330db211aa3d1c65d0cb6380c86687a32266357c049880902c23da425d8cd709fd1e8e86687f70ee242dc9268c150f4a1e8c6d985fb08d2304c1d64db3806611ac301851b0db205646d980768fef1fdc6ae90cd0ee21fec4028807101243b41c98b8f24af1f248785247861e1eb26aed22306723ae42068785248e351a697c1d91a5d1fde32d865d0c8e43343b88d5d204a20243fb91fd05d20e9466b9256a33f2d6c7b1919ea4bb1c043818a94a4b7408430d9259860a495e2b487aca4ab0f3427f8fc100e637d291bc65b0cba48da929c771219949460e684309abb3574812524f900a06cc7e0860508d21b727b7c7851edd0abe157913c99633eec8a18cb11fc914567678514a49b196c32e801ca2ff0f0c8bf409d81920272925c019003a01027c8c39f082e29547c85249960e3efc585524581c622f2921c0e3039e49061ee88bca47f196c32e9100a4771e0c88051058036441245ec341117a421a3bfc77f1ea148de25591c4a46346fc23491c4a45b13ec7dd52278efe1cda701c023003612ac3c38e02a44b1e1c049849b0db9488e2078fb4a443145c2b65209862a1eb2903c8c11975254e4a9872aa403025c1764c9f993e006a68ac7cf1a2a1fa28ffcb0b07ca2b72896c53f0a861b72176d12d07590ba617682e90dbd47f617782f30dbd47ce0af8fc09b9b35044e4491f82c2247c5ec4cd780e63732658c53d0a72335a48fc91f196147ae8e28a5517c21b7a8f2c2f90f152eb62528baca3a7026c04c91430bf9473655c831915a5448636f8243040a448481251c58dc63e1c36e51bf8a7a14e436e51b78dbe150437151b38a661a7a8d4c15f036e004a6f9c4891be5468e81c8450a3371d4452c51978a7213528c6d1eb074a0eb416691f29c6f0c6471b4a598f9e29628c5c2e70e61462667586008a4314845425185a2f645aa8c1c19b086145fe18c835b0e5145c61fe87fe997f02645e78411197e1e2252dc30b0f55274e4e98a1914b62f0a8b4c9cb1422294c5e15165808e010c2d8473587f20a8c39a871ca2c30c248afc23b050112ee25d83aa90570ebc415515982023eb22a4c3e506320d6c2a4515795061cf453f51558b5216ac8aa849d22ad145626e84db0a2a15b28abce3d1f8318147e086009f4f10247d34cbb86b632ea8aac5a90b5611a48a9ce3d0c09451e2d486830bf944ee204840b13b20d4a639c0f918e533d667a87ea8e531ca43f2513989f2180a89ac01b226944de6b2801b1a0e32fa4b2cf6912c9351e4ec8fad1a8e3d22896cecb05510ae618c835b05723c9a895c411197d35966b281611e2132fe0af91d7012e197465f84fb21cd35963c182a31aca13ec39b51298f063baa846c7e90ea237f2793c7cf06320f941ad8f2694cb1f543ed8b7a851f202414791f11aa63e54532428f90120a3c3ff4ee9870e423215cc2b91dd1449e0298f5ea24726240b44f9b880a3e6a49bc019003a006c49b511b86b6321c198820f1045445e18787aa9bcf15c42468ce49b7b177c2b38dbc907f201c6f34297852e1ffa3b0c761107d44460289110a0830e44820510982ba4422651c7d91945267e050899e9f8f104c7e351158cde002284cc6ef213131163bd8f43188a1fec330911919c543161a080e701ca4312888c5dd22c90ae601e82b88187010406151099be2451a6fbcdf72311) (ReplayFast.packedGroup 6 0xa566f684d509ae014438c41278e32014c26c40e381a617742c54025804a049c239876b01c63c32012c025024e038c2398b770ed60bd4579829504ce2d6417f80990a9e181c810861b158245b42b4897f0f521eb445a8809061e2c242b5c97d15490bfe012812701c611cc3b582f5052a099c17f90210c363c7492c91e085ff009409380e308e61dac17a829504ce2edc17f91e088e7009486544278f063f0c82542f5804a049c6b28df122564782012c0e3024e009441f80e3004a049c30a8bb70bfa13cc2b58c0305ea06a434c85b30d250bd60128615024e2edc91d80e3004a18542fe8c03024e3ddc2798bb719b63b6a012c02508e60a5409681270ed6038c37a8d81030a109c25682f5036e2fe2213c76b176e13e481084270a6612f217ac12701c61dac6c08185052a40d42e884ad1e6e2fe420982f48a9f3ddc2a746f5a1da36ec8768295162e37045a94473824e038c72642979b021fec2038814804b0a5c0718127052a11cc37a9035004a1e0479b857d1eee180425681b117f1009637a829508e6038c81a8025052e049c6c084071e6e15f45db46f5a1da1a4e4b982950d25183e66189168a9f17f470e8600804b11cc0718127052a20542a78781004a183c3ff8185036e3ce2307c29501c60a5c40a81270a9e1e04307880321e5009614a80e3052e2054093854f0f02183c00c801b1a12007401285248c1f2c5c5a38d210b8235643fb8ad488e7038c09391e300ea11cc1fe83cf205511ce0938297052a11cc401854f0f0244ac7d6801d212643ca2a7c0e3209511ce093829508e61e048958d2088e7038c6a54297852e038c09387831f850a5e07181270f06412a071c0e3052a0a5c6a9847316e204b46274473852e2c743238b4d0a9e0a545b186f5024e354c6b28af30cae2cbc24482d316ee298c51089db21da189430784731581183e47c88f711fa25ec487885d125e1d1c2d18757130e1a02239c7d5063620b42a783b50c22183c37a8489096e1d24420874311da11ca416c6ad1bcd0a5e07186570c8e43b414a865d0cb60a5c0968c44852f195c32390ed12e60a5a3c4d17307350a5e3238295162e2d1c6858b6081c7049c32d864701c61dac14a82971aa604b417f4297824e196c32380e30ed60a5432b865d052d12f639982c50f590a5e876812d1b760a5a17fcde10e6220ec17387ac852f2aec6908b531cf62a7c397883b208d0a3e13b905b1a122ecc29240e38cae191c87682950c4a049c14789db1442298c58e8d53169a2d8c5978b0916e20b4c6b284890dea153c5798297097a20545bb8f9f05fe094456d832116120f745bb8a6313b62b041da8b8f0c1e18443a4881d133e20dc45e80e300950a5e2a786f5091223dc47e882d121e21744978cad0906168c3ab86810f7615cc0cb81cf0da22f74431428f8cae191c8768295024e196c32e8815051e31c457c8937172a3e7c565428f9a421fdc7cf8ad4824f338c14a8be10c2a17f43418d97024e0a5c5b5828f16ed0a5e5f0812719c61e2464b829718d61ddc79884071c0531ae40587fa90a7176c429478997c2338c0938295052e1e242d98c6b16be2e4c5b44c6ba12225ce3e288038de61bdc58d4297901645c2093cce317c218546018141024e2dac5bb8b2f16121f4439d8b71100e37dc40182970abe2bcc56d83b306420f743fd83990ef223445a488c10d363304757412799c62f8430a85fd1806049c4038df70aca157c27f87fb0ef2450c0d987fe824f2f840938295225e1e242d9897320a644bc6388d608f13338c30a85fd18060a5463589e30f123762093cce317c2049c401cc0302be18542fe88071bee15942af84ff2286103c4014df7900e300c30a90e30d3a176c90b4127852a049c4b9cb5f12e62da2635c615143e162a093cdf720a6338c5f08615180617f40af81271bee0a5463541279d72103429e88bb1f0e0d3c4a08357071e049c2ed858a98d72e146358d609bef0a54897428f851e42fa6e6cac121f2382c6e74be1a1e237dc671829517c2373481a85b31c96325c40487ff23e2101c79b4e4b97021f126e6cbe11b9a186c8108ce3052a392c8664be19b9a37dc671829517c215f481a4be19b9a37dc8108ce3052a2f8465f8b85175a1f1c6ba8b170b822d1a65fc40d1e152f8640a8d4b197e1ffc2068f9917c245d429e85b10ba2454a7a5caf906e22ac2725c3fd025a202418888010eee392a796c161123e41d430285310f5a0b141668f729e170ce475c8ecb0ef21ddc0af8d469b9b338c14a8df7228e16cc6e64e0390121ffa6fbc29521da373680a8dbb9aea1f126d9c80922e135d63768d6f8dee2c526aec779081e2012683c7791e95338e87890cd052a04b432b864721da197432d8ce3188b313c6224cfb969e2cc45618bb31615338e32b8647052a43b46718cfb0e7a2d7c55e89d1160933ee5a98b1516022ae437b8bd499c72d946638b5a989f1de44048a5a988b34846388936975b2e143e44a2780360a7c68383a48fef2e54581447b88a246bc22a444188263ba214ac29508f6311422088091e3a201c32b90a90fee06143bd8bad0c0e408430d85690e623a3c88c82c522ca338c3d68415036e06b43748711071616ac7e585b3144e1f145ac8b77154a2bcc8e58ac0975b3c7485481850ef617f430084f30366336c671444188f60a5432b90a90fee))) (q (ReplayFast.packedGroup 6 0x195c01280f104ba04b46f684db00a2304c2bf88bf15e62c242488aa484bb0f4c182870f23fa3cfc89e40e38186196c32e804500321de447e865b008a197400c8241004a038c06187790042007c32b825d0826086c67580c10c06162c27f847300ea158c0968ded055a13640c280528437104c10d425d8cb6011432e80190482009407186571aaa0974133cb4d15822bcc5bb8b2f16122b6c5438b8f2485097632b8045004a038c38b42418042030c01281611ed2103c1d384ff0ac6479c66b40458cba196c4ad8025008a11e406186570ef2024c13386070c3a40842fb8585060a0a4c12082fb04ba11de60a88090fed097676b847713d60e344978c13117e3ed45798b2f1612097456d492f860a1c5411a821904f50bee2078e008483104c12082fa84cf030c3bc826711fb3054404830b0fef04b43d54267808a009423c80930cae099c6ed89eb0f1a1e967da90f08f1b104c7174267808a42c401284790126030c3bc865704ce43fc0198de9193a05fc23b84ef0a1715fc87844778bba316c14fc139135a01441c54267804a177406187790cba196c32b840f144e056414f83d91dae46340198305048208d43d6838b099a3d92022c65d0cb601149269104808b030c3bc8025008a40842fa830504ce04b423b88090f5511de01280c3008a17d4133812d0cae187432e90f104ce15fc23b84ef1bb6218a23bc4770e2d13be1c3805122c111de2ee8ed718b6161c213d111071604e2022c0c30ef226bc06180250486109c022850b21e109766608a86808b0f4c32b8025082601146ed821b90c611da022c5dd0b162e0c06b91c10482011411d821b09de097403b450b818604b432b80250a161c5e4f58fb48d2709ec02b82fa8a1717742c58b830a161a4a121c08b0e1e090c9124427a1e20094213858b0cae17746ed85b3081e1c5c1d682ef06ae3ed238bc657004a109c2c585dd1bb6103c32e865b0e2e250423b4717804a109c2c585dd0b663ed2213c4271c56278425d4427881e035c2138ecd0975109e06180250bf6099c213469389b601442bf4427a1e2195c207865d0cb6109c4a0857fa05a43ea260d1cd233d109e5c286570f8e109c86c87c8884f1bb480f426785ea022c1218092830b0c243c640c3a19a030c32386150bfa13cc6018bb7030a055c7ac815d0afe3ec20c2d0cd0186191c60180250c2a2edc7bb81850bb2099c880912b1c2202445d181a903620a6c85486990d362e0486584cd101616244d684c1071e0d442138d568983467411b911e84cf433406186471806009430a8bb71eee06142ec858b1c56430c8958e7f036606c48548c091702099c25784db00a204cc1a88d572196109e60687430e2d061604b918e8187030c86681850982160c2138bb721c218022bfd109233247d2260c185004a030c23e90cd0cae196c32e856d00321e0c2bf85890e5e17ec0638297098203c447e8719224d13062bf847d0ada041c0198f5f00a21302263c0511ebd13068658e250f921f1c86c86fb08cb1c0c5514297806647f43984185804a030c23c90cd030a0a5c5c08df10b0615fc213860121862e8c0d481b121961ffc2d588151266359c41b8e72889745248fa429788ca43320c2d0cd0186009423c81850afe197432d865700661454020801b05422f2214ac65d0cb6006c3c18998830b197432d877b08961e944e484c11939049e5ad8c5916c9030e86681270186119430d8025052a15f42c38185004220fc13382970f0215b400c84d51fa212ba14bd0cd209620146e38407003106168668127018611945c0857d052a186c8108607004a131c13386930ada135426f8481030a477481d85ab00360a6c08080f7052e014c3a8919d0fee08844978b5916ee2d8c8b68d1b18ad24be3e38a7119990616061857d219a049c232861b052a131c13380250d2615b426a848109be2e0430384af030a48b46a087ff0ea220543fb89eb00a2359c73990ca907f37c489580188fef2e043e28b5916ee2d8c8b686a312d11a4e04c84f91f75131e86680251be244dc89587f6852b109c86640c3824e18040618e2b0b1616cc866846504e72e048ae40c3804a18042fe8fab219a13cc7bb8bb70bba038c2c580c301ae44dc6fa84650b56099c25784d4824f049c2fa9021219a469491f426d971e2e1456041278cba196c8808025219a195c41f84c7052a197432d8783024e09b400f80211bda09cc2098f9f11fa2054797869291fb08ec7cf808d102909ce8668657020e031c2fd8de084db1cbc27d90ea824f433432b8025107e131c14a865d0cb616045c184fb09e63eac28584d709aa049c139826d236a24bc04942958bba162c5c184fb1f560a52431c413211d2176538900d14dd131e01290cd0ef61e94431883f0cba196c32b84c711fa17ec27984730b162174497c0d5101d11ce2c08473018e041c718824705fd23f65c187370b160bbc8fe871313dd218e27d82f4898f038c26384fb10bb25344e4483f8cba196c8668d65220120ee29c84691f8120de1c48dca90072ebc40180771fca054c00e480380e613bc04881628fef007406147578bf2057c873801b13f51d1e5b98abf07722bc2285c4691bd9141e28585070cf51bd61ac8e271c4a10141a84693804a0d5c0468ceb024e3eac30144c79706162c17a84738126112c12182ff898e1b7a17ac49b08d5) (q (ReplayFast.packedGroup 6 0x7b618887aa82af030c096876b0a4a030c4b388191e9104b606188091f35038e02280c3025a038c81085f504e104b632e865b0cae086a071c0c301c60f4c012812d08f2197432d8045246a1dac2c4880f04b207b40ab8191012617ec150873684b3030c0228025246a203c096858901c60f4c23c865d0cb61dac12c8ac115e62ddc584831b1b32336c0498191188206fc06d80f1171e490456d4259818601140129235101e01c43b5918b025a038c23c865d0cb6041c6cc87ad19b61cc414b8093043a13346208a0f01e209f4121d02d1ce504b632e865b004a030c08380450ed6038c0969021052a17d46a082710e66354c4ec924b0a5e0b1413e875a825b197432d8657025a086e1478d5282c72ecc684412d818600940229235101e1974022812d03da030c01280e307a6195c0ab81050486086c6aa826713d60ed20abc157114904b606180250bba162c06b91992181038e32e865b0cae030c0228b2b1aca44dc41f924d1a8e27ec7fe4045808a0094061810701c604b40b185830bf9058e40488bb1a9a05762ae87a8825b0094071847d08f20114061812d21fe058c3b888bb0ef21ddc2fe8605079a2d2430e8fb10a1605741d1905504ba096411b835684bb01444d64163825a0094071847d01860114083825d0c0e18740b182591dee20141ed83a304c1058e071825d0af6187409690ff004a11f423c80450186041c40283a303d6058c209834b19a6130c26680510a8a142c2fc902719620d346204163873e49540b1425d81c604b406187df004a011408385fd0c0235340a08f9704ba27ac70383db05260ab464683b4855b11cc5a6429399f62dda12ec025008a038c2fe8d4d0186157404d80990a72041c2ee84dd00a233b4285412d804a038c23c8045018604b445d87790eee181448f815f220904b601280e308fa030c02281071d7204b4303861d2042161415682fb02c609744f5880507b63ed45b5829315810bee75c80c3004a0bec2078fad1f2e3cb408442fb9d723cac6c08108825b011475c802501c6030c08385fd1a9a14e48df855d1f2e04b44f58e0707b63ed45a68ac116ee2cbc5848a8715b62e3c17d412d8bba137402890f1170a040e81687c681c7011406180e3025a040c40484770eee124430e861b1e9e334a248c0c30eee180470181b31e6111de06182f190121fea0aec2f119a5040e0ae81030c36187409680e3008a030c012825908ee20143b8877719a612442e78f80892327ac87883b5876a1f2223bc12d0206181c0ae82590c36187407180c3008a009408383db082a09866698f9713d60e343e48e2904c20ed612f842720090e365a68ac115e62ddc5848a8722da27047294261847e409a12cc04504b1057601285dd0206186c30e812d01c60114061810702ba39a41308cd3082a20143ff87710f3e131c28542618aba137c26a8051093e142a0aec0250bba040c30d861d025a038c02280c3020e05743b887770a16334c120805109be1e7c3ff8fb3035a161c4d6415d804a04b407180450186041c0ae8f930a16090413081b304eb20ec3024261808a20120aec4171009040e09680c307a6038c0228025020e17f430081031c56162c2e78ceb076a09d43bb8f3102ba06cc3ff835706a21e841c7823704c2235c4014275876a011430080250186041c09685fd020638ac2c585cf19d6038c4028415228609d41c68fb088e72c248688dcd150d109e663892714fd09d6039807109fe157429c87ad09b209d418a826506a50ed601280450c02030c083812d0bfa040c715858b0b661e92081c5dd0b16040c06b89e31bea06cc2d587ff100a1e7c3b88fb8825b01140618db3018601141da9021197e04b412c43b581c601142fe860117b2057c1da853d22690ed601280c3020e0114071860102b2057c5ec85fd025a44d41c6c55d09d614e403b84d9248e014a17dc1cf06324912149cb77165e2c245438d3b15b504b602280250186041c2ee8293025a057c20882ad0c0a1ffc41d879f09a90a4e48f816102061812096c0450186009408380e30bba04b48108cbf05260bec2ae8f9709be135486c8051093e43c420e902d15ad0bee00e91e100363f0481d8756855b10444024293975a43c2096c5fd0c022f640af91430206006c27f80472496158c6c841038aba465a071c0c3008a009404d80970ef2325c071861d025a3bdc08180211a6e3f044f1816304b3096412ec0250b9e45520b1c1eb0bba109a081c0250186041c3bc80e3012e01140968fbb0c3a058c41d86dd1dee325c285824102062fe412cc9eb0f4909062ee8258825b030c0228d5c81c701140618c970ef2025c01281070c0220141758413081e408c4f1858b0bba0e342858f9109a61eb2045d02d0f89011602285830115031611e805104f90116061865b0cba011400c8779135e030c32d865d008a0064012808b2162055c12080c51d0e2e0c3bc86571dae038c4f5821b0f49041e387812c81c711f403b8305135a134426687ac8117030c32d865d008a00643bc80e320420c1423b80c30cb61974022801901c6408418280210db217dc30387790cae1894012857d0b0e031c12e89eb020e104c045812d1bda136c26a80530a8e08ec34983590f922d345608af3076a2dda045c2470115097602280e30bee161c063857d003e196c32e801900421b6406190210c0e) (ReplayFast.packedGroup 6 0x1bec59e4689837635420bbd1410f9102562b7817681271c44189827a8123024404a80930979153e8ca87c483af1da4388854f13f62b7c5bc8d7d161a1ea40eb872f1fbe3a7c2388b948a9f075c4098711062614440eb89fb15be1da45bc87ad0dba14cc2b482d11d3e2a2c6ea8b328a231da43d6850f0e5d075e388876916f22b5c0eb85110aca1eb2288cb7915ae075c3888f3f0a21144e0a986028a231da43d6868f0d12157c25e854f0dfd075e4fd8adf101a2c341b387110f4e0c3c18485130d1a1a54288807703ae078425e8a8b18de3414599451186121c443b48d0f0dba0994397851109e246fc26f84bd095606ac2d5451386120c3c3b48a0f00ee144c6d784bc8a271da438886df01320c3c3b48a0f00ee0c244fd8adf161a0d9c388823904ca1cbc289851109e21b743e485b30d32137c4ee84aa941f0c3c388876900e62cac507872e96570c2425e8dbf00e61c4437f4ad78e221da456b830916563c8c25e4b2b95ae0c3c38887690e5e1ea42878a0f941e3a0a56bc7110ed21eaa522c7111af9289e81c83fb08a5283e7e48ffa940707942ef883693f708fc3888d0e8eeb1dd43b984bc93df2cc44f0cd05151127663b988091bf634c24e6c49f1bf127265708aeb148a2a424e0c711049126be5bb8d1516f126b632f8661094200dc25e49ab900e193440048218bbe014441047258e1e32220bbc63717fa3c7a013c20f0016009c19781770e49267e586802515f926664738978830f014473380f919d206bc0c3498781ee2fba4bec7011b391ed630487bb0f6a396a4b9c6610cbe12f24b7c03b007a023c4fa49698fd20b943f64965871230724adc5b70cf924de2b78ea8926712f43288f9c925f18dc693491f95be26f4566491d882a12f247ec62902d114a663187630a521b4a46bc5d91da122ee1078e2d122d22961b882bc90ff0b1413e483f9d2638d433e483b862620243888c189043159c38a84dc897b478400c84bc901f0c4c38a8d768c330c4c4068c36808f3c9431b8e5880830f941ad83190bf5007606b81e1026d006e2b08d90803344048f085b30036007400c80471f5a01042d68820808301048f085b30036007400c86191ce216fc4e6905a8c333484292880f23be1c5491783750c31203e00d801d0032011c7d68c8a8083478400d801d0032011c7d68041126e477c2e38c8b1ce101068f085b30036007400c804700823eb426e856717ca27ea30cc7c70dda186225ec7c9097a203c68444bd8f8a1ba41ac801d0036006402089d9107634845c986f9097a300448e483b86b2007400d80191f5a20ec48e852506c2303c4b7483b9c461492410c01b003a0064023804123be27ec2b3870f09b9203e3e483710a491ac62b886b1122d1a4e3378b31151216e434948038ba630c23fbc61f1b1503ce07b80f3193e010a2d3c5a7037247123efcc5f1d3e03dc83547b78a8213723d2c53523a51e861e889648eb7292c0128a6a8eaf3db44d5473780e2188a38bc62918511bfe74187691ff61cba37ed0291f591a4e5448b0b0d262b7236ccb2516621824591469396f643743db8bff131623044898cdd17a50a9e74d8deb054d199659b8b410e7a2cea32ecacf07ca2bf2174c2e91931196e3268696811b08ec04646579d963e8c1d3464797fe0f94903898a890f12142438ba88c5f399c1a983510c9e192c52a45fb878621fa2fbc1b90b050b4602883890a5e0c4c8598f8b13b207642fb82c7059e0b442ee82c88bef0144189838921663e2c11c821c853f0e24028829f050117d659b87431679160e33280250cd515ee0ef8db889af125c26b40a9804a02a229ec30722bd14be11e83070501149e5ad8b7319f22dda285c09b012e0c1c1408a550899141e6b9823f0a5513ae4208e2d0c55136e29b85430d3d136618a82e705d60e92269c8c1057913460cc819706811336283852686cb0d9454344c594061eaa25ec01d206d12460a6914c88ef1e0c77b4473a08a301a232c73f0e82210221dc55f0eee1ea21e6cc3b067d0e8e0ec8d8485170a2c1cb438d88d212aa1a6d0651e690d2e65785a885f703dc77742f1829a07cc1cd42ad972a2b72150c20504910a7e7c58201049d0a5e56c8361157d0a563b882f085271e44866412982522b4a147c27716e211945ab42778dfe3ac4552426784b22dc45ab87011635096612c86fd163909863768db084b31bec72f41ed8c5e3bd20b1c3671715055e5a386f7162504b63e280fd9aea2c5c071c70116a5030e585836715b9011626287ac806f1c4c01b4025804a030c0228647100e4862022c0c3008a1dac012810702c64084071880903d9038e0b19021018601143b58e8f1a82181c09680e3004a055c12c809104c2099c2e780fd0b55098640283db035a10547de82610719099e40281ad082a3ef438b82618bba034c14f4259808a0094061810701c604b40b1876b204209647478d4123c200648b2828e84b3157427c84bc84370b143994163808a2edc09680e301861dac2a7801b004a041c812843b1eee058c40489671afa20820b1c045176e04b407180c30ed6153c2928fad08763ddc00d804717f2416c13b816323c1055e72680c2825b00940618045246a04b430e880e825b011404b80e30c023ddc061876b0136009491a8cda81c7011432b865b0cba038c0968d53249a006400d89fb02ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bd4575873d15de3edc4068ceb0ed2131480b907299d7159c40682e90eea33b263ac107158e2bcc2d985df14e631d463e8ed5152131f611f8f79070614aa1f1c3e3038610d260fc1e31be926ce31e8c1e8c6b2bdc56389b3147a27e457082a709a516f6304862718fa3cea2d0c5bd091215bc47c89110b4218d407092028c5f2b1c317810699d307941c2845499c72bd45328025140d337629682db1091336e2018383089d31d663a8aed158e2bcc8b189c9939227ec8874c7595e62b8463a8cd998ca2baa330c7650cc131d61b88aac8deb0fa46b4466187ce1faa083caf315d62ab457a8ac719b229cc0838c7b0e862b845788cc715da41e47118a90820f19845758ae90b6e461c5728e751cd22bb437681071b2a3f62083d18715d216dc5728e7515da3edc5758c75155a19a400c810709de2a441ba8c648cc32bac5568ae919b616dc8c38ae501f239d463a8e6915da198400c88630dea319266dcc7b0e862b845788d67070a100c4b39059069d336666c8aac99a70e1c2eb8186834f06840d390f8997f3aac0974cb18ba62b7a64ec043029e031a22dc02b08b5134e1ad84d2917b0c6445e492f8d5624ba3d0c0250f412eb63ed8bac99331dec6764c9182b648020b2c77b0e5d05560dc91a881230554048414f829e02420adc15b012103fe07f809081a7034c048416182c20242057c0af012100860108164803f007c0b24105803e0412084c01f02112ebe20a8a5495472e6c3e386f9154511de04d80970b0611da328c80b1f3e19425cfc051173d06260c4817f175d32368ff8b7a922b24545554c8b837e10da644c15123ad24ce7cf8415126505ee3bf817a98e32d1c0908a80980345ac6004a6594ca377457a4c6ba3ae41c45f1417b897a1df4676417382e605ec4ad462f81f218ba5f4cb730fa640040128b3c8a5315bc6f94303a2f64082113c6f1044e226445f89451312096c77f82250a520c0a5e1c14717852db645680ac86c70d8c5b644d389a6377a5dec36306322fa222dc5ed0bd605ac22d8bbc98c326243f64c5f8b2a1fb2628c351027a04ec16480d703d52fa6109895096db0f0c18c8d18961b31841974951857a0f0c4a84ad7837647aa550ca1f1a9a14c402890a6952b1dd437046938d262d3a48acaaf07ca2b1246ac0f5181d21ae25386dc8fbb2c143eb8b0c8f4b104425e44a59bca12945b647a38c9a1fea3c1c90d1ef91c761f5885e8cbf02640ee864f1139151632f8fee8a87281c8e444a58fba2d0222bc7810f0612f2228c62903f90f5e11c8be88743122448a8cac81f7026404b878e818f031c048404381f6010a14cc54315ad09165808aeb227e32441d98f5a81e307944068456808f3b84328403387ae2a341bb8a6d06c20dc47138e2506b200cc54c8047152203b42018ea5153616dc553856f0c4e1f843048795113625fc4bc891311ce3c6c46a85ec808f00cc54c83d715362a341bb8a6d1c4e38941ac83f71cba2a5c2db86270ade011c553860901e2244422840f18fa625ec48687e50bda0ebc0a083a8808f0f5c54d8e251c4e0fdc1ac8a8d06ee29b472e8a970b6e21ac0788047239e359c1a784bd0eea09147a084a5197a1b72023c3591c4a2a341bb8a6d1c4e0fdc07883d71536397454b85b700662a6454f83a105320a9410280468533389c71283f7006621ac1eb8a8d06ee29b41ac82991e810e8617782a3008f0d545308aa101b62aa43ee875d008d0a6654f8a9b1532397454b85b704960d5453080db01ea2aa43318dd3097a1f6454a855d092e011c3a8875d0a8a13dc550403387ae2a341bb8a6d1c4e38941ac802501da2a441fb80f107ae2a6c0128e251c4e2a340768a9107ee0d641bb8a6d1cba2a5c2db886b0e3a0e8483d83a502be314404591cf18be0c4414c84bd0eea3d043d180330f4a1eb262fd1cf069e091415443a18e3a0f5c0128e251c4e2a340768a9107ee0d641bb8a6d1cba40e41d08aa68cd71eb422487a887430e842798c5a874300942fe8603001a19ac2a183a10e66316a38ec61b1c4e38941eb802501da2a441fb8aa70e3a316e550873d153931466c383d11e8121ae4358a8c989f30a43fe40f181e20d42228ce451e350f5e5468e2706b238941bb83d7101a21aa1ebca8d10d629b40f28c4507ae176c80b831108aa100425e855f0bfe1a7a1ebc1e5188a313c25e840101ea114422a82cd18a2177c5158135031a3ffc1eb4c5183ca3b7c8244c4f83ca157c2ed86a0988b0c2c85a4651992639fc3284c418806259c3bb85f706a130ee0f285df0d41194632884bc98632acc719862d004a2b1260ec651183930a62a18582983b194c25e4c198a7e06e425e4c15870e4222609d01d1a5d30363b6876f097930067e4800c97fb0c847698e1e97a32f443984be78efa2f9a5fcce3717fd2f863fd87fd1abe06ec25e4bdd870631424d0c40913412f6658d8395163d107e1d583a50366107a5e9d2211ebd2f263aa89bc881f104420784bc81ab03540484bb7a0720e9a5d7c2a507552eb63b283ed0fd52e8e3568e629717101c20284bc90ff086443f919c970b126c5c1c47909a92d2654285bf16592cae2538adf8b52192c56bc5ad0b4e16a2507d195165e2a1c2de8b1c93bb06ac34c47a7a25a4712346c68d166d1bfe1fd84bc8d2b2de45978047167d1a3e36f91b70f1505de50b81768d1b) (ReplayFast.packedGroup 6 0x32ac70642af826643c42e08a230eea053c81f810120fa120a122c13321e208462e08c7a829f288c3ba813321e216ec3f94133944602ac0998773139904ce0558133085640fc4358cab21e223ec8ab8c77134a288c38785670bbe2e12099c0ab042221ac099805322ae288c387821f21e2235c09089a48267288c2dc82cd0e1e3354215903f10d632ac62d821f06920d441ab8385048e0f4c87884bd082a159c2ef81db09aa13740998e7908fa031c0da814f0d3e1a6403b88070c0e0abc87482fd048910568ea8bb313490d264358a230e1e31d43918349082a44c21a4c77514aa1b82166c2cd22760d42166c70f19aa0b341ab8247192212f2166c34908162a52108c0ab0b7210ac81f886b1956316c511870f14b6304c2b390f115ae0e1410f872308360d5c05782470db612f43d487ad100e0bf418a90e916de0b14166821102b60ea2108ce7b23aa0f0c5aa8a111396294c575913f048a1cfc15e831b096a22d461f88e11b421ac41084723944643c42ef856710d61c3c5d7840b0e452ebe3ba8fe909791c8e1ed91d5043e0f0c6558c5b03b606ec20a869921d2181c7a987c714b225e438188cd16aa2bac391812e95af288c60990f10bbe159c2dc886b1956316c387835106a631d436d8a55175e1eb456b81db081643a417e86990c0e39e41224c13885640fc4358cab134a31dc8784a5b94b602aa2cec56f0c12366c2ce48fb91f643c252dc86b22ae10ac81f8cab14b523ee215903f10d632ac68245b9885640fc4358cab14461c3c2dc849f093623ec8ab8a5b9a0a43c247dc0f5193e483243ecc77134916e6215886b195621f407a805322ae40fc511870f11ae26942dc925690fb288c3ba8df88857288c38784a119aa2fbc080842a90d721ac845903e90d7288c02290f1070e455c1ac8d0490973cf45114045847e40a43878d73181e06dc25e877505d6458402280368fe712c43e48cab047e1fcc60a84011073087c1b891d48fe732ac1ac8a2322ae013c1be90b323a9038e6ba80e28ebf20248f7404b9d3a288c189802521e202a42a6880d009626948ab85c5124e087a025ca230626009474e80a90a9a20343d690f107061d7c02580ab1f163e242ae823718ea304c25e404ba07e2694874804b199625f4867475f9cd21c8632c8655097915363d58dc30f1d152e655810289cf1ba47a3902c899b2c0484d8a531396284470784d28967288c19681dd101a12cc3d986a109730c4480b44b39446316c65585671c1a02aa241ccab18ce316a196c80d0eea3c8c1964461880e4182215c77510d603fa1e5c80d0c96193c196c77514b612f2118c23106590d1e1c38196865b43c48ab8287094202ac25485ab0f9217045a2864f03fd0a1e2d685a901ee1e9a118d15706b2065c8be90f083ff3cfc25e40f3894e12a407941d18eea1eb20cbc0f9181d012e641804b02270dc410f404b934a262c4be89cb022618442dd8a2f131e24c43f98b5508ca20e43a08913090613342588c851aea2d4c50886e91312212c47d88c10c1214346418cab04a20d645118b01062607fc085804b03a2064c3ba87ad0a8e1a0425c8199032e12042cf86e10f7e088411f8347213507463a0882710fa018c47f883d09061f3c78281d10d02152c2598ceb0b3a1eec661828709cd07fe0278ca102ed044e64185bb145e26943e781ff131626244c7891312f624c4642897d0fca1fcc2a6867b12b612cc4e582c3085605cc2d18827022611820ffcc83195616ec51789a50f9e288c3f687e90ea207fc33d895b0a8e10a4642897d0dd22c0418987ac83ff1f3c4d285bb145e1fa43af87ed12d2320c258892d125624c4489897b190a25f43f28d7516aa28444e58a530e461c840ff8dad043d07fe39f8425058632ac12887cf19d6119441e8e4707960fcc658889319860cb4192823103fd1d7e3af897d16a933ae6758b550e9a274a675c7410e7a45a2517c58d0c5a28ba66cc5df1dbd32c631f8f82995732c462d8cab043d32c65538ac319570dd48784c7587fe100425e4801983a200261dc64b17e90576387815c836330ec0d8801e987746ec0d88020986b202c6554bf58b9a12a42d44aef861e30d23cbcc630ec61e5a571c71301512a4610786c094e70d8418c8efe932b1d8c5fa46358ed2343c2628e548c5f1c441898d7d0f5a20347ef429987ca2292083caf3020e2b8c5758701155a32143e387c515ca0d6462a83610b6618ba083caad020e0a64548871522c50a6608386e91cde2bca130c63b07d21fb2083caad15ea041c14c8aed15e63edc2b38aeb0dda1f1c1b88ae1101a1764579835918aa0dd40f28c3b1522161c6dc410784c22b945798ae918ea041a130c29915da2bcc31a829915da2bcc539899515c20984575499594e62bbc14c8aed15e61f1c57986f30df22bc44ca8a9097d707944068964976307745f54a738ba62bcc53983590c5e3152539c29915da33645794635820e2bbc66c42998c6a173c62184a105322ec24e4c4a1196118d64e4863515de33b45728af30f921f1c2df8a7315d61bec73c8af1152233ac04c82d095df2bbc5794895912a405a676c9c915ca2bcc5748c758b6e2bcc3e48aef86c22ab231ac33915ea2ab4575874315e21cf45778d0f1d061da439787310442395431a8075004a3fea4e4cac7020e31d457a8aeb19da442c4e48af299db)) (q (ReplayFast.packedGroup 6 0x222c18e821689d7192c7cb44e78c9e3e0226cc4d10156288c2b3866f16aa00d402884df08f211f47b184cd070e136406b80d300ee08dc1878f88899b00d47b1821f16aa1d0404090cf14a628448ea82451a9e314c20d909b1c1e13347938a59045e08a427544d9944613440558dbd0ace1f9c01a91d5048a02046dc81bf03c2333c03b8e0f248e13bc2a0878e89a3020425890f101c607fe0ff87c689671b4417186cc879b0fa48c1428b9f6616a20ffd0f103d300d441c41739ed61f9201ad0f1048a07fc4d28035015635d46ce4035879a020412281730dda40c4511902d06261ba401a903f16de43a40ff828b213605dc8be829f0bae3e2c02883890136025c02b91cd050229547c381e90442407467a83eb221a0ea41f191bb0857034c09d43e3893211e4120428b810205cc81686e9006a40fc1228a230516012c213821e8097175c028804a851709140b986ed010240b43748035207e07fc51185b3142e014473484ef19de385c0d7801882e700d481f81ff134a288c3e387c5195616cc2e2871522ae014410f83612136012e7348cef09de385c0d784bc806b07fc4d285b70f8a07fc1e690e9145e26942db84b1048a0204629841b14461e4481686ed06262d54529874103fa31dc4c78359126245f402583af0fc605cc01a895b103a06fc482844d0aa6147463a404b810207fc81682450dda0f3487489a518ee28bc5aa81fd22fa26244bd8a2306261ba42c68b6f0fca181c304866500961eb407d8c2905162f7c3c7428b89de462474e404b98a609143768b550e82106c52981ff134a0f345b790e9145e07f44c4897b0fca184440e883d0c121994040902d18ee262c8be898f1262233c489835914221ba42db8a230a8e15742b18681037e0f8c3cf804b18ea1a1c06d90390b3e168c88687bf1986123c60d828a87c70c4c6be854d05f211521e6c1ff134a02045118025101212943328609079a40fc2db86270f8a1f2481684e706b20c4c2a3855d0cf62e2c495882b089d0f365118809079a1514511880917161ffa1e6c1ff134a00943328609094a288c4048081079a151c29a8b8b07c640fc4b9830b0ef21eac38a854a87c718942c685b70b0619ec0d7892b12f61f243f283591c750f360ff89a51446202404084e723ce25cc63c903e83ff02040ff854a86d7405c7aa41ff944620341228313186e02ac6ba81ff1d32455a191c60d1b550916040914a846307fc8ab80811446159c05580e319fd07fe511880d010207942ed81ff243a42e4055855f01c609141188964848b020405580e3048907fe5118081101a07940ff832304890cb660590168647288c040880d03ca07fc18989650bfe08c663a909b065a1f1a0ffc6e9205a139c4b28d7d0a6e0be43fc878e829f405c42941338abe1d7a040d0f10266426c511814f23aa07fc4d2808121d21dc4182910d07ba053c8ea8a2303fe269404090e90ee20c14886813321360c841b3823111c623046d886e9079908c68ea89a506ce31b41184305900e357c166cc1d0ff508c651188070f561ea417e855f1c2a2f84886408183fe26940a791d50266426c1b38a230f9e383c0408b951b6208c437480ab0ace0c1481f822f0ea21eb417e8ef111c6237c4608bfb17fe165465d821e845f0f146e88a59132205d44724081829e04cc70781ff134a475484d8367144602044c888311b621ba411880ab045e0b34682903f060b0dac3258d3c859b020c0ff8c53029e4754099909b06ce48cc20d8f75103a21ec2154231829e4754099909b1b621ba45ca85b306ce288c38085bb0b8e383481f915718b60a1c0798230845f288c16681930eea314c0a791d50266383c84d836701022644418923308363dd440e887b107a223c4c58db10dd223040ff89a50d86159c3d682fd07c610d470a842f19fa134488683af1efe0c8c110822f2052094425e830509b10b36629814f23aa04cc707909b06ce02044c888312466106c7ba881d115621ec6d886e9172a07fc4d28a230f2233ac28e82cd01560dac81f85bf0857074c843821e86d7159c2508d3d0c9e1dd437284bc859b171c70681d3034b0c0421a4081829e04cc70787cf0836309c040807900f633aa040c14f0266383c8ea909b0f9e2ffc613836708360204675819b034a22f410f4081829e04cc7078dd123aa426c629808105c6134c10f41ff829e4754099909b172a288c2e285b70b820b348ab903f0156261c3ba414f83fe10ac4d2814f0b8a16dc2e09157207e261c055414f944607fc04c814f0266426c3e484b319560dac05582d122ad12ce21589a5026625f48be87c88857288c0ff814f0266426c40684b306261ecc2b380ab085616cc2dd85c7207e455c3278fa88967053c65587c90b6612ca230c65308c1120e1fd8db688571f24196c361043d0b3651185b70b8240fc74f80aa83ff288c0a7832d026610ac81f848301560b3451187750dba12a40ff44838266288c0a7832d085640fc3ba8e9e8857087c84d836110f9091665587c6829f288c38891f88267288c099814f1e7a316c655824488371d2c39f8b54882b14fc29c85fc869316d42ce42af829e212a122ce0d21e1053e5118775029e40fc0808245134a193c2d88a2321e21dd40a7903f020204cc36b86db06a60d643e487c71c1a16cc2e3870104622a72122c2af23aa091410f42cd98b6) (q (ReplayFast.packedGroup 6 0xc6c0c38afd0ade179c57d83990c9a173460483db0cb61a6c4d5855f0356098a0c3c44b100e226c32685cd030d226e225866f004a226c4bd87d507721f942868057119e22cc18d8371196a2fc46d082c10c5621042b78a0510cd226e59f856f165d223e51089db1751184e3fe87fb080a307217dc2fb119e2b6c1ee8612910f07a422582cd900e0b32144c9db1442015c467812f21ea0a240a28bc28897112c012897b0faa0ee450987e490f7233c7328727111d219e2f38e2d03e6425a225c025116625ec3ea83b910f6221c59f8b350fca219c404844b0d61219e012887b03d21dac4678866911f390c1cd4887804a21ec02b88b312f61f541dc83910fca1d345fb81e90a1a386c3068a0d138e1dac3cd8841153621f457f8809110d21f645987d507720c6c1b8887d1969221e4b38d7d15a21ba46c1487d9d1a22ea43dc97b07720e443a18b4b17ee2cf243bc74d0e922d5a435c2c120ce07d2433c7fd07b6184e51b812e8c1f0d7c5dc8de28ad325ec77388cf07c243d40b7850d0faa0c6c00489170cde179c30944bf842e07d43a18a1d0c1e2cb202bca6300ba016403d807d00b601e48b488b300ae28fc225c371196a1af43e3405780ba016403d807d00b601e48b4897b06361f543a18a5f07721f9430380ab11661e6c51888cf097e293c3048a4b0eb63c6402b84bd181a4464398828505de0e5c64d83eb1471015e41c8f19149e0c4c1dc800d09e6112c52385b710ce1d4439887ad00ae15a44938f8b1459112e04b83910e42112c3008071028237d46b884151471219e05080a50c5a16dc43344bf8c0e279c03e807b00f201744cd805900b6233c1c8866f0c32203452182cd0e0229ac4358751181a1da40ee8e6d0d46245c43b8a4b0c260f4432484bf1242300c523919303de330a43bc9370bce291c6b885cd09ce28e2435c07d00f601e402e805900b6233c6be873110721c441428a4b1cda0e6c35185e7122d0b3673f8c0d1f360b320fac6bb03e9212e7a284bc90731c44054482b8e2608fc83b43b7876e45323fcc00d0b0617f2289c23f04f506360c7818d0a2613ec06347f381f20d5c123878f09791e968e791c706a11e8630a815f24211e3e2ea84e68edf0b3c0c68076882b0e0c74e83510e4231d420a85b0844b08943b283e71ecd146e276851a8ec3122c398473f86061e822d0c489116e22cc4a484b30b411cae0ee8a268e470e94205840909791b9604d80970cd9038607080dd17511b8604d80970b06488a36dc9ad1a791b5e37a8bed1ef5070e1f481c3210d1ac657e860916151a7e82b8b648ca72dfc3e344bf8c86173430a86990ca6190c60186150b9a365c61c91471c7a37d425f867b81ae162a329c643180618542e684e70b52451c4f184bf0b1516e63b487308b3f1dbc398459d9c121bb40eb8b668977167425d86010c0614ec25e459d82be2f6a1e3c3c705823b1a2a9cd031cd214fc63a8e5c8a97176c2728b2c87ab31d425e89ff04760f5229ac7131941139607c84e71cd23a7432584bc89b338ac32b44d18c4e18b44cf44cd81a2002c857448ba3fa3f5c3d644758c1245da10fcc1d043d118e3068840883719342d491b311390dae17c916e85f71fec7608c1c851b07a45ad428b997e226a122c97f1316369c3b0421f8f4a1ffa0f4d0f101570204055854a830f0a2c6044113a0d210da055c187003243a40128665094a1344055803523aa09140408d4f18a6106c511871503d2269430481130b8a16dc8ab903f03fe087c14684ef21350a36654897f07860d9c18c917f0f8e23ac58680b70dda0b040688a531c8107fe4b98f9705f612f2089c035022647520f4ca2309a202ac38a801921d2159c4038d5b15de30741b54187803243a40128665094a00d48ea84d10156020451183c50c1a1f944c188310a961c540f487c90b66061c2b388071ab630dc60e82fd19161a7a0c3c03523aa00648748025094a0f14332860d0fca25fc0f487c90b6609140ff86ed1446134405580810a961c541288983106222d40b3805f0f22269450b90d9039a014405683e31156222410f8187070e426c653917f042e03240f78d1d00d9061e0288edd030e0324260422f87d236920e4d20d0275006601a91d50032044e08987c8803307fc3e185b30102091437690cf14a62d5437c902d0dd21f9c26880ab006a00644098a1721b207240f3c387030d07263a087e7006a4754122808118a6106c511909b1c1e31241178991103a20c445581e70a9a0bf40e441e7806a4754511879105a60c040e4c4b5043d00663e182450dda1be4040902d0dd2134405585b31446159c26c91570b7e40fc0fe866f16aa1d0404090cf14a6284401a91d5048a314c20d821f1ec6133427384eb00320b4c184823b0f5a0be429a83e907c20d5c0e481e70412381407f41fd89322e0a0f3d15709a202ac51185670cde1d043e78035048a314c20d832f161a079c458862b19d62fec31c41c9a2ae13440558a230ace2d543a08081219e294c50887cf006a47541228d4f18a6106c3c887bf063a0c7c0e4821703ce33ac41e8063113e205c478828d09ca122c23a872b10ee25520f3c7cf02ce3ccc0f388b1116a2fec4bf81fd0fca189430386988393221c446888b1092205c4778845115a13942458475039202b441884628a6b2294667822f116a046c4208331066e) (ReplayFast.packedGroup 6 0x12fc26691a101f21052057c2dd015e2dc450e8a851d5a118c0d340af92f60ee41c880e90172002412880af05122fdc5068462851329ec0908b34815f25ec0f4871f0bc602e43ea83b90fca143408782c1005a015c46788b3063602bc53883311b42209c422885b114e069c26640af92f603a43ea83b90fca181c0f483d10172002441c85e30626143408782c1005a082402b831b070609ec11b80af034e27a453e8a7f1b5a083c35d8841103e245c2b88a7901fe10520d3c97b0faa0ee43f2850d021e0b04016805711660c6c1bb8da3024218aa05cc97b01d21f541dc87e50a1a181c08782c1005a08241318057119e0c6c5438e1b169a178c3548dad108a229c1448aa510d60c4c48b80b915b60e0c13d823716b243c4107873d07a2453405783ba8173043c016897b0faa0ee43f2850d0582015c4138873119e0e446b880bf029a02e40d3860e856b0e0c289428984a203b2074c10f0d2a03a434a8a87077e0a24552868515b60d7c15a4685901a0e0c34242b58d2a2a1c45983b9063620bc6d183bf0512043c02b88cf0faa2b6c6b883eb025e07cc15a8aa50626288440682091afa1864027827d1f0e064c357874b16b11abe0168827108221ac439881f122e15d40a64695877e0a2433788b312f61f541dc87e50cb61a54356cda103551a56406835914e21a1401941ab8faa0c6c02b810f005a25ec1dc87e50a1a21ac48b82c1108a229c33788cf0c56118c2f380070356453232dc10f12f60b043ea83b90fca143401682dd00ae233c459879b00aa0dd487a8da11db21a5432d43bf8dd21ab473783bf13d229b4231883914f5118e087897b05821f541dc87e50a1a00b402b846508c51ab6087802d00ae233c3ea83b9063628843548b3f0d5a2a943888b5916c608541078ba30d46245c3a58e2d1c86228c39e914c8d5b03a408746a990721aa2144c80d0abe1ab43a08a210a3a0264087802d05ba015c4bd87d507721f9428682c10d5e2cfc3068e4705122dac76c8c0d04261ebc1898aa48e83043c01682dd00ae25ec3ea83b90fca143416086af077e27a453d81870c1a3b64420821308c90efe37483be8d5f02a46df81e88d5b157c40687a90eda07a2354c0e915491a562f3862a8d0b0c4c63a845503ba186425e804f22c1196e46787d50636245c02a8727025d184e1ba803306c22b445648beb14e10ade189811d901a33a2087c8b306360ee419a897b0faa1f940bc850d0cb600ac6a4826300ae233c0f4871f0c2602dc15b80d106ee0d7c08e836f021e0dcc5108b7916b22b6c5848aa50e9a27ec4228b63114e0eec1cc9097229a391c142800f03ee1d8c34285e31c361a542e684e7181a1cc2342c763107a1eec315888114a2123c4c589470da90eee41388730c0e05042f3862b029a2cfc337819307a218047458d990b0612f407f8e9c856f25ec3ea83b90fca14341318057119e0c6c42a885b10da209c3a682b707762d741cd83ef0bce0532309c8b306360ee419a897b0faa1f940bc850d0056352402b89170c260ddc0658a210d522d62309c7d50636245c4bd81e90e3e22cc1dc83350fca05e4286865b0056352416e8057119e184c5ac8a111db20dd48be82b7006627ec1cd8b5301661abc35688228c2725ec3ea83b90fca05e4286802b00ae233c18d874d0c25196e459831b07720cd40158d4905ba015c467897b0faa2dc43f283770a1a05e40f488770e3e184a16ec057119e22cc4bd87d507720c6c3f2873b0e9214343a1865b0c1a0b746a483350056209c422885b114e13341bb8b5885bb196c467897b07721e4439d87d50e921f9428680570c1a00b442288a705ba179c446831b122e3ab40fa465b92f61f541dc82630fca14343a480571166286c32d802d0d0a09441ba80ed1b421ace337862a8d0b286c32d897b0e861f541dc87e50e921cec467868502de425c16e81f311ba228a342c02d12f61d0c3ea83b90fca14343a4873b00ae233c18d8827108a21ac439888d114e245c10b82dd017e07cc8d5465b92f61f541dc87e50a1a1d2439d8057119e22cc18d8d49066a0ddc01581790c27209c422885b114e1332232c97b0faa0ee43f2860d0a1a015c467831b10ce11921e3ceb3025d098e459831b12f6112c0868263078e184c5f887d507721f946d080570a1a250c160806312b22104337862b0cb62874583818710fa1d3a32dc97b0faa0ee408682630fca22cc22583c70c26368402b831b17e214344a182c10cde18ac42288a7111a233c39d82dd0bce245c61681f485bb1f541dc831b0732425c16e8eb28c270dc47df8b0688cb21ac48b43c7821a286c5b842fb90161dec30942638896098c17d880b0c2639fc3c084bc85f704345114263821a288c225880b1f35061e02b897b0faa0ee43f2860d030e1192086c8870219061e2868057119e1f541dc831b04c6219c48b410d83d2061c086844b100e1dac17d4187821a061c4bd87d507721f94286879100ae22cc18d8371122e2fc46d083c71d1a3b640d5c71f03d104360c3897b0faa0ee43f2850d0896201c0128057119e0c6c4db89fd15fa245c0868263160a1cc414281ab0d0a0e5a0d5c31b0faa233c2258807030e043448b8c1d03561ff2131c7d50d661d0443d41ab87b604bc88c8727160904363b58771160a0434581418792f61f541dc87e50c0e112c4038025119e)))) (q (q (ReplayFast.packedGroup 6 0x140f387c6843f201c1828d5f0eee087a131c31304c50ade028838903ca280c7b281b9036e053c18683a2856b1d44407426387123e22048c09100ed053600287c902ae28c40a68a470b7e28b41c380050f8e1ba40f3850714ad079e3768a52829b079c002807d00f601e402e805900b6053451685c714861f1c374916913921bb4736414d83ce053451f800502ae28c407c8efb14961e3c70986250c9a192c53584bd0fb23ba41ed8d392465079e0a681571462293c01885b30b8a17042db8a2d1486079c5234217901a370a0a6c05b00ba01e403d807d00b245a4002814d18ca39b20a6c00502ae28c483c8a5f056e1f1a052c0f920362f94734804b8a7e31d2018c7c9000b085c0028a5f029a293c1ac8157146228d41bb8361145a28e415b87c50b6616dc2e08a47148603e46398b9d00a21264215400594ce28d41b08a3906ee28b40a68a4f04c629ac15a814d149e28d41bb8a2d06c228e41318a6b0062028405280050d0100c60ab8a310b82012c38a8a42800b1f3c0a68a4f06c228e41bb8a2d08460d640ab8a3100fa01ec03c805d00b2016c496892b1252244c0028bfb147a1fb43f480311e0e0fd47368a4711b616dc43287c50d8e2712025c157146216dc2e08a470096290a15ac6250c5a124a131c15714620c4c05080a50fce20246498cdb0eb618941d786090fa623cc3f2414d829a098a0f9c6071a3e29620a6c14d03e628b20a6c14d056a297c3e282b78df6294a15ac14d146a0dc451f815714620c4c4068beb18ea32f46e142898e0232120a6c14d042f28fc1b88a34829b16cc0ab8a31029a291c10b8a430b8e28b42728262842f085c131ca3906c228d210bc14d148e055c51881f3145a014473e41f386ee28d20a6c5b306b2055c518858d0b7e16ec5168a4300a207945018a35027e0d8406b8a3901ea07cc10b814d202e0f542ad84d6829b079403e807b00f2017402c805b0172297c0a69168842f07cc0608237042e01dc3fb85610036137c3898dec842f0c348d341f388fa11e403b80c103570c3411b91a6830f08846874157946a016c02e807900f601f402c91691cf6298a0a6c74314cd02be057814d16f2061c5ae81570f8e3be41ac8f1918ea29220c3cac516f2061c5458377034f069c3e34187829a3c640578b79030e2ccc5ae81571df231d480d4187815e05341e88b79030e069e0ab8b5c830f16345bc87c51df23214238920d14062c820abc59d0df62dd2057cb79155202bc5ba870923f502be55480af15ee2de40ab87690e622b140768e6f101a1ba431a415796f22aa45b386f923f5053605786730c2a053457b81d701d9053630a8b5d0ce602bc57b80a901da2de42ce8b5116f22b143e3915b06ee1f144be8a8b08e2012c590411d83ba1a4460682aa821f460425e40e989f646141e840af8e6a02bc27984f92072120c25e40af9a8a1cfa02bc8b304c600245bc805715521e6c5ae407f8a62119a02bc251015e06ac057825104c60024087802d00ae233c4bd87d507720c6c1c88b5117ee1f94160850d104e21ac4398917023a01fc00581f30f1102e62ec8ede815f098c16e800916ea2de446788b312f61f541dc831b0fca0ef40b78da116a20e641bb91b122b60f6c15b8a8a801303a405c897b0faa0ee405787e51166445471380090cb61ab2074c0b912f61f541dc80af0fca043c46788b306360e44128814d02de36841cc909706b20ddc5c7837107b607cc53a89fd1cba2bec074913e829b25ec05787d507721f94286810f058200b402b88cf0636209c4358873122e04741f783e113fa118c03f800b05e104764bd87d507721f9408788cf025e43d40f985e700fd02e64bd80af0faa0ee43f2850d021e0b0401682dd00ae233c18d8b0907c204bc87a81f302de21144138957124602e448b85e700fe09442b440b985821aec393874e815f0b740028a21015e043c0168057119e25ec3ea83b90fca0b0428680b9023a04bc0f9814d04a2084c76c810f005a25ec3ea83b90fca1434160805704c6061c35980ec829b25ec3ea83b90fca143408782c1005a015c4208a21063621ac232807f122d0476087802d12f61f541dc87e50a1a0b0402b80af000a02e441388cb10b6042c21188b306360fac02a886b07020cc4423891681730b745b888cf11661f541dc831b0722059c308816f1b422d341cc8359101a07941ed847a800b02bc211810f0412233c459897b0faa0ee418d87e501720014308860d02de368432d839906b200cc1ed83130c26047459a88391cba3e2c15a8b251626055c642400592f61f541dc87e50a1a043c160802d00ae233c18d882710822114439888b114e069c004825110d6245c002846300fe002c0f9839707360fbc0a6407f821e25ec16087d507721f942868057005a211445388411116209c43988cf0636085c39e914d017e0534041819f078d00163ea8391000a01fc0038a0d042e2fdc39e8490834f19bc32d81aa817302bc16e8a1d1d5a118c05c82dd169628748de897b0faa0ee43f2850d021e0b040168057119e22cc18d862b02f205bc8d090970a9607cc5ab80e9858200b446787d50e7a1aec8a68917114e15cc2b8882481730b747568a1d08c62cf48de897b0faa0ee43f2850d0c0e043c16080af021600b402b88cf11660c6c6d688271082211441e885b1116229c5ab820f0e7a) (q (ReplayFast.packedGroup 6 0xae226bc005000e19c2098c007000a04c2268c005000e480a267c005000e2572266c007000a390a15ec005000e0af225fc007000a17ca249c0071c59088e00280070445124600380051835120e00280071c8d11ee002862a8073001c002803888cb001c0028e388023001c0084463800e206a224c007103d10d60038816883f001c0028ba68837001c002884c882b0014003884887eb001c00288288797001c00288428113001c0028088878f001441343bf800a2112031c00500c50ef600288408777001440e439b800a20f21bdc00517550d16606872e86772bfc2688afa85e333c484c42dda4ba39ac54e416382c61f1a144c28916c50b0e3b58f9f12662002144caf316122a946b18ada8463133c579417b8e2605ea0a8c15119c504360ec80f7027100f64048545007901363e48e7921b1012e00389691ada20fa01fc64b0c9e12f201dcf2506763c7a018c1e519b1001e01883590076001c4fe8a21009628544f8837506c227b441589f48063288416e839b13da00c4506803f143a1bec508403f8076001c30c89fc80630e6c4f68a210f92171401889e880772804510803f0e0e0d14500803f13e228841618a0d0e0e00ec4f687c70b9a001c4fe8a2106c20ddc4fa84e513d100fe5008a21142200fc4be8a0c807f280450e89f1021a281400389fd0096285401f83cb0e2200ec4f6403f943a28044f8810d140a01342b285cd000e27f4406804b142a16a42d584a708fe00fc429869b0b16078c75b403f80962854253804d0aca00fc5148a251442405c30a8ffb04621dd43978018846328942e68a21000e27f427380f71fce29c48568230809b01342e6800713fa20340258a1523222ec425e410d94420a24508404d809630ec50a403f800e27f40258a1508c219345fa803d992e12f201dce89144100c6510804b142a16dc01f4007800e0dec5104007944a27b401889e914420bc44fa83670096285401e803b1b6a28340038a09004a28a41f287cf1efe23044c58bff0f92341431285c7140a30f45004007800a288417889f506ce27b401889e90846001c4c987d313e225bc18c83c3117e25ec45987e5194e368c88f860b05821af44cb403f940a17040ba8a00806327c451082f113ea012c50a803f145236c4018817514021c04508403185e227d4510836712de2eec5028bb30062289201fc3bb143a288417889f506ce25bc46189090096285401f802514121dc41de823d078e16cc1df804d140228148558a0d043e201c4008567144a27e41ed810c878f28841788b9513e90efe510804b142a16cc2dd804d14090ef6025806f14290eee51082f113ea0d9c5cb8a1085e3288417889ed06f70dec1cdca211cf22842178c9f1144228441788a010e022f52157c9fb055d0d166428a0485e3012c50a823f0e260bc41a2849f073627a41c3852b0f490e6e5028a2106fa34121a2c04b142a1c4c5cc42f18096422c50a42e99ace1dd482842dd8f8e2882161cd0b144105d638984a10bae0a1a018c00507ca1f3c50288df12f200ec4c986471dce0d6c018863702ea3dd4286862a83cf0e142018e5c81431bdc6ce404b93e228840508a0503ce1f1c3e2835906e20ddc1b085b313fa27a44fa8e5d1cce012c5ce40a18142079e51086ed142102860508a2082db00143e986090fca17ac2f682c30a0a05b476c40a185ba28242b781e7007600fc3e285bb0b6e280450682e9129624242d28637145228945088743015628743b5856701410ba601e803f18ae284216eca2105ba28342db8cc714210b7616e8a211ba6176450042dd944a28846e98a010c2a009451482e90eba28648b382dd143a28840f3858d0d86159c5088f5f0dda1f142df89e900a227c473d89ec85d30b7450e8a21004a28a43e7803f1ba628042b38a110dda31646328949131a1f143f485bf0c4a27a485c89fd06e227c216ec7431421079e51086e90b1a1b0c01e803b007e02a4504856f13e232f42d985bb0b6e16fc5008a0d13d2284462b894b1212169431286371452079c2b38715217243ea0f3c6c3143a1c645e589fd03ca202c1c482b7029e0c3461a41578e1e0ba2086c10d11c21f1c09286e905fa1ec20a8ca070fc22d020a6cc31156d01f6152829d02b60544278807680f7025c04c8723083d01e60ec80ef106d01762248281050608e480e405b9fc21cba026c973214500a6002802911720132002c00514c501662da85bc80630d6c45e400580b6017403c807b00fa01648b4839b0e02290c3768a57000a293c1788a4709421ba42e782870061001602d805d00f201ec03e805922d20e6c37d8a5f0e02290c0ab8a31000a186451f400580b6017403c807b00fa01648b4839b0e02290c37d8a5f0ace1ba416e800514d6028640387a8800b299c02d805d00f201ec03e805922d20e6c3768a570e02290c0f38221029a28e400280a107ca1f3c47188df11822fec1a287c917fe036c31285951006291a16ec05b00ba01e403d807d00b245a41cd86fb14be1bb452b87510ee21da453582dd13a50e6e00287c6806328b42e2803083cf079c521800500fa01ec03c805d00b2016c7809168860b187c75e40a39016106a050c14d1472001405180a107ca10d2178c5b70061079e0f38a5f14a600145cb41e782ae28c40f38a570e26343c0558a6685bb053451c800507ca48cc72b8d3283cf) (ReplayFast.packedGroup 6 0xe1c56880d9031507ae2388e2117f106a6389805104661da439784671ff6090206cc1110b6e2bfc30389d5083a03647618025195211c44bc83e51a7e2fec62f418b93aa04442db89eb00f20e1c568831907122bfc1ac860720422cd420e856f179a0f0c65487c7161a25fc47586b9168901e64f58b8900a204442db85b3031601e403b841d08fa145c26f8715123501e60f585b3171227ac0c581110b6e0c340d48079058e2b8c06c42c780a22f4c04d84ab053d01e65a5830d00ea0144389852f1f1601845a282c7043211e403c84bd093e137429885370e662f020d4c1eb13d62e2402885b30e2a06a411982d0835304442db81eb171227ac38a8b4500a206a4163820904c6080411084230b66062c4ea8b470d461bb420e80d9059211b423c85850d8206ac09d893915a2417c30980db23d10b2602882411a6a12bc5df89a483d716cc5c489eb031601442c38edc83531c5418782828317035c0c58db8822327ac5c485b3022227545668361035207ac59341a9959a0d84593805105922cc40d480d721ae1c4c12084df0936034c11c887f00ee158c7c641a986c22c9c59882eb0b16181c0288b250e26090426f8d350936145c2b682d103522bec03786df07862ccc3a883d91a290b265938589205e2b341b08b2705920bae6328b2885931c5423c81a91a1e02ac59841a9847a08e43898051046612f407781370352031a119c49f0aba13720f5ce79152d044608889d5152e0dd411941119712044438a904c83570e1c09d8edd03564832088c11113d62e242d981eb050104460888b2313d62e2402883870b66035c1c5813b037e062c0ef89d50b162bec1b88479241a2cc436c8a4907861f4c1ed8172850301441c384ab097a08ec140830705d6470476e41eb93d62e2402883870b660b2407a8cb3027a2ca40ec8b2715f627444ea411193d62e2402883870b66104c57181eb0956044425e84c981ea2e7a255c051070e12ac03b8d3508f20b2c11b842ba41a10aa165c27f05960a02255c47d0aae137a0f5c23b05020bac1a7411197122b8c2d989eb082601441c38111097a14f40f541118b662e244f5838700a2009459989bf001a03d40ec8ae502762bec1f080c913aa044459883710a95110e70b85f70b0606bc09e44138c3a035c1c5817f03aa1804745858287b318b41b8866f08461f3c1e1867507b60f945668c7b13d61f1c1ec83871ae62ca43768b2687b34474593438b870e36e21aec21306320d7419788b30e9a089a17fc2ab0abe159439584bc857740443f542758eca1faa139c1cf1a2109a604d80970b05093620d88930459081e0ed80ef026d080e74f8d3d17de1c3c3b985a6834f1224497418d8132025c2568023049d05560dd8fcc826303fc4f240fb81361ddc90440d980ea1cda05dc1cf1bde19f4280851f0b860eec09840a988262472049cfa51589023e2e087cc81030d8418c87630eca25fc4bc88c117f61f1c3e4812114e61b2436285b70836023c4758861017603aa03dca810b7e2ca2009ca7f0b7e2c9a006c0730046057c04b815500f60fec009800d05d901ee01287a102aa01cc011815f0132204c04981bb035a102c30091f5180a09d42c3857d00f616a404080a901f607a4866911721a5020601286e70dc6479438788391d92020203dc15f00e6008c0aa8093037618042be8c0504ea102c2d4807a8127057c04b8ecb074e0bb40c683d880f7025c0398023049e00943d0815502be06ec0d68601180a161c2be80d9010101ce3d0815f004a01cc049860123ea181c765829d07b606b40db840b07f601ec1d782cf0726161c2be8731171e031c2d58751040e03643498a59026b069c5bc40d9827204dc134838a812701cc0dd81b9001b3f14315800c80e702648f981bb1f8a003427f850f09c2057c1d68c910406081414290b1057606e40d786590c4a1e84012835719ae01cc2d990d921da27ac41b85e70126135425791210ea218d43e3841d0e060932049d107015101ce04c84ff19ae009428784e10c4a025c0398359088a110c04980d90dd204d43a89144826b1f1c31a40d98f661a3a049c025015215348664073813213fc66b80250cb2143c03984e10c4a025c04980d90b16178409a80a901f619ac139413589920bfc3734093813213fc66b850f037206bc32c8097004a16042c581350bba28ac32084ab01261e2a320c0250c8d160604c84ff19ae009428784e1037206bc32c8625012e160409e86410c8f02a407d866b2199190625584c98ea21e2c31a80930bce1f22255c6e70dbe1324255408181021a4a31acb7916d61a943eb89530fd118ae0af83a71d9613cc8eb818d00ed183e32285db0bfa14c434c444181f2110470c460b82c2180a2fdc23111d117ce5a68b2f21b6189c0128b3e8bcf38945528fd515b50f0629b87b6809724b4025435b8782494215cc35b057a230415c45d78e960e6a2dec41507350016002888e8533001476c4007800e001414c45a1800a001c2d040e1800e001407045b5800e00143204245800e0014122459d800a001c66e4227800e089a2cac007000a236222dc007000a116a2b4c005000e2ef2269c007000a134a2b0c005000e2542013c005004d121e0038005090d010600380050081152e00380050bf5151600290c48a57001c6614513800e446a282c005000e3c9a15cc007000a))) (q (ReplayFast.packedGroup 6 0x7a229bcb3f0aa22bf45678367166e14dc73c8a988b0f159c40387248a6f2cdc29b8567095d14de5a08b370e862cf429b8b43100e1dc46ad88008a6f1544567865d0aa22bf459b8b3f06ce270c29b8ab50632161635e856089ab2d041068b3f09aa14da2c0c7c9167d15f62fa8b408af702445a0456d8e4606260c483ac89a72cfc38186ed0e022a6459c904f1621094e1e184d30632094a2abcc65167115465a085f50aa22c4430c8a990a3e2cfc55a8551162218647378a988aa32d0459f8b370e02146a2a6c3191b5101f603e872e89db36bc03b4091841a14da03ec2a3053a01f425e84ed1352024229ec3f90dfd14de3e38b3e8a47015c630451f967e1c0c59b451b841a1f1a28ac74b0775140659f820d0f9111c66bf8686841b2cfc55a837106ea0d841bb8a9914f611c45678afd0a02177403984c9041a17d2140c5dd00e61324140420d8bba1c5410644c983b21322280cb35167e2c444be8b3688e32cfc1b88afd06c22b3c1ac837515320ddc53d847100ae2b9c1fb8beb0be911c6272847103ca262428a85010dca202c7e7451589ca2c8c59f85151672374c588921f0be914562728b23167e08fc28a8b11190a1c0459b45158bb60794028871300e61fdc16580768a03189460e8b430fd21fb41ed8beb167a1d547bc8b3889cb176c27243b1807e384a16ac31301e1065660e881482e306241d240b3966a2cfc2e08b11166a2cfc02685c519a629ea035c3b106360dc44c58989132222d44678831196a0cc43e383971e2610c4035842f04ae05c416a8195016630aa27fc8a9060113c659c84d58dda2cda257cb3d0e862d02238cde50ca2403a233cb37004a2d7213ec1b913b909962b3870f0ed21ea440687ad0bb23d1421f872f062a1b7c0bd89cd04ca300423384de8473014413e80c5047212f4236c0d3040d11ae7da8ada88d31dc4522411f8d46315c259824c81bb0c7c06e80cb023d10e674281e888271eec3c144078ed61cba1eccdc509790f4e2dc876909150e361b383e5071a3bf45ff438d932220c43e4867908610d365a385c50ea617045408cd3162d0d0e2028407097a10e43af42eb86322fca106c4ab09de12f20f5c31312d5002e3e781d510ae21bc7738981126225e4473897f116a1fb41f48969078607ac005831d02960cc419785ef01a2083405d41eb9dce25e447387cf0fda0fa44b483c303aa106c43784930bda07ac394831f029507260e48732859322d415e42c787ca134a150c2610c72105214dd1bf071902c6058834084ff1cc47eb87ae827b076c07a813c84e33f1c4b940a984e202a440242718f0a1e1c1a684bc815302a425490950b61093e3ff8fd9189d09063148bfb11ce1fb44b48a510bda067c2ca4141828241ea0f5c0b302d6052a0efc15b074d07561308969083d072627c84bc8357148c20a8902835315440318906832306ec52a418b85de0a820c4c183036104ee19e8c568257101c1d14111894635e2055c0d31a3a04ea039c0d700e501fe69e84a10cb21e9a008c7bd063a0c7c36080112435013603c89d506ea013203cc06101561072030c061083901ce1c4857a80c3018408885b70b662e2454d8079168a27ac02889d500fe162c06b807700e604ac5a3871309be158c5d2412b968a04ac2ab851a82571b0c01184af03920902039c58b01ae01dc7618b4500a2087406984f108d60bd42408497168e1fe437686a3166a15bc6ca80730442315c4a2891706322b4411d84bd1ace03d46284073968a2d1c3768d9500a201cc13f407f80c204442db85b317122a6c03c8b4513aa27ac23e847900ee035c03f818b00a204ac09d81370fea0e1c0df818915fe2b44574805711c232da095c191037e077c095818915fe3ebc1b8874316962ba47c4805705fa311a0c8c38b1b7242f40848389032206dc64483d28317035c5a28051043a062c0bd8b470dda06a456881ab03aa36e41c48db115fd0756028812b04fe07263a18715169506ae09b817f018d06a61c3920d06a501fe4f58061171211f403b80d702ce11e408885b70b662a6c5a2805113aa01fc0c5817b03520e1c0e441a9849e305c794418b81ae0754077825c81b3093c60b859e80ff08842db8ec3138e07bc11c8237168e2b4437686a306320d843a6874b073614ac3e08885118a25241a1859718ad018608885b71536107405581110b6e2e2403080738e2a21c2030c07300ea27ac5c480510b6601847fd824100fe1372030c1110b6e01cc59a856f00ea16cc5c48b4513d601444ea80d908f2018417a872f0ed62d1c3a8917b08e238843518b7d020d03664f590ad01a616cc5c489eb022216dc03c80d900e62cd42b7841d1d8601c403a8b4500a227540d5858b15a20d84397818b03522e5c5a5418b95a227ac02885b3168e1454351830f04e21dac14f81eb15fd0366397876d10e101ce03a807913d62e2402885b315c603640398e171b9101ce2d98b8913d601e403a8ae301b20094238841d13aa04442db87f909f6062c14d8871061e0b1c0698219136236647c5807307a50b1e5a28b470dda01c402881ab1b062b4214dc5b71d8601c402885b30b1206ac568817b00e6041c02b83eb117e262462f8c10831701d4028858b00c2090406984af053616e206cc0d90ff213fc6a68469048103660288d351c2e2a842fe4079822216dc4f580790712) (q (ReplayFast.packedGroup 6 0x201475c87fb07b62bcc40383e8808b0114866406d983a3afa022c1e9008a01b45bb8b5b15862d943768071026a20247f5407196ee2d6c022806d16ca1bb4206802500e206246ca8a6080db087c20680250ee23ae40dc827104d2160c038818923b50116206835706a20d64022824721e2433410f87711d7225cc20c4045881a0d441ac8357008a08dc061404580da10341ab8045049501b6206835106ae009404d8097026a1e3443182f705de3ae41d283ad088a060c1c78cd70042034c09b80251a06174432684ad00da188c261858a826f09a410f90cc826b025c04d840d004a3c847c782f30ad901c6176807102e101162068357047e07a402240ef8dda0d32022cb5b008a2d92061c10321e101c617682a900e206c2021c5b30b51003600684a5004a444a006c00d00321f4c5ad80c3001a00643e9900f00861dec5b28b770ed62e6c5f440c3801a00643e9900f00861dec5b28b7702a2115c208835901862b741a880f502022a2459885bf198d030e0c08b76808b2ddc1a8835918c9010e397800d201e054409a80431e2225cc60e853b0b06104409b8135001a403c00c87d316ee25cc60e804d02a22f145ad87c5198e03bc4be80651ea22d941ac8b1f014e011406141378ffa403a021c00d0086054403ec07d0e6104d60068135100a403a09ac00d0e5e054439882a3201e104425e80190fa63ae456e8b7707fa2c2c1b3853916b61fec29b80ef80321f4c5bb900f172e1f245f48807083903a67a18195215102be1fa895e808700346fe8150801b0094532800d008605841528731001a0094532804302c2057c0ac81d5126a3c6403b84bd130a3812021c00d03aa0f42006c26b004a299400683ab053a408425d400d801a1f3c09a8025001a1f3c5bc80af236100365bb800d1616010c1b88ac28087010c006c00d004a29941e7903909e62f8c1564043801a009453280ef134204dc02180c70cae0e7420581c880870094532800d026e26845bb920d008603fc54484bd166244e42df80e8826f2f8c8eb84f923d903be5858ac3075e00340128a65191a2b741818dfd026e2ddc06380db197622fc46088b311c6321c21784310f921f1c12b81bf0b66046c3748aa7151203bc68e8b31083a16ec30a860f163e3d442c5817b1d9e36f209bcb77004a29943dc87c7066222c44598bbb11c20cfc608842f08621f2411080db04aa06fc08a85b3154e2a2409c813704de2f5c06343038cae0e74398400d804a299418184f90e5a0eb488c800d097904d60128134860718140128a6522f631ac156d0210c1509ae0128a6509f60c0c30141d58bf21cbc0128a6503aa05842fc815f04d6009453281d502c217e40ac8541081107562fc80251a8a2992074c0e9004a29940ea81610bf22f8a0eac02514ca37f40748b7703aa2c2c1a284f90c0a19145a78d011512034c063920d05590d160128a651dd612f2074c02514ca13ec1a284d3004a29940068c05004a29946a080e91851134e27d84d3180a378439044d389f60094532834582be0d14293440992ee14648bd807683ab009453281d5004a29945bb860309e612ec81c8b0b18f62b0a0c2c2a308120612268c779097912be5848a75208a16fc60343e9969a2c245438ac116ee0dbc820434f86423b4c520424f8806093c3ff83e9069e0bdc4b943e98ff63b044b943d3891215bc67243a980ae448a122c025003102a613880a8847b18c435a420d93160914665418b831642741d441d58c36408481c8666831308140c48d8e816b42345da40918c720752005c7d3078632a468a8d1112f21d8c0e68bfb001610a43f6402d838e0fa4218402b805600b419b408181a20cd200cc019168100d61dd8f7080332cfc10687c9006a403c6f28a0700322cd459f85c10b8a013458884af14f500d659f803515fa2ad4048808118f5024659f803515fa2ad41b88b41166e0f0c0488019166a0e341e98ace816727ec7a2843f0e5e0c5413f87ab0e1e3f7a040c019166a2cfc2e28a7b0b822c440268ab5168200d457e8371012232a43e3851f153202cc0ba8acf016a020459c40b5956a00d457e8b4107862cfc0488019166a2b3c32e838d14b102c605a80b081232ad45a0803515fa2cfc00c8b3506e22d0c11e8c7f1676024458844afa25207fa254c31f0891024659f8019166a00d457e8bb301222c8c37490a509e108f638f8664806b135459c84af006a08f45a1403580321f9c331803503722d0426a8b3909a2140201ac0191682135459c8b3f0a3608f433484a90af61ba43468e83006908f626a8b390a3625cc3c38b41156a2cfc59b8e7b01222a6411e84d28a3700645a0820d08322cfa268c019166a2cfc2d985c109a216b2257cb3f156a006459a84af0a36155c1ba8a99047e1f147bc8c75166e1a34814897d1621155e26a85571671146e26a8b39095e2cfc28d8ab48aaf12bc2c04551847e2f9c63a8f788a6f31a42d4451b90322b3a01ec809007a341c4b9403d90123d3c01e44d189422c42257c019166a2cfc2e0804d1a7a2c4220cc04d0f910f4e00c8b3f1cf21f240598a988033006459b4265882a20d42684019967e006458887010a362d0200ccb371682083459f855704ca15f400c89fb0cc900662be8b410e1e159c2a8858716860f4c00c8b3e84cb2cdc132870f095d09962be85370aa22d042c3841904ca) (ReplayFast.packedGroup 6 0x2d8c0268c7b1575010e021807500e20394053842304da1f1c06186ed1aea02740bb40c381ca029c211806f00e2010c03a826d0f922d1c55d8c710b822c5c04ed18103fd010e038804300de03940538423018609b404e8b5b01f731945b2409d884609b407d800d004a00647d781810c122fdc45f88e112fe1f2445a85b30b8204a45768ad5157631c458b8a4122fe32dc028809c8253108c136800d1f5e1f1c6aa86ed1aea2bac0948ad302ee467c52081730192036c0df825c81f72d146328b4681df3dd40d240c381de2d140618ab681df108c68080ef16a62ae453f837119a6060a077c42312fa030c5378cd31561030e211837118f603bc3e340718086094403780e5014e108c006802500321e445a68b7716b2386c8688ac101862384073807500e1039e21190d10fca25fc45a8ac116c61a8c4ed8adb04da0c6464388eb041e08540738493039a2db203ac0430ed63ae40c2897280e3029c2118b7721a22b0406188e1004a039470d8b59169a010c037800d00321e44579807500e21104734407595e6108c86887e512fe22d44bc8ac116c61a8c2fd8adb04da039c1ee835a80871dac0218eeb00de029c01280750117108c045857f1581022e2118e770a8625fc45a857f16b215ac5794075804a0064072806f00ea18247404075969a2a6c55b902d1cdd010e037876b12e62014021808b097a06dc03a920b0e3501d63b58043014e108c01284071ff601d42879208811701bc05384230ed6127429c85330e361ccc3d682c501f5010e3b58973100a04c4021840f014e108c3b5872f087e022a021c76b12e620140538423026a1dac402806f01ca029c0128019008616c2045c53101f5010e1ed80f9028a010c045413180de04c20a2caa5150e0de40a241358d12105a098c71b12e6173c2d4406f8ed601bc6fe8f45026a2f3c4b9905d02623ae44e08eec826b1dac0378dfd00fa3d140b284e101ca0034012819502b23a8c3888eed049231341d7813516ee386c09b89990fc904d63b58165032a056437480e5026906560378f450ed637f40b280a7084600944e6870f1bf2326424d840f1ff6335c0ef415985361b72037c16509c21dac39880e5014e00940378e5505de081403a8ffb1d0637e437487110492056487687c502e106064bd802500323ebc5fb8ae908962ada0b8c02516ee2bcc70d8137133220ca0acc9731e2e2012037c0e5014e00940378d0f0dd205645bb8b5915e6386c552883312fe22d458c4159884643ea0a8c97d163d05165a68b7715e6410454341319e8a31bc25e40e795b615d42bb87bf13b6108c8688ac104da0d8c6538513041e08540e7849316d9029e09880e7014e2c22098c0e716b22c240988b630d46009400c803d165e15bc3b58967001a039411889011216339c09b40e781ca039c0a88b0102e2051458186ed02b206040c4c04d198d06063b58eb912e6061487d41598dda2e3c3e341458ed6039c21f814502a203945808dfd02b2080c4e6870f1bf21b842079025093620140ad81b903be3e8c063417182a22aba0acc97d15f1054605380e6828b039c07280a715fd039e073803d01ca04c4026876b10121f143748d7d205904c601e880901ca1dac14a89d91dc6160a073c0e501ce2c0c09880e501ce2c0c0128aff0d622b84580800d0ed6006437487030e021b746878a9315f2120411f8e851592013419d8afb0ade42ac4ba8413122104c60728b0115fe25f43e28af91d0a0132073cb0101ce1bb43e386ed0d862bfc0988d9d15f104c61ac8ac9026229d41bb8aae826304c409ac04d0f8904c607c8d031cd2334c24c89730f1a04c2073cb010dda3fc2072c76b100e1ff410f80e5059a201c3b580e7160603943b588070f460b3409a839f01ce2b545b19119183a12f40d68b9516c601ec64791d081cf34c47d08c1c81cb0f6c166876b100e1e8c09a802500321b0c0a8840f001a03942b380e715b608c45978b0915e62d642b786a3122e0a2445f8cc1028a2a1a073c76b026a201c16683db02a2103c072856701ce1ba43d440e7826a0b340a8840f01ce2b1c6d88ae081cf1dac09a8807059a1e8c0ac80e7159905663b58135100e0b341ed8151081e03943d18025003215bc2b3800d0d8605641908db116021a8c48b88bf095e177c0b18369178e2a4a0b1c715098d05662b38ac90f8e058c0b881458e2a01442ef8f5e81cb1e8c38f80e481cf36c457d40e5804a00640ac810b001a19bc13681810306276c1188b2f163a2c245798b7716b215bc37783b30d462ff41a7891711d223ac115822901ce0394470893911a21d2c1cb8399028a062443c839b03a60acc2164189913e10d475986a6830735d43e3418195b62e1c6ba87ca82b305640b8d04515b60d9458441598302283c006846b02b205c46b78b588303283c2b78b2f1aea41143e54171941e05643e58b5882b3283c351847304622cbc6948a8682a31dac7874139965e2c74560852916b104de0128019165e15bc2f9800d16ee386c2f540bb870e1c54028844280e32b0418d800d0ed6259c5bb90d1004a04d470d87e512f2239c4bf88b5018624ac4708b09169a276c3c88019150e01c41f4836f039e406465c862507be2c3421b82bf017617ac2ba8b59136a083c1808449115904d640382c281870094006897b00ae2bcc10f8e1b0fc901c64b380250032))))) (q (q (q (ReplayFast.packedGroup 6 0xcec55881e515822afc383821d0baa028a10ec34d060e2b041348c1d0bce2174405821d061a053a1a6cab3060e2b041348c1d10ba3fb419d8e9715610cee2ad85df1fe50c1e3e38ac084d3179c4058405060e087211cc4030f222b0411c90030f8a09a43e342399582013456087910f8a08e43748709029a0d64184c507151909a60c883591cb908e63e48ac0843b0d64772885c84332b04012826906b22024620885d0bce0c4c09583d883c30ddc0ca8057151104262848798818b2bec58485b3009a16fc2b38a751042014426f847d040e405c03b81e1003a035c1c58699037230640848309043a0312103c821093e01442b38b85061e08e410c87ad01a6081c3ba4331804607a20a2caaf004a09b4713837714ea0cc4012826d1c4e0514557837714ea49242c6833b15f20d2638a80511042177c2b38f5f0a82125c6f6924704aa405c6c443458bbe095419fc2ad1b110cee0a2914e866304d457d43218dd633c45e44317855a04a2138c7cf04e1009e313802680070c7400140438f7e010a03ac61100e90c0e2608b5880fb37f403e42f38bc619b2177c5e30cd1007e2f1801e8043178c01042e98bc613f200cc60300310b46300801882c3058400c42cd89ea0062165c61b00310b1630e801882a7054c00c415f82be0062161c65900310afe32480188573191400c42b78c860062159c61700310ab630a8018855313e400c42a58caa0062150c4fb00310a6e2798018852b00346d64289801a1f92139c00d195107ce28b81f284e31d0c1ae426f87ca0ae2013c7d30691000e001802680871ee4021420d8fa20832135c3610a9909862ee82b680bb111402e425f8e96135a12ec6090e2d02463ec809084af1f64150407f80fe398212ac5dd0955069e2b781a684931c3c17441c386de070a123c38307a908fe3e98474811f1c1c04740e186e2184a000c00101c108ce3ec8260846331c45b1421f8c521ed2102c71305a1031638980c483ff00fc34541fd87fe3f4a039c5dd00e507d6387823283af1c4c63e41d59012324a0e9c5cf03f905763b9815c808f202402341cf8bb21fda00dc5d9003500762ed801c83931c5427741b194162dda009c01316b101ee03d8b62834b0b040fa40e38962038a0ccc02303ad065e20e8b76832b31545794191999a2b020c1d205163906068be8b5882ef456c5bc406580ca2dda0b9ca1716b105c65c38ada829b2e44560403380662a920a2caaf06ee29d40128e2704da0d6404e814515f1027602885df027a02720a2c35904da389c557837714ea23541ac826d1c4e2abc1bb8a75032e2bec0618e97160d030e3ba8f3c813b08fc0288144804b389c1368359004a0dc41bb8aff14ea027458180c3160e03946858af881cb01443898172818709b4713802506e20274581823f06ee29d44fd8f3d068e1dc43ba833b23621f7460a80c301c902f680d8191017904de0cc8594813b00941b88aff013a028457c41298bfa0062061c3db0816148c570409d804a0dc41bb8a7504da389c669804d21bd0096713826d06b22abc55b837d14de04dc0268ab3018602740948ab100a20514012825e828b1c4c607817322c21bf209bce2704da2abc1be8a6f0726406a094cab701cf25f455c40c39c4e09b411f825f21aa389c136823f04be2abc1be8a6f0b1a0134012c02521c90276061825f0b6e0272061c26d06e20df453780f51c4e0d6460740938c0a0062030c40b06a100962ee80c301ce008c8d88aaf04da0184556802501260f8400c86251e3e23f45598e13156d030e0738aaf04da389c38a84ef04be0944061406181ce008c8d88aaf01ca003471380510e2a09441368359026e2adc66980611566110c6188ccb18961d4421284291a2204a471f8018826f039c1368e270e2a13bc0288359027a36f409b8525092e05c2012c0e7004a09b4713871509de01441ac814501261894733814d027a3c74292414581ce2abc12f8e2704a209b4061c14519a601840614173847e14d416583171ae5051609b826d1c4e2abc1be8a6f01ce04d455980e504be0d644c4899112f620c46e98ab100a2177c09e8525028a008c68941458ab62abc1be8a6f0bbe389c028826d01ce03941ac91b12016385c26e84970a7205145f1842a82e309b41ac8dfd085505165578aad1f5e3d4c1f086070d2e1a6440881bf0f5a0bf4219413784da389c557837d14de04d4559825f06b2374c55880510bbe402c09e83c10a4904d6709803f047602f2073c1e901cb2b0c5bb8371161502f607c838706a5029e3ed87ec81171f1c3e486ed12d900266f18009131101c674e80ec80df08bc4b48414808717ac2f881a10179008e037804301ca029c3b58071026a1cbc27b84e1004600340128b77026e05c470d890b00fa103c4c08a4c80e3010c03780e5014e108c006876b004a01c4073813116ee2d645528ac11c360d8c0458adb1bfa11dc206824b1fe9039e01280e5014e01bc021842301ce27ac1da89eb084600345a68b770be643445438e1b04e5039e128802500320394053806f008601c4211800d0ed61e440a28b4d16ee2d6459790d11582386c351856f0fca25fc4c1891311d620c479d831b01ce2c7457983870e2a01442ee84431d71051607280a700de010c09ac0710263013406141299586182455b40c38f9202766638a7680eb0f140e68d1080e3) (ReplayFast.packedGroup 6 0x2bcc02b8945132a22fc1ed858d0632276c085810d028e234447580eb01061d9413440eb8aea163408580eb03263e8425e40eb86f6106c7ed886101d5051e5608af300ae25144ca88bf13b643e40978147050a09a4399876505d2106c22c886106f603ac7ed410d8aee052446940f78baa2fac16a8313181a1db41b5864f07f604342d791ad21761dbc0c6879d04f5033603c835904da179c143829706ba09841af8b6316ee003438f8177163a0c4c56089db01c22d3407b81d90dd20604351823d0e96017c06681cd04ea369c20f874d077509d6115807916ee2b04143898900ae2bcc6fe8d1d02c2034c063422b85421cba0e6c3f10eca08ac15d40cd852a25e45fd80cd07e209d2066c29512f22fec6d383190d4625fc47588b5127a18441e48167047a163420f83cb039a1a9c19a80cd0af10736450871f1d66060c57983eb0515017e00686a3047a2ddc18c89db0c1218a438e81cd00be0f2419189af12fe25e43b288eb17f615dc2ba8da7000a107c1bd820f109e228414841cd8c521a8c3a5823d039a25fc4c5823f1b4e25a42de41cd8e961d3418c86a311d61c741df83bd039a229c24987650522083c114885086cf0efc1de83bb114e107c1488da7131626244758493058708a443a41cd8c521fa40e6898a83b30c4c1b387ac839b251c35186ef0e9623ac6c681cc81ef2d345bb8751181a1db41a181d901ee2bcc29e844d075e0b0c0de815f0c1218a44d742c3969a2ddc31282c30c1226ba1b3cb7706262b047ef83670ab20da45798d1706850da6189853d0e5e30343cf83a286cf3f7c679879f0e5d0d7e189871106be0d8e74185111c92350a1afc71106262fac80482170eea0dac3278f1486bb179c136829700f20a1c0db82f704c6305c39890f08687015c7ee405d8bba01cc0ba871300a2079402e8a0286830aa429e429780f22ddc1ae8b7084d3363436786cd0456121a130c07921e108167a28dfd0e5e0aa4150829b0a7a12f481c81de83a30a5430888f283731df41b141b7840a02640e841838e5e10fc14d807680bb3d940dc81b7039e01dc130805d13fd01e603c87c301c20d8414385e704da06048018701198e060c55d820180a217740fa8204812f057c606807c80f303841b08ac300f20d7414b407981c20d843e2826d04d2179c136831301c20d841438251156e01e42e081830e2a098c03987df07c63e2c14f8201012e3474069911084d30e4c134403987e20fcc01c428781c221741a08ac083e71a8c3aa8e4e81e703cc143415382a60b420d0c809062635f46e184d082b305643974155855203c615c812881c342840aa818315b621741ac80e104da179c18980f115a225f40c040e182aa060c56d81810e022aac42e85e704da0ebc1b4839715b20c4c3888ad50d460de456880e1101a0f6c1a18177001a2b741af860703e61f9452c903912f21d946aa8ac717f6233447480a7190a0e640d085e90b690d7e56d880d03ca2aac1af8625195e132a1afcadb07b61f143f6836713120fe41af434384da2e2c2af834286f30de456a4397a13e06021b4d0a103020da456a85e704da0c4c0aa818315b61c04555885d001a2b741bc8ad101c207944068dc307b62e2c29e8177158e0e5c02b89890f8a1fb42d991c286f305540c18adb0b82331a1b4c18106d22b440aa818312fa2b6a1b4c18115b609b41bc839f04d20da21cfc097013647aa1bccadb030209b41bc880d06d10de656d885d0bce09b41bc82690626370c1ed84bd08c206ec0bb8853072f0ebc3038add23361eaa1bcc15515b6217413683790b6605c4143865f20d90de60aa818315b637040c04369a13e0a5a1b3c5b302e200fc34d415582aa42821b2c04d17250d8e154872e82ab09b42f38adb10ba0bdc1ac81550e2a098c0288313050608041b2818106c628ea17bc2630e2a0c4c17b829f0ee608121b1c715248e1574102836315a90d960288adb0b6601341f180aa86c7331c56d435f80ae2b1a0e8c7150626026c2ae81d1053d0d763a1818082ab2b6c850885d0bce09b4134921f10420554131435b86ea00ca0a6c7c5029a249c540837717262a1200ad1cf00290d4e26e85411ebd005600a84bc86a320346e187b30a7a431a1a7c15f057e0b421a6c55f05721a721a0c35f150d0cee2d485b10baa036c543835f06810c1e2f98b1d165e43b41e942f187ee1a1a167c2c3054a12f211cc373150d08765608adb04da317210ccb6b16c6220c17890c8839b124c1de41c7839a071c2de41d595822e3c1b68f3d1549055e4f98abf004607a456140e98efe03a2051cac10cde1f242e08ea113a902865d08110807b3fe40518ac101422ae401e87c90f8e39e40c889d50dda2a340ba8aba807b0284404803d15820d6442e85e70626014438a8c951f1628ec7f682cf089d0286404803d01462adc5608ab10b8202843e48abb08d2179a01ec0a304722afc560803d009a1f143e486e90432028c11c81d5157d00f60518239007a2afa051c0a30ca21ce402380a39582028c10e8269060e055c54686191fc5055e56080a3043a09a4183880b0e161be45588abb0ace055c60e906084d321745f585e6843b028c4058abf2006309410e40a39582028c42e830720061ba47f6880b0875028e2028c1d1fda202c560833b1562028c2af834303d6179c546870b060d028e7f68405183a)) (q (ReplayFast.packedGroup 6 0x7a43e3828f05ba1da474287c906be0132032c0650f8d07d63e38065051e0b740f48e850832054e406870f06a6159c44a40a395862ae43a1835d15722afc0fa87c70e02028c558401d8bb2159c3888051040e208426f847d00ee0cfc00e8f3f1831028e56181e90ed2054c0518ab682a71da4397829b03721c4415685671a86411c18784bd00ee0afc0a941f5957e1f1c55c870115620abc1b5891506ba1c445628ac303d21adc3b48e851566328c6828d5514de37f47a280510bba1f240fa89d5097a159c5c2846c86e32fbc7f3877486d70d743888ab9158607a43b490090f8e1c04558827513aa1f221aec35d1571034e069858a855f2ae4561874315722b0c55f87c70e060abc54643698ace1c3c24543678ed20d7e2b3870f0ec10d7673c8a8c86a71c3c2ec803120e6014c3ba81f51aee0c2e18584bc869b00341e6433d8072075c1ad433b9e122a1a183c47120f50a2e14581e8860b20340f28c4507610be6028882102c60d4c6cf42f787ee2bca17ac37305c3186455242bb951e0aea16ac00d0eca0b82169c0630736241c21a855508de121425b42bb856e174c2b392150d320b4440692168567174c2b392150d4210f401f42b195b62de45bb89db19ee15a4584409d870e075c04e4297856e30f2145c7690409030e4068313070602340614287823a114a13dc6f10e0a2d8c1018b1c83bb09ec55e408d83ba100422a406d811a01b2141cc75002909ee1bb8a8282bf0b3c025c04b02bd09e654285c5169509d6389807e84db0dfc019426994fe05d458a41ed83da099a132c229052221d2130cc9d0b0503be31886330112071c45780ee847f46e45768abb099e1fac092c2db024905161ac81451c4e303c07a80c2845b36a4267421f8e2209fa10bd21705a1007e00f91d6826b2c241b7836d150e04d4552420d828a04d47134209856e16a20fcc2b70b5507b62e986e9170207662508ade83531ba46218b80821304240d441bd83f208b201bc4a1006e00fc61e41b7863a09320d9c9a1097906a60d4879882bf12f40af82d0815f02bc3b341a1863a12a20c9cb6723b232020c6c31b0926133445183b70779013e150804e83030a6c04b801882ef2ac42e38a6e828b05141be897081cb0e1c072416d82da2e5c00987c882db2afc5428b49124d05263e38c851e95051e20581bc82770dc40a2413396ea0f84578412ba4262dd2078c2cd01e104361108cd10dde410a07bc88321322d8a075c1e50bb60c12070c3f703ca33a42ed8ebb060a0c447ae91f681b300c425c8ce8810702c4068407993ee48e43f9404f88f20bd2025c2a9025100ee13c827b0e2a013a01cc26d0bce0a1c03c82970626020c025803921da06dc38a8263053e08d406c90f0807301e4041804b0be62d3401d824502ee179c136829706262b0414380e106b200e402881b70e2a0bdc131829f0f5a08d42a38563001a2ddc07580d9110503ae3f48343131e2bcc49890390d0206fc2854039821a01e4041804b0be600ec1228177165e0a5c0708b1d00721d441308769001a2d8c3f4848901d6262a01cc079007243c2075c913128e03ac2d14039852e01e42f3826d01ee012c01d824500f209b414b8b77001a2c7404185f3169a05dc59789db050e042c07084230bce12240ec86e903021d2c095892d131635b43a68039189504ae48989470276168a086c0790106012c2f9803b048a05dc14b80e115820c6414385e704da04343dd81b705ee098c5b18c171ca21cc45b5410d852e01e42f3826d03021a943518ca501ef2d8c317872e809700ec156807904da0a5c1ac85e7050e0b540f2803b048a2fac5bb8ac1009640e45798057128a244447c84210c322c74406866f02ee020c59787910216038412880f7148a40245b186e90302122462b86a3213212cc19e8995110608ac23f810d0b661a6c15f858b129a034a086c2650c7e168a07bc07904da0a5c1ac85e7050e0b540f2803b048a2fac5bb8ac1009640e457980571312108400683db02ee1d4417c87f1097a18940d982d081d70cf436a404b901a0acc85d834d0a7900ee03c8b770106179c136829706261e44070807915820c64143810b08461f4c075817701ee2bcc086812b007606dc38a8263053e2d8c11a86ab01b22daa01dcb4d0c122cbc31b856f13b643b4025891303da00ec4c4898f12f6243410f8931052a08fc0b6874b1d2104ae14b8079050e179c136835905aa2fac1ce853d17a21a92086c07901ee2bcc13685e7050e03845608319052e020c3e980eb02ee2cbc2b783130216108c475810d16c61c440db804b17d6085c29e404b93162cbc31b87d3169a43b43048da70095043636180791582038418c8083165e15bc3e988eb131625fc07b8af304da179c143829701d605dc18989db06b2060408680510e2a186414f828314762d3416982090562083414a874b14a20d9a086cb2f15820c6431b83070272079416a85b3060a40e207bc07901062cbc13685e7050e03845608319052e1f4c07581770c6e0022075c3130046202409581a10e2a1c443528b63060e04cc7ca8bea81070a5c03c8083019b008c878408386ba179c13682970626038403c8ac106320a1c1ac817704c200345bb835f16c6033416a8beb075e0f6c0c080f7055615942af903915e6015c45f808304560adc256833a81072c7437786a31582) (q (ReplayFast.packedGroup 6 0x159c07282ad00f60adc34c81bf210e0aec8ec407b855a159c2d98b0300f6058c15c83450d3247640df908681cb003400380af00fe2d9c06c87c701fa1ba458188e115760f0c4c4834d0f9222fc3c8802b01ca07a438f823f00d22b548ec8319045903962b385b316ce2ca403d863700a2058c0c982551c2e18846c440d9800e2aec58189cf0cde25ec02b873d0e9a3b9c5768b5f0e96181c06c847b069e059c606818281b3001c55d8b030e7a2d7c02b8aed1166273c06c8b290f8e03f435e8069194e2b5206cc00d12f61d343a58323078e216c45983c31d1a15bc48b831f0f8e1af419b8d0501a1035615582ff0aca364a057c0af0055031640680c480bb17340fe805c818b07ac0759038815f001c3e3861901f9028e30c83130706139404e803b0d0629a204ec5cd0b5200fc21e8fce811f1734104407f800e03ea035c80d181a1ea43d5855f061501a62e684e709d6043a032c2b3202e187c1888065023a289c60640658ace0cb41594037a43e00c406c901718ea0c442ff402b800e040a00ecc0d1bfa46040ff4007800e007401b80230ef607d43e3826700d2106200ec01d000e00dc011877b16ae00ac3e387c90dd209640d485b30026349436e817b00a2126c236402b804600ac5ab4037851a00765cb8007003a00dc3e3806504ce07a43bd81a9083101961988006806f00dc00e80070f8e1ba40328267048a07a40b282fb0ef61dfc0bd91bf01d21b7460e81ad0936073c1744065800e0cc400e4037803a001c3e38331051d0076003815716e6007401b8b4f16e61dc441d8b0b0f8e1c0458f86db018900de3e387010b0e2c7a00ece79154d001e00e9081003a01ac01b8065000e0074051807f011e1f1c0578aeb00ae262404e40af855a02ba04ec00d04b20ab43c987eb015e44fc0eb8494811f00743a1806480ff0a4c00e4007803a001c035c06500561d0c5a2808f162a09d420c4007803a1e44003819880bb00fc2d44007803a176401b871300ca1d0c02e81d9001a2c044e5801d0f22028c3618b270c6e05b40728ad3171a001c1f28991116a20c4129405d803a00dc38985d90f22076402e4065803a2e5c5ad4037803a00ae13b87c6803b00745ba8b7b006e019200ec02b014601fc032806b16ae2c0400e8b45013a080c1088b14813b2d145808bb3164d00765ad801d162a1f2438885b30b76171c5938a7f01e607e2035c065013a01ac0cc8b4b04ea31dc596406b80d60662057c34f0372212a035c02b055a01fc583806501461b0c14b8b2d219a1c7c035834f02f501ae0068b7315e204cc02b806b19be309c47086f5024a02ba04ec06500fe00ac388809d02b2204c06a81e90ed2016a06ac2030831013e027876902ba060c03e8dfd058a0b4406a85f7018d0566388801d03d21da40ac81518b9a0cfa00ec711003a17642b38151057e0ae425e904703d1054615682170d31027603f80a3013a2d3c0a88b4f1616080c062cbb31661027601580650536007410189ee80cb031403f809d102601940f487690e621cbc04f870f1fbe166c13f409f8e6213143d582e70629027603281e90ed21cc41b4809c80ff01fc0b88b5b16ae1c44189809f03da2d5c04f841882e301fc015817102ea069420c8275033106960b88711062606940f6c203061d06960b8841882eb00ac03f817116e62d3c3e4897d0362080458f417182e205d414b819984ce1f1a0bac17100bb1f1c0b686e900ba099a0b8c121055e2dca03fc07f018b0a3c3e3407f818a03b4015807f00c9031601580c52379041e34b88530d36129c2b281e308fe3adc2c540c5855a0d4c04ec2dd0f8d01fe0f48769040a041a015c0a303ea00ac5ae807f160202745a2841918f634042e08268813b2d6c5ab835f16022c9c2b787c70f92004c04e85bb162902765ad89cb04a21b0c258870d129e02744448ad3239a0f9428281a50ac101fe0fa802b16ae1c4404f8b45083201fc63f8b14813f04845ad402b83ea00ac5bd8b75006f06640f4402b83ea028c01b87c70f921c041b1802b009a03140ba809f04f1031600685b316262be46eb8609068e09cc2a48aca813f10e4026402b86c61f243e381f5014600ac13381ed001a2c1c5968b490ade18dc0728ad90d6e2fe2015c7c90b6600dc0fa835d06c61f1c38087c9006e07d4051802b161e26ec57c856f03d21adc4fd850502e100ae2b3800d006e028c3e386e906c607d43e480c5078616cc5c281e90e7a1d343a586bd13f61da46a182fd046625e446f88b1064610dc015832f066e0ef418f811b013d08ce00686c317f62eec11982a71e3e133c1358acc854f1b0c1ed82a707ca0f9c03e891f015e0e9c397851d19ae0ba21b1c7c70dd21f2401b81f506c601341b5826702ea09e21b5c31300fe0c3a1b1c7c70dd20484133805d03da05b202ec38900e6280c028805d0a5e03d412a84bc86bf17341aec1e9067f1c4459587691d061dfc692905d007e3f9c2d5430f86c607a20cbc00d121e2fec2b78637137a30846588969015d048638881e90ed2402201bc1f516e6028c09080370f8e1c0458f87c9032e1f7c0d84037801a2c2c5b987c70e021adc58f8037166215bc31b8bf915ba02744f040378e2217642b38b8507ae0dc401b412196e60abc5a787c70e022c7c100812115110abe30c829b9e022c7a103c80d245600fa0fac1f500ca) (ReplayFast.packedGroup 6 0x73a017c3910d46108c5bb89db21e200bc4bc8bfb00be0f6c031810f0c2215bc0e78319024900be5bb874b0e9a1cf487883910d46276c14a839b113e00bc56d8319001a0a44034898b131204cc295820f058501a60d6811b082900be14a802b0e961d341c8879107ee018c4c5891301ca182479d802f0511018e3a5874d07361cf41c88791084606b40c1841502da043c02c806280872ddc39e80688027002c5bb8b59224a002c5ac804300262d8c5ac8b7721e23a1413d81cd1549004e3748b79169a1b0c37786f1163a2a9403f90f1150e004c56041df822a06742ae81d2810f015c45f83430d92332201acb7700ae2624053800907b6067456d40138e3e1bc455286ef0f22108c5bb89db0d7a004c5798089006a25fc4bc88b517f63ccc03140358c522ddc30489db00262bcc3a5874d0d461e442118295051200ac1d781ed1182018c4c4898f126200d428e8087022a2b6c18c808b026504565ee81fd22b100d64ed879116ee18243148085006a107c619867f037e045417582f115b5021604281c5006a19fa031c02b0c5218243a5874d035a060c01a8063083e24a40ef41ed925a262c0d68183006a107c0efc16d0cfd004e3a5874d00ae004c4c4802b035a3bcc241841f0eca038a021c00b21e2002c5ac804316c62de45a68ac103da02243148b4d16ee18243b48e8516b207346fe8f4500fa1cbc55284e10426062c1d7819b05121efc4bc88e70141062e83d818b0dce2f9c83f905d0a7a077a0f6c00b16b2010c5b18e8500162ddc5798b5900862d8c07681cd86261c44187400d801a07320f5c00d047907a600681f2831b00340c641d9801a26720ebc00d064501be006806e80eb003403a4139801a04e205ac00d016906ae00681aa839f003412041c1801a26ca0dcc00d0f2d06b60068a508353003411241a5801a1b5a0cfc00d045d066e0068b0c833300341134193801a116a0c1c00d12d10606006872882fb0034416417b801a42320bcc00d21f105d6006914c82e7003425f4171801a3bfa0b6c00d033505ae0068ea682cb003435a415d801a309a0acc00d1109050e0068900826700344754131801a1f02092c00d11d104760068916823700346b54117801a339207fc00d189503f60068c6281f700345ff40f3801a1fa2071c00d0fd502be00685ec814300342f5405f801a1fb2021d0f116f22d34560871f00d202240068b4d16f218a41c8871f0d461e442c6842316ee276c3a5804312fe25e44c08983128e2fec498879705aa1fb403180a1082a165448c805f001a18a45bb8609035630cc33f81cb0b9502860068b77079218240e081431b4e05f456d80cf0675018e006862917f61fb4473874b0e9a1824031802b11fe107c6d3819f023a0902021c00d16ee1d2c3a68b4d0c120e4438f8b790d861e444ed82950fca00ac1d7802f00be2b6c1fb8f0920f6361c1d28d7f05461a1c1258357210603fc60680a1097900be00683c710e60ef431486a3005e24ac4a289890f2e0b543f6803508ba107a017c00d11da1a8c49d80431746245c0178a910925010e48688b31276010c19583290a063d82044c10f012e14f415280fa80d300343518ac116ee276c5798057128a26243cb82d51de6022420f88a7001a0ee418d874d00560a5430889790e522c34466816b0d9500ae3a68514802700341dc831b0c22033c394400b800e00ac5a9800b17362d5a005c02b16b60cc40158b5b03d200ac03480af0016001c5a987c70afe1f243748d750b66004c2b382f880d300ac5ad81e9001a16340158b5b015e3d8c580800b0cde2d740038b531572272c07988e113121f1c3e48661069a35d407180fd04ae24642e4811700d22b4c1f282c70d921faa08bcb0116b6272c575913f0636152c08d908681fb00342c6866f055a0adc2da82d1012e44fa079c71f005602bc580800b0f22001c5a98ab916b6272c4bd88b300ae09cc575850d0f8e35d40348ad30606329c0bc82c1053102be057800a81d317342738c0d1bfa03a206ac80d01a903a640680650b9a139c0ff806b030a1c6a055c097021e0d0400c408f855a20342e6808f056e1a6c34b88531eaa078c2af8117095a29742c5400b80562d6c5ae8791000e2d4c55c89cb168a02ac5808f6301d218a4304825d00163b9c3e3804d12f640b40798d7481d300ac5ad80ab1ec62c040038b53157204c45808b4516ba2d4c3e3902d1aea03cc074828c81e700345808b4516b626243e4817319a62b4c5c683e50ce903a60068b5b12f6015c1398aeb0c0e0e340798ad281571064015800716a61f1c374902d1aea01fc0b987c880ff173c18980510712098c14083e3015500ae003807f0055022e18c86a3077a0efc24988a7041e0992015c0070ca60034015800701d231945b28b4715762d9c581841907861f1c81680fd024a26240458cd315aa476433a8bfe824b00345b283c312f6015c1398aed0c0e18241c681e901e62b5208ec00d0aea182427485ee821f025c06c8bb682070034304824081f70aa404940f382be025c4d040e98056001c20c87c70dd240b407e83130b9e022c052838904c60f8c02880ab853e08d405540e5812e47dc06cc2cb030100ae015800700ff31945b28d2d06622d92015c0070ca63194015407b981a0612015c0af00fe00ac0038abb16ce2c0c06c88e10f8e1f2437480fd0b66)))) (q (q (ReplayFast.packedGroup 6 0x225a017c00100162b040178af30ed22d645bb81210e622a9414289b500aa22c4466812e805f0ab4055400580162d645b186a30f221c7c597842300022b045bb874d0e96001431b856f008600bc0298aa5042600c40a1811d0332066c4858adb075e05040574031954a084c597856f0c6e2ddc4ed8319063a0c7c56d83f700b600c40d083bd0792075c4bf8979116a3d5c473819319c1016e406901706220f3c143405380162cbc2b78b590d46000406283130c322a1c5078b1d1a5604e43a88adb009f0fdc06a402f965e15bc31b8b770e961d345b186a30e3e108c4ed86070fc6183401583bd112200bc552821304e22b6c01881a11a1a04c2018caa516c6203459789db08b212340188b1d14561a9c0708939150e283c1114031901a17647aa8567017241cc0188ded03c63034029801b21ed00be1c88b2f0ade18dc35189db04a2031430c8a87141e2c7401783a1091234ac17181bd022d010e2b786370d462b045bb89db15e6013c18d8b7d0c1a328c3b18482800b002c5bb8b590e961d3435180010cde2b0415680ab15e60c6c02b8945131248f416a8043154a084c4da80550eb222c40538005024a1664368404380162d645bb8ac100020ab40558af300ae25144c482d50d4648f447c83b906361d2c3a6866f0626186458e909909121d44368822b0556151c2b2847f000a1d640c086bf019212dc2d9858a800b2ddc5608af307720c6c4ed847b1b4205bc45888cd024a425c0bc85710ae607dc1f780048007002c00190f0805320342e682ad056e0a5c104810703f1000e0058b79000217340058ac116b22ddc4ed874316e22034014800302a21da4552802d15e63d146fe807d087e00fc17f818b202e111c34d402d8426015c3ac80551132262430680a701c60574015863b1d2a107a001c00100162ddc5ac874316e200a43a5874d0e3e2b044ed8b630d4600b402780e915b60c64006804312fe25e445a88c1128e04cc5fd81b90aee15d40b88415000a0e6c1078f330005010e0748adb101a01941c88b630e3e2d645bb89db03ae0a241d78207005e2a1c0628853029e1c6c1888350805f0e6c00683190d46010c04588bf128a00ba027cac116ee276c579916d06361d644bf8979041e04cc4668575031900b65ac8b630d462ddc3a18b710e961d3438f842313b61f8c306802b073600b457980e915b60c640068271154a031454380430116179445f898901fa037c20f40438262056408e88c5129200be4c480df03721052016c6a300ae25144c481b905aa120c20f863b014d00a640685cd055a0adc044869b05a2307c2d5400180162d645bb91250016033400590cb005a0004409800b16ee2c245bc8b4d15822d64014802f131225ec02b90ef04e62bcc5b5860900c6013a017c00b16b22de40008813005a00a4584802f0be603ec0b480f315b62bcc3a88068805f2c245bc8b4d10262b042c6806e80531e445bb90d116122d3456089db16c61bc4014898b1312264445a897b10621d343a5829500260f1c35e88ab10b60cbc19b80ad063e19da014cb6316ee43445848b4d1582276c01785f30051006606c80970cae3b2c1d38077031e012c00c82a105520982017cb09169a2d8c5bb90d1158216340218af316ee276c87886bd0052189431480d9012e0b440498607058a0aa40cd807706323b2c91c8ada805b0004409800b16ee43445848b79169a2b045ac89db005e17cc597802d16c6020c4c4897b00ae43bc1398af316d61824027c04f00b5020e5b18b2f0be6204c5848b79169a2ddc66580ff02d21d4467b8af300d302cc878402d8d4600a44c589891322251c4bd8831247a004c016841f07ce1d9416b9012805f0004409800b169a2b0401780691312020a042c9fb21e101a65bb805700d1020e0058b4d0002204c017858d16122de4560806f808601a65798063a1e23a1402dc7691e8a1cbc02d8fdf043d010e0cf8b7713b60c6c02b8cdf07c205a445f88e10a5a394c2a5812301621192017c00b16f22d645b1804321e22ddc8688b091582276c017898b1312264445a88c112f620c43a6874b052a09cc1e386070c12216c0af809713422b6c67b821d1b9e020a017c79116122de45bb89db0e9a1d2c01486250c52036404b82d10126181c16282a91dce01dc4bf89831d96251c41883db24720b5415880ee80531d2c3a6819f035a1fbc079806f038e107c3a8839b002607444c185471062044a000c00b0002432a009c74d0e960a541dd4001805e002c0098b2f0be62de45a68ac102362d645b190f100022bcc3788aa50dde1a8c3748b2f0be62de45a68b7713b61d343a586bd00c6262c4c4898f116a23044bd890d12620a541e3802910b601a456d8319023a0ccc2b7884712c6043a034c9db073621b45798b1d0f222cbc2f98b4d16ee0a040728a8713d6182404280dd02960762031c42300be0f6c031810f052a0f24308856f12f201a40cd40018de22a943778b1d0dd22cbc2f98b79169a2ddc4ed831b00ae021c488898915b606b402f818301e60a0412f86c7150e27ac4bf85a302fa22d4000820f128500be00590cb0016004c59785f316f22d345ac802f02370024579807f96ee43c414587690c1215bc03e872f09c20284486890b1312260402f828907b630ba004cb7915822ddc00480ed20f22b6a017cac116c600bc02140698632) (q (ReplayFast.packedGroup 6 0x67415282cd20720b2c094405d8d461bbc0f5831b00ae0ee44a2898905aa3bcc20f83cb1142004c4bf8979116a04cc4668eb5023e09342438cc5019602fc19a821502e9015601f85cf0b5207f4167404186b239a4681853f00820bbc0dd8e5c808339a4681853f059e01041b680bd1549010607c8f0900e22bca01fc499093a31d40ce402f805e010401f8001005e09b4012803906b20ddc53f8a8b14fa2a0431486ed00aa00541fb81152066067411090431506016e6068d7a80ab0ddc5448a7d151609b40128039032a078442f898907b6331c228819d0b66375c541849908f204445f285a900930404177403f805e00fc020cab9156e2aec16c8a6e807f00bc000802506ee29fc5458a7d150200fc6eb8426807f0004136858d007212c438a803f07ee077a01fc6ed0d460ddc4d18a8906fe00e419c819503c20c6c4a2898900ce06b4779841b083e0f2c47a801312fe04cc75a845f023d00be000802500720d642a9401582020182006c9a1097a0afc0ed80f5028d000e1fb8f09060d000600580cd001a000c374800b00022b045ac8015005e00fc5528705163a0d9c878402f96f22c240178ada807f002c04240158002002c5ac8b7702422a940a9870516390036005800316f22b045ac8b7713b6003456d8319002a2c2467b8584802b002c0018b6300022d643778b1d0de20b82006c0010016000c5ac8b630dde2c743788aa50c3243c45bb90d116122b045bc8aa50bb200345798b630d46276c01f801d165e15bc31b806f00aa0192006c79116ee276c1dc80490c322c22001c00b2196000c0058b0916f22b045ac800d002a2b6c1588aa50e2200be87889db16ee061c1634015801a1b0c00589db16ee2d645608b7900062c24868879100922bcc0008015165e00bc552821321e21cf43b4801d0e5e10fc03e83671d46287c80b8b1d0dce0884020858b0b66176c0cb8a87112e348a020c0c90cae33841ed82c8805f002c042800c802b173461d807909ce48e400a84bd1e7e0e3a006c00b00062c245bc8ac116b22ddc4ed8b630d460034597802f15b633dc18c826f057a15c44608947247a1512017c00b16f2000c4ed8b7716b22b0458490d10f220124020800d165e2d8c3518af30002007431b856f005e01bc02e8aa5042606a43a6874b00b6183401583bd012221644c58991116a251c099883119c248f418f80d10386107a02ec00b165e00044ed8b7716b22b0458490d10f2201245798041003a15bc31b833916c61a8c128806300b901be5798b7916ee181c80b8289135e0a744bf89790ea21d8c3b2873302662fec47384e1063e05cc02f405d84a2002c597800113b62ddc5ac8ac1161243443c8804915e6010400e856f0c6e0ce45b186a300de2a1c0328b1d141e12240b28d2b022e0e840d2805c80cb159c00e80650132102c13e84d90b1611e423e82e91a8a056c06340658e2a159c823874d04a21e4460684bd00ca1cbc0b3853b00561a644558091037e395c056406f8002002c4ed8b7716b22b0458490d10f220124579804100aa01a6034840b01ea076c8428657036a01f43cf869880d3303403d84bd0e5e019450f867a80cb10fc27640558ace1c54028816304aa385c6c4402f80160034597800113b62ddc5ac8ac116f2000c58490d10f2201245798041003a15bc31b8b630d4619bc0298aa504261d343a5805b0c0e01542ed85d9005d016e144819b12fe25e418e831f116a3d5c4738193066d01560058b5900062b045bb8b090002276c5bc90d10f2201245798b630d4600340208053154a00743378055005e159c7aa8ec50d4205fc0d789a1181a09fa02ac01d00aa1c6c02d8c0d013d01562b38f550d42076c60682f30f5e026c29d821b0629014e597801d0ade2de431b833916c62ddc8688b091582094402a805300c716cc2ed85d902d62a1c58e81a5091234ac1d0811700bb1d940db40558c0e405c91489ae80a70944597801d0ade18dc19c8b6316122b040298a8700aa2c74507848902ca34ac0d283a1022e025417281b680ab159c38a8f550d4206bc60687a880a7014c02d807b00a9016e20580f503b6421434d81b50cad015660684bd0abe37ec34b40538ace20847aa853f02c50076156801c8083002c878401d869e025c0aa81b2801b002c5b189db16ee2d645608b7900062c24868879100922bcc00085cd001a139c00e90f0807f17342738c0d00f600fc8a884bd0b5214e45f1400d96122de45bb89db15b633dc1588319001a0b1c020826f057a158411480b71182085465d80db00a615d42498435115a0c0425a88e112f6075c2eb40538b9a07e2024c31b00ae0f844708989014e12d40718561069a167416d8213042a13fa021c3f703ca03ac1c291a2807701dc49284bc806301741fb811509460672017cb2f163a12242b7863704261a8c5bb89db150e283c0248d2b0446045c2d080dd0ec623dc18e8f330e9a1d2c16940298442028a002c0c5055a0d3c189802907ee0e0c227802f10d2001401d402f869e08ec11b84bd05da03c40b040298052023a016c313070631d4674803b06aa113c0468005820a4072001c00b21e2002c0018b792196002c0008ac1000a00bc3b4880d165e2d645bb89db0242054c5528a2b042600b45798f451bfa1cbc17f8ea305fa3c0c3b486c3101a1e4438f86e701c20884507825b032e) (ReplayFast.packedGroup 6 0x2dd4006856f001e3edc1fb8017023a0c9c00940178ade18dc06d89111312169405a84810182006c01091f68027000449d874b1446004422c801f2419003e2b786370d460c6c5be8ca302661d8c248897f03ae00aa006c00100062afc0058377150a079401c85b3002a2cb42dd8b1b0716032403984c900a21f0c1b0800f001600e41fb85b300022afc1bb8a850006005459685bb16360ab42648b5700021cf45b4815512820032007c00116ea2c6c5b08b570d462afc00191630e8e0c6c02b8945131248f40338009083623b4009800f041e0cd445b893f04161b02009c2ad04a22d8408f824d090204ac00d8155048e01da004c63f07de029a001c0010006004c5b281b10011004e001800100262aec0c890e480270004001801306ee1482009c01300062e6c118401380060004611400586b62a8a001c00504860014001803d06b6079c20c4003800a0004076800306b62aec55f8aad1e120d92001c003000200148de8b9b20c500160028039001500265c98b72800b00044388b810f8a01342e080a517b1000e7848418800300040018005001200040028039028a000a002c0050006000401c80c30066004c1bf82391581004e000803900060014061880d06b2079462281530bb603ac515813f027a035c3ba803a800b000c0008005004a00260ea876921e1001600280cd000a2de40008003007241e40198ac106e62a1c5a68339024600245798f0900fe2cba002c001000600e483c835b156e09b412480e71561000e00080030046055c002813b21e1001600280030002011c01c40058002000c0118005004a43c2002c003000200e41ac8809049d000e00980191582000400b8a8706de2c244068373154a000c5978b6316f22ddc01c8b59003a2c7450786ef004e2dac07b81a7128a001402b8194804f2d640008359101a00e4189808d165e2b045bb8c0d004e015c0278af2804f1224377880d000200e448889451f0a315c156822102aa00b200ecac100022a1c1b782f51611005e00c8b7716b237fc00c8b6300062cbc000803900262b0400b836d154a0d2458e848916b21bbc35185db16ee43445848b790672009c5798053003a15bc31b806f00d1009e35185db07c20c6c02b83a919462514312863f0c7a0ab418b811f143e0a840f780d2802f004c00b880d000600645978b7915822ddc000803906b22d642ed804315e6015c4a28027163a28ac38d80f7027a01aa00cc029000600645598a6f0b7e401a014c0010052389c00c80031566004c01c8ff706920522014c019157600040098003156600e46e98ab1004f203401b40198026000c000837706b604ec00b8a81151600041bb835b0276005c53c880d007229fc37680270032153c3128637055a3d52013c37715120d64406835b062602340f0873d07ee2a0c60680d4803326242a782b501e5005e4068313000200e45f581e518ea157c2ed84db0555004e001802f16f22d3459785f300322a1c4f58ac100020dbc5848373154a2d8c4ed8b7700722d6435180270dde122410c875702ca1d9400b897b00ae004c579841f01ca071402c4017922225144c485a318ae017c06d822107b6005a013cb5906de2c244ed8b77004e2bcc01890f0804f1a8c18d8057077205f44c4805f01fa124412f897f116a04cc2b98463041e0cd4067802a8033042c001802f0be62cbc5a68b6316f22b044ed8b77000200e45ac86a300522c7487686ef09121d2c10c81eb0eae1d443b2803500820db458490d1154a009c1d4807515e6061400c898b116a244c4a3874d195a315c1e3839b0f7e15cc29581f110b6020200cc0010072017c0bd83db003101062448b4d16f22ddc00080390672108c1c0825101da2bcc0728059026e025201ac8c711921054009897f12f2244c5fd85a30346017a014cb590be62cbc5a68b791582276c5bb8001007212c42ee802906da2c2455281c901760ea45798dff006a26244bd82730c0e182402540358d46000401c8791033e1fbc02f80fd02f6107c20d83db0852006400986090ade25fc4bc89810266239c49881a1014219fc27181aa805312c45ac8b4d16f22b044ed8b77000200e401480ed15e632ac018c4230d460ce43c880e50c1215bc081874b0e9a25e414a8013051207b41928132805f000c0178abb03122ae2017c00106b60ddc001804d004a00e40178029084e2a02017c04d025900a638a82808007000401c8003005e2b0409a8b6316b2000401c8359060a2b045438373154a186458e86ef16ee43c4000835900720c14018819500ae2514014402f800600040178035157600041ac8039060a09b455c861902ee331a01ac001000600bc01c8359060a0ddc5448a7f006a1cf40ee403580020d6401c802f060a09b401881e1128a0ddc5408a7f0dda00a64068313011a303404e84810052315a017c20d0071005601c835b09ca04ea001c02f169a2d8c5bc8ac116ee000401c835916b21a8c0208a8706e60dbc5528b09000618a401a8049163a375c37781eb0e96015408a9033002a043402d8b6a80ab18a45bb8609150e2b044ed819522da217c18d83b90f2a25fc1f683ef0396046445a84150736085419a40498e2a00fc2e781d317ca16a42ae8048806b067401a82f680072b040008a8706de2c241b98aa5169a276c5bb858d00720ce402a8b1d00ba2bcc1fb81150006))) (q (ReplayFast.packedGroup 4 0x2c7a004c00500122cc41c4800303ca002c01c801b101630d47e7830d0019006e5b28b5b0d462b0c18d800116e61bcc34f8b7b002e07a43e28a330b262514375401796b62d9466385910b1e1bac67880f28013000c000800516e62d9427280391735001600482df0009002600480011ff10026002800b0072000c0048017134e00663288044802f0014379800b06b60ddc00b800900321d0c3aa803907ee000c33780010a4241344e589bd0c6e15bc907898b131226345ec891312f6258450180510e92075c06d85a50902123c00d810920720bf44dc4019801600e41fb8003022a067432584a3069500260018005001600e4004835b00da269a004c00b000a000c3a1837706ea00e419c800114fe00540044017801600e400b835b000a0d6439d874300062d54007c2ad1f4e003a00bc005002e1d0c233401780160dd400280390672000400b80098eaa1bcc7db904d00ae25144c487c501e62eb400481c10b261b4c36681fb0499005e1ad80390006000415b8e13029a16cc104803f0d060c5a009cc2d17362a7a007c34f02aa12f2002c001000a392a006cc1d029d00160008b61157e00140008003001600e40068651219900360008003001600e455f8377150a005459685bb163601cc0f285b307161324501805116c22d5c35187c313ae) (q (ReplayFast.packedGroup 3 0x2401e8403001a3de41ad400d800600240548418801300040078abf001a00e41ac8009009a000c3e286e90e120c22007c00d0072000c1ad8009009a1f143748c7c801b1064004c00901da001401c835b22f209b2004c0010006001401c8551219900160038003800200145b98b651586000c54483771735000e000800516e62b0c001835b0025000e000800516e62b0c001800b002a2cc4006800500022dcc0018ac30016005459880090072006434f8b7b002e2d6c1c48b650de6277c663800f128a2624093859301e5003e25886a30072000449d811d064e43343a2800f002212341904009800a002457a400d9d2e) (ReplayFast.packedGroup 2 0x486580011ff2000c09d800a8007000c00090ca8007000c000800915862dcc002835900720cf40038b1f1d2e2cc2004c0090002344a004c00500120004001833d04ce00340078c850729003e000903d001b099c5968c851635002600283590072001e001800718760a0a003c003001200e400340098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304544 : (runProg 6 (evenMask 217) (s2304544,get4 s2304544 0) p2304544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  intro h54 h58 h59 h64 h106 h122 h188
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2304544 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3261 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z3955,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1566,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z293 7),Z3479,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z4026,Z1002,Z1002⟩,Z1746,(R Z2460 u64 64)⟩,⟨⟨Z519,Z3686,Z519,Z519⟩,⟨Z1186,(R Z4095 u114 114),Z1186,Z1186⟩,(R u6 Z1909 6),Z2661⟩,⟨⟨(R u70 Z664 70),Z3878,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1400,(R u122 (R u106 Z2159 106) 122),Z2846⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R Z3973 u124 124),Z898,Z898⟩,Z1586,(R u106 Z2368 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3519,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4043,Z1043,Z1043⟩,Z1780,Z2487⟩,⟨⟨Z552,Z3742,Z552,Z552⟩,⟨(R u57 Z1229 57),Z4112,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1965 7),(R u54 Z2701 54)⟩,⟨⟨(R u7 Z701 7),Z3902,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R Z2194 u59 59),Z2894⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3990,Z935,Z935⟩,Z1623,Z2404⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R (R Z4060 u90 90) u124 124),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1828,(R Z2565 u58 58)⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,⟨(R Z1345 u59 59),(R Z4138 u126 126),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2003 71),(R u54 Z2762 54)⟩,⟨⟨Z743,Z3920,Z743,Z743⟩,Z1493,Z2240,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z4008,Z979,Z979⟩,(R u1 Z1659 1),Z2427⟩,⟨⟨Z481,Z3615,Z481,Z481⟩,⟨(R u7 Z1127 7),Z4077,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,(R Z2643 u113 113)⟩,⟨⟨Z625,Z3829,Z625,Z625⟩,⟨Z1379,Z4154,Z1379,Z1379⟩,Z2048,Z2821⟩,⟨⟨Z778,(R Z3936 u126 126),Z778,Z778⟩,Z1538,(R Z2274 u124 124),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3299,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3961,Z845,Z845⟩,Z1571,Z2332⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3489,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,(R Z4030 u126 126),Z1019,Z1019⟩,Z1754,Z2469⟩,⟨⟨Z526,Z3697,Z526,Z526⟩,⟨Z1196,(R Z4099 u124 124),Z1196,Z1196⟩,(R u54 (R u6 Z1921 6) 54),Z2665⟩,⟨⟨(R u70 Z673 70),Z3882,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,(R u122 (R u106 Z2163 106) 122),Z2855⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3977,Z913,Z913⟩,Z1593,Z2385⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3545,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4047,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z558,Z3758,Z558,Z558⟩,⟨Z1274,Z4126,Z1274,Z1274⟩,(R u7 Z1976 7),Z2713⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R (R Z2217 u105 105) u123 123),(R Z2906 u118 118)⟩⟩,⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨Z945,Z3996,Z945,Z945⟩,Z1628,Z2412⟩,⟨⟨Z421,Z3582,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4064,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1835,Z2601⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,⟨Z1353,Z4142,Z1353,Z1353⟩,Z2013,(R u54 Z2768 54)⟩,⟨⟨Z751,Z3924,Z751,Z751⟩,Z1500,(R Z2245 u42 42),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3434,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,(R Z4012 u126 126),Z985,Z985⟩,(R u65 Z1679 65),Z2432⟩,⟨⟨Z495,Z3629,Z495,Z495⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1875 u5 5),Z2647⟩,⟨⟨(R u6 Z635 6),Z3837,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1384,Z4158,Z1384,Z1384⟩,Z2059,Z2833⟩,⟨⟨Z787,Z3943,Z787,Z787⟩,Z1544,Z2289,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3312 u124 124) u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,(R Z3965 u114 114),Z856,Z856⟩,Z1576,Z2345⟩,⟨⟨(R u71 Z308 71),Z3500,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4034,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1768,Z2476⟩,⟨⟨Z532,Z3718,Z532,Z532⟩,⟨Z1204,Z4104,Z1204,Z1204⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨Z682,Z3886,Z682,Z682⟩,Z1428,Z2172,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3339,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z923,Z3981,Z923,Z923⟩,(R Z1610 u64 64),Z2390⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,(R Z4051 u90 90),Z1057,Z1057⟩,Z1799,(R u57 Z2505 57)⟩,⟨⟨Z564,Z3762,Z564,Z564⟩,⟨(R Z1292 u58 58),(R Z4130 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1988 71),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3910,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R (R Z2222 u105 105) u123 123),Z2910⟩⟩,⟨⟨⟨Z187,Z3388,Z187,Z187⟩,⟨Z951,Z4000,Z951,Z951⟩,Z1636,Z2416⟩,⟨⟨(R Z443 u42 42),Z3593,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R Z1105 u118 118),Z4069,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1841,(R Z2618 u59 59)⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,⟨(R (R Z1371 u89 89) u123 123),Z4146,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2033,Z2806⟩,⟨⟨Z760,Z3928,Z760,Z760⟩,Z1510,(R u106 Z2253 106),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3445,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4017,Z992,Z992⟩,(R Z1715 u42 42),Z2436⟩,⟨⟨Z503,Z3641,Z503,Z503⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2651⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1388,(R Z4162 u124 124),Z1388,Z1388⟩,(R u57 Z2078 57),Z2837⟩,⟨⟨(R u1 Z795 1),(R Z3947 u90 90),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1552,Z2301,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3969,Z872,Z872⟩,Z1582,Z2359⟩,⟨⟨(R u71 Z312 71),Z3509,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4039,Z1035,Z1035⟩,Z1774,Z2483⟩,⟨⟨Z539,Z3725,Z539,Z539⟩,⟨(R u57 Z1220 57),Z4108,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1949 70),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u7 Z694 7),Z3898,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1451,Z2181,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3985,Z928,Z928⟩,Z1615,Z2396⟩,⟨⟨(R u1 Z379 1),Z3569,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),(R (R Z4056 u90 90) u114 114),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1821,Z2545⟩,⟨⟨Z576,Z3775,Z576,Z576⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,(R u71 Z1997 71),(R u54 Z2754 54)⟩,⟨⟨(R u71 Z730 71),Z3914,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2230,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3415,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z4004,Z972,Z972⟩,Z1640,Z2421⟩,⟨⟨(R Z468 u90 90),Z3610,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1118 7),Z4073,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1848,Z2630⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,⟨Z1375,(R (R Z4150 u114 114) u124 124),Z1375,Z1375⟩,Z2040,Z2814⟩,⟨⟨Z771,Z3932,Z771,Z771⟩,(R (R Z1533 u90 90) u126 126),(R u106 Z2260 106),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3469,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4022,Z998,Z998⟩,(R u106 Z1721 106),Z2448⟩,⟨⟨Z510,Z3653,Z510,Z510⟩,⟨(R u71 Z1156 71),Z4090,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,Z2656⟩,⟨⟨(R u6 Z651 6),Z3873,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1392,(R Z4166 u124 124),Z1392,Z1392⟩,(R Z2086 u42 42),Z2841⟩,⟨⟨(R u1 Z806 1),Z3951,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1562,Z2311,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3262 u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z3956,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1567,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z295 7),Z3481,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4027,Z1003,Z1003⟩,Z1748,Z2464⟩,⟨⟨Z521,Z3689,Z521,Z521⟩,⟨Z1187,Z4096,Z1187,Z1187⟩,(R u6 Z1912 6),Z2662⟩,⟨⟨(R u70 Z667 70),Z3879,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1406,(R u122 (R u106 Z2160 106) 122),Z2847⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,(R Z3974 u124 124),Z902,Z902⟩,Z1587,(R Z2379 u126 126)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3521,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z4044,Z1045,Z1045⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨Z553,Z3746,Z553,Z553⟩,⟨(R u57 Z1231 57),Z4123,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1967 7),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z703 7),Z3903,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R Z2195 u59 59),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3991,Z937,Z937⟩,Z1624,Z2409⟩,⟨⟨(R u65 Z399 65),Z3578,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R (R Z4061 u90 90) u126 126),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1829,Z2594⟩,⟨⟨Z584,Z3784,Z584,Z584⟩,⟨(R Z1346 u59 59),Z4139,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2004 71),(R u54 Z2764 54)⟩,⟨⟨Z745,Z3921,Z745,Z745⟩,Z1494,Z2241,Z3072⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,(R Z4009 u124 124),Z981,Z981⟩,Z1661,Z2429⟩,⟨⟨Z484,Z3616,Z484,Z484⟩,⟨(R u7 Z1129 7),Z4078,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1857,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1380,(R Z4155 u124 124),Z1380,Z1380⟩,Z2049,Z2823⟩,⟨⟨Z781,Z3937,Z781,Z781⟩,Z1540,Z2276,(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3300,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3962,Z847,Z847⟩,Z1572,Z2337⟩,⟨⟨(R u71 Z301 71),Z3491,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4031,Z1022,Z1022⟩,Z1758,Z2470⟩,⟨⟨Z527,Z3701,Z527,Z527⟩,⟨Z1198,(R Z4100 u126 126),Z1198,Z1198⟩,(R u6 Z1923 6),Z2667⟩,⟨⟨(R u70 Z674 70),Z3883,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1423 u90 90) u124 124),(R u106 (R Z2165 u105 105) 106),Z2856⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3978,Z916,Z916⟩,Z1599,Z2387⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3546,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),(R Z4048 u90 90),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1794,(R u57 Z2499 57)⟩,⟨⟨Z559,Z3759,Z559,Z559⟩,⟨Z1275,Z4127,Z1275,Z1275⟩,(R u7 Z1977 7),Z2726⟩,⟨⟨(R u71 Z717 71),(R Z3907 u90 90),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2219 u105 105) u123 123),(R Z2907 u118 118)⟩⟩,⟨⟨⟨Z162,Z3384,Z162,Z162⟩,⟨Z947,Z3997,Z947,Z947⟩,Z1632,Z2413⟩,⟨⟨Z424,Z3585,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4065,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2607⟩,⟨⟨(R Z601 u5 5),Z3791,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1354,Z4143,Z1354,Z1354⟩,Z2016,(R u54 Z2770 54)⟩,⟨⟨Z752,(R Z3925 u114 114),Z752,Z752⟩,Z1502,(R Z2247 u42 42),(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3437,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4013,Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),Z2433⟩,⟨⟨Z496,Z3631,Z496,Z496⟩,⟨(R u71 Z1144 71),(R Z4083 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,Z2648⟩,⟨⟨(R u6 Z638 6),Z3839,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1385,(R Z4159 u124 124),Z1385,Z1385⟩,Z2060,Z2834⟩,⟨⟨Z789,Z3944,Z789,Z789⟩,Z1547,Z2297,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3313 u124 124) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,(R Z3966 u114 114),Z860,Z860⟩,Z1578,(R Z2351 u42 42)⟩,⟨⟨(R u71 Z309 71),Z3501,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1031,Z4035,Z1031,Z1031⟩,Z1769,Z2479⟩,⟨⟨Z533,Z3719,Z533,Z533⟩,⟨Z1207,Z4105,Z1207,Z1207⟩,(R u70 Z1940 70),Z2683⟩,⟨⟨Z686,Z3895,Z686,Z686⟩,Z1434,Z2175,(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3341,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z3982,Z924,Z924⟩,(R Z1611 u64 64),Z2392⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),(R Z4053 u90 90),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1805,(R u57 Z2506 57)⟩,⟨⟨Z567,Z3763,Z567,Z567⟩,⟨(R Z1293 u58 58),Z4131,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1991 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3911,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2223,(R Z2911 u118 118)⟩⟩,⟨⟨⟨Z188,Z3390,Z188,Z188⟩,⟨Z952,(R Z4001 u114 114),Z952,Z952⟩,Z1637,Z2418⟩,⟨⟨(R u106 Z451 106),Z3596,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1110,(R Z4070 u114 114),Z1110,Z1110⟩,Z1843,(R Z2619 u59 59)⟩,⟨⟨Z610,Z3806,Z610,Z610⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4147 u114 114),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2034,Z2808⟩,⟨⟨Z761,Z3929,Z761,Z761⟩,(R (R Z1529 u90 90) u126 126),Z2254,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3446,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z4018,Z993,Z993⟩,(R Z1718 u42 42),Z2439⟩,⟨⟨Z504,Z3644,Z504,Z504⟩,⟨(R u71 Z1152 71),(R Z4087 u124 124),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2652⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1389,(R Z4163 u126 126),Z1389,Z1389⟩,(R u57 Z2080 57),Z2838⟩,⟨⟨(R u1 Z798 1),(R Z3948 u90 90),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1553,Z2302,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z895 u90 90) u114 114),Z3970,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1583,(R u106 Z2360 106)⟩,⟨⟨(R u71 Z313 71),Z3512,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4040,Z1037,Z1037⟩,Z1775,Z2484⟩,⟨⟨Z540,Z3733,Z540,Z540⟩,⟨(R u57 Z1223 57),Z4109,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1952 u118 118),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u7 Z695 7),Z3899,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1453,Z2183,Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3357,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,Z3986,Z929,Z929⟩,Z1619,Z2398⟩,⟨⟨(R u1 Z383 1),Z3570,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),(R Z4057 u90 90),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1823,(R u54 Z2548 54)⟩,⟨⟨Z577,Z3776,Z577,Z577⟩,⟨Z1328,Z4135,Z1328,Z1328⟩,(R u71 Z1999 71),(R u54 Z2755 54)⟩,⟨⟨(R u71 Z732 71),Z3915,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,Z2231,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3417,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z4005,Z973,Z973⟩,(R u1 Z1647 1),Z2422⟩,⟨⟨Z474,Z3611,Z474,Z474⟩,⟨(R u7 Z1120 7),(R Z4074 u124 124),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1849,Z2639⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,⟨Z1376,(R (R Z4151 u114 114) u126 126),Z1376,Z1376⟩,Z2042,Z2815⟩,⟨⟨Z772,(R Z3933 u124 124),Z772,Z772⟩,Z1534,(R u106 Z2262 106),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3470,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4023,Z999,Z999⟩,(R u106 Z1724 106),(R Z2456 u64 64)⟩,⟨⟨Z512,Z3654,Z512,Z512⟩,⟨Z1158,Z4092,Z1158,Z1158⟩,Z1895,Z2658⟩,⟨⟨(R u6 Z653 6),Z3874,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1393,(R Z4167 u126 126),Z1393,Z1393⟩,(R u106 Z2154 106),Z2843⟩,⟨⟨(R u1 Z808 1),Z3952,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1563,Z2317,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3263 u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),Z3485,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,Z1749,Z2466⟩,⟨⟨Z522,Z3690,Z522,Z522⟩,⟨Z1193,Z4097,Z1193,Z1193⟩,(R u54 (R u6 Z1915 6) 54),Z2663⟩,⟨⟨(R u70 Z668 70),Z3880,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1407,(R u106 Z2161 106),Z2849⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,(R Z3975 u126 126),Z905,Z905⟩,Z1588,Z2382⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3522,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,(R Z4045 u124 124),Z1048,Z1048⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨Z555,Z3756,Z555,Z555⟩,⟨Z1270,Z4124,Z1270,Z1270⟩,(R u7 Z1968 7),(R u54 Z2706 54)⟩,⟨⟨(R u7 Z704 7),Z3904,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2196 u59 59),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z939,Z3992,Z939,Z939⟩,Z1626,Z2410⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),(R Z4062 u90 90),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1832,Z2595⟩,⟨⟨Z590,Z3786,Z590,Z590⟩,⟨(R Z1347 u59 59),(R Z4140 u114 114),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2005,(R u54 Z2765 54)⟩,⟨⟨Z746,Z3922,Z746,Z746⟩,Z1497,Z2242,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3428,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z983,(R Z4010 u124 124),Z983,Z983⟩,(R u65 Z1670 65),Z2430⟩,⟨⟨Z490,Z3619,Z490,Z490⟩,⟨(R u7 Z1130 7),Z4080,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1864,(R Z2645 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3833,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1381,(R Z4156 u126 126),Z1381,Z1381⟩,Z2051,Z2824⟩,⟨⟨Z784,Z3938,Z784,Z784⟩,Z1541,Z2277,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3963,Z850,Z850⟩,Z1573,Z2339⟩,⟨⟨(R u71 Z302 71),Z3495,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),(R Z4032 u90 90),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,Z2471⟩,⟨⟨Z528,Z3703,Z528,Z528⟩,⟨Z1200,Z4101,Z1200,Z1200⟩,(R u54 (R u6 Z1925 6) 54),Z2670⟩,⟨⟨(R u70 Z676 70),Z3884,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1424 u90 90) u124 124),Z2170,Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z3979,Z919,Z919⟩,Z1608,Z2388⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3547,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),(R Z4049 u90 90),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1795,(R u57 Z2502 57)⟩,⟨⟨Z560,Z3760,Z560,Z560⟩,⟨Z1280,Z4128,Z1280,Z1280⟩,(R u7 Z1978 7),Z2742⟩,⟨⟨(R u71 Z720 71),(R Z3908 u90 90),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),(R Z2908 u118 118)⟩⟩,⟨⟨⟨Z163,Z3385,Z163,Z163⟩,⟨Z949,Z3998,Z949,Z949⟩,Z1634,Z2414⟩,⟨⟨Z427,Z3589,Z427,Z427⟩,⟨(R u70 Z1097 70),Z4067,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,(R Z2615 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3792,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1365,(R Z4144 u124 124),Z1365,Z1365⟩,Z2022,(R u54 Z2771 54)⟩,⟨⟨Z755,(R Z3926 u114 114),Z755,Z755⟩,Z1505,(R u106 Z2250 106),(R (R (R Z3077 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z4015,Z987,Z987⟩,Z1693,Z2434⟩,⟨⟨Z500,Z3635,Z500,Z500⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,Z2649⟩,⟨⟨(R u6 Z641 6),Z3840,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1386,(R Z4160 u126 126),Z1386,Z1386⟩,Z2061,Z2835⟩,⟨⟨Z790,Z3945,Z790,Z790⟩,Z1549,Z2299,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3316 u124 124) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3967,Z863,Z863⟩,Z1579,(R u106 Z2356 106)⟩,⟨⟨(R u71 Z310 71),Z3506,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4036,Z1032,Z1032⟩,Z1770,Z2480⟩,⟨⟨Z534,Z3721,Z534,Z534⟩,⟨Z1210,(R Z4106 u114 114),Z1210,Z1210⟩,(R u70 Z1944 70),Z2692⟩,⟨⟨(R u7 Z688 7),Z3896,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,Z2177,Z2865⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,(R Z3983 u90 90),Z925,Z925⟩,(R Z1612 u64 64),Z2393⟩,⟨⟨(R u1 Z376 1),Z3566,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),(R Z4054 u90 90),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1819,Z2511⟩,⟨⟨Z574,Z3773,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4132,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2228,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z189,Z3412,Z189,Z189⟩,⟨Z958,(R Z4002 u114 114),Z958,Z958⟩,Z1638,Z2419⟩,⟨⟨(R u106 Z454 106),Z3598,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u7 Z1113 7),Z4071,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1846,(R Z2620 u59 59)⟩,⟨⟨Z612,Z3808,Z612,Z612⟩,⟨(R Z1373 u123 123),(R Z4148 u114 114),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2035,Z2811⟩,⟨⟨Z766,Z3930,Z766,Z766⟩,(R (R Z1530 u90 90) u126 126),Z2256,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3456,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z4019,Z994,Z994⟩,(R Z1719 u42 42),Z2442⟩,⟨⟨Z506,Z3645,Z506,Z506⟩,⟨(R u71 Z1153 71),(R Z4088 u126 126),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2653⟩,⟨⟨(R u6 Z648 6),Z3866,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1390,Z4164,Z1390,Z1390⟩,(R u57 Z2081 57),Z2839⟩,⟨⟨(R u1 Z802 1),Z3949,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1555,Z2304,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z896 u90 90) u114 114),Z3971,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1584,(R u106 Z2362 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3515,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,(R Z4041 u114 114),Z1039,Z1039⟩,Z1777,Z2485⟩,⟨⟨Z543,Z3735,Z543,Z543⟩,⟨(R u57 Z1225 57),(R Z4110 u124 124),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R Z2191 u59 59),Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3987,Z931,Z931⟩,Z1620,Z2399⟩,⟨⟨(R u1 Z385 1),Z3572,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4058 u90 90),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1824,(R u54 Z2554 54)⟩,⟨⟨Z578,Z3778,Z578,Z578⟩,⟨Z1330,Z4136,Z1330,Z1330⟩,(R u71 Z2000 71),(R u54 Z2758 54)⟩,⟨⟨Z735,Z3916,Z735,Z735⟩,Z1491,Z2232,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3422,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z4006,Z975,Z975⟩,(R u1 Z1649 1),Z2424⟩,⟨⟨Z478,Z3613,Z478,Z478⟩,⟨(R u7 Z1124 7),(R Z4075 u126 126),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1850,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,⟨Z1377,(R Z4152 u114 114),Z1377,Z1377⟩,Z2043,Z2817⟩,⟨⟨Z775,(R Z3934 u124 124),Z775,Z775⟩,Z1535,(R u106 Z2264 106),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3472,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4024,Z1000,Z1000⟩,(R u106 Z1730 106),(R Z2458 u64 64)⟩,⟨⟨Z513,Z3656,Z513,Z513⟩,⟨Z1163,Z4093,Z1163,Z1163⟩,(R Z1900 u69 69),Z2659⟩,⟨⟨Z656,Z3875,Z656,Z656⟩,Z1394,(R u122 (R u106 Z2155 106) 122),Z2844⟩,⟨⟨(R u1 Z811 1),Z3953,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1564,(R (R Z2323 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3298,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3960,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1570,Z2329⟩,⟨⟨(R u7 Z297 7),Z3488,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1017,(R Z4029 u124 124),Z1017,Z1017⟩,Z1752,Z2467⟩,⟨⟨Z525,Z3696,Z525,Z525⟩,⟨Z1194,Z4098,Z1194,Z1194⟩,(R u6 Z1918 6),Z2664⟩,⟨⟨(R u70 Z670 70),Z3881,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R u122 (R u106 Z2162 106) 122),Z2850⟩⟩,⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z907,(R Z3976 u126 126),Z907,Z907⟩,Z1589,Z2383⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),(R Z4046 u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z556,Z3757,Z556,Z556⟩,⟨Z1271,(R Z4125 u114 114),Z1271,Z1271⟩,(R u7 Z1974 7),(R u54 Z2707 54)⟩,⟨⟨(R u7 Z706 7),Z3905,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),Z2214,Z2905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z3995,Z942,Z942⟩,Z1627,Z2411⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3581,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1833,Z2600⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,⟨(R Z1348 u59 59),Z4141,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2011,(R u54 Z2767 54)⟩,⟨⟨Z749,Z3923,Z749,Z749⟩,Z1499,Z2243,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3433,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z984,(R Z4011 u126 126),Z984,Z984⟩,(R u65 Z1673 65),Z2431⟩,⟨⟨Z493,Z3620,Z493,Z493⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1874 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z633,Z3835,Z633,Z633⟩,⟨Z1382,Z4157,Z1382,Z1382⟩,Z2054,Z2829⟩,⟨⟨Z786,Z3939,Z786,Z786⟩,Z1543,Z2283,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3311 u124 124) u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3964,Z854,Z854⟩,Z1575,Z2343⟩,⟨⟨(R u71 Z303 71),Z3498,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4033,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1763,Z2475⟩,⟨⟨Z530,Z3716,Z530,Z530⟩,⟨Z1202,Z4103,Z1202,Z1202⟩,(R u70 Z1935 70),Z2679⟩,⟨⟨(R u70 Z679 70),Z3885,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1427 u90 90) u124 124),Z2171,Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z3980,Z921,Z921⟩,(R Z1609 u64 64),Z2389⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R Z1056 u69 69),(R Z4050 u90 90),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1798,(R u57 Z2503 57)⟩,⟨⟨Z562,Z3761,Z562,Z562⟩,⟨(R Z1291 u58 58),(R Z4129 u124 124),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1979,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3909,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R Z2221 u123 123),(R Z2909 u118 118)⟩⟩,⟨⟨⟨Z164,Z3386,Z164,Z164⟩,⟨Z950,Z3999,Z950,Z950⟩,Z1635,Z2415⟩,⟨⟨Z433,Z3591,Z433,Z433⟩,⟨(R u70 Z1100 70),Z4068,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1839,(R Z2616 u59 59)⟩,⟨⟨Z607,Z3794,Z607,Z607⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4145 u126 126),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2028,(R u54 Z2776 54)⟩,⟨⟨Z758,Z3927,Z758,Z758⟩,Z1509,(R u106 Z2251 106),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z991,(R Z4016 u90 90),Z991,Z991⟩,Z1696,Z2435⟩,⟨⟨Z501,Z3639,Z501,Z501⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,Z2650⟩,⟨⟨(R u6 Z642 6),Z3841,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1387,Z4161,Z1387,Z1387⟩,(R u57 Z2076 57),Z2836⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,Z1550,Z2300,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z3968,Z868,Z868⟩,Z1581,Z2357⟩,⟨⟨(R u71 Z311 71),Z3508,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4038,Z1034,Z1034⟩,Z1773,Z2482⟩,⟨⟨Z537,Z3722,Z537,Z537⟩,⟨Z1213,Z4107,Z1213,Z1213⟩,(R u70 Z1946 70),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u7 Z691 7),Z3897,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1450,Z2179,(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,(R Z3984 u90 90),Z926,Z926⟩,(R Z1613 u64 64),Z2394⟩,⟨⟨(R u1 Z377 1),Z3568,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4055 u90 90),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1820,(R u54 Z2542 54)⟩,⟨⟨Z575,Z3774,Z575,Z575⟩,⟨(R Z1295 u58 58),(R Z4133 u114 114),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1994 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3913,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2229,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z190,Z3413,Z190,Z190⟩,⟨Z964,Z4003,Z964,Z964⟩,Z1639,Z2420⟩,⟨⟨(R u106 Z460 106),Z3602,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u7 Z1116 7),Z4072,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2626⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4149 u114 114),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2038,Z2812⟩,⟨⟨Z769,Z3931,Z769,Z769⟩,(R (R Z1532 u90 90) u126 126),Z2258,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3458,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z4020,Z995,Z995⟩,Z1720,Z2446⟩,⟨⟨Z507,Z3652,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,Z2655⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1391,(R (R Z4165 u124 124) u126 126),Z1391,Z1391⟩,(R u57 Z2083 57),Z2840⟩,⟨⟨(R u1 Z804 1),Z3950,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1561,Z2306,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z3972,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1585,(R u106 Z2366 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3517,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4042,Z1041,Z1041⟩,Z1778,Z2486⟩,⟨⟨Z551,Z3739,Z551,Z551⟩,⟨(R u57 Z1226 57),(R Z4111 u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1962 7),Z2700⟩,⟨⟨(R u7 Z700 7),Z3901,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R Z2193 u59 59),Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z3989,Z933,Z933⟩,Z1622,Z2401⟩,⟨⟨(R u1 Z386 1),Z3574,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1074 6),(R Z4059 u90 90),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,(R u54 Z2560 54)⟩,⟨⟨Z579,Z3780,Z579,Z579⟩,⟨(R Z1344 u59 59),(R Z4137 u124 124),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2002 71),(R u54 Z2761 54)⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,Z1492,Z2233,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z4007,Z977,Z977⟩,(R u1 Z1655 1),Z2425⟩,⟨⟨Z480,Z3614,Z480,Z480⟩,⟨(R u7 Z1126 7),Z4076,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1851,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,⟨Z1378,Z4153,Z1378,Z1378⟩,Z2045,Z2820⟩,⟨⟨Z777,(R Z3935 u126 126),Z777,Z777⟩,Z1536,Z2267,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3477,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,(R Z4025 u114 114),Z1001,Z1001⟩,(R Z1742 u114 114),(R Z2459 u64 64)⟩,⟨⟨Z516,Z3670,Z516,Z516⟩,⟨Z1181,Z4094,Z1181,Z1181⟩,(R Z1901 u69 69),Z2660⟩,⟨⟨(R u70 Z661 70),Z3876,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u122 (R u106 Z2157 106) 122),Z2845⟩,⟨⟨Z814,Z3954,Z814,Z814⟩,Z1565,(R Z2324 u105 105),(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304544 ok2304544)
